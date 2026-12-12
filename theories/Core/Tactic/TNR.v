(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Tactic.Auxiliary.
From Principia Require Import Core.Deduction.Negation.
From Principia Require Import Core.Notations.
From Principia Require Import Tactic.Local.
From Principia Require Import Tactic.Ltac.
From Ltac2 Require Import Notations.
From Ltac2 Require Constr Control List Message Std.

(* [Ltac2.Notations] is imported for [lazy_match!] inside this file; an
 * [Import] does not travel, so a file importing this one still sees none of
 * Rocq's tactic syntax.
 *)

(* Triple negation reduction.
 *
 *   tnr <H>    \neg \neg \neg A |- \neg A
 *
 * [\neg \neg A |- A] in general is classical: [\neg \neg A] says only that [A] cannot
 * fail, and gives no proof of [A] to return. [tnr] removes two negations only
 * when a third remains beneath them, [\neg A] being a function into [\Falsum]
 * that [\neg \neg \neg A] suffices to build. On any other shape it is a type error.
 *
 * Shaped like [dni]: a term when bare, a tactic with [|- <p>].
 * Nothing anywhere may be named [tnr].
 *)
#[global]
Notation "'tnr' H" := (Negation.Law.triple.reduction H)
  (only parsing).

#[global]
Ltac2 Notation "tnr" h(preterm) "|-" p(intropattern) :=
  Control.enter (fun () =>
    Local.check_preterm "tnr" h;
    Std.specialize
      (Local.elaborate preterm:(Negation.Law.triple.reduction $preterm:h), Std.NoBindings)
        (Some p)).

(* In place, adding nothing:
 *
 *   tnr in <hypotheses>           each \neg \neg \neg A becomes \neg A
 *   tnr in |- *                   the goal \neg A becomes \neg \neg \neg A
 *   tnr in <hypotheses> |- *      both
 *
 * The two are equivalent, so on the goal nothing is lost. The shape is read
 * first, so that a refusal says why.
 *)
Ltac2 tnr_in_hypothesis (h : ident) :=
  let p := Control.hyp h in
  lazy_match! Constr.type p with
  | \neg \neg \neg _ => Auxiliary.replace_hypothesis h constr:(Negation.Law.triple.reduction $p)
  | _ =>
      Local.refuse [Message.of_string "tnr: expects ~ ~ ~ A,";
                    Message.of_string " since ~ ~ A |- A in general is not constructive"]
  end.

Ltac2 tnr_in_goal () :=
  lazy_match! goal with
  | [ |- \neg ?a ] =>
      Control.refine (fun () => open_constr:(Negation.Law.triple.reduction (_ : \neg \neg \neg $a)))
  | [ |- _ ] => Local.refuse [Message.of_string "tnr: expects a goal of the shape ~ A"]
  end.

#[global]
Ltac2 Notation "tnr" "in" hypotheses(list1(context_name, ",")) :=
  Control.enter (fun () =>
    List.iter tnr_in_hypothesis (Local.context_idents "tnr" hypotheses)).

#[global]
Ltac2 Notation "tnr" "in" "|-" "*" :=
  Control.enter tnr_in_goal.

#[global]
Ltac2 Notation "tnr" "in" hypotheses(list1(context_name, ",")) "|-" "*" :=
  Control.enter (fun () =>
    List.iter tnr_in_hypothesis (Local.context_idents "tnr" hypotheses); tnr_in_goal ()).

