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

(* Double negation introduction.
 *
 *   dni <H>    A |- \neg \neg A
 *
 * Bare, it is a term: [ipso (dni a)], [let proof h := dni a], or one nested
 * in another. Only [dni <H> |- <p>] is a tactic. Nothing anywhere may be
 * named [dni].
 *)

(* The level is reserved in [Core.Notations]; only the meaning belongs here. *)
#[global]
Notation "'dni' H" := (Negation.Law.double.introduction H)
  (only parsing).

#[global]
Ltac2 Notation "dni" h(preterm) "|-" p(intropattern) :=
  Control.enter (fun () =>
    Local.check_preterm "dni" h;
    Std.specialize
      (Local.elaborate preterm:(Negation.Law.double.introduction $preterm:h), Std.NoBindings)
        (Some p)).

(* In place, adding nothing; <hypotheses> is a comma-separated list of names,
 * one or more:
 *
 *   dni in <hypotheses>           each A becomes \neg \neg A
 *   dni in |- *                   the goal \neg \neg A becomes A
 *   dni in <hypotheses> |- *      both
 *
 * On the goal the rule runs backward, from the new goal to the old, so the
 * goal loses its two negations and grows stronger: [\neg \neg (A \Disjunction (\neg A))] is
 * provable, [A \Disjunction (\neg A)] is not.
 *)
Ltac2 dni_in_hypothesis (h : ident) :=
  let p := Control.hyp h in
  Auxiliary.replace_hypothesis h constr:(Negation.Law.double.introduction $p).

Ltac2 dni_in_goal () :=
  lazy_match! goal with
  | [ |- \neg \neg ?a ] =>
      Control.refine (fun () => open_constr:(Negation.Law.double.introduction (_ : $a)))
  | [ |- _ ] => Local.refuse [Message.of_string "dni: expects a goal of the shape ~ ~ A"]
  end.

#[global]
Ltac2 Notation "dni" "in" hypotheses(list1(context_name, ",")) :=
  Control.enter (fun () =>
    List.iter dni_in_hypothesis (Local.context_idents "dni" hypotheses)).

#[global]
Ltac2 Notation "dni" "in" "|-" "*" :=
  Control.enter dni_in_goal.

#[global]
Ltac2 Notation "dni" "in" hypotheses(list1(context_name, ",")) "|-" "*" :=
  Control.enter (fun () =>
    List.iter dni_in_hypothesis (Local.context_idents "dni" hypotheses); dni_in_goal ()).
