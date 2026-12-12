(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Tactic.Auxiliary.
From Principia Require Import Core.Identity.
From Principia Require Import Core.Notations.
From Principia Require Import Tactic.Local.
From Principia Require Import Tactic.Ltac.
From Ltac2 Require Import Notations.
From Ltac2 Require Control List Message Std.

(* [Ltac2.Notations] is imported for [lazy_match!] inside this file; an
 * [Import] does not travel, so a file importing this one still sees none of
 * Rocq's tactic syntax.
 *)

(* The symmetry of [=].
 *
 *   symm <H>    A = B |- B = A
 *
 * Bare, it is a term: [ipso (symm &e)], [let proof f := symm &e]. Only
 * [symm <H> |- <p>] is a tactic, and <p> must be new. In place, on a
 * comma-separated list of hypotheses:
 *
 *   symm in <hypotheses>          each A = B becomes B = A
 *   symm in |- *                  the goal A = B becomes B = A
 *   symm in <hypotheses> |- *     both
 *
 * Anything but an equation is refused. Nothing anywhere may be named [symm].
 *)
#[global]
Notation "'symm' H" := (Identity.symmetry H)
  (only parsing).

Ltac2 symm_turnstile (h : unit -> constr) (p : Std.intro_pattern) :=
  Control.enter (fun () =>
    let c := Local.checked "symm" h in
    Auxiliary.must_be_equation "symm" c;
    Auxiliary.must_be_new "symm" p;
    Std.specialize (constr:(Identity.symmetry $c), Std.NoBindings) (Some p)).

#[global]
Ltac2 Notation "symm" h(thunk(constr)) "|-" p(intropattern) :=
  symm_turnstile h p.

Ltac2 symm_in_hypothesis (h : ident) :=
  if Local.in_context h
  then
    let p := Control.hyp h in
    lazy_match! Constr.type p with
    | _ = _ => Auxiliary.replace_hypothesis h constr:(Identity.symmetry $p)
    | _ => Auxiliary.not_an_equation "symm" p
    end
  else Local.refuse [Message.of_string "symm: "; Message.of_ident h;
                    Message.of_string " is not in the context"].

Ltac2 symm_in_goal () :=
  lazy_match! goal with
  | [ |- ?a = ?b ] =>
      Control.refine (fun () => open_constr:(Identity.symmetry (_ : $b = $a)))
  | [ |- _ ] => Local.refuse [Message.of_string "symm: the goal is not an equation"]
  end.

#[global]
Ltac2 Notation "symm" "in" hypotheses(list1(context_name, ",")) :=
  Control.enter (fun () =>
    List.iter symm_in_hypothesis (Local.context_idents "symm" hypotheses)).

#[global]
Ltac2 Notation "symm" "in" "|-" "*" :=
  Control.enter symm_in_goal.

#[global]
Ltac2 Notation "symm" "in" hypotheses(list1(context_name, ",")) "|-" "*" :=
  Control.enter (fun () =>
    List.iter symm_in_hypothesis (Local.context_idents "symm" hypotheses); symm_in_goal ()).
