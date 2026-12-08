(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Tactic.Auxiliary.
From Principia Require Import Axioms.Classical.
From Principia Require Import Core.Deduction.Negation.
From Principia Require Import Core.Notations.
From Principia Require Import Tactic.Local.
From Principia Require Import Tactic.Ltac.
From Ltac2 Require Import Notations.
From Ltac2 Require Constr Control List Message Std.

(* Double negation elimination, which holds only classically.
 *
 *   dne <H>    ~ ~ A |- A
 *
 * Shaped like [dni]: a term when bare, a tactic with [|- <p>].
 * Nothing anywhere may be named [dne].
 *)
Notation "'dne' H" := (Classical.Law.negation.double.elimination H)
  (only parsing).

Ltac2 Notation "dne" h(preterm) "|-" p(intropattern) :=
  Control.enter (fun () =>
    Local.check_preterm "dne" h;
    Std.specialize
      (Local.elaborate preterm:(Classical.Law.negation.double.elimination $preterm:h), Std.NoBindings)
      (Some p)).

(* In place, adding nothing:
 *
 *   dne in <hypotheses>           each ~ ~ A becomes A
 *   dne in |- *                   the goal A becomes ~ ~ A
 *   dne in <hypotheses> |- *      both
 *
 * On the goal it is proof by contradiction: assume [~ A] and reach [Falsum].
 *)
Ltac2 dne_in_hypothesis (h : ident) :=
  let p := Control.hyp h in
  lazy_match! Constr.type p with
  | ~ ~ _ => Auxiliary.replace_hypothesis h constr:(Classical.Law.negation.double.elimination $p)
  | _ => Local.refuse [Message.of_string "dne: expects ~ ~ A"]
  end.

Ltac2 dne_in_goal () :=
  lazy_match! goal with
  | [ |- ?a ] =>
      Control.refine (fun () => open_constr:(Classical.Law.negation.double.elimination (_ : ~ ~ $a)))
  end.

Ltac2 Notation "dne" "in" hypotheses(list1(context_name, ",")) :=
  Control.enter (fun () =>
    List.iter dne_in_hypothesis (Local.context_idents "dne" hypotheses)).

Ltac2 Notation "dne" "in" "|-" "*" :=
  Control.enter dne_in_goal.

Ltac2 Notation "dne" "in" hypotheses(list1(context_name, ",")) "|-" "*" :=
  Control.enter (fun () =>
    List.iter dne_in_hypothesis (Local.context_idents "dne" hypotheses); dne_in_goal ()).

