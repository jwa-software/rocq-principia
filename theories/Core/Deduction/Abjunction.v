(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.Deduction.Biconditional.
From Principia Require Import Core.Deduction.Conditional.
From Principia Require Import Core.Deduction.Negation.
From Principia Require Import Core.Notations.
From Principia Require Import Tactic.All.

#[local]
Unset Elimination Schemes.

Module Abjunction. (* Abjunction *)

(* Abjunction is material nonimplication: [A] holds and [B] does not, the
 * one case in which [A -> B] fails.
 *)
(* Abjunction.T *)
Inductive T (A : \Prop) (B : \Prop) : \Prop :=
  | introduction : A -> \neg B -> T A B.

#[global]
Arguments Abjunction.introduction {A} {B} a nb.

#[export]
Abbreviation Abjunction := T.

#[global]
Notation "A -/> B" := (Abjunction A B)
  : principia_type_scope.

(* [A -/> B] spelled by name. *)
#[global]
Notation "A \Abjunction B" := (Abjunction A B) (only parsing)
  : principia_type_scope.
#[global]
Notation "( -/> )" := Abjunction (only parsing)
  : principia_type_scope.
#[global]
Notation "( \Abjunction )" := Abjunction (only parsing)
  : principia_type_scope.

(* [a \abj nb] : [A \Abjunction B], from [a : A] and [nb : \neg B]. *)
#[global]
Notation "a \abj nb" := (Abjunction.introduction a nb)
  : principia_type_scope.
#[global]
Notation "( \abj )" := Abjunction.introduction (only parsing)
  : principia_type_scope.

Module Law. (* Abjunction.Law *)

Module exclusion. (* Abjunction.Law.exclusion *)

(* Two propositions are incompatible when they cannot both hold: an
 * abjunction and the conditional between the same two sides.
 *)
(* Abjunction.Law.exclusion.conditional *)
Theorem conditional
  : \forall {A : \Prop} {B : \Prop}, A \Abjunction B -> \neg (A -> B).
Proof.
  intros A B.
  intro h.
  match h with | a nb end.
  apply \delta-reduction (\neg _) to nb |- *.
  apply \beta-reduction to nb |- *.
  intro ab.
  let proof b := ab a.
  let proof facto := nb b.
  ipso facto.
Qed.

End exclusion. (* Abjunction.Law.exclusion *)

Module negation. (* Abjunction.Law.negation *)

(* Abjunction.Law.negation.specification *)
Theorem specification
  : \forall (A : \Prop) (B : \Prop), \neg (A \Abjunction B) \Biconditional (A -> \neg \neg B).
Proof.
  intros A B.
  divide et impera.
  - intro h.
    apply \delta-reduction (\neg _) to h |- *.
    apply \beta-reduction to h |- *.
    intro a.
    intro nb.
    ipso (h (a \abj nb)).
  - intro f.
    intro h.
    match h with | a nb end.
    ipso (f a nb).
Qed.

End negation. (* Abjunction.Law.negation *)

(* Abjunction.Law.congruence *)
Theorem congruence
  : \forall {A1 : \Prop} {A2 : \Prop} {B1 : \Prop} {B2 : \Prop},
      (A1 \Biconditional A2)
        -> (B1 \Biconditional B2)
        -> (A1 \Abjunction B1 \Biconditional A2 \Abjunction B2).
Proof.
  intros A1 A2 B1 B2.
  intro ea.
  intro eb.
  match ea with | a12 a21 end.
  match eb with | b12 b21 end.
  divide et impera; intro h.
  - match h with | a1 nb1 end.
    divide et impera.
    + ipso (a12 a1).
    + apply \delta-reduction (\neg _) to nb1 |- *.
      apply \beta-reduction to nb1 |- *.
      intro b2.
      let proof b1 := b21 b2.
      let proof facto := nb1 b1.
      ipso facto.
  - match h with | a2 nb2 end.
    divide et impera.
    + ipso (a21 a2).
    + apply \delta-reduction (\neg _) to nb2 |- *.
      apply \beta-reduction to nb2 |- *.
      intro b1.
      let proof b2 := b12 b1.
      let proof facto := nb2 b2.
      ipso facto.
Qed.

End Law. (* Abjunction.Law *)

End Abjunction. (* Abjunction *)

#[export]
Abbreviation Abjunction := Abjunction.T.

(* Makes [-/>] and [\abj], declared in [Module Abjunction], usable in
 * every file that imports this one.
 *)
Export (notations) Abjunction.

(* The same incompatibility read from the conditional's side belongs to
 * [Conditional], but it can be stated only here, where [\Abjunction] is known. A
 * second module of that name carries it, and a file that imports this one
 * reads [Conditional.Law.exclusion.abjunction].
 *)
Module Conditional. (* Conditional *)

Module Law. (* Conditional.Law *)

Module exclusion. (* Conditional.Law.exclusion *)

(* Conditional.Law.exclusion.abjunction *)
Theorem abjunction
  : \forall {A : \Prop} {B : \Prop}, (A -> B) -> \neg (A \Abjunction B).
Proof.
  intros A B.
  intro ab.
  intro h.
  match h with | a nb end.
  apply \delta-reduction (\neg _) to nb.
  apply \beta-reduction to nb.
  let proof b := ab a.
  let proof facto := nb b.
  ipso facto.
Qed.

End exclusion. (* Conditional.Law.exclusion *)

End Law. (* Conditional.Law *)

End Conditional. (* Conditional *)
