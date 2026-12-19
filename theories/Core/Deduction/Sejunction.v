(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.Combinator.
From Principia Require Import Core.Deduction.Abjunction.
From Principia Require Import Core.Deduction.Biconditional.
From Principia Require Import Core.Deduction.Conditional.
From Principia Require Import Core.Deduction.Conjunction.
From Principia Require Import Core.Deduction.Disjunction.
From Principia Require Import Core.Deduction.Negation.
From Principia Require Import Core.Notations.
From Principia Require Import Tactic.All.

#[local]
Unset Elimination Schemes.

Module Sejunction. (* Sejunction *)

(* Sejunction is exclusive disjunction: one side holds and the other does
 * not. [Theorem t : \Verum \Sejunction \Verum.] is accepted and [Proof.] opens, but no
 * step reaches [Qed.]: either ctor demands [\neg \Verum], and no term has that
 * type. Being writable does not make a statement provable.
 *)
(* Sejunction.T *)
Inductive T (A : \Prop) (B : \Prop) : \Prop :=
  | introduction_left  : A -> \neg B -> T A B
  | introduction_right : \neg A -> B -> T A B.

#[global]
Arguments Sejunction.introduction_left  {A} {B} a  nb.
#[global]
Arguments Sejunction.introduction_right {A} {B} na b.

#[export]
Abbreviation Sejunction := T.

#[global]
Notation "A _\/_ B" := (Sejunction A B)
  : principia_type_scope.

(* [A _\/_ B] spelled by name. *)
#[global]
Notation "A \Sejunction B" := (Sejunction A B) (only parsing)
  : principia_type_scope.
#[global]
Notation "( _\/_ )" := Sejunction (only parsing)
  : principia_type_scope.
#[global]
Notation "( \Sejunction )" := Sejunction (only parsing)
  : principia_type_scope.

(* [a \sej nb] : [A \Sejunction B] from [a : A] and [nb : \neg B], and [na \sej b] from
 * [na : \neg A] and [b : B]: the types of the two decide the side.
 *)
#[global]
Notation "a \sej b"
    := (ltac2:(Control.once_plus
                (fun () => Control.refine (fun () =>
                    constr:(Sejunction.introduction_left $preterm:a $preterm:b)))
                (fun _ => Control.once_plus
                    (fun () => Control.refine (fun () =>
                      constr:(Sejunction.introduction_right $preterm:a $preterm:b)))
                    (fun _ => Control.zero (Tactic_failure (Some (Message.concat
                      (Message.of_string
                          "\sej: give a proof of one side and a refutation of the other,")
                      (Message.of_string " as in a \sej nb or na \sej b"))))))))
  (only parsing)
  : principia_type_scope.

Module Law. (* Sejunction.Law *)

(* Sejunction.Law.commutativity *)
Theorem commutativity
  : \forall {A : \Prop} {B : \Prop}, A \Sejunction B -> B \Sejunction A.
Proof.
  intros A B.
  intro h.
  (* [Sejunction] has two ctors with two fields each,
   * so [h] gives two same goals with different contexts:
   * - one with [a : A]    and [nb : \neg B],
   * - one with [na : \neg A] and [b : B].
   *)
  match h with | a nb | na b end.
  - ipso (nb \sej a).
  - ipso (b \sej na).
Qed.

Module decomposition. (* Sejunction.Law.decomposition *)

Module into. (* Sejunction.Law.decomposition.into *)

(* A sejunction is one of the two abjunctions: the left side without the
 * right, or the right side without the left.
 *)
(* Sejunction.Law.decomposition.into.abjunction *)
Theorem abjunction
  : \forall (A : \Prop) (B : \Prop),
      A \Sejunction B \Biconditional (A \Abjunction B) \Disjunction (B \Abjunction A).
Proof.
  intros A B.
  divide et impera.
  - intro h.
    match h with | a nb | na b end.
    + ipso ((a \abj nb) \disj _).
    + ipso (_ \disj (b \abj na)).
  - intro h.
    match h with | ab | ba end.
    + match ab with | a nb end.
      ipso (a \sej nb).
    + match ba with | b na end.
      ipso (na \sej b).
Qed.

End into. (* Sejunction.Law.decomposition.into *)

End decomposition. (* Sejunction.Law.decomposition *)

(* The textbook definition of exclusive disjunction, as a theorem: one of
 * the two holds, and not both.
 *)
(* Sejunction.Law.specification *)
Theorem specification
  : \forall (A : \Prop) (B : \Prop),
      A \Sejunction B \Biconditional (A \Disjunction B) \Conjunction (\neg (A \Conjunction B)).
Proof.
  intros A B.
  divide et impera.
  - intro h.
    match h with | a nb | na b end; divide et impera.
    + ipso (a \disj _).
    + apply \delta-reduction (\neg _) to nb |- *.
      apply \beta-reduction to nb |- *.
      intro ab.
      match ab with | _ b end.
      ipso (nb b).
    + ipso (_ \disj b).
    + apply \delta-reduction (\neg _) to na |- *.
      apply \beta-reduction to na |- *.
      intro ab.
      match ab with | a _ end.
      ipso (na a).
  - intro h.
    match h with | ab nab end.
    apply \delta-reduction (\neg _) to nab.
    apply \beta-reduction to nab.
    match ab with | a | b end.
    + let proof nb
        : \neg B
        := \fun (b : B) . nab (a \conj b).
      ipso (a \sej nb).
    + let proof na
        : \neg A
        := \fun (a : A) . nab (a \conj b).
      ipso (na \sej b).
Qed.

(* Sejunction.Law.congruence *)
Theorem congruence
  : \forall {A1 : \Prop} {A2 : \Prop} {B1 : \Prop} {B2 : \Prop},
      (A1 \Biconditional A2) -> (B1 \Biconditional B2)
        -> (A1 \Sejunction B1 \Biconditional A2 \Sejunction B2).
Proof.
  intros A1 A2 B1 B2.
  intro ea.
  intro eb.
  match ea with | a12 a21 end.
  match eb with | b12 b21 end.
  divide et impera; intro h.
  - match h with | a1 nb1 | na1 b1 end.
    + let proof nb2
        : \neg B2
        := nb1 \compose b21.
      ipso ((a12 a1) \sej nb2).
    + let proof na2
        : \neg A2
        := na1 \compose a21.
      ipso (na2 \sej (b12 b1)).
  - match h with | a2 nb2 | na2 b2 end.
    + let proof nb1
        : \neg B1
        := nb2 \compose b12.
      ipso ((a21 a2) \sej nb1).
    + let proof na1
        : \neg A1
        := na2 \compose a12.
      ipso (na1 \sej (b21 b2)).
Qed.

Module weakening. (* Sejunction.Law.weakening *)

Module to. (* Sejunction.Law.weakening.to *)

(* A sejunction is a disjunction that has forgotten which side fails. *)
(* Sejunction.Law.weakening.to.disjunction *)
Theorem disjunction
  : \forall {A : \Prop} {B : \Prop}, A \Sejunction B -> A \Disjunction B.
Proof.
  intros A B.
  intro h.
  match h with | a nb | na b end.
  - ipso (a \disj _).
  - ipso (_ \disj b).
Qed.

End to. (* Sejunction.Law.weakening.to *)

End weakening. (* Sejunction.Law.weakening *)

(* Two propositions are incompatible when they cannot both hold. A
 * sejunction is incompatible with the conjunction of its sides and with
 * their biconditional.
 *)

Module exclusion. (* Sejunction.Law.exclusion *)

(* Sejunction.Law.exclusion.conjunction *)
Theorem conjunction
  : \forall {A : \Prop} {B : \Prop}, A \Sejunction B -> \neg (A \Conjunction B).
Proof.
  intros A B.
  intro h.
  intro ab.
  match ab with | a b end.
  match h  with | _ nb | na _ end.
  - ipso (nb b).
  - ipso (na a).
Qed.

(* Sejunction.Law.exclusion.biconditional *)
Theorem biconditional
  : \forall {A : \Prop} {B : \Prop}, A \Sejunction B -> \neg (A \Biconditional B).
Proof.
  intros A B.
  intro h.
  intro e.
  match e with | ab ba end.
  match h with | a nb | na b end.
  - apply \delta-reduction (\neg _) to nb.
    apply \beta-reduction to nb.
    let proof b := ab a.
    let proof facto := nb b.
    ipso facto.
  - apply \delta-reduction (\neg _) to na.
    apply \beta-reduction to na.
    let proof a := ba b.
    let proof facto := na a.
    ipso facto.
Qed.

End exclusion. (* Sejunction.Law.exclusion *)

End Law. (* Sejunction.Law *)

End Sejunction. (* Sejunction *)

#[export]
Abbreviation Sejunction := Sejunction.T.

(* Makes [_\/_] and [\sej], declared in [Module Sejunction], usable in
 * every file that imports this one.
 *)
Export (notations) Sejunction.

(* The same incompatibility read from the biconditional's side belongs to
 * [Biconditional], but it can be stated only here, where [\Sejunction] is known. A
 * second module of that name carries it, and a file that imports this one
 * reads [Biconditional.Law.exclusion.sejunction].
 *)
Module Biconditional. (* Biconditional *)

Module Law. (* Biconditional.Law *)

Module exclusion. (* Biconditional.Law.exclusion *)

(* Biconditional.Law.exclusion.sejunction *)
Theorem sejunction
  : \forall {A : \Prop} {B : \Prop}, (A \Biconditional B) -> \neg (A \Sejunction B).
Proof.
  intros A B.
  intro e.
  match e with | ab ba end.
  intro h.
  match h with | a nb | na b end.
  - apply \delta-reduction (\neg _) to nb.
    apply \beta-reduction to nb.
    let proof b := ab a.
    let proof facto := nb b.
    ipso facto.
  - apply \delta-reduction (\neg _) to na.
    apply \beta-reduction to na.
    let proof a := ba b.
    let proof facto := na a.
    ipso facto.
Qed.

End exclusion. (* Biconditional.Law.exclusion *)

End Law. (* Biconditional.Law *)

End Biconditional. (* Biconditional *)
