(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.Deduction.Biconditional.
From Principia Require Import Core.Deduction.Conditional.
From Principia Require Import Core.Deduction.Conjunction.
From Principia Require Import Core.Notations.
From Principia Require Import Tactic.All.

#[local]
Unset Elimination Schemes.

Module Disjunction. (* Disjunction *)

(* Disjunction.T *)
Inductive T (A : \Prop) (B : \Prop) : \Prop :=
  | introduction_left  : A -> T A B
  | introduction_right : B -> T A B.

(* The unused side is not determined by the argument. It comes from the
 * expected type, and a use that has none needs
 * [@Disjunction.introduction_left].
 *)
#[global]
Arguments Disjunction.introduction_left  {A} {B} a.
#[global]
Arguments Disjunction.introduction_right {A} {B} b.

#[export]
Abbreviation Disjunction := T.

#[global]
Notation "A \/ B" := (Disjunction A B)
  : principia_type_scope.

(* [A \/ B] spelled by name. *)
#[global]
Notation "A \Disjunction B" := (Disjunction A B) (only parsing)
  : principia_type_scope.
#[global]
Notation "( \/ )" := Disjunction (only parsing)
  : principia_type_scope.
#[global]
Notation "( \Disjunction )" := Disjunction (only parsing)
  : principia_type_scope.

(* [a \disj _] : [A \Disjunction B] from [a : A], and [_ \disj b] from [b : B]; the side
 * written [_] comes from the expected type.
 *)
#[global]
Notation "a \disj '_'" := (Disjunction.introduction_left a)
  : principia_type_scope.
#[global]
Notation "'_' \disj b" := (Disjunction.introduction_right b)
  : principia_type_scope.

Module Law. (* Disjunction.Law *)

(* Disjunction.Law.commutativity *)
Theorem commutativity
  : \forall {A : \Prop} {B : \Prop}, A \Disjunction B -> B \Disjunction A.
Proof.
  intros A B.
  intro h.
  (* [Disjunction] has two ctors, so [h] gives two same goals with different contexts;
   * - one with [a : A],
   * - one with [b : B].
   *)
  match h with | a | b end.
  - ipso (_ \disj a).
  - ipso (b \disj _).
Qed.

(* Disjunction.Law.associativity *)
Theorem associativity
  : \forall (A : \Prop) (B : \Prop) (C : \Prop),
        (A \Disjunction B) \Disjunction C \Biconditional A \Disjunction (B \Disjunction C).
Proof.
  intros A B C.
  divide et impera.
  - intro h.
    match h with | ab | c end.
    + match ab with | a | b end.
      * ipso (a \disj _).
      * ipso (_ \disj (b \disj _)).
    + ipso (_ \disj (_ \disj c)).
  - intro h.
    match h with | a | bc end.
    + ipso ((a \disj _) \disj _).
    + match bc with | b | c end.
      * ipso ((_ \disj b) \disj _).
      * ipso (_ \disj c).
Qed.

Module distributivity. (* Disjunction.Law.distributivity *)

Module over. (* Disjunction.Law.distributivity.over *)

(* Disjunction.Law.distributivity.over.conjunction *)
Theorem conjunction
  : \forall (A : \Prop) (B : \Prop) (C : \Prop),
        A \Disjunction (B \Conjunction C)
          \Biconditional (A \Disjunction B) \Conjunction (A \Disjunction C).
Proof.
  intros A B C.
  divide et impera.
  - intro h.
    match h with | a | bc end.
    + divide et impera.
      * ipso (a \disj _).
      * ipso (a \disj _).
    + match bc with | b c end.
      divide et impera.
      * ipso (_ \disj b).
      * ipso (_ \disj c).
  - intro h.
    match h  with | ab ac end.
    match ab with | a | b end.
    + ipso (a \disj _).
    + match ac with | a | c end.
      * ipso (a \disj _).
      * ipso (_ \disj (b \conj c)).
Qed.

End over. (* Disjunction.Law.distributivity.over *)

End distributivity. (* Disjunction.Law.distributivity *)

(* Disjunction.Law.universality *)
Theorem universality
  : \forall (A : \Prop) (B : \Prop) (C : \Prop),
        (A \Disjunction B -> C) \Biconditional (A -> C) \Conjunction (B -> C).
Proof.
  intros A B C.
  divide et impera.
  - intro f.
    divide et impera.
    + intro a.
      ipso (f (a \disj _)).
    + intro b.
      ipso (f (_ \disj b)).
  - intro h.
    match h with | ac bc end.
    intro ab.
    match ab with | a | b end.
    + ipso (ac a).
    + ipso (bc b).
Qed.

(* Disjunction.Law.congruence *)
Theorem congruence
  : \forall {A1 : \Prop} {A2 : \Prop} {B1 : \Prop} {B2 : \Prop},
      (A1 \Biconditional A2)
        -> (B1 \Biconditional B2)
        -> (A1 \Disjunction B1 \Biconditional A2 \Disjunction B2).
Proof.
  intros A1 A2 B1 B2.
  intro a.
  intro b.
  match a with | a12 a21 end.
  match b with | b12 b21 end.
  divide et impera; intro h.
  - (* [h : A1 \Disjunction B1]: [|- A2 \Disjunction B2] *)
    match h with | a1 | b1 end.
    + let proof a2 := a12 a1.
      ipso (a2 \disj _).
    + let proof b2 := b12 b1.
      ipso (_ \disj b2).
  - (* [h : A2 \Disjunction B2]: [|- A1 \Disjunction B1] *)
    match h with | a2 | b2 end.
    + let proof a1 := a21 a2.
      ipso (a1 \disj _).
    + let proof b1 := b21 b2.
      ipso (_ \disj b1).
Qed.

End Law. (* Disjunction.Law *)

End Disjunction. (* Disjunction *)

#[export]
Abbreviation Disjunction := Disjunction.T.

(* Makes [\/] and [\disj], declared in [Module Disjunction], usable in
 * every file that imports this one.
 *)
Export (notations) Disjunction.

Module Conjunction. (* Conjunction *)

Module Law. (* Conjunction.Law *)

Module distributivity. (* Conjunction.Law.distributivity *)

Module over. (* Conjunction.Law.distributivity.over *)

(* Conjunction.Law.distributivity.over.disjunction *)
Theorem disjunction
  : \forall (A : \Prop) (B : \Prop) (C : \Prop),
        A \Conjunction (B \Disjunction C)
          \Biconditional (A \Conjunction B) \Disjunction (A \Conjunction C).
Proof.
  intros A B C.
  divide et impera.
  - intro h.
    match h with | a bc end.
    match bc with | b | c end.
    + ipso ((a \conj b) \disj _).
    + ipso (_ \disj (a \conj c)).
  - intro h.
    match h with | ab | ac end.
    + match ab with | a b end.
      divide et impera.
      * ipso a.
      * ipso (b \disj _).
    + match ac with | a c end.
      divide et impera.
      * ipso a.
      * ipso (_ \disj c).
Qed.

End over. (* Conjunction.Law.distributivity.over *)

End distributivity. (* Conjunction.Law.distributivity *)

End Law. (* Conjunction.Law *)

End Conjunction. (* Conjunction *)
