(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.Deduction.Biconditional.
From Principia Require Import Core.Deduction.Conditional.
From Principia Require Import Core.Notations.
From Principia Require Import Tactic.All.

#[local]
Unset Elimination Schemes.

Module Conjunction. (* Conjunction *)

(* Conjunction.T *)
Inductive T (A : \Prop) (B : \Prop) : \Prop :=
  | introduction : A -> B -> T A B.

#[global]
Arguments Conjunction.introduction {A} {B} a b.

#[export]
Abbreviation Conjunction := T.

#[global]
Notation "A /\ B" := (Conjunction A B)
  : principia_type_scope.

(* [A /\ B] spelled by name. *)
#[global]
Notation "A \Conjunction B" := (Conjunction A B) (only parsing)
  : principia_type_scope.
#[global]
Notation "( /\ )" := Conjunction (only parsing)
  : principia_type_scope.
#[global]
Notation "( \Conjunction )" := Conjunction (only parsing)
  : principia_type_scope.

(* [a \conj b] : [A \Conjunction B], from [a : A] and [b : B]. *)
#[global]
Notation "a \conj b" := (Conjunction.introduction a b)
  : principia_type_scope.
#[global]
Notation "( \conj )" := Conjunction.introduction (only parsing)
  : principia_type_scope.

Module Law. (* Conjunction.Law *)

(* Conjunction.Law.commutativity *)
Theorem commutativity
  : \forall {A : \Prop} {B : \Prop}, A \Conjunction B -> B \Conjunction A.
Proof.
  intros A B.
  intro h.
  match h with | a b end.
  (* [Conjunction] has one ctor with two fields,
   * so the goal splits into two goals: [|- B] and [|- A].
   *)
  divide et impera.
  - ipso b.
  - ipso a.
Qed.

(* Conjunction.Law.associativity *)
Theorem associativity
  : \forall (A : \Prop) (B : \Prop) (C : \Prop),
      (A \Conjunction B) \Conjunction C \Biconditional A \Conjunction (B \Conjunction C).
Proof.
  intros A B C.
  divide et impera.
  - intro h.
    match h  with | ab c end.
    match ab with | a b end.
    divide et impera.
    + ipso a.
    + divide et impera; ut supra.
  - intro h.
    match h  with | a bc end.
    match bc with | b c end.
    divide et impera.
    + divide et impera; ut supra.
    + ipso c.
Qed.

(* Currying: a proof from a pair is a proof from the first that returns a
 * proof from the second.
 *)
(* Conjunction.Law.currying *)
Theorem currying
  : \forall (A : \Prop) (B : \Prop) (C : \Prop),
      (A \Conjunction B -> C) \Biconditional (A -> B -> C).
Proof.
  intros A B C.
  divide et impera.
  - intro f.
    intro a.
    intro b.
    ipso (f (a \conj b)).
  - intro f.
    intro h.
    match h with | a b end.
    ipso (f a b).
Qed.

(* The universal property of [\Conjunction] as a product: a proof of [B \Conjunction C] from [A]
 * is a pair of proofs from [A], one of [B] and one of [C].
 *)
(* Conjunction.Law.universality *)
Theorem universality
  : \forall (A : \Prop) (B : \Prop) (C : \Prop),
      (A -> B \Conjunction C) \Biconditional (A -> B) \Conjunction (A -> C).
Proof.
  intros A B C.
  divide et impera.
  - intro f.
    divide et impera; intro a; match (f a) with | b c end; ut supra.
  - intro h.
    match h with | ab ac end.
    intro a.
    divide et impera.
    + ipso (ab a).
    + ipso (ac a).
Qed.

(* Conjunction.Law.congruence *)
Theorem congruence
  : \forall {A1 : \Prop} {A2 : \Prop} {B1 : \Prop} {B2 : \Prop},
      (A1 \Biconditional A2)
        -> (B1 \Biconditional B2)
        -> (A1 \Conjunction B1 \Biconditional A2 \Conjunction B2).
Proof.
  intros A1 A2 B1 B2.
  intros a b.
  match a with | a12 a21 end.
  match b with | b12 b21 end.
  (* [Biconditional] has one ctor with two fields, so the goal splits into two
   * goals: [|- A1 \Conjunction B1 -> A2 \Conjunction B2] and [|- A2 \Conjunction B2 -> A1
   * \Conjunction B1].
   *)
  divide et impera.
  - (* [h : A1 \Conjunction B1]: [|- A2 \Conjunction B2] *)
    intro h.
    match h with | a1 b1 end.
    (* The goal splits into [|- A2] and [|- B2]. *)
    divide et impera.
    + ipso (a12 a1).
    + ipso (b12 b1).
  - (* [h : A2 \Conjunction B2]: [|- A1 \Conjunction B1] *)
    intro h.
    match h with | a2 b2 end.
    (* The goal splits into [|- A1] and [|- B1]. *)
    divide et impera.
    + ipso (a21 a2).
    + ipso (b21 b2).
Qed.

End Law. (* Conjunction.Law *)

(* [Conjunction.Law.distributivity.over.disjunction] is stated in
 * [Core.Deduction.Disjunction], the lowest file that knows both connectives,
 * in a second module of this name.
 *)

End Conjunction. (* Conjunction *)

#[export]
Abbreviation Conjunction := Conjunction.T.

(* Makes [/\] and [\conj], declared in [Module Conjunction], usable in
 * every file that imports this one.
 *)
Export (notations) Conjunction.
