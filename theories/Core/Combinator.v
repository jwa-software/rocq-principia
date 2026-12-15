(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.Deduction.Conditional.
From Principia Require Import Core.Identity.
From Principia Require Import Core.Notations.
From Principia Require Import Tactic.All.

Module Combinator. (* Combinator *)

(* The identity combinator [I] returns its argument unchanged. *)
(* Combinator.identity *)
(* [\forall {A : \Universe}, A -> A] *)
Definition identity :=
  \fun {A : \Universe} (x : A) . x.

#[global]
Arguments identity : simpl never.

(* [\identity x] returns [x]. [(\identity)] is the identity combinator itself. *)
#[global]
Notation "( \identity )" := identity
  : principia_type_scope.
#[global]
Notation "\identity x" := (identity x)
  (at level 10, x at level 9)
  : principia_type_scope.

(* The composition combinator [B] applies [g] to [x] and then [f] to the result. *)
(* Combinator.compose *)
(* [\forall {A : \Universe} {B : \Universe} {C : \Universe},
 *    (B -> C) -> (A -> B) -> (A -> C)]
 *)
Definition compose :=
  \fun {A : \Universe} {B : \Universe} {C : \Universe}
    (f : B -> C) (g : A -> B) .
    \fun (x : A) . f (g x).

#[global]
Arguments compose : simpl never.

(* [(f \compose g) x] is [f (g x)]. [(\compose)] is the composition combinator itself. *)
#[global]
Notation "( \compose )" := compose
  : principia_type_scope.
#[global]
Notation "f \compose g" := (compose f g)
  (at level 39, right associativity)
  : principia_type_scope.

(* The permutation combinator [C] takes a function [f] and returns
 * a function that accepts the first two arguments of [f] in reverse order.
 *)
(* Combinator.swap *)
(* [\forall {A : \Universe} {B : \Universe} {C : \Universe},
 *    (A -> B -> C) -> (B -> A -> C)]
 *)
Definition swap :=
  \fun {A : \Universe} {B : \Universe} {C : \Universe}
    (f : A -> B -> C) .
    \fun (y : B) (x : A) . f x y.

#[global]
Arguments swap : simpl never.

(* [(\swap f) y x] is [f x y]. [(\swap)] is the permutation combinator itself. *)
#[global]
Notation "( \swap )" := swap
  : principia_type_scope.
#[global]
Notation "\swap f" := (swap f)
  (at level 10, f at level 9)
  : principia_type_scope.

Module compose. (* Combinator.compose *)

(* The strong composition combinator [S] supplies the same [x] to
 * both [f] and [g], then applies [f x] to [g x].
 *)
(* Combinator.compose.strong *)
(* [\forall {A : \Universe} {B : \Universe} {C : \Universe},
 *    (A -> B -> C) -> (A -> B) -> (A -> C)]
 *)
Definition strong :=
  \fun {A : \Universe} {B : \Universe} {C : \Universe}
    (f : A -> B -> C) (g : A -> B) .
    \fun (x : A) . f x (g x).

#[global]
Arguments strong : simpl never.

End compose. (* Combinator.compose *)

(* [(f \compose.strong g) x] is [f x (g x)].
 * [(\compose.strong)] is the strong composition combinator itself.
 *)
#[global]
Notation "( \compose.strong )" := compose.strong
  : principia_type_scope.
#[global]
Notation "f \compose.strong g" := (compose.strong f g)
  (at level 39, right associativity)
  : principia_type_scope.

Module Law. (* Combinator.Law *)

Module composition. (* Combinator.Law.composition *)

(* Combinator.Law.composition.associativity *)
Theorem associativity
  : \forall {A : \Universe} {B : \Universe} {C : \Universe} {D : \Universe}
      (f : C -> D) (g : B -> C) (h : A -> B),
      (f \compose g) \compose h = f \compose (g \compose h).
Proof.
  intros A B C D f g h.
  quod idem est.
Qed.

Module left. (* Combinator.Law.composition.left *)

(* Combinator.Law.composition.left.identity *)
Theorem identity
  : \forall {A : \Universe} {B : \Universe} (f : A -> B), (\identity) \compose f = f.
Proof.
  intros A B f.
  quod idem est.
Qed.

End left. (* Combinator.Law.composition.left *)

Module right. (* Combinator.Law.composition.right *)

(* Combinator.Law.composition.right.identity *)
Theorem identity
  : \forall {A : \Universe} {B : \Universe} (f : A -> B), f \compose (\identity) = f.
Proof.
  intros A B f.
  quod idem est.
Qed.

End right. (* Combinator.Law.composition.right *)

End composition. (* Combinator.Law.composition *)

Module swapping. (* Combinator.Law.swapping *)

(* Combinator.Law.swapping.involution *)
Theorem involution
  : \forall {A : \Universe} {B : \Universe} {C : \Universe} (f : A -> B -> C),
      \swap (\swap f) = f.
Proof.
  intros A B C f.
  quod idem est.
Qed.

End swapping. (* Combinator.Law.swapping *)

End Law. (* Combinator.Law *)

End Combinator. (* Combinator *)

Export (notations) Combinator.
