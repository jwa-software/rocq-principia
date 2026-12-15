(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.Deduction.Conditional.
From Principia Require Import Core.Notations.

Module Combinator. (* Combinator *)

(* The identity combinator [I] returns its argument unchanged. *)
(* Combinator.identity *)
(* [\forall {A : \Universe}, A -> A] *)
Definition identity :=
  \fun {A : \Universe} (x : A) . x.

#[global]
Arguments identity : simpl never.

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

End Combinator. (* Combinator *)

(* [\identity x] returns [x]. [(\identity)] is the identity combinator itself. *)
#[global]
Notation "( \identity )" := Combinator.identity
  : principia_type_scope.
#[global]
Notation "\identity x" := (Combinator.identity x)
  (at level 10, x at level 9)
  : principia_type_scope.

(* [(f \compose g) x] is [f (g x)]. [(\compose)] is the composition combinator itself. *)
#[global]
Notation "( \compose )" := Combinator.compose
  : principia_type_scope.
#[global]
Notation "f \compose g" := (Combinator.compose f g)
  (at level 39, right associativity)
  : principia_type_scope.

(* [(\swap f) y x] is [f x y]. [(\swap)] is the permutation combinator itself. *)
#[global]
Notation "( \swap )" := Combinator.swap
  : principia_type_scope.
#[global]
Notation "\swap f" := (Combinator.swap f)
  (at level 10, f at level 9)
  : principia_type_scope.

(* [(f \compose.strong g) x] is [f x (g x)].
 * [(\compose.strong)] is the strong composition combinator itself.
 *)
#[global]
Notation "( \compose.strong )" := Combinator.compose.strong
  : principia_type_scope.
#[global]
Notation "f \compose.strong g" := (Combinator.compose.strong f g)
  (at level 39, right associativity)
  : principia_type_scope.
