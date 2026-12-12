(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Associative.
From Principia Require Import Algebra.Magma.
From Principia Require Import Algebra.Semi.Group.
From Principia Require Import Core.All.

(* The two projections of a pair of arguments: the left one answers the
 * first argument, the right one the second.
 *)
Module Projection. (* Projection *)

(* Projection.left *)
(* [\forall {L : \Universe} {R : \Universe}, L -> R -> L] *)
Definition left := \fun {L : \Universe} {R : \Universe} (a : L) (b : R) . a.

(* Projection.right *)
(* [\forall {L : \Universe} {R : \Universe}, L -> R -> R] *)
Definition right := \fun {L : \Universe} {R : \Universe} (a : L) (b : R) . b.

(* [a \left b] is [a], [a \right b] is [b]; [(\left)] and [(\right)] are the
 * projections by themselves.
 *)
#[global]
Notation "( \left )" := left
  : principia_type_scope.
#[global]
Notation "a \left b" := (left a b)
  (at level 40, left associativity)
  : principia_type_scope.
#[global]
Notation "( \right )" := right
  : principia_type_scope.
#[global]
Notation "a \right b" := (right a b)
  (at level 40, left associativity)
  : principia_type_scope.

Module Law. (* Projection.Law *)

Module left. (* Projection.Law.left *)

(* Projection.Law.left.associativity *)
Theorem associativity
  : \forall {A : \Universe} (a : A) (b : A) (c : A), (a \left b) \left c = a \left (b \left c).
Proof.
  intros A a b c.
  quod idem est.
Qed.

(* Projection.Law.left.idempotence *)
Theorem idempotence : \forall {A : \Universe} (a : A), a \left a = a.
Proof.
  intros A a.
  quod idem est.
Qed.

(* Taking the left argument is associative, so it is a semigroup on any type:
 * the left-zero semigroup. It is no instance, so that a semigroup whose
 * operation is not given is never taken for this one.
 *)
Module semi. (* Projection.Law.left.semi *)

(* Projection.Law.left.semi.group *)
Theorem group : \forall {A : \Universe}, Semi.Group (@Projection.left A A).
Proof.
  intros A.
  ipso
    ({| Semi.Group.associativity := {| Associative.associativity := @left.associativity A |} |}).
Qed.

End semi. (* Projection.Law.left.semi *)

End left. (* Projection.Law.left *)

Module right. (* Projection.Law.right *)

(* Projection.Law.right.associativity *)
Theorem associativity
  : \forall {A : \Universe} (a : A) (b : A) (c : A),
      (a \right b) \right c = a \right (b \right c).
Proof.
  intros A a b c.
  quod idem est.
Qed.

(* Projection.Law.right.idempotence *)
Theorem idempotence : \forall {A : \Universe} (a : A), a \right a = a.
Proof.
  intros A a.
  quod idem est.
Qed.

(* Taking the right argument is associative too: the right-zero semigroup. *)
Module semi. (* Projection.Law.right.semi *)

(* Projection.Law.right.semi.group *)
Theorem group : \forall {A : \Universe}, Semi.Group (@Projection.right A A).
Proof.
  intros A.
  ipso
    ({| Semi.Group.associativity := {| Associative.associativity := @right.associativity A |} |}).
Qed.

End semi. (* Projection.Law.right.semi *)

End right. (* Projection.Law.right *)

End Law. (* Projection.Law *)

End Projection. (* Projection *)

Export (notations) Projection.
