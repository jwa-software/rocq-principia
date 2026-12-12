(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Commutative.
From Principia Require Import Algebra.Ring.
From Principia Require Import Algebra.Semi.Field.
From Principia Require Import Algebra.Semi.Ring.
From Principia Require Import Core.All.

Module Field. (* Field *)

(* A commutative ring in which every value but [zero] has an inverse under
 * [mul]. As in [Semi.Field], [inverse] is a function on all of [A], and no
 * law speaks of its value at [zero].
 *)
(* Field.T *)
Class T {A : \Universe}
        (add : A -> A -> A) (zero : A) (negate : A -> A)
        (mul : A -> A -> A) (one : A) (inverse : A -> A)
        : \Prop :=
  { ring
    :: Ring add zero negate mul one
  ; commutativity
    :: Commutative mul
  ; inversion
    : \forall (x : A), \neg (x = zero) -> mul x (inverse x) = one
  ; nontriviality
    : \neg (zero = one) }.

#[global]
Hint Mode T ! - - - - - - : typeclass_instances.

#[export]
Abbreviation Field := T.

End Field. (* Field *)

#[export]
Abbreviation Field := Field.T.

#[export]
Existing Instance Field.ring.
#[export]
Existing Instance Field.commutativity.

(* Every field is a semifield, so the laws of [Semi.Field] hold in every
 * field.
 *)
#[export]
Instance Field_semifield
  : \forall {A : \Universe} {add : A -> A -> A} {zero : A} {negate : A -> A}
      {mul : A -> A -> A} {one : A} {inverse : A -> A},
      Field add zero negate mul one inverse -> Semi.Field add zero mul one inverse :=
  \fun {A : \Universe} {add : A -> A -> A} {zero : A} {negate : A -> A}
    {mul : A -> A -> A} {one : A} {inverse : A -> A} (F : Field add zero negate mul one inverse) .
    ({| Semi.Field.semi_ring      := Ring_semiring Field.ring
      ; Semi.Field.commutativity := Field.commutativity
      ; Semi.Field.inversion     := Field.inversion
      ; Semi.Field.nontriviality := Field.nontriviality |}).
