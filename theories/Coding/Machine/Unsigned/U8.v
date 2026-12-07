(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Commutative.
From Principia Require Import Algebra.Group.
From Principia Require Import Algebra.Monoid.
From Principia Require Import Algebra.Ring.
From Principia Require Import Algebra.Semi.Group.
From Principia Require Import Coding.Machine.Bit.
From Principia Require Import Coding.Machine.Byte.
From Principia Require Import Coding.Machine.Modular.
From Principia Require Import Coding.Machine.Unsigned.
From Principia Require Import Coding.Machine.Word.W8.
From Principia Require Import Core.All.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Literal.Literal.
From Principia Require Import Types.Number.Binary.Bin.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat.Fast.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Number.Nat0.Fast.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Ordered.

Import Nat.Fast.Bits.

Local Unset Elimination Schemes.

(* An unsigned integer of eight bits: a [Word.W8] read as a number from 0 to
 * 255 (2^8 - 1), its arithmetic wrapping modulo 256 (2^8). In this file
 * [1000] is 8, written in binary digits.
 *)

Module U8. (* U8 *)

(* Eight bits as an [Unsigned.Width]: every field is that of [Word.W8].
 * [Unsigned.Theory] gives the type, its operations and their laws from these.
 *)
Module Width <: Unsigned.Width. (* U8.Width *)

(* U8.Width.Bits *)
Definition Bits := Word.W8.
(* U8.Width.bits *)
Definition bits := 1000%nat_fast.
(* U8.Width.modulus *)
Definition modulus := Word.W8.modulus.

Module modulus. (* U8.Width.modulus *)

(* U8.Width.modulus.specification *)
Definition specification := Word.W8.modulus.specification.

End modulus. (* U8.Width.modulus *)

Module convert. (* U8.Width.convert *)

Module into. (* U8.Width.convert.into *)

Module nat0. (* U8.Width.convert.into.nat0 *)

(* U8.Width.convert.into.nat0.fast *)
Definition fast := Word.W8.convert.into.nat0.fast.

End nat0. (* U8.Width.convert.into.nat0 *)

End into. (* U8.Width.convert.into *)

Module from. (* U8.Width.convert.from *)

Module nat0. (* U8.Width.convert.from.nat0 *)

(* U8.Width.convert.from.nat0.fast *)
Definition fast := Word.W8.convert.from.nat0.fast.

End nat0. (* U8.Width.convert.from.nat0 *)

End from. (* U8.Width.convert.from *)

End convert. (* U8.Width.convert *)

Module shift. (* U8.Width.shift *)

(* U8.Width.shift.left *)
Definition left := Word.W8.shift.left.
(* U8.Width.shift.right *)
Definition right := Word.W8.shift.right.

End shift. (* U8.Width.shift *)

Module conversion. (* U8.Width.conversion *)

(* U8.Width.conversion.boundedness *)
Definition boundedness := Word.W8.conversion.nat0.fast.boundedness.
(* U8.Width.conversion.reduction *)
Definition reduction := Word.W8.conversion.nat0.fast.reduction.
(* U8.Width.conversion.section *)
Definition section := Word.W8.conversion.nat0.fast.section.

Module shifting. (* U8.Width.conversion.shifting *)

(* U8.Width.conversion.shifting.left *)
Definition left := Word.W8.conversion.nat0.fast.shifting.left.
(* U8.Width.conversion.shifting.right *)
Definition right := Word.W8.conversion.nat0.fast.shifting.right.

End shifting. (* U8.Width.conversion.shifting *)

End conversion. (* U8.Width.conversion *)

End Width. (* U8.Width *)

Include Unsigned.Theory Width.

Abbreviation U8 := T.

Notation "x + y" := (add x y) (only parsing)
  : principia_u8_scope.
Notation "x - y" := (sub x y) (only parsing)
  : principia_u8_scope.
Notation "- x" := (negate x)
  (at level 35, right associativity, only parsing)
  : principia_u8_scope.
Notation "x * y" := (mul x y) (only parsing)
  : principia_u8_scope.
Notation "x /. y" := (divide x y) (only parsing)
  : principia_u8_scope.
Notation "x %. y" := (modulo x y) (only parsing)
  : principia_u8_scope.
Notation "x < y" := (LessThan x y) (only parsing)
  : principia_u8_scope.
Notation "x <= y" := (LessThanOrEqualTo x y) (only parsing)
  : principia_u8_scope.
Notation "x > y" := (LessThan y x) (only parsing)
  : principia_u8_scope.
Notation "x >= y" := (LessThanOrEqualTo y x) (only parsing)
  : principia_u8_scope.
Notation "'(<)'" := LessThan (only parsing)
  : principia_u8_scope.
Notation "'(<=)'" := LessThanOrEqualTo (only parsing)
  : principia_u8_scope.

(* [U8 -> U8 -> Bool] *)
Abbreviation equal_to := (Ordered.equal_to compare).

(* [U8 -> U8 -> Bool] *)
Abbreviation less_than_or_equal_to := (Ordered.less_than_or_equal_to compare).

(* [U8 -> U8 -> Bool] *)
Abbreviation less_than := (Ordered.less_than compare).

(* [U8 -> U8 -> Bool] *)
Abbreviation greater_than_or_equal_to := (Ordered.greater_than_or_equal_to compare).

(* [U8 -> U8 -> Bool] *)
Abbreviation greater_than := (Ordered.greater_than compare).

(* [U8 -> U8 -> U8] *)
Abbreviation min := (Ordered.min compare).

(* [U8 -> U8 -> U8] *)
Abbreviation max := (Ordered.max compare).

Local Open Scope principia_u8_scope.

Instance U8_ordered
  : Ordered compare (<) :=
  {| Ordered.transitivity := @order.strict.transitivity
   ; Ordered.specification := comparison.specification
   ; Ordered.antisymmetry := comparison.antisymmetry |}.

End U8. (* U8 *)

Abbreviation U8 := U8.T.

Export (notations) U8.

(* A number of the type is written in decimal or hexadecimal under its
 * scope, [200%u8] or [0xFF%u8], and a closed one prints in decimal.
 *)
Number Notation U8.T U8.convert.from.numeral U8.convert.into.numeral
  : principia_u8_scope.

Bind Scope principia_u8_scope with U8.T.

(* A [U8] stands wherever a [Nat0.Fast] is expected, read as its value; the
 * conversion is printed where it happened.
 *)
Coercion U8.convert.into.nat0.fast : U8 >-> Nat0.Fast.
Add Printing Coercion U8.convert.into.nat0.fast.

Existing Instance U8.U8_ordered.

Instance U8_add_monoid
  : Monoid U8.add U8.Zero :=
  {| Monoid.semigroup :=
      {| Semi.Group.associativity := U8.addition.associativity |}
   ; Monoid.identity := U8.addition.identity |}.

Instance U8_mul_monoid
  : Monoid U8.mul U8.One :=
  {| Monoid.semigroup :=
      {| Semi.Group.associativity := U8.multiplication.associativity |}
   ; Monoid.identity := U8.multiplication.identity |}.

Instance U8_add_commutative
  : Commutative U8.add :=
  {| Commutative.commutativity := U8.addition.commutativity |}.

Instance U8_mul_commutative
  : Commutative U8.mul :=
  {| Commutative.commutativity := U8.multiplication.commutativity |}.

Instance U8_add_group
  : Group U8.add U8.Zero U8.negate :=
  {| Group.monoid := U8_add_monoid
   ; Group.inverse := U8.addition.inverse |}.

Instance U8_add_abelian_group
  : Group.Abelian U8.add U8.Zero U8.negate :=
  {| Group.Abelian.group := U8_add_group
   ; Group.Abelian.commutative := U8_add_commutative |}.

Instance U8_ring
  : Ring U8.add U8.Zero U8.negate U8.mul U8.One :=
  {| Ring.abelian_group := U8_add_abelian_group
   ; Ring.monoid := U8_mul_monoid
   ; Ring.distributivity := U8.multiplication.distributivity.over.addition |}.
