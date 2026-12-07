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
From Principia Require Import Coding.Machine.Word.W64.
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

(* An unsigned integer of sixty-four bits: a [Word.W64] read as a number from 0
 * to 18446744073709551615 (2^64 - 1), its arithmetic wrapping modulo
 * 18446744073709551616 (2^64). In this file [1000000] is 64, written in binary
 * digits.
 *)

Module U64. (* U64 *)

(* Sixty-four bits as an [Unsigned.Width]: every field is that of [Word.W64].
 * [Unsigned.Theory] gives the type, its operations and their laws from these.
 *)
Module Width <: Unsigned.Width. (* U64.Width *)

(* U64.Width.Bits *)
Definition Bits := Word.W64.
(* U64.Width.bits *)
Definition bits := 1000000%nat_fast.
(* U64.Width.modulus *)
Definition modulus := Word.W64.modulus.

Module modulus. (* U64.Width.modulus *)

(* U64.Width.modulus.specification *)
Definition specification := Word.W64.modulus.specification.

End modulus. (* U64.Width.modulus *)

Module convert. (* U64.Width.convert *)

Module into. (* U64.Width.convert.into *)

Module nat0. (* U64.Width.convert.into.nat0 *)

(* U64.Width.convert.into.nat0.fast *)
Definition fast := Word.W64.convert.into.nat0.fast.

End nat0. (* U64.Width.convert.into.nat0 *)

End into. (* U64.Width.convert.into *)

Module from. (* U64.Width.convert.from *)

Module nat0. (* U64.Width.convert.from.nat0 *)

(* U64.Width.convert.from.nat0.fast *)
Definition fast := Word.W64.convert.from.nat0.fast.

End nat0. (* U64.Width.convert.from.nat0 *)

End from. (* U64.Width.convert.from *)

End convert. (* U64.Width.convert *)

Module shift. (* U64.Width.shift *)

(* U64.Width.shift.left *)
Definition left := Word.W64.shift.left.
(* U64.Width.shift.right *)
Definition right := Word.W64.shift.right.

End shift. (* U64.Width.shift *)

Module conversion. (* U64.Width.conversion *)

(* U64.Width.conversion.boundedness *)
Definition boundedness := Word.W64.conversion.nat0.fast.boundedness.
(* U64.Width.conversion.reduction *)
Definition reduction := Word.W64.conversion.nat0.fast.reduction.
(* U64.Width.conversion.section *)
Definition section := Word.W64.conversion.nat0.fast.section.

Module shifting. (* U64.Width.conversion.shifting *)

(* U64.Width.conversion.shifting.left *)
Definition left := Word.W64.conversion.nat0.fast.shifting.left.
(* U64.Width.conversion.shifting.right *)
Definition right := Word.W64.conversion.nat0.fast.shifting.right.

End shifting. (* U64.Width.conversion.shifting *)

End conversion. (* U64.Width.conversion *)

End Width. (* U64.Width *)

Include Unsigned.Theory Width.

Abbreviation U64 := T.

Notation "x + y" := (add x y) (only parsing)
  : principia_u64_scope.
Notation "x - y" := (sub x y) (only parsing)
  : principia_u64_scope.
Notation "- x" := (negate x)
  (at level 35, right associativity, only parsing)
  : principia_u64_scope.
Notation "x * y" := (mul x y) (only parsing)
  : principia_u64_scope.
Notation "x /. y" := (divide x y) (only parsing)
  : principia_u64_scope.
Notation "x %. y" := (modulo x y) (only parsing)
  : principia_u64_scope.
Notation "x < y" := (LessThan x y) (only parsing)
  : principia_u64_scope.
Notation "x <= y" := (LessThanOrEqualTo x y) (only parsing)
  : principia_u64_scope.
Notation "x > y" := (LessThan y x) (only parsing)
  : principia_u64_scope.
Notation "x >= y" := (LessThanOrEqualTo y x) (only parsing)
  : principia_u64_scope.
Notation "'(<)'" := LessThan (only parsing)
  : principia_u64_scope.
Notation "'(<=)'" := LessThanOrEqualTo (only parsing)
  : principia_u64_scope.

(* [U64 -> U64 -> Bool] *)
Abbreviation equal_to := (Ordered.equal_to compare).

(* [U64 -> U64 -> Bool] *)
Abbreviation less_than_or_equal_to := (Ordered.less_than_or_equal_to compare).

(* [U64 -> U64 -> Bool] *)
Abbreviation less_than := (Ordered.less_than compare).

(* [U64 -> U64 -> Bool] *)
Abbreviation greater_than_or_equal_to := (Ordered.greater_than_or_equal_to compare).

(* [U64 -> U64 -> Bool] *)
Abbreviation greater_than := (Ordered.greater_than compare).

(* [U64 -> U64 -> U64] *)
Abbreviation min := (Ordered.min compare).

(* [U64 -> U64 -> U64] *)
Abbreviation max := (Ordered.max compare).

Local Open Scope principia_u64_scope.

Instance U64_ordered
  : Ordered compare (<) :=
  {| Ordered.transitivity := @order.strict.transitivity
   ; Ordered.specification := comparison.specification
   ; Ordered.antisymmetry := comparison.antisymmetry |}.

End U64. (* U64 *)

Abbreviation U64 := U64.T.

Export (notations) U64.

(* A number of the type is written in decimal or hexadecimal under its
 * scope, [200%u64] or [0xFF%u64], and a closed one prints in decimal.
 *)
Number Notation U64.T U64.convert.from.numeral U64.convert.into.numeral
  : principia_u64_scope.

Bind Scope principia_u64_scope with U64.T.

(* A [U64] stands wherever a [Nat0.Fast] is expected, read as its value; the
 * conversion is printed where it happened.
 *)
Coercion U64.convert.into.nat0.fast : U64 >-> Nat0.Fast.
Add Printing Coercion U64.convert.into.nat0.fast.

Existing Instance U64.U64_ordered.

Instance U64_add_monoid
  : Monoid U64.add U64.Zero :=
  {| Monoid.semigroup :=
      {| Semi.Group.associativity := U64.addition.associativity |}
   ; Monoid.identity := U64.addition.identity |}.

Instance U64_mul_monoid
  : Monoid U64.mul U64.One :=
  {| Monoid.semigroup :=
      {| Semi.Group.associativity := U64.multiplication.associativity |}
   ; Monoid.identity := U64.multiplication.identity |}.

Instance U64_add_commutative
  : Commutative U64.add :=
  {| Commutative.commutativity := U64.addition.commutativity |}.

Instance U64_mul_commutative
  : Commutative U64.mul :=
  {| Commutative.commutativity := U64.multiplication.commutativity |}.

Instance U64_add_group
  : Group U64.add U64.Zero U64.negate :=
  {| Group.monoid := U64_add_monoid
   ; Group.inverse := U64.addition.inverse |}.

Instance U64_add_abelian_group
  : Group.Abelian U64.add U64.Zero U64.negate :=
  {| Group.Abelian.group := U64_add_group
   ; Group.Abelian.commutative := U64_add_commutative |}.

Instance U64_ring
  : Ring U64.add U64.Zero U64.negate U64.mul U64.One :=
  {| Ring.abelian_group := U64_add_abelian_group
   ; Ring.monoid := U64_mul_monoid
   ; Ring.distributivity := U64.multiplication.distributivity.over.addition |}.
