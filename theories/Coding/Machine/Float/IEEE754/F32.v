(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Coding.Machine.Float.IEEE754.
From Principia Require Import Coding.Machine.Unsigned.U32.
From Principia Require Import Core.All.
From Principia Require Import Types.Number.Binary.Bin.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat.Fast.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Number.Nat0.Fast.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.
From Principia Require Import Types.Typeclass.Increment.
From Principia Require Import Types.Typeclass.Into.
From Principia Require Import Types.Typeclass.Modulo.
From Principia Require Import Types.Typeclass.Mul.
From Principia Require Import Types.Typeclass.Negate.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Pow.
From Principia Require Import Types.Typeclass.Sub.

Import Nat.Fast.Bits.

(* IEEE 754 binary32: a sign bit, 8 exponent bits and 23 trailing significand
 * bits, held in a [U32]. In this file the numbers are written in binary
 * digits: [1000] is 8, [10111] is 23, [11000] is 24 and [1111111] is 127.
 *)

Module F32. (* F32 *)

(* binary32 as an [IEEE754.Format]. Its facts are closed computations, checked
 * by the kernel.
 *)
Module Format <: IEEE754.Format. (* F32.Format *)

(* F32.Format.Bits *)
(* [\Universe] *)
Definition Bits := U32.

Module width. (* F32.Format.width *)

(* F32.Format.width.exponent *)
(* [\Nat.Fast] *)
Definition exponent := 1000%nat_fast.

Module significand. (* F32.Format.width.significand *)

(* F32.Format.width.significand.trailing *)
(* [\Nat.Fast] *)
Definition trailing := 10111%nat_fast.

End significand. (* F32.Format.width.significand *)

End width. (* F32.Format.width *)

(* F32.Format.precision *)
(* [\Nat.Fast] *)
Definition precision := 11000%nat_fast.

(* F32.Format.bias *)
(* [\Nat.Fast] *)
Definition bias := 1111111%nat_fast.

Module exponent. (* F32.Format.exponent *)

(* F32.Format.exponent.maximum *)
(* [Bin.Signed] *)
Definition maximum := 1111111%b.

(* F32.Format.exponent.minimum *)
(* [Bin.Signed] *)
Definition minimum := (-1111110)%b.

End exponent. (* F32.Format.exponent *)

Module convert. (* F32.Format.convert *)

Module into. (* F32.Format.convert.into *)

Module nat0. (* F32.Format.convert.into.nat0 *)

(* F32.Format.convert.into.nat0.fast *)
(* [U32 -> \Nat0.Fast] *)
Definition fast := \fun (x : U32) . x \into \Nat0.Fast.

End nat0. (* F32.Format.convert.into.nat0 *)

End into. (* F32.Format.convert.into *)

Module from. (* F32.Format.convert.from *)

Module nat0. (* F32.Format.convert.from.nat0 *)

(* F32.Format.convert.from.nat0.fast *)
(* [\Nat0.Fast -> U32] *)
Definition fast := U32.convert.from.nat0.fast.

End nat0. (* F32.Format.convert.from.nat0 *)

End from. (* F32.Format.convert.from *)

End convert. (* F32.Format.convert *)

(* F32.Format.modulus *)
(* [\Nat.Fast] *)
Definition modulus := U32.modulus.

Module Law. (* F32.Format.Law *)

Module exponent. (* F32.Format.Law.exponent *)

Module maximum. (* F32.Format.Law.exponent.maximum *)

(* F32.Format.Law.exponent.maximum.specification *)
Theorem specification : exponent.maximum = (bias \into Bin.Signed).
Proof.
  quod idem est.
Qed.

End maximum. (* F32.Format.Law.exponent.maximum *)

Module minimum. (* F32.Format.Law.exponent.minimum *)

(* F32.Format.Law.exponent.minimum.specification *)
Theorem specification : exponent.minimum = (1 \sub exponent.maximum)%b.
Proof.
  quod idem est.
Qed.

End minimum. (* F32.Format.Law.exponent.minimum *)

End exponent. (* F32.Format.Law.exponent *)

Module precision. (* F32.Format.Law.precision *)

(* F32.Format.Law.precision.specification *)
Theorem specification : precision = (\increment width.significand.trailing).
Proof.
  quod idem est.
Qed.

End precision. (* F32.Format.Law.precision *)

Module bias. (* F32.Format.Law.bias *)

(* F32.Format.Law.bias.specification *)
Theorem specification : (10 \mul (\increment bias) = 10 \pow width.exponent)%nat_fast.
Proof.
  quod idem est.
Qed.

End bias. (* F32.Format.Law.bias *)

Module modulus. (* F32.Format.Law.modulus *)

(* F32.Format.Law.modulus.specification *)
Theorem specification
  : modulus = (10 \mul 10 \pow width.exponent \mul 10 \pow width.significand.trailing)%nat_fast.
Proof.
  quod idem est.
Qed.

End modulus. (* F32.Format.Law.modulus *)

Module conversion. (* F32.Format.Law.conversion *)

(* F32.Format.Law.conversion.boundedness *)
Theorem boundedness
  : \forall (x : Bits), (convert.into.nat0.fast x < (modulus \into \Nat0.Fast))%nat0_fast.
Proof.
  ipso U32.Law.conversion.boundedness.
Qed.

(* F32.Format.Law.conversion.reduction *)
Theorem reduction
  : \forall (n : \Nat0.Fast),
      convert.into.nat0.fast (convert.from.nat0.fast n) = (n \modulo modulus).
Proof.
  ipso U32.Law.conversion.reduction.
Qed.

(* F32.Format.Law.conversion.section *)
Theorem section
  : \forall (x : Bits), convert.from.nat0.fast (convert.into.nat0.fast x) = x.
Proof.
  ipso U32.Law.conversion.section.
Qed.

End conversion. (* F32.Format.Law.conversion *)

End Law. (* F32.Format.Law *)

End Format. (* F32.Format *)

Include IEEE754.Model Format.

#[export]
Abbreviation F32 := T.

Module hash. (* F32.hash *)

(* [x] read into a hasher as its bits, by [U32.hash.absorb]: [equal_to]
 * compares the bits, so [-0] and [+0] differ and a NaN equals itself.
 *)
(* F32.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> F32 -> S -> S] *)
Definition absorb := \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} (x : F32) (s : S) .
  match x with
  | introduction u => U32.hash.absorb u s
  end.

End hash. (* F32.hash *)

#[export]
Instance F32_comparable
  : Comparable F32 :=
  {| Setoid.Decidable.equal_to   := equal_to
   ; Setoid.Decidable.reflection := F32.Law.equality.reflection |}.

#[export]
Instance F32_hash
  : Hash F32 :=
  {| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

#[export]
Instance F32_ordered
  : Ordered totalOrder.LessThan :=
  {| Ordered.precedes      := totalOrder.less_than
   ; Ordered.reflection    := F32.Law.comparison.totalOrder.reflection
   ; Ordered.irreflexivity := F32.Law.comparison.totalOrder.irreflexivity
   ; Ordered.transitivity  := F32.Law.comparison.totalOrder.transitivity
   ; Ordered.trichotomy    := F32.Law.comparison.totalOrder.trichotomy |}.

End F32. (* F32 *)

#[export]
Abbreviation F32 := F32.T.

#[export]
Existing Instance F32.Bits_into_t.
#[export]
Existing Instance F32.Representation_into_t.
#[export]
Existing Instance F32.T_into_bits.
#[export]
Existing Instance F32.T_into_option_rational.
#[export]
Existing Instance F32.T_into_representation.
#[export]
Existing Instance F32.T_negate.
#[export]
Existing Instance F32.F32_comparable.
#[export]
Existing Instance F32.F32_hash.
#[export]
Existing Instance F32.F32_ordered.
