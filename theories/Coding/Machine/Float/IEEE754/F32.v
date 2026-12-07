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
From Principia Require Import Types.Typeclass.Ordered.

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
(* [Type] *)
Definition Bits := U32.

Module width. (* F32.Format.width *)

(* F32.Format.width.exponent *)
(* [Nat.Fast] *)
Definition exponent := 1000%nat_fast.

Module significand. (* F32.Format.width.significand *)

(* F32.Format.width.significand.trailing *)
(* [Nat.Fast] *)
Definition trailing := 10111%nat_fast.

End significand. (* F32.Format.width.significand *)

End width. (* F32.Format.width *)

(* F32.Format.precision *)
(* [Nat.Fast] *)
Definition precision := 11000%nat_fast.

(* F32.Format.bias *)
(* [Nat.Fast] *)
Definition bias := 1111111%nat_fast.

Module exponent. (* F32.Format.exponent *)

(* F32.Format.exponent.maximum *)
(* [Bin.Signed] *)
Definition maximum := 1111111%b.

(* F32.Format.exponent.minimum *)
(* [Bin.Signed] *)
Definition minimum := (-1111110)%b.

Module maximum. (* F32.Format.exponent.maximum *)

(* F32.Format.exponent.maximum.specification *)
Theorem specification : exponent.maximum = bias.
Proof.
  quod idem est.
Qed.

End maximum. (* F32.Format.exponent.maximum *)

Module minimum. (* F32.Format.exponent.minimum *)

(* F32.Format.exponent.minimum.specification *)
Theorem specification : exponent.minimum = (1 - exponent.maximum)%b.
Proof.
  quod idem est.
Qed.

End minimum. (* F32.Format.exponent.minimum *)

End exponent. (* F32.Format.exponent *)

Module convert. (* F32.Format.convert *)

Module into. (* F32.Format.convert.into *)

Module nat0. (* F32.Format.convert.into.nat0 *)

(* F32.Format.convert.into.nat0.fast *)
(* [U32 -> Nat0.Fast] *)
Definition fast := U32.convert.into.nat0.fast.

End nat0. (* F32.Format.convert.into.nat0 *)

End into. (* F32.Format.convert.into *)

Module from. (* F32.Format.convert.from *)

Module nat0. (* F32.Format.convert.from.nat0 *)

(* F32.Format.convert.from.nat0.fast *)
(* [Nat0.Fast -> U32] *)
Definition fast := U32.convert.from.nat0.fast.

End nat0. (* F32.Format.convert.from.nat0 *)

End from. (* F32.Format.convert.from *)

End convert. (* F32.Format.convert *)

(* F32.Format.modulus *)
(* [Nat.Fast] *)
Definition modulus := U32.modulus.

Module precision. (* F32.Format.precision *)

(* F32.Format.precision.specification *)
Theorem specification : precision = (++ width.significand.trailing)%nat_fast.
Proof.
  quod idem est.
Qed.

End precision. (* F32.Format.precision *)

Module bias. (* F32.Format.bias *)

(* F32.Format.bias.specification *)
Theorem specification : (10 * (++ bias) = 10 ^ width.exponent)%nat_fast.
Proof.
  quod idem est.
Qed.

End bias. (* F32.Format.bias *)

Module modulus. (* F32.Format.modulus *)

(* F32.Format.modulus.specification *)
Theorem specification
  : modulus = (10 * 10 ^ width.exponent * 10 ^ width.significand.trailing)%nat_fast.
Proof.
  quod idem est.
Qed.

End modulus. (* F32.Format.modulus *)

Module conversion. (* F32.Format.conversion *)

(* F32.Format.conversion.boundedness *)
Definition boundedness := U32.conversion.boundedness.

(* F32.Format.conversion.reduction *)
Definition reduction := U32.conversion.reduction.

(* F32.Format.conversion.section *)
Definition section := U32.conversion.section.

End conversion. (* F32.Format.conversion *)

End Format. (* F32.Format *)

Include IEEE754.Theory Format.

Abbreviation F32 := T.

Instance F32_ordered
  : Ordered compare.totalOrder totalOrder.LessThan :=
  {| Ordered.transitivity  := comparison.totalOrder.transitivity
   ; Ordered.specification := comparison.totalOrder.specification
   ; Ordered.antisymmetry  := comparison.totalOrder.antisymmetry |}.

End F32. (* F32 *)

Abbreviation F32 := F32.T.

Existing Instance F32.F32_ordered.
