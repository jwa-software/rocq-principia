(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Coding.Machine.Float.IEEE754.
From Principia Require Import Coding.Machine.Unsigned.U64.
From Principia Require Import Core.All.
From Principia Require Import Relation.Closure.
From Principia Require Import Relation.Lattice.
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

(* IEEE 754 binary64: a sign bit, 11 exponent bits and 52 trailing significand
 * bits, held in a [U64]. In this file the numbers are written in binary
 * digits: [1011] is 11, [110100] is 52, [110101] is 53 and [1111111111] is
 * 1023.
 *)

Module F64. (* F64 *)

(* binary64 as an [IEEE754.Format]. Its facts are closed computations, checked
 * by the kernel.
 *)
Module Format <: IEEE754.Format. (* F64.Format *)

(* F64.Format.Bits *)
(* [\Universe] *)
Definition Bits := U64.

Module width. (* F64.Format.width *)

(* F64.Format.width.exponent *)
(* [\Nat.Fast] *)
Definition exponent := 1011%nat_fast.

Module significand. (* F64.Format.width.significand *)

(* F64.Format.width.significand.trailing *)
(* [\Nat.Fast] *)
Definition trailing := 110100%nat_fast.

End significand. (* F64.Format.width.significand *)

End width. (* F64.Format.width *)

(* F64.Format.precision *)
(* [\Nat.Fast] *)
Definition precision := 110101%nat_fast.

(* F64.Format.bias *)
(* [\Nat.Fast] *)
Definition bias := 1111111111%nat_fast.

Module exponent. (* F64.Format.exponent *)

(* F64.Format.exponent.maximum *)
(* [Bin.Signed] *)
Definition maximum := 1111111111%b.

(* F64.Format.exponent.minimum *)
(* [Bin.Signed] *)
Definition minimum := (-1111111110)%b.

End exponent. (* F64.Format.exponent *)

Module represent. (* F64.Format.represent *)

Module nat0. (* F64.Format.represent.nat0 *)

(* F64.Format.represent.nat0.fast *)
(* [U64 -> \Nat0.Fast] *)
Definition fast := \fun (x : U64) . x \into \Nat0.Fast.

End nat0. (* F64.Format.represent.nat0 *)

End represent. (* F64.Format.represent *)

Module interpret. (* F64.Format.interpret *)

Module nat0. (* F64.Format.interpret.nat0 *)

(* F64.Format.interpret.nat0.fast *)
(* [\Nat0.Fast -> U64] *)
Definition fast := U64.interpret.nat0.fast.

End nat0. (* F64.Format.interpret.nat0 *)

End interpret. (* F64.Format.interpret *)

(* F64.Format.modulus *)
(* [\Nat.Fast] *)
Definition modulus := U64.modulus.

Module Law. (* F64.Format.Law *)

Module exponent. (* F64.Format.Law.exponent *)

Module maximum. (* F64.Format.Law.exponent.maximum *)

(* F64.Format.Law.exponent.maximum.specification *)
Theorem specification : exponent.maximum = (bias \into Bin.Signed).
Proof.
  quod idem est.
Qed.

End maximum. (* F64.Format.Law.exponent.maximum *)

Module minimum. (* F64.Format.Law.exponent.minimum *)

(* F64.Format.Law.exponent.minimum.specification *)
Theorem specification : exponent.minimum = (1 \sub exponent.maximum)%b.
Proof.
  quod idem est.
Qed.

End minimum. (* F64.Format.Law.exponent.minimum *)

End exponent. (* F64.Format.Law.exponent *)

Module precision. (* F64.Format.Law.precision *)

(* F64.Format.Law.precision.specification *)
Theorem specification : precision = (\increment width.significand.trailing).
Proof.
  quod idem est.
Qed.

End precision. (* F64.Format.Law.precision *)

Module bias. (* F64.Format.Law.bias *)

(* F64.Format.Law.bias.specification *)
Theorem specification : (10 \mul (\increment bias) = 10 \pow width.exponent)%nat_fast.
Proof.
  quod idem est.
Qed.

End bias. (* F64.Format.Law.bias *)

Module modulus. (* F64.Format.Law.modulus *)

(* F64.Format.Law.modulus.specification *)
Theorem specification
  : modulus = (10 \mul 10 \pow width.exponent \mul 10 \pow width.significand.trailing)%nat_fast.
Proof.
  quod idem est.
Qed.

End modulus. (* F64.Format.Law.modulus *)

Module representation. (* F64.Format.Law.representation *)

(* F64.Format.Law.representation.boundedness *)
Theorem boundedness
  : \forall (x : Bits), (represent.nat0.fast x < (modulus \into \Nat0.Fast))%nat0_fast.
Proof.
  ipso U64.Law.conversion.boundedness.
Qed.

(* F64.Format.Law.representation.reduction *)
Theorem reduction
  : \forall (n : \Nat0.Fast),
      represent.nat0.fast (interpret.nat0.fast n) = (n \modulo modulus).
Proof.
  ipso U64.Law.interpretation.reduction.
Qed.

End representation. (* F64.Format.Law.representation *)

Module interpretation. (* F64.Format.Law.interpretation *)

(* F64.Format.Law.interpretation.section *)
Theorem section
  : \forall (x : Bits), interpret.nat0.fast (represent.nat0.fast x) = x.
Proof.
  ipso U64.Law.interpretation.section.
Qed.

End interpretation. (* F64.Format.Law.interpretation *)

End Law. (* F64.Format.Law *)

End Format. (* F64.Format *)

Include IEEE754.Model Format.

#[export]
Abbreviation F64 := T.

Module hash. (* F64.hash *)

(* [x] read into a hasher as its bits, by [U64.hash.absorb]: [equal_to]
 * compares the bits, so [-0] and [+0] differ and a NaN equals itself.
 *)
(* F64.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> F64 -> S -> S] *)
Definition absorb := \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} (x : F64) (s : S) .
  match x with
  | introduction u => U64.hash.absorb u s
  end.

End hash. (* F64.hash *)

#[export]
Instance F64_comparable
  : Comparable F64 :=
  {| Setoid.Decidable.equal_to   := equal_to
   ; Setoid.Decidable.reflection := F64.Law.equality.reflection |}.

#[export]
Instance F64_hash
  : Hash F64 :=
  {| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

#[export]
Instance F64_ordered
  : Ordered totalOrder.Proposition.LessThan :=
  {| Ordered.precedes      := totalOrder.less_than
   ; Ordered.reflection    := F64.Law.comparison.totalOrder.reflection
   ; Ordered.irreflexivity := F64.Law.comparison.totalOrder.irreflexivity
   ; Ordered.transitivity  := F64.Law.comparison.totalOrder.transitivity
   ; Ordered.trichotomy    := F64.Law.comparison.totalOrder.trichotomy |}.

End F64. (* F64 *)

#[export]
Abbreviation F64 := F64.T.

#[export]
Existing Instance F64.Bits_into_t.
#[export]
Existing Instance F64.Representation_into_t.
#[export]
Existing Instance F64.T_into_bits.
#[export]
Existing Instance F64.T_into_option_rational.
#[export]
Existing Instance F64.T_into_representation.
#[export]
Existing Instance F64.T_negate.
#[export]
Existing Instance F64.F64_comparable.
#[export]
Existing Instance F64.F64_hash.
#[export]
Existing Instance F64.F64_ordered.

#[export]
Instance F64_min_max_distributive_lattice
  : Lattice.Distributive (Closure.Reflexive F64.totalOrder.Proposition.LessThan) (\min) (\max) :=
  Ordered.Law.lattice.distributivity.
