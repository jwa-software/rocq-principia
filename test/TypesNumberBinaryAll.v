(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* Guards [Principia.Types.Number.Binary.All] by importing that umbrella and nothing
 * else, so anything it fails to re-export is a build failure here. What
 * [Types.Number.All] forwards from it is guarded separately in
 * [TypesNumberAll.v].
 *)
From Principia Require Import Types.Number.Binary.All.
From Principia Require Import Types.Typeclass.Add.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Div.
From Principia Require Import Types.Typeclass.Modulo.
From Principia Require Import Types.Typeclass.Mul.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Sub.

Import Nat.Fast.Bits.

Example types_number_binary_all_delivers_types
  : Nat.Fast -> Nat0.Fast -> Bin.Signed -> Verum
  := fun (_ : Nat.Fast) (_ : Nat0.Fast) (_ : Bin.Signed) . \verum.

Example types_number_binary_all_delivers_bin_signed_notation
  : forall (x : Bin.Signed) (y : Bin.Signed) (z : Bin.Signed),
      ((x + y) + z = x + (y + z))%b
  := Bin.Signed.Law.addition.associativity.

Example types_number_binary_all_delivers_bin_signed_subtraction_notation
  : (11 - 1011)%b = (-1000)%b /\ ((1011 - 11) - 1)%b = 111%b
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_number_binary_all_delivers_bin_signed_distributivity
  : forall (x : Bin.Signed) (y : Bin.Signed) (z : Bin.Signed),
      (x * (y + z) = (x * y) + (x * z) /\ (y + z) * x = (y * x) + (z * x))%b
  := Bin.Signed.Law.multiplication.distributivity.over.addition.

Example types_number_binary_all_delivers_bin_signed_literal
  : (1011 + 1)%b = 1100%b
  := Identity.reflexivity _.

Example types_number_binary_all_delivers_bin_signed_literal_negative
  : ((-1011) + 1011)%b = 0%b
  := Identity.reflexivity _.

Example types_number_binary_all_delivers_bin_signed_multiplication_computes
  : ((-11) * 101)%b = (-1111)%b
  := Identity.reflexivity _.

Example types_number_binary_all_delivers_bin_signed_division_computes
  : ((-1011) /. 11%nat_fast)%b = (-11)%b
  := Identity.reflexivity _.

Example types_number_binary_all_delivers_bin_signed_modulo_computes
  : ((-111) %. 11%nat_fast)%b = (-1)%b
  := Identity.reflexivity _.

Example types_number_binary_all_delivers_bin_signed_conversion_modulo
  : forall (x : Bin.Signed) (d : Nat.Fast),
      Bin.Signed.convert.into.integer (Bin.Signed.modulo x d)
      = Integer.modulo (Bin.Signed.convert.into.integer x) (Nat.Fast.convert.into.nat d)
  := Bin.Signed.Law.conversion.modulo.

Example types_number_binary_all_delivers_bin_signed_division_floored_computes
  : Bin.Signed.divide.floored (-111)%b 11%nat_fast = (-11)%b
  := Identity.reflexivity _.

Example types_number_binary_all_delivers_bin_signed_modulo_floored_computes
  : Bin.Signed.modulo.floored (-111)%b 11%nat_fast = 10%nat0_fast
  := Identity.reflexivity _.

Example types_number_binary_all_delivers_bin_signed_conversion_division_floored
  : forall (x : Bin.Signed) (d : Nat.Fast),
      Bin.Signed.convert.into.integer (Bin.Signed.divide.floored x d)
      = Integer.divide.floored (Bin.Signed.convert.into.integer x) (Nat.Fast.convert.into.nat d)
  := Bin.Signed.Law.conversion.division.floored.

Example types_number_binary_all_delivers_bin_signed_conversion_modulo_floored
  : forall (x : Bin.Signed) (d : Nat.Fast),
      Nat0.Fast.convert.into.nat0 (Bin.Signed.modulo.floored x d)
      = Integer.modulo.floored (Bin.Signed.convert.into.integer x) (Nat.Fast.convert.into.nat d)
  := Bin.Signed.Law.conversion.modulo.floored.

Example types_number_binary_all_delivers_bin_signed_comparison
  : ((-1011)%b <=> 1011%b) = Comparison.Less
  := Identity.reflexivity _.

Example types_number_binary_all_delivers_bin_signed_maximum_computes
  : \max (-1011)%b 1011%b = 1011%b
  := Identity.reflexivity _.

Example types_number_binary_all_delivers_bin_signed_minimum_computes
  : \min (-1011)%b 1011%b = (-1011)%b
  := Identity.reflexivity _.

Example types_number_binary_all_delivers_narrowing_nat0_fast_retraction
  : forall (n : Nat0.Fast), Bin.Signed.convert.into.nat0.fast n = Some n
  := Bin.Signed.Law.narrowing.nat0.fast.retraction.

Example types_number_binary_all_delivers_narrowing_nat0_fast_specification
  : forall (x : Bin.Signed) (n : Nat0.Fast), Bin.Signed.convert.into.nat0.fast x = Some n <-> x = n
  := Bin.Signed.Law.narrowing.nat0.fast.specification.

Example types_number_binary_all_delivers_integer
  : Integer
  := Bin.Signed.convert.into.integer (-1011)%b.

Example types_number_binary_all_delivers_numeral
  : Literal.Signed
  := Bin.Signed.convert.into.numeral (-1011)%b.

Example types_number_binary_all_delivers_well_founded
  : forall (x : Bin.Signed), Accessible (Induced (<)%nat0_fast Bin.Signed.abs) x
  := fun (x : Bin.Signed) . WF.accessibility x.

Example types_number_binary_all_delivers_bin_signed_conversion_subtraction
  : forall (x : Bin.Signed) (y : Bin.Signed),
      Bin.Signed.convert.into.integer (x - y)%b
      = Integer.sub (Bin.Signed.convert.into.integer x) (Bin.Signed.convert.into.integer y)
  := Bin.Signed.Law.conversion.subtraction.

Example types_number_binary_all_delivers_bin_signed_conversion_reflexive_order
  : forall (x : Bin.Signed) (y : Bin.Signed),
      (x <= y)%b
      <-> Integer.LessThanOrEqualTo (Bin.Signed.convert.into.integer x)
        (Bin.Signed.convert.into.integer y)
  := Bin.Signed.Law.conversion.reflexive.order.

Example types_number_binary_all_delivers_bin_signed_conversion_minimum
  : forall (x : Bin.Signed) (y : Bin.Signed),
      Bin.Signed.convert.into.integer (\min x y)
      = \min (Bin.Signed.convert.into.integer x) (Bin.Signed.convert.into.integer y)
  := Ordered.Law.minimum.embedding Bin.Signed.convert.into.integer Bin.Signed.Law.conversion.order.

Example types_number_binary_all_delivers_bin_signed_conversion_maximum
  : forall (x : Bin.Signed) (y : Bin.Signed),
      Bin.Signed.convert.into.integer (\max x y)
      = \max (Bin.Signed.convert.into.integer x) (Bin.Signed.convert.into.integer y)
  := Ordered.Law.maximum.embedding Bin.Signed.convert.into.integer Bin.Signed.Law.conversion.order.

Example types_number_binary_all_delivers_bin_signed_conversion_comparison_equality
  : forall (x : Bin.Signed) (y : Bin.Signed),
      (x == y)
      = ((Bin.Signed.convert.into.integer x) == (Bin.Signed.convert.into.integer y))
  := Bin.Signed.Law.conversion.comparison.equality.

Example types_number_binary_all_delivers_bin_signed_conversion_magnitude
  : forall (x : Bin.Signed),
      Nat0.Fast.convert.into.nat0 (Bin.Signed.abs x)
        = Integer.abs (Bin.Signed.convert.into.integer x)
  := Bin.Signed.Law.conversion.magnitude.

Example types_number_binary_all_delivers_bin_signed_conversion_embedding
  : forall (n : Nat0.Fast),
      Bin.Signed.convert.into.integer (Bin.Signed.convert.from.nat0.fast n)
      = Integer.convert.from.nat0 (Nat0.Fast.convert.into.nat0 n)
  := Bin.Signed.Law.conversion.embedding.
