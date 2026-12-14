(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Group.
From Principia Require Import Algebra.Ring.
From Principia Require Import Coding.Machine.Bit.
From Principia Require Import Core.All.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Former.Assert.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Number.Binary.Bin.
From Principia Require Import Types.Number.Integer.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat.Fast.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Number.Nat0.Fast.
From Principia Require Import Types.Number.Rational.
From Principia Require Import Types.Typeclass.Add.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Div.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Increment.
From Principia Require Import Types.Typeclass.Into.
From Principia Require Import Types.Typeclass.Modulo.
From Principia Require Import Types.Typeclass.Mul.
From Principia Require Import Types.Typeclass.Negate.
From Principia Require Import Types.Typeclass.Not.
From Principia Require Import Types.Typeclass.Or.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Pow.
From Principia Require Import Types.Typeclass.Sub.
From Principia Require Import Types.Typeclass.Xor.

Import Nat.Fast.Bits.

#[local]
Unset Elimination Schemes.

(* A binary floating-point number of IEEE 754: a sign bit, a biased exponent
 * field of [w] bits and a trailing significand field of [t] bits, read as
 * zero, an infinity, a NaN or a finite value [m \mul 2^e].
 *)

(* The ten classes of IEEE 754's [class] operation, in its order. *)
Module Classification. (* IEEE754.Classification *)

(* IEEE754.Classification.T *)
Inductive T : \Universe :=
  | SignalingNaN      : T
  | QuietNaN          : T
  | NegativeInfinity  : T
  | NegativeNormal    : T
  | NegativeSubnormal : T
  | NegativeZero      : T
  | PositiveZero      : T
  | PositiveSubnormal : T
  | PositiveNormal    : T
  | PositiveInfinity  : T.

#[export]
Abbreviation Classification := T.

End Classification. (* IEEE754.Classification *)

#[export]
Abbreviation Classification := Classification.T.

(* IEEE 754's rounding-direction attributes that round to the nearest value. *)
Module Rounding. (* IEEE754.Rounding *)

(* IEEE754.Rounding.T *)
Inductive T : \Universe :=
  | TiesToEven : T
  | TiesToAway : T.

#[export]
Abbreviation Rounding := T.

End Rounding. (* IEEE754.Rounding *)

#[export]
Abbreviation Rounding := Rounding.T.

(* What a binary interchange format of IEEE 754 provides: the widths of its
 * fields, its precision, bias and exponent range, and its bits read as a
 * number below [modulus]. Each [Parameter] is a field that every format fills,
 * not an axiom.
 *)
Module Type Format. (* IEEE754.Format *)

(* IEEE754.Format.Bits *)
Parameter Inline Bits : \Universe.

Module width. (* IEEE754.Format.width *)

(* IEEE754.Format.width.exponent *)
Parameter Inline exponent : \Nat.Fast.

Module significand. (* IEEE754.Format.width.significand *)

(* IEEE754.Format.width.significand.trailing *)
Parameter Inline trailing : \Nat.Fast.

End significand. (* IEEE754.Format.width.significand *)

End width. (* IEEE754.Format.width *)

(* The number of significand bits, the leading one included. *)
(* IEEE754.Format.precision *)
Parameter Inline precision : \Nat.Fast.

(* IEEE754.Format.bias *)
Parameter Inline bias : \Nat.Fast.

Module exponent. (* IEEE754.Format.exponent *)

(* IEEE754.Format.exponent.maximum *)
Parameter Inline maximum : Bin.Signed.

(* IEEE754.Format.exponent.minimum *)
Parameter Inline minimum : Bin.Signed.

End exponent. (* IEEE754.Format.exponent *)

Module convert. (* IEEE754.Format.convert *)

Module into. (* IEEE754.Format.convert.into *)

Module nat0. (* IEEE754.Format.convert.into.nat0 *)

(* IEEE754.Format.convert.into.nat0.fast *)
Parameter Inline fast : Bits -> \Nat0.Fast.

End nat0. (* IEEE754.Format.convert.into.nat0 *)

End into. (* IEEE754.Format.convert.into *)

Module from. (* IEEE754.Format.convert.from *)

Module nat0. (* IEEE754.Format.convert.from.nat0 *)

(* IEEE754.Format.convert.from.nat0.fast *)
Parameter Inline fast : \Nat0.Fast -> Bits.

End nat0. (* IEEE754.Format.convert.from.nat0 *)

End from. (* IEEE754.Format.convert.from *)

End convert. (* IEEE754.Format.convert *)

(* The number of bit patterns. *)
(* IEEE754.Format.modulus *)
Parameter Inline modulus : \Nat.Fast.

Module Law. (* IEEE754.Format.Law *)

Module exponent. (* IEEE754.Format.Law.exponent *)

Module maximum. (* IEEE754.Format.Law.exponent.maximum *)

(* IEEE754.Format.Law.exponent.maximum.specification *)
Parameter specification : exponent.maximum = (bias \into Bin.Signed).

End maximum. (* IEEE754.Format.Law.exponent.maximum *)

Module minimum. (* IEEE754.Format.Law.exponent.minimum *)

(* IEEE754.Format.Law.exponent.minimum.specification *)
Parameter specification : exponent.minimum = (1 \sub exponent.maximum)%b.

End minimum. (* IEEE754.Format.Law.exponent.minimum *)

End exponent. (* IEEE754.Format.Law.exponent *)

Module precision. (* IEEE754.Format.Law.precision *)

(* IEEE754.Format.Law.precision.specification *)
Parameter specification : precision = (\increment width.significand.trailing).

End precision. (* IEEE754.Format.Law.precision *)

Module bias. (* IEEE754.Format.Law.bias *)

(* Twice one more than the bias is [2^w]. *)
(* IEEE754.Format.Law.bias.specification *)
Parameter specification : (10 \mul (\increment bias) = 10 \pow width.exponent)%nat_fast.

End bias. (* IEEE754.Format.Law.bias *)

Module modulus. (* IEEE754.Format.Law.modulus *)

(* A sign bit, [w] exponent bits and [t] trailing significand bits. *)
(* IEEE754.Format.Law.modulus.specification *)
Parameter specification
  : modulus = (10 \mul 10 \pow width.exponent \mul 10 \pow width.significand.trailing)%nat_fast.

End modulus. (* IEEE754.Format.Law.modulus *)

Module conversion. (* IEEE754.Format.Law.conversion *)

(* IEEE754.Format.Law.conversion.boundedness *)
Parameter boundedness
  : \forall (x : Bits), (convert.into.nat0.fast x < (modulus \into \Nat0.Fast))%nat0_fast.

(* IEEE754.Format.Law.conversion.reduction *)
Parameter reduction
  : \forall (n : \Nat0.Fast),
      convert.into.nat0.fast (convert.from.nat0.fast n) = (n \modulo modulus).

(* IEEE754.Format.Law.conversion.section *)
Parameter section
  : \forall (x : Bits), convert.from.nat0.fast (convert.into.nat0.fast x) = x.

End conversion. (* IEEE754.Format.Law.conversion *)

End Law. (* IEEE754.Format.Law *)

End Format. (* IEEE754.Format *)

(* [2^u] for a positive [u], and [1] otherwise. *)
(* IEEE754.scale *)
(* [Bin.Signed -> \Nat.Fast] *)
#[local]
Definition scale := \fun (u : Bin.Signed) .
  match u with
  | Bin.Signed.Positive r => (10 \pow r)%nat_fast
  | _                     => Nat.Fast.Unity
  end.

(* The value [(-1)^s \mul n / d \mul 2^e], the power of two in the numerator or the
 * denominator by the sign of [e].
 *)
(* IEEE754.value *)
(* [Bit -> \Nat0.Fast -> \Nat.Fast -> Bin.Signed -> \Rational] *)
Definition value := \fun (s : Bit) (n : \Nat0.Fast) (d : \Nat.Fast) (e : Bin.Signed) .
  let magnitude :=
    Rational.make
      ((((scale e \into \Nat0.Fast) \mul n) \into \Nat0) \into \Integer)
      ((scale (\negate e) \mul d) \into \Nat)
  in
  match s with
  | Bit.Zero => magnitude
  | Bit.One  => \negate magnitude
  end.

(* Laws of [Nat] stated for [Nat.Fast], which the proofs below share. *)
(* IEEE754.nat_fast_incrementation_specification *)
#[local]
Lemma nat_fast_incrementation_specification
  : \forall (b : \Nat.Fast), ((\increment b) = b \add Nat.Fast.Unity).
Proof.
  intro b.
  mutatis mutandis (\Nat.Fast -> \Nat) in |- *.
  leibniz (Nat.Law.addition.commutativity (&b \into \Nat) Nat.One) in |- *.
  quod idem est.
Qed.

(* IEEE754.nat_fast_addition_doubling *)
#[local]
Lemma nat_fast_addition_doubling : \forall (b : \Nat.Fast), (b \add b = b :: 0)%nat_fast.
Proof.
  intro b.
  mutatis mutandis (\Nat.Fast -> \Nat) in |- *.
  quod idem est.
Qed.

(* IEEE754.nat_fast_exponentiation_doubling *)
#[local]
Lemma nat_fast_exponentiation_doubling
  : \forall (l : \Nat.Fast),
      ((Nat.Fast.Unity :: 0) \pow (\increment l) = ((Nat.Fast.Unity :: 0) \pow l) :: 0)%nat_fast.
Proof.
  intro l.
  mutatis mutandis (\Nat.Fast -> \Nat) in |- *.
  quod idem est.
Qed.

(* IEEE754.nat_fast_exponentiation_order_extensivity *)
#[local]
Lemma nat_fast_exponentiation_order_extensivity
  : \forall (b : \Nat.Fast) (r : \Nat.Fast), (b <= b \pow r)%nat_fast.
Proof.
  intros b r.
  mutatis mutandis (\Nat.Fast -> \Nat) in |- *.
  let proof facto := Nat.Law.exponentiation.order.extensivity
    (&b \into \Nat) (&r \into \Nat).
  ipso facto.
Qed.

(* Laws of [Nat0] stated for [Nat0.Fast], which the proofs below share. *)
(* IEEE754.positive_injectivity *)
#[local]
Lemma positive_injectivity
  : \forall (x : \Nat.Fast) (y : \Nat.Fast), (x \into \Nat0.Fast) = (y \into \Nat0.Fast) -> x = y.
Proof.
  intros x y e.
  mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &e |- *.
  ipso (Nat0.Law.positive.injectivity &e).
Qed.

(* IEEE754.positive_order_positivity *)
#[local]
Lemma positive_order_positivity
  : \forall (x : \Nat.Fast), (0 < (x \into \Nat0.Fast))%nat0_fast.
Proof.
  intro x.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
  ipso (Nat0.Law.positive.order.positivity (&x \into \Nat)).
Qed.

(* IEEE754.incrementation_specification *)
#[local]
Lemma incrementation_specification
  : \forall (n : \Nat0.Fast), ((\increment n) = n \add 1)%nat0_fast.
Proof.
  intro n.
  mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
  leibniz
    -> (Nat0.Law.incrementation.specification (&n \into \Nat0)),
    -> (Nat0.Law.addition.commutativity 1%n0 (&n \into \Nat0))
    in |- *.
  quod idem est.
Qed.

(* IEEE754.incrementation_order_positivity *)
#[local]
Lemma incrementation_order_positivity : \forall (n : \Nat0.Fast), (0 < (\increment n))%nat0_fast.
Proof.
  intro n.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
  ipso (Nat0.Law.incrementation.order.positivity (&n \into \Nat0)).
Qed.

(* IEEE754.addition_right_order_extensivity *)
#[local]
Lemma addition_right_order_extensivity
  : \forall (m : \Nat0.Fast) (n : \Nat0.Fast), (n <= m \add n)%nat0_fast.
Proof.
  intros m n.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
  let proof facto := Nat0.Law.addition.right.order.extensivity
    (&m \into \Nat0) (&n \into \Nat0).
  ipso facto.
Qed.

(* IEEE754.addition_order_monotonicity *)
#[local]
Lemma addition_order_monotonicity
  : \forall (k : \Nat0.Fast) (m : \Nat0.Fast) (n : \Nat0.Fast),
      (m <= n -> k \add m <= k \add n)%nat0_fast.
Proof.
  intros k m n h.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in &h |- *.
  let proof facto := Nat0.Law.addition.order.monotonicity
    (&k \into \Nat0) (&m \into \Nat0)
    (&n \into \Nat0) &h.
  ipso facto.
Qed.

(* IEEE754.addition_order_cancellation *)
#[local]
Lemma addition_order_cancellation
  : \forall (k : \Nat0.Fast) (m : \Nat0.Fast) (n : \Nat0.Fast),
      (k \add m <= k \add n -> m <= n)%nat0_fast.
Proof.
  intros k m n h.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in &h |- *.
  let proof facto := Nat0.Law.addition.order.cancellation
    (&k \into \Nat0) (&m \into \Nat0)
    (&n \into \Nat0) &h.
  ipso facto.
Qed.

(* IEEE754.addition_order_accumulation *)
#[local]
Lemma addition_order_accumulation
  : \forall (a : \Nat0.Fast) (b : \Nat0.Fast) (c : \Nat0.Fast) (d : \Nat0.Fast),
      (a <= c -> b <= d -> a \add b <= c \add d)%nat0_fast.
Proof.
  intros a b c d h k.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in &h, &k |- *.
  let proof facto := Nat0.Law.addition.order.accumulation
    (&a \into \Nat0) (&b \into \Nat0)
    (&c \into \Nat0) (&d \into \Nat0) &h &k.
  ipso facto.
Qed.

(* IEEE754.addition_order_strict_monotonicity *)
#[local]
Lemma addition_order_strict_monotonicity
  : \forall (a : \Nat0.Fast) (b : \Nat0.Fast) (c : \Nat0.Fast) (d : \Nat0.Fast),
      (a <= c -> b < d -> a \add b < c \add d)%nat0_fast.
Proof.
  intros a b c d h k.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in &h, &k |- *.
  let proof right
    := Nat0.Law.addition.order.strict.monotonicity
        (&a \into \Nat0) (&b \into \Nat0)
        (&d \into \Nat0) &k.
  let proof left
    := Nat0.Law.addition.order.monotonicity
        (&d \into \Nat0) (&a \into \Nat0)
        (&c \into \Nat0) &h.
  leibniz
    -> (Nat0.Law.addition.commutativity
      (&d \into \Nat0) (&a \into \Nat0)),
    -> (Nat0.Law.addition.commutativity
      (&d \into \Nat0) (&c \into \Nat0))
    in &left.
  ipso (Closure.Reflexive.Law.right.absorption &right &left).
Qed.

(* IEEE754.order_strict_irreflexivity *)
#[local]
Lemma order_strict_irreflexivity : \forall (n : \Nat0.Fast), \neg (n < n)%nat0_fast.
Proof.
  intro n.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
  ipso (Nat0.Law.order.strict.irreflexivity (&n \into \Nat0)).
Qed.

(* IEEE754.order_succession *)
#[local]
Lemma order_succession
  : \forall (m : \Nat0.Fast) (n : \Nat0.Fast),
      (m < n -> m \add 1 <= n)%nat0_fast.
Proof.
  intros m n h.
  mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &h |- *.
  let proof facto := Nat0.Law.order.succession
    (&m \into \Nat0) (&n \into \Nat0) &h.
  ipso facto.
Qed.

(* IEEE754.subtraction_saturating_specification *)
#[local]
Lemma subtraction_saturating_specification
  : \forall (m : \Nat0.Fast) (n : \Nat0.Fast),
      (n <= m)%nat0_fast -> (n \add Nat0.Fast.sub.saturating m n = m).
Proof.
  intros m n h.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in &h |- *.
  ipso (Nat0.Law.subtraction.saturating.specification &h).
Qed.

(* IEEE754.subtraction_saturating_inversion_addition *)
#[local]
Lemma subtraction_saturating_inversion_addition
  : \forall (m : \Nat0.Fast) (n : \Nat0.Fast), Nat0.Fast.sub.saturating (m \add n) n = m.
Proof.
  intros m n.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
  let proof facto := Nat0.Law.subtraction.saturating.inversion.addition
    (&m \into \Nat0) (&n \into \Nat0).
  ipso facto.
Qed.

(* IEEE754.multiplication_interchange *)
#[local]
Lemma multiplication_interchange
  : \forall (a : \Nat0.Fast) (b : \Nat0.Fast) (c : \Nat0.Fast) (d : \Nat0.Fast),
      ((a \mul b) \mul (c \mul d) = (a \mul c) \mul (b \mul d)).
Proof.
  intros a b c d.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
  let proof facto := Nat0.Law.multiplication.interchange
    (&a \into \Nat0) (&b \into \Nat0)
    (&c \into \Nat0) (&d \into \Nat0).
  ipso facto.
Qed.

(* IEEE754.multiplication_left_doubling *)
#[local]
Lemma multiplication_left_doubling
  : \forall (n : \Nat0.Fast), (10 \mul n = n \add n)%nat0_fast.
Proof.
  intro n.
  mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
  ipso (Nat0.Law.multiplication.left.doubling (&n \into \Nat0)).
Qed.

(* IEEE754.multiplication_left_cancellation *)
#[local]
Lemma multiplication_left_cancellation
  : \forall (k : \Nat0.Fast) (m : \Nat0.Fast) (n : \Nat0.Fast),
      (0 < k)%nat0_fast -> (k \mul m = k \mul n) -> m = n.
Proof.
  intros k m n h e.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in &h, &e |- *.
  let proof facto := Nat0.Law.multiplication.left.cancellation
    (&k \into \Nat0) (&m \into \Nat0)
    (&n \into \Nat0) &h &e.
  ipso facto.
Qed.

(* IEEE754.multiplication_left_order_monotonicity *)
#[local]
Lemma multiplication_left_order_monotonicity
  : \forall (k : \Nat0.Fast) (m : \Nat0.Fast) (n : \Nat0.Fast),
      (m <= n -> k \mul m <= k \mul n)%nat0_fast.
Proof.
  intros k m n h.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in &h |- *.
  let proof facto := Nat0.Law.multiplication.left.order.monotonicity
    (&k \into \Nat0) (&m \into \Nat0)
    (&n \into \Nat0) &h.
  ipso facto.
Qed.

(* IEEE754.multiplication_left_order_cancellation *)
#[local]
Lemma multiplication_left_order_cancellation
  : \forall (k : \Nat0.Fast) (m : \Nat0.Fast) (n : \Nat0.Fast),
      (0 < k -> k \mul m <= k \mul n -> m <= n)%nat0_fast.
Proof.
  intros k m n h l.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in &h, &l |- *.
  let proof facto := Nat0.Law.multiplication.left.order.cancellation
    (&k \into \Nat0) (&m \into \Nat0)
    (&n \into \Nat0) &h &l.
  ipso facto.
Qed.

(* IEEE754.multiplication_left_order_strict_monotonicity *)
#[local]
Lemma multiplication_left_order_strict_monotonicity
  : \forall (k : \Nat0.Fast) (m : \Nat0.Fast) (n : \Nat0.Fast),
      (0 < k -> m < n -> k \mul m < k \mul n)%nat0_fast.
Proof.
  intros k m n h l.
  match &k with | | c end.
  - mutatis mutandis (\Nat0.Fast -> \Nat0) in &h.
    ex (Nat0.Law.order.strict.irreflexivity _ &h) quodlibet.
  - mutatis mutandis (\Nat0.Fast -> \Nat0) in &l |- *.
    let proof facto := Nat0.Law.multiplication.left.order.strict.monotonicity
      (&c \into \Nat) (&m \into \Nat0)
      (&n \into \Nat0) &l.
    ipso facto.
Qed.

(* IEEE754.multiplication_left_order_strict_cancellation *)
#[local]
Lemma multiplication_left_order_strict_cancellation
  : \forall (k : \Nat0.Fast) (m : \Nat0.Fast) (n : \Nat0.Fast),
      (k \mul m < k \mul n -> m < n)%nat0_fast.
Proof.
  intros k m n l.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in &l |- *.
  let proof facto := Nat0.Law.multiplication.left.order.strict.cancellation
    (&k \into \Nat0) (&m \into \Nat0)
    (&n \into \Nat0) &l.
  ipso facto.
Qed.

(* IEEE754.division_specification *)
#[local]
Lemma division_specification
  : \forall (n : \Nat0.Fast) (d : \Nat.Fast),
      (((n \div d) \mul (d \into \Nat0.Fast)) \add (n \modulo d) = n
      \Conjunction (n \modulo d) < (d \into \Nat0.Fast))%nat0_fast.
Proof.
  intros n d.
  match
    (Nat0.Law.division.specification (&n \into \Nat0)
      (&d \into \Nat))
    with | e l end.
  divide et impera.
  - mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    ipso &e.
  - mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    ipso &l.
Qed.

(* IEEE754.division_uniqueness *)
#[local]
Lemma division_uniqueness
  : \forall (n : \Nat0.Fast) (d : \Nat.Fast) (m : \Nat0.Fast) (r : \Nat0.Fast),
      ((m \mul (d \into \Nat0.Fast)) \add r = n \Conjunction r < (d \into \Nat0.Fast)
      -> (n \div d) = m \Conjunction (n \modulo d) = r)%nat0_fast.
Proof.
  intros n d m r h.
  match &h with | e l end.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in &e, &l.
  match
    (Nat0.Law.division.uniqueness
      (&n \into \Nat0) (&d \into \Nat)
      (&m \into \Nat0) (&r \into \Nat0) (&e \conj &l))
    with | q s end.
  divide et impera.
  - mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    ipso &q.
  - mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    ipso &s.
Qed.

(* IEEE754.division_characterization *)
#[local]
Lemma division_characterization
  : \forall (m : \Nat0.Fast) (n : \Nat0.Fast) (d : \Nat.Fast),
      (m \mul (d \into \Nat0.Fast) <= n \Biconditional m <= n \div d)%nat0_fast.
Proof.
  intros m n d.
  divide et impera;
    intro h;
    mutatis mutandis (\Nat0.Fast -> \Nat0) in &h |- *;
    let proof facto := modus aequans
      (Nat0.Law.division.characterization
        (&m \into \Nat0) (&n \into \Nat0)
        (&d \into \Nat)),
      &h;
    ipso facto.
Qed.

(* Laws of [Integer] stated for [Bin.Signed], which the proofs below share. *)
(* IEEE754.signed_addition_left_identity *)
#[local]
Lemma signed_addition_left_identity : \forall (x : Bin.Signed), (0 \add x = x)%b.
Proof.
  intro x.
  mutatis mutandis (Bin.Signed -> \Integer) in |- *.
  ipso (Integer.Law.addition.left.identity (&x \into \Integer)).
Qed.

(* IEEE754.signed_addition_inversion_subtraction *)
#[local]
Lemma signed_addition_inversion_subtraction
  : \forall (x : Bin.Signed) (y : Bin.Signed), ((x \sub y) \add y = x).
Proof.
  intros x y.
  mutatis mutandis (Bin.Signed -> \Integer) in |- *.
  let proof facto := Integer.Law.addition.inversion.subtraction
    (&x \into \Integer) (&y \into \Integer).
  ipso facto.
Qed.

(* IEEE754.signed_addition_order_monotonicity *)
#[local]
Lemma signed_addition_order_monotonicity
  : \forall (x : Bin.Signed) (y : Bin.Signed) (z : Bin.Signed), (y <= z -> x \add y <= x \add z)%b.
Proof.
  intros x y z h.
  mutatis mutandis (Bin.Signed -> \Integer) in &h |- *.
  let proof facto := Integer.Law.addition.order.monotonicity
    (&x \into \Integer) (&y \into \Integer)
    (&z \into \Integer) &h.
  ipso facto.
Qed.

(* IEEE754.signed_subtraction_specification *)
#[local]
Lemma signed_subtraction_specification
  : \forall (x : Bin.Signed) (y : Bin.Signed), (x \sub y = x \add (\negate) y).
Proof.
  intros x y.
  mutatis mutandis (Bin.Signed -> \Integer) in |- *.
  let proof facto := Integer.Law.subtraction.specification
    (&x \into \Integer) (&y \into \Integer).
  ipso facto.
Qed.

(* IEEE754.signed_subtraction_inversion_addition *)
#[local]
Lemma signed_subtraction_inversion_addition
  : \forall (x : Bin.Signed) (y : Bin.Signed), ((x \add y) \sub y = x).
Proof.
  intros x y.
  mutatis mutandis (Bin.Signed -> \Integer) in |- *.
  let proof facto := Integer.Law.subtraction.inversion.addition
    (&x \into \Integer) (&y \into \Integer).
  ipso facto.
Qed.

(* IEEE754.signed_subtraction_anticommutativity *)
#[local]
Lemma signed_subtraction_anticommutativity
  : \forall (x : Bin.Signed) (y : Bin.Signed), \negate (x \sub y) = (y \sub x).
Proof.
  intros x y.
  mutatis mutandis (Bin.Signed -> \Integer) in |- *.
  let proof facto := Integer.Law.subtraction.anticommutativity
    (&x \into \Integer) (&y \into \Integer).
  ipso facto.
Qed.

(* IEEE754.signed_order_strict_irreflexivity *)
#[local]
Lemma signed_order_strict_irreflexivity : \forall (x : Bin.Signed), \neg (x < x)%b.
Proof.
  intro x.
  mutatis mutandis (Bin.Signed -> \Integer) in |- *.
  ipso (Integer.Law.order.strict.irreflexivity (&x \into \Integer)).
Qed.

(* IEEE754.signed_order_sign_positivity *)
#[local]
Lemma signed_order_sign_positivity : \forall (p : \Nat.Fast), (0 < (p \into Bin.Signed))%b.
Proof.
  intro p.
  mutatis mutandis (Bin.Signed -> \Integer) in |- *.
  ipso (Integer.Law.order.sign.positivity (&p \into \Nat)).
Qed.

(* IEEE754.signed_order_sign_negativity *)
#[local]
Lemma signed_order_sign_negativity : \forall (p : \Nat.Fast), (Bin.Signed.Negative p < 0)%b.
Proof.
  intro p.
  mutatis mutandis (Bin.Signed -> \Integer) in |- *.
  ipso (Integer.Law.order.sign.negativity (&p \into \Nat)).
Qed.

(* IEEE754.signed_order_discreteness *)
#[local]
Lemma signed_order_discreteness
  : \forall (x : Bin.Signed) (y : Bin.Signed),
      (x < y \add 1 \Biconditional x <= y)%b.
Proof.
  intros x y.
  divide et impera;
    intro h;
    mutatis mutandis (Bin.Signed -> \Integer), (\Nat.Fast -> \Nat) in &h |- *;
    let proof facto := modus aequans
      (Integer.Law.order.discreteness
        (&x \into \Integer) (&y \into \Integer)),
      &h;
    ipso facto.
Qed.

(* IEEE754.signed_order_incrementation_specification *)
#[local]
Lemma signed_order_incrementation_specification
  : \forall (x : Bin.Signed) (y : Bin.Signed),
      (x < y \Biconditional x \add 1 <= y)%b.
Proof.
  intros x y.
  divide et impera;
    intro h;
    mutatis mutandis (Bin.Signed -> \Integer), (\Nat.Fast -> \Nat) in &h |- *;
    let proof facto := modus aequans
      (Integer.Law.order.incrementation.specification
        (&x \into \Integer) (&y \into \Integer)),
      &h;
    ipso facto.
Qed.

(* IEEE754.signed_order_subtraction_positivity *)
#[local]
Lemma signed_order_subtraction_positivity
  : \forall (x : Bin.Signed) (y : Bin.Signed), (x < y \Biconditional 0 < y \sub x)%b.
Proof.
  intros x y.
  divide et impera;
    intro h;
    mutatis mutandis (Bin.Signed -> \Integer) in &h |- *;
    let proof facto := modus aequans
      (Integer.Law.order.subtraction.positivity
        (&x \into \Integer) (&y \into \Integer)),
      &h;
    ipso facto.
Qed.

(* IEEE754.signed_order_subtraction_nonnegativity *)
#[local]
Lemma signed_order_subtraction_nonnegativity
  : \forall (x : Bin.Signed) (y : Bin.Signed), (x <= y \Biconditional 0 <= y \sub x)%b.
Proof.
  intros x y.
  divide et impera;
    intro h;
    mutatis mutandis (Bin.Signed -> \Integer) in &h |- *;
    let proof facto := modus aequans
      (Integer.Law.order.subtraction.nonnegativity
        (&x \into \Integer) (&y \into \Integer)),
      &h;
    ipso facto.
Qed.

(* IEEE754.signed_order_subtraction_left_monotonicity *)
#[local]
Lemma signed_order_subtraction_left_monotonicity
  : \forall (x : Bin.Signed) (y : Bin.Signed) (z : Bin.Signed), (y < z -> y \sub x < z \sub x)%b.
Proof.
  intros x y z h.
  mutatis mutandis (Bin.Signed -> \Integer) in &h |- *.
  let proof facto := Integer.Law.order.subtraction.left.monotonicity
    (&x \into \Integer) (&y \into \Integer)
    (&z \into \Integer) &h.
  ipso facto.
Qed.

(* IEEE754.signed_order_embedding_preservation *)
#[local]
Lemma signed_order_embedding_preservation
  : \forall (m : \Nat0.Fast) (n : \Nat0.Fast),
      (m < n)%nat0_fast
      \Biconditional ((m \into Bin.Signed) < (n \into Bin.Signed))%b.
Proof.
  intros m n.
  divide et impera;
    intro h;
    mutatis mutandis (Bin.Signed -> \Integer), (\Nat0.Fast -> \Nat0) in &h |- *;
    let proof facto := modus aequans
      (Integer.Law.order.embedding.preservation
        (&m \into \Nat0) (&n \into \Nat0)),
      &h;
    ipso facto.
Qed.

(* IEEE754.signed_comparison_right_translation *)
#[local]
Lemma signed_comparison_right_translation
  : \forall (x : Bin.Signed) (y : Bin.Signed) (z : Bin.Signed),
      ((x \add z) <=> (y \add z)) = (x <=> y).
Proof.
  intros x y z.
  mutatis mutandis (Bin.Signed -> \Integer) in |- *.
  let proof facto := Integer.Law.comparison.right.translation
    (&x \into \Integer) (&y \into \Integer)
    (&z \into \Integer).
  ipso facto.
Qed.

(* IEEE754.signed_order_strict_right_translation *)
#[local]
Lemma signed_order_strict_right_translation
  : \forall (x : Bin.Signed) (y : Bin.Signed) (z : Bin.Signed),
      ((x \add z) \precedes (y \add z)) = (x \precedes y).
Proof.
  intros x y z.
  lemma shift : \forall (m : Bin.Signed) (n : Bin.Signed),
      (m < n \Biconditional m \add z < n \add z)%b.
  {
    intros m n.
    let proof p := Ordered.Law.comparison.strict.specification &m &n.
    let proof q := Ordered.Law.comparison.strict.specification (&m \add &z) (&n \add &z).
    leibniz (signed_comparison_right_translation &m &n &z) in &q.
    divide et impera.
    - intro h.
      ipso (modus aequans &q, (modus aequans &p, &h)).
    - intro h.
      ipso (modus aequans &p, (modus aequans &q, &h)).
  }
  let proof facto
    : (x \precedes y) = ((x \add z) \precedes (y \add z))
    := Ordered.Law.order.strict.embedding (\fun (w : Bin.Signed) . (w \add z)) &shift &x &y.
  ipso (symm facto).
Qed.

(* Refutations that the proofs below share. *)
(* IEEE754.conjunction_left_absurdity *)
#[local]
Lemma conjunction_left_absurdity : \forall (A : \Prop), \neg (false = true \Conjunction A).
Proof.
  intro A.
  intro f.
  match &f with | g _ end.
  ex &g quodlibet.
Qed.

(* IEEE754.conjunction_right_absurdity *)
#[local]
Lemma conjunction_right_absurdity : \forall (A : \Prop), \neg (A \Conjunction false = true).
Proof.
  intro A.
  intro f.
  match &f with | _ g end.
  ex &g quodlibet.
Qed.

(* IEEE754.disjunction_exhaustion *)
#[local]
Lemma disjunction_exhaustion
  : \forall (a : \Prop) (b : \Prop) (c : \Prop) (d : \Prop),
      \neg a
        -> \neg b
        -> \neg c
        -> \neg d
        -> a \Disjunction b \Disjunction c \Disjunction d
        -> \forall (P : \Prop),
        P.
Proof.
  intros a b c d na nb nc nd hh P.
  match &hh with | ha | rest end.
  - ex (&na &ha) quodlibet.
  - match &rest with | hb | rest' end.
    + ex (&nb &hb) quodlibet.
    + match &rest' with | hc | hd end.
      * ex (&nc &hc) quodlibet.
      * ex (&nd &hd) quodlibet.
Qed.

(* What [Option.unwrap.or] of a guarded value can be. *)
(* IEEE754.option_unwrapping_or_guard *)
#[local]
Lemma option_unwrapping_or_guard
  : \forall (c : \Bool) (R : \Universe) (f : Assert c -> R) (d : R) (r : R),
      Option.unwrap.or d (Assert.guard c f) = r
        -> d = r \Disjunction \forsome (p : Assert c), f p = r.
Proof.
  intros c R f d r h.
  match &c with | | end.
  - ipso (_ \disj (Exists.introduction \verum &h)).
  - disj &h, _.
Qed.

Module scaling. (* IEEE754.scaling *)

(* IEEE754.scaling.power *)
#[local]
Lemma power
  : \forall (u : Bin.Signed),
      (scale u) \into \Nat0.Fast = (10 \pow Bin.Signed.ramp u)%nat0_fast.
Proof.
  intro u.
  match &u with | r | | r end; quod idem est.
Qed.

(* IEEE754.scaling.exponentiation *)
Theorem exponentiation
  : \forall (r : \Nat.Fast), scale (r \into Bin.Signed) = (10 \pow r)%nat_fast.
Proof.
  intro r.
  quod idem est.
Qed.

Module case. (* IEEE754.scaling.case *)

(* IEEE754.scaling.case.negative *)
Theorem negative : \forall (r : \Nat.Fast), scale (Bin.Signed.Negative r) = Nat.Fast.Unity.
Proof.
  intro r.
  quod idem est.
Qed.

(* IEEE754.scaling.case.zero *)
Theorem zero : scale Bin.Signed.Zero = Nat.Fast.Unity.
Proof.
  quod idem est.
Qed.

(* IEEE754.scaling.case.positive *)
Theorem positive : \forall (r : \Nat.Fast), scale (Bin.Signed.Positive r) = (10 \pow r)%nat_fast.
Proof.
  intro r.
  quod idem est.
Qed.

End case. (* IEEE754.scaling.case *)

Module addition. (* IEEE754.scaling.addition *)

Module nat0. (* IEEE754.scaling.addition.nat0 *)

(* IEEE754.scaling.addition.nat0.fast *)
Theorem fast
  : \forall (u : Bin.Signed) (v : Bin.Signed),
      ((scale (u \add v) \into \Nat0.Fast)
        \mul ((scale (\negate u) \into \Nat0.Fast) \mul (scale (\negate v) \into \Nat0.Fast))
      = (scale (\negate (u \add v)) \into \Nat0.Fast)
        \mul ((scale u \into \Nat0.Fast) \mul (scale v \into \Nat0.Fast)))%nat0_fast.
Proof.
  lemma signed_difference_specification
    : \forall (a : \Nat0.Fast) (b : \Nat0.Fast),
        (Bin.Signed.ramp (Bin.Signed.sub.nat0.fast a b) \add b
        = Bin.Signed.ramp (\negate (Bin.Signed.sub.nat0.fast a b)) \add a).
  {
    intros a b.
    mutatis mutandis (Bin.Signed -> \Integer), (\Nat0.Fast -> \Nat0) in |- *.
    let proof facto := Integer.Law.difference.nat0.specification
      (&a \into \Nat0) (&b \into \Nat0).
    ipso facto.
  }
  lemma exponentiation_addition_homomorphism
    : \forall (b : \Nat0.Fast) (i : \Nat0.Fast) (j : \Nat0.Fast),
        (b \pow (i \add j) = b \pow i \mul b \pow j).
  {
    intros b i j.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    let proof facto := Nat0.Law.exponentiation.addition.homomorphism
      (&b \into \Nat0) (&i \into \Nat0)
      (&j \into \Nat0).
    ipso facto.
  }
  intros u v.
  let proof balance
    := &signed_difference_specification
      (Bin.Signed.ramp &u \add Bin.Signed.ramp &v)
      (Bin.Signed.ramp (\negate &u) \add Bin.Signed.ramp (\negate &v)).
  leibniz?
    (scaling.power (&u \add &v)),
    (scaling.power (\negate &u)),
    (scaling.power (\negate &v)),
    (scaling.power (\negate (&u \add &v))),
    (scaling.power &u),
    (scaling.power &v),
    (&exponentiation_addition_homomorphism 10%nat0_fast
      (Bin.Signed.ramp (\negate &u)) (Bin.Signed.ramp (\negate &v))),
    (&exponentiation_addition_homomorphism 10%nat0_fast
      (Bin.Signed.ramp &u) (Bin.Signed.ramp &v)),
    (&exponentiation_addition_homomorphism 10%nat0_fast
      (Bin.Signed.ramp (&u \add &v))
      (Bin.Signed.ramp (\negate &u)
        \add Bin.Signed.ramp (\negate &v))),
    (&exponentiation_addition_homomorphism 10%nat0_fast
      (Bin.Signed.ramp (\negate (&u \add &v)))
      (Bin.Signed.ramp &u \add Bin.Signed.ramp &v))
    in |- *.
  ipso (congru (((\pow) 10%nat0_fast)), &balance).
Qed.

End nat0. (* IEEE754.scaling.addition.nat0 *)

End addition. (* IEEE754.scaling.addition *)

(* The powers of two of a sum and of its parts balance: [2^(u \add v)] is
 * [2^u \mul 2^v].
 *)
(* IEEE754.scaling.addition *)
#[local]
Lemma addition
  : \forall (u : Bin.Signed) (v : Bin.Signed),
      (scale (u \add v) \mul (scale (\negate u) \mul scale (\negate v))
      = scale (\negate (u \add v)) \mul (scale u \mul scale v))%nat_fast.
Proof.
  intros u v.
  lemma facto
    : (scale (&u \add &v)
          \mul (scale (\negate &u) \mul scale (\negate &v)))%nat_fast \into \Nat0.Fast
      = (scale (\negate (&u \add &v)) \mul (scale &u \mul scale &v))%nat_fast \into \Nat0.Fast.
  {
    lemma product
      : \forall (x : \Nat.Fast) (y : \Nat.Fast),
          (x \mul y) \into \Nat0.Fast = ((x \into \Nat0.Fast) \mul (y \into \Nat0.Fast)).
    {
      intros x y.
      quod idem est.
    }
    leibniz
      -> (&product (scale (&u \add &v))
        (scale (\negate &u) \mul scale (\negate &v))),
      -> (&product (scale (\negate &u)) (scale (\negate &v))),
      -> (&product (scale (\negate (&u \add &v))) (scale &u \mul scale &v)),
      -> (&product (scale &u) (scale &v))
      in |- *.
    ipso (scaling.addition.nat0.fast &u &v).
  }
  ipso (positive_injectivity _ _ &facto).
Qed.

(* IEEE754.scaling.negation *)
#[local]
Lemma negation
  : \forall (j : Bin.Signed), (0 <= j)%b -> scale (\negate j) = Nat.Fast.Unity.
Proof.
  intros j h.
  match &j with | r | | r end.
  - mutatis mutandis (Bin.Signed -> \Integer) in &h.
    ex
      (Integer.Law.order.strict.irreflexivity _
        (Closure.Reflexive.Law.left.absorption &h (Integer.Law.order.sign.negativity _)))
      quodlibet.
  - quod idem est.
  - quod idem est.
Qed.

(* IEEE754.scaling.difference *)
#[local]
Lemma difference
  : \forall (x : \Nat.Fast) (y : \Nat.Fast),
      (scale ((x \into Bin.Signed) \sub (y \into Bin.Signed)) \mul 10 \pow y
        = scale ((y \into Bin.Signed) \sub (x \into Bin.Signed)) \mul 10 \pow x)%nat_fast.
Proof.
  intros x y.
  lemma negation : \negate ((x \into Bin.Signed) \sub (y \into Bin.Signed))
    = ((y \into Bin.Signed) \sub (x \into Bin.Signed)).
  {
    mutatis mutandis (Bin.Signed -> \Integer) in |- *.
    ipso (Integer.Law.subtraction.anticommutativity _ _).
  }
  let proof a := scaling.addition ((&x \into Bin.Signed) \sub (&y \into Bin.Signed))
    (&y \into Bin.Signed).
  leibniz
    -> (signed_addition_inversion_subtraction (&x \into Bin.Signed) (&y \into Bin.Signed)),
    -> &negation
    in &a.
  match (Nat.Fast.Law.multiplication.identity
    (scale ((&x \into Bin.Signed) \sub (&y \into Bin.Signed)) \mul 10 \pow &y)%nat_fast) with
  | unit _
  end.
  leibniz
    -> (scaling.exponentiation &x),
    -> (scaling.exponentiation &y),
    -> (scaling.negation (&x \into Bin.Signed)
      (Closure.Reflexive.Law.inclusion _ _ (signed_order_sign_positivity &x))),
    -> (scaling.negation (&y \into Bin.Signed)
      (Closure.Reflexive.Law.inclusion _ _ (signed_order_sign_positivity &y))),
    -> &unit
    in &a.
  match (Nat.Fast.Law.multiplication.identity
    (scale ((&y \into Bin.Signed) \sub (&x \into Bin.Signed)))) with
  | _ right
  end.
  leibniz &right in &a.
  leibniz
    -> (Nat.Fast.Law.multiplication.commutativity
      (scale ((&y \into Bin.Signed) \sub (&x \into Bin.Signed)))
      (10 \pow &x)%nat_fast),
    -> &a
    in |- *.
  quod idem est.
Qed.

End scaling. (* IEEE754.scaling *)

Module exponent. (* IEEE754.exponent *)

(* With [a < x <= 2a], [d < y <= 2d] and [s \mul y = t \mul x], the fraction
 * [t \mul a / (s \mul d)] lies in [ [1/2, 1) ] when [y \mul a < x \mul d] and in [ [1, 2) ]
 * otherwise.
 *)
(* IEEE754.exponent.estimation *)
#[local]
Lemma estimation
  : \forall (a : \Nat.Fast) (d : \Nat.Fast) (x : \Nat.Fast) (y : \Nat.Fast)
      (s : \Nat.Fast) (t : \Nat.Fast),
      ((s \into \Nat0.Fast) \mul (y \into \Nat0.Fast)
        = (t \into \Nat0.Fast) \mul (x \into \Nat0.Fast))
      -> ((a \into \Nat0.Fast) < (x \into \Nat0.Fast))%nat0_fast
      -> ((x \into \Nat0.Fast) <= 10 \mul (a \into \Nat0.Fast))%nat0_fast
      -> ((d \into \Nat0.Fast) < (y \into \Nat0.Fast))%nat0_fast
      -> ((y \into \Nat0.Fast) <= 10 \mul (d \into \Nat0.Fast))%nat0_fast
      -> (((y \into \Nat0.Fast) \mul (a \into \Nat0.Fast)
        < (x \into \Nat0.Fast) \mul (d \into \Nat0.Fast))%nat0_fast
          -> ((s \into \Nat0.Fast) \mul (d \into \Nat0.Fast)
            <= 10 \mul ((t \into \Nat0.Fast) \mul (a \into \Nat0.Fast)))%nat0_fast
            \Conjunction ((t \into \Nat0.Fast) \mul (a \into \Nat0.Fast)
                          < (s \into \Nat0.Fast) \mul (d \into \Nat0.Fast))%nat0_fast)
        \Conjunction (((x \into \Nat0.Fast) \mul (d \into \Nat0.Fast)
          <= (y \into \Nat0.Fast) \mul (a \into \Nat0.Fast))%nat0_fast
                      -> ((s \into \Nat0.Fast) \mul (d \into \Nat0.Fast)
                        <= (t \into \Nat0.Fast) \mul (a \into \Nat0.Fast))%nat0_fast
                        \Conjunction ((t \into \Nat0.Fast) \mul (a \into \Nat0.Fast)
                                      < 10
                                        \mul ((s \into \Nat0.Fast) \mul (d \into \Nat0.Fast)))%nat0_fast).
Proof.
  lemma multiplication_left_commutativity
    : \forall (a : \Nat0.Fast) (b : \Nat0.Fast) (c : \Nat0.Fast),
        (a \mul (b \mul c) = b \mul (a \mul c)).
  {
    intros a b c.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    let proof facto := Nat0.Law.multiplication.left.commutativity
      (&a \into \Nat0) (&b \into \Nat0)
      (&c \into \Nat0).
    ipso facto.
  }
  intros a d x y s t identity a_below a_above d_below d_above.
  let proof positive_y := positive_order_positivity &y.
  let proof positive_t := positive_order_positivity &t.
  lemma shifted
    : \forall (z : \Nat0.Fast),
        ((&y \into \Nat0.Fast) \mul ((&s \into \Nat0.Fast) \mul z)
        = (&t \into \Nat0.Fast) \mul ((&x \into \Nat0.Fast) \mul z)).
  {
    intro z.
    leibniz?
      (Nat0.Fast.Law.multiplication.associativity
        (&y \into \Nat0.Fast) (&s \into \Nat0.Fast) &z),
      (Nat0.Fast.Law.multiplication.commutativity (&y \into \Nat0.Fast) (&s \into \Nat0.Fast)),
      &identity,
      (Nat0.Fast.Law.multiplication.associativity (&t \into \Nat0.Fast) (&x \into \Nat0.Fast)
        &z)
      in |- *.
    quod idem est.
  }
  divide et impera.
  - intro less.
    divide et impera.
    + lemma raised
        : ((&y \into \Nat0.Fast) \mul ((&s \into \Nat0.Fast) \mul (&d \into \Nat0.Fast))
          <= (&y \into \Nat0.Fast)
            \mul (10%nat0_fast
              \mul ((&t \into \Nat0.Fast) \mul (&a \into \Nat0.Fast))))%nat0_fast.
      {
        leibniz
          -> (&shifted (&d \into \Nat0.Fast)),
          -> (&multiplication_left_commutativity
            (&y \into \Nat0.Fast) 10%nat0_fast
            ((&t \into \Nat0.Fast) \mul (&a \into \Nat0.Fast))),
          -> (&multiplication_left_commutativity
            (&y \into \Nat0.Fast) (&t \into \Nat0.Fast) (&a \into \Nat0.Fast)),
          -> (&multiplication_left_commutativity
            10%nat0_fast (&t \into \Nat0.Fast)
            ((&y \into \Nat0.Fast) \mul (&a \into \Nat0.Fast)))
          in |- *.
        let proof first
          := multiplication_left_order_monotonicity (&d \into \Nat0.Fast) _ _ &a_above.
        leibniz
          -> (Nat0.Fast.Law.multiplication.commutativity (&d \into \Nat0.Fast)
            (&x \into \Nat0.Fast)),
          -> (Nat0.Fast.Law.multiplication.commutativity
            (&d \into \Nat0.Fast)
            (10%nat0_fast \mul (&a \into \Nat0.Fast))%nat0_fast)
          in &first.
        let proof second
          := multiplication_left_order_strict_monotonicity
            (10%nat0_fast \mul (&a \into \Nat0.Fast))%nat0_fast _ _
            (positive_order_positivity (10 \mul &a)%nat_fast) &d_below.
        leibniz
          -> (Nat0.Fast.Law.multiplication.associativity
            10%nat0_fast (&a \into \Nat0.Fast) (&y \into \Nat0.Fast)),
          -> (Nat0.Fast.Law.multiplication.commutativity (&a \into \Nat0.Fast)
            (&y \into \Nat0.Fast))
          in &second.
        ipso
          (multiplication_left_order_monotonicity (&t \into \Nat0.Fast) _ _
            (Closure.Reflexive.Law.inclusion _ _
              (Closure.Reflexive.Law.left.absorption &first &second))).
      }
      ipso (multiplication_left_order_cancellation _ _ _ &positive_y &raised).
    + lemma raised
        : ((&y \into \Nat0.Fast) \mul ((&t \into \Nat0.Fast) \mul (&a \into \Nat0.Fast))
          < (&y \into \Nat0.Fast)
            \mul ((&s \into \Nat0.Fast) \mul (&d \into \Nat0.Fast)))%nat0_fast.
      {
        leibniz
          -> (&shifted (&d \into \Nat0.Fast)),
          -> (&multiplication_left_commutativity
            (&y \into \Nat0.Fast) (&t \into \Nat0.Fast) (&a \into \Nat0.Fast))
          in |- *.
        ipso
          (multiplication_left_order_strict_monotonicity
            (&t \into \Nat0.Fast) _ _ &positive_t &less).
      }
      ipso (multiplication_left_order_strict_cancellation _ _ _ &raised).
  - intro more.
    divide et impera.
    + lemma raised
        : ((&y \into \Nat0.Fast) \mul ((&s \into \Nat0.Fast) \mul (&d \into \Nat0.Fast))
          <= (&y \into \Nat0.Fast)
            \mul ((&t \into \Nat0.Fast) \mul (&a \into \Nat0.Fast)))%nat0_fast.
      {
        leibniz
          -> (&shifted (&d \into \Nat0.Fast)),
          -> (&multiplication_left_commutativity
            (&y \into \Nat0.Fast) (&t \into \Nat0.Fast) (&a \into \Nat0.Fast))
          in |- *.
        ipso (multiplication_left_order_monotonicity (&t \into \Nat0.Fast) _ _ &more).
      }
      ipso (multiplication_left_order_cancellation _ _ _ &positive_y &raised).
    + lemma raised
        : ((&y \into \Nat0.Fast) \mul ((&t \into \Nat0.Fast) \mul (&a \into \Nat0.Fast))
          < (&y \into \Nat0.Fast)
            \mul (10%nat0_fast
              \mul ((&s \into \Nat0.Fast) \mul (&d \into \Nat0.Fast))))%nat0_fast.
      {
        leibniz
          -> (&multiplication_left_commutativity
            (&y \into \Nat0.Fast) (&t \into \Nat0.Fast) (&a \into \Nat0.Fast)),
          -> (&multiplication_left_commutativity
            (&y \into \Nat0.Fast) 10%nat0_fast
            ((&s \into \Nat0.Fast) \mul (&d \into \Nat0.Fast))),
          -> (&shifted (&d \into \Nat0.Fast)),
          -> (&multiplication_left_commutativity
            10%nat0_fast (&t \into \Nat0.Fast)
            ((&x \into \Nat0.Fast) \mul (&d \into \Nat0.Fast)))
          in |- *.
        let proof first
          := multiplication_left_order_strict_monotonicity
            (&y \into \Nat0.Fast) _ _ &positive_y &a_below.
        let proof second
          := multiplication_left_order_monotonicity (&x \into \Nat0.Fast) _ _ &d_above.
        leibniz
          -> (Nat0.Fast.Law.multiplication.commutativity (&x \into \Nat0.Fast)
            (&y \into \Nat0.Fast)),
          -> (&multiplication_left_commutativity
            (&x \into \Nat0.Fast) 10%nat0_fast (&d \into \Nat0.Fast))
          in &second.
        ipso
          (multiplication_left_order_strict_monotonicity (&t \into \Nat0.Fast) _ _
            &positive_t (Closure.Reflexive.Law.right.absorption &first &second)).
      }
      ipso (multiplication_left_order_strict_cancellation _ _ _ &raised).
Qed.

End exponent. (* IEEE754.exponent *)

(* A [Rational.make] of binary numbers compares as the cross products do. *)
Module fraction. (* IEEE754.fraction *)

(* IEEE754.fraction.embedding *)
#[local]
Lemma embedding
  : \forall (u : \Nat0.Fast) (v : \Nat.Fast),
      (((u \into \Nat0) \into \Integer) \mul ((v \into \Nat) \into \Integer))
      = (((u \mul (v \into \Nat0.Fast)) \into \Nat0) \into \Integer).
Proof.
  intros u v.
  match &u with | | p end.
  - quod idem est.
  - euclid ((((&p \into \Nat0.Fast) \into \Nat0) \into \Integer) \mul ((&v \into \Nat) \into \Integer))
      = (((&p \into \Nat) \into \Integer) \mul ((&v \into \Nat) \into \Integer))   per definitionem
      = (((&p \into \Nat) \mul (&v \into \Nat)) \into \Integer)   per definitionem
      = (((&p \mul &v) \into \Nat) \into \Integer)
        per (Nat.Fast.Law.conversion.multiplication &p &v)
      = (((&p \into \Nat0.Fast) \mul (&v \into \Nat0.Fast)) \into \Nat0) \into \Integer
        per definitionem.
Qed.

(* IEEE754.fraction.comparison *)
#[local]
Lemma comparison
  : \forall (x : \Nat0.Fast) (y : \Nat0.Fast),
      (((x \into \Nat0) \into \Integer) <=> ((y \into \Nat0) \into \Integer))
      = (x <=> y).
Proof.
  intros x y.
  let proof e
    := Ordered.Law.comparison.embedding (\into \Nat0)
      Nat0.Fast.Law.conversion.order &x &y.
  leibniz &e in |- *.
  match (&x \into \Nat0) : Nat0 with | Zero | Positive p end;
    match (&y \into \Nat0) : Nat0 with | Zero | Positive q end;
    quod idem est.
Qed.

(* IEEE754.fraction.equality *)
#[local]
Lemma equality
  : \forall (u : \Nat0.Fast) (v : \Nat.Fast) (u' : \Nat0.Fast) (v' : \Nat.Fast),
      Rational.make ((u \into \Nat0) \into \Integer) (v \into \Nat)
      = Rational.make ((u' \into \Nat0) \into \Integer) (v' \into \Nat)
      \Biconditional (u \mul (v' \into \Nat0.Fast) = u' \mul (v \into \Nat0.Fast)).
Proof.
  intros u v u' v'.
  let proof c
    := Rational.Law.making.characterisation
      ((&u \into \Nat0) \into \Integer) (&v \into \Nat)
      ((&u' \into \Nat0) \into \Integer) (&v' \into \Nat).
  leibniz
    -> (fraction.embedding &u &v'),
    -> (fraction.embedding &u' &v)
    in &c.
  divide et impera.
  - intro h.
    let proof i := modus aequans &c, &h.
    ipso (Nat0.Fast.Law.conversion.injectivity (Integer.Law.embedding.injectivity &i)).
  - intro h.
    lemma facto
      : ((&u \mul (&v' \into \Nat0.Fast)) \into \Nat0) \into \Integer
        = ((&u' \mul (&v \into \Nat0.Fast)) \into \Nat0) \into \Integer.
    {
      leibniz &h in |- *.
      quod idem est.
    }
    ipso (modus aequans &c, &facto).
Qed.

(* IEEE754.fraction.order *)
#[local]
Lemma order
  : \forall (u : \Nat0.Fast) (v : \Nat.Fast) (u' : \Nat0.Fast) (v' : \Nat.Fast),
      (Rational.make ((u \into \Nat0) \into \Integer) (v \into \Nat)
      < Rational.make ((u' \into \Nat0) \into \Integer) (v' \into \Nat))%q
      \Biconditional (u \mul (v' \into \Nat0.Fast) < u' \mul (v \into \Nat0.Fast))%nat0_fast.
Proof.
  intros u v u' v'.
  let proof c
    := Rational.Law.making.order.strict.characterisation
      ((&u \into \Nat0) \into \Integer) (&v \into \Nat)
      ((&u' \into \Nat0) \into \Integer) (&v' \into \Nat).
  leibniz
    -> (fraction.embedding &u &v'),
    -> (fraction.embedding &u' &v)
    in &c.
  let proof i
    := Ordered.Law.comparison.strict.specification
      (((&u \mul (&v' \into \Nat0.Fast)) \into \Nat0) \into \Integer)
      (((&u'\mul (&v \into \Nat0.Fast)) \into \Nat0) \into \Integer).
  let proof n
    := Ordered.Law.comparison.strict.specification
      (&u \mul (&v' \into \Nat0.Fast)) (&u' \mul (&v \into \Nat0.Fast)).
  leibniz
    (fraction.comparison
      (&u \mul (&v' \into \Nat0.Fast)) (&u' \mul (&v \into \Nat0.Fast)))
    in &i.
  divide et impera.
  - intro h.
    ipso (modus aequans &n, (modus aequans &i, (modus aequans &c, &h))).
  - intro h.
    ipso (modus aequans &c, (modus aequans &i, (modus aequans &n, &h))).
Qed.

End fraction. (* IEEE754.fraction *)

(* Two values at one exponent compare as the cross products of their
 * fractions, and a value moves to another exponent with its fraction scaled.
 *)
Module value. (* IEEE754.value *)

Module case. (* IEEE754.value.case *)

(* IEEE754.value.case.zero *)
Theorem zero
  : \forall (n : \Nat0.Fast) (d : \Nat.Fast) (e : Bin.Signed),
      value 0%bit n d e
      = Rational.make
          ((((scale e \into \Nat0.Fast) \mul n) \into \Nat0) \into \Integer)
          ((scale (\negate e) \mul d) \into \Nat).
Proof.
  intros n d e.
  quod idem est.
Qed.

(* IEEE754.value.case.one *)
Theorem one
  : \forall (n : \Nat0.Fast) (d : \Nat.Fast) (e : Bin.Signed),
      value 1%bit n d e = \negate (value 0%bit n d e).
Proof.
  intros n d e.
  quod idem est.
Qed.

End case. (* IEEE754.value.case *)

(* IEEE754.value.order *)
#[local]
Lemma order
  : \forall (u : \Nat0.Fast) (v : \Nat.Fast) (u' : \Nat0.Fast) (v' : \Nat.Fast) (g : Bin.Signed),
      (value 0%bit u v g < value 0%bit u' v' g)%q
      \Biconditional (u \mul (v' \into \Nat0.Fast) < u' \mul (v \into \Nat0.Fast))%nat0_fast.
Proof.
  intros u v u' v' g.
  let proof f
    : (value 0%bit &u &v &g < value 0%bit &u' &v' &g)%q
      \Biconditional ((((scale &g) \into \Nat0.Fast) \mul &u)
            \mul (((scale (\negate &g)) \into \Nat0.Fast) \mul (&v' \into \Nat0.Fast))
          < (((scale &g) \into \Nat0.Fast) \mul &u')
            \mul (((scale (\negate &g)) \into \Nat0.Fast) \mul (&v \into \Nat0.Fast)))%nat0_fast
    := fraction.order
      (((scale &g) \into \Nat0.Fast) \mul &u) (scale (\negate &g) \mul &v)
      (((scale &g) \into \Nat0.Fast) \mul &u') (scale (\negate &g) \mul &v').
  leibniz
    -> (multiplication_interchange
      ((scale &g) \into \Nat0.Fast) &u
      ((scale (\negate &g)) \into \Nat0.Fast) (&v' \into \Nat0.Fast)),
    -> (multiplication_interchange
      ((scale &g) \into \Nat0.Fast) &u'
      ((scale (\negate &g)) \into \Nat0.Fast) (&v \into \Nat0.Fast))
    in &f.
  let proof k
    : (0
      < ((scale &g) \into \Nat0.Fast) \mul ((scale (\negate &g)) \into \Nat0.Fast))%nat0_fast
    := positive_order_positivity (scale &g \mul scale (\negate &g)).
  divide et impera.
  - intro h.
    ipso (multiplication_left_order_strict_cancellation _ _ _ (modus aequans &f, &h)).
  - intro h.
    ipso (modus aequans &f, (multiplication_left_order_strict_monotonicity _ _ _ &k &h)).
Qed.

(* IEEE754.value.equality *)
#[local]
Lemma equality
  : \forall (u : \Nat0.Fast) (v : \Nat.Fast) (u' : \Nat0.Fast) (v' : \Nat.Fast) (g : Bin.Signed),
      value 0%bit u v g = value 0%bit u' v' g
      \Biconditional (u \mul (v' \into \Nat0.Fast) = u' \mul (v \into \Nat0.Fast)).
Proof.
  intros u v u' v' g.
  let proof f
    : value 0%bit &u &v &g = value 0%bit &u' &v' &g
      \Biconditional ((((scale &g) \into \Nat0.Fast) \mul &u)
            \mul (((scale (\negate &g)) \into \Nat0.Fast) \mul (&v' \into \Nat0.Fast))
          = (((scale &g) \into \Nat0.Fast) \mul &u')
            \mul (((scale (\negate &g)) \into \Nat0.Fast) \mul (&v \into \Nat0.Fast)))
    := fraction.equality
      (((scale &g) \into \Nat0.Fast) \mul &u) (scale (\negate &g) \mul &v)
      (((scale &g) \into \Nat0.Fast) \mul &u') (scale (\negate &g) \mul &v').
  leibniz
    -> (multiplication_interchange
      ((scale &g) \into \Nat0.Fast) &u
      ((scale (\negate &g)) \into \Nat0.Fast) (&v' \into \Nat0.Fast)),
    -> (multiplication_interchange
      ((scale &g) \into \Nat0.Fast) &u'
      ((scale (\negate &g)) \into \Nat0.Fast) (&v \into \Nat0.Fast))
    in &f.
  let proof k
    : (0
      < ((scale &g) \into \Nat0.Fast) \mul ((scale (\negate &g)) \into \Nat0.Fast))%nat0_fast
    := positive_order_positivity (scale &g \mul scale (\negate &g)).
  divide et impera.
  - intro h.
    ipso (multiplication_left_cancellation _ _ _ &k (modus aequans &f, &h)).
  - intro h.
    lemma facto
      : ((((scale &g) \into \Nat0.Fast) \mul ((scale (\negate &g)) \into \Nat0.Fast))
          \mul (&u \mul (&v' \into \Nat0.Fast))
        = (((scale &g) \into \Nat0.Fast) \mul ((scale (\negate &g)) \into \Nat0.Fast))
          \mul (&u' \mul (&v \into \Nat0.Fast))).
    {
      leibniz &h in |- *.
      quod idem est.
    }
    ipso (modus aequans &f, &facto).
Qed.

(* [a / d \mul 2^(t \add g)] is [(a \mul 2^t) / d \mul 2^g], the power of two [2^t] in
 * the numerator or the denominator by the sign of [t].
 *)
(* IEEE754.value.scaling *)
#[local]
Lemma scaling
  : \forall (n : \Nat0.Fast) (d : \Nat.Fast) (t : Bin.Signed) (g : Bin.Signed),
      value 0%bit n d (t \add g)
      = value 0%bit
          (((scale t) \into \Nat0.Fast) \mul n) (scale (\negate t) \mul d) g.
Proof.
  intros n d t g.
  let proof f
    : value 0%bit &n &d (&t \add &g)
      = value 0%bit
          (((scale &t) \into \Nat0.Fast) \mul &n)
          (scale (\negate &t) \mul &d) &g
      \Biconditional ((((scale (&t \add &g)) \into \Nat0.Fast) \mul &n)
            \mul (((scale (\negate &g)) \into \Nat0.Fast)
              \mul (((scale (\negate &t)) \into \Nat0.Fast) \mul (&d \into \Nat0.Fast)))
          = (((scale &g) \into \Nat0.Fast) \mul (((scale &t) \into \Nat0.Fast) \mul &n))
            \mul (((scale (\negate (&t \add &g))) \into \Nat0.Fast)
              \mul (&d \into \Nat0.Fast)))%nat0_fast
    := fraction.equality
      (((scale (&t \add &g)) \into \Nat0.Fast) \mul &n)%nat0_fast
      (scale (\negate (&t \add &g)) \mul &d)%nat_fast
      (((scale &g) \into \Nat0.Fast) \mul (((scale &t) \into \Nat0.Fast) \mul &n))
      (scale (\negate &g) \mul (scale (\negate &t) \mul &d)).
  lemma balance
    : (((scale (&t \add &g)) \into \Nat0.Fast)
        \mul (((scale (\negate &g)) \into \Nat0.Fast)
          \mul ((scale (\negate &t)) \into \Nat0.Fast))
      = (((scale &g) \into \Nat0.Fast) \mul ((scale &t) \into \Nat0.Fast))
        \mul ((scale (\negate (&t \add &g))) \into \Nat0.Fast))%nat0_fast.
  {
    let proof b := scaling.addition.nat0.fast &t &g.
    leibniz
      (Nat0.Fast.Law.multiplication.commutativity
        ((scale (\negate &t)) \into \Nat0.Fast)
        ((scale (\negate &g)) \into \Nat0.Fast))
      in &b.
    leibniz
      -> &b,
      -> (Nat0.Fast.Law.multiplication.commutativity
        (((scale &g) \into \Nat0.Fast) \mul ((scale &t) \into \Nat0.Fast))
        ((scale (\negate (&t \add &g))) \into \Nat0.Fast)),
      -> (Nat0.Fast.Law.multiplication.commutativity
        ((scale &g) \into \Nat0.Fast) ((scale &t) \into \Nat0.Fast))
      in |- *.
    quod idem est.
  }
  lemma facto
    : ((((scale (&t \add &g)) \into \Nat0.Fast) \mul &n)
        \mul (((scale (\negate &g)) \into \Nat0.Fast)
          \mul (((scale (\negate &t)) \into \Nat0.Fast) \mul (&d \into \Nat0.Fast)))
      = (((scale &g) \into \Nat0.Fast) \mul (((scale &t) \into \Nat0.Fast) \mul &n))
        \mul (((scale (\negate (&t \add &g))) \into \Nat0.Fast)
          \mul (&d \into \Nat0.Fast)))%nat0_fast.
  {
    leibniz?
      (Nat0.Fast.Law.multiplication.associativity
        ((scale (\negate &g)) \into \Nat0.Fast)
        ((scale (\negate &t)) \into \Nat0.Fast)
        (&d \into \Nat0.Fast)),
      (multiplication_interchange
        ((scale (&t \add &g)) \into \Nat0.Fast) &n
        (((scale (\negate &g)) \into \Nat0.Fast)
          \mul ((scale (\negate &t)) \into \Nat0.Fast))
        (&d \into \Nat0.Fast)),
      (Nat0.Fast.Law.multiplication.associativity
        ((scale &g) \into \Nat0.Fast) ((scale &t) \into \Nat0.Fast) &n),
      (multiplication_interchange
        (((scale &g) \into \Nat0.Fast) \mul ((scale &t) \into \Nat0.Fast)) &n
        ((scale (\negate (&t \add &g))) \into \Nat0.Fast)
        (&d \into \Nat0.Fast)),
      &balance
      in |- *.
    quod idem est.
  }
  ipso (modus aequans &f, &facto).
Qed.

(* IEEE754.value.zero *)
#[local]
Lemma zero
  : \forall (s : Bit) (d : \Nat.Fast) (e : Bin.Signed), value s 0%nat0_fast d e = Rational.Zero.
Proof.
  intros s d e.
  match &s with | | end.
  - ipso (Rational.Law.making.annihilation _).
  - lemma facto
      : (\negate)
          (Rational.make
            Integer.Zero ((scale (\negate &e) \mul &d) \into \Nat))
        = Rational.Zero.
    {
      leibniz
        (Rational.Law.making.annihilation
          ((scale (\negate &e) \mul &d) \into \Nat))
        in |- *.
      ipso (Rational.Law.making.annihilation Nat.One).
    }
    ipso &facto.
Qed.

(* IEEE754.value.positivity *)
#[local]
Lemma positivity
  : \forall (a : \Nat.Fast) (d : \Nat.Fast) (e : Bin.Signed), (Rational.Zero < value 0%bit (a \into \Nat0.Fast) d e)%q.
Proof.
  intros a d e.
  let proof f
    := fraction.order
      0%nat0_fast Nat.Fast.Unity
      (((scale &e) \into \Nat0.Fast) \mul (a \into \Nat0.Fast)) (scale (\negate &e) \mul &d).
  let proof p
    : (0%nat0_fast \mul ((scale (\negate &e) \mul &d) \into \Nat0.Fast)
      < (((scale &e) \into \Nat0.Fast) \mul (a \into \Nat0.Fast))
        \mul 1%nat0_fast)%nat0_fast
    := positive_order_positivity ((scale &e \mul &a) \mul Nat.Fast.Unity).
  let proof g
    : (Rational.make Integer.Zero Nat.One < value 0%bit (a \into \Nat0.Fast) &d &e)%q
    := modus aequans &f, &p.
  leibniz (Rational.Law.making.annihilation Nat.One) in &g.
  ipso &g.
Qed.

(* IEEE754.value.negativity *)
#[local]
Lemma negativity
  : \forall (a : \Nat.Fast) (d : \Nat.Fast) (e : Bin.Signed), (value 1%bit (a \into \Nat0.Fast) d e < Rational.Zero)%q.
Proof.
  intros a d e.
  let proof g
    := Rational.Law.addition.order.strict.monotonicity
      (\negate (value 0%bit (a \into \Nat0.Fast) &d &e)) Rational.Zero (value 0%bit (a \into \Nat0.Fast) &d &e)
      (value.positivity &a &d &e).
  leibniz
    -> (Rational.Law.addition.right.identity (\negate (value 0%bit (a \into \Nat0.Fast) &d &e))),
    -> (Rational.Law.addition.left.inverse (value 0%bit (a \into \Nat0.Fast) &d &e))
    in &g.
  ipso &g.
Qed.

(* Equal values of positive fractions have one sign and one magnitude. *)
(* IEEE754.value.sign *)
#[local]
Lemma sign
  : \forall (s1 : Bit) (a1 : \Nat.Fast) (d1 : \Nat.Fast) (e1 : Bin.Signed)
      (s2 : Bit) (a2 : \Nat.Fast) (d2 : \Nat.Fast) (e2 : Bin.Signed),
      value s1 (a1 \into \Nat0.Fast) d1 e1 = value s2 (a2 \into \Nat0.Fast) d2 e2
      -> s1 = s2 \Conjunction value 0%bit (a1 \into \Nat0.Fast) d1 e1
        = value 0%bit (a2 \into \Nat0.Fast) d2 e2.
Proof.
  intros s1 a1 d1 e1 s2 a2 d2 e2 h.
  match &s1 with | | end; match &s2 with | | end.
  - ipso ((refl _) \conj &h).
  - let proof p := value.positivity &a1 &d1 &e1.
    leibniz &h in &p.
    ex
      (Ordered.irreflexivity _
        (Rational.Law.order.strict.transitivity _ _ _ &p (value.negativity &a2 &d2 &e2)))
      quodlibet.
  - let proof p := value.negativity &a1 &d1 &e1.
    leibniz &h in &p.
    ex
      (Ordered.irreflexivity _
        (Rational.Law.order.strict.transitivity _ _ _ (value.positivity &a2 &d2 &e2) &p))
      quodlibet.
  - divide et impera.
    + quod idem est.
    + leibniz
        -> (value.case.one (&a1 \into \Nat0.Fast) &d1 &e1),
        -> (value.case.one (&a2 \into \Nat0.Fast) &d2 &e2)
        in &h.
      lemma facto
        : ((value 0%bit (a1 \into \Nat0.Fast) &d1 &e1) \add (\negate (value 0%bit (a1 \into \Nat0.Fast) &d1 &e1)))
          = ((value 0%bit (a2 \into \Nat0.Fast) &d2 &e2) \add (\negate (value 0%bit (a1 \into \Nat0.Fast) &d1 &e1))).
      {
        leibniz
          -> (Rational.Law.addition.right.inverse (value 0%bit (a1 \into \Nat0.Fast) &d1 &e1)),
          -> &h,
          -> (Rational.Law.addition.right.inverse (value 0%bit (a2 \into \Nat0.Fast) &d2 &e2))
          in |- *.
        quod idem est.
      }
      ipso (Rational.Law.addition.right.cancellation _ _ _ &facto).
Qed.

(* IEEE754.value.monotonicity *)
#[local]
Lemma monotonicity
  : \forall (u : Bin.Signed) (v : Bin.Signed),
      (u <= v)%b
      -> (value 0%bit 1%nat0_fast Nat.Fast.Unity u <= value 0%bit 1%nat0_fast Nat.Fast.Unity v)%q.
Proof.
  lemma signed_addition_right_inverse : \forall (x : Bin.Signed), (x \add (\negate) x = 0)%b.
  {
    intro x.
    mutatis mutandis (Bin.Signed -> \Integer) in |- *.
    ipso (Integer.Law.addition.right.inverse (&x \into \Integer)).
  }
  intros u v h.
  let proof s := value.scaling 1%nat0_fast Nat.Fast.Unity (v \sub u) &u.
  leibniz (signed_addition_inversion_subtraction &v &u) in &s.
  leibniz &s in |- *.
  unfold Rational.LessThanOrEqualTo, Closure.Reflexive in |- *.
  match &h with | same | less end.
  - leibniz
      -> &same,
      -> (signed_subtraction_specification &v &v),
      -> (&signed_addition_right_inverse &v)
      in |- *.
    ipso ((refl _) \disj _).
  - let proof p := modus aequans (signed_order_subtraction_positivity &u &v), &less.
    match ((&v \sub &u)) with | r | | r end.
    + ex
        (signed_order_strict_irreflexivity _
          (Bin.Signed.Law.order.strict.transitivity &p (signed_order_sign_negativity &r)))
        quodlibet.
    + ex (signed_order_strict_irreflexivity _ &p) quodlibet.
    + let proof one
        : (1%nat0_fast <= ((10 \pow &r)%nat_fast \into \Nat0.Fast))%nat0_fast
        := order_succession _ _ (positive_order_positivity (10 \pow &r)%nat_fast).
      match (Nat0.Fast.Law.multiplication.identity ((10 \pow &r)%nat_fast \into \Nat0.Fast))
        with | _ unit end.
      match &one with | equal | below end.
      * lemma facto
          : (1%nat0_fast \mul ((Nat.Fast.Unity \mul Nat.Fast.Unity) \into \Nat0.Fast)
            = (((10 \pow &r)%nat_fast \into \Nat0.Fast) \mul 1%nat0_fast)
              \mul 1%nat0_fast)%nat0_fast.
        {
          leibniz
            -> &unit,
            -> &unit
            in |- *.
          ipso &equal.
        }
        ipso
          ((modus aequans
              (value.equality
                1%nat0_fast Nat.Fast.Unity
                (((10 \pow &r)%nat_fast \into \Nat0.Fast) \mul 1%nat0_fast)%nat0_fast
                (Nat.Fast.Unity \mul Nat.Fast.Unity) &u),
              &facto) \disj
            _).
      * lemma facto
          : (1%nat0_fast \mul ((Nat.Fast.Unity \mul Nat.Fast.Unity) \into \Nat0.Fast)
            < (((10 \pow &r)%nat_fast \into \Nat0.Fast) \mul 1%nat0_fast)
              \mul 1%nat0_fast)%nat0_fast.
        {
          leibniz
            -> &unit,
            -> &unit
            in |- *.
          ipso &below.
        }
        ipso
          (_ \disj
            (modus aequans
              (value.order
                1%nat0_fast Nat.Fast.Unity
                (((10 \pow &r)%nat_fast \into \Nat0.Fast) \mul 1%nat0_fast)%nat0_fast
                (Nat.Fast.Unity \mul Nat.Fast.Unity) &u),
              &facto)).
Qed.

End value. (* IEEE754.value *)

Module leading. (* IEEE754.leading *)

(* The exponent [E] of the leading bit of [a / d \mul 2^e], computed from the
 * lengths and one comparison, has [2^E <= a / d \mul 2^e < 2^(E \add 1)].
 *)
(* IEEE754.leading.bounds *)
#[local]
Lemma bounds
  : \forall (a : \Nat.Fast) (d : \Nat.Fast) (e : Bin.Signed) (E : Bin.Signed),
      E
      = match
          (((10 \pow Nat.Fast.length d \mul a)%nat_fast \into \Nat0.Fast) \precedes
            ((10 \pow Nat.Fast.length a \mul d)%nat_fast \into \Nat0.Fast))
        with
        | true  =>
          ((Nat.Fast.length a \into Bin.Signed) \sub (Nat.Fast.length d \into Bin.Signed) \add e \sub 1)%b
        | false => ((Nat.Fast.length a \into Bin.Signed) \sub (Nat.Fast.length d \into Bin.Signed) \add e)
        end
      -> (value 0%bit 1%nat0_fast Nat.Fast.Unity E <= value 0%bit (a \into \Nat0.Fast) d e)%q
        \Conjunction (value 0%bit (a \into \Nat0.Fast) d e < value 0%bit 1%nat0_fast Nat.Fast.Unity (E \add 1)%b)%q.
Proof.
  intros a d e E h.
  lemma moved
    : value 0%bit (a \into \Nat0.Fast) &d &e
      = value 0%bit
          (((scale ((Nat.Fast.length d \into Bin.Signed) \sub (Nat.Fast.length a \into Bin.Signed)))
              \into \Nat0.Fast)
            \mul (a \into \Nat0.Fast))%nat0_fast
          (scale ((Nat.Fast.length a \into Bin.Signed) \sub (Nat.Fast.length d \into Bin.Signed))
            \mul &d)%nat_fast
          ((Nat.Fast.length a \into Bin.Signed) \sub (Nat.Fast.length d \into Bin.Signed) \add e).
  {
    let proof s
      := value.scaling (a \into \Nat0.Fast) &d ((Nat.Fast.length d \into Bin.Signed) \sub (Nat.Fast.length a \into Bin.Signed))
        ((Nat.Fast.length a \into Bin.Signed) \sub (Nat.Fast.length d \into Bin.Signed) \add e).
    leibniz (signed_subtraction_anticommutativity (Nat.Fast.length d \into Bin.Signed)
        (Nat.Fast.length a \into Bin.Signed)) in &s.
    lemma sum :
      ((Nat.Fast.length d \into Bin.Signed)
        \sub (Nat.Fast.length a \into Bin.Signed)
        \add ((Nat.Fast.length a \into Bin.Signed) \sub (Nat.Fast.length d \into Bin.Signed) \add e))
      = &e.
    {
      leibniz (symm (signed_subtraction_anticommutativity (Nat.Fast.length d \into Bin.Signed)
        (Nat.Fast.length a \into Bin.Signed)))
        in |- *.
      ipso
        (Group.Law.inversion.left.inner (op := (\add))
          ((Nat.Fast.length d \into Bin.Signed) \sub (Nat.Fast.length a \into Bin.Signed)) &e).
    }
    leibniz &sum in &s.
    ipso &s.
  }
  leibniz &moved in |- *.
  lemma lifted
    : \forall (x : \Nat.Fast) (y : \Nat.Fast),
        (x < y)%nat_fast -> ((x \into \Nat0.Fast) < (y \into \Nat0.Fast))%nat0_fast.
  {
    intros x y l.
    match &l with | k f end.
    unfold Nat0.Fast.LessThan in |- *.
    exists &k.
    ipso (congru (\into \Nat0.Fast), &f).
  }
  lemma kept
    : \forall (x : \Nat.Fast) (y : \Nat.Fast),
        (x <= y)%nat_fast -> ((x \into \Nat0.Fast) <= (y \into \Nat0.Fast))%nat0_fast.
  {
    intros x y l.
    match &l with | same | less end.
    - leibniz &same in |- *.
      ipso (Closure.Reflexive.Law.reflexivity _).
    - ipso (Closure.Reflexive.Law.inclusion _ _ (&lifted _ _ &less)).
  }
  match (Nat.Fast.Law.length.boundedness &a) with | a_below' a_above' end.
  match (Nat.Fast.Law.length.boundedness &d) with | d_below' d_above' end.
  let proof a_below := &lifted _ _ &a_below'.
  let proof a_above := &kept _ _ &a_above'.
  let proof d_below := &lifted _ _ &d_below'.
  let proof d_above := &kept _ _ &d_above'.
  let proof identity
    : (((scale ((Nat.Fast.length a \into Bin.Signed) \sub (Nat.Fast.length d \into Bin.Signed)))
        \into \Nat0.Fast)
        \mul ((10 \pow Nat.Fast.length &d)%nat_fast \into \Nat0.Fast)
      = ((scale ((Nat.Fast.length d \into Bin.Signed) \sub (Nat.Fast.length a \into Bin.Signed)))
          \into \Nat0.Fast)
        \mul ((10 \pow Nat.Fast.length &a)%nat_fast \into \Nat0.Fast))%nat0_fast
    := congru (\into \Nat0.Fast), (scaling.difference (Nat.Fast.length &a) (Nat.Fast.length &d)).
  match
    (exponent.estimation
      &a &d (10 \pow Nat.Fast.length &a)%nat_fast (10 \pow Nat.Fast.length &d)%nat_fast
      (scale ((Nat.Fast.length a \into Bin.Signed) \sub (Nat.Fast.length d \into Bin.Signed)))
        (scale ((Nat.Fast.length d \into Bin.Signed) \sub (Nat.Fast.length a \into Bin.Signed)))
      &identity &a_below &a_above &d_below &d_above)
    with | short long end.
  match
    (Nat0.Fast.Law.multiplication.identity
      (((scale ((Nat.Fast.length d \into Bin.Signed) \sub (Nat.Fast.length a \into Bin.Signed)))
          \into \Nat0.Fast)
        \mul (a \into \Nat0.Fast))%nat0_fast)
    with | _ unit end.
  match
    (((10 \pow Nat.Fast.length &d \mul &a)%nat_fast \into \Nat0.Fast) \precedes
      ((10 \pow Nat.Fast.length &a \mul &d)%nat_fast \into \Nat0.Fast))
    with | true | false end |- c.
  - leibniz &h in |- *.
    let proof less
      := modus aequans
        (Ordered.reflection
          ((10 \pow Nat.Fast.length &d \mul &a)%nat_fast \into \Nat0.Fast)
          ((10 \pow Nat.Fast.length &a \mul &d)%nat_fast \into \Nat0.Fast)),
        &c.
    match (&short &less) with | lower upper end.
    divide et impera.
    + lemma down
        : value 0%bit 1%nat0_fast Nat.Fast.Unity
          ((Nat.Fast.length a \into Bin.Signed) \sub (Nat.Fast.length d \into Bin.Signed) \add e \sub 1)%b
          = value 0%bit 1%nat0_fast 10%nat_fast
            ((Nat.Fast.length a \into Bin.Signed) \sub (Nat.Fast.length d \into Bin.Signed) \add e).
      {
        lemma turned
          : ((Nat.Fast.length a \into Bin.Signed) \sub (Nat.Fast.length d \into Bin.Signed) \add e \sub 1)%b
            = ((\negate 1)
              \add ((Nat.Fast.length a \into Bin.Signed)
                \sub (Nat.Fast.length d \into Bin.Signed)
                \add e))%b.
        {
          ipso (Bin.Signed.Law.addition.commutativity _ _).
        }
        leibniz &turned in |- *.
        ipso
          (value.scaling
            1%nat0_fast Nat.Fast.Unity (\negate 1%b)
            ((Nat.Fast.length a \into Bin.Signed) \sub (Nat.Fast.length d \into Bin.Signed) \add e)).
      }
      leibniz &down in |- *.
      unfold Rational.LessThanOrEqualTo, Closure.Reflexive in |- *.
      match &lower with | same | below end.
      * lemma facto
          : (1%nat0_fast
            \mul ((scale ((Nat.Fast.length a \into Bin.Signed) \sub (Nat.Fast.length d \into Bin.Signed))
                \mul &d)%nat_fast \into \Nat0.Fast)
            = (((scale ((Nat.Fast.length d \into Bin.Signed) \sub (Nat.Fast.length a \into Bin.Signed)))
                \into \Nat0.Fast)
              \mul (a \into \Nat0.Fast))
              \mul 10%nat0_fast)%nat0_fast.
        {
          leibniz
            (Nat0.Fast.Law.multiplication.commutativity
              (((scale ((Nat.Fast.length d \into Bin.Signed) \sub (Nat.Fast.length a \into Bin.Signed)))
                  \into \Nat0.Fast)
                \mul (a \into \Nat0.Fast))%nat0_fast
              10%nat0_fast)
            in |- *.
          ipso &same.
        }
        ipso
          ((modus aequans
              (value.equality
                1%nat0_fast 10%nat_fast
                (((scale ((Nat.Fast.length d \into Bin.Signed) \sub (Nat.Fast.length a \into Bin.Signed)))
                    \into \Nat0.Fast)
                  \mul (a \into \Nat0.Fast))%nat0_fast
                (scale ((Nat.Fast.length a \into Bin.Signed) \sub (Nat.Fast.length d \into Bin.Signed))
                  \mul &d)%nat_fast
                ((Nat.Fast.length a \into Bin.Signed) \sub (Nat.Fast.length d \into Bin.Signed) \add e)),
              &facto) \disj
            _).
      * lemma facto
          : (1%nat0_fast
            \mul ((scale ((Nat.Fast.length a \into Bin.Signed) \sub (Nat.Fast.length d \into Bin.Signed))
                \mul &d)%nat_fast \into \Nat0.Fast)
            < (((scale ((Nat.Fast.length d \into Bin.Signed) \sub (Nat.Fast.length a \into Bin.Signed)))
                \into \Nat0.Fast)
              \mul (a \into \Nat0.Fast))
              \mul 10%nat0_fast)%nat0_fast.
        {
          leibniz
            (Nat0.Fast.Law.multiplication.commutativity
              (((scale ((Nat.Fast.length d \into Bin.Signed) \sub (Nat.Fast.length a \into Bin.Signed)))
                  \into \Nat0.Fast)
                \mul (a \into \Nat0.Fast))%nat0_fast
              10%nat0_fast)
            in |- *.
          ipso &below.
        }
        ipso
          (_ \disj
            (modus aequans
              (value.order
                1%nat0_fast 10%nat_fast
                (((scale ((Nat.Fast.length d \into Bin.Signed) \sub (Nat.Fast.length a \into Bin.Signed)))
                    \into \Nat0.Fast)
                  \mul (a \into \Nat0.Fast))%nat0_fast
                (scale ((Nat.Fast.length a \into Bin.Signed) \sub (Nat.Fast.length d \into Bin.Signed))
                  \mul &d)%nat_fast
                ((Nat.Fast.length a \into Bin.Signed) \sub (Nat.Fast.length d \into Bin.Signed) \add e)),
              &facto)).
    + leibniz
        (signed_addition_inversion_subtraction
          ((Nat.Fast.length a \into Bin.Signed) \sub (Nat.Fast.length d \into Bin.Signed) \add e) 1%b)
        in |- *.
      lemma facto
        : ((((scale ((Nat.Fast.length d \into Bin.Signed) \sub (Nat.Fast.length a \into Bin.Signed)))
            \into \Nat0.Fast)
          \mul (a \into \Nat0.Fast))
            \mul 1%nat0_fast
          < 1%nat0_fast
            \mul ((scale ((Nat.Fast.length a \into Bin.Signed) \sub (Nat.Fast.length d \into Bin.Signed))
                \mul &d)%nat_fast \into \Nat0.Fast))%nat0_fast.
      {
        leibniz &unit in |- *.
        ipso &upper.
      }
      ipso
        (modus aequans
          (value.order
            (((scale ((Nat.Fast.length d \into Bin.Signed) \sub (Nat.Fast.length a \into Bin.Signed)))
                \into \Nat0.Fast)
              \mul (a \into \Nat0.Fast))%nat0_fast
            (scale ((Nat.Fast.length a \into Bin.Signed) \sub (Nat.Fast.length d \into Bin.Signed))
              \mul &d)%nat_fast
            1%nat0_fast Nat.Fast.Unity
            ((Nat.Fast.length a \into Bin.Signed) \sub (Nat.Fast.length d \into Bin.Signed) \add e)),
          &facto).
  - leibniz &h in |- *.
    let proof more
      := modus aequans
        (Ordered.Law.order.strict.refutation
          ((10 \pow Nat.Fast.length &d \mul &a)%nat_fast \into \Nat0.Fast)
          ((10 \pow Nat.Fast.length &a \mul &d)%nat_fast \into \Nat0.Fast)),
        &c.
    match (&long &more) with | lower upper end.
    divide et impera.
    + unfold Rational.LessThanOrEqualTo, Closure.Reflexive in |- *.
      match &lower with | same | below end.
      * lemma facto
          : (1%nat0_fast
            \mul ((scale ((Nat.Fast.length a \into Bin.Signed) \sub (Nat.Fast.length d \into Bin.Signed))
                \mul &d)%nat_fast \into \Nat0.Fast)
            = (((scale ((Nat.Fast.length d \into Bin.Signed) \sub (Nat.Fast.length a \into Bin.Signed)))
                \into \Nat0.Fast)
              \mul (a \into \Nat0.Fast))
              \mul 1%nat0_fast)%nat0_fast.
        {
          leibniz &unit in |- *.
          ipso &same.
        }
        ipso
          ((modus aequans
              (value.equality
                1%nat0_fast Nat.Fast.Unity
                (((scale ((Nat.Fast.length d \into Bin.Signed) \sub (Nat.Fast.length a \into Bin.Signed)))
                    \into \Nat0.Fast)
                  \mul (a \into \Nat0.Fast))%nat0_fast
                (scale ((Nat.Fast.length a \into Bin.Signed) \sub (Nat.Fast.length d \into Bin.Signed))
                  \mul &d)%nat_fast
                ((Nat.Fast.length a \into Bin.Signed) \sub (Nat.Fast.length d \into Bin.Signed) \add e)),
              &facto) \disj
            _).
      * lemma facto
          : (1%nat0_fast
            \mul ((scale ((Nat.Fast.length a \into Bin.Signed) \sub (Nat.Fast.length d \into Bin.Signed))
                \mul &d)%nat_fast \into \Nat0.Fast)
            < (((scale ((Nat.Fast.length d \into Bin.Signed) \sub (Nat.Fast.length a \into Bin.Signed)))
                \into \Nat0.Fast)
              \mul (a \into \Nat0.Fast))
              \mul 1%nat0_fast)%nat0_fast.
        {
          leibniz &unit in |- *.
          ipso &below.
        }
        ipso
          (_ \disj
            (modus aequans
              (value.order
                1%nat0_fast Nat.Fast.Unity
                (((scale ((Nat.Fast.length d \into Bin.Signed) \sub (Nat.Fast.length a \into Bin.Signed)))
                    \into \Nat0.Fast)
                  \mul (a \into \Nat0.Fast))%nat0_fast
                (scale ((Nat.Fast.length a \into Bin.Signed) \sub (Nat.Fast.length d \into Bin.Signed))
                  \mul &d)%nat_fast
                ((Nat.Fast.length a \into Bin.Signed) \sub (Nat.Fast.length d \into Bin.Signed) \add e)),
              &facto)).
    + lemma up
        : value 0%bit 1%nat0_fast Nat.Fast.Unity
          ((Nat.Fast.length a \into Bin.Signed) \sub (Nat.Fast.length d \into Bin.Signed) \add e \add 1)%b
          = value 0%bit 10%nat0_fast Nat.Fast.Unity
            ((Nat.Fast.length a \into Bin.Signed) \sub (Nat.Fast.length d \into Bin.Signed) \add e).
      {
        leibniz
          (Bin.Signed.Law.addition.commutativity
            ((Nat.Fast.length a \into Bin.Signed) \sub (Nat.Fast.length d \into Bin.Signed) \add e) 1%b)
          in |- *.
        ipso
          (value.scaling
            1%nat0_fast Nat.Fast.Unity 1%b
              ((Nat.Fast.length a \into Bin.Signed) \sub (Nat.Fast.length d \into Bin.Signed) \add e)).
      }
      leibniz &up in |- *.
      lemma facto
        : ((((scale ((Nat.Fast.length d \into Bin.Signed) \sub (Nat.Fast.length a \into Bin.Signed)))
            \into \Nat0.Fast)
          \mul (a \into \Nat0.Fast))
            \mul 1%nat0_fast
          < 10%nat0_fast
            \mul ((scale ((Nat.Fast.length a \into Bin.Signed) \sub (Nat.Fast.length d \into Bin.Signed))
                \mul &d)%nat_fast \into \Nat0.Fast))%nat0_fast.
      {
        leibniz &unit in |- *.
        ipso &upper.
      }
      ipso
        (modus aequans
          (value.order
            (((scale ((Nat.Fast.length d \into Bin.Signed) \sub (Nat.Fast.length a \into Bin.Signed)))
                \into \Nat0.Fast)
              \mul (a \into \Nat0.Fast))%nat0_fast
            (scale ((Nat.Fast.length a \into Bin.Signed) \sub (Nat.Fast.length d \into Bin.Signed))
              \mul &d)%nat_fast
            10%nat0_fast Nat.Fast.Unity
            ((Nat.Fast.length a \into Bin.Signed) \sub (Nat.Fast.length d \into Bin.Signed) \add e)),
          &facto).
Qed.

(* One value has one exponent of its leading bit. *)
(* IEEE754.leading.uniqueness *)
#[local]
Lemma uniqueness
  : \forall (E : Bin.Signed) (E' : Bin.Signed) (M : \Rational),
      (value 0%bit 1%nat0_fast Nat.Fast.Unity E <= M)%q
      -> (M < value 0%bit 1%nat0_fast Nat.Fast.Unity (E \add 1)%b)%q
      -> (value 0%bit 1%nat0_fast Nat.Fast.Unity E' <= M)%q
      -> (M < value 0%bit 1%nat0_fast Nat.Fast.Unity (E' \add 1)%b)%q
      -> E = E'.
Proof.
  intros E E' M l u l' u'.
  lemma apart
    : \forall (A : Bin.Signed) (B : Bin.Signed),
        (A < B)%b
        -> (M < value 0%bit 1%nat0_fast Nat.Fast.Unity (A \add 1)%b)%q
        -> (value 0%bit 1%nat0_fast Nat.Fast.Unity B <= M)%q
        -> \Falsum.
  {
    intros A B h ua lb.
    let proof step := modus aequans (signed_order_incrementation_specification &A &B), &h.
    let proof rise := value.monotonicity _ _ &step.
    let proof m := Closure.Reflexive.Law.right.absorption &ua &rise.
    ipso
      (Ordered.irreflexivity _
        (Closure.Reflexive.Law.left.absorption &lb &m)).
  }
  match (Ordered.trichotomy &E &E') : Disjunction with
  | introduction_left less | introduction_right rest
  end.
  - ex (&apart _ _ &less &u &l') quodlibet.
  - match &rest with | same | greater end.
    + ipso &same.
    + ex (&apart _ _ &greater &u' &l) quodlibet.
Qed.

End leading. (* IEEE754.leading *)

(* Sums and products of values [value s n d e]. *)
Module combination. (* IEEE754.combination *)

(* IEEE754.combination.negation *)
#[local]
Lemma negation
  : \forall (s : Bit) (n : \Nat0.Fast) (d : \Nat.Fast) (e : Bin.Signed),
      value (\not s)%bit n d e = \negate (value s n d e).
Proof.
  intros s n d e.
  match &s with | | end.
  - quod idem est.
  - lemma facto : value 1%bit &n &d &e = \negate (value 0%bit &n &d &e).
    {
      quod idem est.
    }
    leibniz
      -> &facto,
      -> (Group.Law.inversion.involution (op := (\add)) (value 0%bit &n &d &e))
      in |- *.
    quod idem est.
Qed.

(* IEEE754.combination.sum *)
#[local]
Lemma sum
  : \forall (s : Bit) (u : \Nat0.Fast) (u' : \Nat0.Fast) (v : \Nat.Fast) (g : Bin.Signed),
      (value s u v g \add value s u' v g) = value s (u \add u') v g.
Proof.
  intros s u u' v g.
  lemma base
    : (value 0%bit &u &v &g \add value 0%bit &u' &v &g)%q = value 0%bit (&u \add &u') &v &g.
  {
    lemma plus
      : \forall (p : \Nat0.Fast) (q : \Nat0.Fast),
          (((p \into \Nat0) \into \Integer) \add ((q \into \Nat0) \into \Integer))
          = (((p \add q) \into \Nat0) \into \Integer).
    {
      intros p q.
      leibniz (Nat0.Fast.Law.conversion.addition &p &q) in |- *.
      match &p with | | x end; match &q with | | y end; quod idem est.
    }
    let proof h
      := Rational.Law.making.addition.homomorphism
        (((((scale &g) \into \Nat0.Fast) \mul &u) \into \Nat0) \into \Integer)
        ((scale (\negate &g) \mul &v) \into \Nat)
        (((((scale &g) \into \Nat0.Fast) \mul &u') \into \Nat0) \into \Integer)
        ((scale (\negate &g) \mul &v) \into \Nat).
    leibniz?
      (fraction.embedding
        (((scale &g) \into \Nat0.Fast) \mul &u)
        (scale (\negate &g) \mul &v)),
      (fraction.embedding
        (((scale &g) \into \Nat0.Fast) \mul &u')
        (scale (\negate &g) \mul &v)),
      (&plus
        (((scale &g) \into \Nat0.Fast) \mul &u
          \mul ((scale (\negate &g) \mul &v) \into \Nat0.Fast))%nat0_fast
        (((scale &g) \into \Nat0.Fast) \mul &u'
          \mul ((scale (\negate &g) \mul &v) \into \Nat0.Fast))%nat0_fast),
      (Nat.Fast.Law.conversion.multiplication
        (scale (\negate &g) \mul &v) (scale (\negate &g) \mul &v))
      in &h.
    leibniz
      <- (value.case.zero &u &v &g),
      <- (value.case.zero &u' &v &g)
      in &h.
    leibniz &h in |- *.
    lemma facto
      : ((((scale &g) \into \Nat0.Fast) \mul &u
            \mul ((scale (\negate &g) \mul &v) \into \Nat0.Fast)
          \add ((scale &g) \into \Nat0.Fast) \mul &u'
            \mul ((scale (\negate &g) \mul &v) \into \Nat0.Fast))
          \mul ((scale (\negate &g) \mul &v) \into \Nat0.Fast)
        = (((scale &g) \into \Nat0.Fast) \mul (&u \add &u'))
          \mul (((scale (\negate &g) \mul &v) \into \Nat0.Fast)
            \mul ((scale (\negate &g) \mul &v) \into \Nat0.Fast)))%nat0_fast.
    {
      match
        (Nat0.Fast.Law.multiplication.distributivity.over.addition
          ((scale (\negate &g) \mul &v) \into \Nat0.Fast)
          (((scale &g) \into \Nat0.Fast) \mul &u)
          (((scale &g) \into \Nat0.Fast) \mul &u'))
        with | _ right end.
      match
        (Nat0.Fast.Law.multiplication.distributivity.over.addition
          ((scale &g) \into \Nat0.Fast) &u &u')
        with | left _ end.
      leibniz
        <- &right,
        <- &left
        in |- *.
      leibniz (Nat0.Fast.Law.multiplication.associativity
          (((scale &g) \into \Nat0.Fast) \mul (&u \add &u'))
          ((scale (\negate &g) \mul &v) \into \Nat0.Fast)
          ((scale (\negate &g) \mul &v) \into \Nat0.Fast)) in |- *.
      quod idem est.
    }
    ipso
      (modus aequans
        (fraction.equality
          (((scale &g) \into \Nat0.Fast) \mul &u
              \mul ((scale (\negate &g) \mul &v) \into \Nat0.Fast)
            \add ((scale &g) \into \Nat0.Fast) \mul &u'
              \mul ((scale (\negate &g) \mul &v) \into \Nat0.Fast))%nat0_fast
          (scale (\negate &g) \mul &v \mul (scale (\negate &g) \mul &v))
          (((scale &g) \into \Nat0.Fast) \mul (&u \add &u'))
          (scale (\negate &g) \mul &v)),
        &facto).
  }
  match &s with | | end.
  - ipso &base.
  - lemma facto
      : (value 1%bit &u &v &g \add value 1%bit &u' &v &g)%q
        = \negate (value 0%bit &u &v &g \add value 0%bit &u' &v &g)%q.
    {
      leibniz
        (Group.Abelian.Law.inversion.homomorphism (op := (\add))
          (value 0%bit &u &v &g) (value 0%bit &u' &v &g))
        in |- *.
      quod idem est.
    }
    leibniz
      -> &facto,
      -> &base
      in |- *.
    quod idem est.
Qed.

(* Opposite signs leave the difference of the numerators. *)
(* IEEE754.combination.cancellation *)
#[local]
Lemma cancellation
  : \forall (s : Bit) (u : \Nat0.Fast) (u' : \Nat0.Fast) (c : \Nat0.Fast) (v : \Nat.Fast)
      (g : Bin.Signed),
      u = (u' \add c) -> (value s u v g \add value (\not s)%bit u' v g)%q = value s c v g.
Proof.
  intros s u u' c v g h.
  leibniz?
    (combination.negation &s &u' &v &g),
    &h,
    (combination.sum &s &u' &c &v &g),
    (Rational.Law.subtraction.specification
      (value &s &u' &v &g \add value &s &c &v &g) (value &s &u' &v &g)),
    (Rational.Law.addition.commutativity (value &s &u' &v &g) (value &s &c &v &g)),
    (Rational.Law.subtraction.inversion.addition (value &s &c &v &g) (value &s &u' &v &g))
    in |- *.
  quod idem est.
Qed.

(* Two values at one exponent and one denominator sum to a value there. *)
(* IEEE754.combination.closure *)
#[local]
Lemma closure
  : \forall (s1 : Bit) (u1 : \Nat0.Fast) (s2 : Bit) (u2 : \Nat0.Fast) (v : \Nat.Fast)
    (g : Bin.Signed),
      \forsome (s : Bit) (u : \Nat0.Fast), (value s1 u1 v g \add value s2 u2 v g) = value s u v g.
Proof.
  intros s1 u1 s2 u2 v g.
  lemma opposite
    : \forall (s : Bit) (a : \Nat0.Fast) (b : \Nat0.Fast),
        \forsome (t : Bit) (u : \Nat0.Fast),
          (value s a &v &g \add value (\not s)%bit b &v &g)%q = value t u &v &g.
  {
    intros s a b.
    match (&a \precedes &b) with | | end |- c.
    - let proof lt
        := modus aequans (Ordered.reflection _ _), &c.
      let proof back
        := subtraction_saturating_specification _ _ (Closure.Reflexive.Law.inclusion _ _ &lt).
      exists (\not &s)%bit, (Nat0.Fast.sub.saturating &b &a).
      leibniz
        (Rational.Law.addition.commutativity (value &s &a &v &g) (value (\not &s)%bit &b &v &g))
        in |- *.
      lemma flip : value &s &a &v &g = value (\not \not &s)%bit &a &v &g.
      {
        leibniz (Bit.Law.not.involution &s) in |- *.
        quod idem est.
      }
      leibniz &flip in |- *.
      ipso
        (combination.cancellation
          (\not &s)%bit &b &a (Nat0.Fast.sub.saturating &b &a) &v &g (symm &back)).
    - let proof le
        := modus aequans (Ordered.Law.order.strict.refutation _ _), &c.
      let proof back := subtraction_saturating_specification _ _ &le.
      exists &s, (Nat0.Fast.sub.saturating &a &b).
      ipso (combination.cancellation &s &a &b (Nat0.Fast.sub.saturating &a &b) &v &g (symm &back)).
  }
  match &s1 with | | end; match &s2 with | | end.
  - exists 0%bit, (&u1 \add &u2).
    ipso (combination.sum 0%bit &u1 &u2 &v &g).
  - ipso (opposite 0%bit &u1 &u2).
  - ipso (opposite 1%bit &u1 &u2).
  - exists 1%bit, (&u1 \add &u2).
    ipso (combination.sum 1%bit &u1 &u2 &v &g).
Qed.

(* IEEE754.combination.product *)
#[local]
Lemma product
  : \forall (s1 : Bit) (n1 : \Nat0.Fast) (d1 : \Nat.Fast) (e1 : Bin.Signed)
      (s2 : Bit) (n2 : \Nat0.Fast) (d2 : \Nat.Fast) (e2 : Bin.Signed),
      (value s1 n1 d1 e1 \mul value s2 n2 d2 e2)
      = value (s1 \xor s2)%bit (n1 \mul n2) (d1 \mul d2) (e1 \add e2).
Proof.
  intros s1 n1 d1 e1 s2 n2 d2 e2.
  lemma magnitude
    : (value 0%bit &n1 &d1 &e1 \mul value 0%bit &n2 &d2 &e2)%q
      = value 0%bit (&n1 \mul &n2) (&d1 \mul &d2) (&e1 \add &e2).
  {
    lemma integer
      : \forall (a : \Nat0.Fast) (b : \Nat0.Fast),
          (((a \into \Nat0) \into \Integer) \mul ((b \into \Nat0) \into \Integer))
          = (((a \mul b) \into \Nat0) \into \Integer).
    {
      intros a b.
      match &a with | | p end; match &b with | | r end.
      - quod idem est.
      - quod idem est.
      - quod idem est.
      - euclid ((((&p \into \Nat0.Fast) \into \Nat0) \into \Integer)
            \mul (((&r \into \Nat0.Fast) \into \Nat0) \into \Integer))
          = (((&p \into \Nat) \into \Integer) \mul ((&r \into \Nat) \into \Integer))
            per definitionem
          = (((&p \into \Nat) \mul (&r \into \Nat)) \into \Integer)   per definitionem
          = (((&p \mul &r) \into \Nat) \into \Integer)
            per (Nat.Fast.Law.conversion.multiplication &p &r)
          = (((&p \into \Nat0.Fast) \mul (&r \into \Nat0.Fast)) \into \Nat0) \into \Integer
            per definitionem.
    }
    let proof h
      := Rational.Law.making.multiplication.homomorphism
        (((((scale &e1) \into \Nat0.Fast) \mul &n1) \into \Nat0) \into \Integer)
        ((scale (\negate &e1) \mul &d1) \into \Nat)
        (((((scale &e2) \into \Nat0.Fast) \mul &n2) \into \Nat0) \into \Integer)
        ((scale (\negate &e2) \mul &d2) \into \Nat).
    leibniz?
      (integer
        (((scale &e1) \into \Nat0.Fast) \mul &n1)
        (((scale &e2) \into \Nat0.Fast) \mul &n2)),
      (Nat.Fast.Law.conversion.multiplication
        (scale (\negate &e1) \mul &d1)
        (scale (\negate &e2) \mul &d2))
      in &h.
    lemma balance
      : ((((scale &e1) \into \Nat0.Fast) \mul ((scale &e2) \into \Nat0.Fast))
          \mul ((scale (\negate (&e1 \add &e2))) \into \Nat0.Fast)
        = ((scale (&e1 \add &e2)) \into \Nat0.Fast)
          \mul (((scale (\negate &e1)) \into \Nat0.Fast)
            \mul ((scale (\negate &e2)) \into \Nat0.Fast)))%nat0_fast.
    {
      let proof b := scaling.addition.nat0.fast &e1 &e2.
      leibniz
        -> &b,
        -> (Nat0.Fast.Law.multiplication.commutativity
          (((scale &e1) \into \Nat0.Fast) \mul ((scale &e2) \into \Nat0.Fast))
          ((scale (\negate (&e1 \add &e2))) \into \Nat0.Fast))
        in |- *.
      quod idem est.
    }
    lemma facto
      : (((((scale &e1) \into \Nat0.Fast) \mul &n1) \mul (((scale &e2) \into \Nat0.Fast) \mul &n2))
          \mul (((scale (\negate (&e1 \add &e2))) \into \Nat0.Fast)
            \mul ((&d1 \into \Nat0.Fast) \mul (&d2 \into \Nat0.Fast)))
        = (((scale (&e1 \add &e2)) \into \Nat0.Fast) \mul (&n1 \mul &n2))
          \mul ((((scale (\negate &e1)) \into \Nat0.Fast) \mul (&d1 \into \Nat0.Fast))
            \mul (((scale (\negate &e2)) \into \Nat0.Fast)
              \mul (&d2 \into \Nat0.Fast))))%nat0_fast.
    {
      leibniz
        -> (multiplication_interchange
          ((scale &e1) \into \Nat0.Fast) &n1 ((scale &e2) \into \Nat0.Fast) &n2),
        -> (multiplication_interchange
          (((scale &e1) \into \Nat0.Fast) \mul ((scale &e2) \into \Nat0.Fast))
          (&n1 \mul &n2)
          ((scale (\negate (&e1 \add &e2))) \into \Nat0.Fast)
          ((&d1 \into \Nat0.Fast) \mul (&d2 \into \Nat0.Fast))),
        -> (multiplication_interchange
          ((scale (\negate &e1)) \into \Nat0.Fast) (&d1 \into \Nat0.Fast)
          ((scale (\negate &e2)) \into \Nat0.Fast) (&d2 \into \Nat0.Fast)),
        -> (multiplication_interchange
          ((scale (&e1 \add &e2)) \into \Nat0.Fast) (&n1 \mul &n2)
          (((scale (\negate &e1)) \into \Nat0.Fast)
            \mul ((scale (\negate &e2)) \into \Nat0.Fast))
          ((&d1 \into \Nat0.Fast) \mul (&d2 \into \Nat0.Fast))),
        -> &balance
        in |- *.
      quod idem est.
    }
    let proof f
      := fraction.equality
        ((((scale &e1) \into \Nat0.Fast) \mul &n1) \mul (((scale &e2) \into \Nat0.Fast) \mul &n2))
        ((scale (\negate &e1) \mul &d1) \mul (scale (\negate &e2) \mul &d2))
        (((scale (&e1 \add &e2)) \into \Nat0.Fast) \mul (&n1 \mul &n2))%nat0_fast
        (scale (\negate (&e1 \add &e2)) \mul (&d1 \mul &d2))%nat_fast.
    ipso (trans &h, (modus aequans &f, &facto)).
  }
  match &s1 with | | end; match &s2 with | | end.
  - ipso &magnitude.
  - lemma facto : value 1%bit &n2 &d2 &e2 = \negate (value 0%bit &n2 &d2 &e2).
    {
      quod idem est.
    }
    leibniz
      -> &facto,
      -> (Ring.Law.multiplication.right.negation (mul := (\mul))
        (value 0%bit &n1 &d1 &e1) (value 0%bit &n2 &d2 &e2)),
      -> &magnitude
      in |- *.
    quod idem est.
  - lemma facto : value 1%bit &n1 &d1 &e1 = \negate (value 0%bit &n1 &d1 &e1).
    {
      quod idem est.
    }
    leibniz
      -> &facto,
      -> (Ring.Law.multiplication.left.negation (mul := (\mul))
        (value 0%bit &n1 &d1 &e1) (value 0%bit &n2 &d2 &e2)),
      -> &magnitude
      in |- *.
    quod idem est.
  - lemma facto1 : value 1%bit &n1 &d1 &e1 = \negate (value 0%bit &n1 &d1 &e1).
    {
      quod idem est.
    }
    lemma facto2 : value 1%bit &n2 &d2 &e2 = \negate (value 0%bit &n2 &d2 &e2).
    {
      quod idem est.
    }
    leibniz
      -> &facto1,
      -> &facto2,
      -> (Ring.Law.multiplication.left.negation (mul := (\mul))
        (value 0%bit &n1 &d1 &e1) (\negate (value 0%bit &n2 &d2 &e2))),
      -> (Ring.Law.multiplication.right.negation (mul := (\mul))
        (value 0%bit &n1 &d1 &e1) (value 0%bit &n2 &d2 &e2)),
      -> (Group.Law.inversion.involution (op := (\add))
        (value 0%bit &n1 &d1 &e1 \mul value 0%bit &n2 &d2 &e2)%q),
      -> &magnitude
      in |- *.
    quod idem est.
Qed.

(* A positive numerator gives a value that is not zero. *)
(* IEEE754.combination.nonvanishing *)
#[local]
Lemma nonvanishing
  : \forall (s : Bit) (a : \Nat.Fast) (d : \Nat.Fast) (e : Bin.Signed),
      \neg (value s (a \into \Nat0.Fast) d e = Rational.Zero).
Proof.
  intros s a d e.
  intro h.
  match &s with | | end.
  - let proof p := value.positivity &a &d &e.
    leibniz &h in &p.
    ipso (Ordered.irreflexivity _ &p).
  - let proof p := value.negativity &a &d &e.
    leibniz &h in &p.
    ipso (Ordered.irreflexivity _ &p).
Qed.

End combination. (* IEEE754.combination *)

(* Distances of values [value s u v g] at one exponent [g] and one
 * denominator [v], read off their numerators.
 *)
Module distance. (* IEEE754.distance *)

(* IEEE754.distance.nonnegativity *)
#[local]
Lemma nonnegativity
  : \forall (u : \Nat0.Fast) (v : \Nat.Fast) (g : Bin.Signed),
      (Rational.Zero <= value 0%bit u v g)%q.
Proof.
  intros u v g.
  match &u with | | p end.
  - leibniz (value.zero 0%bit &v &g) in |- *.
    ipso (Closure.Reflexive.Law.reflexivity _).
  - ipso (Closure.Reflexive.Law.inclusion _ _ (value.positivity &p &v &g)).
Qed.

(* IEEE754.distance.forward *)
#[local]
Lemma forward
  : \forall (s : Bit) (u : \Nat0.Fast) (u' : \Nat0.Fast) (c : \Nat0.Fast) (v : \Nat.Fast) (g :
    Bin.Signed),
      u = (u' \add c) -> Rational.abs (value s u v g \sub value s u' v g) = value 0%bit c v g.
Proof.
  intros s u u' c v g h.
  leibniz &h in |- *.
  lemma base
    : (value 0%bit (&u' \add &c) &v &g \sub value 0%bit &u' &v &g)%q = value 0%bit &c &v &g.
  {
    leibniz?
      (combination.sum 0%bit &u' &c &v &g),
      (Rational.Law.addition.commutativity (value 0%bit &u' &v &g) (value 0%bit &c &v &g))
      in |- *.
    ipso
      (Rational.Law.subtraction.inversion.addition (value 0%bit &c &v &g) (value 0%bit &u' &v &g)).
  }
  match &s with | | end.
  - leibniz &base in |- *.
    ipso (Rational.Law.magnitude.identity _ (distance.nonnegativity &c &v &g)).
  - lemma turned
      : (value 1%bit (&u' \add &c) &v &g \sub value 1%bit &u' &v &g)%q
        = (\negate)
            (value 0%bit (&u' \add &c) &v &g \sub value 0%bit &u' &v &g)%q.
    {
      lemma facto
        : (\negate (value 0%bit (&u' \add &c) &v &g)
            \sub (\negate) (value 0%bit &u' &v &g))%q
          = \negate (value 0%bit (&u' \add &c) &v &g \sub value 0%bit &u' &v &g)%q.
      {
        leibniz
          -> (Rational.Law.subtraction.specification
            (\negate (value 0%bit (&u' \add &c) &v &g))
            (\negate (value 0%bit &u' &v &g))),
          -> (Rational.Law.subtraction.specification
            (value 0%bit (&u' \add &c) &v &g) (value 0%bit &u' &v &g)),
          -> (Group.Abelian.Law.inversion.homomorphism (op := (\add))
            (value 0%bit (&u' \add &c) &v &g) (\negate (value 0%bit &u' &v &g)))
          in |- *.
        quod idem est.
      }
      ipso &facto.
    }
    leibniz
      -> &turned,
      -> (Rational.Law.negation.magnitude
        (value 0%bit (&u' \add &c) &v &g \sub value 0%bit &u' &v &g)%q),
      -> &base
      in |- *.
    ipso (Rational.Law.magnitude.identity _ (distance.nonnegativity &c &v &g)).
Qed.

(* IEEE754.distance.backward *)
#[local]
Lemma backward
  : \forall (s : Bit) (u : \Nat0.Fast) (u' : \Nat0.Fast) (c : \Nat0.Fast) (v : \Nat.Fast) (g :
    Bin.Signed),
      u = (u' \add c) -> Rational.abs (value s u' v g \sub value s u v g) = value 0%bit c v g.
Proof.
  intros s u u' c v g h.
  leibniz?
    (Rational.Law.subtraction.anticommutativity (value &s &u' &v &g) (value &s &u &v &g)),
    (Rational.Law.negation.magnitude (value &s &u &v &g \sub value &s &u' &v &g))
    in |- *.
  ipso (distance.forward &s &u &u' &c &v &g &h).
Qed.

(* IEEE754.distance.opposite *)
#[local]
Lemma opposite
  : \forall (s : Bit) (u : \Nat0.Fast) (u' : \Nat0.Fast) (v : \Nat.Fast) (g : Bin.Signed),
      Rational.abs (value s u v g \sub value (\not s) u' v g) = value 0%bit (u \add u') v g.
Proof.
  intros s u u' v g.
  match &s with | | end.
  - lemma turned
      : (value 0%bit &u &v &g \sub value (\not 0%bit) &u' &v &g)%q
        = (value 0%bit &u &v &g \add value 0%bit &u' &v &g)%q.
    {
      lemma facto
        : (value 0%bit &u &v &g \sub (\negate) (value 0%bit &u' &v &g))%q
          = (value 0%bit &u &v &g \add value 0%bit &u' &v &g)%q.
      {
        leibniz
          -> (Rational.Law.subtraction.specification
            (value 0%bit &u &v &g) (\negate (value 0%bit &u' &v &g))),
          -> (Group.Law.inversion.involution (op := (\add)) (value 0%bit &u' &v &g))
          in |- *.
        quod idem est.
      }
      ipso &facto.
    }
    leibniz
      -> &turned,
      -> (combination.sum 0%bit &u &u' &v &g)
      in |- *.
    ipso (Rational.Law.magnitude.identity _ (distance.nonnegativity _ &v &g)).
  - lemma turned
      : (value 1%bit &u &v &g \sub value (\not 1%bit) &u' &v &g)%q
        = \negate (value 0%bit &u &v &g \add value 0%bit &u' &v &g)%q.
    {
      lemma facto
        : ((\negate (value 0%bit &u &v &g)) \sub value 0%bit &u' &v &g)%q
          = \negate (value 0%bit &u &v &g \add value 0%bit &u' &v &g)%q.
      {
        leibniz
          -> (Rational.Law.subtraction.specification
            (\negate (value 0%bit &u &v &g)) (value 0%bit &u' &v &g)),
          -> (Group.Abelian.Law.inversion.homomorphism (op := (\add))
            (value 0%bit &u &v &g) (value 0%bit &u' &v &g))
          in |- *.
        quod idem est.
      }
      ipso &facto.
    }
    leibniz
      -> &turned,
      -> (Rational.Law.negation.magnitude (value 0%bit &u &v &g \add value 0%bit &u' &v &g)%q),
      -> (combination.sum 0%bit &u &u' &v &g)
      in |- *.
    ipso (Rational.Law.magnitude.identity _ (distance.nonnegativity _ &v &g)).
Qed.

(* IEEE754.distance.order *)
#[local]
Lemma order
  : \forall (c : \Nat0.Fast) (c' : \Nat0.Fast) (v : \Nat.Fast) (g : Bin.Signed),
      (c <= c')%nat0_fast -> (value 0%bit c v g <= value 0%bit c' v g)%q.
Proof.
  intros c c' v g h.
  unfold Rational.LessThanOrEqualTo, Closure.Reflexive in |- *.
  match &h with | same | less end.
  - leibniz &same in |- *.
    ipso ((refl _) \disj _).
  - let proof l
      := multiplication_left_order_strict_monotonicity
        (&v \into \Nat0.Fast) _ _ (positive_order_positivity &v) &less.
    leibniz
      -> (Nat0.Fast.Law.multiplication.commutativity (&v \into \Nat0.Fast) &c),
      -> (Nat0.Fast.Law.multiplication.commutativity (&v \into \Nat0.Fast) &c')
      in &l.
    ipso (_ \disj (modus aequans (value.order &c &v &c' &v &g), &l)).
Qed.

(* IEEE754.distance.equality *)
#[local]
Lemma equality
  : \forall (c : \Nat0.Fast) (c' : \Nat0.Fast) (v : \Nat.Fast) (g : Bin.Signed),
      value 0%bit c v g = value 0%bit c' v g -> c = c'.
Proof.
  intros c c' v g h.
  let proof l := modus aequans (value.equality &c &v &c' &v &g), &h.
  leibniz
    -> (Nat0.Fast.Law.multiplication.commutativity &c (&v \into \Nat0.Fast)),
    -> (Nat0.Fast.Law.multiplication.commutativity &c' (&v \into \Nat0.Fast))
    in &l.
  ipso (multiplication_left_cancellation _ _ _ (positive_order_positivity &v) &l).
Qed.

(* [value.scaling] for either sign. *)
(* IEEE754.distance.rescaling *)
#[local]
Lemma rescaling
  : \forall (s : Bit) (n : \Nat0.Fast) (d : \Nat.Fast) (t : Bin.Signed) (g : Bin.Signed),
      value s n d (t \add g)
      = value s (Nat0.Fast.Positive (scale t) \mul n) (scale (\negate t) \mul
        d) g.
Proof.
  intros s n d t g.
  match &s with | | end.
  - ipso (value.scaling &n &d &t &g).
  - ipso (congru (\negate), (value.scaling &n &d &t &g)).
Qed.

(* A numerator and a denominator multiplied by one number give one value. *)
(* IEEE754.distance.expansion *)
#[local]
Lemma expansion
  : \forall (s : Bit) (n : \Nat0.Fast) (v : \Nat.Fast) (g : Bin.Signed) (c : \Nat.Fast),
      value s n v g = value s (n \mul (c \into \Nat0.Fast)) (v \mul c) g.
Proof.
  intros s n v g c.
  lemma base : value 0%bit &n &v &g = value 0%bit (&n \mul (&c \into \Nat0.Fast)) (&v \mul
    &c) &g.
  {
    lemma facto
      : (&n \mul Nat0.Fast.Positive (&v \mul &c)
        = (&n \mul (&c \into \Nat0.Fast)) \mul (&v \into \Nat0.Fast))%nat0_fast.
    {
      leibniz
        -> (Nat0.Fast.Law.multiplication.associativity &n (&c \into \Nat0.Fast)
          (&v \into \Nat0.Fast)),
        -> (Nat0.Fast.Law.multiplication.commutativity (&c \into \Nat0.Fast)
          (&v \into \Nat0.Fast))
        in |- *.
      quod idem est.
    }
    ipso
      (modus aequans
        (value.equality
          &n &v (&n \mul (&c \into \Nat0.Fast)) (&v \mul &c) &g),
        &facto).
  }
  match &s with | | end.
  - ipso &base.
  - ipso (congru (\negate), &base).
Qed.

(* IEEE754.distance.magnitude *)
#[local]
Lemma magnitude
  : \forall (s : Bit) (u : \Nat0.Fast) (v : \Nat.Fast) (g : Bin.Signed),
      Rational.abs (value s u v g) = value 0%bit u v g.
Proof.
  intros s u v g.
  match &s with | | end.
  - ipso (Rational.Law.magnitude.identity _ (distance.nonnegativity &u &v &g)).
  - let proof n := Rational.Law.negation.magnitude (value 0%bit &u &v &g).
    leibniz (Rational.Law.magnitude.identity _ (distance.nonnegativity &u &v &g)) in &n.
    ipso &n.
Qed.

(* IEEE754.distance.comparison *)
#[local]
Lemma comparison
  : \forall (u : \Nat0.Fast) (v : \Nat.Fast) (u' : \Nat0.Fast) (v' : \Nat.Fast) (g : Bin.Signed),
      (u \mul (v' \into \Nat0.Fast) <= u' \mul (v \into \Nat0.Fast))%nat0_fast
      -> (value 0%bit u v g <= value 0%bit u' v' g)%q.
Proof.
  intros u v u' v' g h.
  unfold Rational.LessThanOrEqualTo, Closure.Reflexive in |- *.
  match &h with | same | less end.
  - ipso ((modus aequans (value.equality &u &v &u' &v' &g), &same) \disj _).
  - ipso (_ \disj (modus aequans (value.order &u &v &u' &v' &g), &less)).
Qed.

(* Multiplying by [2^-c] multiplies the denominator by [2^c]. *)
(* IEEE754.distance.contraction *)
#[local]
Lemma contraction
  : \forall (u : \Nat0.Fast) (v : \Nat.Fast) (g : Bin.Signed) (c : \Nat.Fast),
      (value 0%bit u v g
        \mul value 0%bit 1%nat0_fast Nat.Fast.Unity (\negate (c \into Bin.Signed)))%q
      = value 0%bit u (v \mul 10 \pow c)%nat_fast g.
Proof.
  intros u v g c.
  let proof h
    : (value 0%bit &u &v &g
        \mul value 0%bit 1%nat0_fast Nat.Fast.Unity (\negate (&c \into Bin.Signed)))%q
      = Rational.make
          ((((((scale &g) \into \Nat0.Fast) \mul &u) \into \Nat0) \into \Integer)
            \mul ((Nat.Fast.Unity \into \Nat) \into \Integer))%z
          (((scale (\negate &g) \mul &v) \into \Nat)
            \mul ((10 \pow &c \mul Nat.Fast.Unity)%nat_fast \into \Nat))%n
    := Rational.Law.making.multiplication.homomorphism
      (((((scale &g) \into \Nat0.Fast) \mul &u) \into \Nat0) \into \Integer)
      ((scale (\negate &g) \mul &v) \into \Nat)
      (((1%nat0_fast \mul 1%nat0_fast)%nat0_fast \into \Nat0) \into \Integer)
      ((10 \pow &c \mul Nat.Fast.Unity)%nat_fast \into \Nat).
  match (Nat.Fast.Law.multiplication.identity (10 \pow &c)%nat_fast) with | _ cunit end.
  match (Nat0.Fast.Law.multiplication.identity (((scale &g) \into \Nat0.Fast) \mul &u))
    with | _ uunit end.
  leibniz?
    (fraction.embedding (((scale &g) \into \Nat0.Fast) \mul &u) Nat.Fast.Unity),
    (Nat0.Fast.Law.conversion.from.nat.fast.computation Nat.Fast.Unity),
    &uunit,
    (Nat.Fast.Law.conversion.multiplication
      (scale (\negate &g) \mul &v) (10 \pow &c \mul Nat.Fast.Unity)%nat_fast),
    &cunit,
    (Nat.Fast.Law.multiplication.associativity (scale (\negate &g)) &v (10 \pow &c)%nat_fast)
    in &h.
  leibniz &h in |- *.
  quod idem est.
Qed.

End distance. (* IEEE754.distance *)

(* The value [x / y \mul 2^g], with [x = t \mul (q \mul y \add r)], against a value
 * [t \mul m \mul 2^g] that rounds [x / (t \mul y)] to the integer [q] or [q \add 1], and
 * against any value [w \mul 2^g] with [w] outside the open interval between
 * [t \mul q] and [t \mul (q \add 1)]: the rounded one is never farther, and as near
 * only when it is the other one, both are zero, or both candidates are as
 * near.
 *)
Module closeness. (* IEEE754.closeness *)

(* IEEE754.closeness.specification *)
#[local]
Lemma specification
  : \forall (s : Bit) (sz : Bit) (y : \Nat.Fast) (g : Bin.Signed) (t : \Nat.Fast)
      (q : \Nat0.Fast) (r : \Nat0.Fast) (r' : \Nat.Fast) (m : \Nat0.Fast) (w : \Nat0.Fast),
      (r \add (r' \into \Nat0.Fast) = (y \into \Nat0.Fast))
      -> ((m = q \Conjunction (r <= (r' \into \Nat0.Fast))%nat0_fast)
        \Disjunction (m = (\increment q) \Conjunction ((r' \into \Nat0.Fast) <= r)%nat0_fast))
      -> ((w <= (t \into \Nat0.Fast) \mul q)%nat0_fast
        \Disjunction ((t \into \Nat0.Fast) \mul (\increment q) <= w)%nat0_fast)
      -> (Rational.abs
            (value s ((t \into \Nat0.Fast) \mul (q \mul (y \into \Nat0.Fast) \add r)) y g
              \sub value s ((t \into \Nat0.Fast) \mul m \mul (y \into \Nat0.Fast)) y g)%q
          <= Rational.abs
            (value s ((t \into \Nat0.Fast) \mul (q \mul (y \into \Nat0.Fast) \add r)) y g
              \sub value sz (w \mul (y \into \Nat0.Fast)) y g)%q)%q
        \Conjunction (Rational.abs
                        (value s ((t \into \Nat0.Fast) \mul (q \mul (y \into \Nat0.Fast) \add r)) y
                          g
                          \sub value s ((t \into \Nat0.Fast) \mul m \mul (y \into \Nat0.Fast)) y
                            g)%q
                      = Rational.abs
                        (value s ((t \into \Nat0.Fast) \mul (q \mul (y \into \Nat0.Fast) \add r)) y
                          g
                          \sub value sz (w \mul (y \into \Nat0.Fast)) y g)%q
                      -> (sz = s \Conjunction w = ((t \into \Nat0.Fast) \mul m))
                        \Disjunction (w = 0%nat0_fast \Conjunction m = 0%nat0_fast)
                        \Disjunction (r = (r' \into \Nat0.Fast)
                                      \Conjunction (w = ((t \into \Nat0.Fast) \mul q)
                                                    \Disjunction w
                                                      = ((t \into \Nat0.Fast)
                                                        \mul (\increment q))))).
Proof.
  intros s sz y g t q r r' m w split choice gap.
  let X := ((&t \into \Nat0.Fast) \mul (&q \mul (&y \into \Nat0.Fast) \add &r)) in |- *.
  lemma low
    : (&X = (&t \into \Nat0.Fast) \mul &q \mul (&y \into \Nat0.Fast) \add (&t \into \Nat0.Fast) \mul
      &r).
  {
    match
      (Nat0.Fast.Law.multiplication.distributivity.over.addition
        (&t \into \Nat0.Fast) (&q \mul (&y \into \Nat0.Fast)) &r)
      with | left _ end.
    unfold &X in |- *.
    leibniz?
      &left,
      (Nat0.Fast.Law.multiplication.associativity (&t \into \Nat0.Fast) &q
        (&y \into \Nat0.Fast))
      in |- *.
    quod idem est.
  }
  lemma below : ((&t \into \Nat0.Fast) \mul &r <= &X)%nat0_fast.
  {
    leibniz &low in |- *.
    ipso
      (addition_right_order_extensivity
        ((&t \into \Nat0.Fast) \mul &q \mul (&y \into \Nat0.Fast)) _).
  }
  lemma high
    : ((&t \into \Nat0.Fast) \mul (\increment &q) \mul (&y \into \Nat0.Fast)
      = &X \add (&t \into \Nat0.Fast) \mul (&r' \into \Nat0.Fast)).
  {
    match
      (Nat0.Fast.Law.multiplication.distributivity.over.addition
        (&y \into \Nat0.Fast) &q 1%nat0_fast)
      with | _ right end.
    match
      (Nat0.Fast.Law.multiplication.distributivity.over.addition
        (&t \into \Nat0.Fast) (&q \mul (&y \into \Nat0.Fast) \add &r)
        (&r' \into \Nat0.Fast))
      with | left _ end.
    match (Nat0.Fast.Law.multiplication.identity (&y \into \Nat0.Fast)) with | one _ end.
    unfold &X in |- *.
    leibniz?
      (Nat0.Fast.Law.multiplication.associativity
        (&t \into \Nat0.Fast) (\increment &q) (&y \into \Nat0.Fast)),
      (incrementation_specification &q),
      &right,
      &one,
      &left,
      (Nat0.Fast.Law.addition.associativity
        (&q \mul (&y \into \Nat0.Fast)) &r (&r' \into \Nat0.Fast)),
      &split
      in |- *.
    quod idem est.
  }
  lemma zero
    : \forall (n : \Nat0.Fast) (c : \Nat0.Fast), n = (c \add n) -> c = 0%nat0_fast.
  {
    intros n c h.
    match (Nat0.Fast.Law.addition.cancellativity 0%nat0_fast &n &c) with | _ right end.
    ipso (symm (&right &h)).
  }
  lemma unit
    : \forall (n : \Nat0.Fast) (c : \Nat.Fast),
        (n \mul (c \into \Nat0.Fast)) = 0%nat0_fast -> n = 0%nat0_fast.
  {
    intros n c h.
    match (Nat0.Fast.Law.multiplication.integrality _ _ &h) with | z | p end.
    - ipso &z.
    - ex &p quodlibet.
  }
  lemma sides : &sz = &s \Disjunction &sz = \not &s.
  {
    match &s with | | end; match &sz with | | end.
    - ipso ((refl _) \disj _).
    - ipso (_ \disj (refl _)).
    - ipso (_ \disj (refl _)).
    - ipso ((refl _) \disj _).
  }
  let proof tpos := positive_order_positivity &t.
  match &choice with | down | up end.
  - match &down with | mq rr end.
    lemma ex1
      : (&X
        = (&t \into \Nat0.Fast) \mul &m \mul (&y \into \Nat0.Fast) \add (&t \into \Nat0.Fast) \mul
        &r).
    {
      leibniz &mq in |- *.
      ipso &low.
    }
    leibniz
      (distance.forward &s &X ((&t \into \Nat0.Fast) \mul &m \mul (&y \into \Nat0.Fast))
        ((&t \into \Nat0.Fast) \mul &r) &y &g &ex1)
      in |- *.
    match &sides with | same | opp end.
    + leibniz &same in |- *.
      match &gap with | lw | hw end.
      * let proof hj := subtraction_saturating_specification _ _ &lw.
        lemma ex2
          : (&X = &w \mul (&y \into \Nat0.Fast)
              \add ((Nat0.Fast.sub.saturating ((&t \into \Nat0.Fast) \mul &q) &w)
                  \mul (&y \into \Nat0.Fast)
                \add (&t \into \Nat0.Fast) \mul &r)).
        {
          match
            (Nat0.Fast.Law.multiplication.distributivity.over.addition (&y \into \Nat0.Fast) &w
              (Nat0.Fast.sub.saturating ((&t \into \Nat0.Fast) \mul &q) &w))
            with | _ right end.
          leibniz?
            &low,
            (Nat0.Fast.Law.addition.associativity
              (&w \mul (&y \into \Nat0.Fast))
              ((Nat0.Fast.sub.saturating ((&t \into \Nat0.Fast) \mul &q) &w)
                \mul (&y \into \Nat0.Fast))
              ((&t \into \Nat0.Fast) \mul &r)),
            &right,
            &hj
            in |- *.
          quod idem est.
        }
        leibniz
          (distance.forward &s &X (&w \mul (&y \into \Nat0.Fast))
            ((Nat0.Fast.sub.saturating ((&t \into \Nat0.Fast) \mul &q) &w)
                \mul (&y \into \Nat0.Fast)
              \add (&t \into \Nat0.Fast) \mul &r)
            &y &g &ex2)
          in |- *.
        divide et impera.
        --  ipso
              (distance.order _ _ &y &g
                (addition_right_order_extensivity
                  ((Nat0.Fast.sub.saturating ((&t \into \Nat0.Fast) \mul &q) &w)
                    \mul (&y \into \Nat0.Fast))
                  _)).
        --  intro e.
            let proof c := distance.equality _ _ _ _ &e.
            let proof jz := &unit _ _ (&zero _ _ &c).
            match (Nat0.Fast.Law.addition.identity &w) with | _ wz end.
            leibniz?
              &jz,
              &wz,
              &mq
              in &hj.
            ipso (((refl _) \conj &hj) \disj _).
      * let proof hj := subtraction_saturating_specification _ _ &hw.
        lemma ex3
          : (&w \mul (&y \into \Nat0.Fast)
            = &X
              \add ((&t \into \Nat0.Fast) \mul (&r' \into \Nat0.Fast)
                \add (Nat0.Fast.sub.saturating &w ((&t \into \Nat0.Fast) \mul (\increment &q)))
                  \mul (&y \into \Nat0.Fast))).
        {
          match
            (Nat0.Fast.Law.multiplication.distributivity.over.addition
              (&y \into \Nat0.Fast) ((&t \into \Nat0.Fast) \mul (\increment &q))
              (Nat0.Fast.sub.saturating &w ((&t \into \Nat0.Fast) \mul (\increment &q))))
            with | _ right end.
          leibniz?
            (Nat0.Fast.Law.addition.associativity
              &X ((&t \into \Nat0.Fast) \mul (&r' \into \Nat0.Fast))
              ((Nat0.Fast.sub.saturating &w ((&t \into \Nat0.Fast) \mul (\increment &q)))
                \mul (&y \into \Nat0.Fast))),
            &high,
            &right,
            &hj
            in |- *.
          quod idem est.
        }
        leibniz
          (distance.backward &s (&w \mul (&y \into \Nat0.Fast)) &X
            ((&t \into \Nat0.Fast) \mul (&r' \into \Nat0.Fast)
              \add (Nat0.Fast.sub.saturating &w ((&t \into \Nat0.Fast) \mul (\increment &q)))
                \mul (&y \into \Nat0.Fast))
            &y &g &ex3)
          in |- *.
        let proof up
          := addition_right_order_extensivity
            ((Nat0.Fast.sub.saturating &w ((&t \into \Nat0.Fast) \mul (\increment &q)))
              \mul (&y \into \Nat0.Fast))
            ((&t \into \Nat0.Fast) \mul (&r' \into \Nat0.Fast)).
        leibniz
          (Nat0.Fast.Law.addition.commutativity
            ((Nat0.Fast.sub.saturating &w ((&t \into \Nat0.Fast) \mul (\increment &q)))
              \mul (&y \into \Nat0.Fast))
            ((&t \into \Nat0.Fast) \mul (&r' \into \Nat0.Fast)))
          in &up.
        let proof tr := multiplication_left_order_monotonicity (&t \into \Nat0.Fast) _
          _ &rr.
        divide et impera.
        --  ipso (distance.order _ _ &y &g (Closure.Reflexive.Law.transitivity _ _ _ &tr &up)).
        --  intro e.
            let proof c := distance.equality _ _ _ _ &e.
            match &rr with | tie | less end.
            ++  leibniz &tie in &c.
                leibniz
                  (Nat0.Fast.Law.addition.commutativity
                    ((&t \into \Nat0.Fast) \mul (&r' \into \Nat0.Fast))
                    ((Nat0.Fast.sub.saturating &w ((&t \into \Nat0.Fast) \mul (\increment &q)))
                      \mul (&y \into \Nat0.Fast)))
                  in &c.
                let proof jz := &unit _ _ (&zero _ _ &c).
                match (Nat0.Fast.Law.addition.identity ((&t \into \Nat0.Fast) \mul (\increment &q)))
                  with | _ wz end.
                leibniz
                  -> &jz,
                  -> &wz
                  in &hj.
                ipso (_ \disj (_ \disj (&tie \conj (_ \disj (symm &hj))))).
            ++  let proof l
                  := multiplication_left_order_strict_monotonicity
                    (&t \into \Nat0.Fast) _ _ &tpos &less.
                leibniz &c in &l.
                ex
                  (order_strict_irreflexivity _ (Closure.Reflexive.Law.right.absorption &l
                    &up))
                  quodlibet.
    + leibniz &opp in |- *.
      leibniz (distance.opposite &s &X (&w \mul (&y \into \Nat0.Fast)) &y &g) in |- *.
      let proof up
        := addition_right_order_extensivity (&w \mul (&y \into \Nat0.Fast)) &X.
      leibniz (Nat0.Fast.Law.addition.commutativity (&w \mul (&y \into \Nat0.Fast)) &X) in &up.
      divide et impera.
      * ipso (distance.order _ _ &y &g (Closure.Reflexive.Law.transitivity _ _ _ &below &up)).
      * intro e.
        let proof c := distance.equality _ _ _ _ &e.
        leibniz &low in &c.
        leibniz?
          (Nat0.Fast.Law.addition.associativity
            ((&t \into \Nat0.Fast) \mul &q \mul (&y \into \Nat0.Fast))
            ((&t \into \Nat0.Fast) \mul &r) (&w \mul (&y \into \Nat0.Fast))),
          (Nat0.Fast.Law.addition.commutativity
            ((&t \into \Nat0.Fast) \mul &r) (&w \mul (&y \into \Nat0.Fast))),
          (Nat0.Fast.Law.addition.associativity
            ((&t \into \Nat0.Fast) \mul &q \mul (&y \into \Nat0.Fast))
            (&w \mul (&y \into \Nat0.Fast)) ((&t \into \Nat0.Fast) \mul &r))
          in &c.
        match (Nat0.Fast.Law.addition.conicality _ _ (&zero _ _ &c)) with | qz wz end.
        let proof wz := &unit _ _ &wz.
        let proof qz := &unit _ _ &qz.
        match (Nat0.Fast.Law.multiplication.integrality _ _ &qz) with | tz | qz' end.
        --  ex &tz quodlibet.
        --  leibniz (symm &mq) in &qz'.
            ipso (_ \disj ((&wz \conj &qz') \disj _)).
  - match &up with | mq rr end.
    lemma ex1
      : ((&t \into \Nat0.Fast) \mul &m \mul (&y \into \Nat0.Fast)
        = &X \add (&t \into \Nat0.Fast) \mul (&r' \into \Nat0.Fast)).
    {
      leibniz &mq in |- *.
      ipso &high.
    }
    leibniz
      (distance.backward &s ((&t \into \Nat0.Fast) \mul &m \mul (&y \into \Nat0.Fast)) &X
        ((&t \into \Nat0.Fast) \mul (&r' \into \Nat0.Fast)) &y &g &ex1)
      in |- *.
    let proof tr := multiplication_left_order_monotonicity (&t \into \Nat0.Fast) _ _
      &rr.
    match &sides with | same | opp end.
    + leibniz &same in |- *.
      match &gap with | lw | hw end.
      * let proof hj := subtraction_saturating_specification _ _ &lw.
        lemma ex2
          : (&X = &w \mul (&y \into \Nat0.Fast)
              \add ((Nat0.Fast.sub.saturating ((&t \into \Nat0.Fast) \mul &q) &w)
                  \mul (&y \into \Nat0.Fast)
                \add (&t \into \Nat0.Fast) \mul &r)).
        {
          match
            (Nat0.Fast.Law.multiplication.distributivity.over.addition (&y \into \Nat0.Fast) &w
              (Nat0.Fast.sub.saturating ((&t \into \Nat0.Fast) \mul &q) &w))
            with | _ right end.
          leibniz?
            &low,
            (Nat0.Fast.Law.addition.associativity
              (&w \mul (&y \into \Nat0.Fast))
              ((Nat0.Fast.sub.saturating ((&t \into \Nat0.Fast) \mul &q) &w)
                \mul (&y \into \Nat0.Fast))
              ((&t \into \Nat0.Fast) \mul &r)),
            &right,
            &hj
            in |- *.
          quod idem est.
        }
        leibniz
          (distance.forward &s &X (&w \mul (&y \into \Nat0.Fast))
            ((Nat0.Fast.sub.saturating ((&t \into \Nat0.Fast) \mul &q) &w)
                \mul (&y \into \Nat0.Fast)
              \add (&t \into \Nat0.Fast) \mul &r)
            &y &g &ex2)
          in |- *.
        let proof ext
          := addition_right_order_extensivity
            ((Nat0.Fast.sub.saturating ((&t \into \Nat0.Fast) \mul &q) &w)
              \mul (&y \into \Nat0.Fast))
            ((&t \into \Nat0.Fast) \mul &r).
        divide et impera.
        --  ipso (distance.order _ _ &y &g (Closure.Reflexive.Law.transitivity _ _ _ &tr &ext)).
        --  intro e.
            let proof c := distance.equality _ _ _ _ &e.
            match &rr with | tie | less end.
            ++  leibniz (symm &tie) in &c.
                let proof jz := &unit _ _ (&zero _ _ &c).
                match (Nat0.Fast.Law.addition.identity &w) with | _ wz end.
                leibniz
                  -> &jz,
                  -> &wz
                  in &hj.
                ipso (_ \disj (_ \disj ((symm &tie) \conj (&hj \disj _)))).
            ++  let proof l
                  := multiplication_left_order_strict_monotonicity
                    (&t \into \Nat0.Fast) _ _ &tpos &less.
                let proof l' := Closure.Reflexive.Law.right.absorption &l &ext.
                leibniz (symm &c) in &l'.
                ex (order_strict_irreflexivity _ &l') quodlibet.
      * let proof hj := subtraction_saturating_specification _ _ &hw.
        lemma ex3
          : (&w \mul (&y \into \Nat0.Fast)
            = &X
              \add ((&t \into \Nat0.Fast) \mul (&r' \into \Nat0.Fast)
                \add (Nat0.Fast.sub.saturating &w ((&t \into \Nat0.Fast) \mul (\increment &q)))
                  \mul (&y \into \Nat0.Fast))).
        {
          match
            (Nat0.Fast.Law.multiplication.distributivity.over.addition
              (&y \into \Nat0.Fast) ((&t \into \Nat0.Fast) \mul (\increment &q))
              (Nat0.Fast.sub.saturating &w ((&t \into \Nat0.Fast) \mul (\increment &q))))
            with | _ right end.
          leibniz?
            (Nat0.Fast.Law.addition.associativity
              &X ((&t \into \Nat0.Fast) \mul (&r' \into \Nat0.Fast))
              ((Nat0.Fast.sub.saturating &w ((&t \into \Nat0.Fast) \mul (\increment &q)))
                \mul (&y \into \Nat0.Fast))),
            &high,
            &right,
            &hj
            in |- *.
          quod idem est.
        }
        leibniz
          (distance.backward &s (&w \mul (&y \into \Nat0.Fast)) &X
            ((&t \into \Nat0.Fast) \mul (&r' \into \Nat0.Fast)
              \add (Nat0.Fast.sub.saturating &w ((&t \into \Nat0.Fast) \mul (\increment &q)))
                \mul (&y \into \Nat0.Fast))
            &y &g &ex3)
          in |- *.
        let proof up
          := addition_right_order_extensivity
            ((Nat0.Fast.sub.saturating &w ((&t \into \Nat0.Fast) \mul (\increment &q)))
              \mul (&y \into \Nat0.Fast))
            ((&t \into \Nat0.Fast) \mul (&r' \into \Nat0.Fast)).
        leibniz
          (Nat0.Fast.Law.addition.commutativity
            ((Nat0.Fast.sub.saturating &w ((&t \into \Nat0.Fast) \mul (\increment &q)))
              \mul (&y \into \Nat0.Fast))
            ((&t \into \Nat0.Fast) \mul (&r' \into \Nat0.Fast)))
          in &up.
        divide et impera.
        --  ipso (distance.order _ _ &y &g &up).
        --  intro e.
            let proof c := distance.equality _ _ _ _ &e.
            leibniz
              (Nat0.Fast.Law.addition.commutativity
                ((&t \into \Nat0.Fast) \mul (&r' \into \Nat0.Fast))
                ((Nat0.Fast.sub.saturating &w ((&t \into \Nat0.Fast) \mul (\increment &q)))
                  \mul (&y \into \Nat0.Fast)))
              in &c.
            let proof jz := &unit _ _ (&zero _ _ &c).
            match (Nat0.Fast.Law.addition.identity ((&t \into \Nat0.Fast) \mul (\increment &q)))
              with | _ wz end.
            leibniz?
              &jz,
              &wz,
              &mq
              in &hj.
            ipso (((refl _) \conj (symm &hj)) \disj _).
    + leibniz &opp in |- *.
      leibniz (distance.opposite &s &X (&w \mul (&y \into \Nat0.Fast)) &y &g) in |- *.
      let proof upw
        := addition_right_order_extensivity (&w \mul (&y \into \Nat0.Fast)) &X.
      leibniz (Nat0.Fast.Law.addition.commutativity (&w \mul (&y \into \Nat0.Fast)) &X) in &upw.
      let proof chain := Closure.Reflexive.Law.transitivity _ _ _ &below &upw.
      divide et impera.
      * ipso (distance.order _ _ &y &g (Closure.Reflexive.Law.transitivity _ _ _ &tr &chain)).
      * intro e.
        let proof c := distance.equality _ _ _ _ &e.
        let proof a1 := &tr.
        leibniz &c in &a1.
        let proof eq1 := Closure.Reflexive.Law.antisymmetry _ _ &chain &a1.
        let proof tie := multiplication_left_cancellation _ _ _ &tpos (trans &c, (symm &eq1)).
        let proof a2 := &upw.
        leibniz (symm &eq1) in &a2.
        let proof xr := Closure.Reflexive.Law.antisymmetry _ _ &a2 &below.
        let proof c' := &eq1.
        leibniz (symm &xr) in &c'.
        leibniz (Nat0.Fast.Law.addition.commutativity &X (&w \mul (&y \into \Nat0.Fast))) in &c'.
        let proof wz := &unit _ _ (&zero _ _ &c').
        let proof d := &low.
        leibniz (symm &xr) in &d.
        let proof qz := &unit _ _ (&zero _ _ &d).
        match (Nat0.Fast.Law.multiplication.integrality _ _ &qz) with | tz | qz' end.
        --  ex &tz quodlibet.
        --  leibniz &qz' in |- *.
            ipso (_ \disj (_ \disj ((symm &tie) \conj (&wz \disj _)))).
Qed.

End closeness. (* IEEE754.closeness *)

(* Laws of the nearer of two values. *)
Module nearness. (* IEEE754.nearness *)

(* When [r] is no farther from [c] than [w], their sum is at most [c \add c] for
 * [w] below [r] and at least [c \add c] for [w] above it.
 *)
(* IEEE754.nearness.midpoint *)
#[local]
Lemma midpoint
  : \forall (c : \Rational) (r : \Rational) (w : \Rational),
      (Rational.abs (c \sub r) <= Rational.abs (c \sub w))%q
      -> ((w < r)%q -> (r \add w <= c \add c)%q)
        \Conjunction ((r < w)%q -> (c \add c <= r \add w)%q).
Proof.
  intros c r w near.
  lemma lift : \forall (x : \Rational) (y : \Rational) (z : \Rational),
      (x < y)%q -> (x \add z < y \add z)%q.
  {
    intros x y z h.
    let proof s := Rational.Law.addition.order.strict.monotonicity &z &x &y &h.
    leibniz
      -> (Rational.Law.addition.commutativity &z &x),
      -> (Rational.Law.addition.commutativity &z &y)
      in &s.
    ipso &s.
  }
  lemma shift
    : \forall (x : \Rational) (y : \Rational) (z : \Rational),
        (x <= y)%q -> (x \add z <= y \add z)%q.
  {
    intros x y z h.
    match &h with | same | less end.
    - leibniz &same in |- *.
      ipso (Closure.Reflexive.Law.reflexivity _).
    - ipso (Closure.Reflexive.Law.inclusion _ _ (&lift &x &y &z &less)).
  }
  divide et impera.
  - intro below.
    match (Ordered.trichotomy &c &r)
      : Disjunction with | introduction_left cr | introduction_right rest end.
    + leibniz?
        (Rational.Law.subtraction.anticommutativity &c &r),
        (Rational.Law.negation.magnitude (&r \sub &c)),
        (Rational.Law.magnitude.identity (&r \sub &c)
          (Closure.Reflexive.Law.inclusion _ _
            (modus aequans (Rational.Law.order.subtraction.positivity &c &r), &cr)))
        in &near.
      match (Ordered.trichotomy &c &w)
        : Disjunction with | introduction_left cw | introduction_right rest' end.
      * leibniz?
          (Rational.Law.subtraction.anticommutativity &c &w),
          (Rational.Law.negation.magnitude (&w \sub &c)),
          (Rational.Law.magnitude.identity (&w \sub &c)
            (Closure.Reflexive.Law.inclusion _ _
              (modus aequans (Rational.Law.order.subtraction.positivity &c &w), &cw)))
          in &near.
        let proof d := Rational.Law.order.subtraction.left.monotonicity &w &r &c &below.
        ex
          (Ordered.irreflexivity _
            (Closure.Reflexive.Law.left.absorption &near &d))
          quodlibet.
      * match &rest' with | cw | wc end.
        --  leibniz (symm &cw) in &near.
            leibniz
              -> (Rational.Law.subtraction.specification &c &c),
              -> (Rational.Law.addition.right.inverse &c),
              -> (Rational.Law.magnitude.identity Rational.Zero
                (Closure.Reflexive.Law.reflexivity _))
              in &near.
            let proof p := modus aequans (Rational.Law.order.subtraction.positivity &c &r), &cr.
            ex
              (Ordered.irreflexivity _
                (Closure.Reflexive.Law.left.absorption &near &p))
              quodlibet.
        --  leibniz
              (Rational.Law.magnitude.identity (&c \sub &w)
                (Closure.Reflexive.Law.inclusion _ _
                  (modus aequans (Rational.Law.order.subtraction.positivity &w &c), &wc)))
              in &near.
            let proof s := &shift _ _ (&c \add &w) &near.
            leibniz?
              (Rational.Law.addition.associativity (&r \sub &c) &c &w),
              (Rational.Law.addition.inversion.subtraction &r &c),
              (Rational.Law.addition.commutativity &c &w),
              (Rational.Law.addition.associativity (&c \sub &w) &w &c),
              (Rational.Law.addition.inversion.subtraction &c &w)
              in &s.
            ipso &s.
    + match &rest with | cr | rc end.
      * leibniz (symm &cr) in &below |- *.
        let proof s := Rational.Law.addition.order.strict.monotonicity &c &w &c &below.
        ipso (Closure.Reflexive.Law.inclusion _ _ &s).
      * let proof wc := Rational.Law.order.strict.transitivity _ _ _ &below &rc.
        let proof s1 := Rational.Law.addition.order.strict.monotonicity &r &w &c &wc.
        let proof s2 := &lift &r &c &c &rc.
        ipso
          (Closure.Reflexive.Law.inclusion _ _
            (Rational.Law.order.strict.transitivity _ _ _ &s1 &s2)).
  - intro above.
    match (Ordered.trichotomy &c &r)
      : Disjunction with | introduction_left cr | introduction_right rest end.
    + let proof cw := Rational.Law.order.strict.transitivity _ _ _ &cr &above.
      let proof s1 := &lift &c &r &c &cr.
      let proof s2 := Rational.Law.addition.order.strict.monotonicity &r &c &w &cw.
      ipso
        (Closure.Reflexive.Law.inclusion _ _
          (Rational.Law.order.strict.transitivity _ _ _ &s1 &s2)).
    + match &rest with | cr | rc end.
      * leibniz (symm &cr) in &above |- *.
        let proof s := Rational.Law.addition.order.strict.monotonicity &c &c &w &above.
        ipso (Closure.Reflexive.Law.inclusion _ _ &s).
      * leibniz
          (Rational.Law.magnitude.identity (&c \sub &r)
            (Closure.Reflexive.Law.inclusion _ _
              (modus aequans (Rational.Law.order.subtraction.positivity &r &c), &rc)))
          in &near.
        match (Ordered.trichotomy &c &w)
          : Disjunction with | introduction_left cw | introduction_right rest' end.
        --  leibniz?
              (Rational.Law.subtraction.anticommutativity &c &w),
              (Rational.Law.negation.magnitude (&w \sub &c)),
              (Rational.Law.magnitude.identity (&w \sub &c)
                (Closure.Reflexive.Law.inclusion _ _
                  (modus aequans (Rational.Law.order.subtraction.positivity &c &w), &cw)))
              in &near.
            let proof s := &shift _ _ (&r \add &c) &near.
            leibniz?
              (Rational.Law.addition.associativity (&c \sub &r) &r &c),
              (Rational.Law.addition.inversion.subtraction &c &r),
              (Rational.Law.addition.commutativity &r &c),
              (Rational.Law.addition.associativity (&w \sub &c) &c &r),
              (Rational.Law.addition.inversion.subtraction &w &c),
              (Rational.Law.addition.commutativity &w &r)
              in &s.
            ipso &s.
        --  match &rest' with | cw | wc end.
            ++  leibniz (symm &cw) in &near.
                leibniz
                  -> (Rational.Law.subtraction.specification &c &c),
                  -> (Rational.Law.addition.right.inverse &c),
                  -> (Rational.Law.magnitude.identity Rational.Zero
                    (Closure.Reflexive.Law.reflexivity _))
                  in &near.
                let proof p := modus aequans (Rational.Law.order.subtraction.positivity &r &c), &rc.
                ex
                  (Ordered.irreflexivity _
                    (Closure.Reflexive.Law.left.absorption &near &p))
                  quodlibet.
            ++  leibniz
                  (Rational.Law.magnitude.identity (&c \sub &w)
                    (Closure.Reflexive.Law.inclusion _ _
                      (modus aequans (Rational.Law.order.subtraction.positivity &w &c), &wc)))
                  in &near.
                let proof d := Rational.Law.order.subtraction.right.antitonicity &r &w &c &above.
                ex
                  (Ordered.irreflexivity _
                    (Closure.Reflexive.Law.left.absorption &near &d))
                  quodlibet.
Qed.

End nearness. (* IEEE754.nearness *)

(* A number of a format [F]: its bits, read as IEEE 754 reads them, and the
 * laws of that reading.
 *)
Module Model (F : Format). (* IEEE754.Model *)

(* IEEE754.Model.T *)
Inductive T : \Universe :=
  | introduction : F.Bits -> T.

(* What the bits of a number stand for: zero or an infinity with its sign, a
 * NaN with its sign and payload, or a finite value [m \mul 2^e] with its sign,
 * [e] the exponent of the least significant bit of [m].
 *)
Module Representation. (* IEEE754.Model.Representation *)

Module bounds. (* IEEE754.Model.Representation.bounds *)

(* A payload is not zero and has at most [t] bits. *)
(* IEEE754.Model.Representation.bounds.payload *)
(* [\Nat0.Fast -> \Bool] *)
Definition payload := \fun (n : \Nat0.Fast) .
  ((0%nat0_fast \precedes n)
    \and (n \precedes ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))).

(* [m] has exactly [p] bits and [e] runs from [emin \sub (p \sub 1)] to
 * [emax \sub (p \sub 1)], [p \sub 1] being [t].
 *)
(* IEEE754.Model.Representation.bounds.normal *)
(* [\Nat0.Fast -> Bin.Signed -> \Bool] *)
Definition normal := \fun (m : \Nat0.Fast) (e : Bin.Signed) .
  ((((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
    \precedes_or_equal_to m)
    \and (m \precedes ((10 \pow F.precision)%nat_fast \into \Nat0.Fast))
    \and ((F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed))
      \precedes_or_equal_to e)
    \and (e
      \precedes_or_equal_to (F.exponent.maximum \sub (F.width.significand.trailing \into Bin.Signed)))).

(* [m] is positive with fewer than [p] bits and [e] is [emin \sub (p \sub 1)]. *)
(* IEEE754.Model.Representation.bounds.subnormal *)
(* [\Nat0.Fast -> Bin.Signed -> \Bool] *)
Definition subnormal := \fun (m : \Nat0.Fast) (e : Bin.Signed) .
  ((0%nat0_fast \precedes m)
    \and (m \precedes ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))
    \and (e == (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed)))).

End bounds. (* IEEE754.Model.Representation.bounds *)

(* IEEE754.Model.Representation.T *)
Inductive T : \Universe :=
  | Zero     : Bit -> T
  | Infinity : Bit -> T
  | NaN
    : \forall (s : Bit) (payload : \Nat0.Fast),
        Assert (bounds.payload payload) -> T
  | Finite
    : \forall (s : Bit) (m : \Nat0.Fast) (e : Bin.Signed),
        Assert (bounds.normal m e \or bounds.subnormal m e) -> T.

#[export]
Abbreviation Representation := T.

Module test. (* IEEE754.Model.Representation.test *)

Module bounds := bounds. (* IEEE754.Model.Representation.test.bounds *)

(* The leading bit of a payload of [t] bits is 1: twice the payload reaches
 * [2^t].
 *)
(* IEEE754.Model.Representation.test.quiet *)
(* [\Nat0.Fast -> \Bool] *)
Definition quiet := \fun (n : \Nat0.Fast) .
  (((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
    \precedes_or_equal_to (10 \mul n)%nat0_fast).

End test. (* IEEE754.Model.Representation.test *)

End Representation. (* IEEE754.Model.Representation *)

#[export]
Abbreviation Representation := Representation.T.

Module field. (* IEEE754.Model.field *)

(* The sign bit, the highest. *)
(* IEEE754.Model.field.sign *)
(* [F.Bits -> Bit] *)
#[local]
Definition sign := \fun (x : F.Bits) .
  match ((F.convert.into.nat0.fast x \div (10 \pow F.width.significand.trailing)%nat_fast)
          \div (10 \pow F.width.exponent)%nat_fast)%nat0_fast with
  | Nat0.Fast.Zero       => 0%bit
  | Nat0.Fast.Positive _ => 1%bit
  end.

(* The biased exponent, the [w] bits below the sign bit. *)
(* IEEE754.Model.field.exponent *)
(* [F.Bits -> \Nat0.Fast] *)
#[local]
Definition exponent := \fun (x : F.Bits) .
  ((F.convert.into.nat0.fast x \div (10 \pow F.width.significand.trailing)%nat_fast)
    \modulo (10 \pow F.width.exponent)%nat_fast)%nat0_fast.

Module significand. (* IEEE754.Model.field.significand *)

(* The [t] lowest bits. *)
(* IEEE754.Model.field.significand.trailing *)
(* [F.Bits -> \Nat0.Fast] *)
#[local]
Definition trailing := \fun (x : F.Bits) .
  (F.convert.into.nat0.fast x \modulo (10 \pow F.width.significand.trailing)%nat_fast)%nat0_fast.

End significand. (* IEEE754.Model.field.significand *)

End field. (* IEEE754.Model.field *)

(* The bits with the sign [s], the biased exponent [exponent] and the trailing
 * significand [trailing].
 *)
(* IEEE754.Model.assemble *)
(* [Bit -> \Nat0.Fast -> \Nat0.Fast -> F.Bits] *)
#[local]
Definition assemble := \fun (s : Bit) (exponent : \Nat0.Fast) (trailing : \Nat0.Fast) .
  F.convert.from.nat0.fast
    (((s \into \Nat0.Fast)
      \mul ((10 \pow F.width.exponent)%nat_fast \into \Nat0.Fast)
      \add exponent)
      \mul ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
      \add trailing)%nat0_fast.

(* The three fields read as IEEE 754 reads them; a biased exponent of all
 * ones, [bias :: 1], is an infinity or a NaN. The fields of a format always
 * pass the checks and never exceed all ones; the branches for the other case
 * answer a zero or an infinity of the same sign.
 *)
(* IEEE754.Model.decode *)
(* [Bit -> \Nat0.Fast -> \Nat0.Fast -> Representation] *)
#[local]
Definition decode := \fun (s : Bit) (exponent : \Nat0.Fast) (trailing : \Nat0.Fast) .
  match exponent with
  | Nat0.Fast.Zero =>
      match trailing with
      | Nat0.Fast.Zero       => Representation.Zero s
      | Nat0.Fast.Positive _ =>
          Option.unwrap.or (Representation.Zero s)
            (Assert.guard
              (Representation.test.bounds.normal
                trailing (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed))
                \or Representation.test.bounds.subnormal
                  trailing (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed)))
              (Representation.Finite
                s trailing (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed))))
      end
  | Nat0.Fast.Positive q =>
      match (q <=> (F.bias :: 1)%nat_fast) with
      | Comparison.Less =>
          Option.unwrap.or (Representation.Zero s)
            (Assert.guard
              (Representation.test.bounds.normal
                (trailing
                  \add ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))%nat0_fast
                ((exponent \into Bin.Signed)
                  \sub (F.bias \into Bin.Signed)
                  \sub (F.width.significand.trailing \into Bin.Signed))
                \or Representation.test.bounds.subnormal
                  (trailing
                    \add ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))%nat0_fast
                  ((exponent \into Bin.Signed)
                    \sub (F.bias \into Bin.Signed)
                    \sub (F.width.significand.trailing \into Bin.Signed)))
              (Representation.Finite
                s
                (trailing
                  \add ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))%nat0_fast
                ((exponent \into Bin.Signed)
                  \sub (F.bias \into Bin.Signed)
                  \sub (F.width.significand.trailing \into Bin.Signed))))
      | Comparison.Equal   =>
          match trailing with
          | Nat0.Fast.Zero       => Representation.Infinity s
          | Nat0.Fast.Positive _ =>
              Option.unwrap.or (Representation.Infinity s)
                (Assert.guard (Representation.test.bounds.payload trailing)
                  (Representation.NaN s trailing))
          end
      | Comparison.Greater =>
          match trailing with
          | Nat0.Fast.Zero       => Representation.Infinity s
          | Nat0.Fast.Positive _ =>
              Option.unwrap.or (Representation.Infinity s)
                (Assert.guard (Representation.test.bounds.payload trailing)
                  (Representation.NaN s trailing))
          end
      end
  end.

(* The bits of a number. *)
#[export]
Instance T_into_bits
  : T \Into F.Bits :=
  {| Into.into :=
      \fun (x : T) .
        match x with
        | Model.introduction b => b
        end |}.

(* The number read as zero, an infinity, a NaN or a finite value. *)
#[export]
Instance T_into_representation
  : T \Into Representation :=
  {| Into.into :=
      \fun (x : T) .
        decode
          (field.sign (x \into F.Bits))
          (field.exponent (x \into F.Bits))
          (field.significand.trailing (x \into F.Bits)) |}.

(* The value of a zero or a finite number, [None] for an infinity or a NaN.
 * The value is unary inside, so this states laws and is not for computing.
 *)
#[export]
Instance T_into_option_rational
  : T \Into Option \Rational :=
  {| Into.into :=
      \fun (x : T) .
        match (x \into Representation) with
        | Representation.Zero _         => Some Rational.Zero
        | Representation.Infinity _     => None
        | Representation.NaN _ _ _      => None
        | Representation.Finite s m e _ =>
            let magnitude :=
              match e with
              | Bin.Signed.Negative k =>
                  Rational.make
                    ((m \into \Nat0) \into \Integer) ((10 \pow k)%nat_fast \into \Nat)
              | Bin.Signed.Zero =>
                  Rational.make ((m \into \Nat0) \into \Integer) Nat.One
              | Bin.Signed.Positive k =>
                  Rational.make
                    (((m \mul ((10 \pow k)%nat_fast \into \Nat0.Fast))%nat0_fast \into \Nat0)
                      \into \Integer)
                    Nat.One
              end
            in
            match s with
            | Bit.Zero => Some magnitude
            | Bit.One  => Some (\negate magnitude)
            end
        end |}.

(* The number with the given bits. *)
#[export]
Instance Bits_into_t
  : F.Bits \Into T :=
  {| Into.into := \fun (b : F.Bits) . Model.introduction b |}.

(* A normal value keeps [m] less its leading bit and its biased exponent
 * [e \add t \add bias]; a subnormal one keeps [m] over an exponent field of 0.
 *)
#[export]
Instance Representation_into_t
  : Representation \Into T :=
  {| Into.into :=
      \fun (r : Representation) .
        match r with
        | Representation.Zero s => (assemble s 0%nat0_fast 0%nat0_fast) \into T
        | Representation.Infinity s =>
            (assemble s ((F.bias :: 1)%nat_fast \into \Nat0.Fast) 0%nat0_fast) \into T
        | Representation.NaN s payload _ =>
            (assemble s ((F.bias :: 1)%nat_fast \into \Nat0.Fast) payload) \into T
        | Representation.Finite s m e _ =>
            match Representation.test.bounds.normal m e with
            | true =>
                (assemble s
                  (Option.unwrap.or 0%nat0_fast
                    ((e \add (F.width.significand.trailing \into Bin.Signed)
                      \add (F.bias \into Bin.Signed)) \into Option \Nat0.Fast))
                  (Nat0.Fast.sub.saturating m
                    ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))) \into T
            | false => (assemble s 0%nat0_fast m) \into T
            end
        end |}.

(* IEEE754.Model.classify *)
(* [T -> Classification] *)
Definition classify := \fun (x : T) .
  match (x \into Representation) with
  | Representation.Zero s =>
      match s with
      | Bit.Zero => Classification.PositiveZero
      | Bit.One  => Classification.NegativeZero
      end
  | Representation.Infinity s =>
      match s with
      | Bit.Zero => Classification.PositiveInfinity
      | Bit.One  => Classification.NegativeInfinity
      end
  | Representation.NaN _ payload _ =>
      match Representation.test.quiet payload with
      | true  => Classification.QuietNaN
      | false => Classification.SignalingNaN
      end
  | Representation.Finite s m e _ =>
      match Representation.test.bounds.normal m e, s with
      | true,  Bit.Zero => Classification.PositiveNormal
      | true,  Bit.One  => Classification.NegativeNormal
      | false, Bit.Zero => Classification.PositiveSubnormal
      | false, Bit.One  => Classification.NegativeSubnormal
      end
  end.

Module test. (* IEEE754.Model.test *)

(* IEEE754.Model.test.zero *)
(* [T -> \Bool] *)
Definition zero := \fun (x : T) .
  match classify x with
  | Classification.PositiveZero => true
  | Classification.NegativeZero => true
  | _                           => false
  end.

(* IEEE754.Model.test.subnormal *)
(* [T -> \Bool] *)
Definition subnormal := \fun (x : T) .
  match classify x with
  | Classification.PositiveSubnormal => true
  | Classification.NegativeSubnormal => true
  | _                                => false
  end.

(* IEEE754.Model.test.normal *)
(* [T -> \Bool] *)
Definition normal := \fun (x : T) .
  match classify x with
  | Classification.PositiveNormal => true
  | Classification.NegativeNormal => true
  | _                             => false
  end.

(* Zero, subnormal or normal. *)
(* IEEE754.Model.test.finite *)
(* [T -> \Bool] *)
Definition finite := \fun (x : T) .
  match classify x with
  | Classification.PositiveZero      => true
  | Classification.NegativeZero      => true
  | Classification.PositiveSubnormal => true
  | Classification.NegativeSubnormal => true
  | Classification.PositiveNormal    => true
  | Classification.NegativeNormal    => true
  | _                                => false
  end.

(* IEEE754.Model.test.infinite *)
(* [T -> \Bool] *)
Definition infinite := \fun (x : T) .
  match classify x with
  | Classification.PositiveInfinity => true
  | Classification.NegativeInfinity => true
  | _                               => false
  end.

(* IEEE754.Model.test.nan *)
(* [T -> \Bool] *)
Definition nan := \fun (x : T) .
  match classify x with
  | Classification.SignalingNaN => true
  | Classification.QuietNaN     => true
  | _                           => false
  end.

Module nan. (* IEEE754.Model.test.nan *)

(* IEEE754.Model.test.nan.signaling *)
(* [T -> \Bool] *)
Definition signaling := \fun (x : T) .
  match classify x with
  | Classification.SignalingNaN => true
  | _                           => false
  end.

(* IEEE754.Model.test.nan.quiet *)
(* [T -> \Bool] *)
Definition quiet := \fun (x : T) .
  match classify x with
  | Classification.QuietNaN => true
  | _                       => false
  end.

End nan. (* IEEE754.Model.test.nan *)

Module sign. (* IEEE754.Model.test.sign *)

(* The sign bit is 1, a NaN's included, as IEEE 754's isSignMinus reads it. *)
(* IEEE754.Model.test.sign.minus *)
(* [T -> \Bool] *)
Definition minus := \fun (x : T) .
  match (x \into Representation) with
  | Representation.Zero s         => Bit.convert.into.bool s
  | Representation.Infinity s     => Bit.convert.into.bool s
  | Representation.NaN s _ _      => Bit.convert.into.bool s
  | Representation.Finite s _ _ _ => Bit.convert.into.bool s
  end.

End sign. (* IEEE754.Model.test.sign *)

End test. (* IEEE754.Model.test *)

Module zero. (* IEEE754.Model.zero *)

(* IEEE754.Model.zero.positive *)
(* [T] *)
Definition positive := ((Representation.Zero 0%bit) \into T).

(* IEEE754.Model.zero.negative *)
(* [T] *)
Definition negative := ((Representation.Zero 1%bit) \into T).

End zero. (* IEEE754.Model.zero *)

Module infinity. (* IEEE754.Model.infinity *)

(* IEEE754.Model.infinity.positive *)
(* [T] *)
Definition positive := ((Representation.Infinity 0%bit) \into T).

(* IEEE754.Model.infinity.negative *)
(* [T] *)
Definition negative := ((Representation.Infinity 1%bit) \into T).

End infinity. (* IEEE754.Model.infinity *)

Module nan. (* IEEE754.Model.nan *)

(* The quiet NaN of sign 0 whose payload is its leading bit alone, [2^(t \sub 1)]. *)
(* IEEE754.Model.nan.quiet *)
(* [T] *)
Definition quiet :=
  (assemble 0%bit ((F.bias :: 1)%nat_fast \into \Nat0.Fast)
    (Nat0.Fast.halve ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))) \into T.

End nan. (* IEEE754.Model.nan *)

(* Two values are equal when their bits are: one sign, one exponent and one
 * trailing significand. So -0 and +0 differ, and a NaN equals itself.
 *)
(* IEEE754.Model.equal_to *)
(* [T -> T -> \Bool] *)
Definition equal_to := \fun (x : T) (y : T) .
  let a := x \into F.Bits in
  let b := y \into F.Bits in
  match field.sign a, field.sign b with
  | Bit.Zero, Bit.Zero =>
      (((field.exponent a) \product (field.significand.trailing a)) ==
        ((field.exponent b) \product (field.significand.trailing b)))
  | Bit.One, Bit.One =>
      (((field.exponent b) \product (field.significand.trailing b)) ==
        ((field.exponent a) \product (field.significand.trailing a)))
  | Bit.Zero, Bit.One => false
  | Bit.One, Bit.Zero => false
  end.

(* IEEE 754's [totalOrder], the standard's own term, spelled as it spells it. *)
Module totalOrder. (* IEEE754.Model.totalOrder *)

(* The order reads the bits as sign and magnitude: every negative value comes
 * before every positive one, and within one sign the biased exponent decides,
 * then the trailing significand, in reverse for the negative values. So -0
 * comes before +0, and a NaN lies beyond the infinity of its sign, where the
 * numeric order places neither.
 *)
(* IEEE754.Model.totalOrder.LessThan *)
(* [T -> T -> \Prop] *)
Definition LessThan := \fun (x : T) (y : T) .
  let a := x \into F.Bits in
  let b := y \into F.Bits in
  match field.sign a, field.sign b with
  | Bit.Zero, Bit.Zero =>
      Product.Precedes Nat0.Fast.LessThan Nat0.Fast.LessThan
        ((field.exponent a) \product (field.significand.trailing a))
        ((field.exponent b) \product (field.significand.trailing b))
  | Bit.One, Bit.One =>
      Product.Precedes Nat0.Fast.LessThan Nat0.Fast.LessThan
        ((field.exponent b) \product (field.significand.trailing b))
        ((field.exponent a) \product (field.significand.trailing a))
  | Bit.Zero, Bit.One => \Falsum
  | Bit.One, Bit.Zero => \Verum
  end.

(* IEEE754.Model.totalOrder.less_than *)
(* [T -> T -> \Bool] *)
Definition less_than := \fun (x : T) (y : T) .
  let a := x \into F.Bits in
  let b := y \into F.Bits in
  match field.sign a, field.sign b with
  | Bit.Zero, Bit.Zero =>
      (((field.exponent a) \product (field.significand.trailing a)) \precedes
        ((field.exponent b) \product (field.significand.trailing b)))
  | Bit.One, Bit.One =>
      (((field.exponent b) \product (field.significand.trailing b)) \precedes
        ((field.exponent a) \product (field.significand.trailing a)))
  | Bit.Zero, Bit.One => false
  | Bit.One, Bit.Zero => true
  end.

End totalOrder. (* IEEE754.Model.totalOrder *)

(* IEEE 754's comparison of values, the numeric order. *)
Module numeric. (* IEEE754.Model.numeric *)

(* [None], unordered, when either value is a NaN, [Equal] for two zeros of
 * any signs, and otherwise the answer of [totalOrder], which is the numeric
 * order on numbers that are not both zero.
 *)
(* IEEE754.Model.numeric.compare *)
(* [T -> T -> Option Comparison] *)
Definition compare := \fun (x : T) (y : T) .
  match (test.nan x \or test.nan y) with
  | true  => None
  | false =>
      match (test.zero x \and test.zero y) with
      | true  => Some Comparison.Equal
      | false =>
          Some
            match equal_to x y with
            | true  => Comparison.Equal
            | false =>
                match totalOrder.less_than x y with
                | true  => Comparison.Less
                | false => Comparison.Greater
                end
            end
      end
  end.

End numeric. (* IEEE754.Model.numeric *)

(* The two modes round to nearest and differ only at a tie, a value
 * exactly halfway between two neighbors: ties.away rounds half away
 * from zero (Mandarin: 四捨五入), ties.even rounds half to even, also
 * called banker's rounding (Mandarin: 四捨六入五成雙).
 *
 *    value    ties.away    ties.even
 *     2.4         2            2
 *     2.5         3            2
 *     3.5         4            4
 *     0.5         1            0
 *    -2.5        -3           -2
 *)
Module round. (* IEEE754.Model.round *)

(* The exponent of the leading bit of [a / d \mul 2^e]: [a / d] lies between
 * [2^(c \sub 1)] and [2^(c \add 1)] for [c] the difference of the lengths, and one
 * comparison tells which side of [2^c] it is on.
 *)
(* IEEE754.Model.round.exponent *)
(* [\Nat.Fast -> \Nat.Fast -> Bin.Signed -> Bin.Signed] *)
#[local]
Definition exponent := \fun (a : \Nat.Fast) (d : \Nat.Fast) (e : Bin.Signed) .
  match
    (((10 \pow Nat.Fast.length d \mul a)%nat_fast \into \Nat0.Fast) \precedes
      ((10 \pow Nat.Fast.length a \mul d)%nat_fast \into \Nat0.Fast))
  with
  | true  =>
    ((Nat.Fast.length a \into Bin.Signed) \sub (Nat.Fast.length d \into Bin.Signed) \add e \sub 1)%b
  | false => ((Nat.Fast.length a \into Bin.Signed) \sub (Nat.Fast.length d \into Bin.Signed) \add e)
  end.

(* The exponent of the least significant bit the result keeps, its quantum:
 * [p] bits from the leading one, and never below the least exponent.
 *)
(* IEEE754.Model.round.quantum *)
(* [\Nat.Fast -> \Nat.Fast -> Bin.Signed -> Bin.Signed] *)
#[local]
Definition quantum := \fun (a : \Nat.Fast) (d : \Nat.Fast) (e : Bin.Signed) .
  \max (round.exponent a d e \sub (F.width.significand.trailing \into Bin.Signed))
    (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed)).

(* [x / y] rounded to the nearest integer; at a tie it goes up when [up] says
 * so of the integer below.
 *)
(* IEEE754.Model.round.division *)
(* [(\Nat0.Fast -> \Bool) -> \Nat.Fast -> \Nat.Fast -> \Nat0.Fast] *)
#[local]
Definition division := \fun (up : \Nat0.Fast -> \Bool) (x : \Nat.Fast) (y : \Nat.Fast) .
  match ((((x \into \Nat0.Fast) \modulo y) \add ((x \into \Nat0.Fast) \modulo y))
    <=> (y \into \Nat0.Fast)) with
  | Comparison.Less    => ((x \into \Nat0.Fast) \div y)
  | Comparison.Equal   =>
      match up ((x \into \Nat0.Fast) \div y) with
      | true  => (\increment ((x \into \Nat0.Fast) \div y))
      | false => ((x \into \Nat0.Fast) \div y)
      end
  | Comparison.Greater => (\increment ((x \into \Nat0.Fast) \div y))
  end.

(* [a / d \mul 2^t] rounded to the nearest integer, the power of two in the
 * numerator or the denominator.
 *)
(* IEEE754.Model.round.quotient *)
(* [(\Nat0.Fast -> \Bool) -> \Nat.Fast -> \Nat.Fast -> Bin.Signed -> \Nat0.Fast] *)
#[local]
Definition quotient :=
  \fun (up : \Nat0.Fast -> \Bool) (a : \Nat.Fast) (d : \Nat.Fast) (t : Bin.Signed) .
  round.division up (scale t \mul a) (scale (\negate t) \mul d).

(* The representation of [m \mul 2^k] with the sign [s], for [m] at most [2^p]:
 * zero, [2^p] carried to the next exponent, the infinity of that sign past
 * the largest exponent, or the finite value.
 *)
(* IEEE754.Model.round.representation *)
(* [Bit -> \Nat0.Fast -> Bin.Signed -> Representation] *)
#[local]
Definition representation := \fun (s : Bit) (m : \Nat0.Fast) (k : Bin.Signed) .
  let significand :=
    match (m \precedes ((10 \pow F.precision)%nat_fast \into \Nat0.Fast)) with
    | true  => m
    | false => ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
    end
  in
  let exponent :=
    match (m \precedes ((10 \pow F.precision)%nat_fast \into \Nat0.Fast)) with
    | true  => k
    | false => (k \add 1)%b
    end
  in
  match significand with
  | Nat0.Fast.Zero       => Representation.Zero s
  | Nat0.Fast.Positive _ =>
      match
        (exponent
          \precedes_or_equal_to (F.exponent.maximum
            \sub (F.width.significand.trailing \into Bin.Signed)))
      with
      | true  =>
          Option.unwrap.or (Representation.Infinity s)
            (Assert.guard
              (Representation.test.bounds.normal significand exponent
                \or Representation.test.bounds.subnormal significand exponent)
              (Representation.Finite s significand exponent))
      | false => Representation.Infinity s
      end
  end.

(* The value [a / d \mul 2^e], rounded at its quantum. *)
(* IEEE754.Model.round.nearest *)
(* [(\Nat0.Fast -> \Bool) -> Bit -> \Nat0.Fast -> \Nat.Fast -> Bin.Signed -> Representation] *)
#[local]
Definition nearest :=
  \fun (up : \Nat0.Fast -> \Bool) (s : Bit) (n : \Nat0.Fast) (d : \Nat.Fast) (e : Bin.Signed) .
  match n with
  | Nat0.Fast.Zero       => Representation.Zero 0%bit
  | Nat0.Fast.Positive a =>
      round.representation s
        (round.quotient up a d (e \sub round.quantum a d e)) (round.quantum a d e)
  end.

Module ties. (* IEEE754.Model.round.ties *)

(* A tie goes up exactly when the integer below is odd. *)
(* IEEE754.Model.round.ties.even *)
(* [Bit -> \Nat0.Fast -> \Nat.Fast -> Bin.Signed -> T] *)
Definition even := \fun (s : Bit) (n : \Nat0.Fast) (d : \Nat.Fast) (e : Bin.Signed) .
  (round.nearest
    (\fun (q : \Nat0.Fast) .
      match q with
      | Nat0.Fast.Zero                             => false
      | 1%nat0_fast          => true
      | Nat0.Fast.Positive (Nat.Fast.AppendZero _) => false
      | Nat0.Fast.Positive (Nat.Fast.AppendOne _)  => true
      end)
    s n d e) \into T.

(* A tie always goes up, away from zero. *)
(* IEEE754.Model.round.ties.away *)
(* [Bit -> \Nat0.Fast -> \Nat.Fast -> Bin.Signed -> T] *)
Definition away := \fun (s : Bit) (n : \Nat0.Fast) (d : \Nat.Fast) (e : Bin.Signed) .
  ((round.nearest (\fun (_ : \Nat0.Fast) . true) s n d e) \into T).

End ties. (* IEEE754.Model.round.ties *)

End round. (* IEEE754.Model.round *)

(* IEEE754.Model.round *)
(* [Rounding -> Bit -> \Nat0.Fast -> \Nat.Fast -> Bin.Signed -> T] *)
Definition round := \fun (m : Rounding) .
  match m with
  | Rounding.TiesToEven => round.ties.even
  | Rounding.TiesToAway => round.ties.away
  end.

(* The sign bit flipped, a NaN's included. *)
(* IEEE754.Model.negate *)
(* [T -> T] *)
Definition negate := \fun (x : T) .
  (match (x \into Representation) with
   | Representation.Zero s         => Representation.Zero (\not s)%bit
   | Representation.Infinity s     => Representation.Infinity (\not s)%bit
   | Representation.NaN s n a      => Representation.NaN (\not s)%bit n a
   | Representation.Finite s n e a => Representation.Finite (\not s)%bit n e a
   end) \into T.

#[export]
Instance T_negate
  : Negate T T :=
  {| Negate.negate := negate |}.

(* The sign bit cleared, a NaN's included. *)
(* IEEE754.Model.abs *)
(* [T -> T] *)
Definition abs := \fun (x : T) .
  (match (x \into Representation) with
   | Representation.Zero _         => Representation.Zero 0%bit
   | Representation.Infinity _     => Representation.Infinity 0%bit
   | Representation.NaN _ n a      => Representation.NaN 0%bit n a
   | Representation.Finite _ n e a => Representation.Finite 0%bit n e a
   end) \into T.

Module add. (* IEEE754.Model.add *)

(* The sum of [(-1)^sx \mul mx \mul 2^ex] and [(-1)^sy \mul my \mul 2^ey], both read at
 * the lower exponent, rounded once; equal magnitudes of opposite signs give
 * [+0].
 *)
(* IEEE754.Model.add.finite *)
(* [Rounding -> Bit -> \Nat0.Fast -> Bin.Signed -> Bit -> \Nat0.Fast -> Bin.Signed -> T] *)
#[local]
Definition finite :=
  \fun (m : Rounding) (sx : Bit) (mx : \Nat0.Fast) (ex : Bin.Signed) (sy : Bit) (my : \Nat0.Fast)
    (ey : Bin.Signed) .
  let e  := \min ex ey in
  let ax := (((scale (ex \sub e)) \into \Nat0.Fast) \mul mx)%nat0_fast in
  let ay := (((scale (ey \sub e)) \into \Nat0.Fast) \mul my)%nat0_fast in
  match Bit.equal_to sx sy with
  | true  => round m sx (ax \add ay) Nat.Fast.Unity e
  | false =>
      match (ax <=> ay) with
      | Comparison.Less    => round m sy (Nat0.Fast.sub.saturating ay ax) Nat.Fast.Unity e
      | Comparison.Equal   => round m sx (Nat0.Fast.sub.saturating ax ay) Nat.Fast.Unity e
      | Comparison.Greater => round m sx (Nat0.Fast.sub.saturating ax ay) Nat.Fast.Unity e
      end
  end.

End add. (* IEEE754.Model.add *)

(* A NaN operand or infinities of opposite signs give [nan.quiet], an
 * infinity otherwise wins, two zeros give [-0] only when both are [-0], and a
 * zero leaves the other operand's value.
 *)
(* IEEE754.Model.add *)
(* [Rounding -> T -> T -> T] *)
Definition add := \fun (m : Rounding) (x : T) (y : T) .
  match (x \into Representation), (y \into Representation) with
  | Representation.NaN _ _ _, _ => nan.quiet
  | _, Representation.NaN _ _ _ => nan.quiet
  | Representation.Infinity sx, Representation.Infinity sy =>
      match Bit.equal_to sx sy with
      | true  => x
      | false => nan.quiet
      end
  | Representation.Infinity _, _ => x
  | _, Representation.Infinity _ => y
  | Representation.Zero sx, Representation.Zero sy =>
      ((Representation.Zero (sx \and sy)%bit) \into T)
  | Representation.Zero _, Representation.Finite sy my ey _ => round m sy my Nat.Fast.Unity ey
  | Representation.Finite sx mx ex _, Representation.Zero _ => round m sx mx Nat.Fast.Unity ex
  | Representation.Finite sx mx ex _, Representation.Finite sy my ey _ =>
      add.finite m sx mx ex sy my ey
  end.

(* IEEE754.Model.sub *)
(* [Rounding -> T -> T -> T] *)
Definition sub := \fun (m : Rounding) (x : T) (y : T) . add m x (\negate y).

(* A NaN operand, zero by infinity and infinity by zero give [nan.quiet];
 * otherwise the sign is the xor of the signs, and an infinity or a zero
 * operand gives an infinity or a zero.
 *)
(* IEEE754.Model.mul *)
(* [Rounding -> T -> T -> T] *)
Definition mul := \fun (m : Rounding) (x : T) (y : T) .
  match (x \into Representation), (y \into Representation) with
  | Representation.NaN _ _ _, _ => nan.quiet
  | _, Representation.NaN _ _ _ => nan.quiet
  | Representation.Infinity _, Representation.Zero _ => nan.quiet
  | Representation.Zero _, Representation.Infinity _ => nan.quiet
  | Representation.Infinity sx, Representation.Infinity sy =>
      ((Representation.Infinity (sx \xor sy)%bit) \into T)
  | Representation.Infinity sx, Representation.Finite sy _ _ _ =>
      ((Representation.Infinity (sx \xor sy)%bit) \into T)
  | Representation.Finite sx _ _ _, Representation.Infinity sy =>
      ((Representation.Infinity (sx \xor sy)%bit) \into T)
  | Representation.Zero sx, Representation.Zero sy =>
      ((Representation.Zero (sx \xor sy)%bit) \into T)
  | Representation.Zero sx, Representation.Finite sy _ _ _ =>
      ((Representation.Zero (sx \xor sy)%bit) \into T)
  | Representation.Finite sx _ _ _, Representation.Zero sy =>
      ((Representation.Zero (sx \xor sy)%bit) \into T)
  | Representation.Finite sx mx ex _, Representation.Finite sy my ey _ =>
      round m (sx \xor sy)%bit (mx \mul my) Nat.Fast.Unity (ex \add ey)
  end.

(* A NaN operand, two zeros and two infinities give [nan.quiet]; otherwise
 * the sign is the xor of the signs, an infinity or a zero divisor gives an
 * infinity, and a zero or an infinite divisor a zero. A finite significand is
 * never zero, so the branch for one reads it as a zero divisor.
 *)
(* IEEE754.Model.div *)
(* [Rounding -> T -> T -> T] *)
Definition div := \fun (m : Rounding) (x : T) (y : T) .
  match (x \into Representation), (y \into Representation) with
  | Representation.NaN _ _ _, _ => nan.quiet
  | _, Representation.NaN _ _ _ => nan.quiet
  | Representation.Infinity _, Representation.Infinity _ => nan.quiet
  | Representation.Zero _, Representation.Zero _ => nan.quiet
  | Representation.Infinity sx, Representation.Zero sy =>
      ((Representation.Infinity (sx \xor sy)%bit) \into T)
  | Representation.Infinity sx, Representation.Finite sy _ _ _ =>
      ((Representation.Infinity (sx \xor sy)%bit) \into T)
  | Representation.Finite sx _ _ _, Representation.Zero sy =>
      ((Representation.Infinity (sx \xor sy)%bit) \into T)
  | Representation.Zero sx, Representation.Infinity sy =>
      ((Representation.Zero (sx \xor sy)%bit) \into T)
  | Representation.Finite sx _ _ _, Representation.Infinity sy =>
      ((Representation.Zero (sx \xor sy)%bit) \into T)
  | Representation.Zero sx, Representation.Finite sy _ _ _ =>
      ((Representation.Zero (sx \xor sy)%bit) \into T)
  | Representation.Finite sx mx ex _, Representation.Finite sy my ey _ =>
      match my with
      | Nat0.Fast.Zero       =>
          ((Representation.Infinity (sx \xor sy)%bit) \into T)
      | Nat0.Fast.Positive b => round m (sx \xor sy)%bit mx b (ex \sub ey)
      end
  end.

Module root. (* IEEE754.Model.root *)

(* A NaN, [infinity.negative] and a negative nonzero value give [nan.quiet], and a zero
 * or [infinity.positive] is its own root. A positive value is [n \mul 4^k] for
 * [k = \negate (bias \add t)], one below the least exponent, and its root is [q \mul 2^k]
 * for the root [q] of [n] when no remainder is left, and lies strictly
 * between [q \mul 2^k] and [(q \add 1) \mul 2^k] otherwise, where [(q \add 1/2) \mul 2^k]
 * stands for it; a finite significand is never zero, so its branch gives [x].
 *)
(* IEEE754.Model.root.square *)
(* [Rounding -> T -> T] *)
Definition square := \fun (m : Rounding) (x : T) .
  match (x \into Representation) with
  | Representation.Zero _              => x
  | Representation.Infinity Bit.Zero   => x
  | Representation.Infinity Bit.One    => nan.quiet
  | Representation.NaN _ _ _           => nan.quiet
  | Representation.Finite Bit.One _ _ _ => nan.quiet
  | Representation.Finite Bit.Zero mx ex _ =>
      let k := Bin.Signed.Negative (F.bias \add F.width.significand.trailing) in
      match mx with
      | Nat0.Fast.Zero       => x
      | Nat0.Fast.Positive b =>
          match Nat0.Fast.root.square.nat.fast (scale (ex \sub k \sub k) \mul b)%nat_fast with
          | q \product Nat0.Fast.Zero => round m 0%bit q Nat.Fast.Unity k
          | q \product (Nat0.Fast.Positive _) =>
              round m 0%bit (10%nat0_fast \mul q \add 1)%nat0_fast 10%nat_fast k
          end
      end
  end.

End root. (* IEEE754.Model.root *)

Module Law. (* IEEE754.Model.Law *)

Module precision. (* IEEE754.Model.Law.precision *)

(* IEEE754.Model.Law.precision.doubling *)
#[local]
Lemma doubling
  : (10 \pow F.precision = (10 \pow F.width.significand.trailing) :: 0)%nat_fast.
Proof.
  leibniz F.Law.precision.specification in |- *.
  (* Stated for every [t], so that no step computes with the width itself. *)
  lemma general : \forall (t : \Nat.Fast), (10 \pow (\increment t) = (10 \pow t) :: 0)%nat_fast.
  {
    intro t.
    lemma facto
      : (10 \pow (\increment t))%nat_fast \into \Nat
        = ((10 \pow t) :: 0)%nat_fast \into \Nat.
    {
      lemma appended
        : ((10 \pow t) :: 0)%nat_fast \into \Nat
          = (((10 \pow t)%nat_fast \into \Nat) \add ((10 \pow t)%nat_fast \into \Nat))%n.
      {
        quod idem est.
      }
      leibniz
        -> &appended,
        -> (Nat.Fast.Law.conversion.exponentiation 10%nat_fast (\increment &t)),
        -> (Nat.Fast.Law.conversion.exponentiation 10%nat_fast &t),
        -> (Nat.Fast.Law.conversion.incrementation &t)
        in |- *.
      quod idem est.
    }
    ipso (Nat.Fast.Law.conversion.injectivity &facto).
  }
  ipso (&general F.width.significand.trailing).
Qed.

End precision. (* IEEE754.Model.Law.precision *)

Module bounds. (* IEEE754.Model.Law.bounds *)

Module normal. (* IEEE754.Model.Law.bounds.normal *)

(* IEEE754.Model.Law.bounds.normal.specification *)
Theorem specification
  : \forall (m : \Nat0.Fast) (e : Bin.Signed),
      Representation.test.bounds.normal m e
      = ((((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
          \precedes_or_equal_to m)
        \and (m \precedes ((10 \pow F.precision)%nat_fast \into \Nat0.Fast))
        \and ((F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed))
          \precedes_or_equal_to e)
        \and (e
          \precedes_or_equal_to
            (F.exponent.maximum \sub (F.width.significand.trailing \into Bin.Signed)))).
Proof.
  intros m e.
  quod idem est.
Qed.

End normal. (* IEEE754.Model.Law.bounds.normal *)

Module subnormal. (* IEEE754.Model.Law.bounds.subnormal *)

(* IEEE754.Model.Law.bounds.subnormal.specification *)
Theorem specification
  : \forall (m : \Nat0.Fast) (e : Bin.Signed),
      Representation.test.bounds.subnormal m e
      = ((0%nat0_fast \precedes m)
        \and (m \precedes ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))
        \and (e == (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed)))).
Proof.
  intros m e.
  quod idem est.
Qed.

End subnormal. (* IEEE754.Model.Law.bounds.subnormal *)

End bounds. (* IEEE754.Model.Law.bounds *)

Module decoding. (* IEEE754.Model.Law.decoding *)

(* IEEE754.Model.Law.decoding.specification *)
Theorem specification
  : \forall (s : Bit) (exponent : \Nat0.Fast) (trailing : \Nat0.Fast),
      decode s exponent trailing
      = match exponent with
        | Nat0.Fast.Zero =>
            match trailing with
            | Nat0.Fast.Zero       => Representation.Zero s
            | Nat0.Fast.Positive _ =>
                Option.unwrap.or (Representation.Zero s)
                  (Assert.guard
                    (Representation.test.bounds.normal
                      trailing (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed))
                      \or Representation.test.bounds.subnormal
                        trailing
                        (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed)))
                    (Representation.Finite
                      s trailing
                      (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed))))
            end
        | Nat0.Fast.Positive q =>
            match (q <=> (F.bias :: 1)%nat_fast) with
            | Comparison.Less =>
                Option.unwrap.or (Representation.Zero s)
                  (Assert.guard
                    (Representation.test.bounds.normal
                      (trailing
                        \add ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))%nat0_fast
                      ((exponent \into Bin.Signed)
                        \sub (F.bias \into Bin.Signed)
                        \sub (F.width.significand.trailing \into Bin.Signed))
                      \or Representation.test.bounds.subnormal
                        (trailing
                          \add ((10 \pow F.width.significand.trailing)%nat_fast
                            \into \Nat0.Fast))%nat0_fast
                        ((exponent \into Bin.Signed)
                          \sub (F.bias \into Bin.Signed)
                          \sub (F.width.significand.trailing \into Bin.Signed)))
                    (Representation.Finite
                      s
                      (trailing
                        \add ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))%nat0_fast
                      ((exponent \into Bin.Signed)
                        \sub (F.bias \into Bin.Signed)
                        \sub (F.width.significand.trailing \into Bin.Signed))))
            | Comparison.Equal   =>
                match trailing with
                | Nat0.Fast.Zero       => Representation.Infinity s
                | Nat0.Fast.Positive _ =>
                    Option.unwrap.or (Representation.Infinity s)
                      (Assert.guard (Representation.test.bounds.payload trailing)
                        (Representation.NaN s trailing))
                end
            | Comparison.Greater =>
                match trailing with
                | Nat0.Fast.Zero       => Representation.Infinity s
                | Nat0.Fast.Positive _ =>
                    Option.unwrap.or (Representation.Infinity s)
                      (Assert.guard (Representation.test.bounds.payload trailing)
                        (Representation.NaN s trailing))
                end
            end
        end.
Proof.
  intros s exponent trailing.
  quod idem est.
Qed.

End decoding. (* IEEE754.Model.Law.decoding *)

Module assembly. (* IEEE754.Model.Law.assembly *)

(* Below [2^w] and [2^t] the fields are read back as they were written. *)
(* IEEE754.Model.Law.assembly.retraction *)
#[local]
Lemma retraction
  : \forall (s : Bit) (exponent : \Nat0.Fast) (trailing : \Nat0.Fast),
      (exponent < ((10 \pow F.width.exponent)%nat_fast \into \Nat0.Fast))%nat0_fast
      -> (trailing < ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))%nat0_fast
      -> field.sign (assemble s exponent trailing) = s
        \Conjunction field.exponent (assemble s exponent trailing) = exponent
        \Conjunction field.significand.trailing (assemble s exponent trailing) = trailing.
Proof.
  lemma modulo_identity
    : \forall (n : \Nat0.Fast) (d : \Nat.Fast),
        (n < (d \into \Nat0.Fast) -> n \modulo d = n)%nat0_fast.
  {
    intros n d h.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in &h |- *.
    let proof facto := Nat0.Law.modulo.identity
      (&n \into \Nat0) (&d \into \Nat) &h.
    ipso facto.
  }
  lemma order_positional_boundedness
    : \forall (k : \Nat0.Fast) (q : \Nat0.Fast) (b : \Nat0.Fast) (r : \Nat0.Fast),
        (q < b -> r < k -> k \mul q \add r < k \mul b)%nat0_fast.
  {
    intros k q b r h l.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in &h, &l |- *.
    let proof facto := Nat0.Law.order.positional.boundedness
      (&k \into \Nat0) (&q \into \Nat0)
      (&b \into \Nat0) (&r \into \Nat0) &h &l.
    ipso facto.
  }
  intros s exponent trailing h k.
  lemma twice
    : (((10 \pow F.width.exponent)%nat_fast \into \Nat0.Fast)
      < ((10 \mul 10 \pow F.width.exponent)%nat_fast \into \Nat0.Fast))%nat0_fast.
  {
    unfold Nat0.Fast.LessThan in |- *.
    exists (10 \pow F.width.exponent)%nat_fast.
    ipso
      (congru (\into \Nat0.Fast), (nat_fast_addition_doubling (10 \pow F.width.exponent)%nat_fast)).
  }
  lemma high
    : ((&s \into \Nat0.Fast)
      \mul ((10 \pow F.width.exponent)%nat_fast \into \Nat0.Fast)
      \add &exponent
      < ((10 \mul 10 \pow F.width.exponent)%nat_fast \into \Nat0.Fast))%nat0_fast.
  {
    match &s with | | end.
    - ipso (Nat0.Fast.Law.order.strict.transitivity &h &twice).
    - let proof sum
        := addition_order_strict_monotonicity
          ((10 \pow F.width.exponent)%nat_fast \into \Nat0.Fast) &exponent
          ((10 \pow F.width.exponent)%nat_fast \into \Nat0.Fast)
          ((10 \pow F.width.exponent)%nat_fast \into \Nat0.Fast)
          ((refl ((10 \pow F.width.exponent)%nat_fast \into \Nat0.Fast)) \disj _) &h.
      leibniz
        (symm (multiplication_left_doubling ((10 \pow F.width.exponent)%nat_fast \into \Nat0.Fast)))
        in &sum.
      ipso &sum.
  }
  lemma below
    : (((&s \into \Nat0.Fast)
      \mul ((10 \pow F.width.exponent)%nat_fast \into \Nat0.Fast)
      \add &exponent)
        \mul ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
      \add &trailing
      < (F.modulus \into \Nat0.Fast))%nat0_fast.
  {
    leibniz F.Law.modulus.specification in |- *.
    leibniz
      -> (Nat.Fast.Law.multiplication.commutativity
        (10 \mul 10 \pow F.width.exponent)%nat_fast
          (10 \pow F.width.significand.trailing)%nat_fast),
      -> (Nat0.Fast.Law.multiplication.commutativity
        ((&s \into \Nat0.Fast)
          \mul ((10 \pow F.width.exponent)%nat_fast \into \Nat0.Fast)
          \add &exponent)%nat0_fast
        ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))
      in |- *.
    ipso
      (&order_positional_boundedness
        ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
        ((&s \into \Nat0.Fast)
          \mul ((10 \pow F.width.exponent)%nat_fast \into \Nat0.Fast)
          \add &exponent)%nat0_fast
        (((10 \mul 10 \pow F.width.exponent)%nat_fast \into \Nat0.Fast))
        &trailing &high &k).
  }
  let proof r
    := F.Law.conversion.reduction
      (((&s \into \Nat0.Fast)
        \mul ((10 \pow F.width.exponent)%nat_fast \into \Nat0.Fast)
        \add &exponent)
          \mul ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
        \add &trailing)%nat0_fast.
  leibniz
    (&modulo_identity
      (((&s \into \Nat0.Fast)
        \mul ((10 \pow F.width.exponent)%nat_fast \into \Nat0.Fast)
        \add &exponent)
          \mul ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
        \add &trailing)%nat0_fast
      F.modulus &below)
    in &r.
  unfold field.sign, field.exponent, field.significand.trailing, assemble in |- *.
  leibniz &r in |- *.
  match
    (division_uniqueness
      (((&s \into \Nat0.Fast)
        \mul ((10 \pow F.width.exponent)%nat_fast \into \Nat0.Fast)
        \add &exponent)
          \mul ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
        \add &trailing)%nat0_fast
      (10 \pow F.width.significand.trailing)%nat_fast
      ((&s \into \Nat0.Fast)
        \mul ((10 \pow F.width.exponent)%nat_fast \into \Nat0.Fast)
        \add &exponent)%nat0_fast
      &trailing
      ((refl _) \conj &k))
    with | quotient remainder end.
  leibniz
    -> &quotient,
    -> &remainder
    in |- *.
  match
    (division_uniqueness
      ((&s \into \Nat0.Fast)
        \mul ((10 \pow F.width.exponent)%nat_fast \into \Nat0.Fast)
        \add &exponent)%nat0_fast
      (10 \pow F.width.exponent)%nat_fast
      ((&s \into \Nat0.Fast))
      &exponent
      ((refl _) \conj &h))
    with | high_quotient high_remainder end.
  leibniz
    -> &high_quotient,
    -> &high_remainder
    in |- *.
  match &s with | | end.
  - ipso ((refl 0%bit) \conj ((refl &exponent) \conj (refl &trailing))).
  - ipso ((refl 1%bit) \conj ((refl &exponent) \conj (refl &trailing))).
Qed.

(* The bits are below [2 \mul 2^w \mul 2^t], so what lies above the exponent field
 * is 0 or 1, the sign bit.
 *)
(* IEEE754.Model.Law.assembly.section *)
#[local]
Lemma section
  : \forall (x : F.Bits),
      assemble (field.sign x) (field.exponent x) (field.significand.trailing x) = x.
Proof.
  lemma order_discreteness
    : \forall (n : \Nat0.Fast),
        (n < 1%nat0_fast)%nat0_fast -> n = Nat0.Fast.Zero.
  {
    intros n h.
    mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &h |- *.
    let proof below
      := modus aequans
          (Nat0.Law.order.discreteness (&n \into \Nat0) Nat0.Zero), &h.
    match &below with | same | less end.
    - ipso &same.
    - match &less with | k e end.
      match (Nat0.Law.addition.conicality _ _ &e) with | _ f end.
      ex &f quodlibet.
  }
  intro x.
  let proof bound := F.Law.conversion.boundedness &x.
  leibniz F.Law.modulus.specification in &bound.
  lemma narrow
    : \neg (10%nat0_fast
        <= (F.convert.into.nat0.fast &x \div (10 \pow F.width.significand.trailing)%nat_fast)
          \div (10 \pow F.width.exponent)%nat_fast)%nat0_fast.
  {
    intro h.
    let proof q
      := modus aequans
        (division_characterization
          10%nat0_fast
          (F.convert.into.nat0.fast &x
            \div (10 \pow F.width.significand.trailing)%nat_fast)%nat0_fast
          (10 \pow F.width.exponent)%nat_fast),
        &h.
    let proof n
      := modus aequans
        (division_characterization
          (10%nat0_fast
            \mul ((10 \pow F.width.exponent)%nat_fast \into \Nat0.Fast))%nat0_fast
          (F.convert.into.nat0.fast &x)
          (10 \pow F.width.significand.trailing)%nat_fast),
        &q.
    ex (order_strict_irreflexivity
          ((10 \mul 10 \pow F.width.exponent \mul 10 \pow F.width.significand.trailing)%nat_fast
            \into \Nat0.Fast)
          (Closure.Reflexive.Law.left.absorption &n &bound))
      quodlibet.
  }
  lemma cases
    : ((F.convert.into.nat0.fast &x \div (10 \pow F.width.significand.trailing)%nat_fast)
          \div (10 \pow F.width.exponent)%nat_fast = 0
      \Disjunction (F.convert.into.nat0.fast &x
        \div (10 \pow F.width.significand.trailing)%nat_fast)
                    \div (10 \pow F.width.exponent)%nat_fast
                      = 1%nat0_fast)%nat0_fast.
  {
    match
      (Ordered.trichotomy
        ((F.convert.into.nat0.fast &x \div (10 \pow F.width.significand.trailing)%nat_fast)
          \div (10 \pow F.width.exponent)%nat_fast)%nat0_fast
        1%nat0_fast)
      with | smaller | rest end.
    - ipso ((&order_discreteness _ &smaller) \disj _).
    - match &rest with | same | greater end.
      + disj _, &same.
      + let proof g
          : (10%nat0_fast
            <= (F.convert.into.nat0.fast &x \div (10 \pow F.width.significand.trailing)%nat_fast)
              \div (10 \pow F.width.exponent)%nat_fast)%nat0_fast
          := order_succession _ _ &greater.
        ex (&narrow &g) quodlibet.
  }
  unfold assemble, field.sign, field.exponent, field.significand.trailing in |- *.
  lemma bit
    : (match
          ((F.convert.into.nat0.fast &x \div (10 \pow F.width.significand.trailing)%nat_fast)
            \div (10 \pow F.width.exponent)%nat_fast)%nat0_fast
        with
        | Nat0.Fast.Zero       => 0%bit
        | Nat0.Fast.Positive _ => 1%bit
        end) \into \Nat0.Fast
      =((F.convert.into.nat0.fast &x \div (10 \pow F.width.significand.trailing)%nat_fast)
        \div (10 \pow F.width.exponent)%nat_fast)%nat0_fast.
  {
    match &cases with | zero | one end.
    - leibniz &zero in |- *.
      quod idem est.
    - leibniz &one in |- *.
      quod idem est.
  }
  leibniz &bit in |- *.
  match
    (division_specification
      (F.convert.into.nat0.fast &x \div (10 \pow F.width.significand.trailing)%nat_fast)%nat0_fast
      (10 \pow F.width.exponent)%nat_fast)
    with | high _ end.
  leibniz &high in |- *.
  match
    (division_specification
      (F.convert.into.nat0.fast &x) (10 \pow F.width.significand.trailing)%nat_fast)
    with | whole _ end.
  leibniz &whole in |- *.
  ipso (F.Law.conversion.section &x).
Qed.

End assembly. (* IEEE754.Model.Law.assembly *)

(* The exponent [e] of a normal value and its biased exponent [e \add t \add bias]
 * meet the bounds at the same places.
 *)
Module biasing. (* IEEE754.Model.Law.biasing *)

(* IEEE754.Model.Law.biasing.minimum *)
#[local]
Lemma minimum
  : \forall (e : Bin.Signed),
      ((F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed))
        \precedes_or_equal_to e)
      = (1%b
        \precedes_or_equal_to (e
          \add (F.width.significand.trailing \into Bin.Signed)
          \add (F.bias \into Bin.Signed))).
Proof.
  intro e.
  unfold (\precedes_or_equal_to) in |- *.
  leibniz?
    (signed_order_strict_right_translation
          &e (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed))
          (F.width.significand.trailing \into Bin.Signed)),
    (signed_order_strict_right_translation
          (&e \add (F.width.significand.trailing \into Bin.Signed))
          (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed)
            \add (F.width.significand.trailing \into Bin.Signed))
          (F.bias \into Bin.Signed)),
    (signed_addition_inversion_subtraction
      F.exponent.minimum (F.width.significand.trailing \into Bin.Signed)),
    F.Law.exponent.minimum.specification,
    F.Law.exponent.maximum.specification,
    (signed_addition_inversion_subtraction 1%b (F.bias \into Bin.Signed))
    in |- *.
  quod idem est.
Qed.

(* IEEE754.Model.Law.biasing.maximum *)
#[local]
Lemma maximum
  : \forall (e : Bin.Signed),
      (e
        \precedes_or_equal_to (F.exponent.maximum \sub (F.width.significand.trailing \into Bin.Signed)))
      = ((e \add (F.width.significand.trailing \into Bin.Signed) \add (F.bias \into Bin.Signed))
        \precedes_or_equal_to ((F.bias :: 0)%nat_fast \into Bin.Signed)).
Proof.
  intro e.
  lemma twice
    : ((F.bias \into Bin.Signed) \add (F.bias \into Bin.Signed))
      = ((F.bias :: 0)%nat_fast \into Bin.Signed).
  {
    ipso (congru (\into Bin.Signed), (nat_fast_addition_doubling F.bias)).
  }
  unfold (\precedes_or_equal_to) in |- *.
  leibniz?
    (signed_order_strict_right_translation
          (F.exponent.maximum \sub (F.width.significand.trailing \into Bin.Signed)) &e
          (F.width.significand.trailing \into Bin.Signed)),
    (signed_order_strict_right_translation
          (F.exponent.maximum \sub (F.width.significand.trailing \into Bin.Signed)
            \add (F.width.significand.trailing \into Bin.Signed))
          (&e \add (F.width.significand.trailing \into Bin.Signed))
          (F.bias \into Bin.Signed)),
    (signed_addition_inversion_subtraction
      F.exponent.maximum (F.width.significand.trailing \into Bin.Signed)),
    F.Law.exponent.maximum.specification,
    &twice
    in |- *.
  quod idem est.
Qed.

End biasing. (* IEEE754.Model.Law.biasing *)

Module conversion. (* IEEE754.Model.Law.conversion *)

Module into. (* IEEE754.Model.Law.conversion.into *)

Module bits. (* IEEE754.Model.Law.conversion.into.bits *)

(* IEEE754.Model.Law.conversion.into.bits.computation *)
Theorem computation : \forall (b : F.Bits), (Model.introduction b) \into F.Bits = b.
Proof.
  intro b.
  quod idem est.
Qed.

End bits. (* IEEE754.Model.Law.conversion.into.bits *)

Module representation. (* IEEE754.Model.Law.conversion.into.representation *)

(* IEEE754.Model.Law.conversion.into.representation.computation *)
Theorem computation
  : \forall (x : T),
      x \into Representation
      = decode
        (field.sign (x \into F.Bits))
        (field.exponent (x \into F.Bits))
        (field.significand.trailing (x \into F.Bits)).
Proof.
  intro x.
  quod idem est.
Qed.

End representation. (* IEEE754.Model.Law.conversion.into.representation *)

Module rational. (* IEEE754.Model.Law.conversion.into.rational *)

(* IEEE754.Model.Law.conversion.into.rational.computation *)
Theorem computation
  : \forall (x : T),
      x \into Option \Rational
      = match (x \into Representation) with
        | Representation.Zero _         => Some Rational.Zero
        | Representation.Infinity _     => None
        | Representation.NaN _ _ _      => None
        | Representation.Finite s m e _ =>
            let magnitude :=
              match e with
              | Bin.Signed.Negative k =>
                  Rational.make
                    ((m \into \Nat0) \into \Integer) ((10 \pow k)%nat_fast \into \Nat)
              | Bin.Signed.Zero =>
                  Rational.make ((m \into \Nat0) \into \Integer) Nat.One
              | Bin.Signed.Positive k =>
                  Rational.make
                    (((m \mul ((10 \pow k)%nat_fast \into \Nat0.Fast))%nat0_fast \into \Nat0)
                      \into \Integer)
                    Nat.One
              end
            in
            match s with
            | Bit.Zero => Some magnitude
            | Bit.One  => Some (\negate magnitude)
            end
        end.
Proof.
  intro x.
  quod idem est.
Qed.

End rational. (* IEEE754.Model.Law.conversion.into.rational *)

End into. (* IEEE754.Model.Law.conversion.into *)

Module from. (* IEEE754.Model.Law.conversion.from *)

Module representation. (* IEEE754.Model.Law.conversion.from.representation *)

Module zero. (* IEEE754.Model.Law.conversion.from.representation.zero *)

(* IEEE754.Model.Law.conversion.from.representation.zero.computation *)
Theorem computation
  : \forall (s : Bit),
      (Representation.Zero s) \into T = (assemble s 0%nat0_fast 0%nat0_fast) \into T.
Proof.
  intro s.
  quod idem est.
Qed.

End zero. (* IEEE754.Model.Law.conversion.from.representation.zero *)

Module infinity. (* IEEE754.Model.Law.conversion.from.representation.infinity *)

(* IEEE754.Model.Law.conversion.from.representation.infinity.computation *)
Theorem computation
  : \forall (s : Bit),
      (Representation.Infinity s) \into T
      = (assemble s ((F.bias :: 1)%nat_fast \into \Nat0.Fast) 0%nat0_fast) \into T.
Proof.
  intro s.
  quod idem est.
Qed.

End infinity. (* IEEE754.Model.Law.conversion.from.representation.infinity *)

Module nan. (* IEEE754.Model.Law.conversion.from.representation.nan *)

(* IEEE754.Model.Law.conversion.from.representation.nan.computation *)
Theorem computation
  : \forall (s : Bit) (payload : \Nat0.Fast) (a : Assert (Representation.test.bounds.payload payload)),
      (Representation.NaN s payload a) \into T
      = (assemble s ((F.bias :: 1)%nat_fast \into \Nat0.Fast) payload) \into T.
Proof.
  intros s payload a.
  quod idem est.
Qed.

End nan. (* IEEE754.Model.Law.conversion.from.representation.nan *)

Module finite. (* IEEE754.Model.Law.conversion.from.representation.finite *)

(* IEEE754.Model.Law.conversion.from.representation.finite.computation *)
Theorem computation
  : \forall (s : Bit) (m : \Nat0.Fast) (e : Bin.Signed)
      (a : Assert (Representation.test.bounds.normal m e \or Representation.test.bounds.subnormal m e)),
      (Representation.Finite s m e a) \into T
      = match Representation.test.bounds.normal m e with
        | true =>
            (assemble s
              (Option.unwrap.or 0%nat0_fast
                ((e \add (F.width.significand.trailing \into Bin.Signed)
                  \add (F.bias \into Bin.Signed)) \into Option \Nat0.Fast))
              (Nat0.Fast.sub.saturating m
                ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))) \into T
        | false => (assemble s 0%nat0_fast m) \into T
        end.
Proof.
  intros s m e a.
  quod idem est.
Qed.

End finite. (* IEEE754.Model.Law.conversion.from.representation.finite *)

End representation. (* IEEE754.Model.Law.conversion.from.representation *)

End from. (* IEEE754.Model.Law.conversion.from *)

Module bits. (* IEEE754.Model.Law.conversion.bits *)

(* IEEE754.Model.Law.conversion.bits.retraction *)
Theorem retraction : \forall (b : F.Bits), (b \into T) \into F.Bits = b.
Proof.
  intro b.
  quod idem est.
Qed.

(* IEEE754.Model.Law.conversion.bits.section *)
Theorem section : \forall (x : T), (x \into F.Bits) \into T = x.
Proof.
  intro x.
  match &x with | introduction b end.
  quod idem est.
Qed.

End bits. (* IEEE754.Model.Law.conversion.bits *)

Module representation. (* IEEE754.Model.Law.conversion.representation *)

(* IEEE754.Model.Law.conversion.representation.reading *)
#[local]
Lemma reading
  : \forall (s : Bit) (exponent : \Nat0.Fast) (trailing : \Nat0.Fast),
      (exponent < ((10 \pow F.width.exponent)%nat_fast \into \Nat0.Fast))%nat0_fast
      -> (trailing < ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))%nat0_fast
      -> ((assemble s exponent trailing) \into T) \into Representation
        = decode s exponent trailing.
Proof.
  intros s exponent trailing h k.
  match (assembly.retraction &s &exponent &trailing &h &k) with | sign rest end.
  match &rest with | biased low end.
  leibniz
    -> (conversion.into.representation.computation ((assemble &s &exponent &trailing) \into T)),
    -> (conversion.bits.retraction (assemble &s &exponent &trailing)),
    -> &sign,
    -> &biased,
    -> &low
    in |- *.
  quod idem est.
Qed.

(* IEEE754.Model.Law.conversion.representation.decoding *)
#[local]
Lemma decoding
  : \forall (s : Bit) (exponent : \Nat0.Fast) (trailing : \Nat0.Fast),
      (exponent < ((10 \pow F.width.exponent)%nat_fast \into \Nat0.Fast))%nat0_fast
      -> (trailing < ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))%nat0_fast
      -> ((decode s exponent trailing) \into T)
        = ((assemble s exponent trailing) \into T).
Proof.
  intros s exponent trailing h k.
  match &exponent with | | q end.
  - match &trailing with | | r end.
    + quod idem est.
    + lemma short
        : Representation.test.bounds.normal
            (&r \into \Nat0.Fast)
              (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed))
          = false.
      {
        unfold Representation.test.bounds.normal in |- *.
        leibniz
          (modus aequans
            (Ordered.Law.order.refutation
              ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
              (&r \into \Nat0.Fast)),
            &k)
          in |- *.
        quod idem est.
      }
      lemma sub
        : Representation.test.bounds.subnormal
            (&r \into \Nat0.Fast)
              (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed))
          = true.
      {
        unfold Representation.test.bounds.subnormal in |- *.
        leibniz
          -> (modus aequans
            (Ordered.reflection
              (&r \into \Nat0.Fast)
              ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)),
            &k),
          -> (modus aequans
            (Setoid.Decidable.reflection
              (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed))
              (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed))),
            (refl (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed))))
          in |- *.
        quod idem est.
      }
      lemma a
        : Assert
            (Representation.test.bounds.normal
              (&r \into \Nat0.Fast)
                (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed))
            \or Representation.test.bounds.subnormal
              (&r \into \Nat0.Fast)
              (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed))).
      {
        leibniz
          -> &short,
          -> &sub
          in |- *.
        simpl.
        ipso \verum.
      }
      unfold decode in |- *.
      leibniz (symm (Nat0.Fast.Law.conversion.from.nat.fast.computation &r)) in |- *.
      leibniz
        (Assert.Law.guarding.evaluation _
          (Representation.Finite
            &s (&r \into \Nat0.Fast)
              (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed)))
          &a)
        in |- *.
      unfold Option.unwrap.or in |- *.
      leibniz
        -> (conversion.from.representation.finite.computation
          &s (&r \into \Nat0.Fast)
          (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed)) &a),
        -> &short
        in |- *.
      quod idem est.
  - leibniz (symm (Nat0.Fast.Law.conversion.from.nat.fast.computation &q)) in |- *.
    match (&q <=> (F.bias :: 1)%nat_fast) with | Less | Equal | Greater end |- c.
    + lemma above
        : (&trailing
          \add ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
          < ((10 \pow F.precision)%nat_fast \into \Nat0.Fast))%nat0_fast.
      {
        leibniz precision.doubling in |- *.
        let proof m
          := addition_order_strict_monotonicity
            ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast) &trailing
            ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
            ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
            ((refl ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)) \disj _)
            &k.
        leibniz
          (Nat0.Fast.Law.addition.commutativity
            ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast) &trailing)
          in &m.
        leibniz
          (symm
            (multiplication_left_doubling
              ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)))
          in &m.
        ipso &m.
      }
      let proof one
        : (1 <= (&q \into Bin.Signed))%b
        := modus aequans
          (signed_order_incrementation_specification 0%b (&q \into Bin.Signed)),
          (signed_order_sign_positivity &q).
      let proof signed := &c.
      leibniz
        (Ordered.Law.comparison.embedding (\into Bin.Signed)
          Bin.Signed.Law.conversion.from.nat.fast.order &q (F.bias :: 1)%nat_fast)
        in &signed.
      let proof below
        : ((&q \into Bin.Signed) < ((F.bias :: 0)%nat_fast \into Bin.Signed) \add 1)%b
        := modus aequans
          (Ordered.Law.comparison.strict.specification
            (&q \into Bin.Signed) (((F.bias :: 1)%nat_fast \into Bin.Signed))),
          &signed.
      let proof top
        : ((&q \into Bin.Signed) <= ((F.bias :: 0)%nat_fast \into Bin.Signed))%b
        := modus aequans
          (signed_order_discreteness
            (&q \into Bin.Signed) (((F.bias :: 0)%nat_fast \into Bin.Signed))),
          &below.
      lemma normal
        : Representation.test.bounds.normal
            (&trailing
              \add ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))%nat0_fast
            ((&q \into Bin.Signed)
              \sub (F.bias \into Bin.Signed)
              \sub (F.width.significand.trailing \into Bin.Signed))
          = true.
      {
        unfold Representation.test.bounds.normal in |- *.
        leibniz
          -> (biasing.minimum
            ((&q \into Bin.Signed)
              \sub (F.bias \into Bin.Signed)
              \sub (F.width.significand.trailing \into Bin.Signed))),
          -> (biasing.maximum
            ((&q \into Bin.Signed)
              \sub (F.bias \into Bin.Signed)
              \sub (F.width.significand.trailing \into Bin.Signed))),
          -> (signed_addition_inversion_subtraction
            ((&q \into Bin.Signed) \sub (F.bias \into Bin.Signed))
            (F.width.significand.trailing \into Bin.Signed)),
          -> (signed_addition_inversion_subtraction (&q \into Bin.Signed) (F.bias \into Bin.Signed)),
          -> (modus aequans
            (Ordered.Law.order.reflection
              ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
              (&trailing
                \add ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))%nat0_fast),
            (addition_right_order_extensivity
              &trailing ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))),
          -> (modus aequans
            (Ordered.reflection
              (&trailing
                \add ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))%nat0_fast
              ((10 \pow F.precision)%nat_fast \into \Nat0.Fast)),
            &above),
          -> (modus aequans
            (Ordered.Law.order.reflection
              1%b (&q \into Bin.Signed)),
            &one),
          -> (modus aequans
            (Ordered.Law.order.reflection
              (&q \into Bin.Signed) (((F.bias :: 0)%nat_fast \into Bin.Signed))),
            &top)
          in |- *.
        quod idem est.
      }
      lemma a
        : Assert
            (Representation.test.bounds.normal
              (&trailing
                \add ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))%nat0_fast
              ((&q \into Bin.Signed)
                \sub (F.bias \into Bin.Signed)
                \sub (F.width.significand.trailing \into Bin.Signed))
            \or Representation.test.bounds.subnormal
              (&trailing
                \add ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))%nat0_fast
              ((&q \into Bin.Signed)
                \sub (F.bias \into Bin.Signed)
                \sub (F.width.significand.trailing \into Bin.Signed))).
      {
        leibniz &normal in |- *.
        simpl.
        ipso \verum.
      }
      lemma facto
        : decode &s (&q \into \Nat0.Fast) &trailing
          = Option.unwrap.or (Representation.Zero &s)
              (Assert.guard
                (Representation.test.bounds.normal
                  (&trailing
                    \add ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))%nat0_fast
                  ((&q \into Bin.Signed)
                    \sub (F.bias \into Bin.Signed)
                    \sub (F.width.significand.trailing \into Bin.Signed))
                \or Representation.test.bounds.subnormal
                  (&trailing
                    \add ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))%nat0_fast
                  ((&q \into Bin.Signed)
                    \sub (F.bias \into Bin.Signed)
                    \sub (F.width.significand.trailing \into Bin.Signed)))
                (Representation.Finite
                  &s
                  (&trailing
                    \add ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))%nat0_fast
                  ((&q \into Bin.Signed)
                    \sub (F.bias \into Bin.Signed)
                    \sub (F.width.significand.trailing \into Bin.Signed)))).
      {
        leibniz (Nat0.Fast.Law.conversion.from.nat.fast.computation &q) in |- *.
        unfold decode in |- *.
        leibniz &c in |- *.
        quod idem est.
      }
      lemma back
        : (Representation.Finite
            &s
            (&trailing
              \add ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))%nat0_fast
            ((&q \into Bin.Signed)
              \sub (F.bias \into Bin.Signed)
              \sub (F.width.significand.trailing \into Bin.Signed))
            &a) \into T
          = (assemble &s
              (Option.unwrap.or 0%nat0_fast
                (((&q \into Bin.Signed)
                  \sub (F.bias \into Bin.Signed)
                  \sub (F.width.significand.trailing \into Bin.Signed)
                  \add (F.width.significand.trailing \into Bin.Signed)
                  \add (F.bias \into Bin.Signed)) \into Option \Nat0.Fast))
              (Nat0.Fast.sub.saturating
                (&trailing
                  \add ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))%nat0_fast
                ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))) \into T.
      {
        leibniz
          -> (conversion.from.representation.finite.computation
            &s
            (&trailing
              \add ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))%nat0_fast
            ((&q \into Bin.Signed)
              \sub (F.bias \into Bin.Signed)
              \sub (F.width.significand.trailing \into Bin.Signed))
            &a),
          -> &normal
          in |- *.
        quod idem est.
      }
      leibniz
        -> &facto,
        -> (Assert.Law.guarding.evaluation _
          (Representation.Finite
            &s
            (&trailing
              \add ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))%nat0_fast
            ((&q \into Bin.Signed)
              \sub (F.bias \into Bin.Signed)
              \sub (F.width.significand.trailing \into Bin.Signed)))
          &a)
        in |- *.
      unfold Option.unwrap.or in |- *.
      leibniz
        -> &back,
        -> (signed_addition_inversion_subtraction
          ((&q \into Bin.Signed) \sub (F.bias \into Bin.Signed))
            (F.width.significand.trailing \into Bin.Signed)),
        -> (signed_addition_inversion_subtraction (&q \into Bin.Signed) (F.bias \into Bin.Signed)),
        -> (subtraction_saturating_inversion_addition
          &trailing ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))
        in |- *.
      quod idem est.
    + let proof same
        := modus aequans
          (Ordered.Law.comparison.equality.specification
            &q (F.bias :: 1)%nat_fast),
          &c.
      match &trailing with | | r end.
      * lemma facto
          : decode &s (&q \into \Nat0.Fast) 0%nat0_fast = Representation.Infinity &s.
        {
          leibniz (Nat0.Fast.Law.conversion.from.nat.fast.computation &q) in |- *.
          unfold decode in |- *.
          leibniz &c in |- *.
          quod idem est.
        }
        leibniz
          -> &facto,
          -> &same
          in |- *.
        quod idem est.
      * leibniz (symm (Nat0.Fast.Law.conversion.from.nat.fast.computation &r)) in |- *.
        lemma payload : Representation.test.bounds.payload (&r \into \Nat0.Fast) = true.
        {
          unfold Representation.test.bounds.payload in |- *.
          leibniz
            (modus aequans
              (Ordered.reflection
                (&r \into \Nat0.Fast)
                ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)),
              &k)
            in |- *.
          quod idem est.
        }
        lemma a : Assert (Representation.test.bounds.payload (&r \into \Nat0.Fast)).
        {
          leibniz &payload in |- *.
          simpl.
          ipso \verum.
        }
        lemma facto
          : decode &s (&q \into \Nat0.Fast) (&r \into \Nat0.Fast)
            = Option.unwrap.or (Representation.Infinity &s)
                (Assert.guard (Representation.test.bounds.payload (&r \into \Nat0.Fast))
                  (Representation.NaN &s (&r \into \Nat0.Fast))).
        {
          leibniz
            -> (Nat0.Fast.Law.conversion.from.nat.fast.computation &q),
            -> (Nat0.Fast.Law.conversion.from.nat.fast.computation &r)
            in |- *.
          unfold decode in |- *.
          leibniz &c in |- *.
          quod idem est.
        }
        leibniz
          -> &facto,
          -> (Assert.Law.guarding.evaluation _ (Representation.NaN &s (&r \into \Nat0.Fast)) &a),
          -> &same
          in |- *.
        quod idem est.
    + lemma reversed : ((F.bias :: 1)%nat_fast <=> &q) = Comparison.Less.
      {
        leibniz
          -> (Ordered.Law.comparison.antisymmetry (F.bias :: 1)%nat_fast &q),
          -> &c
          in |- *.
        quod idem est.
      }
      leibniz
        (Ordered.Law.comparison.embedding (\into \Nat0.Fast)
          Nat0.Fast.Law.conversion.from.nat.fast.order (F.bias :: 1)%nat_fast &q)
        in &reversed.
      let proof above
        : (((F.bias :: 1)%nat_fast \into \Nat0.Fast) < (&q \into \Nat0.Fast))%nat0_fast
        := modus aequans
          (Ordered.Law.comparison.strict.specification
            ((F.bias :: 1)%nat_fast \into \Nat0.Fast) (&q \into \Nat0.Fast)),
          &reversed.
      let proof next
        : (((10 \mul (\increment F.bias))%nat_fast \into \Nat0.Fast)
          <= (&q \into \Nat0.Fast))%nat0_fast
        := order_succession _ _ &above.
      leibniz (symm F.Law.bias.specification) in &h.
      ex (order_strict_irreflexivity
            (((10 \mul (\increment F.bias))%nat_fast \into \Nat0.Fast))
            (Closure.Reflexive.Law.left.absorption &next &h))
        quodlibet.
Qed.

(* IEEE754.Model.Law.conversion.representation.retraction *)
Theorem retraction
  : \forall (r : Representation), ((r \into T) \into Representation) = r.
Proof.
  intro r.
  lemma zero_exponent : (0 < ((10 \pow F.width.exponent)%nat_fast \into \Nat0.Fast))%nat0_fast.
  {
    unfold Nat0.Fast.LessThan in |- *.
    exists (10 \pow F.width.exponent)%nat_fast.
    quod idem est.
  }
  lemma zero_trailing :
    (0 < ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))%nat0_fast.
  {
    unfold Nat0.Fast.LessThan in |- *.
    exists (10 \pow F.width.significand.trailing)%nat_fast.
    quod idem est.
  }
  lemma all_ones
    : (((F.bias :: 1)%nat_fast \into \Nat0.Fast)
      < ((10 \pow F.width.exponent)%nat_fast \into \Nat0.Fast))%nat0_fast.
  {
    leibniz (symm F.Law.bias.specification) in |- *.
    unfold Nat0.Fast.LessThan in |- *.
    exists Nat.Fast.Unity.
    quod idem est.
  }
  match &r with | s | s | s payload a | s m e a end.
  - leibniz (conversion.from.representation.zero.computation &s) in |- *.
    leibniz
      (conversion.representation.reading
        &s 0%nat0_fast 0%nat0_fast &zero_exponent &zero_trailing)
      in |- *.
    quod idem est.
  - leibniz (conversion.from.representation.infinity.computation &s) in |- *.
    leibniz
      (conversion.representation.reading
        &s ((F.bias :: 1)%nat_fast \into \Nat0.Fast) 0%nat0_fast &all_ones &zero_trailing)
      in |- *.
    leibniz (Nat0.Fast.Law.conversion.from.nat.fast.computation (F.bias :: 1)%nat_fast) in |- *.
    unfold decode in |- *.
    leibniz
      (Ordered.Law.comparison.reflexivity (F.bias :: 1)%nat_fast)
      in |- *.
    quod idem est.
  - let proof t
      : ((0%nat0_fast \precedes &payload)
        \and (&payload \precedes ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)))
        = true
      := modus aequans (Assert.Law.specification (Representation.test.bounds.payload &payload)), &a.
    modus aequans (Bool.Law.and.truth.specification _ _), &t |- parts.
    match &parts with | positive small end.
    let proof below
      := modus aequans
        (Ordered.reflection
          &payload ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)),
        &small.
    match &payload with | | p end.
    + ex
        (order_strict_irreflexivity _
          (modus aequans (Ordered.reflection 0%nat0_fast 0%nat0_fast), &positive))
        quodlibet.
    + leibniz (conversion.from.representation.nan.computation &s (Nat0.Fast.Positive &p) &a)
        in |- *.
      leibniz
        (conversion.representation.reading
          &s ((F.bias :: 1)%nat_fast \into \Nat0.Fast) (Nat0.Fast.Positive &p)
          &all_ones &below)
        in |- *.
      lemma facto
        : decode &s ((F.bias :: 1)%nat_fast \into \Nat0.Fast) (Nat0.Fast.Positive &p)
          = Option.unwrap.or (Representation.Infinity &s)
              (Assert.guard (Representation.test.bounds.payload (Nat0.Fast.Positive &p))
                (Representation.NaN &s (Nat0.Fast.Positive &p))).
      {
        leibniz (Nat0.Fast.Law.conversion.from.nat.fast.computation (F.bias :: 1)%nat_fast)
          in |- *.
        unfold decode in |- *.
        leibniz
          (Ordered.Law.comparison.reflexivity (F.bias :: 1)%nat_fast)
          in |- *.
        quod idem est.
      }
      leibniz
        -> &facto,
        -> (Assert.Law.guarding.evaluation _ (Representation.NaN &s (Nat0.Fast.Positive &p)) &a)
        in |- *.
      quod idem est.
  - lemma cases
      : Representation.test.bounds.normal &m &e = true
        \Disjunction Representation.test.bounds.normal &m &e = false.
    {
      match (Representation.test.bounds.normal &m &e) with | | end.
      - ipso ((refl true) \disj _).
      - ipso (_ \disj (refl false)).
    }
    match &cases with | n | n end.
    + lemma back
        : ((Representation.Finite &s &m &e &a) \into T)
          = (assemble &s
              (Option.unwrap.or 0%nat0_fast
                ((&e
                  \add (F.width.significand.trailing \into Bin.Signed)
                  \add (F.bias \into Bin.Signed)) \into Option \Nat0.Fast))
              (Nat0.Fast.sub.saturating &m
                ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))) \into T.
      {
        leibniz
          -> (conversion.from.representation.finite.computation &s &m &e &a),
          -> &n
          in |- *.
        quod idem est.
      }
      let proof t := &n.
      leibniz (bounds.normal.specification &m &e) in &t.
      modus aequans (Bool.Law.and.truth.specification _ _), &t |- t1.
      match &t1 with | t2 upper end.
      modus aequans (Bool.Law.and.truth.specification _ _), &t2 |- t3.
      match &t3 with | t4 lower end.
      modus aequans (Bool.Law.and.truth.specification _ _), &t4 |- t5.
      match &t5 with | wide narrow end.
      leibniz (biasing.minimum &e) in &lower.
      leibniz (biasing.maximum &e) in &upper.
      let proof least
        := modus aequans
          (Ordered.Law.order.reflection
            ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast) &m),
          &wide.
      let proof most
        := modus aequans
          (Ordered.reflection
            &m ((10 \pow F.precision)%nat_fast \into \Nat0.Fast)),
          &narrow.
      let proof whole := subtraction_saturating_specification _ _ &least.
      lemma rest
        : (Nat0.Fast.sub.saturating &m ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
          < ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))%nat0_fast.
      {
        leibniz?
          precision.doubling,
          (nat_fast_addition_doubling (10 \pow F.width.significand.trailing)%nat_fast),
          &whole,
          (Nat0.Fast.Law.conversion.from.nat.fast.addition
            (10 \pow F.width.significand.trailing)%nat_fast
            (10 \pow F.width.significand.trailing)%nat_fast)
          in &most.
        match
          (((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
            \precedes_or_equal_to
            (Nat0.Fast.sub.saturating &m
              ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)))
          with | | end |- f.
        - let proof g
            := modus aequans
              (Ordered.Law.order.reflection
                ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
                (Nat0.Fast.sub.saturating &m
                  ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))),
              &f.
          let proof raised
            := addition_order_monotonicity
              ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
              ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
              (Nat0.Fast.sub.saturating &m
                ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))
              &g.
          ex (order_strict_irreflexivity
                (((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
                  \add ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))%nat0_fast
                (Closure.Reflexive.Law.left.absorption &raised &most))
            quodlibet.
        - ipso
            (modus aequans
              (Ordered.Law.order.refutation
                ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
                (Nat0.Fast.sub.saturating &m
                  ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))),
              &f).
      }
      match ((&e \add (F.width.significand.trailing \into Bin.Signed) \add (F.bias \into Bin.Signed))) with
      | p
      |
      | q
      end |- y.
      * let proof l
          := modus aequans (Ordered.Law.order.reflection 1%b (Bin.Signed.Negative &p)), &lower.
        let proof n
          := Bin.Signed.Law.order.strict.transitivity
            (Closure.Reflexive.Law.left.absorption &l (signed_order_sign_negativity &p))
            (signed_order_sign_positivity Nat.Fast.Unity).
        leibniz (Bin.Signed.Law.conversion.from.nat.fast.computation Nat.Fast.Unity) in &n.
        ex (signed_order_strict_irreflexivity _ &n) quodlibet.
      * let proof l := modus aequans (Ordered.Law.order.reflection 1%b 0%b), &lower.
        let proof n
          := Closure.Reflexive.Law.left.absorption &l (signed_order_sign_positivity Nat.Fast.Unity).
        leibniz (Bin.Signed.Law.conversion.from.nat.fast.computation Nat.Fast.Unity) in &n.
        ex (signed_order_strict_irreflexivity _ &n) quodlibet.
      * let proof top
          := modus aequans
            (Ordered.Law.order.reflection
              (Bin.Signed.Positive &q) (((F.bias :: 0)%nat_fast \into Bin.Signed))),
            &upper.
        let proof below
          : ((Bin.Signed.Positive &q) < ((F.bias :: 1)%nat_fast \into Bin.Signed))%b
          := modus aequans
            (signed_order_discreteness
              (Bin.Signed.Positive &q) (((F.bias :: 0)%nat_fast \into Bin.Signed))),
            &top.
        let proof c
          : (&q <=> (F.bias :: 1)%nat_fast) = Comparison.Less
          := modus aequans
            (Ordered.Law.comparison.strict.specification
              (Bin.Signed.Positive &q) (((F.bias :: 1)%nat_fast \into Bin.Signed))),
            &below.
        let proof unsigned := &c.
        leibniz
          (Ordered.Law.comparison.embedding (\into \Nat0.Fast)
            Nat0.Fast.Law.conversion.from.nat.fast.order &q (F.bias :: 1)%nat_fast)
          in &unsigned.
        let proof below_all_ones
          : ((&q \into \Nat0.Fast) < ((F.bias :: 1)%nat_fast \into \Nat0.Fast))%nat0_fast
          := modus aequans
            (Ordered.Law.comparison.strict.specification
              (&q \into \Nat0.Fast) ((F.bias :: 1)%nat_fast \into \Nat0.Fast)),
            &unsigned.
        let proof fits := Nat0.Fast.Law.order.strict.transitivity &below_all_ones &all_ones.
        leibniz &back in |- *.
        euclid (Option.unwrap.or 0%nat0_fast ((Bin.Signed.Positive &q) \into Option \Nat0.Fast))
          = (&q \into \Nat0.Fast)   per definitionem
          |- unwrapped.
        leibniz &unwrapped in |- *.
        leibniz
          (conversion.representation.reading &s (&q \into \Nat0.Fast) _ &fits &rest)
          in |- *.
        lemma facto
          : decode &s (&q \into \Nat0.Fast)
              (Nat0.Fast.sub.saturating &m
                ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))
            = Option.unwrap.or (Representation.Zero &s)
                (Assert.guard
                  (Representation.test.bounds.normal
                    (Nat0.Fast.sub.saturating &m
                      ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
                      \add ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))%nat0_fast
                    ((&q \into Bin.Signed)
                      \sub (F.bias \into Bin.Signed)
                      \sub (F.width.significand.trailing \into Bin.Signed))
                  \or Representation.test.bounds.subnormal
                    (Nat0.Fast.sub.saturating &m
                      ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
                      \add ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))%nat0_fast
                    ((&q \into Bin.Signed)
                      \sub (F.bias \into Bin.Signed)
                      \sub (F.width.significand.trailing \into Bin.Signed)))
                  (Representation.Finite
                    &s
                    (Nat0.Fast.sub.saturating &m
                      ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
                      \add ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))%nat0_fast
                    ((&q \into Bin.Signed)
                      \sub (F.bias \into Bin.Signed)
                      \sub (F.width.significand.trailing \into Bin.Signed)))).
        {
          leibniz (Nat0.Fast.Law.conversion.from.nat.fast.computation &q) in |- *.
          unfold decode in |- *.
          leibniz &c in |- *.
          quod idem est.
        }
        leibniz?
          &facto,
          (Nat0.Fast.Law.addition.commutativity
            (Nat0.Fast.sub.saturating &m
              ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))
            ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)),
          &whole,
          (Bin.Signed.Law.conversion.from.nat.fast.computation &q),
          &y,
          (signed_subtraction_inversion_addition
            (&e \add (F.width.significand.trailing \into Bin.Signed)) (F.bias \into Bin.Signed)),
          (signed_subtraction_inversion_addition
            &e (F.width.significand.trailing \into Bin.Signed)),
          (Assert.Law.guarding.evaluation _ (Representation.Finite &s &m &e) &a)
          in |- *.
        quod idem est.
    + lemma back
        : ((Representation.Finite &s &m &e &a) \into T)
          = (assemble &s 0%nat0_fast &m) \into T.
      {
        leibniz
          -> (conversion.from.representation.finite.computation &s &m &e &a),
          -> &n
          in |- *.
        quod idem est.
      }
      let proof either
        := modus aequans
          (Assert.Law.specification
            (Representation.test.bounds.normal &m &e
              \or Representation.test.bounds.subnormal &m &e)),
          &a.
      leibniz &n in &either.
      match (Bool.Law.or.identity (Representation.test.bounds.subnormal &m &e)) with
      | absorbed _
      end.
      leibniz
        -> &absorbed,
        -> (bounds.subnormal.specification &m &e)
        in &either.
      modus aequans (Bool.Law.and.truth.specification _ _), &either |- t1.
      match &t1 with | t2 same end.
      modus aequans (Bool.Law.and.truth.specification _ _), &t2 |- t3.
      match &t3 with | positive small end.
      let proof exponent
        := modus aequans
          (Setoid.Decidable.reflection
            &e (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed))),
          &same.
      let proof below
        := modus aequans
          (Ordered.reflection
            &m ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)),
          &small.
      match &m with | | p end.
      * ex
          (order_strict_irreflexivity _
            (modus aequans (Ordered.reflection 0%nat0_fast 0%nat0_fast), &positive))
          quodlibet.
      * leibniz
          -> &back,
          -> (conversion.representation.reading
            &s 0%nat0_fast (Nat0.Fast.Positive &p) &zero_exponent &below)
          in |- *.
        unfold decode in |- *.
        leibniz (symm &exponent) in |- *.
        leibniz
          (Assert.Law.guarding.evaluation _ (Representation.Finite &s (Nat0.Fast.Positive &p) &e)
            &a)
          in |- *.
        quod idem est.
Qed.

(* IEEE754.Model.Law.conversion.representation.section *)
Theorem section
  : \forall (x : T), ((x \into Representation) \into T) = x.
Proof.
  intro x.
  match &x with | introduction b end.
  match
    (division_specification
      (F.convert.into.nat0.fast &b \div (10 \pow F.width.significand.trailing)%nat_fast)%nat0_fast
      (10 \pow F.width.exponent)%nat_fast)
    with | _ exponent end.
  match
    (division_specification
      (F.convert.into.nat0.fast &b) (10 \pow F.width.significand.trailing)%nat_fast)
    with | _ trailing end.
  leibniz
    -> (conversion.into.representation.computation (introduction &b)),
    -> (conversion.into.bits.computation &b)
    in |- *.
  leibniz
    -> (conversion.representation.decoding
      (field.sign &b) (field.exponent &b) (field.significand.trailing &b) &exponent &trailing),
    -> (assembly.section &b)
    in |- *.
  quod idem est.
Qed.

(* Two numbers of one representation are one number. *)
(* IEEE754.Model.Law.conversion.representation.injectivity *)
Theorem injectivity
  : \forall (x : T) (y : T), (x \into Representation) = (y \into Representation) -> x = y.
Proof.
  intros x y h.
  let proof f := congru (\into T), &h.
  leibniz
    -> (conversion.representation.section &x),
    -> (conversion.representation.section &y)
    in &f.
  ipso &f.
Qed.

End representation. (* IEEE754.Model.Law.conversion.representation *)

End conversion. (* IEEE754.Model.Law.conversion *)

(* Each class names the representations it is read from. *)
Module classification. (* IEEE754.Model.Law.classification *)

(* IEEE754.Model.Law.classification.specification *)
Theorem specification
  : \forall (x : T),
      classify x
      = match (x \into Representation) with
        | Representation.Zero s =>
            match s with
            | Bit.Zero => Classification.PositiveZero
            | Bit.One  => Classification.NegativeZero
            end
        | Representation.Infinity s =>
            match s with
            | Bit.Zero => Classification.PositiveInfinity
            | Bit.One  => Classification.NegativeInfinity
            end
        | Representation.NaN _ payload _ =>
            match Representation.test.quiet payload with
            | true  => Classification.QuietNaN
            | false => Classification.SignalingNaN
            end
        | Representation.Finite s m e _ =>
            match Representation.test.bounds.normal m e, s with
            | true,  Bit.Zero => Classification.PositiveNormal
            | true,  Bit.One  => Classification.NegativeNormal
            | false, Bit.Zero => Classification.PositiveSubnormal
            | false, Bit.One  => Classification.NegativeSubnormal
            end
        end.
Proof.
  intro x.
  quod idem est.
Qed.

Module zero. (* IEEE754.Model.Law.classification.zero *)

(* IEEE754.Model.Law.classification.zero.positive *)
Theorem positive
  : \forall (x : T),
      classify x = Classification.PositiveZero
      \Biconditional (x \into Representation) = Representation.Zero 0%bit.
Proof.
  intro x.
  divide et impera.
  - intro h.
    leibniz (classification.specification &x) in &h.
    match (&x \into Representation) with | s | s | s p a | s m e a end.
    + match &s with | | end.
      *quod idem est.
      * ex &h quodlibet.
    + match &s with | | end; ex &h quodlibet.
    + match (Bool.Law.dichotomy (Representation.test.quiet &p)) with | q | q end;
        leibniz &q in &h; ex &h quodlibet.
    + match (Bool.Law.dichotomy (Representation.test.bounds.normal &m &e)) with | n | n end;
        leibniz &n in &h; match &s with | | end; ex &h quodlibet.
  - intro r.
    unfold classify in |- *.
    leibniz &r in |- *.
    quod idem est.
Qed.

(* IEEE754.Model.Law.classification.zero.negative *)
Theorem negative
  : \forall (x : T),
      classify x = Classification.NegativeZero
      \Biconditional (x \into Representation) = Representation.Zero 1%bit.
Proof.
  intro x.
  divide et impera.
  - intro h.
    leibniz (classification.specification &x) in &h.
    match (&x \into Representation) with | s | s | s p a | s m e a end.
    + match &s with | | end.
      *ex &h quodlibet.
      * quod idem est.
    + match &s with | | end; ex &h quodlibet.
    + match (Bool.Law.dichotomy (Representation.test.quiet &p)) with | q | q end;
        leibniz &q in &h; ex &h quodlibet.
    + match (Bool.Law.dichotomy (Representation.test.bounds.normal &m &e)) with | n | n end;
        leibniz &n in &h; match &s with | | end; ex &h quodlibet.
  - intro r.
    unfold classify in |- *.
    leibniz &r in |- *.
    quod idem est.
Qed.

End zero. (* IEEE754.Model.Law.classification.zero *)

Module infinity. (* IEEE754.Model.Law.classification.infinity *)

(* IEEE754.Model.Law.classification.infinity.positive *)
Theorem positive
  : \forall (x : T),
      classify x = Classification.PositiveInfinity
      \Biconditional (x \into Representation) = Representation.Infinity 0%bit.
Proof.
  intro x.
  divide et impera.
  - intro h.
    leibniz (classification.specification &x) in &h.
    match (&x \into Representation) with | s | s | s p a | s m e a end.
    + match &s with | | end; ex &h quodlibet.
    + match &s with | | end.
      *quod idem est.
      * ex &h quodlibet.
    + match (Bool.Law.dichotomy (Representation.test.quiet &p)) with | q | q end;
        leibniz &q in &h; ex &h quodlibet.
    + match (Bool.Law.dichotomy (Representation.test.bounds.normal &m &e)) with | n | n end;
        leibniz &n in &h; match &s with | | end; ex &h quodlibet.
  - intro r.
    unfold classify in |- *.
    leibniz &r in |- *.
    quod idem est.
Qed.

(* IEEE754.Model.Law.classification.infinity.negative *)
Theorem negative
  : \forall (x : T),
      classify x = Classification.NegativeInfinity
      \Biconditional (x \into Representation) = Representation.Infinity 1%bit.
Proof.
  intro x.
  divide et impera.
  - intro h.
    leibniz (classification.specification &x) in &h.
    match (&x \into Representation) with | s | s | s p a | s m e a end.
    + match &s with | | end; ex &h quodlibet.
    + match &s with | | end.
      *ex &h quodlibet.
      * quod idem est.
    + match (Bool.Law.dichotomy (Representation.test.quiet &p)) with | q | q end;
        leibniz &q in &h; ex &h quodlibet.
    + match (Bool.Law.dichotomy (Representation.test.bounds.normal &m &e)) with | n | n end;
        leibniz &n in &h; match &s with | | end; ex &h quodlibet.
  - intro r.
    unfold classify in |- *.
    leibniz &r in |- *.
    quod idem est.
Qed.

End infinity. (* IEEE754.Model.Law.classification.infinity *)

Module nan. (* IEEE754.Model.Law.classification.nan *)

(* IEEE754.Model.Law.classification.nan.quiet *)
Theorem quiet
  : \forall (x : T),
      classify x = Classification.QuietNaN
      \Biconditional \forsome (s : Bit) (p : \Nat0.Fast)
        (a : Assert (Representation.test.bounds.payload p)),
            (x \into Representation) = Representation.NaN s p a
            \Conjunction Representation.test.quiet p = true.
Proof.
  intro x.
  divide et impera.
  - intro h.
    leibniz (classification.specification &x) in &h.
    match (&x \into Representation) with | s | s | s p a | s m e a end.
    + match &s with | | end; ex &h quodlibet.
    + match &s with | | end; ex &h quodlibet.
    + match (Bool.Law.dichotomy (Representation.test.quiet &p)) with | q | q end.
      * exists &s, &p, &a.
        ipso ((refl (Representation.NaN &s &p &a)) \conj &q).
      * leibniz &q in &h.
        ex &h quodlibet.
    + match (Bool.Law.dichotomy (Representation.test.bounds.normal &m &e)) with | n | n end;
        leibniz &n in &h; match &s with | | end; ex &h quodlibet.
  - intro w.
    match &w with | s w1 end.
    match &w1 with | p w2 end.
    match &w2 with | a w3 end.
    match &w3 with | r q end.
    lemma facto
      : classify &x
        = match Representation.test.quiet &p with
          | true  => Classification.QuietNaN
          | false => Classification.SignalingNaN
          end.
    {
      unfold classify in |- *.
      leibniz &r in |- *.
      quod idem est.
    }
    leibniz
      -> &facto,
      -> &q
      in |- *.
    quod idem est.
Qed.

(* IEEE754.Model.Law.classification.nan.signaling *)
Theorem signaling
  : \forall (x : T),
      classify x = Classification.SignalingNaN
      \Biconditional \forsome (s : Bit) (p : \Nat0.Fast)
        (a : Assert (Representation.test.bounds.payload p)),
            (x \into Representation) = Representation.NaN s p a
            \Conjunction Representation.test.quiet p = false.
Proof.
  intro x.
  divide et impera.
  - intro h.
    leibniz (classification.specification &x) in &h.
    match (&x \into Representation) with | s | s | s p a | s m e a end.
    + match &s with | | end; ex &h quodlibet.
    + match &s with | | end; ex &h quodlibet.
    + match (Bool.Law.dichotomy (Representation.test.quiet &p)) with | q | q end.
      * leibniz &q in &h.
        ex &h quodlibet.
      * exists &s, &p, &a.
        ipso ((refl (Representation.NaN &s &p &a)) \conj &q).
    + match (Bool.Law.dichotomy (Representation.test.bounds.normal &m &e)) with | n | n end;
        leibniz &n in &h; match &s with | | end; ex &h quodlibet.
  - intro w.
    match &w with | s w1 end.
    match &w1 with | p w2 end.
    match &w2 with | a w3 end.
    match &w3 with | r q end.
    lemma facto
      : classify &x
        = match Representation.test.quiet &p with
          | true  => Classification.QuietNaN
          | false => Classification.SignalingNaN
          end.
    {
      unfold classify in |- *.
      leibniz &r in |- *.
      quod idem est.
    }
    leibniz
      -> &facto,
      -> &q
      in |- *.
    quod idem est.
Qed.

End nan. (* IEEE754.Model.Law.classification.nan *)

Module normal. (* IEEE754.Model.Law.classification.normal *)

(* IEEE754.Model.Law.classification.normal.positive *)
Theorem positive
  : \forall (x : T),
      classify x = Classification.PositiveNormal
      \Biconditional \forsome (m : \Nat0.Fast) (e : Bin.Signed)
            (a : Assert
              (Representation.test.bounds.normal m e \or Representation.test.bounds.subnormal m e)),
            (x \into Representation) = Representation.Finite 0%bit m e a
            \Conjunction Representation.test.bounds.normal m e = true.
Proof.
  intro x.
  divide et impera.
  - intro h.
    leibniz (classification.specification &x) in &h.
    match (&x \into Representation) with | s | s | s p a | s m e a end.
    + match &s with | | end; ex &h quodlibet.
    + match &s with | | end; ex &h quodlibet.
    + match (Bool.Law.dichotomy (Representation.test.quiet &p)) with | q | q end;
        leibniz &q in &h; ex &h quodlibet.
    + match (Bool.Law.dichotomy (Representation.test.bounds.normal &m &e)) with | n | n end;
        leibniz &n in &h; match &s with | | end.
      * exists &m, &e, &a.
        ipso ((refl (Representation.Finite 0%bit &m &e &a)) \conj &n).
      * ex &h quodlibet.
      * ex &h quodlibet.
      * ex &h quodlibet.
  - intro w.
    match &w with | m w1 end.
    match &w1 with | e w2 end.
    match &w2 with | a w3 end.
    match &w3 with | r n end.
    lemma facto
      : classify &x
        = match Representation.test.bounds.normal &m &e with
          | true  => Classification.PositiveNormal
          | false => Classification.PositiveSubnormal
          end.
    {
      unfold classify in |- *.
      leibniz &r in |- *.
      quod idem est.
    }
    leibniz
      -> &facto,
      -> &n
      in |- *.
    quod idem est.
Qed.

(* IEEE754.Model.Law.classification.normal.negative *)
Theorem negative
  : \forall (x : T),
      classify x = Classification.NegativeNormal
      \Biconditional \forsome (m : \Nat0.Fast) (e : Bin.Signed)
            (a : Assert
              (Representation.test.bounds.normal m e \or Representation.test.bounds.subnormal m e)),
            (x \into Representation) = Representation.Finite 1%bit m e a
            \Conjunction Representation.test.bounds.normal m e = true.
Proof.
  intro x.
  divide et impera.
  - intro h.
    leibniz (classification.specification &x) in &h.
    match (&x \into Representation) with | s | s | s p a | s m e a end.
    + match &s with | | end; ex &h quodlibet.
    + match &s with | | end; ex &h quodlibet.
    + match (Bool.Law.dichotomy (Representation.test.quiet &p)) with | q | q end;
        leibniz &q in &h; ex &h quodlibet.
    + match (Bool.Law.dichotomy (Representation.test.bounds.normal &m &e)) with | n | n end;
        leibniz &n in &h; match &s with | | end.
      * ex &h quodlibet.
      * exists &m, &e, &a.
        ipso ((refl (Representation.Finite 1%bit &m &e &a)) \conj &n).
      * ex &h quodlibet.
      * ex &h quodlibet.
  - intro w.
    match &w with | m w1 end.
    match &w1 with | e w2 end.
    match &w2 with | a w3 end.
    match &w3 with | r n end.
    lemma facto
      : classify &x
        = match Representation.test.bounds.normal &m &e with
          | true  => Classification.NegativeNormal
          | false => Classification.NegativeSubnormal
          end.
    {
      unfold classify in |- *.
      leibniz &r in |- *.
      quod idem est.
    }
    leibniz
      -> &facto,
      -> &n
      in |- *.
    quod idem est.
Qed.

End normal. (* IEEE754.Model.Law.classification.normal *)

Module subnormal. (* IEEE754.Model.Law.classification.subnormal *)

(* IEEE754.Model.Law.classification.subnormal.positive *)
Theorem positive
  : \forall (x : T),
      classify x = Classification.PositiveSubnormal
      \Biconditional \forsome (m : \Nat0.Fast) (e : Bin.Signed)
            (a : Assert
              (Representation.test.bounds.normal m e \or Representation.test.bounds.subnormal m e)),
            (x \into Representation) = Representation.Finite 0%bit m e a
            \Conjunction Representation.test.bounds.normal m e = false.
Proof.
  intro x.
  divide et impera.
  - intro h.
    leibniz (classification.specification &x) in &h.
    match (&x \into Representation) with | s | s | s p a | s m e a end.
    + match &s with | | end; ex &h quodlibet.
    + match &s with | | end; ex &h quodlibet.
    + match (Bool.Law.dichotomy (Representation.test.quiet &p)) with | q | q end;
        leibniz &q in &h; ex &h quodlibet.
    + match (Bool.Law.dichotomy (Representation.test.bounds.normal &m &e)) with | n | n end;
        leibniz &n in &h; match &s with | | end.
      * ex &h quodlibet.
      * ex &h quodlibet.
      * exists &m, &e, &a.
        ipso ((refl (Representation.Finite 0%bit &m &e &a)) \conj &n).
      * ex &h quodlibet.
  - intro w.
    match &w with | m w1 end.
    match &w1 with | e w2 end.
    match &w2 with | a w3 end.
    match &w3 with | r n end.
    lemma facto
      : classify &x
        = match Representation.test.bounds.normal &m &e with
          | true  => Classification.PositiveNormal
          | false => Classification.PositiveSubnormal
          end.
    {
      unfold classify in |- *.
      leibniz &r in |- *.
      quod idem est.
    }
    leibniz
      -> &facto,
      -> &n
      in |- *.
    quod idem est.
Qed.

(* IEEE754.Model.Law.classification.subnormal.negative *)
Theorem negative
  : \forall (x : T),
      classify x = Classification.NegativeSubnormal
      \Biconditional \forsome (m : \Nat0.Fast) (e : Bin.Signed)
            (a : Assert
              (Representation.test.bounds.normal m e \or Representation.test.bounds.subnormal m e)),
            (x \into Representation) = Representation.Finite 1%bit m e a
            \Conjunction Representation.test.bounds.normal m e = false.
Proof.
  intro x.
  divide et impera.
  - intro h.
    leibniz (classification.specification &x) in &h.
    match (&x \into Representation) with | s | s | s p a | s m e a end.
    + match &s with | | end; ex &h quodlibet.
    + match &s with | | end; ex &h quodlibet.
    + match (Bool.Law.dichotomy (Representation.test.quiet &p)) with | q | q end;
        leibniz &q in &h; ex &h quodlibet.
    + match (Bool.Law.dichotomy (Representation.test.bounds.normal &m &e)) with | n | n end;
        leibniz &n in &h; match &s with | | end.
      * ex &h quodlibet.
      * ex &h quodlibet.
      * ex &h quodlibet.
      * exists &m, &e, &a.
        ipso ((refl (Representation.Finite 1%bit &m &e &a)) \conj &n).
  - intro w.
    match &w with | m w1 end.
    match &w1 with | e w2 end.
    match &w2 with | a w3 end.
    match &w3 with | r n end.
    lemma facto
      : classify &x
        = match Representation.test.bounds.normal &m &e with
          | true  => Classification.NegativeNormal
          | false => Classification.NegativeSubnormal
          end.
    {
      unfold classify in |- *.
      leibniz &r in |- *.
      quod idem est.
    }
    leibniz
      -> &facto,
      -> &n
      in |- *.
    quod idem est.
Qed.

End subnormal. (* IEEE754.Model.Law.classification.subnormal *)

End classification. (* IEEE754.Model.Law.classification *)

Module narrowing. (* IEEE754.Model.Law.narrowing *)

Module rational. (* IEEE754.Model.Law.narrowing.rational *)

(* IEEE754.Model.Law.narrowing.rational.failure *)
Theorem failure : \forall (x : T),
  (x \into Option \Rational) = None \Biconditional test.finite x = false.
Proof.
  intro x.
  leibniz (conversion.into.rational.computation &x) in |- *.
  unfold test.finite, classify in |- *.
  match (&x \into Representation) with | s | s | s p a | s m e a end.
  - match &s with | | end; divide et impera; intro h; ex &h quodlibet.
  - match &s with | | end; divide et impera; intro h; quod idem est.
  - match (Bool.Law.dichotomy (Representation.test.quiet &p)) with | q | q end;
      leibniz &q in |- *; simpl; divide et impera; intro h; quod idem est.
  - match (Bool.Law.dichotomy (Representation.test.bounds.normal &m &e)) with | n | n end;
      leibniz &n in |- *; match &s with | | end;
      divide et impera; intro h; ex &h quodlibet.
Qed.

(* IEEE754.Model.Law.narrowing.rational.finite *)
Theorem finite
  : \forall (x : T) (s : Bit) (m : \Nat0.Fast) (e : Bin.Signed)
      (a : Assert
        (Representation.test.bounds.normal m e \or Representation.test.bounds.subnormal m e)),
      (x \into Representation) = Representation.Finite s m e a
      -> (x \into Option \Rational) = Some (value s m Nat.Fast.Unity e).
Proof.
  intros x s m e a r.
  leibniz (conversion.into.rational.computation &x) in |- *.
  unfold value in |- *.
  leibniz &r in |- *.
  match &e with | k | | k end.
  - match (Nat.Fast.Law.multiplication.identity (scale (\negate (Bin.Signed.Negative &k))))
      with | _ right end.
    leibniz &right in |- *.
    match &m with | | q end; match &s with | | end; quod idem est.
  - match &m with | | q end; match &s with | | end; quod idem est.
  - leibniz
      (Nat0.Fast.Law.multiplication.commutativity
        (((scale (Bin.Signed.Positive &k)) \into \Nat0.Fast)) &m)
      in |- *.
    match &s with | | end; quod idem est.
Qed.

(* IEEE754.Model.Law.narrowing.rational.zero *)
Theorem zero
  : \forall (x : T) (s : Bit),
      (x \into Representation) = Representation.Zero s
      -> (x \into Option \Rational) = Some Rational.Zero.
Proof.
  intros x s r.
  leibniz (conversion.into.rational.computation &x) in |- *.
  leibniz &r in |- *.
  quod idem est.
Qed.

End rational. (* IEEE754.Model.Law.narrowing.rational *)

End narrowing. (* IEEE754.Model.Law.narrowing *)

(* IEEE754.Model.Law.guarding *)
#[local]
Lemma guarding
  : \forall {X : \Universe} (x : X) (b : \Bool) (f : Assert b -> X),
      Option.unwrap.or x (Assert.guard b f) = x
      \Disjunction \forsome (p : Assert b), Option.unwrap.or x (Assert.guard b f) = f p.
Proof.
  intros X x b f.
  match &b with | | end.
  - ipso (_ \disj (Exists.introduction \verum (refl _))).
  - ipso ((refl _) \disj _).
Qed.

(* The laws both modes satisfy, each stated once for any [f] that is one of
 * them.
 *)
Module rounding. (* IEEE754.Model.Law.rounding *)

Module nearest. (* IEEE754.Model.Law.rounding.nearest *)

Module case. (* IEEE754.Model.Law.rounding.nearest.case *)

(* IEEE754.Model.Law.rounding.nearest.case.positive *)
Theorem positive
  : \forall (up : \Nat0.Fast -> \Bool) (s : Bit) (a : \Nat.Fast) (d : \Nat.Fast) (e : Bin.Signed),
      round.nearest up s (a \into \Nat0.Fast) d e
      = round.representation s
          (round.quotient up a d (e \sub round.quantum a d e)) (round.quantum a d e).
Proof.
  intros up s a d e.
  quod idem est.
Qed.

End case. (* IEEE754.Model.Law.rounding.nearest.case *)

End nearest. (* IEEE754.Model.Law.rounding.nearest *)

(* Every value [round.representation] gives carries the sign [s]. *)
(* IEEE754.Model.Law.rounding.representation *)
#[local]
Lemma representation
  : \forall (s : Bit) (m : \Nat0.Fast) (k : Bin.Signed),
      test.sign.minus (((round.representation s m k) \into T))
      = Bit.convert.into.bool s.
Proof.
  intros s m k.
  unfold test.sign.minus in |- *.
  leibniz (conversion.representation.retraction (round.representation &s &m &k)) in |- *.
  unfold round.representation in |- *.
  let m' :=
    match (&m \precedes ((10 \pow F.precision)%nat_fast \into \Nat0.Fast)) with
    | true  => &m
    | false => ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
    end
    in |- *.
  let k' :=
    match (&m \precedes ((10 \pow F.precision)%nat_fast \into \Nat0.Fast)) with
    | true  => &k
    | false => (&k \add 1)%b
    end
    in |- *.
  let proof m' := &m'.
  let proof k' := &k'.
  match &m' with | | a end.
  - quod idem est.
  - match
      (&k'
        \precedes_or_equal_to (F.exponent.maximum \sub (F.width.significand.trailing \into Bin.Signed)))
      with | | end.
    + match
        (guarding
          (Representation.Infinity &s)
          (Representation.test.bounds.normal (Nat0.Fast.Positive &a) &k'
            \or Representation.test.bounds.subnormal (Nat0.Fast.Positive &a) &k')
          (Representation.Finite &s (Nat0.Fast.Positive &a) &k'))
        with | g | g end.
      * leibniz &g in |- *.
        quod idem est.
      * match &g with | p q end.
        leibniz &q in |- *.
        quod idem est.
    + quod idem est.
Qed.

(* IEEE754.Model.Law.rounding.signing *)
#[local]
Lemma signing
  : \forall (up : \Nat0.Fast -> \Bool) (s : Bit) (a : \Nat.Fast) (d : \Nat.Fast) (e : Bin.Signed),
      test.sign.minus (((round.nearest up s (a \into \Nat0.Fast) d e) \into T))
      = Bit.convert.into.bool s.
Proof.
  intros up s a d e.
  unfold round.nearest in |- *.
  ipso (rounding.representation &s _ _).
Qed.

(* IEEE754.Model.Law.rounding.precision *)
#[local]
Lemma precision
  : ((F.width.significand.trailing \into Bin.Signed) \add 1)%b = (F.precision \into Bin.Signed).
Proof.
  leibniz
    -> F.Law.precision.specification,
    -> (nat_fast_incrementation_specification F.width.significand.trailing)
    in |- *.
  quod idem est.
Qed.

(* The quantum is [p] bits below the leading one, or the least exponent
 * above that.
 *)
(* IEEE754.Model.Law.rounding.quantum *)
#[local]
Lemma quantum
  : \forall (a : \Nat.Fast) (d : \Nat.Fast) (e : Bin.Signed),
      (round.quantum a d e = (round.exponent a d e \sub (F.width.significand.trailing \into Bin.Signed))
        \Conjunction (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed)
                      <= round.exponent a d e \sub (F.width.significand.trailing \into Bin.Signed))%b)
      \Disjunction (round.quantum a d e
        = (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed))
                    \Conjunction (round.exponent a d e
                      \sub (F.width.significand.trailing \into Bin.Signed)
                                  < F.exponent.minimum
                                    \sub (F.width.significand.trailing \into Bin.Signed))%b).
Proof.
  intros a d e.
  unfold round.quantum, (\max), Bin.Signed.LessThanOrEqualTo, Closure.Reflexive in |- *.
  match
    ((round.exponent &a &d &e \sub (F.width.significand.trailing \into Bin.Signed)) \precedes
      (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed)))
    with | true | false end |- c.
  - ipso (_ \disj ((refl _) \conj (modus aequans (Ordered.reflection _ _), &c))).
  - let proof refuted := modus aequans (Ordered.Law.order.strict.refutation _ _), &c.
    ipso (((refl _) \conj &refuted) \disj _).
Qed.

(* At the quantum [k] the value is [x / y \mul 2^k] with [x / y] below [2^p],
 * and at least [2^(p \sub 1)] unless [k] is the least exponent.
 *)
(* IEEE754.Model.Law.rounding.range *)
#[local]
Lemma range
  : \forall (a : \Nat.Fast) (d : \Nat.Fast) (e : Bin.Signed),
      ((((scale (e \sub round.quantum a d e)) \into \Nat0.Fast) \mul (a \into \Nat0.Fast))
        < ((10 \pow F.precision)%nat_fast \into \Nat0.Fast)
          \mul ((scale (\negate (e \sub round.quantum a d e)) \mul d)%nat_fast \into \Nat0.Fast))%nat0_fast
      \Conjunction (round.quantum a d e
        = (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed))
                    \Disjunction (((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
                                  \mul ((scale (\negate (e \sub round.quantum a d e)) \mul d)%nat_fast
                                    \into \Nat0.Fast)
                                  <=((scale (e \sub round.quantum a d e)) \into \Nat0.Fast)
                                    \mul (a \into \Nat0.Fast))%nat0_fast).
Proof.
  intros a d e.
  match (leading.bounds &a &d &e (round.exponent &a &d &e) (refl _)) with | lower upper end.
  let proof s
    := value.scaling (a \into \Nat0.Fast) &d (e \sub round.quantum &a &d &e)
      (round.quantum &a &d &e).
  leibniz (signed_addition_inversion_subtraction &e (round.quantum &a &d &e)) in &s.
  leibniz &s in &lower, &upper.
  match (Nat0.Fast.Law.multiplication.identity ((10 \pow F.precision)%nat_fast \into \Nat0.Fast))
    with | _ punit end.
  match
    (Nat0.Fast.Law.multiplication.identity
      ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))
    with | _ tunit end.
  match (rounding.quantum &a &d &e) with | normal | subnormal end.
  - match &normal with | k bound end.
    let proof at_e
      := value.scaling
        1%nat0_fast Nat.Fast.Unity (F.width.significand.trailing \into Bin.Signed)
          (round.quantum &a &d &e).
    leibniz
      -> &k,
      -> (Bin.Signed.Law.addition.commutativity
        (F.width.significand.trailing \into Bin.Signed)
        (round.exponent &a &d &e \sub (F.width.significand.trailing \into Bin.Signed))),
      -> (signed_addition_inversion_subtraction
        (round.exponent &a &d &e) (F.width.significand.trailing \into Bin.Signed))
      in &at_e.
    lemma sum
      : ((F.precision \into Bin.Signed)
        \add (round.exponent &a &d &e \sub (F.width.significand.trailing \into Bin.Signed)))
        = (round.exponent &a &d &e \add 1)%b.
    {
      leibniz?
        (Bin.Signed.Law.addition.commutativity
          (F.precision \into Bin.Signed)
          (round.exponent &a &d &e \sub (F.width.significand.trailing \into Bin.Signed))),
        rounding.precision,
        (Bin.Signed.Law.addition.associativity
          (round.exponent &a &d &e \sub (F.width.significand.trailing \into Bin.Signed))
          (F.width.significand.trailing \into Bin.Signed) 1%b),
        (signed_addition_inversion_subtraction
          (round.exponent &a &d &e) (F.width.significand.trailing \into Bin.Signed))
        in |- *.
      quod idem est.
    }
    let proof at_e1
      := value.scaling 1%nat0_fast Nat.Fast.Unity (F.precision \into Bin.Signed)
        (round.quantum &a &d &e).
    leibniz
      -> &k,
      -> &sum
      in &at_e1.
    leibniz &k in &lower, &upper |- *.
    leibniz &at_e in &lower.
    leibniz &at_e1 in &upper.
    match
      (Nat0.Fast.Law.multiplication.identity
        (((scale
            (&e \sub (round.exponent &a &d &e \sub (F.width.significand.trailing \into Bin.Signed))))
          \into \Nat0.Fast)
          \mul (&a \into \Nat0.Fast))%nat0_fast)
      with | _ xunit end.
    divide et impera.
    + let proof u
        : ((((scale
              (&e
                \sub (round.exponent &a &d &e \sub (F.width.significand.trailing \into Bin.Signed))))
            \into \Nat0.Fast)
            \mul (&a \into \Nat0.Fast))
            \mul 1%nat0_fast
          < (((10 \pow F.precision)%nat_fast \into \Nat0.Fast) \mul 1%nat0_fast)
            \mul ((scale
                (\negate
                  (&e
                    \sub (round.exponent &a &d &e
                      \sub (F.width.significand.trailing \into Bin.Signed))))
              \mul &d)%nat_fast
              \into \Nat0.Fast))%nat0_fast
        := modus aequans (value.order _ _ _ _ _), &upper.
      leibniz
        -> &xunit,
        -> &punit
        in &u.
      ipso &u.
    + unfold Nat0.Fast.LessThanOrEqualTo, Closure.Reflexive in |- *.
      match &lower with | same | below end.
      * let proof l
          : ((((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast) \mul 1%nat0_fast)
              \mul ((scale
                  (\negate
                    (&e
                      \sub (round.exponent &a &d &e
                        \sub (F.width.significand.trailing \into Bin.Signed))))
                \mul &d)%nat_fast
                \into \Nat0.Fast)
            = (((scale
                (&e
                  \sub (round.exponent &a &d &e
                    \sub (F.width.significand.trailing \into Bin.Signed))))
              \into \Nat0.Fast)
              \mul (&a \into \Nat0.Fast))
              \mul 1%nat0_fast)%nat0_fast
          := modus aequans (value.equality _ _ _ _ _), &same.
        leibniz
          -> &xunit,
          -> &tunit
          in &l.
        ipso (_ \disj (&l \disj _)).
      * let proof l
          : ((((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast) \mul 1%nat0_fast)
              \mul ((scale
                  (\negate
                    (&e
                      \sub (round.exponent &a &d &e
                        \sub (F.width.significand.trailing \into Bin.Signed))))
                \mul &d)%nat_fast
                \into \Nat0.Fast)
            < (((scale
                (&e
                  \sub (round.exponent &a &d &e
                    \sub (F.width.significand.trailing \into Bin.Signed))))
              \into \Nat0.Fast)
              \mul (&a \into \Nat0.Fast))
              \mul 1%nat0_fast)%nat0_fast
          := modus aequans (value.order _ _ _ _ _), &below.
        leibniz
          -> &xunit,
          -> &tunit
          in &l.
        ipso (_ \disj (_ \disj &l)).
  - match &subnormal with | k bound end.
    divide et impera.
    + let proof step
        := modus aequans
          (signed_order_incrementation_specification
            (round.exponent &a &d &e \sub (F.width.significand.trailing \into Bin.Signed))
            (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed))),
          &bound.
      let proof shifted
        := signed_addition_order_monotonicity (F.width.significand.trailing \into Bin.Signed) _ _ &step.
      leibniz?
        (Bin.Signed.Law.addition.associativity
          (F.width.significand.trailing \into Bin.Signed)
          (round.exponent &a &d &e \sub (F.width.significand.trailing \into Bin.Signed))
          1%b),
        (Bin.Signed.Law.addition.commutativity
          (F.width.significand.trailing \into Bin.Signed)
          (round.exponent &a &d &e \sub (F.width.significand.trailing \into Bin.Signed))),
        (signed_addition_inversion_subtraction
          (round.exponent &a &d &e) (F.width.significand.trailing \into Bin.Signed)),
        &k
        in &shifted.
      let proof rising := value.monotonicity _ _ &shifted.
      let proof at_k
        := value.scaling
          1%nat0_fast Nat.Fast.Unity (F.width.significand.trailing \into Bin.Signed)
          (round.quantum &a &d &e).
      leibniz &at_k in &rising.
      let proof below := Closure.Reflexive.Law.right.absorption &upper &rising.
      let proof u
        : ((((scale (&e \sub round.quantum &a &d &e)) \into \Nat0.Fast) \mul (&a \into \Nat0.Fast))
            \mul 1%nat0_fast
          < (((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast) \mul 1%nat0_fast)
            \mul ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
              \into \Nat0.Fast))%nat0_fast
        := modus aequans (value.order _ _ _ _ _), &below.
      match
        (Nat0.Fast.Law.multiplication.identity
          (((scale (&e \sub round.quantum &a &d &e)) \into \Nat0.Fast)
            \mul (&a \into \Nat0.Fast))%nat0_fast)
        with | _ xunit end.
      leibniz
        -> &xunit,
        -> &tunit
        in &u.
      lemma twice
        : (((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
          < ((10 \pow F.precision)%nat_fast \into \Nat0.Fast))%nat0_fast.
      {
        leibniz
          -> F.Law.precision.specification,
          -> (nat_fast_exponentiation_doubling F.width.significand.trailing)
          in |- *.
        unfold Nat0.Fast.LessThan in |- *.
        exists (10 \pow F.width.significand.trailing)%nat_fast.
        let proof two := nat_fast_addition_doubling (10 \pow F.width.significand.trailing)%nat_fast.
        ipso (congru (\into \Nat0.Fast), &two).
      }
      let proof wider
        := multiplication_left_order_strict_monotonicity
          ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast \into \Nat0.Fast)
          _ _
          (positive_order_positivity
            (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
          &twice.
      leibniz
        -> (Nat0.Fast.Law.multiplication.commutativity
          ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast \into \Nat0.Fast)
          ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)),
        -> (Nat0.Fast.Law.multiplication.commutativity
          ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast \into \Nat0.Fast)
          ((10 \pow F.precision)%nat_fast \into \Nat0.Fast))
        in &wider.
      ipso (Nat0.Fast.Law.order.strict.transitivity &u &wider).
    + disj &k, _.
Qed.

(* [2^p] is twice [2^(p \sub 1)]. *)
(* IEEE754.Model.Law.rounding.binade *)
#[local]
Lemma binade
  : (((10 \pow F.precision)%nat_fast \into \Nat0.Fast)
    = 10%nat0_fast
      \mul ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))%nat0_fast.
Proof.
  leibniz
    -> F.Law.precision.specification,
    -> (nat_fast_exponentiation_doubling F.width.significand.trailing)
    in |- *.
  quod idem est.
Qed.

(* The least exponent is at most the largest. *)
(* IEEE754.Model.Law.rounding.span *)
#[local]
Lemma span
  : (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed)
    <= F.exponent.maximum \sub (F.width.significand.trailing \into Bin.Signed))%b.
Proof.
  lemma signed_addition_order_strict_monotonicity
    : \forall (x : Bin.Signed) (y : Bin.Signed) (z : Bin.Signed), (y < z -> x \add y < x \add z)%b.
  {
    intros x y z h.
    mutatis mutandis (Bin.Signed -> \Integer) in &h |- *.
    let proof facto := Integer.Law.addition.order.strict.monotonicity
      (&x \into \Integer) (&y \into \Integer)
      (&z \into \Integer) &h.
    ipso facto.
  }
  lemma order : (F.exponent.minimum <= F.exponent.maximum)%b.
  {
    leibniz
      -> F.Law.exponent.minimum.specification,
      -> F.Law.exponent.maximum.specification
      in |- *.
    unfold Bin.Signed.LessThanOrEqualTo, Closure.Reflexive in |- *.
    match
      (Ordered.trichotomy (1 \sub (F.bias \into Bin.Signed))%b (F.bias \into Bin.Signed))
      : Disjunction with | introduction_left less | introduction_right rest end.
    - disj _, &less.
    - match &rest with | same | greater end.
      + disj &same, _.
      + let proof g := &signed_addition_order_strict_monotonicity
          (F.bias \into Bin.Signed) _ _ &greater.
        leibniz
          -> (Bin.Signed.Law.addition.commutativity
            (F.bias \into Bin.Signed) (1 \sub (F.bias \into Bin.Signed))%b),
          -> (signed_addition_inversion_subtraction 1%b (F.bias \into Bin.Signed))
          in &g.
        let proof one
          : (1%nat0_fast
            <= ((F.bias \add F.bias) \into \Nat0.Fast))%nat0_fast
          := order_succession _ _ (positive_order_positivity (F.bias \add F.bias)).
        match &one with | equal | below end.
        * let proof e
            : 1%nat0_fast \into Bin.Signed
              = (((F.bias \add F.bias) \into \Nat0.Fast) \into Bin.Signed)
            := congru (\into Bin.Signed), &equal.
          leibniz?
            (Nat0.Fast.Law.conversion.from.nat.fast.computation Nat.Fast.Unity),
            (Bin.Signed.Law.conversion.from.nat.fast.factorization Nat.Fast.Unity),
            (Bin.Signed.Law.conversion.from.nat.fast.computation Nat.Fast.Unity),
            (Bin.Signed.Law.conversion.from.nat.fast.factorization (F.bias \add F.bias)),
            (Bin.Signed.Law.conversion.from.nat.fast.addition F.bias F.bias)
            in &e.
          leibniz (symm &e) in &g.
          ex (signed_order_strict_irreflexivity _ &g) quodlibet.
        * let proof b
            : (1 < (F.bias \into Bin.Signed) \add (F.bias \into Bin.Signed))%b
            := modus aequans (signed_order_embedding_preservation _ _), &below.
          ex (signed_order_strict_irreflexivity _ (Bin.Signed.Law.order.strict.transitivity &g &b))
            quodlibet.
  }
  unfold Bin.Signed.LessThanOrEqualTo, Closure.Reflexive in |- *.
  match &order with | same | less end.
  - leibniz &same in |- *.
    ipso ((refl _) \disj _).
  - ipso (_ \disj (signed_order_subtraction_left_monotonicity _ _ _ &less)).
Qed.

(* What the assertion of a finite representation says of its significand
 * and exponent.
 *)
(* IEEE754.Model.Law.rounding.unpacking *)
#[local]
Lemma unpacking
  : \forall (m : \Nat0.Fast) (e : Bin.Signed),
      Assert (Representation.test.bounds.normal m e \or Representation.test.bounds.subnormal m e)
      -> (0 < m)%nat0_fast
        \Conjunction (m < ((10 \pow F.precision)%nat_fast \into \Nat0.Fast))%nat0_fast
        \Conjunction (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed) <= e)%b
        \Conjunction (e <= F.exponent.maximum \sub (F.width.significand.trailing \into Bin.Signed))%b
        \Conjunction ((((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
          <= m)%nat0_fast
                      \Disjunction e
                        = (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed))).
Proof.
  intros m e h.
  modus aequans (Assert.Law.disjunction _ _), &h |- cases.
  lemma below
    : (((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
      < ((10 \pow F.precision)%nat_fast \into \Nat0.Fast))%nat0_fast.
  {
    leibniz rounding.binade in |- *.
    unfold Nat0.Fast.LessThan in |- *.
    exists (10 \pow F.width.significand.trailing)%nat_fast.
    let proof two := nat_fast_addition_doubling (10 \pow F.width.significand.trailing)%nat_fast.
    ipso (congru (\into \Nat0.Fast), &two).
  }
  match &cases with | normal | subnormal end.
  - leibniz (bounds.normal.specification &m &e) in &normal.
    modus aequans (Assert.Law.conjunction _ _), &normal |- n1.
    match &n1 with | n2 top end.
    modus aequans (Assert.Law.conjunction _ _), &n2 |- n3.
    match &n3 with | n4 bottom end.
    modus aequans (Assert.Law.conjunction _ _), &n4 |- n5.
    match &n5 with | wide narrow end.
    modus aequans (Assert.Law.specification _), &wide |- wide'.
    modus aequans (Assert.Law.specification _), &narrow |- narrow'.
    modus aequans (Assert.Law.specification _), &bottom |- bottom'.
    modus aequans (Assert.Law.specification _), &top |- top'.
    modus aequans (Ordered.Law.order.reflection _ _), &wide' |- w.
    modus aequans
      (Ordered.reflection _ _), &narrow' |- n.
    modus aequans (Ordered.Law.order.reflection _ _), &bottom' |- b.
    modus aequans (Ordered.Law.order.reflection _ _), &top' |- t.
    ipso
      ((Closure.Reflexive.Law.right.absorption (positive_order_positivity _) &w) \conj
        (&n \conj (&b \conj (&t \conj (&w \disj _))))).
  - leibniz (bounds.subnormal.specification &m &e) in &subnormal.
    modus aequans (Assert.Law.conjunction _ _), &subnormal |- s1.
    match &s1 with | s2 same end.
    modus aequans (Assert.Law.conjunction _ _), &s2 |- s3.
    match &s3 with | positive narrow end.
    modus aequans (Assert.Law.specification _), &positive |- positive'.
    modus aequans (Assert.Law.specification _), &narrow |- narrow'.
    modus aequans (Assert.Law.specification _), &same |- same'.
    modus aequans
      (Ordered.reflection _ _), &positive' |- p.
    modus aequans
      (Ordered.reflection _ _), &narrow' |- n.
    modus aequans
      (Setoid.Decidable.reflection _ _), &same' |- q.
    leibniz &q in |- *.
    ipso
      (&p \conj
        ((Nat0.Fast.Law.order.strict.transitivity &n &below) \conj
          ((Closure.Reflexive.Law.reflexivity _) \conj
            (rounding.span \conj (_ \disj (refl _)))))).
Qed.

(* The quantum is never below the least exponent. *)
(* IEEE754.Model.Law.rounding.floor *)
#[local]
Lemma floor
  : \forall (a : \Nat.Fast) (d : \Nat.Fast) (e : Bin.Signed),
      (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed)
        <= round.quantum a d e)%b.
Proof.
  intros a d e.
  match (rounding.quantum &a &d &e) with | normal | subnormal end.
  - match &normal with | k bound end.
    leibniz &k in |- *.
    ipso &bound.
  - match &subnormal with | k _ end.
    leibniz &k in |- *.
    ipso (Closure.Reflexive.Law.reflexivity _).
Qed.

(* A significand and exponent that pass the test are encoded as they are. *)
(* IEEE754.Model.Law.rounding.encoding *)
#[local]
Lemma encoding
  : \forall (s : Bit) (m : \Nat0.Fast) (k : Bin.Signed)
      (h : Assert
        (Representation.test.bounds.normal m k \or Representation.test.bounds.subnormal m k)),
      round.representation s m k = Representation.Finite s m k h.
Proof.
  intros s m k h.
  match (rounding.unpacking &m &k &h) with | positive rest end.
  match &rest with | narrow rest1 end.
  match &rest1 with | _ rest2 end.
  match &rest2 with | top _ end.
  let proof lt
    := modus aequans
      (Ordered.reflection
        &m ((10 \pow F.precision)%nat_fast \into \Nat0.Fast)),
      &narrow.
  let proof le
    := modus aequans
      (Ordered.Law.order.reflection
        &k (F.exponent.maximum \sub (F.width.significand.trailing \into Bin.Signed))),
      &top.
  lemma unfolded
    : round.representation &s &m &k
      = match &m with
        | Nat0.Fast.Zero       => Representation.Zero &s
        | Nat0.Fast.Positive _ =>
            match
              (&k
                \precedes_or_equal_to (F.exponent.maximum
                  \sub (F.width.significand.trailing \into Bin.Signed)))
            with
            | true  =>
                Option.unwrap.or (Representation.Infinity &s)
                  (Assert.guard
                    (Representation.test.bounds.normal &m &k
                      \or Representation.test.bounds.subnormal &m &k)
                    (Representation.Finite &s &m &k))
            | false => Representation.Infinity &s
            end
        end.
  {
    unfold round.representation in |- *.
    leibniz &lt in |- *.
    quod idem est.
  }
  leibniz
    -> &unfolded,
    -> &le
    in |- *.
  match &m with | | mm end.
  - ex (order_strict_irreflexivity _ &positive) quodlibet.
  - leibniz
      (Assert.Law.guarding.evaluation _ (Representation.Finite &s (Nat0.Fast.Positive &mm) &k) &h)
      in |- *.
    quod idem est.
Qed.

(* A positive significand past the largest exponent is an infinity, carried
 * or not.
 *)
(* IEEE754.Model.Law.rounding.infinity *)
#[local]
Lemma infinity
  : \forall (s : Bit) (m : \Nat0.Fast) (k : Bin.Signed),
      (0 < m)%nat0_fast
      -> (F.exponent.maximum \sub (F.width.significand.trailing \into Bin.Signed) <= k)%b
      -> (m = ((10 \pow F.precision)%nat_fast \into \Nat0.Fast)
        \Disjunction (F.exponent.maximum \sub (F.width.significand.trailing \into Bin.Signed) < k)%b)
      -> round.representation s m k = Representation.Infinity s.
Proof.
  lemma signed_order_incrementation_extensivity
    : \forall (x : Bin.Signed), (x < x \add (Bin.Signed.Positive Nat.Fast.Unity))%b.
  {
    intro x.
    mutatis mutandis (Bin.Signed -> \Integer), (\Nat.Fast -> \Nat) in |- *.
    ipso (Integer.Law.order.incrementation.extensivity (&x \into \Integer)).
  }
  intros s m k p h c.
  match (&m \precedes ((10 \pow F.precision)%nat_fast \into \Nat0.Fast))
    with | | end |- lt.
  - match &m with | | mm end.
    + ex (order_strict_irreflexivity _ &p) quodlibet.
    + lemma unfolded
        : round.representation &s (Nat0.Fast.Positive &mm) &k
          = match
              (&k
                \precedes_or_equal_to (F.exponent.maximum
                  \sub (F.width.significand.trailing \into Bin.Signed)))
            with
            | true  =>
                Option.unwrap.or (Representation.Infinity &s)
                  (Assert.guard
                    (Representation.test.bounds.normal (Nat0.Fast.Positive &mm) &k
                      \or Representation.test.bounds.subnormal (Nat0.Fast.Positive &mm) &k)
                    (Representation.Finite &s (Nat0.Fast.Positive &mm) &k))
            | false => Representation.Infinity &s
            end.
      {
        unfold round.representation in |- *.
        leibniz &lt in |- *.
        quod idem est.
      }
      match &c with | equal | above end.
      * leibniz &equal in &lt.
        let proof l
          := modus aequans
            (Ordered.reflection _ _), &lt.
        ex (order_strict_irreflexivity _ &l) quodlibet.
      * let proof le
          := modus aequans
            (Ordered.Law.order.refutation
              &k (F.exponent.maximum \sub (F.width.significand.trailing \into Bin.Signed))),
            &above.
        leibniz
          -> &unfolded,
          -> &le
          in |- *.
        quod idem est.
  - lemma unfolded
      : round.representation &s &m &k
        = match
            ((&k \add 1)%b
              \precedes_or_equal_to (F.exponent.maximum
                \sub (F.width.significand.trailing \into Bin.Signed)))
          with
          | true  =>
              Option.unwrap.or (Representation.Infinity &s)
                (Assert.guard
                  (Representation.test.bounds.normal
                    ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
                    (&k \add 1)%b
                    \or Representation.test.bounds.subnormal
                      ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
                      (&k \add 1)%b)
                  (Representation.Finite
                    &s ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
                    (&k \add 1)%b))
          | false => Representation.Infinity &s
          end.
    {
      unfold round.representation in |- *.
      leibniz &lt in |- *.
      quod idem est.
    }
    let proof next
      := Closure.Reflexive.Law.left.absorption &h (&signed_order_incrementation_extensivity &k).
    let proof le
      := modus aequans
        (Ordered.Law.order.refutation
          (&k \add 1)%b (F.exponent.maximum \sub (F.width.significand.trailing \into Bin.Signed))),
        &next.
    leibniz
      -> &unfolded,
      -> &le
      in |- *.
    quod idem est.
Qed.

(* The exponent [emax \sub p] of the threshold is one below the largest
 * exponent of a least significant bit.
 *)
(* IEEE754.Model.Law.rounding.halfway *)
#[local]
Lemma halfway
  : (F.exponent.maximum \sub (F.precision \into Bin.Signed))
    = ((\negate 1) \add (F.exponent.maximum \sub (F.width.significand.trailing \into Bin.Signed)))%b.
Proof.
  lemma signed_negation_additivity
    : \forall (x : Bin.Signed) (y : Bin.Signed),
        \negate (x \add y) = ((\negate x) \add (\negate) y).
  {
    intros x y.
    mutatis mutandis (Bin.Signed -> \Integer) in |- *.
    let proof facto := Integer.Law.negation.additivity
      (&x \into \Integer) (&y \into \Integer).
    ipso facto.
  }
  leibniz?
    rounding.precision,
    (signed_subtraction_specification
      F.exponent.maximum ((F.width.significand.trailing \into Bin.Signed) \add 1)%b),
    (&signed_negation_additivity (F.width.significand.trailing \into Bin.Signed) 1%b),
    (Bin.Signed.Law.addition.associativity
      F.exponent.maximum (\negate (F.width.significand.trailing \into Bin.Signed))
      (\negate 1%b)),
    (Bin.Signed.Law.addition.commutativity
      (F.exponent.maximum \add (\negate) (F.width.significand.trailing \into Bin.Signed))
      (\negate 1%b)),
    (signed_subtraction_specification
      F.exponent.maximum (F.width.significand.trailing \into Bin.Signed))
    in |- *.
  quod idem est.
Qed.

(* The numerator [2^(p \add 1) \sub 1] of the threshold, one below [2 \mul 2^p] and
 * at least [2^p].
 *)
(* IEEE754.Model.Law.rounding.threshold *)
#[local]
Lemma threshold
  : (1%nat0_fast
      \add Nat0.Fast.sub.saturating (((10 \pow F.precision) :: 0)%nat_fast \into \Nat0.Fast)
        1%nat0_fast
    = 10%nat0_fast
      \mul ((10 \pow F.precision)%nat_fast \into \Nat0.Fast))%nat0_fast
    \Conjunction (((10 \pow F.precision)%nat_fast \into \Nat0.Fast)
                  <= Nat0.Fast.sub.saturating
                      (((10 \pow F.precision) :: 0)%nat_fast \into \Nat0.Fast)
                        1%nat0_fast)%nat0_fast.
Proof.
  let proof one
    : (1%nat0_fast <= (((10 \pow F.precision) :: 0)%nat_fast \into \Nat0.Fast))%nat0_fast
    := order_succession _ _ (positive_order_positivity ((10 \pow F.precision) :: 0)%nat_fast).
  let proof whole := subtraction_saturating_specification _ _ &one.
  divide et impera.
  - ipso &whole.
  - let proof low
      : (1%nat0_fast <= ((10 \pow F.precision)%nat_fast \into \Nat0.Fast))%nat0_fast
      := order_succession _ _ (positive_order_positivity (10 \pow F.precision)%nat_fast).
    let proof sum
      := addition_order_accumulation _ _ _ _
        &low
          (Closure.Reflexive.Law.reflexivity ((10 \pow F.precision)%nat_fast \into \Nat0.Fast)).
    let proof two
      : (((10 \pow F.precision)%nat_fast \into \Nat0.Fast)
          \add ((10 \pow F.precision)%nat_fast \into \Nat0.Fast)
        = (((10 \pow F.precision) :: 0)%nat_fast \into \Nat0.Fast))%nat0_fast
      := congru (\into \Nat0.Fast), (nat_fast_addition_doubling (10 \pow F.precision)%nat_fast).
    leibniz?
      &two,
      &whole
      in &sum.
    ipso (addition_order_cancellation _ _ _ &sum).
Qed.

(* A value at or past the threshold [(2^(p \add 1) \sub 1) \mul 2^(emax \sub p)] rounds
 * to the infinity of its sign, at a tie rule that goes up from [2^p \sub 1].
 *)
(* IEEE754.Model.Law.rounding.saturation *)
#[local]
Lemma saturation
  : \forall (up : \Nat0.Fast -> \Bool),
      (\forall (q : \Nat0.Fast),
        (\increment q) = ((10 \pow F.precision)%nat_fast \into \Nat0.Fast) -> up q = true)
      -> \forall (s : Bit) (a : \Nat.Fast) (d : \Nat.Fast) (e : Bin.Signed),
            (value 0%bit
              (Nat0.Fast.sub.saturating
                (((10 \pow F.precision) :: 0)%nat_fast \into \Nat0.Fast) 1%nat0_fast)
              Nat.Fast.Unity (F.exponent.maximum \sub (F.precision \into Bin.Signed))
            <= value 0%bit (a \into \Nat0.Fast) d e)%q
            -> round.nearest up s (a \into \Nat0.Fast) d e = Representation.Infinity s.
Proof.
  lemma signed_addition_left_inverse : \forall (x : Bin.Signed), ((\negate x) \add x = 0)%b.
  {
    intro x.
    mutatis mutandis (Bin.Signed -> \Integer) in |- *.
    ipso (Integer.Law.addition.left.inverse (&x \into \Integer)).
  }
  intros up tie s a d e h.
  leibniz (Nat0.Fast.Law.conversion.from.nat.fast.computation &a) in |- *.
  unfold round.nearest in |- *.
  match (rounding.range &a &d &e) with | upper lower end.
  leibniz
    (symm
      (Nat0.Fast.Law.conversion.from.nat.fast.multiplication
        (scale (&e \sub round.quantum &a &d &e)) &a))
    in &upper, &lower.
  let proof sa
    := value.scaling (a \into \Nat0.Fast) &d (e \sub round.quantum &a &d &e)
      (round.quantum &a &d &e).
  leibniz (signed_addition_inversion_subtraction &e (round.quantum &a &d &e)) in &sa.
  leibniz
    (symm
      (Nat0.Fast.Law.conversion.from.nat.fast.multiplication
        (scale (&e \sub round.quantum &a &d &e)) &a))
    in &sa.
  leibniz &sa in &h.
  unfold round.quotient, round.division in |- *.
  match rounding.threshold with | succeeded wide end.
  match
    (division_specification
      ((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
      (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
    with | whole small end.
  match
    (Ordered.trichotomy
      (round.quantum &a &d &e)
      (F.exponent.maximum \sub (F.width.significand.trailing \into Bin.Signed)))
    with | before | rest end.
  - lemma below
      : (round.quantum &a &d &e <= F.exponent.maximum \sub (F.precision \into Bin.Signed))%b.
    {
      let proof step
        := modus aequans
          (signed_order_incrementation_specification
            (round.quantum &a &d &e)
            (F.exponent.maximum \sub (F.width.significand.trailing \into Bin.Signed))),
          &before.
      let proof shifted
        := signed_addition_order_monotonicity (\negate 1%b) _ _ &step.
      leibniz?
        (Bin.Signed.Law.addition.commutativity
          (round.quantum &a &d &e) (Bin.Signed.Positive Nat.Fast.Unity)),
        (Bin.Signed.Law.addition.associativity
          (\negate 1%b) (Bin.Signed.Positive Nat.Fast.Unity) (round.quantum &a &d &e)),
        (&signed_addition_left_inverse (Bin.Signed.Positive Nat.Fast.Unity)),
        (signed_addition_left_identity (round.quantum &a &d &e)),
        rounding.halfway
        in &shifted.
      ipso &shifted.
    }
    let proof j := modus aequans (signed_order_subtraction_nonnegativity _ _), &below.
    let proof th
      := value.scaling
        (Nat0.Fast.sub.saturating (((10 \pow F.precision) :: 0)%nat_fast \into \Nat0.Fast)
          1%nat0_fast)
        Nat.Fast.Unity
        ((F.exponent.maximum \sub (F.precision \into Bin.Signed)) \sub round.quantum &a &d &e)
        (round.quantum &a &d &e).
    leibniz
      -> (signed_addition_inversion_subtraction (F.exponent.maximum \sub (F.precision \into Bin.Signed))
        (round.quantum &a &d &e)),
      -> (scaling.negation _ &j)
      in &th.
    leibniz &th in &h.
    let proof one
      : (1%nat0_fast
        <= Nat0.Fast.Positive
          (scale
            ((F.exponent.maximum \sub (F.precision \into Bin.Signed))
              \sub round.quantum &a &d &e)))%nat0_fast
      := order_succession _ _
        (positive_order_positivity
          (scale
            ((F.exponent.maximum \sub (F.precision \into Bin.Signed))
              \sub round.quantum &a &d &e))).
    let proof grown
      := multiplication_left_order_monotonicity
        (Nat0.Fast.sub.saturating (((10 \pow F.precision) :: 0)%nat_fast \into \Nat0.Fast)
          1%nat0_fast)
        _ _ &one.
    match
      (Nat0.Fast.Law.multiplication.identity
        (Nat0.Fast.sub.saturating (((10 \pow F.precision) :: 0)%nat_fast \into \Nat0.Fast)
          1%nat0_fast))
      with | _ tunit end.
    leibniz
      -> &tunit,
      -> (Nat0.Fast.Law.multiplication.commutativity
        (Nat0.Fast.sub.saturating (((10 \pow F.precision) :: 0)%nat_fast \into \Nat0.Fast)
          1%nat0_fast)
          (Nat0.Fast.Positive
            (scale
              ((F.exponent.maximum \sub (F.precision \into Bin.Signed))
                \sub round.quantum &a &d &e))))
      in &grown.
    let proof chain
      := Closure.Reflexive.Law.transitivity _ _ _
        (multiplication_left_order_monotonicity
          ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast \into \Nat0.Fast)
          _ _ &wide)
        (multiplication_left_order_monotonicity
          ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast \into \Nat0.Fast)
          _ _ &grown).
    leibniz
      -> (Nat0.Fast.Law.multiplication.commutativity
        ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast \into \Nat0.Fast)
        ((10 \pow F.precision)%nat_fast \into \Nat0.Fast)),
      -> (Nat0.Fast.Law.multiplication.commutativity
        ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast \into \Nat0.Fast)
        (Nat0.Fast.Positive
            (scale
              ((F.exponent.maximum \sub (F.precision \into Bin.Signed))
                \sub round.quantum &a &d &e))
          \mul Nat0.Fast.sub.saturating
            (((10 \pow F.precision) :: 0)%nat_fast \into \Nat0.Fast) 1%nat0_fast)%nat0_fast)
      in &chain.
    let proof past := Closure.Reflexive.Law.right.absorption &upper &chain.
    match
      (Nat0.Fast.Law.multiplication.identity
        ((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast))
      with | _ xunit end.
    match &h with | same | less end.
    + let proof l
        : ((Nat0.Fast.Positive
              (scale
                ((F.exponent.maximum \sub (F.precision \into Bin.Signed))
                  \sub round.quantum &a &d &e))
            \mul Nat0.Fast.sub.saturating
              (((10 \pow F.precision) :: 0)%nat_fast \into \Nat0.Fast) 1%nat0_fast)
            \mul ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
              \into \Nat0.Fast)
          = ((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
            \mul 1%nat0_fast)%nat0_fast
        := modus aequans (value.equality _ _ _ _ _), &same.
      leibniz &xunit in &l.
      leibniz &l in &past.
      ex (order_strict_irreflexivity _ &past) quodlibet.
    + let proof l
        : ((Nat0.Fast.Positive
              (scale
                ((F.exponent.maximum \sub (F.precision \into Bin.Signed))
                  \sub round.quantum &a &d &e))
            \mul Nat0.Fast.sub.saturating
              (((10 \pow F.precision) :: 0)%nat_fast \into \Nat0.Fast) 1%nat0_fast)
            \mul ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
              \into \Nat0.Fast)
          < ((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
            \mul 1%nat0_fast)%nat0_fast
        := modus aequans (value.order _ _ _ _ _), &less.
      leibniz &xunit in &l.
      ex
        (order_strict_irreflexivity _ (Nat0.Fast.Law.order.strict.transitivity &past &l))
        quodlibet.
  - match &rest with | same | after end.
    + lemma top
        : (F.exponent.maximum \sub (F.width.significand.trailing \into Bin.Signed)
          <= round.quantum &a &d &e)%b.
      {
        leibniz &same in |- *.
        ipso (Closure.Reflexive.Law.reflexivity _).
      }
      leibniz rounding.halfway in &h.
      leibniz (symm &same) in &h.
      let proof th
        := value.scaling
          (Nat0.Fast.sub.saturating (((10 \pow F.precision) :: 0)%nat_fast \into \Nat0.Fast)
            1%nat0_fast)
          Nat.Fast.Unity (\negate 1%b) (round.quantum &a &d &e).
      leibniz &th in &h.
      match
        (Nat0.Fast.Law.multiplication.identity
          (Nat0.Fast.sub.saturating (((10 \pow F.precision) :: 0)%nat_fast \into \Nat0.Fast)
            1%nat0_fast))
        with | tleft _ end.
      lemma hB
        : (Nat0.Fast.sub.saturating (((10 \pow F.precision) :: 0)%nat_fast \into \Nat0.Fast)
              1%nat0_fast
            \mul ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
              \into \Nat0.Fast)
          <= ((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
            \mul 10%nat0_fast)%nat0_fast.
      {
        unfold Nat0.Fast.LessThanOrEqualTo, Closure.Reflexive in |- *.
        match &h with | equal | less end.
        - let proof l
            : ((1%nat0_fast
                  \mul Nat0.Fast.sub.saturating
                    (((10 \pow F.precision) :: 0)%nat_fast \into \Nat0.Fast) 1%nat0_fast)
                \mul ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
                  \into \Nat0.Fast)
              = ((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
                \mul 10%nat0_fast)%nat0_fast
            := modus aequans (value.equality _ _ _ _ _), &equal.
          leibniz &tleft in &l.
          disj &l, _.
        - let proof l
            : ((1%nat0_fast
                  \mul Nat0.Fast.sub.saturating
                    (((10 \pow F.precision) :: 0)%nat_fast \into \Nat0.Fast) 1%nat0_fast)
                \mul ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
                  \into \Nat0.Fast)
              < ((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
                \mul 10%nat0_fast)%nat0_fast
            := modus aequans (value.order _ _ _ _ _), &less.
          leibniz &tleft in &l.
          disj _, &l.
      }
      let proof extended
        := addition_right_order_extensivity
          (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
            \modulo (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
          ((((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
              \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
            \mul ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
              \into \Nat0.Fast)).
      leibniz
        -> (Nat0.Fast.Law.addition.commutativity
          (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
            \modulo (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
          ((((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
              \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
            \mul ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
              \into \Nat0.Fast))),
        -> &whole
        in &extended.
      let proof qlow := Closure.Reflexive.Law.left.absorption &extended &upper.
      leibniz
        -> (Nat0.Fast.Law.multiplication.commutativity
          (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
            \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
          ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast \into \Nat0.Fast)),
        -> (Nat0.Fast.Law.multiplication.commutativity
          ((10 \pow F.precision)%nat_fast \into \Nat0.Fast)
          ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast \into \Nat0.Fast))
        in &qlow.
      let proof qlt := multiplication_left_order_strict_cancellation _ _ _ &qlow.
      lemma stepped
        : ((\increment
              (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
                \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast))
            \mul ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
              \into \Nat0.Fast)
          = (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
              \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
            \mul ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
              \into \Nat0.Fast)
            \add ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
              \into \Nat0.Fast)).
      {
        match (Nat0.Fast.Law.multiplication.distributivity.over.addition
          ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast \into \Nat0.Fast)
          (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
            \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
          1%nat0_fast) with | _ right end.
        match
          (Nat0.Fast.Law.multiplication.identity
            ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
              \into \Nat0.Fast))
          with | yleft _ end.
        leibniz
          -> (incrementation_specification
            (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
              \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)),
          -> &right,
          -> &yleft
          in |- *.
        quod idem est.
      }
      let proof shy
        := addition_order_strict_monotonicity
          ((((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
              \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
            \mul ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
              \into \Nat0.Fast))
          (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
            \modulo (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
          ((((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
              \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
            \mul ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
              \into \Nat0.Fast))
          ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast \into \Nat0.Fast)
          (Closure.Reflexive.Law.reflexivity _) &small.
      leibniz?
        &whole,
        &stepped
        in &shy.
      let proof doubled
        := multiplication_left_order_strict_monotonicity
          10%nat0_fast _ _ (positive_order_positivity 10%nat_fast) &shy.
      leibniz
        (symm
          (Nat0.Fast.Law.multiplication.associativity
            10%nat0_fast
            (\increment
              (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
                \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast))
            ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
              \into \Nat0.Fast)))
        in &doubled.
      let proof hB' := &hB.
      leibniz
        (Nat0.Fast.Law.multiplication.commutativity
          ((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
          10%nat0_fast)
        in &hB'.
      let proof tq := Closure.Reflexive.Law.left.absorption &hB' &doubled.
      leibniz
        -> (Nat0.Fast.Law.multiplication.commutativity
          (Nat0.Fast.sub.saturating (((10 \pow F.precision) :: 0)%nat_fast \into \Nat0.Fast)
            1%nat0_fast)
          ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast \into \Nat0.Fast)),
        -> (Nat0.Fast.Law.multiplication.commutativity
          (10%nat0_fast
            \mul (\increment
              (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
                \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)))%nat0_fast
          ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast \into \Nat0.Fast))
        in &tq.
      let proof tlt := multiplication_left_order_strict_cancellation _ _ _ &tq.
      let proof tsucc := order_succession _ _ &tlt.
      leibniz
        -> (Nat0.Fast.Law.addition.commutativity
          (Nat0.Fast.sub.saturating (((10 \pow F.precision) :: 0)%nat_fast \into \Nat0.Fast)
            1%nat0_fast)
          1%nat0_fast),
        -> &succeeded
        in &tsucc.
      let proof plow
        := multiplication_left_order_cancellation _ _ _ (positive_order_positivity 10%nat_fast)
          &tsucc.
      let proof phigh := order_succession _ _ &qlt.
      leibniz
        (symm
          (incrementation_specification
            (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
              \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)))
        in &phigh.
      let proof carry := Closure.Reflexive.Law.antisymmetry _ _ &phigh &plow.
      lemma tvalue
        : Nat0.Fast.sub.saturating (((10 \pow F.precision) :: 0)%nat_fast \into \Nat0.Fast)
            1%nat0_fast
          = (10%nat0_fast
              \mul (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
                \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
            \add 1%nat0_fast)%nat0_fast.
      {
        lemma ones
          : (10%nat0_fast
                \mul (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
                  \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
              \add 10%nat0_fast
            = (10%nat0_fast
                  \mul (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast
                      \into \Nat0.Fast)
                    \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
                \add 1%nat0_fast)
              \add 1%nat0_fast)%nat0_fast.
        {
          leibniz
            (Nat0.Fast.Law.addition.associativity
              (10%nat0_fast
                \mul (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
                  \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast))%nat0_fast
              1%nat0_fast 1%nat0_fast)
            in |- *.
          quod idem est.
        }
        let proof s1 := &succeeded.
        match
          (Nat0.Fast.Law.multiplication.distributivity.over.addition
            10%nat0_fast
            (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
              \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
            1%nat0_fast)
          with | left _ end.
        match (Nat0.Fast.Law.multiplication.identity 10%nat0_fast)
          with | _ tright end.
        leibniz?
          &carry,
          (incrementation_specification
            (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
              \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)),
          &left,
          &tright,
          &ones
          in &s1.
        leibniz
          (Nat0.Fast.Law.addition.commutativity
            (10%nat0_fast
                \mul (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
                  \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
              \add 1%nat0_fast)%nat0_fast
            1%nat0_fast)
          in &s1.
        match
          (Nat0.Fast.Law.addition.cancellativity 1%nat0_fast
            (Nat0.Fast.sub.saturating (((10 \pow F.precision) :: 0)%nat_fast \into \Nat0.Fast)
              1%nat0_fast)
            (10%nat0_fast
                \mul (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
                  \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
              \add 1%nat0_fast)%nat0_fast)
          with | cancel _ end.
        ipso (&cancel &s1).
      }
      lemma remainder
        : (((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast \into \Nat0.Fast)
          <= (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
              \modulo (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
            \add (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
              \modulo (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast))%nat0_fast.
      {
        let proof hB'' := &hB'.
        match (Nat0.Fast.Law.multiplication.distributivity.over.addition
          ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast \into \Nat0.Fast)
          (10%nat0_fast
            \mul (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
              \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast))%nat0_fast
          1%nat0_fast) with | _ right end.
        match
          (Nat0.Fast.Law.multiplication.identity
            ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
              \into \Nat0.Fast))
          with | yleft _ end.
        match
          (Nat0.Fast.Law.multiplication.distributivity.over.addition
            10%nat0_fast
            ((((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
                \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
              \mul ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
                \into \Nat0.Fast))
            (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
              \modulo (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast))
          with | left _ end.
        leibniz (symm &whole) in &hB''.
        leibniz?
          &tvalue,
          &right,
          &yleft,
          &left,
          (Nat0.Fast.Law.multiplication.associativity
            10%nat0_fast
            (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
              \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
            ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
              \into \Nat0.Fast)),
          (multiplication_left_doubling
            (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
              \modulo (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast))
          in &hB''.
        ipso (addition_order_cancellation _ _ _ &hB'').
      }
      match
        (((((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
              \modulo (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
            \add (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
              \modulo (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast))
          <=> ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
            \into \Nat0.Fast))
        with | Less | Equal | Greater end |- c.
      * let proof l
          := modus aequans
            (Ordered.Law.comparison.strict.specification _ _), &c.
        ex
          (order_strict_irreflexivity _ (Closure.Reflexive.Law.left.absorption &remainder &l))
          quodlibet.
      * leibniz
          -> (&tie
            (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
              \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
            &carry),
          -> &carry
          in |- *.
        ipso
          (rounding.infinity &s ((10 \pow F.precision)%nat_fast \into \Nat0.Fast)
            (round.quantum &a &d &e) (positive_order_positivity _) &top ((refl _) \disj _)).
      * leibniz &carry in |- *.
        ipso
          (rounding.infinity &s ((10 \pow F.precision)%nat_fast \into \Nat0.Fast)
            (round.quantum &a &d &e) (positive_order_positivity _) &top ((refl _) \disj _)).
    + let proof past := Closure.Reflexive.Law.left.absorption rounding.span &after.
      match &lower with | least | low end.
      * leibniz &least in &past.
        ex (signed_order_strict_irreflexivity _ &past) quodlibet.
      * let proof qbound
          := modus aequans
            (division_characterization _
              ((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
              (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast),
            &low.
        let proof qpos
          := Closure.Reflexive.Law.right.absorption
            (positive_order_positivity (10 \pow F.width.significand.trailing)%nat_fast) &qbound.
        let proof top := Closure.Reflexive.Law.inclusion _ _ &after.
        match
          (((((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
                \modulo (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
              \add (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
                \modulo (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast))
            <=> ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
              \into \Nat0.Fast))
          with | Less | Equal | Greater end.
        --  ipso
              (rounding.infinity &s
                (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
                  \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
                (round.quantum &a &d &e) &qpos &top (_ \disj &after)).
        --  match
              (&up
                (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
                  \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast))
              with | | end.
            ++  ipso
                  (rounding.infinity &s
                    (\increment
                      (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast
                          \into \Nat0.Fast)
                        \div (scale (\negate (&e \sub round.quantum &a &d &e))
                          \mul &d)%nat_fast))
                    (round.quantum &a &d &e)
                    (incrementation_order_positivity
                      (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast
                          \into \Nat0.Fast)
                        \div (scale (\negate (&e \sub round.quantum &a &d &e))
                          \mul &d)%nat_fast))
                    &top
                    (_ \disj &after)).
            ++  ipso
                  (rounding.infinity &s
                    (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
                      \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
                    (round.quantum &a &d &e) &qpos &top (_ \disj &after)).
        --  ipso
              (rounding.infinity &s
                (\increment
                  (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
                    \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast))
                (round.quantum &a &d &e)
                (incrementation_order_positivity
                  (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
                    \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast))
                &top
                (_ \disj &after)).
Qed.

(* The integer [2^p \sub 1] below [2^p] is odd, so the rule of [ties.even] goes
 * up from it.
 *)
(* IEEE754.Model.Law.rounding.oddness *)
#[local]
Lemma oddness
  : \forall (q : \Nat0.Fast),
      (\increment q) = ((10 \pow F.precision)%nat_fast \into \Nat0.Fast)
      -> (\fun (q : \Nat0.Fast) .
            match q with
            | Nat0.Fast.Zero                             => false
            | 1%nat0_fast          => true
            | Nat0.Fast.Positive (Nat.Fast.AppendZero _) => false
            | Nat0.Fast.Positive (Nat.Fast.AppendOne _)  => true
            end) q
        = true.
Proof.
  intros q h.
  leibniz precision.doubling in &h.
  match &q with | | p end.
  - leibniz?
      Nat0.Fast.Law.incrementation.zero,
      (Nat0.Fast.Law.conversion.from.nat.fast.computation Nat.Fast.Unity)
      in &h.
    let proof i := positive_injectivity _ _ &h.
    ex &i quodlibet.
  - match &p with | | c | c end.
    + quod idem est.
    + leibniz?
        (Nat0.Fast.Law.incrementation.positive (&c :: 0)%nat_fast),
        (Nat0.Fast.Law.conversion.from.nat.fast.computation (\increment (&c :: 0))%nat_fast)
        in &h.
      let proof i := positive_injectivity _ _ &h.
      ex &i quodlibet.
    + quod idem est.
Qed.

(* A value that a finite number has is rounded, at any tie rule, to a
 * finite number of that value.
 *)
(* IEEE754.Model.Law.rounding.exactness *)
#[local]
Lemma exactness
  : \forall (up : \Nat0.Fast -> \Bool) (s : Bit) (a : \Nat.Fast) (d : \Nat.Fast) (e : Bin.Signed)
      (x : T),
      (x \into Option \Rational) = Some (value s (a \into \Nat0.Fast) d e)
      -> (((round.nearest up s (a \into \Nat0.Fast) d e) \into T) \into Option \Rational)
        = Some (value s (a \into \Nat0.Fast) d e).
Proof.
  intros up s a d e x v.
  match (&x \into Representation) with | sx | sx | sx p ap | sx m ex ax end |- r.
  - let proof z := narrowing.rational.zero &x &sx &r.
    leibniz &z in &v.
    let proof w := Option.Law.some.injectivity &v.
    match &s with | | end.
    + let proof p := value.positivity &a &d &e.
      leibniz (symm &w) in &p.
      ex (Ordered.irreflexivity _ &p) quodlibet.
    + let proof p := value.negativity &a &d &e.
      leibniz (symm &w) in &p.
      ex (Ordered.irreflexivity _ &p) quodlibet.
  - leibniz (conversion.into.rational.computation &x) in &v.
    leibniz &r in &v.
    ex &v quodlibet.
  - leibniz (conversion.into.rational.computation &x) in &v.
    leibniz &r in &v.
    ex &v quodlibet.
  - let proof f := narrowing.rational.finite &x &sx &m &ex &ax &r.
    leibniz &f in &v.
    let proof w := Option.Law.some.injectivity &v.
    match (rounding.unpacking &m &ex &ax) with | positive rest end.
    match &rest with | narrow rest1 end.
    match &rest1 with | bottom rest2 end.
    match &rest2 with | top kind end.
    match &m with | | mm end.
    + ex (order_strict_irreflexivity _ &positive) quodlibet.
    + match (value.sign &sx &mm Nat.Fast.Unity &ex &s &a &d &e &w) with | sign magnitude end.
      leibniz (Nat0.Fast.Law.conversion.from.nat.fast.computation &a) in |- *.
      unfold round.nearest in |- *.
      leibniz (symm (Nat0.Fast.Law.conversion.from.nat.fast.computation &a)) in |- *.
      match (rounding.range &a &d &e) with | upper lower end.
      let proof floor := rounding.floor &a &d &e.
      let proof sa
        := value.scaling (a \into \Nat0.Fast) &d (e \sub round.quantum &a &d &e) (round.quantum &a &d &e).
      leibniz (signed_addition_inversion_subtraction &e (round.quantum &a &d &e)) in &sa.
      let proof sm
        := value.scaling
          (&mm \into \Nat0.Fast) Nat.Fast.Unity (ex \sub round.quantum &a &d &e)
          (round.quantum &a &d &e).
      leibniz (signed_addition_inversion_subtraction &ex (round.quantum &a &d &e)) in &sm.
      leibniz
        -> &sa,
        -> &sm
        in &magnitude.
      let proof same := modus aequans (value.equality _ _ _ _ _), &magnitude.
      match
        (Nat0.Fast.Law.multiplication.identity
          (((scale (&e \sub round.quantum &a &d &e)) \into \Nat0.Fast)
            \mul (&a \into \Nat0.Fast))%nat0_fast)
        with | _ unit end.
      match (Nat0.Fast.Law.multiplication.identity 1%nat0_fast) with | unity _ end.
      match (Nat0.Fast.Law.multiplication.identity (&mm \into \Nat0.Fast)) with | mleft _ end.
      lemma exponent
        : &ex = round.quantum &a &d &e
          \Conjunction ((((scale (&e \sub round.quantum &a &d &e)) \into \Nat0.Fast)
                          \mul (&a \into \Nat0.Fast))%nat0_fast
                        = (Nat0.Fast.Positive &mm)
                          \mul ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
                            \into \Nat0.Fast)).
      {
        match ((&ex \sub round.quantum &a &d &e)) with | j | | j end |- c.
        - leibniz
            -> (scaling.case.negative &j),
            -> (Bin.Signed.Law.negation.negative &j),
            -> (scaling.case.positive &j),
            -> (Nat0.Fast.Law.conversion.from.nat.fast.computation Nat.Fast.Unity),
            -> &mleft,
            -> (Nat0.Fast.Law.conversion.from.nat.fast.computation &mm)
            in &same.
          match (Nat.Fast.Law.multiplication.identity (10 \pow &j)%nat_fast) with | _ junit end.
          leibniz &junit in &same.
          lemma flip : (round.quantum &a &d &e \sub &ex) = (&j \into Bin.Signed).
          {
            leibniz?
              (signed_subtraction_anticommutativity &ex (round.quantum &a &d &e)),
              &c
              in |- *.
            quod idem est.
          }
          let proof gap := signed_order_sign_positivity &j.
          leibniz (symm &flip) in &gap.
          let proof later
            := modus aequans (signed_order_subtraction_positivity &ex (round.quantum &a &d &e)),
              &gap.
          let proof above := Closure.Reflexive.Law.left.absorption &bottom &later.
          match &lower with | least | wide end.
          + leibniz &least in &above.
            ex (signed_order_strict_irreflexivity _ &above) quodlibet.
          + let proof raised
              := multiplication_left_order_monotonicity
                ((10 \pow &j)%nat_fast \into \Nat0.Fast) _ _ &wide.
            leibniz?
              (Nat0.Fast.Law.multiplication.commutativity ((10 \pow &j)%nat_fast \into \Nat0.Fast)
                (((scale (&e \sub round.quantum &a &d &e)) \into \Nat0.Fast)
                  \mul (&a \into \Nat0.Fast))%nat0_fast),
              &same,
              (Nat0.Fast.Law.multiplication.associativity
                ((10 \pow &j)%nat_fast \into \Nat0.Fast)
                ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
                ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
                  \into \Nat0.Fast)),
              (Nat0.Fast.Law.multiplication.commutativity
                (((10 \pow &j)%nat_fast \into \Nat0.Fast)
                  \mul ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))%nat0_fast
                ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
                  \into \Nat0.Fast)),
              (Nat0.Fast.Law.multiplication.commutativity
                (Nat0.Fast.Positive &mm)
                ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
                  \into \Nat0.Fast))
              in &raised.
            let proof bound
              := multiplication_left_order_cancellation
                _ _ _
                (positive_order_positivity
                  (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
                &raised.
            lemma powered
              : (10%nat0_fast
                <= ((10 \pow &j)%nat_fast \into \Nat0.Fast))%nat0_fast.
            {
              match (nat_fast_exponentiation_order_extensivity 10%nat_fast &j)
                with | level | rise end.
              - leibniz (symm &level) in |- *.
                ipso (Closure.Reflexive.Law.reflexivity _).
              - match &rise with | witness reached end.
                lemma risen
                  : (10%nat0_fast
                    < ((10 \pow &j)%nat_fast \into \Nat0.Fast))%nat0_fast.
                {
                  unfold Nat0.Fast.LessThan in |- *.
                  exists &witness.
                  ipso (congru (\into \Nat0.Fast), &reached).
                }
                ipso (Closure.Reflexive.Law.inclusion _ _ &risen).
            }
            let proof wider
              := multiplication_left_order_monotonicity
                ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast) _ _ &powered.
            leibniz?
              (Nat0.Fast.Law.multiplication.commutativity
                ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
                10%nat0_fast),
              rounding.binade,
              (Nat0.Fast.Law.multiplication.commutativity
                ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
                ((10 \pow &j)%nat_fast \into \Nat0.Fast))
              in &wider.
            let proof most := Closure.Reflexive.Law.transitivity _ _ _ &wider &bound.
            ex
              (order_strict_irreflexivity _
                (Closure.Reflexive.Law.left.absorption &most &narrow))
              quodlibet.
        - leibniz
            -> Bin.Signed.Law.negation.zero,
            -> scaling.case.zero,
            -> (Nat0.Fast.Law.conversion.from.nat.fast.multiplication
              Nat.Fast.Unity Nat.Fast.Unity),
            -> (Nat0.Fast.Law.conversion.from.nat.fast.computation Nat.Fast.Unity),
            -> &unity,
            -> &mleft,
            -> (Nat0.Fast.Law.conversion.from.nat.fast.computation &mm)
            in &same.
          leibniz &unit in &same.
          divide et impera.
          + let proof back := signed_addition_inversion_subtraction &ex (round.quantum &a &d &e).
            leibniz
              -> &c,
              -> (signed_addition_left_identity (round.quantum &a &d &e))
              in &back.
            ipso (symm &back).
          + ipso (symm &same).
        - leibniz
            -> (Bin.Signed.Law.negation.positive &j),
            -> (scaling.case.negative &j),
            -> (scaling.case.positive &j),
            -> (Nat0.Fast.Law.conversion.from.nat.fast.multiplication
              Nat.Fast.Unity Nat.Fast.Unity),
            -> (Nat0.Fast.Law.conversion.from.nat.fast.computation Nat.Fast.Unity),
            -> &unity,
            -> (Nat0.Fast.Law.conversion.from.nat.fast.computation &mm)
            in &same.
          leibniz &unit in &same.
          let proof gap := signed_order_sign_positivity &j.
          leibniz (Bin.Signed.Law.conversion.from.nat.fast.computation &j) in &gap.
          leibniz (symm &c) in &gap.
          let proof earlier
            := modus aequans (signed_order_subtraction_positivity (round.quantum &a &d &e) &ex),
              &gap.
          match &kind with | wide | least end.
          + let proof first
              := multiplication_left_order_monotonicity
                ((10 \pow &j)%nat_fast \into \Nat0.Fast) _ _ &wide.
            lemma powered
              : (10%nat0_fast
                <= ((10 \pow &j)%nat_fast \into \Nat0.Fast))%nat0_fast.
            {
              match (nat_fast_exponentiation_order_extensivity 10%nat_fast &j)
                with | level | rise end.
              - leibniz (symm &level) in |- *.
                ipso (Closure.Reflexive.Law.reflexivity _).
              - match &rise with | witness reached end.
                lemma risen
                  : (10%nat0_fast
                    < ((10 \pow &j)%nat_fast \into \Nat0.Fast))%nat0_fast.
                {
                  unfold Nat0.Fast.LessThan in |- *.
                  exists &witness.
                  ipso (congru (\into \Nat0.Fast), &reached).
                }
                ipso (Closure.Reflexive.Law.inclusion _ _ &risen).
            }
            let proof second
              := multiplication_left_order_monotonicity
                ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast) _ _ &powered.
            leibniz?
              (Nat0.Fast.Law.multiplication.commutativity
                ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
                10%nat0_fast),
              rounding.binade,
              (Nat0.Fast.Law.multiplication.commutativity
                ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
                ((10 \pow &j)%nat_fast \into \Nat0.Fast))
              in &second.
            let proof most := Closure.Reflexive.Law.transitivity _ _ _ &second &first.
            let proof scaled
              := multiplication_left_order_monotonicity
                ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
                  \into \Nat0.Fast)
                _ _ &most.
            leibniz
              -> (Nat0.Fast.Law.multiplication.commutativity
                ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
                  \into \Nat0.Fast)
                ((10 \pow F.precision)%nat_fast \into \Nat0.Fast)),
              -> (Nat0.Fast.Law.multiplication.commutativity
                ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
                  \into \Nat0.Fast)
                (((10 \pow &j)%nat_fast \into \Nat0.Fast) \mul (Nat0.Fast.Positive &mm))%nat0_fast),
              -> &same
              in &scaled.
            ex
              (order_strict_irreflexivity _
                (Closure.Reflexive.Law.left.absorption &scaled &upper))
              quodlibet.
          + leibniz &least in &earlier.
            ex
              (signed_order_strict_irreflexivity _
                (Closure.Reflexive.Law.left.absorption &floor &earlier))
              quodlibet.
      }
      match &exponent with | at_k divided end.
      match
        (Nat0.Fast.Law.addition.identity
          ((Nat0.Fast.Positive &mm)
            \mul ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
              \into \Nat0.Fast)))
        with | _ nothing end.
      leibniz
        <- (Nat0.Fast.Law.conversion.from.nat.fast.multiplication
          (scale (&e \sub round.quantum &a &d &e)) &a),
        <- &nothing
        in &divided.
      lemma quotient
        : round.quotient &up &a &d (&e \sub round.quantum &a &d &e) = (Nat0.Fast.Positive &mm).
      {
        unfold round.quotient, round.division in |- *.
        match
          (division_uniqueness
            ((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
            (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
            (Nat0.Fast.Positive &mm) 0%nat0_fast
            ((symm &divided) \conj (positive_order_positivity _)))
          with | q0 r0 end.
        leibniz
          -> &q0,
          -> &r0
          in |- *.
        quod idem est.
      }
      leibniz?
        &quotient,
        &at_k,
        (rounding.encoding &s (Nat0.Fast.Positive &mm) &ex &ax)
        in |- *.
      leibniz
        (narrowing.rational.finite _ &s (Nat0.Fast.Positive &mm) &ex &ax
          (conversion.representation.retraction _))
        in |- *.
      leibniz &sign in &w.
      leibniz &w in |- *.
      quod idem est.
Qed.

(* A finite value that [Representation_into_t] gives back is the value of its
 * significand at its exponent, the carry changing nothing.
 *)
(* IEEE754.Model.Law.rounding.reading *)
#[local]
Lemma reading
  : \forall (s : Bit) (m : \Nat0.Fast) (k : Bin.Signed) (r : \Rational),
      (m <= ((10 \pow F.precision)%nat_fast \into \Nat0.Fast))%nat0_fast
      -> (((round.representation s m k) \into T) \into Option \Rational) = Some r
      -> r = value s m Nat.Fast.Unity k.
Proof.
  intros s m k r h v.
  lemma empty
    : (((Representation.Infinity &s) \into T) \into Option \Rational) = None.
  {
    leibniz
      (conversion.into.rational.computation ((Representation.Infinity &s) \into T))
      in |- *.
    leibniz (conversion.representation.retraction (Representation.Infinity &s)) in |- *.
    quod idem est.
  }
  lemma guarded
    : \forall (m' : \Nat0.Fast) (k' : Bin.Signed),
        ((Option.unwrap.or (Representation.Infinity &s)
            (Assert.guard
              (Representation.test.bounds.normal m' k'
                \or Representation.test.bounds.subnormal m' k')
              (Representation.Finite &s m' k'))) \into T) \into Option \Rational
        = Some &r
        -> &r = value &s m' Nat.Fast.Unity k'.
  {
    intros m' k' g.
    match
      (guarding (Representation.Infinity &s)
        (Representation.test.bounds.normal &m' &k' \or Representation.test.bounds.subnormal &m' &k')
        (Representation.Finite &s &m' &k'))
      with | i | f end.
    - leibniz
        -> &i,
        -> &empty
        in &g.
      ex &g quodlibet.
    - match &f with | p e end.
      leibniz
        -> &e,
        -> (narrowing.rational.finite _ &s &m' &k' &p (conversion.representation.retraction _))
        in &g.
      ipso (symm (Option.Law.some.injectivity &g)).
  }
  match (&m \precedes ((10 \pow F.precision)%nat_fast \into \Nat0.Fast))
    with | | end |- lt.
  - lemma unfolded
      : round.representation &s &m &k
        = match &m with
          | Nat0.Fast.Zero       => Representation.Zero &s
          | Nat0.Fast.Positive _ =>
              match
                (&k
                  \precedes_or_equal_to (F.exponent.maximum
                    \sub (F.width.significand.trailing \into Bin.Signed)))
              with
              | true  =>
                  Option.unwrap.or (Representation.Infinity &s)
                    (Assert.guard
                      (Representation.test.bounds.normal &m &k
                        \or Representation.test.bounds.subnormal &m &k)
                      (Representation.Finite &s &m &k))
              | false => Representation.Infinity &s
              end
          end.
    {
      unfold round.representation in |- *.
      leibniz &lt in |- *.
      quod idem est.
    }
    leibniz &unfolded in &v.
    match &m with | | mm end.
    + leibniz (narrowing.rational.zero _ &s (conversion.representation.retraction _)) in &v.
      leibniz (value.zero &s Nat.Fast.Unity &k) in |- *.
      ipso (symm (Option.Law.some.injectivity &v)).
    + match
        (&k
          \precedes_or_equal_to (F.exponent.maximum
            \sub (F.width.significand.trailing \into Bin.Signed)))
        with | | end |- c.
      * ipso (&guarded _ _ &v).
      * leibniz &empty in &v.
        ex &v quodlibet.
  - let proof top
      := modus aequans
        (Ordered.Law.order.strict.refutation
          &m ((10 \pow F.precision)%nat_fast \into \Nat0.Fast)),
        &lt.
    let proof em := Closure.Reflexive.Law.antisymmetry _ _ &h &top.
    lemma unfolded
      : round.representation &s &m &k
        = match
            ((&k \add 1)%b
              \precedes_or_equal_to (F.exponent.maximum
                \sub (F.width.significand.trailing \into Bin.Signed)))
          with
          | true  =>
              Option.unwrap.or (Representation.Infinity &s)
                (Assert.guard
                  (Representation.test.bounds.normal
                    ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
                    (&k \add 1)%b
                    \or Representation.test.bounds.subnormal
                      ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
                      (&k \add 1)%b)
                  (Representation.Finite
                    &s ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
                    (&k \add 1)%b))
          | false => Representation.Infinity &s
          end.
    {
      unfold round.representation in |- *.
      leibniz &lt in |- *.
      quod idem est.
    }
    leibniz &unfolded in &v.
    match
      ((&k \add 1)%b
        \precedes_or_equal_to (F.exponent.maximum \sub (F.width.significand.trailing \into Bin.Signed)))
      with | | end |- c.
    + leibniz (&guarded _ _ &v) in |- *.
      leibniz
        -> &em,
        -> (Bin.Signed.Law.addition.commutativity &k 1%b),
        -> (distance.rescaling
          &s ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast) Nat.Fast.Unity
          1%b &k),
        -> rounding.binade
        in |- *.
      quod idem est.
    + leibniz &empty in &v.
      ex &v quodlibet.
Qed.

(* How [round.division] chose, with [r'] what the remainder lacks of the
 * divisor: down when the remainder is at most [r'], up when at least, and at
 * a tie as [up] says.
 *)
(* IEEE754.Model.Law.rounding.choice *)
#[local]
Lemma choice
  : \forall (up : \Nat0.Fast -> \Bool) (x : \Nat.Fast) (y : \Nat.Fast) (r' : \Nat.Fast),
      (((x \into \Nat0.Fast) \modulo y) \add (r' \into \Nat0.Fast) = (y \into \Nat0.Fast))
      -> (round.division up x y = ((x \into \Nat0.Fast) \div y)
          \Conjunction (((x \into \Nat0.Fast) \modulo y) <= (r' \into \Nat0.Fast))%nat0_fast
          \Conjunction (((x \into \Nat0.Fast) \modulo y) = (r' \into \Nat0.Fast)
            -> up ((x \into \Nat0.Fast) \div y) = false))
        \Disjunction (round.division up x y = (\increment ((x \into \Nat0.Fast) \div y))
                      \Conjunction ((r' \into \Nat0.Fast) <= ((x \into \Nat0.Fast) \modulo y))%nat0_fast
                      \Conjunction (((x \into \Nat0.Fast) \modulo y) = (r' \into \Nat0.Fast)
                        -> up ((x \into \Nat0.Fast) \div y) = true)).
Proof.
  intros up x y r' h.
  unfold round.division in |- *.
  let Q := ((&x \into \Nat0.Fast) \div &y) in |- *.
  match
    ((((&x \into \Nat0.Fast) \modulo &y) \add ((&x \into \Nat0.Fast) \modulo &y))
      <=> (&y \into \Nat0.Fast))
    with | Less | Equal | Greater end |- c.
  - let proof l
      := modus aequans
        (Ordered.Law.comparison.strict.specification _ _), &c.
    leibniz (symm &h) in &l.
    lemma no : ((&x \into \Nat0.Fast) \modulo &y) = (&r' \into \Nat0.Fast) -> &up &Q = false.
    {
      intro e.
      leibniz &e in &l.
      ex (order_strict_irreflexivity _ &l) quodlibet.
    }
    ipso
      (((refl _) \conj
          ((addition_order_cancellation _ _ _ (Closure.Reflexive.Law.inclusion _ _ &l)) \conj
            &no)) \disj
        _).
  - let proof e
      := modus aequans
        (Ordered.Law.comparison.equality.specification _ _), &c.
    leibniz (symm &h) in &e.
    match
      (Nat0.Fast.Law.addition.cancellativity
        ((&x \into \Nat0.Fast) \modulo &y) ((&x \into \Nat0.Fast) \modulo &y)
        (&r' \into \Nat0.Fast))
      with | left _ end.
    let proof tie := &left &e.
    lemma ge : ((&r' \into \Nat0.Fast) <= ((&x \into \Nat0.Fast) \modulo &y))%nat0_fast.
    {
      leibniz &tie in |- *.
      ipso (Closure.Reflexive.Law.reflexivity _).
    }
    lemma le : (((&x \into \Nat0.Fast) \modulo &y) <= (&r' \into \Nat0.Fast))%nat0_fast.
    {
      leibniz &tie in |- *.
      ipso (Closure.Reflexive.Law.reflexivity _).
    }
    match (&up &Q) with | | end |- u.
    + ipso
        (_ \disj
          ((refl _) \conj
            (&ge \conj
              (\fun (_ : ((&x \into \Nat0.Fast) \modulo &y) = (&r' \into \Nat0.Fast)) . refl
                true)))).
    + ipso
        (((refl _) \conj
          (&le \conj
            (\fun (_ : ((&x \into \Nat0.Fast) \modulo &y) = (&r' \into \Nat0.Fast)) . refl
              false))) \disj
          _).
  - let proof l
      := modus aequans
        (Ordered.Law.comparison.strict.transposition.specification _ _),
        &c.
    leibniz (symm &h) in &l.
    lemma no : ((&x \into \Nat0.Fast) \modulo &y) = (&r' \into \Nat0.Fast) -> &up &Q = true.
    {
      intro e.
      leibniz &e in &l.
      ex (order_strict_irreflexivity _ &l) quodlibet.
    }
    ipso
      (_ \disj
        ((refl _) \conj
          ((addition_order_cancellation _ _ _ (Closure.Reflexive.Law.inclusion _ _ &l)) \conj
            &no))).
Qed.

(* The rounded quotient at the quantum is at most [2^p]. *)
(* IEEE754.Model.Law.rounding.ceiling *)
#[local]
Lemma ceiling
  : \forall (up : \Nat0.Fast -> \Bool) (a : \Nat.Fast) (d : \Nat.Fast) (e : Bin.Signed),
      (round.quotient up a d (e \sub round.quantum a d e)
        <= ((10 \pow F.precision)%nat_fast \into \Nat0.Fast))%nat0_fast.
Proof.
  intros up a d e.
  match (rounding.range &a &d &e) with | upper _ end.
  leibniz
    (symm
      (Nat0.Fast.Law.conversion.from.nat.fast.multiplication
        (scale (&e \sub round.quantum &a &d &e)) &a))
    in &upper.
  unfold round.quotient in |- *.
  match
    (division_specification
      ((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
      (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
    with | whole small end.
  match &small with | r' hr end.
  let proof extended
    := addition_right_order_extensivity
      (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
        \modulo (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
      ((((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
          \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
        \mul ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
          \into \Nat0.Fast)).
  leibniz
    -> (Nat0.Fast.Law.addition.commutativity
      (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
        \modulo (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
      ((((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
          \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
        \mul ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
          \into \Nat0.Fast))),
    -> &whole
    in &extended.
  let proof qlow := Closure.Reflexive.Law.left.absorption &extended &upper.
  leibniz
    -> (Nat0.Fast.Law.multiplication.commutativity
      (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
        \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
      ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast \into \Nat0.Fast)),
    -> (Nat0.Fast.Law.multiplication.commutativity
      ((10 \pow F.precision)%nat_fast \into \Nat0.Fast)
      ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast \into \Nat0.Fast))
    in &qlow.
  let proof qlt := multiplication_left_order_strict_cancellation _ _ _ &qlow.
  match
    (rounding.choice &up
      (scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast
      (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
      &r' &hr)
    with | lo | hi end.
  - match &lo with | m1 _ end.
    leibniz &m1 in |- *.
    ipso (Closure.Reflexive.Law.inclusion _ _ &qlt).
  - match &hi with | m1 _ end.
    leibniz
      -> &m1,
      -> (incrementation_specification
        (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
          \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast))
      in |- *.
    ipso (order_succession _ _ &qlt).
Qed.

(* The value of a finite result is the rounded quotient at the quantum. *)
(* IEEE754.Model.Law.rounding.result *)
#[local]
Lemma result
  : \forall (up : \Nat0.Fast -> \Bool) (s : Bit) (a : \Nat.Fast) (d : \Nat.Fast) (e : Bin.Signed)
      (r : \Rational),
      (((round.nearest up s (a \into \Nat0.Fast) d e) \into T) \into Option \Rational) = Some r
      -> r
        = value s (round.quotient up a d (e \sub round.quantum a d e)) Nat.Fast.Unity
            (round.quantum a d e).
Proof.
  intros up s a d e r h.
  leibniz (rounding.nearest.case.positive &up &s &a &d &e) in &h.
  ipso (rounding.reading _ _ _ _ (rounding.ceiling &up &a &d &e) &h).
Qed.

(* Every finite value is a significand below [2^p] at an exponent no lower
 * than the least, normal unless at the least.
 *)
(* IEEE754.Model.Law.rounding.finiteness *)
#[local]
Lemma finiteness
  : \forall (z : T) (w : \Rational),
      (z \into Option \Rational) = Some w
      -> \forsome (sz : Bit) (mz : \Nat0.Fast) (ez : Bin.Signed),
            w = value sz mz Nat.Fast.Unity ez
            \Conjunction (mz < ((10 \pow F.precision)%nat_fast \into \Nat0.Fast))%nat0_fast
            \Conjunction (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed)
              <= ez)%b
            \Conjunction ((((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
              <= mz)%nat0_fast
                          \Disjunction ez
                            = (F.exponent.minimum
                              \sub (F.width.significand.trailing \into Bin.Signed))).
Proof.
  intros z w h.
  match (&z \into Representation) with | sz | sz | sz p ap | sz m ez ax end |- rr.
  - let proof v := narrowing.rational.zero &z &sz &rr.
    leibniz &v in &h.
    exists &sz, 0%nat0_fast, (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed)).
    leibniz
      (value.zero &sz Nat.Fast.Unity
        (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed)))
      in |- *.
    ipso
      ((symm (Option.Law.some.injectivity &h)) \conj
        ((positive_order_positivity _) \conj
          ((Closure.Reflexive.Law.reflexivity _) \conj (_ \disj (refl _))))).
  - leibniz (conversion.into.rational.computation &z) in &h.
    leibniz &rr in &h.
    ex &h quodlibet.
  - leibniz (conversion.into.rational.computation &z) in &h.
    leibniz &rr in &h.
    ex &h quodlibet.
  - let proof v := narrowing.rational.finite &z &sz &m &ez &ax &rr.
    leibniz &v in &h.
    match (rounding.unpacking &m &ez &ax) with | _ rest end.
    match &rest with | narrow rest1 end.
    match &rest1 with | bottom rest2 end.
    match &rest2 with | _ kind end.
    exists &sz, &m, &ez.
    ipso
      ((symm (Option.Law.some.injectivity &h)) \conj (&narrow \conj (&bottom \conj &kind))).
Qed.

(* The result of any tie rule is no farther from the exact value than any
 * finite value, and as near only when it is that value or the value lies
 * halfway, the rule having decided, between the two neighbors at the
 * quantum, one of which the finite value then is.
 *)
(* IEEE754.Model.Law.rounding.proximity *)
#[local]
Lemma proximity
  : \forall (up : \Nat0.Fast -> \Bool) (s : Bit) (a : \Nat.Fast) (d : \Nat.Fast) (e : Bin.Signed)
      (z : T) (r : \Rational) (w : \Rational),
      (((round.nearest up s (a \into \Nat0.Fast) d e) \into T) \into Option \Rational) = Some r
      -> (z \into Option \Rational) = Some w
      -> (Rational.abs (value s (a \into \Nat0.Fast) d e \sub r) <= Rational.abs (value s (a \into \Nat0.Fast) d e \sub w))%q
        \Conjunction (Rational.abs (value s (a \into \Nat0.Fast) d e \sub r) = Rational.abs (value s (a \into \Nat0.Fast) d e \sub w)
                      -> w = r
                        \Disjunction (((round.quotient up a d (e \sub round.quantum a d e)
                                        = (((scale (e \sub round.quantum a d e) \mul a)%nat_fast
                                            \into \Nat0.Fast)
                                          \div (scale (\negate (e \sub round.quantum a d e)) \mul
                                            d)%nat_fast)%nat0_fast
                                      \Conjunction up
                                                    (((scale (e \sub round.quantum a d e)
                                                        \mul a)%nat_fast \into \Nat0.Fast)
                                                      \div (scale
                                                        (\negate (e \sub round.quantum a d e))
                                                        \mul
                                                        d)%nat_fast)%nat0_fast
                                                    = false)
                                      \Disjunction (round.quotient up a d
                                        (e \sub round.quantum a d e)
                                                    = (\increment
                                                      (((scale (e \sub round.quantum a d e)
                                                          \mul a)%nat_fast \into \Nat0.Fast)
                                                      \div (scale
                                                        (\negate (e \sub round.quantum a d e))
                                                        \mul
                                                        d)%nat_fast))%nat0_fast
                                                    \Conjunction up
                                                                  (((scale
                                                                      (e \sub round.quantum a d e)
                                                                      \mul a)%nat_fast
                                                                      \into \Nat0.Fast)
                                                                    \div (scale
                                                                      (\negate
                                                                        (e
                                                                          \sub round.quantum a d e))
                                                                      \mul
                                                                      d)%nat_fast)%nat0_fast
                                                                  = true))
                                      \Conjunction (Rational.abs w
                                                    = value 0%bit
                                                        (((scale (e \sub round.quantum a d e)
                                                            \mul a)%nat_fast \into \Nat0.Fast)
                                                          \div (scale
                                                            (\negate (e \sub round.quantum a d e))
                                                            \mul
                                                            d)%nat_fast)%nat0_fast
                                                        Nat.Fast.Unity (round.quantum a d e)
                                                    \Disjunction Rational.abs w
                                                                  = value 0%bit
                                                                      (\increment
                                                                        (((scale
                                                                            (e
                                                                              \sub round.quantum a d
                                                                                e)
                                                                            \mul
                                                                        a)%nat_fast \into \Nat0.Fast)
                                                                        \div (scale
                                                                          (\negate
                                                                            (e
                                                                              \sub round.quantum a d
                                                                                e))
                                                                          \mul
                                                                          d)%nat_fast))%nat0_fast
                                                                      Nat.Fast.Unity
                                                                        (round.quantum a d e)))).
Proof.
  intros up s a d e z r w hr hw.
  let proof rv := rounding.result &up &s &a &d &e &r &hr.
  match (rounding.finiteness &z &w &hw) with | sz f1 end.
  match &f1 with | mz f2 end.
  match &f2 with | ez f3 end.
  match &f3 with | wv f4 end.
  match &f4 with | narrow f5 end.
  match &f5 with | bottom kind end.
  leibniz
    -> &rv,
    -> &wv
    in |- *.
  match (rounding.range &a &d &e) with | _ lower end.
  leibniz
    (symm
      (Nat0.Fast.Law.conversion.from.nat.fast.multiplication
        (scale (&e \sub round.quantum &a &d &e)) &a))
    in &lower.
  unfold round.quotient in |- *.
  lemma qk
    : value &s (a \into \Nat0.Fast) &d &e
      = value &s
          ((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
          (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
          (round.quantum &a &d &e).
  {
    let proof t
      := distance.rescaling &s (a \into \Nat0.Fast) &d (&e \sub round.quantum &a &d &e)
        (round.quantum &a &d &e).
    leibniz (signed_addition_inversion_subtraction &e (round.quantum &a &d &e)) in &t.
    leibniz
      <- (Nat0.Fast.Law.conversion.from.nat.fast.computation
        (scale (&e \sub round.quantum &a &d &e))),
      <- (Nat0.Fast.Law.conversion.from.nat.fast.multiplication
        (scale (&e \sub round.quantum &a &d &e)) &a)
      in &t.
    ipso &t.
  }
  leibniz &qk in |- *.
  match
    (division_specification
      ((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
      (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
    with | whole small end.
  match &small with | r' hr' end.
  let proof ch
    := rounding.choice &up
      (scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast
      (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
      &r' &hr'.
  lemma choice'
    : (round.division &up
          (scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast
          (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
        = (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
          \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
      \Conjunction ((((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
                      \modulo (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
                    <= (&r' \into \Nat0.Fast))%nat0_fast)
      \Disjunction (round.division &up
                      (scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast
                      (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
                    = (\increment
                      (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
                        \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast))
                    \Conjunction ((&r' \into \Nat0.Fast)
                                  <= (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast
                                      \into \Nat0.Fast)
                                    \modulo (scale (\negate (&e \sub round.quantum &a &d &e))
                                      \mul &d)%nat_fast))%nat0_fast).
  {
    match &ch with | lo | hi end.
    - match &lo with | l1 l2 end.
      match &l2 with | l3 _ end.
      ipso ((&l1 \conj &l3) \disj _).
    - match &hi with | h1 h2 end.
      match &h2 with | h3 _ end.
      ipso (_ \disj (&h1 \conj &h3)).
  }
  lemma normal
    : \forsome (g : Bin.Signed) (t : \Nat.Fast) (v : \Nat0.Fast),
        value &s
            ((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
            (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
            (round.quantum &a &d &e)
          = value &s
              ((&t \into \Nat0.Fast)
                \mul ((((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast
                        \into \Nat0.Fast)
                      \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
                    \mul ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
                      \into \Nat0.Fast)
                  \add (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast
                        \into \Nat0.Fast)
                      \modulo (scale (\negate (&e \sub round.quantum &a &d &e))
                        \mul &d)%nat_fast)))
              (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast &g
        \Conjunction value &s
                        (round.division &up
                          (scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast
                          (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
                        Nat.Fast.Unity (round.quantum &a &d &e)
                      = value &s
                          ((&t \into \Nat0.Fast)
                            \mul (round.division &up
                              (scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast
                              (scale (\negate (&e \sub round.quantum &a &d &e))
                                \mul &d)%nat_fast)
                            \mul ((scale (\negate (&e \sub round.quantum &a &d &e))
                                \mul &d)%nat_fast
                              \into \Nat0.Fast))
                          (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast &g
        \Conjunction value &sz &mz Nat.Fast.Unity &ez
          = value &sz
              (&v
                \mul ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
                  \into \Nat0.Fast))
              (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast &g
        \Conjunction ((&v
                        <= (&t \into \Nat0.Fast)
                          \mul (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast
                              \into \Nat0.Fast)
                            \div (scale (\negate (&e \sub round.quantum &a &d &e))
                              \mul &d)%nat_fast))%nat0_fast
                      \Disjunction ((&t \into \Nat0.Fast)
                                      \mul (\increment
                                        (((scale (&e \sub round.quantum &a &d &e)
                                            \mul &a)%nat_fast \into \Nat0.Fast)
                                          \div (scale (\negate (&e \sub round.quantum &a &d &e))
                                            \mul &d)%nat_fast))
                                    <= &v)%nat0_fast)
        \Conjunction value 0%bit
                        (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast
                            \into \Nat0.Fast)
                          \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
                        Nat.Fast.Unity (round.quantum &a &d &e)
                      = value 0%bit
                          ((&t \into \Nat0.Fast)
                            \mul (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast
                                \into \Nat0.Fast)
                              \div (scale (\negate (&e \sub round.quantum &a &d &e))
                                \mul &d)%nat_fast))
                          Nat.Fast.Unity &g
        \Conjunction value 0%bit
                        (\increment
                          (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast
                              \into \Nat0.Fast)
                            \div (scale (\negate (&e \sub round.quantum &a &d &e))
                              \mul &d)%nat_fast))
                        Nat.Fast.Unity (round.quantum &a &d &e)
                      = value 0%bit
                          ((&t \into \Nat0.Fast)
                            \mul (\increment
                              (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast
                                  \into \Nat0.Fast)
                                \div (scale (\negate (&e \sub round.quantum &a &d &e))
                                  \mul &d)%nat_fast)))
                          Nat.Fast.Unity &g.
  {
    match (Ordered.trichotomy &ez (round.quantum &a &d &e))
      : Disjunction with | introduction_left before | introduction_right rest end.
    - let proof gap0
        := modus aequans (signed_order_subtraction_positivity &ez (round.quantum &a &d &e)),
          &before.
      match ((round.quantum &a &d &e \sub &ez)) with | j | | j end |- c.
      + ex
          (signed_order_strict_irreflexivity _
            (Bin.Signed.Law.order.strict.transitivity &gap0 (signed_order_sign_negativity &j)))
          quodlibet.
      + ex (signed_order_strict_irreflexivity _ &gap0) quodlibet.
      + lemma move
          : \forall (s' : Bit) (n : \Nat0.Fast) (u : \Nat.Fast),
              value s' n u (round.quantum &a &d &e)
              = value s' (((10 \pow &j)%nat_fast \into \Nat0.Fast) \mul n)%nat0_fast
                  (Nat.Fast.Unity \mul u) &ez.
        {
          intros s' n u.
          let proof t := distance.rescaling &s' &n &u (round.quantum &a &d &e \sub &ez) &ez.
          leibniz
            -> (signed_addition_inversion_subtraction (round.quantum &a &d &e) &ez),
            -> &c
            in &t.
          ipso &t.
        }
        exists &ez, (10 \pow &j)%nat_fast, &mz.
        lemma qb
          : (((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
            <= ((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
              \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)%nat0_fast.
        {
          let proof past := Closure.Reflexive.Law.left.absorption &bottom &before.
          match &lower with | least | wide end.
          - leibniz &least in &past.
            ex (signed_order_strict_irreflexivity _ &past) quodlibet.
          - ipso (modus aequans (division_characterization _ _ _), &wide).
        }
        lemma powered
          : (10%nat0_fast <= ((10 \pow &j)%nat_fast \into \Nat0.Fast))%nat0_fast.
        {
          match (nat_fast_exponentiation_order_extensivity 10%nat_fast &j) with | level | rise end.
          - leibniz (symm &level) in |- *.
            ipso (Closure.Reflexive.Law.reflexivity _).
          - match &rise with | witness reached end.
            lemma risen
              : (10%nat0_fast
                < ((10 \pow &j)%nat_fast \into \Nat0.Fast))%nat0_fast.
            {
              unfold Nat0.Fast.LessThan in |- *.
              exists &witness.
              ipso (congru (\into \Nat0.Fast), &reached).
            }
            ipso (Closure.Reflexive.Law.inclusion _ _ &risen).
        }
        let proof two
          := multiplication_left_order_monotonicity
            ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast) _ _ &powered.
        leibniz?
          (Nat0.Fast.Law.multiplication.commutativity
            ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
            10%nat0_fast),
          rounding.binade,
          (Nat0.Fast.Law.multiplication.commutativity
            ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
            ((10 \pow &j)%nat_fast \into \Nat0.Fast))
          in &two.
        let proof three
          := multiplication_left_order_monotonicity
            ((10 \pow &j)%nat_fast \into \Nat0.Fast) _ _ &qb.
        let proof chain := Closure.Reflexive.Law.transitivity _ _ _ &two &three.
        divide et impera.
        * leibniz &whole in |- *.
          ipso
            (&move &s
              ((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
              (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast).
        * divide et impera.
          --  leibniz
                (&move &s
                  (round.division &up
                    (scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast
                    (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
                  Nat.Fast.Unity)
                in |- *.
              ipso
                (distance.expansion
                  &s
                  (((10 \pow &j)%nat_fast \into \Nat0.Fast)
                    \mul (round.division &up
                      (scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast
                      (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast))%nat0_fast
                  Nat.Fast.Unity &ez
                  (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast).
          --  divide et impera.
              ++  ipso
                    (distance.expansion &sz &mz Nat.Fast.Unity &ez
                      (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast).
              ++  divide et impera.
                  **  ipso ((Closure.Reflexive.Law.inclusion _ _
                      (Closure.Reflexive.Law.right.absorption &narrow &chain)) \disj _).
                  **  divide et impera.
                      --- ipso
                            (&move 0%bit
                              (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast
                                  \into \Nat0.Fast)
                                \div (scale (\negate (&e \sub round.quantum &a &d &e))
                                  \mul &d)%nat_fast)
                              Nat.Fast.Unity).
                      --- ipso
                            (&move 0%bit
                              (\increment
                                (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast
                                    \into \Nat0.Fast)
                                  \div (scale (\negate (&e \sub round.quantum &a &d &e))
                                    \mul &d)%nat_fast))
                              Nat.Fast.Unity).
    - lemma kle : (round.quantum &a &d &e <= &ez)%b.
      {
        match &rest with | same | after end.
        - leibniz &same in |- *.
          ipso (Closure.Reflexive.Law.reflexivity _).
        - ipso (Closure.Reflexive.Law.inclusion _ _ &after).
      }
      let proof nn := modus aequans (signed_order_subtraction_nonnegativity _ _), &kle.
      exists
        (round.quantum &a &d &e), Nat.Fast.Unity,
        (((scale (&ez \sub round.quantum &a &d &e)) \into \Nat0.Fast) \mul &mz)%nat0_fast.
      leibniz (Nat0.Fast.Law.conversion.from.nat.fast.computation Nat.Fast.Unity) in |- *.
      match
        (Nat0.Fast.Law.multiplication.identity
          ((((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
              \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
            \mul ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
              \into \Nat0.Fast)
            \add (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
              \modulo (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)))
        with | one_q _ end.
      match
        (Nat0.Fast.Law.multiplication.identity
          (round.division &up
            (scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast
            (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast))
        with | one_m _ end.
      match
        (Nat0.Fast.Law.multiplication.identity
          (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
            \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast))
        with | one_low _ end.
      match
        (Nat0.Fast.Law.multiplication.identity
          (\increment
            (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
              \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)))
        with | one_high _ end.
      divide et impera.
      + leibniz
          -> &one_q,
          -> &whole
          in |- *.
        quod idem est.
      + divide et impera.
        * leibniz &one_m in |- *.
          ipso
            (distance.expansion &s
              (round.division &up
                (scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast
                (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
              Nat.Fast.Unity (round.quantum &a &d &e)
              (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast).
        * divide et impera.
          --  let proof t
                := distance.rescaling &sz &mz Nat.Fast.Unity
                  (&ez \sub round.quantum &a &d &e) (round.quantum &a &d &e).
              leibniz
                -> (signed_addition_inversion_subtraction &ez (round.quantum &a &d &e)),
                -> (scaling.negation _ &nn)
                in &t.
              leibniz &t in |- *.
              leibniz
                (symm
                  (Nat0.Fast.Law.conversion.from.nat.fast.computation
                    (scale (&ez \sub round.quantum &a &d &e))))
                in |- *.
              ipso
                (distance.expansion
                  &sz (((scale (&ez \sub round.quantum &a &d &e)) \into \Nat0.Fast) \mul &mz)%nat0_fast
                  Nat.Fast.Unity (round.quantum &a &d &e)
                  (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast).
          --  divide et impera.
              ++  leibniz
                    -> &one_low,
                    -> &one_high
                    in |- *.
                  match
                    (Ordered.trichotomy
                      (((scale (&ez \sub round.quantum &a &d &e)) \into \Nat0.Fast) \mul &mz)%nat0_fast
                      (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
                        \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast))
                    with | less | rest' end.
                  **  ipso ((Closure.Reflexive.Law.inclusion _ _ &less) \disj _).
                  **  match &rest' with | same | more end.
                      --- leibniz &same in |- *.
                          ipso ((Closure.Reflexive.Law.reflexivity _) \disj _).
                      --- let proof s1 := order_succession _ _ &more.
                          leibniz
                            (symm
                              (incrementation_specification
                                (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast
                                    \into \Nat0.Fast)
                                  \div (scale (\negate (&e \sub round.quantum &a &d &e))
                                    \mul &d)%nat_fast)))
                            in &s1.
                          disj _, &s1.
              ++  divide et impera.
                  **  leibniz &one_low in |- *.
                      quod idem est.
                  **  leibniz &one_high in |- *.
                      quod idem est.
  }
  match &normal with | g n1 end.
  match &n1 with | t n2 end.
  match &n2 with | v n3 end.
  match &n3 with | eqq n4 end.
  match &n4 with | eqr n5 end.
  match &n5 with | eqw n6 end.
  match &n6 with | gap n7 end.
  match &n7 with | eqlow eqhigh end.
  leibniz
    -> &eqq,
    -> &eqr,
    -> &eqw
    in |- *.
  match
    (closeness.specification &s &sz
      (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast &g &t
      (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
        \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
      (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
        \modulo (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
      &r'
      (round.division &up
        (scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast
        (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
      &v &hr' &choice' &gap)
    with | near same end.
  divide et impera.
  - ipso &near.
  - intro h.
    match (&same &h) with | one | rest end.
    + match &one with | ss vv end.
      leibniz
        -> &ss,
        -> &vv
        in |- *.
      ipso ((refl _) \disj _).
    + match &rest with | both | tie end.
      * match &both with | vz mz' end.
        leibniz
          -> &vz,
          -> &mz'
          in |- *.
        ipso
          ((trans
              (value.zero &sz (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast &g),
              (symm
                (value.zero &s
                  (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast &g)))
            \disj _).
      * match &tie with | rt vq end.
        lemma av
          : Rational.abs
              (value &sz
                (&v
                  \mul ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
                    \into \Nat0.Fast))
                (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast &g)
            = value 0%bit &v Nat.Fast.Unity &g.
        {
          leibniz
            (distance.magnitude &sz
              (&v
                \mul ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
                  \into \Nat0.Fast))
              (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast &g)
            in |- *.
          ipso
            (symm
              (distance.expansion 0%bit &v Nat.Fast.Unity &g
                (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)).
        }
        lemma decided
          : (round.division &up
                (scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast
                (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
              = (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
                \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
            \Conjunction &up
                          ((((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast
                              \into \Nat0.Fast)
                            \div (scale (\negate (&e \sub round.quantum &a &d &e))
                              \mul &d)%nat_fast))
                          = false)
            \Disjunction (round.division &up
                            (scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast
                            (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
                          = (\increment
                            (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast
                                \into \Nat0.Fast)
                              \div (scale (\negate (&e \sub round.quantum &a &d &e))
                                \mul &d)%nat_fast))
                          \Conjunction &up
                                        ((((scale (&e \sub round.quantum &a &d &e)
                                              \mul &a)%nat_fast
                                            \into \Nat0.Fast)
                                          \div (scale (\negate (&e \sub round.quantum &a &d &e))
                                            \mul &d)%nat_fast))
                                        = true).
        {
          match &ch with | lo | hi end.
          - match &lo with | l1 l2 end.
            match &l2 with | _ l3 end.
            ipso ((&l1 \conj (&l3 &rt)) \disj _).
          - match &hi with | h1 h2 end.
            match &h2 with | _ h3 end.
            ipso (_ \disj (&h1 \conj (&h3 &rt))).
        }
        lemma which
          : Rational.abs
              (value &sz
                (&v
                  \mul ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
                    \into \Nat0.Fast))
                (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast &g)
              = value 0%bit
                  (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
                    \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
                  Nat.Fast.Unity (round.quantum &a &d &e)
            \Disjunction Rational.abs
                          (value &sz
                            (&v
                              \mul ((scale (\negate (&e \sub round.quantum &a &d &e))
                                  \mul &d)%nat_fast
                                \into \Nat0.Fast))
                            (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
                            &g)
                          = value 0%bit
                              (\increment
                                (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast
                                    \into \Nat0.Fast)
                                  \div (scale (\negate (&e \sub round.quantum &a &d &e))
                                    \mul &d)%nat_fast))
                              Nat.Fast.Unity (round.quantum &a &d &e).
        {
          leibniz &av in |- *.
          match &vq with | lq | hq end.
          - leibniz?
              &lq,
              &eqlow
              in |- *.
            ipso ((refl _) \disj _).
          - leibniz?
              &hq,
              &eqhigh
              in |- *.
            ipso (_ \disj (refl _)).
        }
        ipso (_ \disj (&decided \conj &which)).
Qed.

(* An exact zero rounds to [+0] whatever its sign. *)
(* IEEE754.Model.Law.rounding.zero *)
Theorem zero
  : \forall (m : Rounding) (s : Bit) (d : \Nat.Fast) (e : Bin.Signed),
      round m s 0%nat0_fast d e = zero.positive.
Proof.
  intros m s d e.
  match &m with | | end; quod idem est.
Qed.

(* A value that is not zero keeps its sign, also when it rounds to zero or
 * overflows.
 *)
(* IEEE754.Model.Law.rounding.sign *)
Theorem sign
  : \forall (m : Rounding) (s : Bit) (a : \Nat.Fast) (d : \Nat.Fast) (e : Bin.Signed),
      test.sign.minus (round m s (a \into \Nat0.Fast) d e) = Bit.convert.into.bool s.
Proof.
  intros m s a d e.
  match &m with | | end; ipso (rounding.signing _ &s &a &d &e).
Qed.

(* A value that a finite number already has is returned unchanged, the sign
 * of zero aside.
 *)
(* IEEE754.Model.Law.rounding.representability *)
Theorem representability
  : \forall (m : Rounding) (s : Bit) (n : \Nat0.Fast) (d : \Nat.Fast) (e : Bin.Signed) (x : T),
      (x \into Option \Rational) = Some (value s n d e)
      -> ((round m s n d e) \into Option \Rational) = Some (value s n d e).
Proof.
  intros m s n d e x v.
  match &n with | | a end.
  - leibniz
      -> (rounding.zero &m &s &d &e),
      -> (value.zero &s &d &e)
      in |- *.
    ipso (narrowing.rational.zero zero.positive 0%bit (conversion.representation.retraction _)).
  - match &m with | | end.
    + ipso (rounding.exactness _ &s &a &d &e &x &v).
    + ipso (rounding.exactness _ &s &a &d &e &x &v).
Qed.

(* A value at or past [(2^(p \add 1) \sub 1) \mul 2^(emax \sub p)], which is
 * [2^emax \mul (2 \sub 2^-p)], rounds to the infinity of its sign.
 *)
(* IEEE754.Model.Law.rounding.overflow *)
Theorem overflow
  : \forall (m : Rounding) (s : Bit) (n : \Nat0.Fast) (d : \Nat.Fast) (e : Bin.Signed),
      (value 0%bit
        (Nat0.Fast.sub.saturating
          (((10 \pow F.precision) :: 0)%nat_fast \into \Nat0.Fast) 1%nat0_fast)
        Nat.Fast.Unity (F.exponent.maximum \sub (F.precision \into Bin.Signed))
      <= value 0%bit n d e)%q
      -> round m s n d e = ((Representation.Infinity s) \into T).
Proof.
  intros m s n d e t.
  match &n with | | a end.
  - leibniz (value.zero 0%bit &d &e) in &t.
    match rounding.threshold with | _ wide end.
    match
      (Nat0.Fast.sub.saturating
        (((10 \pow F.precision) :: 0)%nat_fast \into \Nat0.Fast) 1%nat0_fast)
      with | | r end |- c.
    + ex
        (order_strict_irreflexivity _
          (Closure.Reflexive.Law.right.absorption
            (positive_order_positivity (10 \pow F.precision)%nat_fast) &wide))
        quodlibet.
    + let proof p
      := value.positivity &r Nat.Fast.Unity (F.exponent.maximum \sub (F.precision \into Bin.Signed)).
      ex
        (Ordered.irreflexivity _
          (Closure.Reflexive.Law.right.absorption &p &t))
        quodlibet.
  - match &m with | | end.
    + ipso
        (congru (\into T),
          (rounding.saturation _ rounding.oddness &s &a &d &e &t)).
    + ipso
        (congru (\into T),
          (rounding.saturation
            (\fun (_ : \Nat0.Fast) . true)
            (\fun (q : \Nat0.Fast)
                (_ : (\increment q) = ((10 \pow F.precision)%nat_fast \into \Nat0.Fast)) .
              refl true)
            &s &a &d &e &t)).
Qed.

(* IEEE754.Model.Law.rounding.null *)
#[local]
Lemma null
  : \forall (m : Rounding) (s : Bit) (d : \Nat.Fast) (e : Bin.Signed) (r : \Rational),
      ((round m s 0%nat0_fast d e) \into Option \Rational) = Some r -> r = Rational.Zero.
Proof.
  intros m s d e r v.
  leibniz
    -> (rounding.zero &m &s &d &e),
    -> (narrowing.rational.zero zero.positive 0%bit (conversion.representation.retraction _))
    in &v.
  ipso (symm (Option.Law.some.injectivity &v)).
Qed.

(* IEEE754.Model.Law.rounding.encoded *)
#[local]
Lemma encoded
  : \forall (r : Representation) (s : Bit) (m : \Nat0.Fast) (e : Bin.Signed)
      (a : Assert
        (Representation.test.bounds.normal m e \or Representation.test.bounds.subnormal m e)),
      ((r \into T) \into Representation) = Representation.Finite s m e a
      -> r = Representation.Finite s m e a.
Proof.
  intros r s m e a h.
  leibniz (conversion.representation.retraction &r) in &h.
  ipso &h.
Qed.

(* The significand of a finite result is the rounded quotient, or [2^(p \sub 1)]
 * when that carried.
 *)
(* IEEE754.Model.Law.rounding.significand *)
#[local]
Lemma significand
  : \forall (s : Bit) (m0 : \Nat0.Fast) (k : Bin.Signed) (s' : Bit) (m : \Nat0.Fast)
    (e' : Bin.Signed)
      (a : Assert
        (Representation.test.bounds.normal m e' \or Representation.test.bounds.subnormal m e')),
      round.representation s m0 k = Representation.Finite s' m e' a
      -> m = m0 \Disjunction m = ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast).
Proof.
  intros s m0 k s' m e' a h.
  lemma pick
    : \forall (r : Representation),
        r = Representation.Finite &s' &m &e' &a
        -> match r with
           | Representation.Finite _ m1 _ _ => &m = m1
           | _                              => \Falsum
           end.
  {
    intros r e.
    leibniz &e in |- *.
    quod idem est.
  }
  lemma guarded
    : \forall (m1 : \Nat0.Fast) (k1 : Bin.Signed),
        Option.unwrap.or (Representation.Infinity &s)
          (Assert.guard
            (Representation.test.bounds.normal m1 k1 \or Representation.test.bounds.subnormal m1 k1)
            (Representation.Finite &s m1 k1))
        = Representation.Finite &s' &m &e' &a
        -> &m = m1.
  {
    intros m1 k1 g.
    match
      (guarding (Representation.Infinity &s)
        (Representation.test.bounds.normal &m1 &k1 \or Representation.test.bounds.subnormal &m1 &k1)
        (Representation.Finite &s &m1 &k1))
      with | i | f end.
    - leibniz &i in &g.
      ex &g quodlibet.
    - match &f with | p q end.
      leibniz &q in &g.
      ipso (&pick _ &g).
  }
  match (&m0 \precedes ((10 \pow F.precision)%nat_fast \into \Nat0.Fast))
    with | | end |- lt.
  - lemma unfolded
      : round.representation &s &m0 &k
        = match &m0 with
          | Nat0.Fast.Zero       => Representation.Zero &s
          | Nat0.Fast.Positive _ =>
              match
                (&k
                  \precedes_or_equal_to (F.exponent.maximum
                    \sub (F.width.significand.trailing \into Bin.Signed)))
              with
              | true  =>
                  Option.unwrap.or (Representation.Infinity &s)
                    (Assert.guard
                      (Representation.test.bounds.normal &m0 &k
                        \or Representation.test.bounds.subnormal &m0
                        &k)
                      (Representation.Finite &s &m0 &k))
              | false => Representation.Infinity &s
              end
          end.
    {
      unfold round.representation in |- *.
      leibniz &lt in |- *.
      quod idem est.
    }
    leibniz &unfolded in &h.
    match &m0 with | | mm end.
    + ex &h quodlibet.
    + match
        (&k
          \precedes_or_equal_to (F.exponent.maximum
            \sub (F.width.significand.trailing \into Bin.Signed)))
        with | | end |- c.
      * ipso ((&guarded _ _ &h) \disj _).
      * ex &h quodlibet.
  - lemma unfolded
      : round.representation &s &m0 &k
        = match
            ((&k \add 1)%b
              \precedes_or_equal_to (F.exponent.maximum
                \sub (F.width.significand.trailing \into Bin.Signed)))
          with
          | true  =>
              Option.unwrap.or (Representation.Infinity &s)
                (Assert.guard
                  (Representation.test.bounds.normal
                    ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
                    (&k \add 1)%b
                    \or Representation.test.bounds.subnormal
                      ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
                      (&k \add 1)%b)
                  (Representation.Finite
                    &s ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
                    (&k \add 1)%b))
          | false => Representation.Infinity &s
          end.
    {
      unfold round.representation in |- *.
      leibniz &lt in |- *.
      quod idem est.
    }
    leibniz &unfolded in &h.
    match
      ((&k \add 1)%b
        \precedes_or_equal_to (F.exponent.maximum \sub (F.width.significand.trailing \into Bin.Signed)))
      with | | end |- c.
    + ipso (_ \disj (&guarded _ _ &h)).
    + ex &h quodlibet.
Qed.

(* Every power [2^b] is even. *)
(* IEEE754.Model.Law.rounding.evenness *)
#[local]
Lemma evenness
  : \forall (b : \Nat.Fast),
      \forsome (h : \Nat0.Fast),
        ((10 \pow b)%nat_fast \into \Nat0.Fast) = (10%nat0_fast \mul h)%nat0_fast.
Proof.
  intro b.
  match &b with | | c by IH | c by IH end by Nat.Fast.induction.
  - exists 1%nat0_fast.
    quod idem est.
  - match &IH with | h0 e0 end.
    exists (&h0 \mul ((10 \pow &c)%nat_fast \into \Nat0.Fast))%nat0_fast.
    lemma square
      : ((10 \pow (&c :: 0))%nat_fast \into \Nat0.Fast)
        = (((10 \pow &c)%nat_fast \into \Nat0.Fast)
          \mul ((10 \pow &c)%nat_fast \into \Nat0.Fast))%nat0_fast.
    {
      quod idem est.
    }
    leibniz
      -> &square,
      -> &e0
      in |- *.
    ipso
      (Nat0.Fast.Law.multiplication.associativity
        10%nat0_fast &h0 (10%nat0_fast \mul &h0)%nat0_fast).
  - exists (((10 \pow &c \mul 10 \pow &c)%nat_fast \into \Nat0.Fast)).
    quod idem est.
Qed.

(* The rule of [ties.even] leaves an even integer, zero aside. *)
(* IEEE754.Model.Law.rounding.balance *)
#[local]
Lemma balance
  : \forall (q : \Nat0.Fast) (m : \Nat0.Fast),
      (m = q
        \Conjunction (\fun (q : \Nat0.Fast) .
                        match q with
                        | Nat0.Fast.Zero                             => false
                        | 1%nat0_fast          => true
                        | Nat0.Fast.Positive (Nat.Fast.AppendZero _) => false
                        | Nat0.Fast.Positive (Nat.Fast.AppendOne _)  => true
                        end) q
                      = false)
      \Disjunction (m = (\increment q)
                    \Conjunction (\fun (q : \Nat0.Fast) .
                                    match q with
                                    | Nat0.Fast.Zero                             => false
                                    | 1%nat0_fast          => true
                                    | Nat0.Fast.Positive (Nat.Fast.AppendZero _) => false
                                    | Nat0.Fast.Positive (Nat.Fast.AppendOne _)  => true
                                    end) q
                                  = true)
      -> (0 < m)%nat0_fast
      -> \forsome (h : \Nat0.Fast), m = (10%nat0_fast \mul h)%nat0_fast.
Proof.
  intros q m c p.
  match &q with | | t end.
  - match &c with | lo | hi end.
    + match &lo with | mq _ end.
      leibniz &mq in &p.
      ex (order_strict_irreflexivity _ &p) quodlibet.
    + match &hi with | _ f end.
      ex &f quodlibet.
  - match &t with | | u | u end.
    + match &c with | lo | hi end.
      * match &lo with | _ f end.
        ex &f quodlibet.
      * match &hi with | mq _ end.
        exists 1%nat0_fast.
        leibniz &mq in |- *.
        quod idem est.
    + match &c with | lo | hi end.
      * match &lo with | mq _ end.
        exists ((&u \into \Nat0.Fast)).
        leibniz &mq in |- *.
        quod idem est.
      * match &hi with | _ f end.
        ex &f quodlibet.
    + match &c with | lo | hi end.
      * match &lo with | _ f end.
        ex &f quodlibet.
      * match &hi with | mq _ end.
        exists (((\increment &u) \into \Nat0.Fast)).
        leibniz &mq in |- *.
        quod idem est.
Qed.

(* The result, when finite, is a finite value nearest to the exact value. *)
(* IEEE754.Model.Law.rounding.nearest *)
Theorem nearest
  : \forall (m : Rounding) (s : Bit) (n : \Nat0.Fast) (d : \Nat.Fast) (e : Bin.Signed) (z : T)
      (r : \Rational) (w : \Rational),
      ((round m s n d e) \into Option \Rational) = Some r
      -> (z \into Option \Rational) = Some w
      -> (Rational.abs (value s n d e \sub r) <= Rational.abs (value s n d e \sub w))%q.
Proof.
  intros m s n d e z r w hr hw.
  match &n with | | a end.
  - leibniz
      -> (rounding.null &m &s &d &e &r &hr),
      -> (value.zero &s &d &e),
      -> (Rational.Law.subtraction.specification Rational.Zero Rational.Zero),
      -> (Rational.Law.addition.right.inverse Rational.Zero),
      -> (Rational.Law.magnitude.identity Rational.Zero (Closure.Reflexive.Law.reflexivity _)),
      -> (Rational.Law.subtraction.specification Rational.Zero &w),
      -> (Rational.Law.addition.left.identity (\negate &w)),
      -> (Rational.Law.negation.magnitude &w)
      in |- *.
    ipso (Rational.Law.magnitude.nonnegativity &w).
  - match &m with | | end.
    + match (rounding.proximity _ &s &a &d &e &z &r &w &hr &hw) with | near _ end.
      ipso &near.
    + match (rounding.proximity _ &s &a &d &e &z &r &w &hr &hw) with | near _ end.
      ipso &near.
Qed.

(* In the normal range the result of any tie rule is within [|q| * 2^-p] of
 * the exact value [q].
 *)
(* IEEE754.Model.Law.rounding.bound *)
#[local]
Lemma bound
  : \forall (up : \Nat0.Fast -> \Bool) (s : Bit) (a : \Nat.Fast) (d : \Nat.Fast) (e : Bin.Signed)
      (r : \Rational),
      (value 0%bit 1%nat0_fast Nat.Fast.Unity F.exponent.minimum <= Rational.abs (value s (a \into \Nat0.Fast) d e))%q
      -> (((round.nearest up s (a \into \Nat0.Fast) d e) \into T) \into Option \Rational) = Some r
      -> (Rational.abs (r \sub value s (a \into \Nat0.Fast) d e)
          <= Rational.abs (value s (a \into \Nat0.Fast) d e)
            \mul value 0%bit 1%nat0_fast Nat.Fast.Unity (\negate (F.precision \into Bin.Signed)))%q.
Proof.
  intros up s a d e r hn hr.
  let proof rv := rounding.result &up &s &a &d &e &r &hr.
  leibniz &rv in |- *.
  leibniz (distance.magnitude &s (a \into \Nat0.Fast) &d &e) in &hn |- *.
  leibniz (distance.contraction (a \into \Nat0.Fast) &d &e F.precision) in |- *.
  match (rounding.range &a &d &e) with | _ lower end.
  leibniz
    (symm
      (Nat0.Fast.Law.conversion.from.nat.fast.multiplication
        (scale (&e \sub round.quantum &a &d &e)) &a))
    in &lower.
  unfold round.quotient in |- *.
  lemma qk
    : \forall (s' : Bit),
        value s' (a \into \Nat0.Fast) &d &e
        = value s' ((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
            (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
            (round.quantum &a &d &e).
  {
    intro s'.
    let proof t
      := distance.rescaling &s' (a \into \Nat0.Fast) &d (&e \sub round.quantum &a &d &e)
        (round.quantum &a &d &e).
    leibniz (signed_addition_inversion_subtraction &e (round.quantum &a &d &e)) in &t.
    leibniz
      <- (Nat0.Fast.Law.conversion.from.nat.fast.computation
        (scale (&e \sub round.quantum &a &d &e))),
      <- (Nat0.Fast.Law.conversion.from.nat.fast.multiplication
        (scale (&e \sub round.quantum &a &d &e)) &a)
      in &t.
    ipso &t.
  }
  lemma tk
    : value 0%bit (a \into \Nat0.Fast) (&d \mul 10 \pow F.precision)%nat_fast &e
      = value 0%bit ((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
          (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d \mul 10 \pow F.precision)%nat_fast
          (round.quantum &a &d &e).
  {
    let proof t
      := distance.rescaling 0%bit (a \into \Nat0.Fast) (&d \mul 10 \pow F.precision)%nat_fast
        (&e \sub round.quantum &a &d &e) (round.quantum &a &d &e).
    leibniz?
      (signed_addition_inversion_subtraction &e (round.quantum &a &d &e)),
      (Nat.Fast.Law.multiplication.associativity
        (scale (\negate (&e \sub round.quantum &a &d &e))) &d (10 \pow F.precision)%nat_fast),
      (Nat0.Fast.Law.conversion.from.nat.fast.computation
        (scale (&e \sub round.quantum &a &d &e))),
      (Nat0.Fast.Law.conversion.from.nat.fast.multiplication
        (scale (&e \sub round.quantum &a &d &e)) &a)
      in &t.
    ipso &t.
  }
  leibniz
    -> (&qk &s),
    -> &tk
    in |- *.
  leibniz (&qk 0%bit) in &hn.
  lemma normal
    : (((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
        \mul ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
          \into \Nat0.Fast)
      <= ((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast))%nat0_fast.
  {
    match &lower with | least | wide end.
    - match
        (Ordered.trichotomy
          ((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
          (((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
            \mul ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
              \into \Nat0.Fast))%nat0_fast)
        with | less | rest end.
      + let proof t
          := distance.rescaling 0%bit 1%nat0_fast Nat.Fast.Unity
            (F.width.significand.trailing \into Bin.Signed) (round.quantum &a &d &e).
        leibniz
          -> &least,
          -> (Bin.Signed.Law.addition.commutativity
            (F.width.significand.trailing \into Bin.Signed) (F.exponent.minimum \sub
              (F.width.significand.trailing \into Bin.Signed))),
          -> (signed_addition_inversion_subtraction F.exponent.minimum
            (F.width.significand.trailing \into Bin.Signed))
          in &t.
        leibniz &least in &hn, &less.
        leibniz &t in &hn.
        match
          (Nat0.Fast.Law.multiplication.identity
            ((scale
                (&e \sub (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed)))
              \mul &a)%nat_fast
              \into \Nat0.Fast))
          with | _ xunit end.
        match
          (Nat0.Fast.Law.multiplication.identity
            ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))
          with | _ tunit end.
        match (Nat0.Fast.Law.multiplication.identity 1%nat0_fast) with | _ unit end.
        lemma l
          : (((scale
                (&e \sub (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed)))
              \mul &a)%nat_fast
              \into \Nat0.Fast)
              \mul ((Nat.Fast.Unity \mul Nat.Fast.Unity) \into \Nat0.Fast)
            < (((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast) \mul 1%nat0_fast)
              \mul ((scale
                  (\negate
                    (&e \sub (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed))))
                \mul &d)%nat_fast
                \into \Nat0.Fast))%nat0_fast.
        {
          leibniz
            -> (Nat0.Fast.Law.conversion.from.nat.fast.multiplication Nat.Fast.Unity Nat.Fast.Unity),
            -> (Nat0.Fast.Law.conversion.from.nat.fast.computation Nat.Fast.Unity),
            -> &unit,
            -> &xunit,
            -> &tunit
            in |- *.
          ipso &less.
        }
        let proof l'
          := modus aequans
            (value.order
              ((scale
                  (&e \sub (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed)))
                \mul &a)%nat_fast
                \into \Nat0.Fast)
              (scale
                (\negate
                  (&e \sub (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed))))
                \mul &d)%nat_fast
              (((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast) \mul
                1%nat0_fast)%nat0_fast
              (Nat.Fast.Unity \mul Nat.Fast.Unity)
              (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed))),
            &l.
        ex
          (Ordered.irreflexivity _
            (Closure.Reflexive.Law.left.absorption &hn &l'))
          quodlibet.
      + match &rest with | same | greater end.
        * leibniz &same in |- *.
          ipso (Closure.Reflexive.Law.reflexivity _).
        * ipso (Closure.Reflexive.Law.inclusion _ _ &greater).
    - ipso &wide.
  }
  lemma finish
    : \forall (c : \Nat0.Fast),
        (c \add c
          <= ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
            \into \Nat0.Fast))%nat0_fast
        -> (value 0%bit c (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
              (round.quantum &a &d &e)
          <= value 0%bit
              ((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
              (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d \mul 10 \pow F.precision)%nat_fast
              (round.quantum &a &d &e))%q.
  {
    intros c h.
    leibniz (symm (multiplication_left_doubling &c)) in &h.
    let proof one
      := multiplication_left_order_monotonicity
        ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast) _ _ &h.
    let proof two := Closure.Reflexive.Law.transitivity _ _ _ &one &normal.
    leibniz?
      (Nat0.Fast.Law.multiplication.associativity
        ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
        10%nat0_fast &c),
      (Nat0.Fast.Law.multiplication.commutativity
        ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)
        10%nat0_fast),
      rounding.binade,
      (Nat0.Fast.Law.multiplication.commutativity
        ((10 \pow F.precision)%nat_fast \into \Nat0.Fast) &c)
      in &two.
    let proof three
      := multiplication_left_order_monotonicity
        ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast \into \Nat0.Fast)
        _ _ &two.
    leibniz
      -> (Nat0.Fast.Law.multiplication.commutativity
        ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast \into \Nat0.Fast)
          (&c \mul ((10 \pow F.precision)%nat_fast \into \Nat0.Fast))%nat0_fast),
      -> (Nat0.Fast.Law.multiplication.associativity
        &c ((10 \pow F.precision)%nat_fast \into \Nat0.Fast)
        ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast \into \Nat0.Fast)),
      -> (Nat0.Fast.Law.multiplication.commutativity
        ((10 \pow F.precision)%nat_fast \into \Nat0.Fast)
        ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast \into \Nat0.Fast)),
      -> (Nat0.Fast.Law.multiplication.commutativity
        ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast \into \Nat0.Fast)
        ((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast))
      in &three.
    ipso (distance.comparison _ _ _ _ _ &three).
  }
  match
    (division_specification
      ((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
      (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
    with | whole small end.
  match &small with | r' hr' end.
  lemma ry
    : value &s
        (round.division &up
          (scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast
          (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
        Nat.Fast.Unity (round.quantum &a &d &e)
      = value &s
          (round.division &up
              (scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast
              (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
            \mul ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
              \into \Nat0.Fast))
          (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
          (round.quantum &a &d &e).
  {
    ipso
      (distance.expansion &s
        (round.division &up
          (scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast
          (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
        Nat.Fast.Unity (round.quantum &a &d &e)
        (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast).
  }
  leibniz &ry in |- *.
  match
    (rounding.choice &up
      (scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast
      (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
      &r' &hr')
    with | lo | hi end.
  - match &lo with | md l2 end.
    match &l2 with | rr _ end.
    lemma split
      : ((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
        = (round.division &up
              (scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast
              (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
            \mul ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
              \into \Nat0.Fast)
          \add (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
            \modulo (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)).
    {
      leibniz &md in |- *.
      ipso (symm &whole).
    }
    leibniz
      (distance.backward &s
        ((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
        (round.division &up
            (scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast
            (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
          \mul ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
            \into \Nat0.Fast))
        (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
          \modulo (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
        (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
        (round.quantum &a &d &e) &split)
      in |- *.
    let proof c
      := addition_order_monotonicity
        (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
          \modulo (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
        _ _ &rr.
    leibniz (Nat0.Fast.Law.conversion.from.nat.fast.computation &r') in &c.
    leibniz &hr' in &c.
    ipso (&finish _ &c).
  - match &hi with | mu h2 end.
    match &h2 with | rr _ end.
    lemma split
      : (round.division &up
            (scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast
            (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
          \mul ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
            \into \Nat0.Fast)
        = ((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
          \add (&r' \into \Nat0.Fast)).
    {
      match
        (Nat0.Fast.Law.multiplication.distributivity.over.addition
          ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast \into \Nat0.Fast)
          (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
            \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
          1%nat0_fast)
        with | _ right end.
      match
        (Nat0.Fast.Law.multiplication.identity
          ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast \into \Nat0.Fast))
        with | one _ end.
      let proof w2
        : (((((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
                \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
              \mul ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
                \into \Nat0.Fast)
            \add (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
              \modulo (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast))
            \add (&r' \into \Nat0.Fast)
          = ((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
            \add (&r' \into \Nat0.Fast))
        := congru (\fun (n : \Nat0.Fast) . (n \add (&r' \into \Nat0.Fast))), &whole.
      leibniz
        -> (Nat0.Fast.Law.addition.associativity
          ((((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
              \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
            \mul ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
              \into \Nat0.Fast))
          (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
            \modulo (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)
          (&r' \into \Nat0.Fast)),
        -> (Nat0.Fast.Law.conversion.from.nat.fast.computation &r'),
        -> &hr'
        in &w2.
      leibniz
        -> &mu,
        -> (incrementation_specification
          (((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
            \div (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast)),
        -> &right,
        -> &one
        in |- *.
      ipso &w2.
    }
    leibniz
      (distance.forward &s
        (round.division &up
            (scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast
            (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
          \mul ((scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
            \into \Nat0.Fast))
        ((scale (&e \sub round.quantum &a &d &e) \mul &a)%nat_fast \into \Nat0.Fast)
        (&r' \into \Nat0.Fast)
        (scale (\negate (&e \sub round.quantum &a &d &e)) \mul &d)%nat_fast
        (round.quantum &a &d &e) &split)
      in |- *.
    let proof c
      := addition_order_accumulation _ _ _ _ &rr
        (Closure.Reflexive.Law.reflexivity (&r' \into \Nat0.Fast)).
    leibniz (Nat0.Fast.Law.conversion.from.nat.fast.computation &r') in &c.
    leibniz &hr' in &c.
    ipso (&finish _ &c).
Qed.

(* In the normal range the result is within [|q| * 2^-p] of the exact value
 * [q].
 *)
(* IEEE754.Model.Law.rounding.error *)
Theorem error
  : \forall (m : Rounding) (s : Bit) (n : \Nat0.Fast) (d : \Nat.Fast) (e : Bin.Signed)
    (r : \Rational),
      (value 0%bit 1%nat0_fast Nat.Fast.Unity F.exponent.minimum <= Rational.abs (value s n d e))%q
      -> ((round m s n d e) \into Option \Rational) = Some r
      -> (Rational.abs (r \sub value s n d e)
          <= Rational.abs (value s n d e)
          \mul value 0%bit 1%nat0_fast Nat.Fast.Unity (\negate (F.precision \into Bin.Signed)))%q.
Proof.
  intros m s n d e r hn hr.
  match &n with | | a end.
  - leibniz
      -> (value.zero &s &d &e),
      -> (Rational.Law.magnitude.identity Rational.Zero (Closure.Reflexive.Law.reflexivity _))
      in &hn.
    ex
      (Ordered.irreflexivity _
        (Closure.Reflexive.Law.right.absorption
          (value.positivity Nat.Fast.Unity Nat.Fast.Unity F.exponent.minimum) &hn))
      quodlibet.
  - match &m with | | end.
    + ipso (rounding.bound _ &s &a &d &e &r &hn &hr).
    + ipso (rounding.bound _ &s &a &d &e &r &hn &hr).
Qed.

(* Two fractions of one value round to one integer. *)
(* IEEE754.Model.Law.rounding.proportion *)
#[local]
Lemma proportion
  : \forall (up : \Nat0.Fast -> \Bool) (x1 : \Nat.Fast) (y1 : \Nat.Fast) (x2 : \Nat.Fast)
    (y2 : \Nat.Fast),
      ((x1 \into \Nat0.Fast) \mul (y2 \into \Nat0.Fast)
      = (x2 \into \Nat0.Fast) \mul (y1 \into \Nat0.Fast))
      -> round.division up x1 y1 = round.division up x2 y2.
Proof.
  lemma comparison_right_scaling
    : \forall (a : \Nat0.Fast) (b : \Nat0.Fast) (c : \Nat.Fast),
        ((a \mul ((c \into \Nat0.Fast))) <=>
          (b \mul ((c \into \Nat0.Fast))))
        = (a <=> b).
  {
    intros a b c.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    let proof facto := Nat0.Law.comparison.right.scaling
      (&a \into \Nat0) (&b \into \Nat0)
      (&c \into \Nat).
    ipso facto.
  }
  intros up x1 y1 x2 y2 h.
  match (division_specification (&x1 \into \Nat0.Fast) &y1) with | w1 s1 end.
  match (division_specification (&x2 \into \Nat0.Fast) &y2) with | w2 s2 end.
  let proof d1
    : ((((&x1 \into \Nat0.Fast) \div &y1) \mul (&y1 \into \Nat0.Fast)
      \add ((&x1 \into \Nat0.Fast) \modulo &y1))
        \mul (&y2 \into \Nat0.Fast)
      = (&x1 \into \Nat0.Fast) \mul (&y2 \into \Nat0.Fast))
    := congru (\fun (n : \Nat0.Fast) . (n \mul (&y2 \into \Nat0.Fast))), &w1.
  match
    (Nat0.Fast.Law.multiplication.distributivity.over.addition
      (&y2 \into \Nat0.Fast)
      (((&x1 \into \Nat0.Fast) \div &y1) \mul (&y1 \into \Nat0.Fast))
      ((&x1 \into \Nat0.Fast) \modulo &y1))
    with | _ right1 end.
  leibniz
    -> &right1,
    -> (Nat0.Fast.Law.multiplication.associativity
      ((&x1 \into \Nat0.Fast) \div &y1) (&y1 \into \Nat0.Fast) (&y2 \into \Nat0.Fast))
    in &d1.
  let proof d2
    : ((((&x2 \into \Nat0.Fast) \div &y2) \mul (&y2 \into \Nat0.Fast)
      \add ((&x2 \into \Nat0.Fast) \modulo &y2))
        \mul (&y1 \into \Nat0.Fast)
      = (&x2 \into \Nat0.Fast) \mul (&y1 \into \Nat0.Fast))
    := congru (\fun (n : \Nat0.Fast) . (n \mul (&y1 \into \Nat0.Fast))), &w2.
  match
    (Nat0.Fast.Law.multiplication.distributivity.over.addition
      (&y1 \into \Nat0.Fast)
      (((&x2 \into \Nat0.Fast) \div &y2) \mul (&y2 \into \Nat0.Fast))
      ((&x2 \into \Nat0.Fast) \modulo &y2))
    with | _ right2 end.
  leibniz?
    &right2,
    (Nat0.Fast.Law.multiplication.associativity
      ((&x2 \into \Nat0.Fast) \div &y2) (&y2 \into \Nat0.Fast) (&y1 \into \Nat0.Fast)),
    (Nat0.Fast.Law.multiplication.commutativity (&y2 \into \Nat0.Fast) (&y1 \into \Nat0.Fast)),
    &h
    in &d2.
  let proof b1
    := multiplication_left_order_strict_monotonicity
      (&y2 \into \Nat0.Fast) _ _ (positive_order_positivity &y2) &s1.
  leibniz
    -> (Nat0.Fast.Law.multiplication.commutativity
      (&y2 \into \Nat0.Fast) ((&x1 \into \Nat0.Fast) \modulo &y1)),
    -> (Nat0.Fast.Law.multiplication.commutativity (&y2 \into \Nat0.Fast)
      (&y1 \into \Nat0.Fast))
    in &b1.
  let proof b2
    := multiplication_left_order_strict_monotonicity
      (&y1 \into \Nat0.Fast) _ _ (positive_order_positivity &y1) &s2.
  leibniz
    (Nat0.Fast.Law.multiplication.commutativity
      (&y1 \into \Nat0.Fast) ((&x2 \into \Nat0.Fast) \modulo &y2))
    in &b2.
  match
    (division_uniqueness
      ((&x1 \into \Nat0.Fast) \mul (&y2 \into \Nat0.Fast)) (&y1 \mul &y2)
      ((&x1 \into \Nat0.Fast) \div &y1)
      (((&x1 \into \Nat0.Fast) \modulo &y1) \mul (&y2 \into \Nat0.Fast))
      (&d1 \conj &b1))
    with | q1 r1 end.
  match
    (division_uniqueness
      ((&x1 \into \Nat0.Fast) \mul (&y2 \into \Nat0.Fast)) (&y1 \mul &y2)
      ((&x2 \into \Nat0.Fast) \div &y2)
      (((&x2 \into \Nat0.Fast) \modulo &y2) \mul (&y1 \into \Nat0.Fast))
      (&d2 \conj &b2))
    with | q2 r2 end.
  let proof qe := trans (symm &q1), &q2.
  let proof re := trans (symm &r1), &r2.
  lemma ce
    : (((&x1 \into \Nat0.Fast) \modulo &y1 \add (&x1 \into \Nat0.Fast) \modulo &y1) <=>
        (&y1 \into \Nat0.Fast))
      = (((&x2 \into \Nat0.Fast) \modulo &y2 \add (&x2 \into \Nat0.Fast) \modulo &y2) <=>
          (&y2 \into \Nat0.Fast)).
  {
    leibniz
      <- (&comparison_right_scaling
        ((&x1 \into \Nat0.Fast) \modulo &y1 \add (&x1 \into \Nat0.Fast) \modulo &y1)
        (&y1 \into \Nat0.Fast) &y2),
      <- (&comparison_right_scaling
        ((&x2 \into \Nat0.Fast) \modulo &y2 \add (&x2 \into \Nat0.Fast) \modulo &y2)
        (&y2 \into \Nat0.Fast) &y1)
      in |- *.
    match
      (Nat0.Fast.Law.multiplication.distributivity.over.addition
        (&y2 \into \Nat0.Fast)
        ((&x1 \into \Nat0.Fast) \modulo &y1) ((&x1 \into \Nat0.Fast) \modulo &y1))
      with | _ e1 end.
    match
      (Nat0.Fast.Law.multiplication.distributivity.over.addition
        (&y1 \into \Nat0.Fast)
        ((&x2 \into \Nat0.Fast) \modulo &y2) ((&x2 \into \Nat0.Fast) \modulo &y2))
      with | _ e2 end.
    leibniz
      -> &e1,
      -> &e2,
      -> &re,
      -> (Nat0.Fast.Law.multiplication.commutativity (&y1 \into \Nat0.Fast)
        (&y2 \into \Nat0.Fast))
      in |- *.
    quod idem est.
  }
  unfold round.division in |- *.
  leibniz
    -> &ce,
    -> &qe
    in |- *.
  quod idem est.
Qed.

(* One value rounds alike however it is written. *)
(* IEEE754.Model.Law.rounding.coincidence *)
#[local]
Lemma coincidence
  : \forall (up : \Nat0.Fast -> \Bool) (s1 : Bit) (n1 : \Nat0.Fast) (d1 : \Nat.Fast)
    (e1 : Bin.Signed)
      (s2 : Bit) (n2 : \Nat0.Fast) (d2 : \Nat.Fast) (e2 : Bin.Signed),
      value s1 n1 d1 e1 = value s2 n2 d2 e2
      -> round.nearest up s1 n1 d1 e1 = round.nearest up s2 n2 d2 e2.
Proof.
  intros up s1 n1 d1 e1 s2 n2 d2 e2 h.
  lemma nonzero
    : \forall (s : Bit) (a : \Nat.Fast) (d : \Nat.Fast) (e : Bin.Signed),
        Rational.Zero = value s (a \into \Nat0.Fast) d e -> \Falsum.
  {
    intros s a d e z.
    match &s with | | end.
    - let proof p := value.positivity &a &d &e.
      leibniz (symm &z) in &p.
      ipso (Ordered.irreflexivity _ &p).
    - let proof p := value.negativity &a &d &e.
      leibniz (symm &z) in &p.
      ipso (Ordered.irreflexivity _ &p).
  }
  match &n1 with | | a1 end; match &n2 with | | a2 end.
  - quod idem est.
  - leibniz (value.zero &s1 &d1 &e1) in &h.
    ex (&nonzero _ _ _ _ &h) quodlibet.
  - leibniz (value.zero &s2 &d2 &e2) in &h.
    ex (&nonzero _ _ _ _ (symm &h)) quodlibet.
  - match (value.sign &s1 &a1 &d1 &e1 &s2 &a2 &d2 &e2 &h) with | se mag end.
    match (leading.bounds &a1 &d1 &e1 (round.exponent &a1 &d1 &e1) (refl _)) with | l1 u1 end.
    match (leading.bounds &a2 &d2 &e2 (round.exponent &a2 &d2 &e2) (refl _)) with | l2 u2 end.
    leibniz &mag in &l1, &u1.
    let proof ee := leading.uniqueness _ _ _ &l1 &u1 &l2 &u2.
    lemma ke : round.quantum &a1 &d1 &e1 = round.quantum &a2 &d2 &e2.
    {
      unfold round.quantum in |- *.
      leibniz &ee in |- *.
      quod idem est.
    }
    unfold round.nearest, round.quotient in |- *.
    leibniz
      -> &se,
      -> &ke
      in |- *.
    lemma prop
      : (((scale (&e1 \sub round.quantum &a2 &d2 &e2) \mul &a1)%nat_fast \into \Nat0.Fast)
          \mul ((scale (\negate (&e2 \sub round.quantum &a2 &d2 &e2)) \mul &d2)%nat_fast
            \into \Nat0.Fast)
        = ((scale (&e2 \sub round.quantum &a2 &d2 &e2) \mul &a2)%nat_fast \into \Nat0.Fast)
          \mul ((scale (\negate (&e1 \sub round.quantum &a2 &d2 &e2)) \mul
                &d1)%nat_fast \into \Nat0.Fast))%nat0_fast.
    {
      let proof t1
        := distance.rescaling 0%bit (a1 \into \Nat0.Fast) &d1 (&e1 \sub round.quantum &a2 &d2 &e2)
          (round.quantum &a2 &d2 &e2).
      leibniz (signed_addition_inversion_subtraction &e1 (round.quantum &a2 &d2 &e2)) in &t1.
      let proof t2
        := distance.rescaling 0%bit (a2 \into \Nat0.Fast) &d2 (&e2 \sub round.quantum &a2 &d2 &e2)
          (round.quantum &a2 &d2 &e2).
      leibniz (signed_addition_inversion_subtraction &e2 (round.quantum &a2 &d2 &e2)) in &t2.
      let proof m := &mag.
      leibniz
        -> &t1,
        -> &t2
        in &m.
      ipso (modus aequans (value.equality _ _ _ _ _), &m).
    }
    leibniz (rounding.proportion &up _ _ _ _ &prop) in |- *.
    quod idem est.
Qed.

(* IEEE754.Model.Law.rounding.monotonicity *)
Theorem monotonicity
  : \forall (m : Rounding) (s1 : Bit) (n1 : \Nat0.Fast) (d1 : \Nat.Fast) (e1 : Bin.Signed)
      (s2 : Bit) (n2 : \Nat0.Fast) (d2 : \Nat.Fast) (e2 : Bin.Signed) (r1 : \Rational)
      (r2 : \Rational),
      (value s1 n1 d1 e1 <= value s2 n2 d2 e2)%q
      -> ((round m s1 n1 d1 e1) \into Option \Rational) = Some r1
      -> ((round m s2 n2 d2 e2) \into Option \Rational) = Some r2
      -> (r1 <= r2)%q.
Proof.
  intros m s1 n1 d1 e1 s2 n2 d2 e2 r1 r2 hq h1 h2.
  let proof N1 := rounding.nearest &m &s1 &n1 &d1 &e1 (round &m &s2 &n2 &d2 &e2) &r1 &r2 &h1 &h2.
  let proof N2 := rounding.nearest &m &s2 &n2 &d2 &e2 (round &m &s1 &n1 &d1 &e1) &r2 &r1 &h2 &h1.
  unfold Rational.LessThanOrEqualTo, Closure.Reflexive in |- *.
  match (Ordered.trichotomy &r1 &r2) : Disjunction with
  | introduction_left less | introduction_right rest
  end.
  - disj _, &less.
  - match &rest with | same | greater end.
    + disj &same, _.
    + lemma absurd : \Falsum.
      {
        match &hq with | qe | ql end.
        - lemma eqf : round &m &s1 &n1 &d1 &e1 = round &m &s2 &n2 &d2 &e2.
          {
            match &m with | | end;
              ipso (congru (\into T), (rounding.coincidence _ _ _ _ _ _ _ _ _
                &qe)).
          }
          leibniz
            -> &eqf,
            -> &h2
            in &h1.
          let proof rr := Option.Law.some.injectivity &h1.
          leibniz &rr in &greater.
          ipso (Ordered.irreflexivity _ &greater).
        - match (Ordered.trichotomy (value &s1 &n1 &d1 &e1) &r2)
            : Disjunction with | introduction_left a1 | introduction_right arest end.
          + let proof qr1 := Rational.Law.order.strict.transitivity _ _ _ &a1 &greater.
            leibniz?
              (Rational.Law.subtraction.anticommutativity (value &s1 &n1 &d1 &e1) &r1),
              (Rational.Law.negation.magnitude (&r1 \sub (value &s1 &n1 &d1 &e1))),
              (Rational.Law.magnitude.identity (&r1 \sub (value &s1 &n1 &d1 &e1))
                (Closure.Reflexive.Law.inclusion _ _
                  (modus aequans
                    (Rational.Law.order.subtraction.positivity (value &s1 &n1 &d1 &e1) &r1),
                    &qr1))),
              (Rational.Law.subtraction.anticommutativity (value &s1 &n1 &d1 &e1) &r2),
              (Rational.Law.negation.magnitude (&r2 \sub (value &s1 &n1 &d1 &e1))),
              (Rational.Law.magnitude.identity (&r2 \sub (value &s1 &n1 &d1 &e1))
                (Closure.Reflexive.Law.inclusion _ _
                  (modus aequans
                    (Rational.Law.order.subtraction.positivity (value &s1 &n1 &d1 &e1) &r2),
                    &a1)))
              in &N1.
            let proof d
              := Rational.Law.order.subtraction.left.monotonicity _ _ (value &s1 &n1 &d1 &e1)
                &greater.
            ipso
              (Ordered.irreflexivity _
                (Closure.Reflexive.Law.left.absorption &N1 &d)).
          + match &arest with | aq | a2 end.
            * leibniz &aq in &N1.
              leibniz?
                (Rational.Law.subtraction.anticommutativity &r2 &r1),
                (Rational.Law.negation.magnitude (&r1 \sub &r2)),
                (Rational.Law.magnitude.identity (&r1 \sub &r2)
                  (Closure.Reflexive.Law.inclusion _ _
                    (modus aequans (Rational.Law.order.subtraction.positivity &r2 &r1), &greater))),
                (Rational.Law.subtraction.specification &r2 &r2),
                (Rational.Law.addition.right.inverse &r2),
                (Rational.Law.magnitude.identity Rational.Zero
                  (Closure.Reflexive.Law.reflexivity _))
                in &N1.
              let proof p
                := modus aequans (Rational.Law.order.subtraction.positivity &r2 &r1), &greater.
              ipso
                (Ordered.irreflexivity _
                  (Closure.Reflexive.Law.left.absorption &N1 &p)).
            * match (Ordered.trichotomy &r1 (value &s2 &n2 &d2 &e2))
                : Disjunction with | introduction_left b1 | introduction_right brest end.
              --  let proof r2q2 := Rational.Law.order.strict.transitivity _ _ _ &greater &b1.
                  leibniz
                    -> (Rational.Law.magnitude.identity ((value &s2 &n2 &d2 &e2) \sub &r2)
                      (Closure.Reflexive.Law.inclusion _ _
                        (modus aequans
                          (Rational.Law.order.subtraction.positivity &r2 (value &s2 &n2 &d2 &e2)),
                          &r2q2))),
                    -> (Rational.Law.magnitude.identity ((value &s2 &n2 &d2 &e2) \sub &r1)
                      (Closure.Reflexive.Law.inclusion _ _
                        (modus aequans
                          (Rational.Law.order.subtraction.positivity &r1 (value &s2 &n2 &d2 &e2)),
                          &b1)))
                    in &N2.
                  let proof d
                    := Rational.Law.order.subtraction.right.antitonicity _ _
                      (value &s2 &n2 &d2 &e2) &greater.
                  ipso
                    (Ordered.irreflexivity _
                      (Closure.Reflexive.Law.left.absorption &N2 &d)).
              --  match &brest with | bq | b2 end.
                  ++  leibniz (symm &bq) in &N2.
                      leibniz
                        -> (Rational.Law.magnitude.identity (&r1 \sub &r2)
                          (Closure.Reflexive.Law.inclusion _ _
                            (modus aequans
                              (Rational.Law.order.subtraction.positivity &r2 &r1), &greater))),
                        -> (Rational.Law.subtraction.specification &r1 &r1),
                        -> (Rational.Law.addition.right.inverse &r1),
                        -> (Rational.Law.magnitude.identity
                          Rational.Zero (Closure.Reflexive.Law.reflexivity _))
                        in &N2.
                      let proof p
                        := modus aequans (Rational.Law.order.subtraction.positivity &r2 &r1),
                          &greater.
                      ipso
                        (Ordered.irreflexivity _
                          (Closure.Reflexive.Law.left.absorption &N2 &p)).
                  ++  let proof q1r1 := Rational.Law.order.strict.transitivity _ _ _ &ql &b2.
                      let proof r2q2 := Rational.Law.order.strict.transitivity _ _ _ &a2 &ql.
                      leibniz?
                        (Rational.Law.subtraction.anticommutativity (value &s1 &n1 &d1 &e1) &r1),
                        (Rational.Law.negation.magnitude (&r1 \sub (value &s1 &n1 &d1 &e1))),
                        (Rational.Law.magnitude.identity (&r1 \sub (value &s1 &n1 &d1 &e1))
                          (Closure.Reflexive.Law.inclusion _ _
                            (modus aequans
                              (Rational.Law.order.subtraction.positivity
                                (value &s1 &n1 &d1 &e1) &r1),
                              &q1r1))),
                        (Rational.Law.magnitude.identity ((value &s1 &n1 &d1 &e1) \sub &r2)
                          (Closure.Reflexive.Law.inclusion _ _
                            (modus aequans
                              (Rational.Law.order.subtraction.positivity
                                &r2 (value &s1 &n1 &d1 &e1)),
                              &a2)))
                        in &N1.
                      leibniz?
                        (Rational.Law.magnitude.identity ((value &s2 &n2 &d2 &e2) \sub &r2)
                          (Closure.Reflexive.Law.inclusion _ _
                            (modus aequans
                              (Rational.Law.order.subtraction.positivity
                                &r2 (value &s2 &n2 &d2 &e2)),
                              &r2q2))),
                        (Rational.Law.subtraction.anticommutativity (value &s2 &n2 &d2 &e2) &r1),
                        (Rational.Law.negation.magnitude (&r1 \sub (value &s2 &n2 &d2 &e2))),
                        (Rational.Law.magnitude.identity (&r1 \sub (value &s2 &n2 &d2 &e2))
                          (Closure.Reflexive.Law.inclusion _ _
                            (modus aequans
                              (Rational.Law.order.subtraction.positivity
                                (value &s2 &n2 &d2 &e2) &r1),
                              &b2)))
                        in &N2.
                      let proof x1 := Rational.Law.order.subtraction.left.monotonicity _ _ &r2 &ql.
                      let proof x2 := Rational.Law.order.subtraction.right.antitonicity _ _ &r1 &ql.
                      let proof c1 := Closure.Reflexive.Law.left.absorption &N1 &x1.
                      let proof c2 := Closure.Reflexive.Law.right.absorption &c1 &N2.
                      let proof c3 := Rational.Law.order.strict.transitivity _ _ _ &c2 &x2.
                      ipso (Ordered.irreflexivity _ &c3).
      }
      ex &absurd quodlibet.
Qed.

Module ties. (* IEEE754.Model.Law.rounding.ties *)

Module even. (* IEEE754.Model.Law.rounding.ties.even *)

(* IEEE754.Model.Law.rounding.ties.even.zero *)
Theorem zero
  : \forall (s : Bit) (d : \Nat.Fast) (e : Bin.Signed),
      round.ties.even s 0%nat0_fast d e = (Representation.Zero 0%bit) \into T.
Proof.
  intros s d e.
  quod idem est.
Qed.

(* At a tie, a value as near as the result and not its value, the
 * significand of the result is even.
 *)
(* IEEE754.Model.Law.rounding.ties.even.parity *)
Theorem parity
  : \forall (s : Bit) (n : \Nat0.Fast) (d : \Nat.Fast) (e : Bin.Signed) (z : T) (r : \Rational)
      (w : \Rational) (s' : Bit) (m : \Nat0.Fast) (e' : Bin.Signed)
      (a : Assert
        (Representation.test.bounds.normal m e' \or Representation.test.bounds.subnormal m e')),
      ((round.ties.even s n d e) \into Representation) = Representation.Finite s' m e' a
      -> ((round.ties.even s n d e) \into Option \Rational) = Some r
      -> (z \into Option \Rational) = Some w
      -> \neg (w = r)
      -> Rational.abs (value s n d e \sub r) = Rational.abs (value s n d e \sub w)
      -> \forsome (h : \Nat0.Fast), m = (10%nat0_fast \mul h)%nat0_fast.
Proof.
  intros s n d e z r w s' m e' a hrep hr hw ne h.
  match &n with | | b end.
  - leibniz
      -> (rounding.ties.even.zero &s &d &e),
      -> (conversion.representation.retraction (Representation.Zero 0%bit))
      in &hrep.
    ex &hrep quodlibet.
  - match (rounding.proximity _ &s &b &d &e &z &r &w &hr &hw) with | _ eqcase end.
    match (&eqcase &h) with | same | tie end.
    + ex (&ne &same) quodlibet.
    + match &tie with | decided _ end.
      let proof hr2 := rounding.encoded _ _ _ _ _ &hrep.
      leibniz
        -> (symm (Nat0.Fast.Law.conversion.from.nat.fast.computation &b)),
        -> (rounding.nearest.case.positive
          (\fun (q : \Nat0.Fast) .
            match q with
            | Nat0.Fast.Zero                             => false
            | 1%nat0_fast          => true
            | Nat0.Fast.Positive (Nat.Fast.AppendZero _) => false
            | Nat0.Fast.Positive (Nat.Fast.AppendOne _)  => true
            end)
          &s &b &d &e)
        in &hr2.
      match (rounding.significand _ _ _ _ _ _ _ &hr2) with | mm | carry end.
      * leibniz (symm &mm) in &decided.
        match (rounding.unpacking &m &e' &a) with | positive _ end.
        ipso (rounding.balance _ _ &decided &positive).
      * match (rounding.evenness F.width.significand.trailing) with | h0 e0 end.
        exists &h0.
        leibniz &carry in |- *.
        ipso &e0.
Qed.

End even. (* IEEE754.Model.Law.rounding.ties.even *)

Module away. (* IEEE754.Model.Law.rounding.ties.away *)

(* At a tie, every value as near as the result is of no larger magnitude. *)
(* IEEE754.Model.Law.rounding.ties.away.magnitude *)
Theorem magnitude
  : \forall (s : Bit) (n : \Nat0.Fast) (d : \Nat.Fast) (e : Bin.Signed) (z : T) (r : \Rational)
      (w : \Rational),
      ((round.ties.away s n d e) \into Option \Rational) = Some r
      -> (z \into Option \Rational) = Some w
      -> Rational.abs (value s n d e \sub r) = Rational.abs (value s n d e \sub w)
      -> (Rational.abs w <= Rational.abs r)%q.
Proof.
  lemma incrementation_order_extensivity : \forall (n : \Nat0.Fast), (n < (\increment n))%nat0_fast.
  {
    intro n.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    ipso (Nat0.Law.incrementation.order.extensivity (&n \into \Nat0)).
  }
  intros s n d e z r w hr hw h.
  match &n with | | a end.
  - let proof rz := rounding.null Rounding.TiesToAway &s &d &e &r &hr.
    leibniz
      -> &rz,
      -> (value.zero &s &d &e),
      -> (Rational.Law.subtraction.specification Rational.Zero Rational.Zero),
      -> (Rational.Law.addition.right.inverse Rational.Zero),
      -> (Rational.Law.magnitude.identity Rational.Zero (Closure.Reflexive.Law.reflexivity _)),
      -> (Rational.Law.subtraction.specification Rational.Zero &w),
      -> (Rational.Law.addition.left.identity (\negate &w)),
      -> (Rational.Law.negation.magnitude &w)
      in &h.
    leibniz &rz in |- *.
    leibniz (symm &h) in |- *.
    ipso (Closure.Reflexive.Law.reflexivity _).
  - match (rounding.proximity _ &s &a &d &e &z &r &w &hr &hw) with | _ eqcase end.
    match (&eqcase &h) with | same | tie end.
    + leibniz &same in |- *.
      ipso (Closure.Reflexive.Law.reflexivity _).
    + match &tie with | decided which end.
      match &decided with | down | up end.
      * match &down with | _ f0 end.
        ex &f0 quodlibet.
      * match &up with | mq _ end.
        let proof ar
          := trans (congru Rational.abs, (rounding.result _ &s &a &d &e &r &hr)),
            (distance.magnitude &s _ Nat.Fast.Unity _).
        leibniz
          -> &ar,
          -> &mq
          in |- *.
        match &which with | lw | hw' end.
        --  leibniz &lw in |- *.
            ipso
              (distance.order _ _ Nat.Fast.Unity _
                (Closure.Reflexive.Law.inclusion _ _ (&incrementation_order_extensivity _))).
        --  leibniz &hw' in |- *.
            ipso (Closure.Reflexive.Law.reflexivity _).
Qed.

End away. (* IEEE754.Model.Law.rounding.ties.away *)

End ties. (* IEEE754.Model.Law.rounding.ties *)

End rounding. (* IEEE754.Model.Law.rounding *)

(* Each test read off the kind of the representation. *)
Module testing. (* IEEE754.Model.Law.testing *)

(* IEEE754.Model.Law.testing.nan *)
#[local]
Lemma nan
  : \forall (x : T),
      test.nan x
      = match (x \into Representation) with
        | Representation.NaN _ _ _ => true
        | _                        => false
        end.
Proof.
  intro x.
  unfold test.nan, classify in |- *.
  match (&x \into Representation) with | s | s | s p a | s n e a end.
  - match &s with | | end; quod idem est.
  - match &s with | | end; quod idem est.
  - match (Representation.test.quiet &p) with | | end; quod idem est.
  - match (Representation.test.bounds.normal &n &e) with
    |
    |
    end;
    match &s with | | end;
    quod idem est.
Qed.

(* IEEE754.Model.Law.testing.infinite *)
#[local]
Lemma infinite
  : \forall (x : T),
      test.infinite x
      = match (x \into Representation) with
        | Representation.Infinity _ => true
        | _                         => false
        end.
Proof.
  intro x.
  unfold test.infinite, classify in |- *.
  match (&x \into Representation) with | s | s | s p a | s n e a end.
  - match &s with | | end; quod idem est.
  - match &s with | | end; quod idem est.
  - match (Representation.test.quiet &p) with | | end; quod idem est.
  - match (Representation.test.bounds.normal &n &e) with
    |
    |
    end;
    match &s with | | end;
    quod idem est.
Qed.

(* IEEE754.Model.Law.testing.zero *)
#[local]
Lemma zero
  : \forall (x : T),
      test.zero x
      = match (x \into Representation) with
        | Representation.Zero _ => true
        | _                     => false
        end.
Proof.
  intro x.
  unfold test.zero, classify in |- *.
  match (&x \into Representation) with | s | s | s p a | s n e a end.
  - match &s with | | end; quod idem est.
  - match &s with | | end; quod idem est.
  - match (Representation.test.quiet &p) with | | end; quod idem est.
  - match (Representation.test.bounds.normal &n &e) with
    |
    |
    end;
    match &s with | | end;
    quod idem est.
Qed.

(* IEEE754.Model.Law.testing.finite *)
#[local]
Lemma finite
  : \forall (x : T),
      test.finite x
      = match (x \into Representation) with
        | Representation.Zero _         => true
        | Representation.Finite _ _ _ _ => true
        | _                             => false
        end.
Proof.
  intro x.
  unfold test.finite, classify in |- *.
  match (&x \into Representation) with | s | s | s p a | s n e a end.
  - match &s with | | end; quod idem est.
  - match &s with | | end; quod idem est.
  - match (Representation.test.quiet &p) with | | end; quod idem est.
  - match (Representation.test.bounds.normal &n &e) with
    |
    |
    end;
    match &s with | | end;
    quod idem est.
Qed.

Module sign. (* IEEE754.Model.Law.testing.sign *)

(* IEEE754.Model.Law.testing.sign.minus *)
Theorem minus
  : \forall (x : T),
      test.sign.minus x
      = match (x \into Representation) with
        | Representation.Zero s         => Bit.convert.into.bool s
        | Representation.Infinity s     => Bit.convert.into.bool s
        | Representation.NaN s _ _      => Bit.convert.into.bool s
        | Representation.Finite s _ _ _ => Bit.convert.into.bool s
        end.
Proof.
  intro x.
  quod idem est.
Qed.

End sign. (* IEEE754.Model.Law.testing.sign *)

End testing. (* IEEE754.Model.Law.testing *)

(* Laws of [\negate]. *)
Module negation. (* IEEE754.Model.Law.negation *)

(* IEEE754.Model.Law.negation.representation *)
#[local]
Lemma representation
  : \forall (x : T),
      ((\negate x) \into Representation)
      = match (x \into Representation) with
        | Representation.Zero s         => Representation.Zero (\not s)%bit
        | Representation.Infinity s     => Representation.Infinity (\not s)%bit
        | Representation.NaN s n a      => Representation.NaN (\not s)%bit n a
        | Representation.Finite s n e a => Representation.Finite (\not s)%bit n e a
        end.
Proof.
  intro x.
  ipso (conversion.representation.retraction _).
Qed.

(* IEEE754.Model.Law.negation.involution *)
Theorem involution : \forall (x : T), \negate (\negate x) = x.
Proof.
  intro x.
  lemma inner : ((\negate (\negate &x)) \into Representation) = (&x \into Representation).
  {
    leibniz
      -> (negation.representation (\negate &x)),
      -> (negation.representation &x)
      in |- *.
    match (&x \into Representation) with | s | s | s p a | s n e a end;
      leibniz (Bit.Law.not.involution &s) in |- *; quod idem est.
  }
  let proof f := congru (\into T), &inner.
  leibniz
    -> (conversion.representation.section (\negate (\negate &x))),
    -> (conversion.representation.section &x)
    in &f.
  ipso &f.
Qed.

(* IEEE754.Model.Law.negation.nan *)
#[local]
Lemma nan : \forall (x : T), test.nan (\negate x) = test.nan x.
Proof.
  intro x.
  leibniz
    -> (testing.nan (\negate &x)),
    -> (testing.nan &x),
    -> (negation.representation &x)
    in |- *.
  match (&x \into Representation) with | s | s | s p a | s n e a end; quod idem est.
Qed.

(* IEEE754.Model.Law.negation.infinity *)
#[local]
Lemma infinity : \forall (x : T), test.infinite (\negate x) = test.infinite x.
Proof.
  intro x.
  leibniz
    -> (testing.infinite (\negate &x)),
    -> (testing.infinite &x),
    -> (negation.representation &x)
    in |- *.
  match (&x \into Representation) with | s | s | s p a | s n e a end; quod idem est.
Qed.

(* IEEE754.Model.Law.negation.finiteness *)
#[local]
Lemma finiteness : \forall (x : T), test.finite (\negate x) = test.finite x.
Proof.
  intro x.
  leibniz
    -> (testing.finite (\negate &x)),
    -> (testing.finite &x),
    -> (negation.representation &x)
    in |- *.
  match (&x \into Representation) with | s | s | s p a | s n e a end; quod idem est.
Qed.

(* IEEE754.Model.Law.negation.sign *)
Theorem sign : \forall (x : T), test.sign.minus (\negate x) = \not (test.sign.minus x).
Proof.
  intro x.
  unfold test.sign.minus in |- *.
  leibniz (negation.representation &x) in |- *.
  match (&x \into Representation) with | s | s | s p a | s n e a end;
    match &s with | | end; quod idem est.
Qed.

(* IEEE754.Model.Law.negation.rational *)
#[local]
Lemma rational
  : \forall (x : T) (v : \Rational),
      (x \into Option \Rational) = Some v
      -> ((\negate x) \into Option \Rational) = Some (\negate v).
Proof.
  intros x v h.
  let proof r := negation.representation &x.
  match (&x \into Representation) with | s | s | s p a | s n e a end |- c.
  - leibniz (narrowing.rational.zero &x &s &c) in &h.
    let proof w := Option.Law.some.injectivity &h.
    leibniz?
      &w,
      (narrowing.rational.zero (\negate &x) (\not &s)%bit &r),
      (Group.Law.inversion.identity (A := \Rational) (op := (\add)) (inv := (\negate)))
      in |- *.
    quod idem est.
  - leibniz (conversion.into.rational.computation &x) in &h.
    leibniz &c in &h.
    ex &h quodlibet.
  - leibniz (conversion.into.rational.computation &x) in &h.
    leibniz &c in &h.
    ex &h quodlibet.
  - leibniz (narrowing.rational.finite &x &s &n &e &a &c) in &h.
    let proof w := Option.Law.some.injectivity &h.
    leibniz?
      &w,
      (narrowing.rational.finite (\negate &x) (\not &s)%bit &n &e &a &r),
      (combination.negation &s &n Nat.Fast.Unity &e)
      in |- *.
    quod idem est.
Qed.

End negation. (* IEEE754.Model.Law.negation *)

(* One value rounds alike however it is written, in either rounding. *)
(* IEEE754.Model.Law.coincidence *)
#[local]
Lemma coincidence
  : \forall (m : Rounding) (s1 : Bit) (n1 : \Nat0.Fast) (d1 : \Nat.Fast) (e1 : Bin.Signed)
      (s2 : Bit) (n2 : \Nat0.Fast) (d2 : \Nat.Fast) (e2 : Bin.Signed),
      value s1 n1 d1 e1 = value s2 n2 d2 e2 -> round m s1 n1 d1 e1 = round m s2 n2 d2 e2.
Proof.
  intros m s1 n1 d1 e1 s2 n2 d2 e2 h.
  match &m with | | end;
    ipso (congru (\into T), (rounding.coincidence _ _ _ _ _ _ _ _ _ &h)).
Qed.

Module addition. (* IEEE754.Model.Law.addition *)

Module finite. (* IEEE754.Model.Law.addition.finite *)

(* IEEE754.Model.Law.addition.finite.specification *)
#[local]
Lemma specification
  : \forall (m : Rounding) (sx : Bit) (mx : \Nat0.Fast) (ex : Bin.Signed) (sy : Bit)
    (my : \Nat0.Fast)
      (ey : Bin.Signed),
      add.finite m sx mx ex sy my ey
      = match Bit.equal_to sx sy with
        | true  =>
            round m sx
              ((((scale (ex \sub (\min) ex ey)) \into \Nat0.Fast) \mul mx)
                \add (((scale (ey \sub (\min) ex ey)) \into \Nat0.Fast) \mul my))%nat0_fast
              Nat.Fast.Unity (\min ex ey)
        | false =>
            match
              ((((scale (ex \sub (\min) ex ey)) \into \Nat0.Fast) \mul mx)%nat0_fast <=>
                (((scale (ey \sub (\min) ex ey)) \into \Nat0.Fast) \mul my)%nat0_fast)
            with
            | Comparison.Less    =>
                round m sy
                  (Nat0.Fast.sub.saturating
                    (((scale (ey \sub (\min) ex ey)) \into \Nat0.Fast) \mul my)
                    (((scale (ex \sub (\min) ex ey)) \into \Nat0.Fast) \mul mx)
                  )%nat0_fast
                  Nat.Fast.Unity (\min ex ey)
            | Comparison.Equal   =>
                round m sx
                  (Nat0.Fast.sub.saturating
                    (((scale (ex \sub (\min) ex ey)) \into \Nat0.Fast) \mul mx)
                    (((scale (ey \sub (\min) ex ey)) \into \Nat0.Fast) \mul my)
                  )%nat0_fast
                  Nat.Fast.Unity (\min ex ey)
            | Comparison.Greater =>
                round m sx
                  (Nat0.Fast.sub.saturating
                    (((scale (ex \sub (\min) ex ey)) \into \Nat0.Fast) \mul mx)
                    (((scale (ey \sub (\min) ex ey)) \into \Nat0.Fast) \mul my)
                  )%nat0_fast
                  Nat.Fast.Unity (\min ex ey)
            end
        end.
Proof.
  intros m sx mx ex sy my ey.
  quod idem est.
Qed.

(* The sum [add.finite] gives is [round m] of the exact sum, at the lower
 * exponent.
 *)
(* IEEE754.Model.Law.addition.finite.alignment *)
#[local]
Lemma alignment
  : \forall (m : Rounding) (sx : Bit) (mx : \Nat0.Fast) (ex : Bin.Signed) (sy : Bit)
    (my : \Nat0.Fast)
      (ey : Bin.Signed),
      \forsome (s : Bit) (n : \Nat0.Fast),
        add.finite m sx mx ex sy my ey = round m s n Nat.Fast.Unity (\min ex ey)
        \Conjunction value s n Nat.Fast.Unity (\min ex ey)
                      = (value sx mx Nat.Fast.Unity ex \add value sy my Nat.Fast.Unity ey).
Proof.
  intros m sx mx ex sy my ey.
  lemma rescale
    : \forall (s : Bit) (k : \Nat0.Fast) (f : Bin.Signed),
        (\min &ex &ey <= f)%b
        -> value s k Nat.Fast.Unity f
          = value s (((scale (f \sub (\min) &ex &ey)) \into \Nat0.Fast) \mul k)%nat0_fast
              Nat.Fast.Unity (\min &ex &ey).
  {
    intros s k f h.
    let proof r
      := distance.rescaling &s &k Nat.Fast.Unity (&f \sub (\min) &ex &ey)
        (\min &ex &ey).
    leibniz
      -> (signed_addition_inversion_subtraction &f (\min &ex &ey)),
      -> (scaling.negation
        (&f \sub (\min) &ex &ey)
        (modus aequans (signed_order_subtraction_nonnegativity _ _), &h))
      in &r.
    ipso &r.
  }
  let proof vx
    := rescale &sx &mx &ex
      (Ordered.Law.minimum.left.projection &ex &ey).
  let proof vy
    := rescale &sy &my &ey
      (Ordered.Law.minimum.right.projection &ex &ey).
  leibniz
    -> &vx,
    -> &vy,
    -> (addition.finite.specification &m &sx &mx &ex &sy &my &ey)
    in |- *.
  let e := \min &ex &ey in |- *.
  let ax := (((scale (&ex \sub &e)) \into \Nat0.Fast) \mul &mx)%nat0_fast in |- *.
  let ay := (((scale (&ey \sub &e)) \into \Nat0.Fast) \mul &my)%nat0_fast in |- *.
  match (Bit.equal_to &sx &sy) with | | end |- c.
  - leibniz (symm (modus aequans (Bit.Law.equality.reflection &sx &sy), &c)) in |- *.
    exists &sx, (&ax \add &ay).
    ipso ((refl _) \conj (symm (combination.sum &sx &ax &ay Nat.Fast.Unity &e))).
  - leibniz (modus aequans (Bit.Law.equality.refutation &sx &sy), &c) in |- *.
    match (&ax <=> &ay) with | Less | Equal | Greater end |- d.
    + let proof lt
        := modus aequans
          (Ordered.Law.comparison.strict.specification _ _), &d.
      let proof back
        := subtraction_saturating_specification _ _ (Closure.Reflexive.Law.inclusion _ _ &lt).
      exists (\not &sx)%bit, (Nat0.Fast.sub.saturating &ay &ax).
      lemma twice : value &sx &ax Nat.Fast.Unity &e
        = value (\not \not &sx)%bit &ax Nat.Fast.Unity &e.
      {
        leibniz (Bit.Law.not.involution &sx) in |- *.
        quod idem est.
      }
      leibniz
        -> (Rational.Law.addition.commutativity
          (value &sx &ax Nat.Fast.Unity &e) (value (\not &sx)%bit &ay Nat.Fast.Unity &e)),
        -> &twice
        in |- *.
      ipso
        ((refl _) \conj
          (symm
            (combination.cancellation
              (\not &sx)%bit &ay &ax (Nat0.Fast.sub.saturating &ay &ax) Nat.Fast.Unity &e
              (symm &back)))).
    + let proof same
        := modus aequans
          (Ordered.Law.comparison.equality.specification _ _), &d.
      let proof le
        : (&ay <= &ax)%nat0_fast
        := (symm &same) \disj _.
      let proof back := subtraction_saturating_specification _ _ &le.
      exists &sx, (Nat0.Fast.sub.saturating &ax &ay).
      ipso
        ((refl _) \conj
          (symm
            (combination.cancellation
              &sx &ax &ay (Nat0.Fast.sub.saturating &ax &ay) Nat.Fast.Unity &e (symm &back)))).
    + let proof gt
        := modus aequans
          (Ordered.Law.comparison.strict.transposition.specification
            _ _),
          &d.
      let proof back
        := subtraction_saturating_specification _ _ (Closure.Reflexive.Law.inclusion _ _ &gt).
      exists &sx, (Nat0.Fast.sub.saturating &ax &ay).
      ipso
        ((refl _) \conj
          (symm
            (combination.cancellation
              &sx &ax &ay (Nat0.Fast.sub.saturating &ax &ay) Nat.Fast.Unity &e (symm &back)))).
Qed.

(* [add.finite] is symmetric in its two operands. *)
(* IEEE754.Model.Law.addition.finite.commutativity *)
#[local]
Lemma commutativity
  : \forall (m : Rounding) (sx : Bit) (mx : \Nat0.Fast) (ex : Bin.Signed) (sy : Bit)
    (my : \Nat0.Fast)
      (ey : Bin.Signed),
      add.finite m sx mx ex sy my ey = add.finite m sy my ey sx mx ex.
Proof.
  intros m sx mx ex sy my ey.
  leibniz
    -> (addition.finite.specification &m &sx &mx &ex &sy &my &ey),
    -> (addition.finite.specification &m &sy &my &ey &sx &mx &ex),
    -> (Ordered.Law.minimum.commutativity &ey &ex)
    in |- *.
  let e := \min &ex &ey in |- *.
  let ax := (((scale (&ex \sub &e)) \into \Nat0.Fast) \mul &mx)%nat0_fast in |- *.
  let ay := (((scale (&ey \sub &e)) \into \Nat0.Fast) \mul &my)%nat0_fast in |- *.
  leibniz
    -> (Ordered.Law.comparison.antisymmetry &ay &ax),
    -> (Nat0.Fast.Law.addition.commutativity &ay &ax)
    in |- *.
  lemma null
    : (&ax <=> &ay) = Comparison.Equal
      -> Nat0.Fast.sub.saturating &ax &ay = 0%nat0_fast
        \Conjunction Nat0.Fast.sub.saturating &ay &ax = 0%nat0_fast.
  {
    intro c.
    let proof same
      := modus aequans
        (Ordered.Law.comparison.equality.specification _ _), &c.
    leibniz (symm &same) in |- *.
    let proof z
      : Nat0.Fast.sub.saturating &ax &ax = 0%nat0_fast
      := subtraction_saturating_inversion_addition 0%nat0_fast &ax.
    conj &z, &z.
  }
  match &sx with | | end; match &sy with | | end.
  - quod idem est.
  - match (&ax <=> &ay) with | Less | Equal | Greater end |- c.
    + quod idem est.
    + match (&null (refl _)) with | z1 z2 end.
      leibniz
        -> &z1,
        -> &z2
        in |- *.
      match &m with | | end; quod idem est.
    + quod idem est.
  - match (&ax <=> &ay) with | Less | Equal | Greater end |- c.
    + quod idem est.
    + match (&null (refl _)) with | z1 z2 end.
      leibniz
        -> &z1,
        -> &z2
        in |- *.
      match &m with | | end; quod idem est.
    + quod idem est.
  - quod idem est.
Qed.

End finite. (* IEEE754.Model.Law.addition.finite *)

(* The sum of finite numbers whose exact sum [q] is not zero is [q] rounded
 * once, whichever [value s n d e] writes [q].
 *)
(* IEEE754.Model.Law.addition.specification *)
Theorem specification
  : \forall (m : Rounding) (x : T) (y : T) (vx : \Rational) (vy : \Rational) (s : Bit)
    (n : \Nat0.Fast)
      (d : \Nat.Fast) (e : Bin.Signed),
      (x \into Option \Rational) = Some vx
      -> (y \into Option \Rational) = Some vy
      -> value s n d e = (vx \add vy)
      -> \neg ((vx \add vy) = Rational.Zero)
      -> add m x y = round m s n d e.
Proof.
  intros m x y vx vy s n d e hx hy hq hz.
  unfold add in |- *.
  match (&x \into Representation) with | sx | sx | sx px ax | sx mx ex ax end |- rx.
  - leibniz (narrowing.rational.zero &x &sx &rx) in &hx.
    let proof wx := Option.Law.some.injectivity &hx.
    match (&y \into Representation) with | sy | sy | sy py ay | sy my ey ay end |- ry.
    + leibniz (narrowing.rational.zero &y &sy &ry) in &hy.
      let proof wy := Option.Law.some.injectivity &hy.
      leibniz
        <- &wx,
        <- &wy
        in &hz.
      leibniz (Rational.Law.addition.left.identity Rational.Zero) in &hz.
      ex (&hz (refl _)) quodlibet.
    + leibniz (conversion.into.rational.computation &y) in &hy.
      leibniz &ry in &hy.
      ex &hy quodlibet.
    + leibniz (conversion.into.rational.computation &y) in &hy.
      leibniz &ry in &hy.
      ex &hy quodlibet.
    + leibniz (narrowing.rational.finite &y &sy &my &ey &ay &ry) in &hy.
      let proof wy := Option.Law.some.injectivity &hy.
      leibniz?
        &wx,
        (Rational.Law.addition.left.identity &vy),
        &wy
        in &hq.
      ipso (coincidence &m &sy &my Nat.Fast.Unity &ey &s &n &d &e (symm &hq)).
  - leibniz (conversion.into.rational.computation &x) in &hx.
    leibniz &rx in &hx.
    ex &hx quodlibet.
  - leibniz (conversion.into.rational.computation &x) in &hx.
    leibniz &rx in &hx.
    ex &hx quodlibet.
  - leibniz (narrowing.rational.finite &x &sx &mx &ex &ax &rx) in &hx.
    let proof wx := Option.Law.some.injectivity &hx.
    match (&y \into Representation) with | sy | sy | sy py ay | sy my ey ay end |- ry.
    + leibniz (narrowing.rational.zero &y &sy &ry) in &hy.
      let proof wy := Option.Law.some.injectivity &hy.
      leibniz?
        &wy,
        (Rational.Law.addition.right.identity &vx),
        &wx
        in &hq.
      ipso (coincidence &m &sx &mx Nat.Fast.Unity &ex &s &n &d &e (symm &hq)).
    + leibniz (conversion.into.rational.computation &y) in &hy.
      leibniz &ry in &hy.
      ex &hy quodlibet.
    + leibniz (conversion.into.rational.computation &y) in &hy.
      leibniz &ry in &hy.
      ex &hy quodlibet.
    + leibniz (narrowing.rational.finite &y &sy &my &ey &ay &ry) in &hy.
      let proof wy := Option.Law.some.injectivity &hy.
      match (addition.finite.alignment &m &sx &mx &ex &sy &my &ey) with | s' rest end.
      match &rest with | n' both end.
      match &both with | f v end.
      leibniz
        <- &wx,
        <- &wy,
        <- &v
        in &hq.
      ipso
        (trans
          &f,
          (coincidence &m &s' &n' Nat.Fast.Unity (\min &ex &ey) &s &n &d &e (symm &hq))).
Qed.

(* A NaN operand, and infinities of opposite signs, give [nan.quiet]. *)
(* IEEE754.Model.Law.addition.nan *)
Theorem nan
  : \forall (m : Rounding) (x : T) (y : T),
      test.nan x = true
      \Disjunction test.nan y = true
      \Disjunction (test.infinite x = true \Conjunction test.infinite y = true
                    \Conjunction (\neg (test.sign.minus x = test.sign.minus y)))
      -> add m x y = nan.quiet.
Proof.
  intros m x y h.
  unfold add in |- *.
  match &h with | nx | rest end.
  - leibniz (testing.nan &x) in &nx.
    match (&x \into Representation) with | sx | sx | sx px ax | sx mx ex ax end |- rx.
    + ex &nx quodlibet.
    + ex &nx quodlibet.
    + quod idem est.
    + ex &nx quodlibet.
  - match &rest with | ny | both end.
    + leibniz (testing.nan &y) in &ny.
      match (&y \into Representation) with | sy | sy | sy py ay | sy my ey ay end |- ry.
      * ex &ny quodlibet.
      * ex &ny quodlibet.
      * match (&x \into Representation) with | sx | sx | sx px ax | sx mx ex ax end;
          quod idem est.
      * ex &ny quodlibet.
    + match &both with | ix rest' end.
      match &rest' with | iy differ end.
      leibniz (testing.infinite &x) in &ix.
      leibniz (testing.infinite &y) in &iy.
      leibniz
        -> (testing.sign.minus &x),
        -> (testing.sign.minus &y)
        in &differ.
      match (&x \into Representation) with | sx | sx | sx px ax | sx mx ex ax end |- rx.
      * ex &ix quodlibet.
      * match (&y \into Representation) with | sy | sy | sy py ay | sy my ey ay end |- ry.
        --  ex &iy quodlibet.
        --  match &sx with | | end; match &sy with | | end.
            ++  ex (&differ (refl _)) quodlibet.
            ++  quod idem est.
            ++  quod idem est.
            ++  ex (&differ (refl _)) quodlibet.
        --  ex &iy quodlibet.
        --  ex &iy quodlibet.
      * ex &ix quodlibet.
      * ex &ix quodlibet.
Qed.

(* An infinity plus a finite number or plus itself is that infinity, on
 * either side.
 *)
(* IEEE754.Model.Law.addition.infinity *)
Theorem infinity
  : \forall (m : Rounding) (x : T) (y : T),
      test.infinite x = true
        -> test.finite y = true \Disjunction y = x
        -> add m x y = x \Conjunction add m y x = x.
Proof.
  intros m x y hx hy.
  leibniz (testing.infinite &x) in &hx.
  unfold add in |- *.
  match &hy with | fy | same end.
  - leibniz (testing.finite &y) in &fy.
    match (&x \into Representation) with | sx | sx | sx px ax | sx mx ex ax end |- rx.
    + ex &hx quodlibet.
    + match (&y \into Representation) with | sy | sy | sy py ay | sy my ey ay end |- ry.
      * ipso ((refl _) \conj (refl _)).
      * ex &fy quodlibet.
      * ex &fy quodlibet.
      * ipso ((refl _) \conj (refl _)).
    + ex &hx quodlibet.
    + ex &hx quodlibet.
  - leibniz &same in |- *.
    match (&x \into Representation) with | sx | sx | sx px ax | sx mx ex ax end |- rx.
    + ex &hx quodlibet.
    + match &sx with | | end; ipso ((refl _) \conj (refl _)).
    + ex &hx quodlibet.
    + ex &hx quodlibet.
Qed.

(* An exact sum of zero is [-0] when both operands are negative and [+0]
 * otherwise.
 *)
(* IEEE754.Model.Law.addition.zero *)
Theorem zero
  : \forall (m : Rounding) (x : T) (y : T) (vx : \Rational) (vy : \Rational),
      (x \into Option \Rational) = Some vx
      -> (y \into Option \Rational) = Some vy
      -> (vx \add vy) = Rational.Zero
      -> add m x y
        = match (test.sign.minus x \and test.sign.minus y) with
          | true  => zero.negative
          | false => zero.positive
          end.
Proof.
  intros m x y vx vy hx hy hz.
  unfold add, test.sign.minus in |- *.
  match (&x \into Representation) with | sx | sx | sx px ax | sx mx ex ax end |- rx.
  - leibniz (narrowing.rational.zero &x &sx &rx) in &hx.
    let proof wx := Option.Law.some.injectivity &hx.
    match (&y \into Representation) with | sy | sy | sy py ay | sy my ey ay end |- ry.
    + match &sx with | | end; match &sy with | | end; quod idem est.
    + leibniz (conversion.into.rational.computation &y) in &hy.
      leibniz &ry in &hy.
      ex &hy quodlibet.
    + leibniz (conversion.into.rational.computation &y) in &hy.
      leibniz &ry in &hy.
      ex &hy quodlibet.
    + leibniz (narrowing.rational.finite &y &sy &my &ey &ay &ry) in &hy.
      let proof wy := Option.Law.some.injectivity &hy.
      leibniz (symm &wx) in &hz.
      leibniz (Rational.Law.addition.left.identity &vy) in &hz.
      leibniz (symm &wy) in &hz.
      match (rounding.unpacking &my &ey &ay) with | py _ end.
      match &my with | | b end.
      * ex (order_strict_irreflexivity _ &py) quodlibet.
      * ex (combination.nonvanishing &sy &b Nat.Fast.Unity &ey &hz) quodlibet.
  - leibniz (conversion.into.rational.computation &x) in &hx.
    leibniz &rx in &hx.
    ex &hx quodlibet.
  - leibniz (conversion.into.rational.computation &x) in &hx.
    leibniz &rx in &hx.
    ex &hx quodlibet.
  - leibniz (narrowing.rational.finite &x &sx &mx &ex &ax &rx) in &hx.
    let proof wx := Option.Law.some.injectivity &hx.
    match (rounding.unpacking &mx &ex &ax) with | px _ end.
    match (&y \into Representation) with | sy | sy | sy py ay | sy my ey ay end |- ry.
    + leibniz (narrowing.rational.zero &y &sy &ry) in &hy.
      let proof wy := Option.Law.some.injectivity &hy.
      leibniz (symm &wy) in &hz.
      leibniz (Rational.Law.addition.right.identity &vx) in &hz.
      leibniz (symm &wx) in &hz.
      match &mx with | | a end.
      * ex (order_strict_irreflexivity _ &px) quodlibet.
      * ex (combination.nonvanishing &sx &a Nat.Fast.Unity &ex &hz) quodlibet.
    + leibniz (conversion.into.rational.computation &y) in &hy.
      leibniz &ry in &hy.
      ex &hy quodlibet.
    + leibniz (conversion.into.rational.computation &y) in &hy.
      leibniz &ry in &hy.
      ex &hy quodlibet.
    + leibniz (narrowing.rational.finite &y &sy &my &ey &ay &ry) in &hy.
      let proof wy := Option.Law.some.injectivity &hy.
      leibniz
        <- &wx,
        <- &wy
        in &hz.
      match (addition.finite.alignment &m &sx &mx &ex &sy &my &ey) with | s' rest end.
      match &rest with | n' both end.
      match &both with | f v end.
      let proof hn := trans &v, &hz.
      lemma vanishing : add.finite &m &sx &mx &ex &sy &my &ey = zero.positive.
      {
        match &n' with | | c end.
        - leibniz &f in |- *.
          match &m with | | end; quod idem est.
        - ex (combination.nonvanishing &s' &c Nat.Fast.Unity (\min &ex &ey) &hn)
            quodlibet.
      }
      match (rounding.unpacking &my &ey &ay) with | py _ end.
      match &mx with | | a end.
      * ex (order_strict_irreflexivity _ &px) quodlibet.
      * match &my with | | b end.
        --  ex (order_strict_irreflexivity _ &py) quodlibet.
        --  match &sx with | | end; match &sy with | | end.
            ++  ipso &vanishing.
            ++  ipso &vanishing.
            ++  ipso &vanishing.
            ++  let proof below
                  := Rational.Law.addition.order.strict.monotonicity
                    (value 1%bit (Nat0.Fast.Positive &a) Nat.Fast.Unity &ex) _ _
                    (value.negativity &b Nat.Fast.Unity &ey).
                leibniz
                  -> (Nat0.Fast.Law.conversion.from.nat.fast.computation &b),
                  -> (Rational.Law.addition.right.identity
                    (value 1%bit (Nat0.Fast.Positive &a) Nat.Fast.Unity &ex)),
                  -> &hz
                  in &below.
                let proof under
                  := Rational.Law.order.strict.transitivity _ _ _ &below
                    (value.negativity &a Nat.Fast.Unity &ex).
                ex (Ordered.irreflexivity _ &under)
                  quodlibet.
Qed.

(* IEEE754.Model.Law.addition.commutativity *)
Theorem commutativity : \forall (m : Rounding) (x : T) (y : T), add m x y = add m y x.
Proof.
  intros m x y.
  unfold add in |- *.
  match (&x \into Representation) with | sx | sx | sx px ax | sx mx ex ax end |- rx;
    match (&y \into Representation) with | sy | sy | sy py ay | sy my ey ay end |- ry.
  - leibniz (Bit.Law.and.commutativity &sx &sy) in |- *.
    quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - match &sx with | | end; match &sy with | | end.
    + ipso (conversion.representation.injectivity &x &y (trans &rx, (symm &ry))).
    + quod idem est.
    + quod idem est.
    + ipso (conversion.representation.injectivity &x &y (trans &rx, (symm &ry))).
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - ipso (addition.finite.commutativity &m &sx &mx &ex &sy &my &ey).
Qed.

End addition. (* IEEE754.Model.Law.addition *)

Module subtraction. (* IEEE754.Model.Law.subtraction *)

(* The difference of finite numbers whose exact difference [q] is not zero
 * is [q] rounded once, whichever [value s n d e] writes [q].
 *)
(* IEEE754.Model.Law.subtraction.specification *)
Theorem specification
  : \forall (m : Rounding) (x : T) (y : T) (vx : \Rational) (vy : \Rational) (s : Bit)
    (n : \Nat0.Fast)
      (d : \Nat.Fast) (e : Bin.Signed),
      (x \into Option \Rational) = Some vx
      -> (y \into Option \Rational) = Some vy
      -> value s n d e = (vx \sub vy)
      -> \neg ((vx \sub vy) = Rational.Zero)
      -> sub m x y = round m s n d e.
Proof.
  intros m x y vx vy s n d e hx hy hq hz.
  unfold sub in |- *.
  leibniz (Rational.Law.subtraction.specification &vx &vy) in &hq, &hz.
  ipso
    (addition.specification
      &m &x (\negate &y) &vx (\negate &vy) &s &n &d &e &hx (negation.rational &y &vy &hy)
      &hq &hz).
Qed.

(* A NaN operand, and infinities of one sign, give [nan.quiet]. *)
(* IEEE754.Model.Law.subtraction.nan *)
Theorem nan
  : \forall (m : Rounding) (x : T) (y : T),
      test.nan x = true
      \Disjunction test.nan y = true
      \Disjunction (test.infinite x = true \Conjunction test.infinite y = true
                    \Conjunction test.sign.minus x = test.sign.minus y)
      -> sub m x y = nan.quiet.
Proof.
  intros m x y h.
  unfold sub in |- *.
  leibniz
    <- (negation.nan &y),
    <- (negation.infinity &y)
    in &h.
  match &h with | nx | rest end.
  - ipso (addition.nan &m &x (\negate &y) (&nx \disj _)).
  - match &rest with | ny | both end.
    + ipso (addition.nan &m &x (\negate &y) (_ \disj (&ny \disj _))).
    + match &both with | ix rest' end.
      match &rest' with | iy same end.
      lemma contrary : \forall (b : \Bool), \neg (b = \not b).
      {
        intro b.
        unfold (\neg _) in |- *.
        match &b with | | end; intro e; ex &e quodlibet.
      }
      lemma differ : \neg (test.sign.minus &x = test.sign.minus (\negate &y)).
      {
        leibniz
          -> (negation.sign &y),
          -> &same
          in |- *.
        ipso (&contrary (test.sign.minus &y)).
      }
      ipso
        (addition.nan &m &x (\negate &y)
          (_ \disj (_ \disj (&ix \conj (&iy \conj &differ))))).
Qed.

(* An infinity less a finite number or less its own negation is that
 * infinity, and a finite number or the negation less it is its negation.
 *)
(* IEEE754.Model.Law.subtraction.infinity *)
Theorem infinity
  : \forall (m : Rounding) (x : T) (y : T),
      test.infinite x = true
      -> test.finite y = true \Disjunction y = \negate x
      -> sub m x y = x \Conjunction sub m y x = \negate x.
Proof.
  intros m x y hx hy.
  unfold sub in |- *.
  lemma nx : test.infinite (\negate &x) = true.
  {
    leibniz (negation.infinity &x) in |- *.
    ipso &hx.
  }
  match &hy with | fy | same end.
  - lemma ny : test.finite (\negate &y) = true.
    {
      leibniz (negation.finiteness &y) in |- *.
      ipso &fy.
    }
    match (addition.infinity &m &x (\negate &y) &hx (&ny \disj _)) with | first _ end.
    match (addition.infinity &m (\negate &x) &y &nx (&fy \disj _)) with | _ second end.
    conj &first, &second.
  - lemma back : \negate &y = &x.
    {
      leibniz
        -> &same,
        -> (negation.involution &x)
        in |- *.
      quod idem est.
    }
    match (addition.infinity &m &x (\negate &y) &hx (_ \disj &back)) with | first _ end.
    match (addition.infinity &m (\negate &x) &y &nx (_ \disj &same)) with | _ second end.
    conj &first, &second.
Qed.

(* An exact difference of zero is [-0] when the first operand is negative
 * and the second positive, and [+0] otherwise.
 *)
(* IEEE754.Model.Law.subtraction.zero *)
Theorem zero
  : \forall (m : Rounding) (x : T) (y : T) (vx : \Rational) (vy : \Rational),
      (x \into Option \Rational) = Some vx
      -> (y \into Option \Rational) = Some vy
      -> (vx \sub vy) = Rational.Zero
      -> sub m x y
        = match (test.sign.minus x \and (\not test.sign.minus y)) with
          | true  => zero.negative
          | false => zero.positive
          end.
Proof.
  intros m x y vx vy hx hy hz.
  unfold sub in |- *.
  leibniz (Rational.Law.subtraction.specification &vx &vy) in &hz.
  leibniz (symm (negation.sign &y)) in |- *.
  ipso
    (addition.zero &m &x (\negate &y) &vx (\negate &vy) &hx (negation.rational &y &vy &hy)
      &hz).
Qed.

End subtraction. (* IEEE754.Model.Law.subtraction *)

Module multiplication. (* IEEE754.Model.Law.multiplication *)

(* The product of finite numbers whose exact product [q] is not zero is [q]
 * rounded once, whichever [value s n d e] writes [q].
 *)
(* IEEE754.Model.Law.multiplication.specification *)
Theorem specification
  : \forall (m : Rounding) (x : T) (y : T) (vx : \Rational) (vy : \Rational) (s : Bit)
    (n : \Nat0.Fast)
      (d : \Nat.Fast) (e : Bin.Signed),
      (x \into Option \Rational) = Some vx
      -> (y \into Option \Rational) = Some vy
      -> value s n d e = (vx \mul vy)
      -> \neg ((vx \mul vy) = Rational.Zero)
      -> mul m x y = round m s n d e.
Proof.
  intros m x y vx vy s n d e hx hy hq hz.
  unfold mul in |- *.
  match (&x \into Representation) with | sx | sx | sx px ax | sx mx ex ax end |- rx.
  - leibniz (narrowing.rational.zero &x &sx &rx) in &hx.
    let proof wx := Option.Law.some.injectivity &hx.
    leibniz (symm &wx) in &hz.
    leibniz (Rational.Law.multiplication.left.annihilation &vy) in &hz.
    ex (&hz (refl _)) quodlibet.
  - leibniz (conversion.into.rational.computation &x) in &hx.
    leibniz &rx in &hx.
    ex &hx quodlibet.
  - leibniz (conversion.into.rational.computation &x) in &hx.
    leibniz &rx in &hx.
    ex &hx quodlibet.
  - leibniz (narrowing.rational.finite &x &sx &mx &ex &ax &rx) in &hx.
    let proof wx := Option.Law.some.injectivity &hx.
    match (&y \into Representation) with | sy | sy | sy py ay | sy my ey ay end |- ry.
    + leibniz (narrowing.rational.zero &y &sy &ry) in &hy.
      let proof wy := Option.Law.some.injectivity &hy.
      leibniz (symm &wy) in &hz.
      leibniz (Rational.Law.multiplication.right.annihilation &vx) in &hz.
      ex (&hz (refl _)) quodlibet.
    + leibniz (conversion.into.rational.computation &y) in &hy.
      leibniz &ry in &hy.
      ex &hy quodlibet.
    + leibniz (conversion.into.rational.computation &y) in &hy.
      leibniz &ry in &hy.
      ex &hy quodlibet.
    + leibniz (narrowing.rational.finite &y &sy &my &ey &ay &ry) in &hy.
      let proof wy := Option.Law.some.injectivity &hy.
      let proof p
        : (value &sx &mx Nat.Fast.Unity &ex \mul value &sy &my Nat.Fast.Unity &ey)
          = value (&sx \xor &sy)%bit (&mx \mul &my) Nat.Fast.Unity (&ex \add &ey)
        := combination.product &sx &mx Nat.Fast.Unity &ex &sy &my Nat.Fast.Unity &ey.
      leibniz?
        &wx,
        &wy,
        &p
        in &hq.
      ipso (coincidence &m _ _ _ _ &s &n &d &e (symm &hq)).
Qed.

(* A NaN operand, and zero by infinity either way, give [nan.quiet]. *)
(* IEEE754.Model.Law.multiplication.nan *)
Theorem nan
  : \forall (m : Rounding) (x : T) (y : T),
      test.nan x = true
      \Disjunction test.nan y = true
      \Disjunction (test.zero x = true \Conjunction test.infinite y = true)
      \Disjunction (test.infinite x = true \Conjunction test.zero y = true)
      -> mul m x y = nan.quiet.
Proof.
  intros m x y h.
  unfold mul in |- *.
  leibniz
    -> (testing.nan &x),
    -> (testing.nan &y),
    -> (testing.zero &x),
    -> (testing.zero &y),
    -> (testing.infinite &x),
    -> (testing.infinite &y)
    in &h.
  lemma differ : \neg (false = true).
  {
    quod est absurdum.
  }
  match (&x \into Representation) with | sx | sx | sx px ax | sx mx ex ax end |- rx;
    match (&y \into Representation) with | sy | sy | sy py ay | sy my ey ay end |- ry.
  - ipso
      (disjunction_exhaustion _ _ _ _ &differ &differ
        (conjunction_right_absurdity _) (conjunction_left_absurdity _) &h _).
  - quod idem est.
  - quod idem est.
  - ipso
      (disjunction_exhaustion _ _ _ _ &differ &differ
        (conjunction_right_absurdity _) (conjunction_left_absurdity _) &h _).
  - quod idem est.
  - ipso
      (disjunction_exhaustion _ _ _ _ &differ &differ
        (conjunction_left_absurdity _) (conjunction_right_absurdity _) &h _).
  - quod idem est.
  - ipso
      (disjunction_exhaustion _ _ _ _ &differ &differ
        (conjunction_left_absurdity _) (conjunction_right_absurdity _) &h _).
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - ipso
      (disjunction_exhaustion _ _ _ _ &differ &differ
        (conjunction_left_absurdity _) (conjunction_left_absurdity _) &h _).
  - ipso
      (disjunction_exhaustion _ _ _ _ &differ &differ
        (conjunction_left_absurdity _) (conjunction_left_absurdity _) &h _).
  - quod idem est.
  - ipso
      (disjunction_exhaustion _ _ _ _ &differ &differ
        (conjunction_left_absurdity _) (conjunction_left_absurdity _) &h _).
Qed.

(* An infinite operand by a nonzero one that is no NaN gives the infinity
 * of the xor of the signs.
 *)
(* IEEE754.Model.Law.multiplication.infinity *)
Theorem infinity
  : \forall (m : Rounding) (x : T) (y : T),
      test.infinite x = true \Disjunction test.infinite y = true
      -> test.nan x = false
      -> test.nan y = false
      -> test.zero x = false
      -> test.zero y = false
      -> mul m x y
        = match (test.sign.minus x \xor test.sign.minus y) with
          | true  => infinity.negative
          | false => infinity.positive
          end.
Proof.
  intros m x y hi nx ny zx zy.
  unfold mul, test.sign.minus in |- *.
  leibniz
    -> (testing.infinite &x),
    -> (testing.infinite &y)
    in &hi.
  leibniz (testing.nan &x) in &nx.
  leibniz (testing.nan &y) in &ny.
  leibniz (testing.zero &x) in &zx.
  leibniz (testing.zero &y) in &zy.
  match (&x \into Representation) with | sx | sx | sx px ax | sx mx ex ax end |- rx.
  - ex &zx quodlibet.
  - match (&y \into Representation) with | sy | sy | sy py ay | sy my ey ay end |- ry.
    + ex &zy quodlibet.
    + match &sx with | | end; match &sy with | | end; quod idem est.
    + ex &ny quodlibet.
    + match &sx with | | end; match &sy with | | end; quod idem est.
  - ex &nx quodlibet.
  - match (&y \into Representation) with | sy | sy | sy py ay | sy my ey ay end |- ry.
    + ex &zy quodlibet.
    + match &sx with | | end; match &sy with | | end; quod idem est.
    + ex &ny quodlibet.
    + match &hi with | a | b end; quod est absurdum.
Qed.

(* A zero operand by a finite one gives the zero of the xor of the signs. *)
(* IEEE754.Model.Law.multiplication.zero *)
Theorem zero
  : \forall (m : Rounding) (x : T) (y : T),
      test.zero x = true \Disjunction test.zero y = true
      -> test.finite x = true
      -> test.finite y = true
      -> mul m x y
        = match (test.sign.minus x \xor test.sign.minus y) with
          | true  => zero.negative
          | false => zero.positive
          end.
Proof.
  intros m x y hz fx fy.
  unfold mul, test.sign.minus in |- *.
  leibniz
    -> (testing.zero &x),
    -> (testing.zero &y)
    in &hz.
  leibniz (testing.finite &x) in &fx.
  leibniz (testing.finite &y) in &fy.
  match (&x \into Representation) with | sx | sx | sx px ax | sx mx ex ax end |- rx.
  - match (&y \into Representation) with | sy | sy | sy py ay | sy my ey ay end |- ry.
    + match &sx with | | end; match &sy with | | end; quod idem est.
    + ex &fy quodlibet.
    + ex &fy quodlibet.
    + match &sx with | | end; match &sy with | | end; quod idem est.
  - ex &fx quodlibet.
  - ex &fx quodlibet.
  - match (&y \into Representation) with | sy | sy | sy py ay | sy my ey ay end |- ry.
    + match &sx with | | end; match &sy with | | end; quod idem est.
    + ex &fy quodlibet.
    + ex &fy quodlibet.
    + match &hz with | a | b end; quod est absurdum.
Qed.

(* IEEE754.Model.Law.multiplication.commutativity *)
Theorem commutativity : \forall (m : Rounding) (x : T) (y : T), mul m x y = mul m y x.
Proof.
  intros m x y.
  unfold mul in |- *.
  lemma zeros
    : \forall (a : Bit) (b : Bit),
        ((Representation.Zero (a \xor b)%bit) \into T)
        = ((Representation.Zero (b \xor a)%bit) \into T).
  {
    intros a b.
    leibniz (Bit.Law.xor.commutativity &a &b) in |- *.
    quod idem est.
  }
  lemma infinities
    : \forall (a : Bit) (b : Bit),
        ((Representation.Infinity (a \xor b)%bit) \into T)
        = ((Representation.Infinity (b \xor a)%bit) \into T).
  {
    intros a b.
    leibniz (Bit.Law.xor.commutativity &a &b) in |- *.
    quod idem est.
  }
  match (&x \into Representation) with | sx | sx | sx px ax | sx mx ex ax end |- rx;
    match (&y \into Representation) with | sy | sy | sy py ay | sy my ey ay end |- ry.
  - ipso (&zeros &sx &sy).
  - quod idem est.
  - quod idem est.
  - ipso (&zeros &sx &sy).
  - quod idem est.
  - ipso (&infinities &sx &sy).
  - quod idem est.
  - ipso (&infinities &sx &sy).
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - ipso (&zeros &sx &sy).
  - ipso (&infinities &sx &sy).
  - quod idem est.
  - lemma swap
      : round &m (&sx \xor &sy)%bit (&mx \mul &my) Nat.Fast.Unity (&ex \add &ey)
        = round &m (&sy \xor &sx)%bit (&my \mul &mx) Nat.Fast.Unity (&ey \add &ex).
    {
      leibniz
        -> (Bit.Law.xor.commutativity &sx &sy),
        -> (Nat0.Fast.Law.multiplication.commutativity &mx &my),
        -> (Bin.Signed.Law.addition.commutativity &ex &ey)
        in |- *.
      quod idem est.
    }
    ipso &swap.
Qed.

End multiplication. (* IEEE754.Model.Law.multiplication *)

Module division. (* IEEE754.Model.Law.division *)

(* The quotient of finite numbers whose exact quotient [q], [vx] times the
 * inverse of [vy], is not zero is [q] rounded once, whichever
 * [value s n d e] writes [q].
 *)
(* IEEE754.Model.Law.division.specification *)
Theorem specification
  : \forall (m : Rounding) (x : T) (y : T) (vx : \Rational) (vy : \Rational) (iy : \Rational)
    (s : Bit)
      (n : \Nat0.Fast) (d : \Nat.Fast) (e : Bin.Signed),
      (x \into Option \Rational) = Some vx
      -> (y \into Option \Rational) = Some vy
      -> Rational.inverse vy = Some iy
      -> value s n d e = (vx \mul iy)
      -> \neg ((vx \mul iy) = Rational.Zero)
      -> div m x y = round m s n d e.
Proof.
  intros m x y vx vy iy s n d e hx hy hi hq hz.
  unfold div in |- *.
  match (&x \into Representation) with | sx | sx | sx px ax | sx mx ex ax end |- rx.
  - leibniz (narrowing.rational.zero &x &sx &rx) in &hx.
    let proof wx := Option.Law.some.injectivity &hx.
    leibniz (symm &wx) in &hz.
    leibniz (Rational.Law.multiplication.left.annihilation &iy) in &hz.
    ex (&hz (refl _)) quodlibet.
  - leibniz (conversion.into.rational.computation &x) in &hx.
    leibniz &rx in &hx.
    ex &hx quodlibet.
  - leibniz (conversion.into.rational.computation &x) in &hx.
    leibniz &rx in &hx.
    ex &hx quodlibet.
  - leibniz (narrowing.rational.finite &x &sx &mx &ex &ax &rx) in &hx.
    let proof wx := Option.Law.some.injectivity &hx.
    match (&y \into Representation) with | sy | sy | sy py ay | sy my ey ay end |- ry.
    + leibniz (narrowing.rational.zero &y &sy &ry) in &hy.
      let proof wy := Option.Law.some.injectivity &hy.
      leibniz (symm &wy) in &hi.
      leibniz
        (modus aequans (Rational.Law.inverse.definedness Rational.Zero), (refl Rational.Zero))
        in &hi.
      ex &hi quodlibet.
    + leibniz (conversion.into.rational.computation &y) in &hy.
      leibniz &ry in &hy.
      ex &hy quodlibet.
    + leibniz (conversion.into.rational.computation &y) in &hy.
      leibniz &ry in &hy.
      ex &hy quodlibet.
    + leibniz (narrowing.rational.finite &y &sy &my &ey &ay &ry) in &hy.
      let proof wy := Option.Law.some.injectivity &hy.
      match (rounding.unpacking &my &ey &ay) with | py _ end.
      match &my with | | b end.
      * ex (order_strict_irreflexivity _ &py) quodlibet.
      * lemma back : ((&sx \xor &sy) \xor &sy)%bit = &sx.
        {
          match &sx with | | end; match &sy with | | end; quod idem est.
        }
        let proof p
          : (value (&sx \xor &sy)%bit &mx &b (&ex \sub &ey)
              \mul value &sy (Nat0.Fast.Positive &b) Nat.Fast.Unity &ey)%q
            = value ((&sx \xor &sy) \xor &sy)%bit (&mx \mul (Nat0.Fast.Positive &b))
                (&b \mul Nat.Fast.Unity) ((&ex \sub &ey) \add &ey)
          := combination.product
            (&sx \xor &sy)%bit &mx &b (&ex \sub &ey)
            &sy (Nat0.Fast.Positive &b) Nat.Fast.Unity &ey.
        match (Nat.Fast.Law.multiplication.identity &b) with | _ unit end.
        let proof widened
          : value &sx (&mx \mul (Nat0.Fast.Positive &b)) &b &ex
            = value &sx &mx Nat.Fast.Unity &ex
          := symm (distance.expansion &sx &mx Nat.Fast.Unity &ex &b).
        leibniz
          -> &back,
          -> &unit,
          -> (signed_addition_inversion_subtraction &ex &ey),
          -> &widened,
          -> &wx,
          -> &wy
          in &p.
        let proof one := Rational.Law.inverse.specification _ _ &hi.
        lemma quotient : value (&sx \xor &sy)%bit &mx &b (&ex \sub &ey) = (&vx \mul &iy).
        {
          leibniz?
            &p,
            (Rational.Law.multiplication.associativity
              (value (&sx \xor &sy)%bit &mx &b (&ex \sub &ey)) &vy &iy),
            &one,
            (Rational.Law.multiplication.right.identity
              (value (&sx \xor &sy)%bit &mx &b (&ex \sub &ey)))
            in |- *.
          quod idem est.
        }
        ipso (coincidence &m _ _ _ _ &s &n &d &e (trans &quotient, (symm &hq))).
Qed.

(* A NaN operand, two zeros and two infinities give [nan.quiet]. *)
(* IEEE754.Model.Law.division.nan *)
Theorem nan
  : \forall (m : Rounding) (x : T) (y : T),
      test.nan x = true
      \Disjunction test.nan y = true
      \Disjunction (test.zero x = true \Conjunction test.zero y = true)
      \Disjunction (test.infinite x = true \Conjunction test.infinite y = true)
      -> div m x y = nan.quiet.
Proof.
  intros m x y h.
  unfold div in |- *.
  leibniz
    -> (testing.nan &x),
    -> (testing.nan &y),
    -> (testing.zero &x),
    -> (testing.zero &y),
    -> (testing.infinite &x),
    -> (testing.infinite &y)
    in &h.
  lemma differ : \neg (false = true).
  {
    quod est absurdum.
  }
  match (&x \into Representation) with | sx | sx | sx px ax | sx mx ex ax end |- rx;
    match (&y \into Representation) with | sy | sy | sy py ay | sy my ey ay end |- ry.
  - quod idem est.
  - ipso
      (disjunction_exhaustion _ _ _ _ &differ &differ
        (conjunction_right_absurdity _) (conjunction_left_absurdity _) &h _).
  - quod idem est.
  - ipso
      (disjunction_exhaustion _ _ _ _ &differ &differ
        (conjunction_right_absurdity _) (conjunction_left_absurdity _) &h _).
  - ipso
      (disjunction_exhaustion _ _ _ _ &differ &differ
        (conjunction_left_absurdity _) (conjunction_right_absurdity _) &h _).
  - quod idem est.
  - quod idem est.
  - ipso
      (disjunction_exhaustion _ _ _ _ &differ &differ
        (conjunction_left_absurdity _) (conjunction_right_absurdity _) &h _).
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - ipso
      (disjunction_exhaustion _ _ _ _ &differ &differ
        (conjunction_left_absurdity _) (conjunction_left_absurdity _) &h _).
  - ipso
      (disjunction_exhaustion _ _ _ _ &differ &differ
        (conjunction_left_absurdity _) (conjunction_left_absurdity _) &h _).
  - quod idem est.
  - ipso
      (disjunction_exhaustion _ _ _ _ &differ &differ
        (conjunction_left_absurdity _) (conjunction_left_absurdity _) &h _).
Qed.

(* An infinity over a finite number, and a nonzero number that is no NaN
 * over a zero, give the infinity of the xor of the signs.
 *)
(* IEEE754.Model.Law.division.infinity *)
Theorem infinity
  : \forall (m : Rounding) (x : T) (y : T),
      test.nan x = false
      -> test.zero x = false
      -> test.finite y = true
      -> test.infinite x = true \Disjunction test.zero y = true
      -> div m x y
        = match (test.sign.minus x \xor test.sign.minus y) with
          | true  => infinity.negative
          | false => infinity.positive
          end.
Proof.
  intros m x y nx zx fy h.
  unfold div, test.sign.minus in |- *.
  leibniz (testing.nan &x) in &nx.
  leibniz (testing.zero &x) in &zx.
  leibniz (testing.finite &y) in &fy.
  leibniz
    -> (testing.infinite &x),
    -> (testing.zero &y)
    in &h.
  match (&x \into Representation) with | sx | sx | sx px ax | sx mx ex ax end |- rx.
  - ex &zx quodlibet.
  - match (&y \into Representation) with | sy | sy | sy py ay | sy my ey ay end |- ry.
    + match &sx with | | end; match &sy with | | end; quod idem est.
    + ex &fy quodlibet.
    + ex &fy quodlibet.
    + match &sx with | | end; match &sy with | | end; quod idem est.
  - ex &nx quodlibet.
  - match (&y \into Representation) with | sy | sy | sy py ay | sy my ey ay end |- ry.
    + match &sx with | | end; match &sy with | | end; quod idem est.
    + ex &fy quodlibet.
    + ex &fy quodlibet.
    + match &h with | a | b end; quod est absurdum.
Qed.

(* A zero over a nonzero number that is no NaN, and a finite number over an
 * infinity, give the zero of the xor of the signs.
 *)
(* IEEE754.Model.Law.division.zero *)
Theorem zero
  : \forall (m : Rounding) (x : T) (y : T),
      test.finite x = true
      -> test.nan y = false
      -> test.zero y = false
      -> test.zero x = true \Disjunction test.infinite y = true
      -> div m x y
        = match (test.sign.minus x \xor test.sign.minus y) with
          | true  => zero.negative
          | false => zero.positive
          end.
Proof.
  intros m x y fx ny zy h.
  unfold div, test.sign.minus in |- *.
  leibniz (testing.finite &x) in &fx.
  leibniz (testing.nan &y) in &ny.
  leibniz (testing.zero &y) in &zy.
  leibniz
    -> (testing.zero &x),
    -> (testing.infinite &y)
    in &h.
  match (&x \into Representation) with | sx | sx | sx px ax | sx mx ex ax end |- rx.
  - match (&y \into Representation) with | sy | sy | sy py ay | sy my ey ay end |- ry.
    + ex &zy quodlibet.
    + match &sx with | | end; match &sy with | | end; quod idem est.
    + ex &ny quodlibet.
    + match &sx with | | end; match &sy with | | end; quod idem est.
  - ex &fx quodlibet.
  - ex &fx quodlibet.
  - match (&y \into Representation) with | sy | sy | sy py ay | sy my ey ay end |- ry.
    + ex &zy quodlibet.
    + match &sx with | | end; match &sy with | | end; quod idem est.
    + ex &ny quodlibet.
    + match &h with | a | b end; quod est absurdum.
Qed.

End division. (* IEEE754.Model.Law.division *)

(* The laws of [root.square], the square root. *)
Module radication. (* IEEE754.Model.Law.radication *)

Module square. (* IEEE754.Model.Law.radication.square *)

(* Every finite value is a whole multiple of [2^(emin \sub t)]. *)
(* IEEE754.Model.Law.radication.square.grid *)
#[local]
Lemma grid
  : \forall (z : T) (w : \Rational),
      (z \into Option \Rational) = Some w
      -> \forsome (s : Bit) (u : \Nat0.Fast),
            w
            = value s u Nat.Fast.Unity
              (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed)).
Proof.
  intros z w h.
  match (rounding.finiteness &z &w &h) with | sz rest end.
  match &rest with | mz rest1 end.
  match &rest1 with | ez both end.
  match &both with | reading rest2 end.
  match &rest2 with | _ rest3 end.
  match &rest3 with | low _ end.
  let proof r
    := distance.rescaling
      &sz &mz Nat.Fast.Unity
        (&ez \sub (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed)))
      (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed)).
  leibniz
    -> (signed_addition_inversion_subtraction
      &ez (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed))),
    -> (scaling.negation
      (&ez \sub (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed)))
      (modus aequans (signed_order_subtraction_nonnegativity _ _), &low))
    in &r.
  exists &sz,
    (Nat0.Fast.Positive
      (scale (&ez \sub (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed))))
        \mul &mz)%nat0_fast.
  leibniz &reading in |- *.
  ipso &r.
Qed.

(* A NaN, a negative infinity and a negative nonzero value give
 * [nan.quiet].
 *)
(* IEEE754.Model.Law.radication.square.nan *)
Theorem nan
  : \forall (m : Rounding) (x : T),
      test.nan x = true \Disjunction (test.sign.minus x = true \Conjunction test.zero x = false)
      -> root.square m x = nan.quiet.
Proof.
  intros m x h.
  leibniz
    -> (testing.nan &x),
    -> (testing.zero &x),
    -> (testing.sign.minus &x)
    in &h.
  unfold root.square in |- *.
  match (&x \into Representation) with | s | s | s p a | s n e a end |- rx.
  - match &h with | f | g end.
    + ex &f quodlibet.
    + match &g with | _ g' end.
      ex &g' quodlibet.
  - match &s with | | end.
    + match &h with | f | g end.
      * ex &f quodlibet.
      * match &g with | g' _ end.
        ex &g' quodlibet.
    + quod idem est.
  - quod idem est.
  - match &s with | | end.
    + match &h with | f | g end.
      * ex &f quodlibet.
      * match &g with | g' _ end.
        ex &g' quodlibet.
    + quod idem est.
Qed.

(* IEEE754.Model.Law.radication.square.infinity *)
Theorem infinity : \forall (m : Rounding), root.square m infinity.positive = infinity.positive.
Proof.
  intro m.
  lemma r : (infinity.positive \into Representation) = Representation.Infinity 0%bit.
  {
    ipso (conversion.representation.retraction _).
  }
  unfold root.square in |- *.
  leibniz &r in |- *.
  quod idem est.
Qed.

(* A zero, [+0] or [-0], is its own root. *)
(* IEEE754.Model.Law.radication.square.zero *)
Theorem zero : \forall (m : Rounding) (x : T), test.zero x = true -> root.square m x = x.
Proof.
  intros m x h.
  leibniz (testing.zero &x) in &h.
  unfold root.square in |- *.
  match (&x \into Representation) with | s | s | s p a | s n e a end |- rx.
  - quod idem est.
  - ex &h quodlibet.
  - ex &h quodlibet.
  - ex &h quodlibet.
Qed.

(* A finite result [r] of a finite [x] that is not negative is a nearest
 * value to the square root of [x]: a finite [w] below [r] leaves [r \add w] at
 * most twice the root, and one above [r] at least twice the root, compared on
 * squares with [4 \mul x], [value 0 1 1 2] being 4.
 *)
(* IEEE754.Model.Law.radication.square.specification *)
Theorem specification
  : \forall (m : Rounding) (x : T) (vx : \Rational) (r : \Rational) (z : T) (w : \Rational),
      (x \into Option \Rational) = Some vx
      -> (Rational.Zero <= vx)%q
      -> ((root.square m x) \into Option \Rational) = Some r
      -> (z \into Option \Rational) = Some w
      -> ((w < r)%q
          -> (r \add w < Rational.Zero)%q
            \Disjunction ((r \add w) \mul (r \add w)
              <= value 0%bit 1%nat0_fast Nat.Fast.Unity 10%b \mul vx)%q)
        \Conjunction ((r < w)%q
                      -> (value 0%bit 1%nat0_fast Nat.Fast.Unity 10%b \mul vx
                        <= (r \add w) \mul (r \add w))%q).
Proof.
  intros m x vx r z w hx hn hr hz.
  lemma compare
    : \forall (a : \Nat0.Fast) (b : \Nat0.Fast) (g : Bin.Signed),
        (a <= b)%nat0_fast -> (value 0%bit a Nat.Fast.Unity g <= value 0%bit b Nat.Fast.Unity g)%q.
  {
    intros a b g h.
    match (Nat0.Fast.Law.multiplication.identity &a) with | _ ia end.
    match (Nat0.Fast.Law.multiplication.identity &b) with | _ ib end.
    lemma p
      : (&a \mul 1%nat0_fast
        <= &b \mul 1%nat0_fast)%nat0_fast.
    {
      leibniz
        -> &ia,
        -> &ib
        in |- *.
      ipso &h.
    }
    ipso (distance.comparison &a Nat.Fast.Unity &b Nat.Fast.Unity &g &p).
  }
  lemma reading
    : \forall (a : \Nat0.Fast) (b : \Nat0.Fast) (g : Bin.Signed),
        (value 0%bit a Nat.Fast.Unity g <= value 0%bit b Nat.Fast.Unity g)%q -> (a <= b)%nat0_fast.
  {
    intros a b g h.
    match (Nat0.Fast.Law.multiplication.identity &a) with | _ ia end.
    match (Nat0.Fast.Law.multiplication.identity &b) with | _ ib end.
    match &h with | same | less end.
    - let proof e := modus aequans (value.equality &a Nat.Fast.Unity &b Nat.Fast.Unity &g), &same.
      leibniz
        -> (Nat0.Fast.Law.conversion.from.nat.fast.computation Nat.Fast.Unity),
        -> &ia,
        -> &ib
        in &e.
      leibniz &e in |- *.
      ipso (Closure.Reflexive.Law.reflexivity _).
    - let proof l := modus aequans (value.order &a Nat.Fast.Unity &b Nat.Fast.Unity &g), &less.
      leibniz
        -> (Nat0.Fast.Law.conversion.from.nat.fast.computation Nat.Fast.Unity),
        -> &ia,
        -> &ib
        in &l.
      ipso (Closure.Reflexive.Law.inclusion _ _ &l).
  }
  match (&x \into Representation) with | sx | sx | sx px ax | sx mx ex ax end |- rx.
  - lemma same : root.square &m &x = &x.
    {
      unfold root.square in |- *.
      leibniz &rx in |- *.
      quod idem est.
    }
    leibniz &same in &hr.
    leibniz (narrowing.rational.zero &x &sx &rx) in &hx, &hr.
    let proof wx := Option.Law.some.injectivity &hx.
    let proof wr := Option.Law.some.injectivity &hr.
    leibniz
      <- &wx,
      <- &wr
      in |- *.
    leibniz
      -> (Rational.Law.addition.left.identity &w),
      -> (Rational.Law.multiplication.right.annihilation
        (value 0%bit 1%nat0_fast Nat.Fast.Unity 10%b))
      in |- *.
    divide et impera.
    + intro lt.
      disj &lt, _.
    + intro gt.
      let proof p
        := Rational.Law.multiplication.left.order.strict.monotonicity &w Rational.Zero &w &gt &gt.
      leibniz (Rational.Law.multiplication.right.annihilation &w) in &p.
      ipso (Closure.Reflexive.Law.inclusion _ _ &p).
  - leibniz (conversion.into.rational.computation &x) in &hx.
    leibniz &rx in &hx.
    ex &hx quodlibet.
  - leibniz (conversion.into.rational.computation &x) in &hx.
    leibniz &rx in &hx.
    ex &hx quodlibet.
  - leibniz (narrowing.rational.finite &x &sx &mx &ex &ax &rx) in &hx.
    let proof wx := Option.Law.some.injectivity &hx.
    match (rounding.unpacking &mx &ex &ax) with | px rest end.
    match &rest with | _ rest1 end.
    match &rest1 with | low _ end.
    match &mx with | | b end.
    + ex (order_strict_irreflexivity _ &px) quodlibet.
    + match &sx with | | end.
      * let k := Bin.Signed.Negative (F.bias \add F.width.significand.trailing).
        lemma base
          : (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed)) = (1 \add &k)%b.
        {
          leibniz
            -> F.Law.exponent.minimum.specification,
            -> F.Law.exponent.maximum.specification
            in |- *.
          ipso
            (Bin.Signed.Law.addition.associativity
              1%b (Bin.Signed.Negative F.bias)
              (Bin.Signed.Negative F.width.significand.trailing)).
        }
        match (radication.square.grid _ _ &hr) with | sr rest2 end.
        match &rest2 with | ur vr end.
        match (radication.square.grid _ _ &hz) with | sw rest3 end.
        match &rest3 with | uw vw end.
        match
          (combination.closure &sr &ur &sw &uw Nat.Fast.Unity
            (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed)))
          with | s rest4 end.
        match &rest4 with | u sum end.
        lemma total
          : (&r \add &w)
            = value &s (10%nat0_fast \mul &u)%nat0_fast Nat.Fast.Unity &k.
        {
          leibniz
            -> &vr,
            -> &vw,
            -> &sum,
            -> &base
            in |- *.
          ipso (distance.rescaling &s &u Nat.Fast.Unity 1%b &k).
        }
        lemma room : (0 <= &ex \sub &k \sub &k)%b.
        {
          leibniz &base in &low.
          lemma one : (1 <= &ex \sub &k)%b.
          {
            match &low with | same | less end.
            - leibniz?
                &same,
                (signed_subtraction_inversion_addition 1%b &k)
                in |- *.
              ipso (Closure.Reflexive.Law.reflexivity _).
            - let proof l := signed_order_subtraction_left_monotonicity &k _ _ &less.
              leibniz (signed_subtraction_inversion_addition 1%b &k) in &l.
              ipso (Closure.Reflexive.Law.inclusion _ _ &l).
          }
          lemma negative : (&k < 1)%b.
          {
            ipso
              (Bin.Signed.Law.order.strict.transitivity
                (signed_order_sign_negativity _)
                (signed_order_sign_positivity Nat.Fast.Unity)).
          }
          ipso
            (modus aequans (signed_order_subtraction_nonnegativity _ _),
              (Closure.Reflexive.Law.inclusion _ _
                (Closure.Reflexive.Law.right.absorption &negative &one))).
        }
        let proof r0
          := distance.rescaling
            0%bit (Nat0.Fast.Positive &b) Nat.Fast.Unity (&ex \sub &k \sub &k)
            (&k \add &k).
        lemma back : ((&ex \sub &k \sub &k) \add (&k \add &k)) = &ex.
        {
          leibniz?
            (Bin.Signed.Law.addition.associativity (&ex \sub &k \sub &k) &k &k),
            (signed_addition_inversion_subtraction (&ex \sub &k) &k),
            (signed_addition_inversion_subtraction &ex &k)
            in |- *.
          quod idem est.
        }
        leibniz
          -> &back,
          -> (scaling.negation (&ex \sub &k \sub &k) &room),
          -> &wx
          in &r0.
        lemma four
          : (value 0%bit 1%nat0_fast Nat.Fast.Unity 10%b \mul &vx)%q
            = value 0%bit
                (100%nat0_fast
                  \mul ((scale (&ex \sub &k \sub &k) \mul &b)%nat_fast \into \Nat0.Fast))%nat0_fast
                Nat.Fast.Unity (&k \add &k).
        {
          leibniz
            -> (symm (Nat0.Fast.Law.conversion.from.nat.fast.computation &b)),
            -> (symm
              (Nat0.Fast.Law.conversion.from.nat.fast.computation (scale (&ex \sub &k \sub &k))))
            in &r0.
          leibniz
            -> &r0,
            -> (combination.product
              0%bit 1%nat0_fast Nat.Fast.Unity 10%b
              0%bit
              (((scale (&ex \sub &k \sub &k)) \into \Nat0.Fast)
                \mul (&b \into \Nat0.Fast))%nat0_fast
              (Nat.Fast.Unity \mul Nat.Fast.Unity) (&k \add &k))
            in |- *.
          ipso
            (distance.rescaling
              0%bit ((scale (&ex \sub &k \sub &k) \mul &b)%nat_fast \into \Nat0.Fast)
              Nat.Fast.Unity 10%b (&k \add &k)).
        }
        lemma square
          : ((&r \add &w) \mul (&r \add &w))
            = value 0%bit
                (100%nat0_fast \mul (&u \mul &u))%nat0_fast Nat.Fast.Unity
                (&k \add &k).
        {
          leibniz
            -> &total,
            -> (combination.product
              &s (10%nat0_fast \mul &u)%nat0_fast Nat.Fast.Unity &k
              &s (10%nat0_fast \mul &u)%nat0_fast Nat.Fast.Unity &k),
            -> (Bit.Law.xor.irreflexivity &s),
            -> (multiplication_interchange
              10%nat0_fast &u 10%nat0_fast &u)
            in |- *.
          quod idem est.
        }
        lemma unfolded
          : root.square &m &x
            = match Nat0.Fast.root.square.nat.fast (scale (&ex \sub &k \sub &k) \mul &b)%nat_fast
              with
              | q \product Nat0.Fast.Zero => round &m 0%bit q Nat.Fast.Unity &k
              | q \product (Nat0.Fast.Positive _) =>
                  round &m 0%bit (10%nat0_fast \mul q \add 1)%nat0_fast
                    10%nat_fast &k
              end.
        {
          unfold root.square in |- *.
          leibniz &rx in |- *.
          quod idem est.
        }
        leibniz &unfolded in &hr.
        match (Nat0.Fast.root.square.nat.fast (scale (&ex \sub &k \sub &k) \mul &b)%nat_fast) with
        | q rho
        end |- c.
        match (Nat0.Fast.Law.radication.square.nat.fast.specification _ &q &rho &c) with
        | hq hb
        end.
        let proof cs
          := trans
            (congru
              Nat0.Fast.root.square,
              (Nat0.Fast.Law.conversion.from.nat.fast.computation
                (scale (&ex \sub &k \sub &k) \mul &b)%nat_fast)),
            &c.
        lemma bracket
          : \forsome (cc : \Rational) (A : \Nat0.Fast),
              (Rational.abs (cc \sub &r) <= Rational.abs (cc \sub &w))%q
              \Conjunction (cc \add cc) = value 0%bit A Nat.Fast.Unity &k
              \Conjunction (0 < A)%nat0_fast
              \Conjunction ((10%nat0_fast \mul &u <= A)%nat0_fast
                            -> (&u \mul &u
                              <= ((scale (&ex \sub &k \sub &k) \mul &b)%nat_fast \into \Nat0.Fast))%nat0_fast)
              \Conjunction ((A <= 10%nat0_fast \mul &u)%nat0_fast
                            -> (((scale (&ex \sub &k \sub &k) \mul &b)%nat_fast \into \Nat0.Fast)
                              <= &u \mul &u)%nat0_fast).
        {
          match &rho with | | p end.
          - lemma near
              : (Rational.abs (value 0%bit &q Nat.Fast.Unity &k \sub &r)%q
                <= Rational.abs (value 0%bit &q Nat.Fast.Unity &k \sub &w)%q)%q.
            {
              ipso (rounding.nearest &m 0%bit &q Nat.Fast.Unity &k &z &r &w &hr &hz).
            }
            exists (value 0%bit &q Nat.Fast.Unity &k), (&q \add &q).
            divide et impera.
            + ipso &near.
            + divide et impera.
              * ipso (combination.sum 0%bit &q &q Nat.Fast.Unity &k).
              * divide et impera.
                --  match &q with | | c' end.
                    ++  ex &hq quodlibet.
                    ++  ipso (positive_order_positivity (&c' \add &c')).
                --  divide et impera.
                    ++  intro le.
                        leibniz (symm (multiplication_left_doubling &q)) in &le.
                        let proof uq
                          := multiplication_left_order_cancellation
                            10%nat0_fast _ _
                              (positive_order_positivity 10%nat_fast) &le.
                        ipso
                          (modus aequans
                            (Nat0.Fast.Law.radication.square.characterization
                              ((scale (&ex \sub &k \sub &k) \mul &b)%nat_fast \into \Nat0.Fast)
                              &q 0%nat0_fast &u &cs),
                            &uq).
                    ++  intro le.
                        leibniz (symm (multiplication_left_doubling &q)) in &le.
                        let proof qu
                          := multiplication_left_order_cancellation
                            10%nat0_fast _ _
                              (positive_order_positivity 10%nat_fast) &le.
                        match &qu with | same | less end.
                        **  match (Nat0.Fast.Law.addition.identity (&q \mul &q)) with | _ i end.
                            leibniz
                              -> &i,
                              -> &same
                              in &hq.
                            leibniz
                              -> (Nat0.Fast.Law.conversion.from.nat.fast.computation
                                (scale (&ex \sub &k \sub &k) \mul &b)%nat_fast),
                              -> (symm &hq)
                              in |- *.
                            ipso (Closure.Reflexive.Law.reflexivity _).
                        **  lemma beyond
                              : (((scale (&ex \sub &k \sub &k) \mul &b)%nat_fast \into \Nat0.Fast)
                                < &u \mul &u)%nat0_fast.
                            {
                              match
                                (Ordered.trichotomy
                                  ((scale (&ex \sub &k \sub &k) \mul &b)%nat_fast \into \Nat0.Fast)
                                  (&u \mul &u))
                                with | under | others end.
                              - ipso &under.
                              - lemma within
                                  : (&u \mul &u
                                    <= ((scale (&ex \sub &k \sub &k) \mul &b)%nat_fast
                                      \into \Nat0.Fast))%nat0_fast.
                                {
                                  match &others with | level | over end.
                                  - leibniz &level in |- *.
                                    ipso (Closure.Reflexive.Law.reflexivity _).
                                  - ipso (Closure.Reflexive.Law.inclusion _ _ &over).
                                }
                                let proof uq
                                  := modus aequans
                                    (Nat0.Fast.Law.radication.square.characterization
                                      ((scale (&ex \sub &k \sub &k) \mul &b)%nat_fast
                                        \into \Nat0.Fast)
                                      &q 0%nat0_fast &u &cs),
                                    &within.
                                ex
                                  (order_strict_irreflexivity _
                                    (Closure.Reflexive.Law.right.absorption &less &uq))
                                  quodlibet.
                            }
                            ipso (Closure.Reflexive.Law.inclusion _ _ &beyond).
          - leibniz (symm (Nat0.Fast.Law.conversion.from.nat.fast.computation &p)) in &cs.
            lemma near
              : (Rational.abs
                  (value 0%bit (10%nat0_fast \mul &q \add 1)%nat0_fast 10%nat_fast
                    &k
                    \sub &r)%q
                <= Rational.abs
                  (value 0%bit (10%nat0_fast \mul &q \add 1)%nat0_fast 10%nat_fast
                    &k
                    \sub &w)%q)%q.
            {
              ipso
                (rounding.nearest
                  &m 0%bit (10%nat0_fast \mul &q \add 1)%nat0_fast 10%nat_fast &k
                  &z &r &w &hr &hz).
            }
            exists
              (value 0%bit (10%nat0_fast \mul &q \add 1)%nat0_fast 10%nat_fast
                &k),
              (10%nat0_fast \mul &q \add 1)%nat0_fast.
            divide et impera.
            + ipso &near.
            + divide et impera.
              * let proof doubled
                  := combination.sum
                    0%bit (10%nat0_fast \mul &q \add 1)%nat0_fast
                    (10%nat0_fast \mul &q \add 1)%nat0_fast 10%nat_fast &k.
                let proof spread
                  := distance.expansion
                    0%bit (10%nat0_fast \mul &q \add 1)%nat0_fast Nat.Fast.Unity
                      &k
                    10%nat_fast.
                leibniz
                  -> (Nat0.Fast.Law.conversion.from.nat.fast.computation 10%nat_fast),
                  -> (Nat0.Fast.Law.multiplication.commutativity
                    (10%nat0_fast \mul &q \add 1)%nat0_fast
                    10%nat0_fast),
                  -> (multiplication_left_doubling
                    (10%nat0_fast \mul &q \add 1)%nat0_fast)
                  in &spread.
                ipso (trans &doubled, (symm &spread)).
              * divide et impera.
                --  leibniz
                  (symm
                    (incrementation_specification
                      (10%nat0_fast \mul &q)%nat0_fast))
                  in |- *.
                    ipso (incrementation_order_positivity _).
                --  divide et impera.
                    ++  intro le.
                        lemma uq : (&u <= &q)%nat0_fast.
                        {
                          match
                            (Ordered.trichotomy &u &q)
                            : Disjunction with
                          | introduction_left lt | introduction_right rest5
                          end.
                          - ipso (Closure.Reflexive.Law.inclusion _ _ &lt).
                          - match &rest5 with | same | gt end.
                            + leibniz &same in |- *.
                              ipso (Closure.Reflexive.Law.reflexivity _).
                            + let proof next := order_succession _ _ &gt.
                              let proof wide
                                := multiplication_left_order_monotonicity
                                  10%nat0_fast _ _ &next.
                              match
                                (Nat0.Fast.Law.multiplication.distributivity.over.addition
                                  10%nat0_fast &q 1%nat0_fast)
                                with | spread _ end.
                              match
                                (Nat0.Fast.Law.multiplication.identity
                                  10%nat0_fast)
                                with | _ unit end.
                              leibniz
                                -> &spread,
                                -> &unit
                                in &wide.
                              lemma gap : (1 < 10%nat0_fast)%nat0_fast.
                              {
                                unfold Nat0.Fast.LessThan in |- *.
                                exists Nat.Fast.Unity.
                                quod idem est.
                              }
                              let proof wider
                                := addition_order_strict_monotonicity
                                  (10%nat0_fast \mul &q)%nat0_fast _
                                  (10%nat0_fast \mul &q)%nat0_fast _
                                  (Closure.Reflexive.Law.reflexivity _) &gap.
                              let proof loop
                                := Closure.Reflexive.Law.right.absorption
                                  (Closure.Reflexive.Law.right.absorption &wider &wide) &le.
                              ex (order_strict_irreflexivity _ &loop) quodlibet.
                        }
                        ipso
                          (modus aequans
                            (Nat0.Fast.Law.radication.square.characterization
                              ((scale (&ex \sub &k \sub &k) \mul &b)%nat_fast \into \Nat0.Fast)
                              &q (&p \into \Nat0.Fast) &u &cs),
                            &uq).
                    ++  intro le.
                        lemma step
                          : (10%nat0_fast \mul &q
                            < 10%nat0_fast \mul &q \add 1)%nat0_fast.
                        {
                          unfold Nat0.Fast.LessThan in |- *.
                          exists Nat.Fast.Unity.
                          quod idem est.
                        }
                        let proof qu
                          := multiplication_left_order_strict_cancellation _ _ _
                            (Closure.Reflexive.Law.right.absorption &step &le).
                        lemma beyond
                          : (((scale (&ex \sub &k \sub &k) \mul &b)%nat_fast \into \Nat0.Fast)
                            < &u \mul &u)%nat0_fast.
                        {
                          match
                            (Ordered.trichotomy
                              ((scale (&ex \sub &k \sub &k) \mul &b)%nat_fast \into \Nat0.Fast)
                              (&u \mul &u))
                            with | under | others end.
                          - ipso &under.
                          - lemma within
                              : (&u \mul &u
                                <= ((scale (&ex \sub &k \sub &k) \mul &b)%nat_fast
                                  \into \Nat0.Fast))%nat0_fast.
                            {
                              match &others with | level | over end.
                              - leibniz &level in |- *.
                                ipso (Closure.Reflexive.Law.reflexivity _).
                              - ipso (Closure.Reflexive.Law.inclusion _ _ &over).
                            }
                            let proof uq
                              := modus aequans
                                (Nat0.Fast.Law.radication.square.characterization
                                  ((scale (&ex \sub &k \sub &k) \mul &b)%nat_fast
                                    \into \Nat0.Fast)
                                  &q (&p \into \Nat0.Fast) &u &cs),
                                &within.
                            ex
                              (order_strict_irreflexivity _
                                (Closure.Reflexive.Law.right.absorption &qu &uq))
                              quodlibet.
                        }
                        ipso (Closure.Reflexive.Law.inclusion _ _ &beyond).
        }
        match &bracket with | cc rest5 end.
        match &rest5 with | A rest6 end.
        match &rest6 with | near rest7 end.
        match &rest7 with | twice rest8 end.
        match &rest8 with | pos rest9 end.
        match &rest9 with | lower upper end.
        match (nearness.midpoint &cc &r &w &near) with | left right end.
        divide et impera.
        --  intro lt.
            let proof mid := &left &lt.
            leibniz
              -> &total,
              -> &twice
              in &mid.
            match &s with | | end.
            ++  let proof le := &reading _ _ _ &mid.
                let proof sq := multiplication_left_order_monotonicity
                  100%nat0_fast _ _ (&lower &le).
                leibniz
                  -> &square,
                  -> &four
                  in |- *.
                ipso (_ \disj (&compare _ _ _ &sq)).
            ++  match &u with | | c' end.
                **  leibniz
                      -> &square,
                      -> &four
                      in |- *.
                    let proof zero
                      := value.zero
                        0%bit Nat.Fast.Unity (&k \add &k).
                    let proof nonnegative
                      := distance.nonnegativity
                        (100%nat0_fast
                          \mul ((scale (&ex \sub &k \sub &k) \mul &b)%nat_fast \into \Nat0.Fast)
                        )%nat0_fast
                        Nat.Fast.Unity (&k \add &k).
                    leibniz (symm &zero) in &nonnegative.
                    disj _, &nonnegative.
                **  leibniz &total in |- *.
                    ipso ((value.negativity (10 \mul &c')%nat_fast Nat.Fast.Unity &k) \disj _).
        --  intro gt.
            let proof mid := &right &gt.
            leibniz
              -> &total,
              -> &twice
              in &mid.
            match &s with | | end.
            ++  let proof le := &reading _ _ _ &mid.
                let proof sq := multiplication_left_order_monotonicity
                  100%nat0_fast _ _ (&upper &le).
                leibniz
                  -> &square,
                  -> &four
                  in |- *.
                ipso (&compare _ _ _ &sq).
            ++  match &A with | | a' end.
                **  ex (order_strict_irreflexivity _ &pos) quodlibet.
                **  let proof above := value.positivity &a' Nat.Fast.Unity &k.
                    let proof up := Closure.Reflexive.Law.right.absorption &above &mid.
                    match &u with | | c' end.
                    --- let proof zero
                          : value 1%bit 0%nat0_fast Nat.Fast.Unity &k = Rational.Zero
                          := value.zero 1%bit Nat.Fast.Unity &k.
                        match (Nat0.Fast.Law.multiplication.annihilativity 10%nat0_fast)
                          with | _ nought end.
                        leibniz
                          -> &nought,
                          -> &zero
                          in &up.
                        ex
                          (Ordered.irreflexivity _ &up)
                          quodlibet.
                    --- let proof under
                      := value.negativity (10 \mul &c')%nat_fast Nat.Fast.Unity &k.
                        let proof loop := Rational.Law.order.strict.transitivity _ _ _ &up &under.
                        ex
                          (Ordered.irreflexivity _ &loop)
                          quodlibet.
      * let proof neg := value.negativity &b Nat.Fast.Unity &ex.
        leibniz (symm &wx) in &hn.
        ex
          (Ordered.irreflexivity _
            (Closure.Reflexive.Law.right.absorption &neg &hn))
          quodlibet.
Qed.

End square. (* IEEE754.Model.Law.radication.square *)

End radication. (* IEEE754.Model.Law.radication *)

Module equality. (* IEEE754.Model.Law.equality *)

(* IEEE754.Model.Law.equality.specification *)
Theorem specification
  : \forall (x : T) (y : T),
      equal_to x y
      = match field.sign (x \into F.Bits), field.sign (y \into F.Bits) with
        | Bit.Zero, Bit.Zero =>
            (((field.exponent (x \into F.Bits)) \product (field.significand.trailing (x \into F.Bits)))
              == ((field.exponent (y \into F.Bits))
                \product (field.significand.trailing (y \into F.Bits))))
        | Bit.One, Bit.One =>
            (((field.exponent (y \into F.Bits)) \product (field.significand.trailing (y \into F.Bits)))
              == ((field.exponent (x \into F.Bits))
                \product (field.significand.trailing (x \into F.Bits))))
        | Bit.Zero, Bit.One => false
        | Bit.One, Bit.Zero => false
        end.
Proof.
  intros x y.
  quod idem est.
Qed.

(* Two values of one sign whose exponents and trailing significands agree have
 * the same bits, and so are the same value.
 *)
(* IEEE754.Model.Law.equality.fields *)
#[local]
Lemma fields
  : \forall (x : T) (y : T),
      field.sign (x \into F.Bits) = field.sign (y \into F.Bits)
      -> ((field.exponent (x \into F.Bits)) \product
          (field.significand.trailing (x \into F.Bits)))
        = ((field.exponent (y \into F.Bits)) \product
          (field.significand.trailing (y \into F.Bits)))
      -> x = y.
Proof.
  intros x y s f.
  match (Product.Law.introduction.injectivity &f) : Conjunction with | introduction ee et end.
  lemma bits : (&x \into F.Bits) = (&y \into F.Bits).
  {
    let proof sx := assembly.section (&x \into F.Bits).
    let proof sy := assembly.section (&y \into F.Bits).
    leibniz
      -> &s,
      -> &ee,
      -> &et
      in &sx.
    ipso (trans (symm &sx), &sy).
  }
  leibniz?
    (conversion.bits.section &x),
    (conversion.bits.section &y),
    &bits
    in |- *.
  quod idem est.
Qed.

(* IEEE754.Model.Law.equality.reflection *)
Theorem reflection : \forall (x : T) (y : T), equal_to x y = true \Biconditional x = y.
Proof.
  intros x y.
  divide et impera.
  - intro e.
    leibniz (equality.specification &x &y) in &e.
    match (field.sign (&x \into F.Bits)) : Bit with | Zero | One end |- sx;
      match (field.sign (&y \into F.Bits)) : Bit with | Zero | One end |- sy.
    + let proof same := modus aequans (Setoid.Decidable.reflection _ _), &e.
      ipso (equality.fields &x &y (trans &sx, (symm &sy)) &same).
    + ex &e quodlibet.
    + ex &e quodlibet.
    + let proof same := modus aequans (Setoid.Decidable.reflection _ _), &e.
      ipso (equality.fields &x &y (trans &sx, (symm &sy)) (symm &same)).
  - intro e.
    leibniz &e in |- *.
    unfold equal_to in |- *.
    match (field.sign (&y \into F.Bits)) : Bit with | Zero | One end;
      ipso (Setoid.Decidable.Law.equality.reflexivity _).
Qed.

End equality. (* IEEE754.Model.Law.equality *)

Module field. (* IEEE754.Model.Law.field *)

Module significand. (* IEEE754.Model.Law.field.significand *)

Module trailing. (* IEEE754.Model.Law.field.significand.trailing *)

(* IEEE754.Model.Law.field.significand.trailing.specification *)
Theorem specification
  : \forall (b : F.Bits),
      field.significand.trailing b
      = (F.convert.into.nat0.fast b \modulo (10 \pow F.width.significand.trailing)%nat_fast)%nat0_fast.
Proof.
  intro b.
  quod idem est.
Qed.

End trailing. (* IEEE754.Model.Law.field.significand.trailing *)

End significand. (* IEEE754.Model.Law.field.significand *)

End field. (* IEEE754.Model.Law.field *)

Module zero. (* IEEE754.Model.Law.zero *)

Module positive. (* IEEE754.Model.Law.zero.positive *)

(* IEEE754.Model.Law.zero.positive.specification *)
Theorem specification : zero.positive = (Representation.Zero 0%bit) \into T.
Proof.
  quod idem est.
Qed.

End positive. (* IEEE754.Model.Law.zero.positive *)

Module negative. (* IEEE754.Model.Law.zero.negative *)

(* IEEE754.Model.Law.zero.negative.specification *)
Theorem specification : zero.negative = (Representation.Zero 1%bit) \into T.
Proof.
  quod idem est.
Qed.

End negative. (* IEEE754.Model.Law.zero.negative *)

End zero. (* IEEE754.Model.Law.zero *)

Module infinity. (* IEEE754.Model.Law.infinity *)

Module positive. (* IEEE754.Model.Law.infinity.positive *)

(* IEEE754.Model.Law.infinity.positive.specification *)
Theorem specification : infinity.positive = (Representation.Infinity 0%bit) \into T.
Proof.
  quod idem est.
Qed.

End positive. (* IEEE754.Model.Law.infinity.positive *)

Module negative. (* IEEE754.Model.Law.infinity.negative *)

(* IEEE754.Model.Law.infinity.negative.specification *)
Theorem specification : infinity.negative = (Representation.Infinity 1%bit) \into T.
Proof.
  quod idem est.
Qed.

End negative. (* IEEE754.Model.Law.infinity.negative *)

End infinity. (* IEEE754.Model.Law.infinity *)

Module comparison. (* IEEE754.Model.Law.comparison *)

Module reading. (* IEEE754.Model.Law.comparison.reading *)

(* A zero is its sign over an exponent field and a trailing significand of 0. *)
(* IEEE754.Model.Law.comparison.reading.zero *)
#[local]
Lemma zero
  : \forall (x : T) (s : Bit),
      (x \into Representation) = Representation.Zero s
      -> field.sign (x \into F.Bits) = s
        \Conjunction field.exponent (x \into F.Bits) = 0%nat0_fast
        \Conjunction field.significand.trailing (x \into F.Bits) = 0%nat0_fast.
Proof.
  intros x s h.
  let proof back := conversion.representation.section &x.
  leibniz &h in &back.
  leibniz (symm &back) in |- *.
  ipso
    (assembly.retraction &s 0%nat0_fast 0%nat0_fast
      (positive_order_positivity _) (positive_order_positivity _)).
Qed.

(* A finite number decodes from its fields: an exponent field of 0 holds the
 * significand itself at the least exponent, a positive one, below all ones,
 * adds the leading bit and the exponent less the bias.
 *)
(* IEEE754.Model.Law.comparison.reading.finite *)
#[local]
Lemma finite
  : \forall (x : T) (s : Bit) (m : \Nat0.Fast) (e : Bin.Signed)
      (a : Assert (Representation.test.bounds.normal m e
                    \or Representation.test.bounds.subnormal m e)),
      (x \into Representation) = Representation.Finite s m e a
      -> field.sign (x \into F.Bits) = s
        \Conjunction ((field.exponent (x \into F.Bits) = 0%nat0_fast
                        \Conjunction m = field.significand.trailing (x \into F.Bits)
                        \Conjunction e
                          = (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed)))
                      \Disjunction (\forsome (p : \Nat.Fast),
                                      field.exponent (x \into F.Bits) = (p \into \Nat0.Fast)
                                      \Conjunction (p <=> (F.bias :: 1)%nat_fast) = Comparison.Less
                                      \Conjunction m
                                                    = (field.significand.trailing
                                                      (x \into F.Bits)
                                                      \add ((10 \pow F.width.significand.trailing)%nat_fast
                                                        \into \Nat0.Fast))%nat0_fast
                                      \Conjunction e
                                        = (((p \into \Nat0.Fast) \into Bin.Signed)
                                          \sub (F.bias \into Bin.Signed)
                                          \sub (F.width.significand.trailing \into Bin.Signed)))).
Proof.
  lemma injectivity
    : \forall (s1 : Bit) (m1 : \Nat0.Fast) (e1 : Bin.Signed)
        (a1 : Assert (Representation.test.bounds.normal m1 e1
                      \or Representation.test.bounds.subnormal m1 e1))
        (s2 : Bit) (m2 : \Nat0.Fast) (e2 : Bin.Signed)
        (a2 : Assert (Representation.test.bounds.normal m2 e2
                      \or Representation.test.bounds.subnormal m2 e2)),
        Representation.Finite s1 m1 e1 a1 = Representation.Finite s2 m2 e2 a2
        -> s1 = s2 \Conjunction m1 = m2 \Conjunction e1 = e2.
  {
    intros s1 m1 e1 a1 s2 m2 e2 a2 h.
    divide et impera.
    - congru
        (\fun (r : Representation) .
          match r with | Representation.Finite s _ _ _ => s | _ => &s1 end),
        &h |- f.
      ipso &f.
    - divide et impera.
      + congru
          (\fun (r : Representation) .
            match r with | Representation.Finite _ m _ _ => m | _ => &m1 end),
          &h |- f.
        ipso &f.
      + congru
          (\fun (r : Representation) .
            match r with | Representation.Finite _ _ e _ => e | _ => &e1 end),
          &h |- f.
        ipso &f.
  }
  intros x s m e a h.
  leibniz (Model.Law.conversion.into.representation.computation &x) in &h.
  leibniz
    (decoding.specification
      (field.sign (&x \into F.Bits)) (field.exponent (&x \into F.Bits))
      (field.significand.trailing (&x \into F.Bits)))
    in &h.
  match (field.exponent (&x \into F.Bits)) with | | p end.
  - match (field.significand.trailing (&x \into F.Bits)) with | | q end.
    + ex &h quodlibet.
    + match (option_unwrapping_or_guard _ _ _ _ _ &h) with | z | w end.
      * ex &z quodlibet.
      * match &w with | g k end.
        match (&injectivity _ _ _ _ _ _ _ _ &k) with | es rest end.
        match &rest with | em ee end.
        ipso (&es \conj (((refl _) \conj ((symm &em) \conj (symm &ee))) \disj _)).
  - match (&p <=> (F.bias :: 1)%nat_fast) with | Less | Equal | Greater end |- c.
    + match (option_unwrapping_or_guard _ _ _ _ _ &h) with | z | w end.
      * ex &z quodlibet.
      * match &w with | g k end.
        match (&injectivity _ _ _ _ _ _ _ _ &k) with | es rest end.
        match &rest with | em ee end.
        ipso
          (&es \conj
            (_ \disj
              (Exists.introduction &p
                ((refl _) \conj (&c \conj ((symm &em) \conj (symm &ee))))))).
    + match (field.significand.trailing (&x \into F.Bits)) with | | q end.
      * ex &h quodlibet.
      * match (option_unwrapping_or_guard _ _ _ _ _ &h) with | z | w end.
        -- ex &z quodlibet.
        --
          match &w with | g k end.
          ex &k quodlibet.
    + match (field.significand.trailing (&x \into F.Bits)) with | | q end.
      * ex &h quodlibet.
      * match (option_unwrapping_or_guard _ _ _ _ _ &h) with | z | w end.
        -- ex &z quodlibet.
        --
          match &w with | g k end.
          ex &k quodlibet.
Qed.

(* A NaN decodes from an exponent field of all ones, or more, and a trailing
 * significand that is its payload.
 *)
(* IEEE754.Model.Law.comparison.reading.nan *)
#[local]
Lemma nan
  : \forall (x : T) (s : Bit) (n : \Nat0.Fast) (a : Assert (Representation.test.bounds.payload n)),
      (x \into Representation) = Representation.NaN s n a
      -> field.sign (x \into F.Bits) = s
        \Conjunction field.significand.trailing (x \into F.Bits) = n
        \Conjunction \forsome (q : \Nat.Fast),
                      field.exponent (x \into F.Bits) = (q \into \Nat0.Fast)
                      \Conjunction (\neg ((q <=> (F.bias :: 1)%nat_fast) = Comparison.Less)).
Proof.
  lemma injectivity
    : \forall (s1 : Bit) (n1 : \Nat0.Fast) (a1 : Assert (Representation.test.bounds.payload n1))
        (s2 : Bit) (n2 : \Nat0.Fast) (a2 : Assert (Representation.test.bounds.payload n2)),
        Representation.NaN s1 n1 a1 = Representation.NaN s2 n2 a2 -> s1 = s2 \Conjunction n1 = n2.
  {
    intros s1 n1 a1 s2 n2 a2 h.
    divide et impera.
    - congru
        (\fun (r : Representation) . match r with | Representation.NaN s _ _ => s | _ => &s1 end),
        &h |- f.
      ipso &f.
    - congru
        (\fun (r : Representation) . match r with | Representation.NaN _ n _ => n | _ => &n1 end),
        &h |- f.
      ipso &f.
  }
  intros x s n a h.
  leibniz (Model.Law.conversion.into.representation.computation &x) in &h.
  leibniz
    (decoding.specification
      (field.sign (&x \into F.Bits)) (field.exponent (&x \into F.Bits))
      (field.significand.trailing (&x \into F.Bits)))
    in &h.
  match (field.exponent (&x \into F.Bits)) with | | p end |- eE.
  - match (field.significand.trailing (&x \into F.Bits)) with | | q end.
    + ex &h quodlibet.
    + match (option_unwrapping_or_guard _ _ _ _ _ &h) with | z | w end.
      * ex &z quodlibet.
      * match &w with | g k end.
        ex &k quodlibet.
  - match (&p <=> (F.bias :: 1)%nat_fast) with | Less | Equal | Greater end |- c.
    + match (option_unwrapping_or_guard _ _ _ _ _ &h) with | z | w end.
      * ex &z quodlibet.
      * match &w with | g k end.
        ex &k quodlibet.
    + match (field.significand.trailing (&x \into F.Bits)) with | | q end |- eT.
      * ex &h quodlibet.
      * match (option_unwrapping_or_guard _ _ _ _ _ &h) with | z | w end.
        -- ex &z quodlibet.
        --
          match &w with | g k end.
          match (&injectivity _ _ _ _ _ _ &k) with | es en end.
          lemma differs : \neg ((&p <=> (F.bias :: 1)%nat_fast) = Comparison.Less).
          {
            intro l.
            leibniz &c in &l.
            ex &l quodlibet.
          }
          ipso
            (&es \conj
              (&en \conj (Exists.introduction &p ((refl _) \conj &differs)))).
    + match (field.significand.trailing (&x \into F.Bits)) with | | q end |- eT.
      * ex &h quodlibet.
      * match (option_unwrapping_or_guard _ _ _ _ _ &h) with | z | w end.
        -- ex &z quodlibet.
        --
          match &w with | g k end.
          match (&injectivity _ _ _ _ _ _ &k) with | es en end.
          lemma differs : \neg ((&p <=> (F.bias :: 1)%nat_fast) = Comparison.Less).
          {
            intro l.
            leibniz &c in &l.
            ex &l quodlibet.
          }
          ipso
            (&es \conj
              (&en \conj (Exists.introduction &p ((refl _) \conj &differs)))).
Qed.

(* An infinity is its sign over an exponent field of all ones and a trailing
 * significand of 0.
 *)
(* IEEE754.Model.Law.comparison.reading.infinity *)
#[local]
Lemma infinity
  : \forall (s : Bit),
      field.sign (((Representation.Infinity s) \into T) \into F.Bits) = s
      \Conjunction field.exponent
                    (((Representation.Infinity s) \into T) \into F.Bits)
                    = ((F.bias :: 1)%nat_fast \into \Nat0.Fast)
      \Conjunction field.significand.trailing
                    (((Representation.Infinity s) \into T) \into F.Bits)
                    = 0%nat0_fast.
Proof.
  lemma ones
    : (((F.bias :: 1)%nat_fast \into \Nat0.Fast)
      < ((10 \pow F.width.exponent)%nat_fast \into \Nat0.Fast))%nat0_fast.
  {
    unfold Nat0.Fast.LessThan in |- *.
    exists Nat.Fast.Unity.
    leibniz (symm F.Law.bias.specification) in |- *.
    lemma step : ((F.bias :: 1) \add Nat.Fast.Unity = 10 \mul (\increment F.bias))%nat_fast.
    {
      leibniz (symm (nat_fast_incrementation_specification (F.bias :: 1)%nat_fast)) in |- *.
      quod idem est.
    }
    ipso (congru (\into \Nat0.Fast), &step).
  }
  intro s.
  ipso
    (assembly.retraction &s ((F.bias :: 1)%nat_fast \into \Nat0.Fast) 0%nat0_fast
      &ones (positive_order_positivity _)).
Qed.

End reading. (* IEEE754.Model.Law.comparison.reading *)

Module magnitude. (* IEEE754.Model.Law.comparison.magnitude *)

(* The magnitudes of two finite numbers compare as their fields do, the
 * biased exponent first, then the trailing significand: an exponent field of
 * 0 holds a zero or a subnormal at the least exponent, a positive one a normal
 * value with its leading bit, and every normal value exceeds every subnormal.
 *)
(* IEEE754.Model.Law.comparison.magnitude.order *)
#[local]
Lemma order
  : \forall (E1 : \Nat0.Fast) (T1 : \Nat0.Fast) (q1 : \Rational)
      (E2 : \Nat0.Fast) (T2 : \Nat0.Fast) (q2 : \Rational),
      (T1 < ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))%nat0_fast
      -> (E1 = 0%nat0_fast
          \Conjunction q1
                        = value 0%bit T1 Nat.Fast.Unity
                            (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed)))
        \Disjunction (\forsome (p : \Nat.Fast),
                        E1 = (p \into \Nat0.Fast)
                        \Conjunction q1
                                      = value 0%bit
                                          (T1
                                            \add ((10 \pow F.width.significand.trailing)%nat_fast
                                              \into \Nat0.Fast))%nat0_fast
                                          Nat.Fast.Unity
                                          (((p \into \Nat0.Fast) \into Bin.Signed)
                                            \sub (F.bias \into Bin.Signed)
                                            \sub (F.width.significand.trailing \into Bin.Signed)))
      -> (E2 = 0%nat0_fast
          \Conjunction q2
                        = value 0%bit T2 Nat.Fast.Unity
                            (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed)))
        \Disjunction (\forsome (p : \Nat.Fast),
                        E2 = (p \into \Nat0.Fast)
                        \Conjunction q2
                                      = value 0%bit
                                          (T2
                                            \add ((10 \pow F.width.significand.trailing)%nat_fast
                                              \into \Nat0.Fast))%nat0_fast
                                          Nat.Fast.Unity
                                          (((p \into \Nat0.Fast) \into Bin.Signed)
                                            \sub (F.bias \into Bin.Signed)
                                            \sub (F.width.significand.trailing \into Bin.Signed)))
      -> Product.Precedes Nat0.Fast.LessThan Nat0.Fast.LessThan (E1 \product T1) (E2 \product T2)
      -> (q1 < q2)%q.
Proof.
  lemma integer_rearrangement
    : \forall (a : \Integer) (b : \Integer) (c : \Integer),
        ((a \sub b) \sub c = a \add ((0 \sub b) \sub c))%z.
  {
    intros a b c.
    leibniz
      -> (Integer.Law.subtraction.specification (&a \sub &b) &c),
      -> (Integer.Law.subtraction.specification &a &b),
      -> (Integer.Law.subtraction.specification (0 \sub &b)%z &c),
      -> (Integer.Law.subtraction.specification 0%z &b),
      -> (Integer.Law.addition.left.identity (\negate &b)),
      -> (Integer.Law.addition.associativity &a (\negate &b) (\negate &c))
      in |- *.
    quod idem est.
  }
  lemma signed_rearrangement
    : \forall (a : Bin.Signed) (b : Bin.Signed) (c : Bin.Signed),
        ((a \sub b) \sub c = a \add ((0 \sub b) \sub c))%b.
  {
    intros a b c.
    mutatis mutandis (Bin.Signed -> \Integer) in |- *.
    ipso (&integer_rearrangement _ _ _).
  }
  lemma integer_regrouping
    : \forall (a : \Integer) (b : \Integer) (c : \Integer) (d : \Integer),
        ((a \sub c) \sub d = (a \sub b) \add ((b \sub c) \sub d)).
  {
    intros a b c d.
    leibniz?
      (Integer.Law.subtraction.specification (&a \sub &c) &d),
      (Integer.Law.subtraction.specification &a &c),
      (Integer.Law.subtraction.specification (&b \sub &c) &d),
      (Integer.Law.subtraction.specification &b &c),
      (Integer.Law.subtraction.specification &a &b),
      (Integer.Law.addition.associativity &a (\negate &c) (\negate &d)),
      (Integer.Law.addition.associativity &b (\negate &c) (\negate &d)),
      (Integer.Law.addition.associativity
        &a (\negate &b) (&b \add ((\negate &c) \add (\negate) &d))),
      (Integer.Law.addition.associativity
          (\negate &b) &b ((\negate &c) \add (\negate) &d)),
      (Integer.Law.addition.left.inverse &b),
      (Integer.Law.addition.left.identity ((\negate &c) \add (\negate) &d))
      in |- *.
    quod idem est.
  }
  lemma signed_regrouping
    : \forall (a : Bin.Signed) (b : Bin.Signed) (c : Bin.Signed) (d : Bin.Signed),
        ((a \sub c) \sub d = (a \sub b) \add ((b \sub c) \sub d)).
  {
    intros a b c d.
    mutatis mutandis (Bin.Signed -> \Integer) in |- *.
    ipso (&integer_regrouping _ _ _ _).
  }
  lemma power
    : \forall (r : \Nat.Fast),
        (10%nat0_fast <= ((10 \pow r)%nat_fast \into \Nat0.Fast))%nat0_fast.
  {
    intro r.
    leibniz
      (Nat0.Fast.Law.conversion.from.nat.fast.computation (10 \pow &r)%nat_fast)
      in |- *.
    mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
    let proof w
      := Nat.Law.exponentiation.order.extensivity
          (Nat.append.bit false Nat.One) (&r \into \Nat).
    match &w with | same | less end.
    - leibniz (symm &same) in |- *.
      ipso (Closure.Reflexive.Law.reflexivity _).
    - ipso
        (Closure.Reflexive.Law.inclusion _ _
          (modus aequans (Nat0.Law.positive.order.embedding _ _), &less)).
  }
  lemma identity
    : \forall (n : \Nat0.Fast), (n \mul 1%nat0_fast = n).
  {
    intro n.
    match (Nat0.Fast.Law.multiplication.identity &n) with | _ right end.
    ipso &right.
  }
  lemma doubled
    : \forall (t : \Nat0.Fast) (x : \Nat0.Fast),
        (t < x -> t \add x < 10%nat0_fast \mul x)%nat0_fast.
  {
    intros t x h.
    leibniz
      -> (multiplication_left_doubling &x),
      -> (Nat0.Fast.Law.addition.commutativity &t &x)
      in |- *.
    ipso (addition_order_strict_monotonicity &x &t &x &x (Closure.Reflexive.Law.reflexivity &x) &h).
  }
  lemma widened
    : \forall (r : \Nat.Fast) (x : \Nat0.Fast) (y : \Nat0.Fast),
        (x <= y
        -> 10%nat0_fast \mul x
            <= ((10 \pow r)%nat_fast \into \Nat0.Fast) \mul y)%nat0_fast.
  {
    intros r x y h.
    let proof a := multiplication_left_order_monotonicity 10%nat0_fast _ _ &h.
    let proof b := multiplication_left_order_monotonicity &y _ _ (&power &r).
    leibniz
      -> (Nat0.Fast.Law.multiplication.commutativity &y 10%nat0_fast),
      -> (Nat0.Fast.Law.multiplication.commutativity &y ((10 \pow &r)%nat_fast \into \Nat0.Fast))
      in &b.
    ipso (Closure.Reflexive.Law.transitivity _ _ _ &a &b).
  }
  intros E1 T1 q1 E2 T2 q2 bound h1 h2 c.
  leibniz
    -> (Product.Law.order.strict.specification Nat0.Fast.LessThan Nat0.Fast.LessThan
      (&E1 \product &T1) (&E2 \product &T2)),
    -> (Product.Law.projection.first &E1 &T1),
    -> (Product.Law.projection.first &E2 &T2),
    -> (Product.Law.projection.second &E1 &T1),
    -> (Product.Law.projection.second &E2 &T2)
    in &c.
  match &c : Disjunction with | introduction_left less | introduction_right rest end.
  - match &h1 : Disjunction with | introduction_left z1 | introduction_right n1 end;
      match &h2 : Disjunction with | introduction_left z2 | introduction_right n2 end.
    + match &z1 with | e1 r1 end.
      match &z2 with | e2 r2 end.
      leibniz
        -> &e1,
        -> &e2
        in &less.
      ex (order_strict_irreflexivity _ &less) quodlibet.
    + match &z1 with | e1 r1 end.
      match &n2 with | p rest end.
      match &rest with | e2 r2 end.
      leibniz
        -> &r1,
        -> &r2
        in |- *.
      leibniz
        -> F.Law.exponent.minimum.specification,
        -> F.Law.exponent.maximum.specification
        in |- *.
      leibniz
        -> (&signed_rearrangement
          1%b (F.bias \into Bin.Signed) (F.width.significand.trailing \into Bin.Signed)),
        -> (&signed_rearrangement
          ((&p \into \Nat0.Fast) \into Bin.Signed)
          (F.bias \into Bin.Signed)
          (F.width.significand.trailing \into Bin.Signed)),
        -> (value.scaling &T1 Nat.Fast.Unity 1%b
          (0 \sub (F.bias \into Bin.Signed) \sub (F.width.significand.trailing \into Bin.Signed))%b),
        -> (value.scaling
          (&T2 \add ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))%nat0_fast
          Nat.Fast.Unity ((&p \into \Nat0.Fast) \into Bin.Signed)
            (0 \sub (F.bias \into Bin.Signed) \sub (F.width.significand.trailing \into Bin.Signed))%b)
        in |- *.
      lemma key
        : (10%nat0_fast \mul &T1 \mul 1%nat0_fast
          < ((10 \pow &p)%nat_fast \into \Nat0.Fast)
              \mul (&T2 \add ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))
            \mul 1%nat0_fast)%nat0_fast.
      {
        leibniz
          -> (&identity (10%nat0_fast \mul &T1)%nat0_fast),
          -> (&identity
            (((10 \pow &p)%nat_fast \into \Nat0.Fast)
              \mul (&T2
                \add ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)))%nat0_fast)
          in |- *.
        let proof a
          := multiplication_left_order_strict_monotonicity
              10%nat0_fast _ _ (positive_order_positivity _) &bound.
        let proof b
          := &widened &p _ _
              (addition_right_order_extensivity &T2
                ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)).
        ipso (Closure.Reflexive.Law.right.absorption &a &b).
      }
      ipso
        (modus aequans
          (value.order
            (10%nat0_fast \mul &T1)%nat0_fast Nat.Fast.Unity
            (((10 \pow &p)%nat_fast \into \Nat0.Fast)
              \mul (&T2
                \add ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)))%nat0_fast
            Nat.Fast.Unity
              (0 \sub (F.bias \into Bin.Signed) \sub (F.width.significand.trailing \into Bin.Signed))%b),
          &key).
    + match &n1 with | p rest end.
      match &rest with | e1 r1 end.
      match &z2 with | e2 r2 end.
      leibniz
        -> &e1,
        -> &e2
        in &less.
      match &less with | d e end.
      ex &e quodlibet.
    + match &n1 with | p1 rest1 end.
      match &rest1 with | e1 r1 end.
      match &n2 with | p2 rest2 end.
      match &rest2 with | e2 r2 end.
      leibniz
        -> &e1,
        -> &e2
        in &less.
      leibniz
        -> &r1,
        -> &r2
        in |- *.
      leibniz
        (&signed_regrouping
          ((&p2 \into \Nat0.Fast) \into Bin.Signed) ((&p1 \into \Nat0.Fast) \into Bin.Signed)
          (F.bias \into Bin.Signed) (F.width.significand.trailing \into Bin.Signed))
        in |- *.
      let proof up := modus aequans (signed_order_embedding_preservation _ _), &less.
      let proof gap := modus aequans (signed_order_subtraction_positivity _ _), &up.
      leibniz
        (value.scaling
          (&T2 \add ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))%nat0_fast
          Nat.Fast.Unity
            (((&p2 \into \Nat0.Fast) \into Bin.Signed) \sub ((&p1 \into \Nat0.Fast) \into Bin.Signed))
          (((&p1 \into \Nat0.Fast) \into Bin.Signed)
            \sub (F.bias \into Bin.Signed)
            \sub (F.width.significand.trailing \into Bin.Signed)))
        in |- *.
      match ((((&p2 \into \Nat0.Fast) \into Bin.Signed) \sub ((&p1 \into \Nat0.Fast) \into Bin.Signed)))
        with
      | r
      |
      | r
      end.
      * ex
          (signed_order_strict_irreflexivity _
            (Bin.Signed.Law.order.strict.transitivity &gap (signed_order_sign_negativity &r)))
          quodlibet.
      * ex (signed_order_strict_irreflexivity _ &gap) quodlibet.
      * lemma key
          : ((&T1 \add ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))
              \mul 1%nat0_fast
            < ((10 \pow &r)%nat_fast \into \Nat0.Fast)
                \mul (&T2 \add ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))
              \mul 1%nat0_fast)%nat0_fast.
        {
          leibniz
            -> (&identity
              (&T1
                \add ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))%nat0_fast),
            -> (&identity
              (((10 \pow &r)%nat_fast \into \Nat0.Fast)
                \mul (&T2
                  \add ((10 \pow F.width.significand.trailing)%nat_fast
                    \into \Nat0.Fast)))%nat0_fast)
            in |- *.
          let proof a := &doubled _ _ &bound.
          let proof b
            := &widened &r _ _
                (addition_right_order_extensivity &T2
                  ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)).
          ipso (Closure.Reflexive.Law.right.absorption &a &b).
        }
        ipso
          (modus aequans
            (value.order
              (&T1
                \add ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))%nat0_fast
              Nat.Fast.Unity
              (((10 \pow &r)%nat_fast \into \Nat0.Fast)
                \mul (&T2
                  \add ((10 \pow F.width.significand.trailing)%nat_fast
                    \into \Nat0.Fast)))%nat0_fast
              Nat.Fast.Unity
                (((&p1 \into \Nat0.Fast) \into Bin.Signed)
                  \sub (F.bias \into Bin.Signed)
                  \sub (F.width.significand.trailing \into Bin.Signed))),
            &key).
  - match &rest : Conjunction with | introduction same less end.
    match &h1 with | z1 | n1 end; match &h2 with | z2 | n2 end.
    + match &z1 with | e1 r1 end.
      match &z2 with | e2 r2 end.
      leibniz
        -> &r1,
        -> &r2
        in |- *.
      lemma key
        : (&T1 \mul 1%nat0_fast
          < &T2 \mul 1%nat0_fast)%nat0_fast.
      {
        leibniz
          -> (&identity &T1),
          -> (&identity &T2)
          in |- *.
        ipso &less.
      }
      ipso
        (modus aequans
          (value.order &T1 Nat.Fast.Unity &T2 Nat.Fast.Unity
            (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed))),
          &key).
    + match &z1 with | e1 r1 end.
      match &n2 with | p rest end.
      match &rest with | e2 r2 end.
      leibniz
        -> &e1,
        -> &e2
        in &same.
      ex &same quodlibet.
    + match &n1 with | p rest end.
      match &rest with | e1 r1 end.
      match &z2 with | e2 r2 end.
      leibniz
        -> &e1,
        -> &e2
        in &same.
      ex &same quodlibet.
    + match &n1 with | p1 rest1 end.
      match &rest1 with | e1 r1 end.
      match &n2 with | p2 rest2 end.
      match &rest2 with | e2 r2 end.
      leibniz
        -> &e1,
        -> &e2
        in &same.
      let proof pp := positive_injectivity _ _ &same.
      leibniz
        -> &r1,
        -> &r2,
        -> &pp
        in |- *.
      lemma key
        : ((&T1 \add ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))
            \mul 1%nat0_fast
          < (&T2 \add ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))
            \mul 1%nat0_fast)%nat0_fast.
      {
        leibniz
          -> (&identity
            (&T1
              \add ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))%nat0_fast),
          -> (&identity
            (&T2
              \add ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))%nat0_fast),
          -> (Nat0.Fast.Law.addition.commutativity
            &T1 ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast)),
          -> (Nat0.Fast.Law.addition.commutativity
            &T2 ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))
          in |- *.
        ipso
          (addition_order_strict_monotonicity _ _ _ _ (Closure.Reflexive.Law.reflexivity _) &less).
      }
      ipso
        (modus aequans
          (value.order
            (&T1 \add ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))%nat0_fast
            Nat.Fast.Unity
            (&T2 \add ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))%nat0_fast
            Nat.Fast.Unity
              (((&p2 \into \Nat0.Fast) \into Bin.Signed)
                \sub (F.bias \into Bin.Signed)
                \sub (F.width.significand.trailing \into Bin.Signed))),
          &key).
Qed.

(* Negative magnitudes compare the other way round. *)
(* IEEE754.Model.Law.comparison.magnitude.reversal *)
#[local]
Lemma reversal
  : \forall (E1 : \Nat0.Fast) (T1 : \Nat0.Fast) (q1 : \Rational)
      (E2 : \Nat0.Fast) (T2 : \Nat0.Fast) (q2 : \Rational),
      (T1 < ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))%nat0_fast
      -> (E1 = 0%nat0_fast
          \Conjunction q1
                        = value 1%bit T1 Nat.Fast.Unity
                            (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed)))
        \Disjunction (\forsome (p : \Nat.Fast),
                        E1 = (p \into \Nat0.Fast)
                        \Conjunction q1
                                      = value 1%bit
                                          (T1
                                            \add ((10 \pow F.width.significand.trailing)%nat_fast
                                              \into \Nat0.Fast))%nat0_fast
                                          Nat.Fast.Unity
                                          (((p \into \Nat0.Fast) \into Bin.Signed)
                                            \sub (F.bias \into Bin.Signed)
                                            \sub (F.width.significand.trailing \into Bin.Signed)))
      -> (E2 = 0%nat0_fast
          \Conjunction q2
                        = value 1%bit T2 Nat.Fast.Unity
                            (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed)))
        \Disjunction (\forsome (p : \Nat.Fast),
                        E2 = (p \into \Nat0.Fast)
                        \Conjunction q2
                                      = value 1%bit
                                          (T2
                                            \add ((10 \pow F.width.significand.trailing)%nat_fast
                                              \into \Nat0.Fast))%nat0_fast
                                          Nat.Fast.Unity
                                          (((p \into \Nat0.Fast) \into Bin.Signed)
                                            \sub (F.bias \into Bin.Signed)
                                            \sub (F.width.significand.trailing \into Bin.Signed)))
      -> Product.Precedes Nat0.Fast.LessThan Nat0.Fast.LessThan (E1 \product T1) (E2 \product T2)
      -> (q2 < q1)%q.
Proof.
  intros E1 T1 q1 E2 T2 q2 bound h1 h2 c.
  match &h1 with | z1 | n1 end; match &h2 with | z2 | n2 end.
  - match &z1 with | e1 r1 end.
    match &z2 with | e2 r2 end.
    let proof mo
      := magnitude.order
          _ _
          (value 0%bit &T1 Nat.Fast.Unity
            (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed)))
          _ _
          (value 0%bit &T2 Nat.Fast.Unity
            (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed)))
          &bound ((&e1 \conj (refl _)) \disj _) ((&e2 \conj (refl _)) \disj _) &c.
    leibniz
      -> &r1,
      -> &r2
      in |- *.
    ipso (Rational.Law.order.negation.strict.reversal _ _ &mo).
  - match &z1 with | e1 r1 end.
    match &n2 with | p rest end.
    match &rest with | e2 r2 end.
    let proof mo
      := magnitude.order
          _ _
          (value 0%bit &T1 Nat.Fast.Unity
            (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed)))
          _ _
          (value 0%bit
            (&T2 \add ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))%nat0_fast
            Nat.Fast.Unity
              (((&p \into \Nat0.Fast) \into Bin.Signed)
                \sub (F.bias \into Bin.Signed)
                \sub (F.width.significand.trailing \into Bin.Signed)))
          &bound ((&e1 \conj (refl _)) \disj _)
          (_ \disj (Exists.introduction &p (&e2 \conj (refl _)))) &c.
    leibniz
      -> &r1,
      -> &r2
      in |- *.
    ipso (Rational.Law.order.negation.strict.reversal _ _ &mo).
  - match &n1 with | p rest end.
    match &rest with | e1 r1 end.
    match &z2 with | e2 r2 end.
    let proof mo
      := magnitude.order
          _ _
          (value 0%bit
            (&T1 \add ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))%nat0_fast
            Nat.Fast.Unity
              (((&p \into \Nat0.Fast) \into Bin.Signed)
                \sub (F.bias \into Bin.Signed)
                \sub (F.width.significand.trailing \into Bin.Signed)))
          _ _
          (value 0%bit &T2 Nat.Fast.Unity
            (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed)))
          &bound (_ \disj (Exists.introduction &p (&e1 \conj (refl _))))
          ((&e2 \conj (refl _)) \disj _) &c.
    leibniz
      -> &r1,
      -> &r2
      in |- *.
    ipso (Rational.Law.order.negation.strict.reversal _ _ &mo).
  - match &n1 with | p1 rest1 end.
    match &rest1 with | e1 r1 end.
    match &n2 with | p2 rest2 end.
    match &rest2 with | e2 r2 end.
    let proof mo
      := magnitude.order
          _ _
          (value 0%bit
            (&T1 \add ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))%nat0_fast
            Nat.Fast.Unity
              (((&p1 \into \Nat0.Fast) \into Bin.Signed)
                \sub (F.bias \into Bin.Signed)
                \sub (F.width.significand.trailing \into Bin.Signed)))
          _ _
          (value 0%bit
            (&T2 \add ((10 \pow F.width.significand.trailing)%nat_fast \into \Nat0.Fast))%nat0_fast
            Nat.Fast.Unity
              (((&p2 \into \Nat0.Fast) \into Bin.Signed)
                \sub (F.bias \into Bin.Signed)
                \sub (F.width.significand.trailing \into Bin.Signed)))
          &bound (_ \disj (Exists.introduction &p1 (&e1 \conj (refl _))))
          (_ \disj (Exists.introduction &p2 (&e2 \conj (refl _)))) &c.
    leibniz
      -> &r1,
      -> &r2
      in |- *.
    ipso (Rational.Law.order.negation.strict.reversal _ _ &mo).
Qed.

(* The value of a finite number read from its fields: an exponent field of 0
 * gives the trailing significand at the least exponent, a positive one adds
 * the leading bit.
 *)
(* IEEE754.Model.Law.comparison.magnitude.reading *)
#[local]
Lemma reading
  : \forall (x : T) (q : \Rational),
      (x \into Option \Rational) = Some q
      -> (field.exponent (x \into F.Bits) = 0%nat0_fast
          \Conjunction q
                        = value (field.sign (x \into F.Bits))
                            (field.significand.trailing (x \into F.Bits)) Nat.Fast.Unity
                            (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed)))
        \Disjunction (\forsome (p : \Nat.Fast),
                        field.exponent (x \into F.Bits) = (p \into \Nat0.Fast)
                        \Conjunction q
                                      = value (field.sign (x \into F.Bits))
                                          (field.significand.trailing (x \into F.Bits)
                                            \add ((10 \pow F.width.significand.trailing)%nat_fast
                                              \into \Nat0.Fast))%nat0_fast
                                          Nat.Fast.Unity
                                          (((p \into \Nat0.Fast) \into Bin.Signed)
                                            \sub (F.bias \into Bin.Signed)
                                            \sub (F.width.significand.trailing \into Bin.Signed))).
Proof.
  intros x q h.
  match (&x \into Representation) with | s | s | s n a | s m e a end |- r.
  - let proof v := narrowing.rational.zero &x &s &r.
    leibniz &v in &h.
    let proof qz := Option.Law.some.injectivity &h.
    match (reading.zero &x &s &r) with | es rest end.
    match &rest with | ee et end.
    lemma valued
      : &q = value &s 0%nat0_fast Nat.Fast.Unity
          (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed)).
    {
      leibniz
        (value.zero &s Nat.Fast.Unity
          (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed)))
        in |- *.
      ipso (symm &qz).
    }
    leibniz
      -> &es,
      -> &et
      in |- *.
    ipso ((&ee \conj &valued) \disj _).
  - let proof k := &h.
    leibniz (conversion.into.rational.computation &x) in &k.
    leibniz &r in &k.
    ex &k quodlibet.
  - let proof k := &h.
    leibniz (conversion.into.rational.computation &x) in &k.
    leibniz &r in &k.
    ex &k quodlibet.
  - let proof v := narrowing.rational.finite &x &s &m &e &a &r.
    leibniz &v in &h.
    let proof qv := Option.Law.some.injectivity &h.
    match (reading.finite &x &s &m &e &a &r) with | es rest end.
    leibniz &es in |- *.
    match &rest with | sub | nor end.
    + match &sub with | ee rest' end.
      match &rest' with | em eexp end.
      leibniz
        -> &em,
        -> &eexp
        in &qv.
      ipso ((&ee \conj (symm &qv)) \disj _).
    + match &nor with | p rest' end.
      match &rest' with | ee rest'' end.
      match &rest'' with | pl rest''' end.
      match &rest''' with | em eexp end.
      leibniz
        -> &em,
        -> &eexp
        in &qv.
      ipso (_ \disj (Exists.introduction &p (&ee \conj (symm &qv)))).
Qed.

End magnitude. (* IEEE754.Model.Law.comparison.magnitude *)

(* The laws of IEEE 754's [totalOrder] that make it an [Ordered] comparison. *)
Module totalOrder. (* IEEE754.Model.Law.comparison.totalOrder *)

(* IEEE754.Model.Law.comparison.totalOrder.specification *)
Theorem specification
  : \forall (x : T) (y : T),
      totalOrder.LessThan x y
      = match field.sign (x \into F.Bits), field.sign (y \into F.Bits) with
        | Bit.Zero, Bit.Zero =>
            Product.Precedes Nat0.Fast.LessThan Nat0.Fast.LessThan
              ((field.exponent (x \into F.Bits))
                \product (field.significand.trailing (x \into F.Bits)))
              ((field.exponent (y \into F.Bits))
                \product (field.significand.trailing (y \into F.Bits)))
        | Bit.One, Bit.One =>
            Product.Precedes Nat0.Fast.LessThan Nat0.Fast.LessThan
              ((field.exponent (y \into F.Bits))
                \product (field.significand.trailing (y \into F.Bits)))
              ((field.exponent (x \into F.Bits))
                \product (field.significand.trailing (x \into F.Bits)))
        | Bit.Zero, Bit.One => \Falsum
        | Bit.One, Bit.Zero => \Verum
        end.
Proof.
  intros x y.
  quod idem est.
Qed.

(* IEEE754.Model.Law.comparison.totalOrder.irreflexivity *)
Theorem irreflexivity : \forall (x : T), \neg (totalOrder.LessThan x x).
Proof.
  intro x.
  unfold (\neg _) in |- *.
  unfold totalOrder.LessThan in |- *.
  match (field.sign (&x \into F.Bits)) : Bit with | Zero | One end;
    ipso (Ordered.irreflexivity _).
Qed.

(* IEEE754.Model.Law.comparison.totalOrder.transitivity *)
Theorem transitivity
  : \forall (x : T) (y : T) (z : T),
      totalOrder.LessThan x y -> totalOrder.LessThan y z -> totalOrder.LessThan x z.
Proof.
  intros x y z h k.
  leibniz (comparison.totalOrder.specification &x &y) in &h.
  leibniz (comparison.totalOrder.specification &y &z) in &k.
  leibniz (comparison.totalOrder.specification &x &z) in |- *.
  match (field.sign (&x \into F.Bits)) : Bit with | Zero | One end;
    match (field.sign (&y \into F.Bits)) : Bit with | Zero | One end;
    match (field.sign (&z \into F.Bits)) : Bit with | Zero | One end.
  - ipso (Ordered.transitivity _ _ _ &h &k).
  - ex &k quodlibet.
  - ex &h quodlibet.
  - ex &h quodlibet.
  - ipso \verum.
  - ex &k quodlibet.
  - ipso \verum.
  - ipso (Ordered.transitivity _ _ _ &k &h).
Qed.

(* IEEE754.Model.Law.comparison.totalOrder.trichotomy *)
Theorem trichotomy
  : \forall (x : T) (y : T),
      totalOrder.LessThan x y \Disjunction x = y \Disjunction totalOrder.LessThan y x.
Proof.
  intros x y.
  unfold totalOrder.LessThan in |- *.
  match (field.sign (&x \into F.Bits)) : Bit with | Zero | One end |- sx;
    match (field.sign (&y \into F.Bits)) : Bit with | Zero | One end |- sy.
  - match
      (Ordered.trichotomy
        ((field.exponent (&x \into F.Bits)) \product
          (field.significand.trailing (&x \into F.Bits)))
        ((field.exponent (&y \into F.Bits)) \product
          (field.significand.trailing (&y \into F.Bits))))
      : Disjunction with | introduction_left less | introduction_right rest end.
    + disj &less, _.
    + match &rest : Disjunction with | introduction_left same | introduction_right greater end.
      * disj _, ((equality.fields &x &y (trans &sx, (symm &sy)) &same) \disj _).
      * disj _, (_ \disj &greater).
  - disj _, (_ \disj \verum).
  - disj \verum, _.
  - match
      (Ordered.trichotomy
        ((field.exponent (&y \into F.Bits)) \product
          (field.significand.trailing (&y \into F.Bits)))
        ((field.exponent (&x \into F.Bits)) \product
          (field.significand.trailing (&x \into F.Bits))))
      : Disjunction with | introduction_left less | introduction_right rest end.
    + disj &less, _.
    + match &rest : Disjunction with | introduction_left same | introduction_right greater end.
      * disj _, ((equality.fields &x &y (trans &sx, (symm &sy)) (symm &same)) \disj _).
      * disj _, (_ \disj &greater).
Qed.

(* IEEE754.Model.Law.comparison.totalOrder.reflection *)
Theorem reflection
  : \forall (x : T) (y : T), totalOrder.less_than x y = true \Biconditional totalOrder.LessThan x y.
Proof.
  intros x y.
  unfold totalOrder.less_than, totalOrder.LessThan in |- *.
  match (field.sign (&x \into F.Bits)) : Bit with | Zero | One end;
    match (field.sign (&y \into F.Bits)) : Bit with | Zero | One end.
  - ipso (Ordered.reflection _ _).
  - divide et impera; quod est absurdum.
  - divide et impera.
    + intro e.
      ipso \verum.
    + intro v.
      quod idem est.
  - ipso (Ordered.reflection _ _).
Qed.

(* Two finite numbers in the numeric order are in this order too. *)
(* IEEE754.Model.Law.comparison.totalOrder.agreement *)
Theorem agreement
  : \forall (x : T) (y : T) (qx : \Rational) (qy : \Rational),
      (x \into Option \Rational) = Some qx
      -> (y \into Option \Rational) = Some qy
      -> (qx < qy)%q
      -> totalOrder.LessThan x y.
Proof.
  lemma nonnegative
    : \forall (m : \Nat0.Fast) (e : Bin.Signed),
        (Rational.Zero <= value 0%bit m Nat.Fast.Unity e)%q.
  {
    intros m e.
    match &m with | | a end.
    - leibniz (value.zero 0%bit Nat.Fast.Unity &e) in |- *.
      ipso (Closure.Reflexive.Law.reflexivity _).
    - ipso (Closure.Reflexive.Law.inclusion _ _ (value.positivity &a Nat.Fast.Unity &e)).
  }
  lemma nonpositive
    : \forall (m : \Nat0.Fast) (e : Bin.Signed),
        (value 1%bit m Nat.Fast.Unity e <= Rational.Zero)%q.
  {
    intros m e.
    match &m with | | a end.
    - leibniz (value.zero 1%bit Nat.Fast.Unity &e) in |- *.
      ipso (Closure.Reflexive.Law.reflexivity _).
    - ipso (Closure.Reflexive.Law.inclusion _ _ (value.negativity &a Nat.Fast.Unity &e)).
  }
  intros x y qx qy hx hy l.
  let proof fx := magnitude.reading &x &qx &hx.
  let proof fy := magnitude.reading &y &qy &hy.
  match
    (division_specification
      (F.convert.into.nat0.fast (&x \into F.Bits))
      (10 \pow F.width.significand.trailing)%nat_fast)
    with | _ tx end.
  match
    (division_specification
      (F.convert.into.nat0.fast (&y \into F.Bits))
      (10 \pow F.width.significand.trailing)%nat_fast)
    with | _ ty end.
  leibniz (symm (field.significand.trailing.specification (&x \into F.Bits))) in &tx.
  leibniz (symm (field.significand.trailing.specification (&y \into F.Bits))) in &ty.
  lemma unequal : \neg (&x = &y).
  {
    intro e.
    leibniz &e in &hx.
    leibniz &hx in &hy.
    let proof same := Option.Law.some.injectivity &hy.
    leibniz &same in &l.
    ex (Ordered.irreflexivity _ &l) quodlibet.
  }
  unfold totalOrder.LessThan in |- *.
  match (field.sign (&x \into F.Bits)) : Bit with | Zero | One end |- sx;
    match (field.sign (&y \into F.Bits)) : Bit with | Zero | One end |- sy.
  - match
      (Ordered.trichotomy
        ((field.exponent (&x \into F.Bits)) \product
          (field.significand.trailing (&x \into F.Bits)))
        ((field.exponent (&y \into F.Bits)) \product
          (field.significand.trailing (&y \into F.Bits))))
      : Disjunction with | introduction_left less | introduction_right rest end.
    + ipso &less.
    + match &rest : Disjunction with | introduction_left same | introduction_right greater end.
      * ex (&unequal (equality.fields &x &y (trans &sx, (symm &sy)) &same)) quodlibet.
      * let proof mo := comparison.magnitude.order _ _ _ _ _ _ &ty &fy &fx &greater.
        ex
          (Ordered.irreflexivity _
            (Rational.Law.order.strict.transitivity _ _ _ &l &mo))
          quodlibet.
  - lemma above : (Rational.Zero <= &qx)%q.
    {
      match &fx with | z | n end.
      - match &z with | _ r end.
        leibniz &r in |- *.
        ipso (&nonnegative _ _).
      - match &n with | p rest end.
        match &rest with | _ r end.
        leibniz &r in |- *.
        ipso (&nonnegative _ _).
    }
    lemma below : (&qy <= Rational.Zero)%q.
    {
      match &fy with | z | n end.
      - match &z with | _ r end.
        leibniz &r in |- *.
        ipso (&nonpositive _ _).
      - match &n with | p rest end.
        match &rest with | _ r end.
        leibniz &r in |- *.
        ipso (&nonpositive _ _).
    }
    ex
      (Ordered.irreflexivity _
        (Closure.Reflexive.Law.left.absorption &above
          (Closure.Reflexive.Law.right.absorption &l &below)))
      quodlibet.
  - ipso \verum.
  - match
      (Ordered.trichotomy
        ((field.exponent (&y \into F.Bits)) \product
          (field.significand.trailing (&y \into F.Bits)))
        ((field.exponent (&x \into F.Bits)) \product
          (field.significand.trailing (&x \into F.Bits))))
      : Disjunction with | introduction_left less | introduction_right rest end.
    + ipso &less.
    + match &rest : Disjunction with | introduction_left same | introduction_right greater end.
      * ex (&unequal (equality.fields &x &y (trans &sx, (symm &sy)) (symm &same))) quodlibet.
      * let proof mo := comparison.magnitude.reversal _ _ _ _ _ _ &tx &fx &fy &greater.
        ex
          (Ordered.irreflexivity _
            (Rational.Law.order.strict.transitivity _ _ _ &l &mo))
          quodlibet.
Qed.

(* Two finite numbers in this order are in the numeric order, but for -0
 * before +0, which are one number.
 *)
(* IEEE754.Model.Law.comparison.totalOrder.monotonicity *)
Theorem monotonicity
  : \forall (x : T) (y : T) (qx : \Rational) (qy : \Rational),
      (x \into Option \Rational) = Some qx
      -> (y \into Option \Rational) = Some qy
      -> totalOrder.LessThan x y
      -> (qx < qy)%q \Disjunction (test.zero x = true \Conjunction test.zero y = true).
Proof.
  lemma zero
    : \forall (z : T),
        field.exponent (z \into F.Bits) = 0%nat0_fast
        -> field.significand.trailing (z \into F.Bits) = 0%nat0_fast
        -> test.zero z = true.
  {
    intros z ee et.
    unfold test.zero, classify in |- *.
    leibniz (Model.Law.conversion.into.representation.computation &z) in |- *.
    unfold decode in |- *.
    leibniz
      -> &ee,
      -> &et
      in |- *.
    match (field.sign (&z \into F.Bits)) with | | end; quod idem est.
  }
  lemma negative
    : \forall (z : T) (q : \Rational),
        (z \into Option \Rational) = Some q
        -> field.sign (z \into F.Bits) = 1%bit
        -> (q < Rational.Zero)%q \Disjunction (q = Rational.Zero \Conjunction test.zero z = true).
  {
    intros z q h s.
    match (magnitude.reading &z &q &h) with | sub | nor end.
    - match &sub with | ee r end.
      leibniz &s in &r.
      match (field.significand.trailing (&z \into F.Bits)) with | | a end |- et.
      + leibniz
          (value.zero 1%bit Nat.Fast.Unity
            (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed)))
          in &r.
        ipso (_ \disj (&r \conj (&zero _ &ee &et))).
      + leibniz &r in |- *.
        ipso ((value.negativity &a Nat.Fast.Unity _) \disj _).
    - match &nor with | p rest end.
      match &rest with | ee r end.
      leibniz &s in &r.
      leibniz &r in |- *.
      match (field.significand.trailing (&z \into F.Bits)) with | | a end.
      + ipso
          ((value.negativity (10 \pow F.width.significand.trailing)%nat_fast Nat.Fast.Unity _) \disj
            _).
      + ipso
          ((value.negativity (&a \add 10 \pow F.width.significand.trailing)%nat_fast Nat.Fast.Unity
            _)
            \disj
            _).
  }
  lemma positive
    : \forall (z : T) (q : \Rational),
        (z \into Option \Rational) = Some q
        -> field.sign (z \into F.Bits) = 0%bit
        -> (Rational.Zero < q)%q \Disjunction (q = Rational.Zero \Conjunction test.zero z = true).
  {
    intros z q h s.
    match (magnitude.reading &z &q &h) with | sub | nor end.
    - match &sub with | ee r end.
      leibniz &s in &r.
      match (field.significand.trailing (&z \into F.Bits)) with | | a end |- et.
      + leibniz
          (value.zero 0%bit Nat.Fast.Unity
            (F.exponent.minimum \sub (F.width.significand.trailing \into Bin.Signed)))
          in &r.
        ipso (_ \disj (&r \conj (&zero _ &ee &et))).
      + leibniz &r in |- *.
        ipso ((value.positivity &a Nat.Fast.Unity _) \disj _).
    - match &nor with | p rest end.
      match &rest with | ee r end.
      leibniz &s in &r.
      leibniz &r in |- *.
      match (field.significand.trailing (&z \into F.Bits)) with | | a end.
      + ipso
          ((value.positivity (10 \pow F.width.significand.trailing)%nat_fast Nat.Fast.Unity _) \disj
            _).
      + ipso
          ((value.positivity (&a \add 10 \pow F.width.significand.trailing)%nat_fast Nat.Fast.Unity
            _)
            \disj
            _).
  }
  intros x y qx qy hx hy l.
  let proof fx := magnitude.reading &x &qx &hx.
  let proof fy := magnitude.reading &y &qy &hy.
  match
    (division_specification
      (F.convert.into.nat0.fast (&x \into F.Bits))
      (10 \pow F.width.significand.trailing)%nat_fast)
    with | _ tx end.
  match
    (division_specification
      (F.convert.into.nat0.fast (&y \into F.Bits))
      (10 \pow F.width.significand.trailing)%nat_fast)
    with | _ ty end.
  leibniz (symm (field.significand.trailing.specification (&x \into F.Bits))) in &tx.
  leibniz (symm (field.significand.trailing.specification (&y \into F.Bits))) in &ty.
  leibniz (comparison.totalOrder.specification &x &y) in &l.
  match (field.sign (&x \into F.Bits)) with | | end |- sx;
    match (field.sign (&y \into F.Bits)) with | | end |- sy.
  - ipso ((magnitude.order _ _ _ _ _ _ &tx &fx &fy &l) \disj _).
  - ex &l quodlibet.
  - match (&negative &x &qx &hx &sx) with | nx | zx end;
      match (&positive &y &qy &hy &sy) with | py | zy end.
    + ipso ((Rational.Law.order.strict.transitivity _ _ _ &nx &py) \disj _).
    + match &zy with | ey ty' end.
      leibniz &ey in |- *.
      disj &nx, _.
    + match &zx with | ex' tx' end.
      leibniz &ex' in |- *.
      disj &py, _.
    + match &zx with | ex' tx' end.
      match &zy with | ey ty' end.
      ipso (_ \disj (&tx' \conj &ty')).
  - ipso ((magnitude.reversal _ _ _ _ _ _ &ty &fy &fx &l) \disj _).
Qed.

(* -0 comes before +0, which the numeric order holds equal. *)
(* IEEE754.Model.Law.comparison.totalOrder.zero *)
Theorem zero : totalOrder.LessThan zero.negative zero.positive.
Proof.
  match
    (assembly.retraction 1%bit 0%nat0_fast 0%nat0_fast
      (positive_order_positivity _) (positive_order_positivity _))
    with | sn _ end.
  match
    (assembly.retraction 0%bit 0%nat0_fast 0%nat0_fast
      (positive_order_positivity _) (positive_order_positivity _))
    with | sp _ end.
  leibniz
    <- (conversion.bits.retraction (assemble 1%bit 0%nat0_fast 0%nat0_fast)),
    <- (conversion.from.representation.zero.computation 1%bit),
    <- zero.negative.specification
    in &sn.
  leibniz
    <- (conversion.bits.retraction (assemble 0%bit 0%nat0_fast 0%nat0_fast)),
    <- (conversion.from.representation.zero.computation 0%bit),
    <- zero.positive.specification
    in &sp.
  unfold totalOrder.LessThan in |- *.
  leibniz
    -> &sn,
    -> &sp
    in |- *.
  ipso \verum.
Qed.

(* A NaN lies beyond the infinity of its sign, its exponent field being all
 * ones and its payload not zero.
 *)
Module nan. (* IEEE754.Model.Law.comparison.totalOrder.nan *)

(* IEEE754.Model.Law.comparison.totalOrder.nan.positive *)
Theorem positive
  : \forall (x : T),
      test.nan x = true
      -> test.sign.minus x = false
      -> totalOrder.LessThan infinity.positive x.
Proof.
  lemma beyond
    : \forall (q : \Nat.Fast) (n : \Nat0.Fast),
        Assert (Representation.test.bounds.payload n)
        -> \neg ((q <=> (F.bias :: 1)%nat_fast) = Comparison.Less)
        -> Product.Precedes Nat0.Fast.LessThan Nat0.Fast.LessThan
            (((F.bias :: 1)%nat_fast \into \Nat0.Fast) \product 0%nat0_fast)
            ((q \into \Nat0.Fast) \product n).
  {
    intros q n a l.
    unfold Product.Precedes in |- *.
    unfold \pi_1, \pi_2 in |- *.
    let proof t
      := Ordered.trichotomy ((F.bias :: 1)%nat_fast \into \Nat0.Fast) (&q \into \Nat0.Fast).
    match &t : Disjunction with | introduction_left less | introduction_right rest end.
    - disj &less, _.
    - match &rest : Disjunction with | introduction_left same | introduction_right greater end.
      + match &n : Nat0.Fast with | Zero | Positive t end.
        * ex &a quodlibet.
        * disj _, (&same \conj (positive_order_positivity &t)).
      + let proof c
          := modus aequans
            (Ordered.Law.comparison.strict.specification
              (&q \into \Nat0.Fast) ((F.bias :: 1)%nat_fast \into \Nat0.Fast)),
            &greater.
        leibniz
          (symm
            (Ordered.Law.comparison.embedding (\into \Nat0.Fast)
              Nat0.Fast.Law.conversion.from.nat.fast.order &q (F.bias :: 1)%nat_fast))
          in &c.
        ex (&l &c) quodlibet.
  }
  intros x h m.
  match (reading.infinity 0%bit) with | si rest end.
  match &rest with | ei ti end.
  leibniz (symm infinity.positive.specification) in &si, &ei, &ti.
  leibniz (testing.nan &x) in &h.
  match (&x \into Representation) with | s | s | s n a | s m' e a end |- r.
  - ex &h quodlibet.
  - ex &h quodlibet.
  - leibniz
      -> (testing.sign.minus &x),
      -> &r
      in &m.
    match (reading.nan &x &s &n &a &r) with | sx rest' end.
    match &rest' with | tx rest'' end.
    match &rest'' with | q rest''' end.
    match &rest''' with | ee l end.
    match &s with | | end.
    + unfold totalOrder.LessThan in |- *.
      leibniz
        -> &si,
        -> &ei,
        -> &ti,
        -> &sx,
        -> &ee,
        -> &tx
        in |- *.
      ipso (&beyond _ _ &a &l).
    + ex &m quodlibet.
  - ex &h quodlibet.
Qed.

(* IEEE754.Model.Law.comparison.totalOrder.nan.negative *)
Theorem negative
  : \forall (x : T),
      test.nan x = true
      -> test.sign.minus x = true
      -> totalOrder.LessThan x infinity.negative.
Proof.
  lemma beyond
    : \forall (q : \Nat.Fast) (n : \Nat0.Fast),
        Assert (Representation.test.bounds.payload n)
        -> \neg ((q <=> (F.bias :: 1)%nat_fast) = Comparison.Less)
        -> Product.Precedes Nat0.Fast.LessThan Nat0.Fast.LessThan
            (((F.bias :: 1)%nat_fast \into \Nat0.Fast) \product 0%nat0_fast)
            ((q \into \Nat0.Fast) \product n).
  {
    intros q n a l.
    unfold Product.Precedes in |- *.
    unfold \pi_1, \pi_2 in |- *.
    let proof t
      := Ordered.trichotomy ((F.bias :: 1)%nat_fast \into \Nat0.Fast) (&q \into \Nat0.Fast).
    match &t : Disjunction with | introduction_left less | introduction_right rest end.
    - disj &less, _.
    - match &rest : Disjunction with | introduction_left same | introduction_right greater end.
      + match &n : Nat0.Fast with | Zero | Positive t end.
        * ex &a quodlibet.
        * disj _, (&same \conj (positive_order_positivity &t)).
      + let proof c
          := modus aequans
            (Ordered.Law.comparison.strict.specification
              (&q \into \Nat0.Fast) ((F.bias :: 1)%nat_fast \into \Nat0.Fast)),
            &greater.
        leibniz
          (symm
            (Ordered.Law.comparison.embedding (\into \Nat0.Fast)
              Nat0.Fast.Law.conversion.from.nat.fast.order &q (F.bias :: 1)%nat_fast))
          in &c.
        ex (&l &c) quodlibet.
  }
  intros x h m.
  match (reading.infinity 1%bit) with | si rest end.
  match &rest with | ei ti end.
  leibniz (symm infinity.negative.specification) in &si, &ei, &ti.
  leibniz (testing.nan &x) in &h.
  match (&x \into Representation) with | s | s | s n a | s m' e a end |- r.
  - ex &h quodlibet.
  - ex &h quodlibet.
  - leibniz
      -> (testing.sign.minus &x),
      -> &r
      in &m.
    match (reading.nan &x &s &n &a &r) with | sx rest' end.
    match &rest' with | tx rest'' end.
    match &rest'' with | q rest''' end.
    match &rest''' with | ee l end.
    match &s with | | end.
    + ex &m quodlibet.
    + unfold totalOrder.LessThan in |- *.
      leibniz
        -> &si,
        -> &ei,
        -> &ti,
        -> &sx,
        -> &ee,
        -> &tx
        in |- *.
      ipso (&beyond _ _ &a &l).
  - ex &h quodlibet.
Qed.

End nan. (* IEEE754.Model.Law.comparison.totalOrder.nan *)

End totalOrder. (* IEEE754.Model.Law.comparison.totalOrder *)

(* The laws of IEEE 754's comparison of values. *)
Module numeric. (* IEEE754.Model.Law.comparison.numeric *)

(* A NaN is unordered against everything, itself included. *)
(* IEEE754.Model.Law.comparison.numeric.nan *)
Theorem nan
  : \forall (x : T) (y : T),
      test.nan x = true \Disjunction test.nan y = true -> numeric.compare x y = None.
Proof.
  intros x y h.
  unfold numeric.compare in |- *.
  match &h with | a | b end.
  - leibniz &a in |- *.
    quod idem est.
  - leibniz &b in |- *.
    match (test.nan &x) with | true | false end; quod idem est.
Qed.

(* The tests of a pair in [totalOrder] answer as the order does. *)
(* IEEE754.Model.Law.comparison.numeric.precedence *)
#[local]
Lemma precedence
  : \forall (x : T) (y : T),
      totalOrder.LessThan x y -> equal_to x y = false \Conjunction totalOrder.less_than x y = true.
Proof.
  intros x y l.
  divide et impera.
  - match (equal_to &x &y) with | true | false end |- e.
    + let proof same := modus aequans (equality.reflection &x &y), &e.
      leibniz &same in &l.
      ex (comparison.totalOrder.irreflexivity &y &l) quodlibet.
    + quod idem est.
  - ipso (modus aequans (comparison.totalOrder.reflection &x &y), &l).
Qed.

(* IEEE754.Model.Law.comparison.numeric.succession *)
#[local]
Lemma succession
  : \forall (x : T) (y : T),
      totalOrder.LessThan y x -> equal_to x y = false \Conjunction totalOrder.less_than x y = false.
Proof.
  intros x y l.
  divide et impera.
  - match (equal_to &x &y) with | true | false end |- e.
    + let proof same := modus aequans (equality.reflection &x &y), &e.
      leibniz &same in &l.
      ex (comparison.totalOrder.irreflexivity &y &l) quodlibet.
    + quod idem est.
  - match (totalOrder.less_than &x &y) with | true | false end |- c.
    + let proof k := modus aequans (comparison.totalOrder.reflection &x &y), &c.
      ex
        (comparison.totalOrder.irreflexivity &x
          (comparison.totalOrder.transitivity &x &y &x &k &l))
        quodlibet.
    + quod idem est.
Qed.

(* On two finite numbers the comparison of values is that of their rational
 * values: -0 and +0 are equal, and every other pair is in [totalOrder].
 *)
(* IEEE754.Model.Law.comparison.numeric.agreement *)
Theorem agreement
  : \forall (x : T) (y : T) (qx : \Rational) (qy : \Rational),
      (x \into Option \Rational) = Some qx
      -> (y \into Option \Rational) = Some qy
      -> numeric.compare x y = Some (qx <=> qy).
Proof.
  lemma finite
    : \forall (z : T) (q : \Rational), (z \into Option \Rational) = Some q -> test.nan z = false.
  {
    intros z q h.
    leibniz (testing.nan &z) in |- *.
    match (&z \into Representation) with | s | s | s n a | s m e a end |- r.
    - quod idem est.
    - quod idem est.
    - let proof k := &h.
      leibniz (conversion.into.rational.computation &z) in &k.
      leibniz &r in &k.
      ex &k quodlibet.
    - quod idem est.
  }
  lemma zeroed
    : \forall (z : T) (q : \Rational),
        (z \into Option \Rational) = Some q -> test.zero z = true -> q = Rational.Zero.
  {
    intros z q h t.
    leibniz (testing.zero &z) in &t.
    match (&z \into Representation) with | s | s | s n a | s m e a end |- r.
    - let proof v := narrowing.rational.zero &z &s &r.
      leibniz &v in &h.
      ipso (symm (Option.Law.some.injectivity &h)).
    - ex &t quodlibet.
    - ex &t quodlibet.
    - ex &t quodlibet.
  }
  intros x y qx qy hx hy.
  unfold numeric.compare in |- *.
  leibniz
    -> (&finite &x &qx &hx),
    -> (&finite &y &qy &hy)
    in |- *.
  unfold (\or) in |- *.
  match (test.zero &x \and test.zero &y) with | true | false end |- zz.
  - match (test.zero &x) with | true | false end |- zx.
    + match (test.zero &y) with | true | false end |- zy.
      * leibniz
          -> (&zeroed &x &qx &hx &zx),
          -> (&zeroed &y &qy &hy &zy)
          in |- *.
        leibniz (Ordered.Law.comparison.reflexivity Rational.Zero) in |- *.
        quod idem est.
      * ex &zz quodlibet.
    + ex &zz quodlibet.
  - lemma bothless
      : \neg (test.zero &x = true \Conjunction test.zero &y = true).
    {
      intro b.
      match &b with | zx zy end.
      leibniz
        -> &zx,
        -> &zy
        in &zz.
      ex &zz quodlibet.
    }
    match (&qx <=> &qy) with | Less | Equal | Greater end |- c.
    + let proof lt := modus aequans (Ordered.Law.comparison.strict.specification _ _), &c.
      let proof up := comparison.totalOrder.agreement &x &y &qx &qy &hx &hy &lt.
      match (comparison.numeric.precedence &x &y &up) : Conjunction with | introduction ne less end.
      leibniz
        -> &ne,
        -> &less
        in |- *.
      quod idem est.
    + let proof same := modus aequans (Ordered.Law.comparison.equality.specification _ _), &c.
      match (comparison.totalOrder.trichotomy &x &y) : Disjunction with
      | introduction_left less | introduction_right rest
      end.
      * match (comparison.totalOrder.monotonicity &x &y &qx &qy &hx &hy &less) : Disjunction with
        | introduction_left lt | introduction_right both
        end.
        --
          leibniz &same in &lt.
          ex (Ordered.irreflexivity _ &lt) quodlibet.
        -- ex (&bothless &both) quodlibet.
      * match &rest : Disjunction with | introduction_left e | introduction_right greater end.
        --
          leibniz &e in |- *.
          leibniz (modus aequans (equality.reflection &y &y), (refl &y)) in |- *.
          quod idem est.
        --
          match
            (comparison.totalOrder.monotonicity &y &x &qy &qx &hy &hx &greater)
            : Disjunction with | introduction_left lt | introduction_right both end.
          ++
            leibniz &same in &lt.
            ex (Ordered.irreflexivity _ &lt) quodlibet.
          ++
            match &both : Conjunction with | introduction zy zx end.
            ex (&bothless (&zx \conj &zy)) quodlibet.
    + lemma flipped : (&qy <=> &qx) = Comparison.Less.
      {
        leibniz
          -> (Ordered.Law.comparison.antisymmetry &qy &qx),
          -> &c
          in |- *.
        quod idem est.
      }
      let proof lt := modus aequans (Ordered.Law.comparison.strict.specification _ _), &flipped.
      let proof up := comparison.totalOrder.agreement &y &x &qy &qx &hy &hx &lt.
      match (comparison.numeric.succession &x &y &up) : Conjunction with | introduction ne nl end.
      leibniz
        -> &ne,
        -> &nl
        in |- *.
      quod idem est.
Qed.

(* Every value but a NaN equals itself, an infinity included. *)
(* IEEE754.Model.Law.comparison.numeric.reflexivity *)
Theorem reflexivity
  : \forall (x : T), test.nan x = false -> numeric.compare x x = Some Comparison.Equal.
Proof.
  intros x h.
  unfold numeric.compare in |- *.
  leibniz &h in |- *.
  unfold (\or) in |- *.
  leibniz (modus aequans (equality.reflection &x &x), (refl &x)) in |- *.
  match (test.zero &x) with | true | false end; quod idem est.
Qed.

(* Swapping the two sides transposes the answer, [None] staying [None]. *)
(* IEEE754.Model.Law.comparison.numeric.antisymmetry *)
Theorem antisymmetry
  : \forall (x : T) (y : T),
      numeric.compare x y = Comparison.transpose \map (numeric.compare y x).
Proof.
  intros x y.
  unfold numeric.compare in |- *.
  match (comparison.totalOrder.trichotomy &x &y) : Disjunction with
  | introduction_left less | introduction_right rest
  end.
  - match (comparison.numeric.precedence &x &y &less) : Conjunction with | introduction e1 l1 end.
    match (comparison.numeric.succession &y &x &less) : Conjunction with | introduction e2 l2 end.
    leibniz
      -> &e1,
      -> &l1,
      -> &e2,
      -> &l2
      in |- *.
    match (test.nan &x) with | true | false end;
      match (test.nan &y) with | true | false end;
      match (test.zero &x) with | true | false end;
      match (test.zero &y) with | true | false end;
      quod idem est.
  - match &rest : Disjunction with | introduction_left e | introduction_right greater end.
    + leibniz &e in |- *.
      leibniz (modus aequans (equality.reflection &y &y), (refl &y)) in |- *.
      match (test.nan &y) with | true | false end;
        match (test.zero &y) with | true | false end;
        quod idem est.
    + match (comparison.numeric.succession &x &y &greater) : Conjunction with
      | introduction e1 l1
      end.
      match (comparison.numeric.precedence &y &x &greater) : Conjunction with
      | introduction e2 l2
      end.
      leibniz
        -> &e1,
        -> &l1,
        -> &e2,
        -> &l2
        in |- *.
      match (test.nan &x) with | true | false end;
        match (test.nan &y) with | true | false end;
        match (test.zero &x) with | true | false end;
        match (test.zero &y) with | true | false end;
        quod idem est.
Qed.

(* An infinity ends the comparison of values: [infinity.positive] lies above every value
 * but itself and a NaN, [infinity.negative] below.
 *)
Module infinity. (* IEEE754.Model.Law.comparison.numeric.infinity *)

(* IEEE754.Model.Law.comparison.numeric.infinity.positive *)
Theorem positive
  : \forall (x : T),
      test.nan x = false
      -> x = infinity.positive
        \Disjunction numeric.compare x infinity.positive = Some Comparison.Less.
Proof.
  lemma classified
    : test.nan infinity.positive = false \Conjunction test.zero infinity.positive = false.
  {
    let proof back
      : (infinity.positive \into Representation) = Representation.Infinity 0%bit
      := conversion.representation.retraction (Representation.Infinity 0%bit).
    unfold test.nan, test.zero, classify in |- *.
    leibniz &back in |- *.
    ipso ((refl _) \conj (refl _)).
  }
  lemma below
    : \forall (p : \Nat.Fast) (t : \Nat0.Fast) (u : \Nat0.Fast),
        (p <=> (F.bias :: 1)%nat_fast) = Comparison.Less
        -> (((p \into \Nat0.Fast) \product t) <=>
            (((F.bias :: 1)%nat_fast \into \Nat0.Fast) \product u))
          = Comparison.Less.
  {
    intros p t u l.
    leibniz
      (Ordered.Law.comparison.embedding (\into \Nat0.Fast)
        Nat0.Fast.Law.conversion.from.nat.fast.order &p (F.bias :: 1)%nat_fast)
      in &l.
    let proof less := modus aequans (Ordered.Law.comparison.strict.specification _ _), &l.
    let proof ordered
      : Product.Precedes Nat0.Fast.LessThan Nat0.Fast.LessThan
          ((&p \into \Nat0.Fast) \product &t)
          (((F.bias :: 1)%nat_fast \into \Nat0.Fast) \product &u)
      := &less \disj _.
    ipso (modus aequans (Ordered.Law.comparison.strict.specification _ _), &ordered).
  }
  intros x h.
  match (reading.infinity 0%bit) with | si rest end.
  match &rest with | ei ti end.
  leibniz (symm infinity.positive.specification) in &si, &ei.
  match &classified with | ni zi end.
  match (Bool.Law.and.annihilativity (test.zero &x)) with | za zb end.
  unfold numeric.compare in |- *.
  leibniz
    -> &h,
    -> &ni
    in |- *.
  unfold (\or) in |- *.
  leibniz
    -> &zi,
    -> &zb
    in |- *.
  leibniz (testing.nan &x) in &h.
  match (&x \into Representation) with | s | s | s n a | s m e a end |- r.
  - match (reading.zero &x &s &r) with | sx rest' end.
    match &rest' with | ee te end.
    unfold equal_to, totalOrder.less_than in |- *.
    leibniz
      -> &sx,
      -> &ee,
      -> &si,
      -> &ei
      in |- *.
    match &s with | | end; ipso (_ \disj (refl _)).
  - let proof back := conversion.representation.section &x.
    leibniz &r in &back.
    match &s with | | end.
    + ipso ((symm &back) \disj _).
    + match (reading.infinity 1%bit) with | sn rest' end.
      leibniz &back in &sn.
      unfold equal_to, totalOrder.less_than in |- *.
      leibniz
        -> &sn,
        -> &si
        in |- *.
      ipso (_ \disj (refl _)).
  - ex &h quodlibet.
  - match (reading.finite &x &s &m &e &a &r) with | sx rest' end.
    unfold equal_to, totalOrder.less_than in |- *.
    leibniz
      -> &sx,
      -> &si,
      -> &ei
      in |- *.
    match &rest' with | sub | nor end.
    + match &sub with | ee rest'' end.
      leibniz &ee in |- *.
      match &s with | | end; ipso (_ \disj (refl _)).
    + match &nor with | p rest'' end.
      match &rest'' with | ee rest''' end.
      match &rest''' with | pl rest'''' end.
      leibniz &ee in |- *.
      match &s with | | end.
      * ipso
          (_ \disj
            (congru Some,
              (&below &p (field.significand.trailing (&x \into F.Bits))
                (field.significand.trailing (infinity.positive \into F.Bits)) &pl))).
      * ipso (_ \disj (refl _)).
Qed.

(* IEEE754.Model.Law.comparison.numeric.infinity.negative *)
Theorem negative
  : \forall (x : T),
      test.nan x = false
      -> x = infinity.negative
        \Disjunction numeric.compare infinity.negative x = Some Comparison.Less.
Proof.
  lemma classified
    : test.nan infinity.negative = false \Conjunction test.zero infinity.negative = false.
  {
    let proof back
      : (infinity.negative \into Representation) = Representation.Infinity 1%bit
      := conversion.representation.retraction (Representation.Infinity 1%bit).
    unfold test.nan, test.zero, classify in |- *.
    leibniz &back in |- *.
    ipso ((refl _) \conj (refl _)).
  }
  lemma below
    : \forall (p : \Nat.Fast) (t : \Nat0.Fast) (u : \Nat0.Fast),
        (p <=> (F.bias :: 1)%nat_fast) = Comparison.Less
        -> (((p \into \Nat0.Fast) \product t) <=>
            (((F.bias :: 1)%nat_fast \into \Nat0.Fast) \product u))
          = Comparison.Less.
  {
    intros p t u l.
    leibniz
      (Ordered.Law.comparison.embedding (\into \Nat0.Fast)
        Nat0.Fast.Law.conversion.from.nat.fast.order &p (F.bias :: 1)%nat_fast)
      in &l.
    let proof less := modus aequans (Ordered.Law.comparison.strict.specification _ _), &l.
    let proof ordered
      : Product.Precedes Nat0.Fast.LessThan Nat0.Fast.LessThan
          ((&p \into \Nat0.Fast) \product &t)
          (((F.bias :: 1)%nat_fast \into \Nat0.Fast) \product &u)
      := &less \disj _.
    ipso (modus aequans (Ordered.Law.comparison.strict.specification _ _), &ordered).
  }
  intros x h.
  match (reading.infinity 1%bit) with | si rest end.
  match &rest with | ei ti end.
  leibniz (symm infinity.negative.specification) in &si, &ei.
  match &classified with | ni zi end.
  match (Bool.Law.and.annihilativity (test.zero &x)) with | za zb end.
  unfold numeric.compare in |- *.
  leibniz
    -> &ni,
    -> &h
    in |- *.
  unfold (\or) in |- *.
  leibniz
    -> &zi,
    -> &za
    in |- *.
  leibniz (testing.nan &x) in &h.
  match (&x \into Representation) with | s | s | s n a | s m e a end |- r.
  - match (reading.zero &x &s &r) with | sx rest' end.
    match &rest' with | ee te end.
    unfold equal_to, totalOrder.less_than in |- *.
    leibniz
      -> &si,
      -> &sx,
      -> &ei,
      -> &ee
      in |- *.
    match &s with | | end; ipso (_ \disj (refl _)).
  - let proof back := conversion.representation.section &x.
    leibniz &r in &back.
    match &s with | | end.
    + match (reading.infinity 0%bit) with | sp rest' end.
      leibniz &back in &sp.
      unfold equal_to, totalOrder.less_than in |- *.
      leibniz
        -> &si,
        -> &sp
        in |- *.
      ipso (_ \disj (refl _)).
    + ipso ((symm &back) \disj _).
  - ex &h quodlibet.
  - match (reading.finite &x &s &m &e &a &r) with | sx rest' end.
    unfold equal_to, totalOrder.less_than in |- *.
    leibniz
      -> &si,
      -> &sx,
      -> &ei
      in |- *.
    match &rest' with | sub | nor end.
    + match &sub with | ee rest'' end.
      leibniz &ee in |- *.
      match &s with | | end; ipso (_ \disj (refl _)).
    + match &nor with | p rest'' end.
      match &rest'' with | ee rest''' end.
      match &rest''' with | pl rest'''' end.
      leibniz &ee in |- *.
      match &s with | | end.
      * ipso (_ \disj (refl _)).
      * ipso
          (_ \disj
            (congru Some,
              (&below &p (field.significand.trailing (&x \into F.Bits))
                (field.significand.trailing (infinity.negative \into F.Bits)) &pl))).
Qed.

End infinity. (* IEEE754.Model.Law.comparison.numeric.infinity *)

End numeric. (* IEEE754.Model.Law.comparison.numeric *)

End comparison. (* IEEE754.Model.Law.comparison *)

End Law. (* IEEE754.Model.Law *)

End Model. (* IEEE754.Model *)
