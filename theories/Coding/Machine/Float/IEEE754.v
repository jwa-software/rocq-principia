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
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Number.Rational.
From Principia Require Import Types.Typeclass.Ordered.

Import Nat.Fast.Bits.

Local Unset Elimination Schemes.

(* A binary floating-point number of IEEE 754: a sign bit, a biased exponent
 * field of [w] bits and a trailing significand field of [t] bits, read as
 * zero, an infinity, a NaN or a finite value [m * 2^e].
 *)

(* The ten classes of IEEE 754's [class] operation, in its order. *)
Module Classification. (* IEEE754.Classification *)

(* IEEE754.Classification.T *)
Inductive T : Type :=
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

Abbreviation Classification := T.

End Classification. (* IEEE754.Classification *)

Abbreviation Classification := Classification.T.

(* IEEE 754's rounding-direction attributes that round to the nearest value. *)
Module Rounding. (* IEEE754.Rounding *)

(* IEEE754.Rounding.T *)
Inductive T : Type :=
  | TiesToEven : T
  | TiesToAway : T.

Abbreviation Rounding := T.

End Rounding. (* IEEE754.Rounding *)

Abbreviation Rounding := Rounding.T.

(* What a binary interchange format of IEEE 754 provides: the widths of its
 * fields, its precision, bias and exponent range, and its bits read as a
 * number below [modulus]. Each [Parameter] is a field that every format fills,
 * not an axiom.
 *)
Module Type Format. (* IEEE754.Format *)

(* IEEE754.Format.Bits *)
Parameter Inline Bits : Type.

Module width. (* IEEE754.Format.width *)

(* IEEE754.Format.width.exponent *)
Parameter Inline exponent : Nat.Fast.

Module significand. (* IEEE754.Format.width.significand *)

(* IEEE754.Format.width.significand.trailing *)
Parameter Inline trailing : Nat.Fast.

End significand. (* IEEE754.Format.width.significand *)

End width. (* IEEE754.Format.width *)

(* The number of significand bits, the leading one included. *)
(* IEEE754.Format.precision *)
Parameter Inline precision : Nat.Fast.

(* IEEE754.Format.bias *)
Parameter Inline bias : Nat.Fast.

Module exponent. (* IEEE754.Format.exponent *)

(* IEEE754.Format.exponent.maximum *)
Parameter Inline maximum : Bin.Signed.

(* IEEE754.Format.exponent.minimum *)
Parameter Inline minimum : Bin.Signed.

Module maximum. (* IEEE754.Format.exponent.maximum *)

(* IEEE754.Format.exponent.maximum.specification *)
Parameter specification : exponent.maximum = bias.

End maximum. (* IEEE754.Format.exponent.maximum *)

Module minimum. (* IEEE754.Format.exponent.minimum *)

(* IEEE754.Format.exponent.minimum.specification *)
Parameter specification : exponent.minimum = (1 - exponent.maximum)%b.

End minimum. (* IEEE754.Format.exponent.minimum *)

End exponent. (* IEEE754.Format.exponent *)

Module convert. (* IEEE754.Format.convert *)

Module into. (* IEEE754.Format.convert.into *)

Module nat0. (* IEEE754.Format.convert.into.nat0 *)

(* IEEE754.Format.convert.into.nat0.fast *)
Parameter Inline fast : Bits -> Nat0.Fast.

End nat0. (* IEEE754.Format.convert.into.nat0 *)

End into. (* IEEE754.Format.convert.into *)

Module from. (* IEEE754.Format.convert.from *)

Module nat0. (* IEEE754.Format.convert.from.nat0 *)

(* IEEE754.Format.convert.from.nat0.fast *)
Parameter Inline fast : Nat0.Fast -> Bits.

End nat0. (* IEEE754.Format.convert.from.nat0 *)

End from. (* IEEE754.Format.convert.from *)

End convert. (* IEEE754.Format.convert *)

(* The number of bit patterns. *)
(* IEEE754.Format.modulus *)
Parameter Inline modulus : Nat.Fast.

Module precision. (* IEEE754.Format.precision *)

(* IEEE754.Format.precision.specification *)
Parameter specification : precision = (++ width.significand.trailing)%nat_fast.

End precision. (* IEEE754.Format.precision *)

Module bias. (* IEEE754.Format.bias *)

(* Twice one more than the bias is [2^w]. *)
(* IEEE754.Format.bias.specification *)
Parameter specification : (10 * (++ bias) = 10 ^ width.exponent)%nat_fast.

End bias. (* IEEE754.Format.bias *)

Module modulus. (* IEEE754.Format.modulus *)

(* A sign bit, [w] exponent bits and [t] trailing significand bits. *)
(* IEEE754.Format.modulus.specification *)
Parameter specification
  : modulus = (10 * 10 ^ width.exponent * 10 ^ width.significand.trailing)%nat_fast.

End modulus. (* IEEE754.Format.modulus *)

Module conversion. (* IEEE754.Format.conversion *)

(* IEEE754.Format.conversion.boundedness *)
Parameter boundedness
  : forall (x : Bits), (convert.into.nat0.fast x < Nat0.Fast.Positive modulus)%nat0_fast.

(* IEEE754.Format.conversion.reduction *)
Parameter reduction
  : forall (n : Nat0.Fast),
      convert.into.nat0.fast (convert.from.nat0.fast n) = (n %. modulus)%nat0_fast.

(* IEEE754.Format.conversion.section *)
Parameter section
  : forall (x : Bits), convert.from.nat0.fast (convert.into.nat0.fast x) = x.

End conversion. (* IEEE754.Format.conversion *)

End Format. (* IEEE754.Format *)

(* [2^u] for a positive [u], and [1] otherwise. *)
(* IEEE754.scale *)
(* [Bin.Signed -> Nat.Fast] *)
Local Definition scale := fun (u : Bin.Signed) .
  match u with
  | Bin.Signed.Positive r => (10 ^ r)%nat_fast
  | _                     => Nat.Fast.Unity
  end.

(* The value [(-1)^s * n / d * 2^e], the power of two in the numerator or the
 * denominator by the sign of [e].
 *)
(* IEEE754.value *)
(* [Bit -> Nat0.Fast -> Nat.Fast -> Bin.Signed -> Rational] *)
Definition value := fun (s : Bit) (n : Nat0.Fast) (d : Nat.Fast) (e : Bin.Signed) .
  let magnitude :=
    Rational.make
      (Nat0.Fast.convert.into.nat0 (scale e * n)%nat0_fast)
      (Nat.Fast.convert.into.nat (scale (Bin.Signed.negate e) * d)%nat_fast)
  in
  match s with
  | Bit.Zero => magnitude
  | Bit.One  => Rational.negate magnitude
  end.

Module scaling. (* IEEE754.scaling *)

(* IEEE754.scaling.power *)
Local Lemma power
  : forall (u : Bin.Signed),
      Nat0.Fast.Positive (scale u) = (Nat0.Fast.Positive 10%nat_fast ^ Bin.Signed.ramp u)%nat0_fast.
Proof.
  intro u.
  match &u with | r | | r end; quod idem est.
Qed.

(* The powers of two of a sum and of its parts balance: [2^(u + v)] is
 * [2^u * 2^v].
 *)
(* IEEE754.scaling.addition *)
Local Lemma addition
  : forall (u : Bin.Signed) (v : Bin.Signed),
      (scale (u + v)%b * (scale (Bin.Signed.negate u) * scale (Bin.Signed.negate v))
      = scale (Bin.Signed.negate (u + v)%b) * (scale u * scale v))%nat_fast.
Proof.
  lemma signed_difference_specification
    : forall (a : Nat0.Fast) (b : Nat0.Fast),
        (Bin.Signed.ramp (Bin.Signed.sub.nat0.fast a b) + b
        = Bin.Signed.ramp (Bin.Signed.negate (Bin.Signed.sub.nat0.fast a b)) + a)%nat0_fast.
  {
    intros a b.
    mutatis mutandis in |- *.
    let proof facto := Integer.difference.nat0.specification
      (Nat0.Fast.convert.into.nat0 &a) (Nat0.Fast.convert.into.nat0 &b).
    ipso facto.
  }
  lemma exponentiation_addition_homomorphism
    : forall (b : Nat0.Fast) (i : Nat0.Fast) (j : Nat0.Fast),
        (b ^ (i + j) = b ^ i * b ^ j)%nat0_fast.
  {
    intros b i j.
    mutatis mutandis in |- *.
    let proof facto := Nat0.exponentiation.addition.homomorphism
      (Nat0.Fast.convert.into.nat0 &b) (Nat0.Fast.convert.into.nat0 &i)
      (Nat0.Fast.convert.into.nat0 &j).
    ipso facto.
  }
  lemma positive_injectivity
    : forall (x : Nat.Fast) (y : Nat.Fast), Nat0.Fast.Positive x = Nat0.Fast.Positive y -> x = y.
  {
    intros x y e.
    mutatis mutandis in &e |- *.
    ipso (Nat0.positive.injectivity &e).
  }
  intros u v.
  let proof balance :=
    &signed_difference_specification
      (Bin.Signed.ramp &u + Bin.Signed.ramp &v)%nat0_fast
      (Bin.Signed.ramp (Bin.Signed.negate &u) + Bin.Signed.ramp (Bin.Signed.negate &v))%nat0_fast.
  lemma facto
    : Nat0.Fast.Positive
        (scale (&u + &v)%b
          * (scale (Bin.Signed.negate &u) * scale (Bin.Signed.negate &v)))%nat_fast
      = Nat0.Fast.Positive
          (scale (Bin.Signed.negate (&u + &v)%b) * (scale &u * scale &v))%nat_fast.
  {
    lemma product
      : forall (x : Nat.Fast) (y : Nat.Fast),
          Nat0.Fast.Positive (x * y)%nat_fast
          = (Nat0.Fast.Positive x * Nat0.Fast.Positive y)%nat0_fast.
    {
      intros x y.
      quod idem est.
    }
    leibniz
      (&product (scale (&u + &v)%b)
        (scale (Bin.Signed.negate &u) * scale (Bin.Signed.negate &v))%nat_fast),
      (&product (scale (Bin.Signed.negate &u)) (scale (Bin.Signed.negate &v))),
      (&product (scale (Bin.Signed.negate (&u + &v)%b)) (scale &u * scale &v)%nat_fast),
      (&product (scale &u) (scale &v)),
      (scaling.power (&u + &v)%b),
      (scaling.power (Bin.Signed.negate &u)),
      (scaling.power (Bin.Signed.negate &v)),
      (scaling.power (Bin.Signed.negate (&u + &v)%b)),
      (scaling.power &u),
      (scaling.power &v),
      <- (&exponentiation_addition_homomorphism 10%nat_fast
        (Bin.Signed.ramp (Bin.Signed.negate &u)) (Bin.Signed.ramp (Bin.Signed.negate &v))),
      <- (&exponentiation_addition_homomorphism 10%nat_fast
        (Bin.Signed.ramp &u) (Bin.Signed.ramp &v)),
      <- (&exponentiation_addition_homomorphism 10%nat_fast
        (Bin.Signed.ramp (&u + &v)%b)
        (Bin.Signed.ramp (Bin.Signed.negate &u)
          + Bin.Signed.ramp (Bin.Signed.negate &v))%nat0_fast),
      <- (&exponentiation_addition_homomorphism 10%nat_fast
        (Bin.Signed.ramp (Bin.Signed.negate (&u + &v)%b))
        (Bin.Signed.ramp &u + Bin.Signed.ramp &v)%nat0_fast)
      in |- *.
    ipso (congru (Nat0.Fast.power (Nat0.Fast.Positive 10%nat_fast)), &balance).
  }
  ipso (&positive_injectivity _ _ &facto).
Qed.

(* IEEE754.scaling.difference *)
Local Lemma difference
  : forall (x : Nat.Fast) (y : Nat.Fast),
      (scale (x - y)%b * 10 ^ y = scale (y - x)%b * 10 ^ x)%nat_fast.
Proof.
  lemma signed_addition_inversion_subtraction
    : forall (x : Bin.Signed) (y : Bin.Signed), ((x - y) + y = x)%b.
  {
    intros x y.
    mutatis mutandis in |- *.
    let proof facto := Integer.addition.inversion.subtraction
      (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y).
    ipso facto.
  }
  intros x y.
  lemma negation : Bin.Signed.negate (x - y)%b = (y - x)%b.
  {
    mutatis mutandis in |- *.
    ipso (Integer.subtraction.anticommutativity _ _).
  }
  let proof a := scaling.addition (x - y)%b (Bin.Signed.Positive &y).
  leibniz (&signed_addition_inversion_subtraction x y), &negation in &a.
  let proof b
    : (10 ^ &x * (scale (y - x)%b * Nat.Fast.Unity)
      = scale (x - y)%b * 10 ^ &y)%nat_fast
    := &a.
  match (Nat.Fast.multiplication.identity (scale (y - x)%b)) with | _ right end.
  leibniz &right in &b.
  leibniz
    (Nat.Fast.multiplication.commutativity (scale (y - x)%b) (10 ^ &x)%nat_fast), &b
    in |- *.
  quod idem est.
Qed.

(* IEEE754.scaling.negation *)
Local Lemma negation
  : forall (j : Bin.Signed), (0 <= j)%b -> scale (Bin.Signed.negate j) = Nat.Fast.Unity.
Proof.
  intros j h.
  match &j with | r | | r end.
  - mutatis mutandis in &h.
    ex
      (Integer.order.strict.irreflexivity _
        (Closure.Reflexive.left.absorption &h (Integer.order.sign.negativity _)))
      quodlibet.
  - quod idem est.
  - quod idem est.
Qed.

End scaling. (* IEEE754.scaling *)

Module exponent. (* IEEE754.exponent *)

(* With [a < x <= 2a], [d < y <= 2d] and [s * y = t * x], the fraction
 * [t * a / (s * d)] lies in [[1/2, 1)] when [y * a < x * d] and in [[1, 2)]
 * otherwise.
 *)
(* IEEE754.exponent.estimation *)
Local Lemma estimation
  : forall (a : Nat.Fast) (d : Nat.Fast) (x : Nat.Fast) (y : Nat.Fast)
      (s : Nat.Fast) (t : Nat.Fast),
      (s * y = t * x)%nat0_fast
      -> (a < x)%nat0_fast
      -> (x <= 10%nat_fast * a)%nat0_fast
      -> (d < y)%nat0_fast
      -> (y <= 10%nat_fast * d)%nat0_fast
      -> ((y * a < x * d)%nat0_fast
          -> (s * d <= 10%nat_fast * (t * a))%nat0_fast /\ (t * a < s * d)%nat0_fast)
        /\ ((x * d <= y * a)%nat0_fast
          -> (s * d <= t * a)%nat0_fast /\ (t * a < 10%nat_fast * (s * d))%nat0_fast).
Proof.
  lemma multiplication_left_commutativity
    : forall (a : Nat0.Fast) (b : Nat0.Fast) (c : Nat0.Fast), (a * (b * c) = b * (a * c))%nat0_fast.
  {
    intros a b c.
    mutatis mutandis in |- *.
    let proof facto := Nat0.multiplication.left.commutativity
      (Nat0.Fast.convert.into.nat0 &a) (Nat0.Fast.convert.into.nat0 &b)
      (Nat0.Fast.convert.into.nat0 &c).
    ipso facto.
  }
  lemma multiplication_left_order_cancellation
    : forall (k : Nat0.Fast) (m : Nat0.Fast) (n : Nat0.Fast),
        (0 < k -> k * m <= k * n -> m <= n)%nat0_fast.
  {
    intros k m n h l.
    mutatis mutandis in &h, &l |- *.
    let proof facto := Nat0.multiplication.left.order.cancellation
      (Nat0.Fast.convert.into.nat0 &k) (Nat0.Fast.convert.into.nat0 &m)
      (Nat0.Fast.convert.into.nat0 &n) &h &l.
    ipso facto.
  }
  lemma multiplication_left_order_monotonicity
    : forall (k : Nat0.Fast) (m : Nat0.Fast) (n : Nat0.Fast), (m <= n -> k * m <= k * n)%nat0_fast.
  {
    intros k m n h.
    mutatis mutandis in &h |- *.
    let proof facto := Nat0.multiplication.left.order.monotonicity
      (Nat0.Fast.convert.into.nat0 &k) (Nat0.Fast.convert.into.nat0 &m)
      (Nat0.Fast.convert.into.nat0 &n) &h.
    ipso facto.
  }
  lemma multiplication_left_order_strict_cancellation
    : forall (k : Nat0.Fast) (m : Nat0.Fast) (n : Nat0.Fast), (k * m < k * n -> m < n)%nat0_fast.
  {
    intros k m n l.
    mutatis mutandis in &l |- *.
    let proof facto := Nat0.multiplication.left.order.strict.cancellation
      (Nat0.Fast.convert.into.nat0 &k) (Nat0.Fast.convert.into.nat0 &m)
      (Nat0.Fast.convert.into.nat0 &n) &l.
    ipso facto.
  }
  lemma multiplication_left_order_strict_monotonicity
    : forall (k : Nat0.Fast) (m : Nat0.Fast) (n : Nat0.Fast),
        (0 < k -> m < n -> k * m < k * n)%nat0_fast.
  {
    intros k m n h l.
    match &k with | | c end.
    - mutatis mutandis in &h.
      ex (Nat0.order.strict.irreflexivity _ &h) quodlibet.
    - mutatis mutandis in &l |- *.
      let proof facto := Nat0.multiplication.left.order.strict.monotonicity
        (Nat.Fast.convert.into.nat &c) (Nat0.Fast.convert.into.nat0 &m)
        (Nat0.Fast.convert.into.nat0 &n) &l.
      ipso facto.
  }
  lemma positive_order_positivity
    : forall (x : Nat.Fast), (0 < Nat0.Fast.Positive x)%nat0_fast.
  {
    intro x.
    mutatis mutandis in |- *.
    ipso (Nat0.positive.order.positivity (Nat.Fast.convert.into.nat &x)).
  }
  intros a d x y s t identity a_below a_above d_below d_above.
  let proof positive_y := &positive_order_positivity &y.
  let proof positive_t := &positive_order_positivity &t.
  lemma shifted
    : forall (z : Nat0.Fast),
        (Nat0.Fast.Positive &y * (Nat0.Fast.Positive &s * z)
        = Nat0.Fast.Positive &t * (Nat0.Fast.Positive &x * z))%nat0_fast.
  {
    intro z.
    leibniz
      <- (Nat0.Fast.multiplication.associativity
        (Nat0.Fast.Positive &y) (Nat0.Fast.Positive &s) &z),
      (Nat0.Fast.multiplication.commutativity (Nat0.Fast.Positive &y) (Nat0.Fast.Positive &s)),
      &identity,
      (Nat0.Fast.multiplication.associativity (Nat0.Fast.Positive &t) (Nat0.Fast.Positive &x) &z)
      in |- *.
    quod idem est.
  }
  divide et impera.
  - intro less.
    divide et impera.
    + lemma raised
        : (Nat0.Fast.Positive &y * (Nat0.Fast.Positive &s * Nat0.Fast.Positive &d)
          <= Nat0.Fast.Positive &y
            * (Nat0.Fast.Positive 10%nat_fast
              * (Nat0.Fast.Positive &t * Nat0.Fast.Positive &a)))%nat0_fast.
      {
        leibniz
          (&shifted (Nat0.Fast.Positive &d)),
          (&multiplication_left_commutativity
            (Nat0.Fast.Positive &y) (Nat0.Fast.Positive 10%nat_fast)
            (Nat0.Fast.Positive &t * Nat0.Fast.Positive &a)%nat0_fast),
          (&multiplication_left_commutativity
            (Nat0.Fast.Positive &y) (Nat0.Fast.Positive &t) (Nat0.Fast.Positive &a)),
          (&multiplication_left_commutativity
            (Nat0.Fast.Positive 10%nat_fast) (Nat0.Fast.Positive &t)
            (Nat0.Fast.Positive &y * Nat0.Fast.Positive &a)%nat0_fast)
          in |- *.
        let proof first
          := &multiplication_left_order_monotonicity (Nat0.Fast.Positive &d) _ _ &a_above.
        leibniz
          (Nat0.Fast.multiplication.commutativity (Nat0.Fast.Positive &d) (Nat0.Fast.Positive &x)),
          (Nat0.Fast.multiplication.commutativity
            (Nat0.Fast.Positive &d)
            (Nat0.Fast.Positive 10%nat_fast * Nat0.Fast.Positive &a)%nat0_fast)
          in &first.
        let proof second
          := &multiplication_left_order_strict_monotonicity
            (Nat0.Fast.Positive 10%nat_fast * Nat0.Fast.Positive &a)%nat0_fast _ _
            (&positive_order_positivity (10 * &a)%nat_fast) &d_below.
        leibniz
          (Nat0.Fast.multiplication.associativity
            (Nat0.Fast.Positive 10%nat_fast) (Nat0.Fast.Positive &a) (Nat0.Fast.Positive &y)),
          (Nat0.Fast.multiplication.commutativity (Nat0.Fast.Positive &a) (Nat0.Fast.Positive &y))
          in &second.
        ipso
          (&multiplication_left_order_monotonicity (Nat0.Fast.Positive &t) _ _
            (Closure.Reflexive.inclusion _ _ (Closure.Reflexive.left.absorption &first &second))).
      }
      ipso (&multiplication_left_order_cancellation _ _ _ &positive_y &raised).
    + lemma raised
        : (Nat0.Fast.Positive &y * (Nat0.Fast.Positive &t * Nat0.Fast.Positive &a)
          < Nat0.Fast.Positive &y * (Nat0.Fast.Positive &s * Nat0.Fast.Positive &d))%nat0_fast.
      {
        leibniz
          (&shifted (Nat0.Fast.Positive &d)),
          (&multiplication_left_commutativity
            (Nat0.Fast.Positive &y) (Nat0.Fast.Positive &t) (Nat0.Fast.Positive &a))
          in |- *.
        ipso
          (&multiplication_left_order_strict_monotonicity
            (Nat0.Fast.Positive &t) _ _ &positive_t &less).
      }
      ipso (&multiplication_left_order_strict_cancellation _ _ _ &raised).
  - intro more.
    divide et impera.
    + lemma raised
        : (Nat0.Fast.Positive &y * (Nat0.Fast.Positive &s * Nat0.Fast.Positive &d)
          <= Nat0.Fast.Positive &y * (Nat0.Fast.Positive &t * Nat0.Fast.Positive &a))%nat0_fast.
      {
        leibniz
          (&shifted (Nat0.Fast.Positive &d)),
          (&multiplication_left_commutativity
            (Nat0.Fast.Positive &y) (Nat0.Fast.Positive &t) (Nat0.Fast.Positive &a))
          in |- *.
        ipso (&multiplication_left_order_monotonicity (Nat0.Fast.Positive &t) _ _ &more).
      }
      ipso (&multiplication_left_order_cancellation _ _ _ &positive_y &raised).
    + lemma raised
        : (Nat0.Fast.Positive &y * (Nat0.Fast.Positive &t * Nat0.Fast.Positive &a)
          < Nat0.Fast.Positive &y
            * (Nat0.Fast.Positive 10%nat_fast
              * (Nat0.Fast.Positive &s * Nat0.Fast.Positive &d)))%nat0_fast.
      {
        leibniz
          (&multiplication_left_commutativity
            (Nat0.Fast.Positive &y) (Nat0.Fast.Positive &t) (Nat0.Fast.Positive &a)),
          (&multiplication_left_commutativity
            (Nat0.Fast.Positive &y) (Nat0.Fast.Positive 10%nat_fast)
            (Nat0.Fast.Positive &s * Nat0.Fast.Positive &d)%nat0_fast),
          (&shifted (Nat0.Fast.Positive &d)),
          (&multiplication_left_commutativity
            (Nat0.Fast.Positive 10%nat_fast) (Nat0.Fast.Positive &t)
            (Nat0.Fast.Positive &x * Nat0.Fast.Positive &d)%nat0_fast)
          in |- *.
        let proof first
          := &multiplication_left_order_strict_monotonicity
            (Nat0.Fast.Positive &y) _ _ &positive_y &a_below.
        let proof second
          := &multiplication_left_order_monotonicity (Nat0.Fast.Positive &x) _ _ &d_above.
        leibniz
          (Nat0.Fast.multiplication.commutativity (Nat0.Fast.Positive &x) (Nat0.Fast.Positive &y)),
          (&multiplication_left_commutativity
            (Nat0.Fast.Positive &x) (Nat0.Fast.Positive 10%nat_fast) (Nat0.Fast.Positive &d))
          in &second.
        ipso
          (&multiplication_left_order_strict_monotonicity (Nat0.Fast.Positive &t) _ _
            &positive_t (Closure.Reflexive.right.absorption &first &second)).
      }
      ipso (&multiplication_left_order_strict_cancellation _ _ _ &raised).
Qed.

End exponent. (* IEEE754.exponent *)

(* A [Rational.make] of binary numbers compares as the cross products do. *)
Module fraction. (* IEEE754.fraction *)

(* IEEE754.fraction.embedding *)
Local Lemma embedding
  : forall (u : Nat0.Fast) (v : Nat.Fast),
      (Nat0.Fast.convert.into.nat0 u * Nat.Fast.convert.into.nat v)%z
      = Nat0.Fast.convert.into.nat0 (u * Nat0.Fast.Positive v)%nat0_fast.
Proof.
  intros u v.
  match &u with | | p end.
  - quod idem est.
  - simpl in |- *.
    leibniz (Nat.Fast.conversion.multiplication &p &v) in |- *.
    quod idem est.
Qed.

(* IEEE754.fraction.comparison *)
Local Lemma comparison
  : forall (x : Nat0.Fast) (y : Nat0.Fast),
      Integer.compare (Nat0.Fast.convert.into.nat0 x) (Nat0.Fast.convert.into.nat0 y)
      = Nat0.Fast.compare x y.
Proof.
  intros x y.
  leibniz (Nat0.Fast.conversion.comparison &x &y) in |- *.
  match &x with | | p end; match &y with | | q end; quod idem est.
Qed.

(* IEEE754.fraction.equality *)
Local Lemma equality
  : forall (u : Nat0.Fast) (v : Nat.Fast) (u' : Nat0.Fast) (v' : Nat.Fast),
      Rational.make (Nat0.Fast.convert.into.nat0 u) (Nat.Fast.convert.into.nat v)
      = Rational.make (Nat0.Fast.convert.into.nat0 u') (Nat.Fast.convert.into.nat v')
      <-> (u * Nat0.Fast.Positive v' = u' * Nat0.Fast.Positive v)%nat0_fast.
Proof.
  intros u v u' v'.
  let proof c :=
    Rational.making.characterisation
      (Nat0.Fast.convert.into.nat0 &u) (Nat.Fast.convert.into.nat &v)
      (Nat0.Fast.convert.into.nat0 &u') (Nat.Fast.convert.into.nat &v').
  leibniz (fraction.embedding &u &v'), (fraction.embedding &u' &v) in &c.
  divide et impera.
  - intro h.
    let proof i := modus aequans &c, &h.
    ipso (Nat0.Fast.conversion.injectivity (Integer.embedding.injectivity &i)).
  - intro h.
    lemma facto
      : Integer.convert.from.nat0
          (Nat0.Fast.convert.into.nat0 (&u * Nat0.Fast.Positive &v')%nat0_fast)
        = Integer.convert.from.nat0
            (Nat0.Fast.convert.into.nat0 (&u' * Nat0.Fast.Positive &v)%nat0_fast).
    {
      leibniz &h in |- *.
      quod idem est.
    }
    ipso (modus aequans &c, &facto).
Qed.

(* IEEE754.fraction.order *)
Local Lemma order
  : forall (u : Nat0.Fast) (v : Nat.Fast) (u' : Nat0.Fast) (v' : Nat.Fast),
      (Rational.make (Nat0.Fast.convert.into.nat0 u) (Nat.Fast.convert.into.nat v)
      < Rational.make (Nat0.Fast.convert.into.nat0 u') (Nat.Fast.convert.into.nat v'))%q
      <-> (u * Nat0.Fast.Positive v' < u' * Nat0.Fast.Positive v)%nat0_fast.
Proof.
  intros u v u' v'.
  let proof c :=
    Rational.making.order.strict.characterisation
      (Nat0.Fast.convert.into.nat0 &u) (Nat.Fast.convert.into.nat &v)
      (Nat0.Fast.convert.into.nat0 &u') (Nat.Fast.convert.into.nat &v').
  leibniz (fraction.embedding &u &v'), (fraction.embedding &u' &v) in &c.
  let proof i :=
    Ordered.comparison.strict.specification (compare := Integer.compare)
      (Nat0.Fast.convert.into.nat0 (&u * Nat0.Fast.Positive &v')%nat0_fast)
      (Nat0.Fast.convert.into.nat0 (&u' * Nat0.Fast.Positive &v)%nat0_fast).
  let proof n :=
    Ordered.comparison.strict.specification (compare := Nat0.Fast.compare)
      (&u * Nat0.Fast.Positive &v')%nat0_fast (&u' * Nat0.Fast.Positive &v)%nat0_fast.
  leibniz
    (fraction.comparison
      (&u * Nat0.Fast.Positive &v')%nat0_fast (&u' * Nat0.Fast.Positive &v)%nat0_fast)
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

(* IEEE754.value.order *)
Local Lemma order
  : forall (u : Nat0.Fast) (v : Nat.Fast) (u' : Nat0.Fast) (v' : Nat.Fast) (g : Bin.Signed),
      (value 0%bit u v g < value 0%bit u' v' g)%q
      <-> (u * Nat0.Fast.Positive v' < u' * Nat0.Fast.Positive v)%nat0_fast.
Proof.
  lemma multiplication_interchange
    : forall (a : Nat0.Fast) (b : Nat0.Fast) (c : Nat0.Fast) (d : Nat0.Fast),
        ((a * b) * (c * d) = (a * c) * (b * d))%nat0_fast.
  {
    intros a b c d.
    mutatis mutandis in |- *.
    let proof facto := Nat0.multiplication.interchange
      (Nat0.Fast.convert.into.nat0 &a) (Nat0.Fast.convert.into.nat0 &b)
      (Nat0.Fast.convert.into.nat0 &c) (Nat0.Fast.convert.into.nat0 &d).
    ipso facto.
  }
  lemma multiplication_left_order_strict_cancellation
    : forall (k : Nat0.Fast) (m : Nat0.Fast) (n : Nat0.Fast), (k * m < k * n -> m < n)%nat0_fast.
  {
    intros k m n l.
    mutatis mutandis in &l |- *.
    let proof facto := Nat0.multiplication.left.order.strict.cancellation
      (Nat0.Fast.convert.into.nat0 &k) (Nat0.Fast.convert.into.nat0 &m)
      (Nat0.Fast.convert.into.nat0 &n) &l.
    ipso facto.
  }
  lemma multiplication_left_order_strict_monotonicity
    : forall (k : Nat0.Fast) (m : Nat0.Fast) (n : Nat0.Fast),
        (0 < k -> m < n -> k * m < k * n)%nat0_fast.
  {
    intros k m n h l.
    match &k with | | c end.
    - mutatis mutandis in &h.
      ex (Nat0.order.strict.irreflexivity _ &h) quodlibet.
    - mutatis mutandis in &l |- *.
      let proof facto := Nat0.multiplication.left.order.strict.monotonicity
        (Nat.Fast.convert.into.nat &c) (Nat0.Fast.convert.into.nat0 &m)
        (Nat0.Fast.convert.into.nat0 &n) &l.
      ipso facto.
  }
  lemma positive_order_positivity
    : forall (x : Nat.Fast), (0 < Nat0.Fast.Positive x)%nat0_fast.
  {
    intro x.
    mutatis mutandis in |- *.
    ipso (Nat0.positive.order.positivity (Nat.Fast.convert.into.nat &x)).
  }
  intros u v u' v' g.
  let proof f
    : (value 0%bit &u &v &g < value 0%bit &u' &v' &g)%q
      <-> ((Nat0.Fast.Positive (scale &g) * &u)
            * (Nat0.Fast.Positive (scale (Bin.Signed.negate &g)) * Nat0.Fast.Positive &v')
          < (Nat0.Fast.Positive (scale &g) * &u')
            * (Nat0.Fast.Positive (scale (Bin.Signed.negate &g)) * Nat0.Fast.Positive &v))%nat0_fast
    := fraction.order
      (Nat0.Fast.Positive (scale &g) * &u)%nat0_fast (scale (Bin.Signed.negate &g) * &v)%nat_fast
      (Nat0.Fast.Positive (scale &g) * &u')%nat0_fast (scale (Bin.Signed.negate &g) * &v')%nat_fast.
  leibniz
    (&multiplication_interchange
      (Nat0.Fast.Positive (scale &g)) &u
      (Nat0.Fast.Positive (scale (Bin.Signed.negate &g))) (Nat0.Fast.Positive &v')),
    (&multiplication_interchange
      (Nat0.Fast.Positive (scale &g)) &u'
      (Nat0.Fast.Positive (scale (Bin.Signed.negate &g))) (Nat0.Fast.Positive &v))
    in &f.
  let proof k
    : (0
      < Nat0.Fast.Positive (scale &g) * Nat0.Fast.Positive (scale (Bin.Signed.negate &g)))%nat0_fast
    := &positive_order_positivity (scale &g * scale (Bin.Signed.negate &g))%nat_fast.
  divide et impera.
  - intro h.
    ipso (&multiplication_left_order_strict_cancellation _ _ _ (modus aequans &f, &h)).
  - intro h.
    ipso (modus aequans &f, (&multiplication_left_order_strict_monotonicity _ _ _ &k &h)).
Qed.

(* IEEE754.value.equality *)
Local Lemma equality
  : forall (u : Nat0.Fast) (v : Nat.Fast) (u' : Nat0.Fast) (v' : Nat.Fast) (g : Bin.Signed),
      value 0%bit u v g = value 0%bit u' v' g
      <-> (u * Nat0.Fast.Positive v' = u' * Nat0.Fast.Positive v)%nat0_fast.
Proof.
  lemma multiplication_interchange
    : forall (a : Nat0.Fast) (b : Nat0.Fast) (c : Nat0.Fast) (d : Nat0.Fast),
        ((a * b) * (c * d) = (a * c) * (b * d))%nat0_fast.
  {
    intros a b c d.
    mutatis mutandis in |- *.
    let proof facto := Nat0.multiplication.interchange
      (Nat0.Fast.convert.into.nat0 &a) (Nat0.Fast.convert.into.nat0 &b)
      (Nat0.Fast.convert.into.nat0 &c) (Nat0.Fast.convert.into.nat0 &d).
    ipso facto.
  }
  lemma multiplication_left_cancellation
    : forall (k : Nat0.Fast) (m : Nat0.Fast) (n : Nat0.Fast),
        (0 < k)%nat0_fast -> (k * m = k * n)%nat0_fast -> m = n.
  {
    intros k m n h e.
    mutatis mutandis in &h, &e |- *.
    let proof facto := Nat0.multiplication.left.cancellation
      (Nat0.Fast.convert.into.nat0 &k) (Nat0.Fast.convert.into.nat0 &m)
      (Nat0.Fast.convert.into.nat0 &n) &h &e.
    ipso facto.
  }
  lemma positive_order_positivity
    : forall (x : Nat.Fast), (0 < Nat0.Fast.Positive x)%nat0_fast.
  {
    intro x.
    mutatis mutandis in |- *.
    ipso (Nat0.positive.order.positivity (Nat.Fast.convert.into.nat &x)).
  }
  intros u v u' v' g.
  let proof f
    : value 0%bit &u &v &g = value 0%bit &u' &v' &g
      <-> ((Nat0.Fast.Positive (scale &g) * &u)
            * (Nat0.Fast.Positive (scale (Bin.Signed.negate &g)) * Nat0.Fast.Positive &v')
          = (Nat0.Fast.Positive (scale &g) * &u')
            * (Nat0.Fast.Positive (scale (Bin.Signed.negate &g)) * Nat0.Fast.Positive &v))%nat0_fast
    := fraction.equality
      (Nat0.Fast.Positive (scale &g) * &u)%nat0_fast (scale (Bin.Signed.negate &g) * &v)%nat_fast
      (Nat0.Fast.Positive (scale &g) * &u')%nat0_fast (scale (Bin.Signed.negate &g) * &v')%nat_fast.
  leibniz
    (&multiplication_interchange
      (Nat0.Fast.Positive (scale &g)) &u
      (Nat0.Fast.Positive (scale (Bin.Signed.negate &g))) (Nat0.Fast.Positive &v')),
    (&multiplication_interchange
      (Nat0.Fast.Positive (scale &g)) &u'
      (Nat0.Fast.Positive (scale (Bin.Signed.negate &g))) (Nat0.Fast.Positive &v))
    in &f.
  let proof k
    : (0
      < Nat0.Fast.Positive (scale &g) * Nat0.Fast.Positive (scale (Bin.Signed.negate &g)))%nat0_fast
    := &positive_order_positivity (scale &g * scale (Bin.Signed.negate &g))%nat_fast.
  divide et impera.
  - intro h.
    ipso (&multiplication_left_cancellation _ _ _ &k (modus aequans &f, &h)).
  - intro h.
    lemma facto
      : ((Nat0.Fast.Positive (scale &g) * Nat0.Fast.Positive (scale (Bin.Signed.negate &g)))
          * (&u * Nat0.Fast.Positive &v')
        = (Nat0.Fast.Positive (scale &g) * Nat0.Fast.Positive (scale (Bin.Signed.negate &g)))
          * (&u' * Nat0.Fast.Positive &v))%nat0_fast.
    {
      leibniz &h in |- *.
      quod idem est.
    }
    ipso (modus aequans &f, &facto).
Qed.

(* [a / d * 2^(t + g)] is [(a * 2^t) / d * 2^g], the power of two [2^t] in
 * the numerator or the denominator by the sign of [t].
 *)
(* IEEE754.value.scaling *)
Local Lemma scaling
  : forall (n : Nat0.Fast) (d : Nat.Fast) (t : Bin.Signed) (g : Bin.Signed),
      value 0%bit n d (t + g)%b
      = value 0%bit
          (Nat0.Fast.Positive (scale t) * n)%nat0_fast (scale (Bin.Signed.negate t) * d)%nat_fast g.
Proof.
  lemma multiplication_interchange
    : forall (a : Nat0.Fast) (b : Nat0.Fast) (c : Nat0.Fast) (d : Nat0.Fast),
        ((a * b) * (c * d) = (a * c) * (b * d))%nat0_fast.
  {
    intros a b c d.
    mutatis mutandis in |- *.
    let proof facto := Nat0.multiplication.interchange
      (Nat0.Fast.convert.into.nat0 &a) (Nat0.Fast.convert.into.nat0 &b)
      (Nat0.Fast.convert.into.nat0 &c) (Nat0.Fast.convert.into.nat0 &d).
    ipso facto.
  }
  intros n d t g.
  let proof f
    : value 0%bit &n &d (&t + &g)%b
      = value 0%bit
          (Nat0.Fast.Positive (scale &t) * &n)%nat0_fast
          (scale (Bin.Signed.negate &t) * &d)%nat_fast &g
      <-> ((Nat0.Fast.Positive (scale (&t + &g)%b) * &n)
            * (Nat0.Fast.Positive (scale (Bin.Signed.negate &g))
              * (Nat0.Fast.Positive (scale (Bin.Signed.negate &t)) * Nat0.Fast.Positive &d))
          = (Nat0.Fast.Positive (scale &g) * (Nat0.Fast.Positive (scale &t) * &n))
            * (Nat0.Fast.Positive (scale (Bin.Signed.negate (&t + &g)%b))
              * Nat0.Fast.Positive &d))%nat0_fast
    := fraction.equality
      (Nat0.Fast.Positive (scale (&t + &g)%b) * &n)%nat0_fast
      (scale (Bin.Signed.negate (&t + &g)%b) * &d)%nat_fast
      (Nat0.Fast.Positive (scale &g) * (Nat0.Fast.Positive (scale &t) * &n))%nat0_fast
      (scale (Bin.Signed.negate &g) * (scale (Bin.Signed.negate &t) * &d))%nat_fast.
  lemma balance
    : (Nat0.Fast.Positive (scale (&t + &g)%b)
        * (Nat0.Fast.Positive (scale (Bin.Signed.negate &g))
          * Nat0.Fast.Positive (scale (Bin.Signed.negate &t)))
      = (Nat0.Fast.Positive (scale &g) * Nat0.Fast.Positive (scale &t))
        * Nat0.Fast.Positive (scale (Bin.Signed.negate (&t + &g)%b)))%nat0_fast.
  {
    let proof a
      : Nat0.Fast.Positive
          (scale (&t + &g)%b
            * (scale (Bin.Signed.negate &t) * scale (Bin.Signed.negate &g)))%nat_fast
        = Nat0.Fast.Positive
            (scale (Bin.Signed.negate (&t + &g)%b) * (scale &t * scale &g))%nat_fast
      := congru Nat0.Fast.Positive, (scaling.addition &t &g).
    let proof b
      : (Nat0.Fast.Positive (scale (&t + &g)%b)
          * (Nat0.Fast.Positive (scale (Bin.Signed.negate &t))
            * Nat0.Fast.Positive (scale (Bin.Signed.negate &g)))
        = Nat0.Fast.Positive (scale (Bin.Signed.negate (&t + &g)%b))
          * (Nat0.Fast.Positive (scale &t) * Nat0.Fast.Positive (scale &g)))%nat0_fast
      := &a.
    leibniz
      (Nat0.Fast.multiplication.commutativity
        (Nat0.Fast.Positive (scale (Bin.Signed.negate &t)))
        (Nat0.Fast.Positive (scale (Bin.Signed.negate &g))))
      in &b.
    leibniz
      &b,
      (Nat0.Fast.multiplication.commutativity
        (Nat0.Fast.Positive (scale &g) * Nat0.Fast.Positive (scale &t))%nat0_fast
        (Nat0.Fast.Positive (scale (Bin.Signed.negate (&t + &g)%b)))),
      (Nat0.Fast.multiplication.commutativity
        (Nat0.Fast.Positive (scale &g)) (Nat0.Fast.Positive (scale &t)))
      in |- *.
    quod idem est.
  }
  lemma facto
    : ((Nat0.Fast.Positive (scale (&t + &g)%b) * &n)
        * (Nat0.Fast.Positive (scale (Bin.Signed.negate &g))
          * (Nat0.Fast.Positive (scale (Bin.Signed.negate &t)) * Nat0.Fast.Positive &d))
      = (Nat0.Fast.Positive (scale &g) * (Nat0.Fast.Positive (scale &t) * &n))
        * (Nat0.Fast.Positive (scale (Bin.Signed.negate (&t + &g)%b))
          * Nat0.Fast.Positive &d))%nat0_fast.
  {
    leibniz
      <- (Nat0.Fast.multiplication.associativity
        (Nat0.Fast.Positive (scale (Bin.Signed.negate &g)))
        (Nat0.Fast.Positive (scale (Bin.Signed.negate &t)))
        (Nat0.Fast.Positive &d)),
      (&multiplication_interchange
        (Nat0.Fast.Positive (scale (&t + &g)%b)) &n
        (Nat0.Fast.Positive (scale (Bin.Signed.negate &g))
          * Nat0.Fast.Positive (scale (Bin.Signed.negate &t)))%nat0_fast
        (Nat0.Fast.Positive &d)),
      <- (Nat0.Fast.multiplication.associativity
        (Nat0.Fast.Positive (scale &g)) (Nat0.Fast.Positive (scale &t)) &n),
      (&multiplication_interchange
        (Nat0.Fast.Positive (scale &g) * Nat0.Fast.Positive (scale &t))%nat0_fast &n
        (Nat0.Fast.Positive (scale (Bin.Signed.negate (&t + &g)%b)))
        (Nat0.Fast.Positive &d)),
      &balance
      in |- *.
    quod idem est.
  }
  ipso (modus aequans &f, &facto).
Qed.

(* IEEE754.value.zero *)
Local Lemma zero
  : forall (s : Bit) (d : Nat.Fast) (e : Bin.Signed), value s 0%nat0_fast d e = Rational.Zero.
Proof.
  intros s d e.
  match &s with | | end.
  - ipso (Rational.making.annihilation _).
  - lemma facto
      : Rational.negate
          (Rational.make
            Integer.Zero (Nat.Fast.convert.into.nat (scale (Bin.Signed.negate &e) * &d)%nat_fast))
        = Rational.Zero.
    {
      leibniz
        (Rational.making.annihilation
          (Nat.Fast.convert.into.nat (scale (Bin.Signed.negate &e) * &d)%nat_fast))
        in |- *.
      ipso (Rational.making.annihilation Nat.One).
    }
    ipso &facto.
Qed.

(* IEEE754.value.positivity *)
Local Lemma positivity
  : forall (a : Nat.Fast) (d : Nat.Fast) (e : Bin.Signed), (Rational.Zero < value 0%bit a d e)%q.
Proof.
  lemma positive_order_positivity
    : forall (x : Nat.Fast), (0 < Nat0.Fast.Positive x)%nat0_fast.
  {
    intro x.
    mutatis mutandis in |- *.
    ipso (Nat0.positive.order.positivity (Nat.Fast.convert.into.nat &x)).
  }
  intros a d e.
  let proof f
    := fraction.order
      0%nat0_fast Nat.Fast.Unity
      (Nat0.Fast.Positive (scale &e) * a)%nat0_fast (scale (Bin.Signed.negate &e) * &d)%nat_fast.
  let proof p
    : (0%nat0_fast * Nat0.Fast.Positive (scale (Bin.Signed.negate &e) * &d)%nat_fast
      < (Nat0.Fast.Positive (scale &e) * a) * Nat0.Fast.Positive Nat.Fast.Unity)%nat0_fast
    := &positive_order_positivity ((scale &e * &a) * Nat.Fast.Unity)%nat_fast.
  let proof g
    : (Rational.make Integer.Zero Nat.One < value 0%bit a &d &e)%q
    := modus aequans &f, &p.
  leibniz (Rational.making.annihilation Nat.One) in &g.
  ipso &g.
Qed.

(* IEEE754.value.negativity *)
Local Lemma negativity
  : forall (a : Nat.Fast) (d : Nat.Fast) (e : Bin.Signed), (value 1%bit a d e < Rational.Zero)%q.
Proof.
  intros a d e.
  let proof g
    := Rational.addition.order.strict.monotonicity
      (Rational.negate (value 0%bit a &d &e)) Rational.Zero (value 0%bit a &d &e)
      (value.positivity &a &d &e).
  leibniz
    (Rational.addition.right.identity (Rational.negate (value 0%bit a &d &e))),
    (Rational.addition.left.inverse (value 0%bit a &d &e))
    in &g.
  ipso &g.
Qed.

(* Equal values of positive fractions have one sign and one magnitude. *)
(* IEEE754.value.sign *)
Local Lemma sign
  : forall (s1 : Bit) (a1 : Nat.Fast) (d1 : Nat.Fast) (e1 : Bin.Signed)
      (s2 : Bit) (a2 : Nat.Fast) (d2 : Nat.Fast) (e2 : Bin.Signed),
      value s1 a1 d1 e1 = value s2 a2 d2 e2
      -> s1 = s2 /\ value 0%bit a1 d1 e1 = value 0%bit a2 d2 e2.
Proof.
  intros s1 a1 d1 e1 s2 a2 d2 e2 h.
  match &s1 with | | end; match &s2 with | | end.
  - ipso (conjoin (refl _), &h).
  - let proof p := value.positivity &a1 &d1 &e1.
    leibniz &h in &p.
    ex
      (Ordered.order.strict.irreflexivity (compare := Rational.compare) _
        (Rational.order.strict.transitivity _ _ _ &p (value.negativity &a2 &d2 &e2)))
      quodlibet.
  - let proof p := value.negativity &a1 &d1 &e1.
    leibniz &h in &p.
    ex
      (Ordered.order.strict.irreflexivity (compare := Rational.compare) _
        (Rational.order.strict.transitivity _ _ _ (value.positivity &a2 &d2 &e2) &p))
      quodlibet.
  - divide et impera.
    + quod idem est.
    + let proof n
        : Rational.negate (value 0%bit a1 &d1 &e1) = Rational.negate (value 0%bit a2 &d2 &e2)
        := &h.
      lemma facto
        : Rational.add (value 0%bit a1 &d1 &e1) (Rational.negate (value 0%bit a1 &d1 &e1))
          = Rational.add (value 0%bit a2 &d2 &e2) (Rational.negate (value 0%bit a1 &d1 &e1)).
      {
        leibniz
          (Rational.addition.right.inverse (value 0%bit a1 &d1 &e1)),
          &n,
          (Rational.addition.right.inverse (value 0%bit a2 &d2 &e2))
          in |- *.
        quod idem est.
      }
      ipso (Rational.addition.right.cancellation _ _ _ &facto).
Qed.

(* IEEE754.value.monotonicity *)
Local Lemma monotonicity
  : forall (u : Bin.Signed) (v : Bin.Signed),
      (u <= v)%b
      -> (value 0%bit 1%nat0_fast Nat.Fast.Unity u <= value 0%bit 1%nat0_fast Nat.Fast.Unity v)%q.
Proof.
  lemma signed_addition_inversion_subtraction
    : forall (x : Bin.Signed) (y : Bin.Signed), ((x - y) + y = x)%b.
  {
    intros x y.
    mutatis mutandis in |- *.
    let proof facto := Integer.addition.inversion.subtraction
      (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y).
    ipso facto.
  }
  lemma signed_addition_right_inverse : forall (x : Bin.Signed), (x + Bin.Signed.negate x = 0)%b.
  {
    intro x.
    mutatis mutandis in |- *.
    ipso (Integer.addition.right.inverse (Bin.Signed.convert.into.integer &x)).
  }
  lemma signed_order_sign_negativity : forall (p : Nat.Fast), (Bin.Signed.Negative p < 0)%b.
  {
    intro p.
    mutatis mutandis in |- *.
    ipso (Integer.order.sign.negativity (Nat.Fast.convert.into.nat &p)).
  }
  lemma signed_order_strict_irreflexivity : forall (x : Bin.Signed), ~ (x < x)%b.
  {
    intro x.
    mutatis mutandis in |- *.
    ipso (Integer.order.strict.irreflexivity (Bin.Signed.convert.into.integer &x)).
  }
  lemma signed_order_subtraction_positivity
    : forall (x : Bin.Signed) (y : Bin.Signed), (x < y <-> 0 < y - x)%b.
  {
    intros x y.
    divide et impera.
    - intro h.
      mutatis mutandis in &h |- *.
      let proof facto := modus aequans
        (Integer.order.subtraction.positivity
          (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y)),
        &h.
      ipso facto.
    - intro h.
      mutatis mutandis in &h |- *.
      let proof facto := modus aequans
        (Integer.order.subtraction.positivity
          (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y)),
        &h.
      ipso facto.
  }
  lemma signed_subtraction_specification
    : forall (x : Bin.Signed) (y : Bin.Signed), (x - y = x + Bin.Signed.negate y)%b.
  {
    intros x y.
    mutatis mutandis in |- *.
    let proof facto := Integer.subtraction.specification
      (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y).
    ipso facto.
  }
  lemma order_succession
    : forall (m : Nat0.Fast) (n : Nat0.Fast),
        (m < n -> m + (Nat0.Fast.Positive Nat.Fast.Unity) <= n)%nat0_fast.
  {
    intros m n h.
    mutatis mutandis in &h |- *.
    let proof facto := Nat0.order.succession
      (Nat0.Fast.convert.into.nat0 &m) (Nat0.Fast.convert.into.nat0 &n) &h.
    ipso facto.
  }
  lemma positive_order_positivity
    : forall (x : Nat.Fast), (0 < Nat0.Fast.Positive x)%nat0_fast.
  {
    intro x.
    mutatis mutandis in |- *.
    ipso (Nat0.positive.order.positivity (Nat.Fast.convert.into.nat &x)).
  }
  intros u v h.
  let proof s := value.scaling 1%nat0_fast Nat.Fast.Unity (v - u)%b &u.
  leibniz (&signed_addition_inversion_subtraction &v &u) in &s.
  leibniz &s in |- *.
  simpl Bin.Signed.LessThanOrEqualTo, Closure.Reflexive.T in &h.
  simpl Rational.LessThanOrEqualTo, Closure.Reflexive.T in |- *.
  match &h with | same | less end.
  - leibniz
      &same, (&signed_subtraction_specification &v &v), (&signed_addition_right_inverse &v)
      in |- *.
    ipso (disjoin (refl _), _).
  - let proof p := modus aequans (&signed_order_subtraction_positivity &u &v), &less.
    match ((&v - &u)%b) with | r | | r end.
    + ex
        (&signed_order_strict_irreflexivity _
          (Bin.Signed.order.strict.transitivity &p (&signed_order_sign_negativity &r)))
        quodlibet.
    + ex (&signed_order_strict_irreflexivity _ &p) quodlibet.
    + let proof one
        : (Nat0.Fast.Positive Nat.Fast.Unity <= Nat0.Fast.Positive (10 ^ &r)%nat_fast)%nat0_fast
        := &order_succession _ _ (&positive_order_positivity (10 ^ &r)%nat_fast).
      simpl Nat0.Fast.LessThanOrEqualTo, Closure.Reflexive.T in &one.
      match (Nat0.Fast.multiplication.identity (Nat0.Fast.Positive (10 ^ &r)%nat_fast))
        with | _ unit end.
      match &one with | equal | below end.
      * lemma facto
          : (1%nat0_fast * Nat0.Fast.Positive (Nat.Fast.Unity * Nat.Fast.Unity)%nat_fast
            = (Nat0.Fast.Positive (10 ^ &r)%nat_fast * 1%nat0_fast)
              * Nat0.Fast.Positive Nat.Fast.Unity)%nat0_fast.
        {
          leibniz &unit, &unit in |- *.
          ipso &equal.
        }
        ipso
          (disjoin
            (modus aequans
              (value.equality
                1%nat0_fast Nat.Fast.Unity
                (Nat0.Fast.Positive (10 ^ &r)%nat_fast * 1%nat0_fast)%nat0_fast
                (Nat.Fast.Unity * Nat.Fast.Unity)%nat_fast &u),
              &facto),
            _).
      * lemma facto
          : (1%nat0_fast * Nat0.Fast.Positive (Nat.Fast.Unity * Nat.Fast.Unity)%nat_fast
            < (Nat0.Fast.Positive (10 ^ &r)%nat_fast * 1%nat0_fast)
              * Nat0.Fast.Positive Nat.Fast.Unity)%nat0_fast.
        {
          leibniz &unit, &unit in |- *.
          ipso &below.
        }
        ipso
          (disjoin
            _,
            (modus aequans
              (value.order
                1%nat0_fast Nat.Fast.Unity
                (Nat0.Fast.Positive (10 ^ &r)%nat_fast * 1%nat0_fast)%nat0_fast
                (Nat.Fast.Unity * Nat.Fast.Unity)%nat_fast &u),
              &facto)).
Qed.

End value. (* IEEE754.value *)

Module leading. (* IEEE754.leading *)

(* The exponent [E] of the leading bit of [a / d * 2^e], computed from the
 * lengths and one comparison, has [2^E <= a / d * 2^e < 2^(E + 1)].
 *)
(* IEEE754.leading.bounds *)
Local Lemma bounds
  : forall (a : Nat.Fast) (d : Nat.Fast) (e : Bin.Signed) (E : Bin.Signed),
      E
      = match
          Nat0.Fast.less_than (10 ^ Nat.Fast.length d * a)%nat_fast (10 ^ Nat.Fast.length a * d)%nat_fast
        with
        | true  => (Nat.Fast.length a - Nat.Fast.length d + e - 1)%b
        | false => (Nat.Fast.length a - Nat.Fast.length d + e)%b
        end
      -> (value 0%bit 1%nat0_fast Nat.Fast.Unity E <= value 0%bit a d e)%q
        /\ (value 0%bit a d e < value 0%bit 1%nat0_fast Nat.Fast.Unity (E + 1)%b)%q.
Proof.
  lemma signed_addition_inversion_subtraction
    : forall (x : Bin.Signed) (y : Bin.Signed), ((x - y) + y = x)%b.
  {
    intros x y.
    mutatis mutandis in |- *.
    let proof facto := Integer.addition.inversion.subtraction
      (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y).
    ipso facto.
  }
  lemma signed_subtraction_anticommutativity
    : forall (x : Bin.Signed) (y : Bin.Signed), Bin.Signed.negate (x - y)%b = (y - x)%b.
  {
    intros x y.
    mutatis mutandis in |- *.
    let proof facto := Integer.subtraction.anticommutativity
      (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y).
    ipso facto.
  }
  intros a d e E h.
  lemma moved
    : value 0%bit a &d &e
      = value 0%bit
          (Nat0.Fast.Positive (scale (Nat.Fast.length d - Nat.Fast.length a)%b) * a)%nat0_fast
          (scale (Nat.Fast.length a - Nat.Fast.length d)%b * &d)%nat_fast
          (Nat.Fast.length a - Nat.Fast.length d + e)%b.
  {
    let proof s
      := value.scaling a &d (Nat.Fast.length d - Nat.Fast.length a)%b (Nat.Fast.length a - Nat.Fast.length d + e)%b.
    leibniz (&signed_subtraction_anticommutativity (Nat.Fast.length d) (Nat.Fast.length a)) in &s.
    lemma sum : (Nat.Fast.length d - Nat.Fast.length a + (Nat.Fast.length a - Nat.Fast.length d + e))%b = &e.
    {
      leibniz <- (&signed_subtraction_anticommutativity (Nat.Fast.length d) (Nat.Fast.length a)) in |- *.
      ipso
        (Group.inversion.left.inner (op := Bin.Signed.add)
          (Nat.Fast.length d - Nat.Fast.length a)%b &e).
    }
    leibniz &sum in &s.
    ipso &s.
  }
  leibniz &moved in |- *.
  lemma lifted
    : forall (x : Nat.Fast) (y : Nat.Fast),
        (x < y)%nat_fast -> (Nat0.Fast.Positive x < Nat0.Fast.Positive y)%nat0_fast.
  {
    intros x y l.
    match &l with | k f end.
    simpl Nat0.Fast.LessThan in |- *.
    exists &k.
    ipso (congru Nat0.Fast.Positive, &f).
  }
  lemma kept
    : forall (x : Nat.Fast) (y : Nat.Fast),
        (x <= y)%nat_fast -> (Nat0.Fast.Positive x <= Nat0.Fast.Positive y)%nat0_fast.
  {
    intros x y l.
    match &l with | same | less end.
    - leibniz &same in |- *.
      ipso (Closure.Reflexive.reflexivity _).
    - ipso (Closure.Reflexive.inclusion _ _ (&lifted _ _ &less)).
  }
  match (Nat.Fast.length.boundedness &a) with | a_below' a_above' end.
  match (Nat.Fast.length.boundedness &d) with | d_below' d_above' end.
  let proof a_below := &lifted _ _ &a_below'.
  let proof a_above := &kept _ _ &a_above'.
  let proof d_below := &lifted _ _ &d_below'.
  let proof d_above := &kept _ _ &d_above'.
  let proof identity
    : (Nat0.Fast.Positive (scale (Nat.Fast.length a - Nat.Fast.length d)%b)
        * Nat0.Fast.Positive (10 ^ Nat.Fast.length &d)%nat_fast
      = Nat0.Fast.Positive (scale (Nat.Fast.length d - Nat.Fast.length a)%b)
        * Nat0.Fast.Positive (10 ^ Nat.Fast.length &a)%nat_fast)%nat0_fast
    := congru Nat0.Fast.Positive, (scaling.difference (Nat.Fast.length &a) (Nat.Fast.length &d)).
  match
    (exponent.estimation
      &a &d (10 ^ Nat.Fast.length &a)%nat_fast (10 ^ Nat.Fast.length &d)%nat_fast
      (scale (Nat.Fast.length a - Nat.Fast.length d)%b) (scale (Nat.Fast.length d - Nat.Fast.length a)%b)
      &identity &a_below &a_above &d_below &d_above)
    with | short long end.
  match
    (Nat0.Fast.multiplication.identity
      (Nat0.Fast.Positive (scale (Nat.Fast.length d - Nat.Fast.length a)%b) * a)%nat0_fast)
    with | _ unit end.
  match
    (Nat0.Fast.less_than (10 ^ Nat.Fast.length &d * &a)%nat_fast (10 ^ Nat.Fast.length &a * &d)%nat_fast)
    with | | end |- c.
  - leibniz &h in |- *.
    let proof less
      := modus aequans
        (Ordered.order.strict.reflection (compare := Nat0.Fast.compare)
          (10 ^ Nat.Fast.length &d * &a)%nat_fast (10 ^ Nat.Fast.length &a * &d)%nat_fast),
        &c.
    match (&short &less) with | lower upper end.
    divide et impera.
    + lemma down
        : value 0%bit 1%nat0_fast Nat.Fast.Unity (Nat.Fast.length a - Nat.Fast.length d + e - 1)%b
          = value 0%bit 1%nat0_fast 10%nat_fast (Nat.Fast.length a - Nat.Fast.length d + e)%b.
      {
        lemma turned
          : (Nat.Fast.length a - Nat.Fast.length d + e - 1)%b
            = (Bin.Signed.negate 1 + (Nat.Fast.length a - Nat.Fast.length d + e))%b.
        {
          simpl Bin.Signed.sub at 3 in |- *.
          ipso (Bin.Signed.addition.commutativity _ _).
        }
        leibniz &turned in |- *.
        ipso
          (value.scaling
            1%nat0_fast Nat.Fast.Unity (Bin.Signed.negate 1%b)
            (Nat.Fast.length a - Nat.Fast.length d + e)%b).
      }
      leibniz &down in |- *.
      simpl Nat0.Fast.LessThanOrEqualTo, Closure.Reflexive.T in &lower.
      simpl Rational.LessThanOrEqualTo, Closure.Reflexive.T in |- *.
      match &lower with | same | below end.
      * lemma facto
          : (1%nat0_fast * Nat0.Fast.Positive (scale (Nat.Fast.length a - Nat.Fast.length d)%b * &d)%nat_fast
            = (Nat0.Fast.Positive (scale (Nat.Fast.length d - Nat.Fast.length a)%b) * a)
              * Nat0.Fast.Positive 10%nat_fast)%nat0_fast.
        {
          leibniz
            (Nat0.Fast.multiplication.commutativity
              (Nat0.Fast.Positive (scale (Nat.Fast.length d - Nat.Fast.length a)%b) * a)%nat0_fast
              (Nat0.Fast.Positive 10%nat_fast))
            in |- *.
          ipso &same.
        }
        ipso
          (disjoin
            (modus aequans
              (value.equality
                1%nat0_fast 10%nat_fast
                (Nat0.Fast.Positive (scale (Nat.Fast.length d - Nat.Fast.length a)%b) * a)%nat0_fast
                (scale (Nat.Fast.length a - Nat.Fast.length d)%b * &d)%nat_fast
                (Nat.Fast.length a - Nat.Fast.length d + e)%b),
              &facto),
            _).
      * lemma facto
          : (1%nat0_fast * Nat0.Fast.Positive (scale (Nat.Fast.length a - Nat.Fast.length d)%b * &d)%nat_fast
            < (Nat0.Fast.Positive (scale (Nat.Fast.length d - Nat.Fast.length a)%b) * a)
              * Nat0.Fast.Positive 10%nat_fast)%nat0_fast.
        {
          leibniz
            (Nat0.Fast.multiplication.commutativity
              (Nat0.Fast.Positive (scale (Nat.Fast.length d - Nat.Fast.length a)%b) * a)%nat0_fast
              (Nat0.Fast.Positive 10%nat_fast))
            in |- *.
          ipso &below.
        }
        ipso
          (disjoin
            _,
            (modus aequans
              (value.order
                1%nat0_fast 10%nat_fast
                (Nat0.Fast.Positive (scale (Nat.Fast.length d - Nat.Fast.length a)%b) * a)%nat0_fast
                (scale (Nat.Fast.length a - Nat.Fast.length d)%b * &d)%nat_fast
                (Nat.Fast.length a - Nat.Fast.length d + e)%b),
              &facto)).
    + leibniz
        (&signed_addition_inversion_subtraction (Nat.Fast.length a - Nat.Fast.length d + e)%b 1%b)
        in |- *.
      lemma facto
        : ((Nat0.Fast.Positive (scale (Nat.Fast.length d - Nat.Fast.length a)%b) * a)
            * Nat0.Fast.Positive Nat.Fast.Unity
          < 1%nat0_fast
            * Nat0.Fast.Positive (scale (Nat.Fast.length a - Nat.Fast.length d)%b * &d)%nat_fast)%nat0_fast.
      {
        leibniz &unit in |- *.
        ipso &upper.
      }
      ipso
        (modus aequans
          (value.order
            (Nat0.Fast.Positive (scale (Nat.Fast.length d - Nat.Fast.length a)%b) * a)%nat0_fast
            (scale (Nat.Fast.length a - Nat.Fast.length d)%b * &d)%nat_fast
            1%nat0_fast Nat.Fast.Unity
            (Nat.Fast.length a - Nat.Fast.length d + e)%b),
          &facto).
  - leibniz &h in |- *.
    let proof more
      := modus aequans
        (Ordered.order.strict.refutation (compare := Nat0.Fast.compare)
          (10 ^ Nat.Fast.length &d * &a)%nat_fast (10 ^ Nat.Fast.length &a * &d)%nat_fast),
        &c.
    match (&long &more) with | lower upper end.
    divide et impera.
    + simpl Nat0.Fast.LessThanOrEqualTo, Closure.Reflexive.T in &lower.
      simpl Rational.LessThanOrEqualTo, Closure.Reflexive.T in |- *.
      match &lower with | same | below end.
      * lemma facto
          : (1%nat0_fast * Nat0.Fast.Positive (scale (Nat.Fast.length a - Nat.Fast.length d)%b * &d)%nat_fast
            = (Nat0.Fast.Positive (scale (Nat.Fast.length d - Nat.Fast.length a)%b) * a)
              * Nat0.Fast.Positive Nat.Fast.Unity)%nat0_fast.
        {
          leibniz &unit in |- *.
          ipso &same.
        }
        ipso
          (disjoin
            (modus aequans
              (value.equality
                1%nat0_fast Nat.Fast.Unity
                (Nat0.Fast.Positive (scale (Nat.Fast.length d - Nat.Fast.length a)%b) * a)%nat0_fast
                (scale (Nat.Fast.length a - Nat.Fast.length d)%b * &d)%nat_fast
                (Nat.Fast.length a - Nat.Fast.length d + e)%b),
              &facto),
            _).
      * lemma facto
          : (1%nat0_fast * Nat0.Fast.Positive (scale (Nat.Fast.length a - Nat.Fast.length d)%b * &d)%nat_fast
            < (Nat0.Fast.Positive (scale (Nat.Fast.length d - Nat.Fast.length a)%b) * a)
              * Nat0.Fast.Positive Nat.Fast.Unity)%nat0_fast.
        {
          leibniz &unit in |- *.
          ipso &below.
        }
        ipso
          (disjoin
            _,
            (modus aequans
              (value.order
                1%nat0_fast Nat.Fast.Unity
                (Nat0.Fast.Positive (scale (Nat.Fast.length d - Nat.Fast.length a)%b) * a)%nat0_fast
                (scale (Nat.Fast.length a - Nat.Fast.length d)%b * &d)%nat_fast
                (Nat.Fast.length a - Nat.Fast.length d + e)%b),
              &facto)).
    + lemma up
        : value 0%bit 1%nat0_fast Nat.Fast.Unity (Nat.Fast.length a - Nat.Fast.length d + e + 1)%b
          = value 0%bit 10%nat0_fast Nat.Fast.Unity (Nat.Fast.length a - Nat.Fast.length d + e)%b.
      {
        leibniz
          (Bin.Signed.addition.commutativity (Nat.Fast.length a - Nat.Fast.length d + e)%b 1%b)
          in |- *.
        ipso
          (value.scaling
            1%nat0_fast Nat.Fast.Unity 1%b (Nat.Fast.length a - Nat.Fast.length d + e)%b).
      }
      leibniz &up in |- *.
      lemma facto
        : ((Nat0.Fast.Positive (scale (Nat.Fast.length d - Nat.Fast.length a)%b) * a)
            * Nat0.Fast.Positive Nat.Fast.Unity
          < 10%nat0_fast
            * Nat0.Fast.Positive (scale (Nat.Fast.length a - Nat.Fast.length d)%b * &d)%nat_fast)%nat0_fast.
      {
        leibniz &unit in |- *.
        ipso &upper.
      }
      ipso
        (modus aequans
          (value.order
            (Nat0.Fast.Positive (scale (Nat.Fast.length d - Nat.Fast.length a)%b) * a)%nat0_fast
            (scale (Nat.Fast.length a - Nat.Fast.length d)%b * &d)%nat_fast
            10%nat0_fast Nat.Fast.Unity
            (Nat.Fast.length a - Nat.Fast.length d + e)%b),
          &facto).
Qed.

(* One value has one exponent of its leading bit. *)
(* IEEE754.leading.uniqueness *)
Local Lemma uniqueness
  : forall (E : Bin.Signed) (E' : Bin.Signed) (M : Rational),
      (value 0%bit 1%nat0_fast Nat.Fast.Unity E <= M)%q
      -> (M < value 0%bit 1%nat0_fast Nat.Fast.Unity (E + 1)%b)%q
      -> (value 0%bit 1%nat0_fast Nat.Fast.Unity E' <= M)%q
      -> (M < value 0%bit 1%nat0_fast Nat.Fast.Unity (E' + 1)%b)%q
      -> E = E'.
Proof.
  lemma signed_order_incrementation_specification
    : forall (x : Bin.Signed) (y : Bin.Signed),
        (x < y <-> x + (Bin.Signed.Positive Nat.Fast.Unity) <= y)%b.
  {
    intros x y.
    divide et impera.
    - intro h.
      mutatis mutandis in &h |- *.
      let proof facto := modus aequans
        (Integer.order.incrementation.specification
          (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y)),
        &h.
      ipso facto.
    - intro h.
      mutatis mutandis in &h |- *.
      let proof facto := modus aequans
        (Integer.order.incrementation.specification
          (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y)),
        &h.
      ipso facto.
  }
  intros E E' M l u l' u'.
  lemma apart
    : forall (A : Bin.Signed) (B : Bin.Signed),
        (A < B)%b
        -> (M < value 0%bit 1%nat0_fast Nat.Fast.Unity (A + 1)%b)%q
        -> (value 0%bit 1%nat0_fast Nat.Fast.Unity B <= M)%q
        -> Falsum.
  {
    intros A B h ua lb.
    let proof step := modus aequans (&signed_order_incrementation_specification &A &B), &h.
    let proof rise := value.monotonicity _ _ &step.
    let proof m := Closure.Reflexive.right.absorption &ua &rise.
    ipso
      (Ordered.order.strict.irreflexivity (compare := Rational.compare) _
        (Closure.Reflexive.left.absorption &lb &m)).
  }
  match (Ordered.order.strict.trichotomy (compare := Bin.Signed.compare) &E &E') with | less |
    rest end.
  - ex (&apart _ _ &less &u &l') quodlibet.
  - match &rest with | same | greater end.
    + ipso &same.
    + ex (&apart _ _ &greater &u' &l) quodlibet.
Qed.

End leading. (* IEEE754.leading *)

(* Sums and products of values [value s n d e]. *)
Module combination. (* IEEE754.combination *)

(* IEEE754.combination.negation *)
Local Lemma negation
  : forall (s : Bit) (n : Nat0.Fast) (d : Nat.Fast) (e : Bin.Signed),
      value (~. s)%bit n d e = Rational.negate (value s n d e).
Proof.
  intros s n d e.
  match &s with | | end.
  - quod idem est.
  - lemma facto : value 1%bit &n &d &e = Rational.negate (value 0%bit &n &d &e).
    {
      quod idem est.
    }
    leibniz &facto, (Group.inversion.involution (op := Rational.add) (value 0%bit &n &d &e))
      in |- *.
    quod idem est.
Qed.

(* IEEE754.combination.sum *)
Local Lemma sum
  : forall (s : Bit) (u : Nat0.Fast) (u' : Nat0.Fast) (v : Nat.Fast) (g : Bin.Signed),
      (value s u v g + value s u' v g)%q = value s (u + u')%nat0_fast v g.
Proof.
  intros s u u' v g.
  lemma base
    : (value 0%bit &u &v &g + value 0%bit &u' &v &g)%q = value 0%bit (&u + &u')%nat0_fast &v &g.
  {
    lemma plus
      : forall (p : Nat0.Fast) (q : Nat0.Fast),
          (Nat0.Fast.convert.into.nat0 p + Nat0.Fast.convert.into.nat0 q)%z
          = Nat0.Fast.convert.into.nat0 (p + q)%nat0_fast.
    {
      intros p q.
      leibniz (Nat0.Fast.conversion.addition &p &q) in |- *.
      match &p with | | x end; match &q with | | y end; quod idem est.
    }
    let proof h
      := Rational.making.addition.homomorphism
        (Nat0.Fast.convert.into.nat0 (Nat0.Fast.Positive (scale &g) * &u)%nat0_fast)
        (Nat.Fast.convert.into.nat (scale (Bin.Signed.negate &g) * &v)%nat_fast)
        (Nat0.Fast.convert.into.nat0 (Nat0.Fast.Positive (scale &g) * &u')%nat0_fast)
        (Nat.Fast.convert.into.nat (scale (Bin.Signed.negate &g) * &v)%nat_fast).
    leibniz
      (fraction.embedding
        (Nat0.Fast.Positive (scale &g) * &u)%nat0_fast
        (scale (Bin.Signed.negate &g) * &v)%nat_fast),
      (fraction.embedding
        (Nat0.Fast.Positive (scale &g) * &u')%nat0_fast
        (scale (Bin.Signed.negate &g) * &v)%nat_fast),
      (&plus
        (Nat0.Fast.Positive (scale &g) * &u
          * Nat0.Fast.Positive (scale (Bin.Signed.negate &g) * &v)%nat_fast)%nat0_fast
        (Nat0.Fast.Positive (scale &g) * &u'
          * Nat0.Fast.Positive (scale (Bin.Signed.negate &g) * &v)%nat_fast)%nat0_fast),
      <- (Nat.Fast.conversion.multiplication
        (scale (Bin.Signed.negate &g) * &v)%nat_fast (scale (Bin.Signed.negate &g) * &v)%nat_fast)
      in &h.
    let proof h
      : (value 0%bit &u &v &g + value 0%bit &u' &v &g)%q
        = Rational.make
            (Nat0.Fast.convert.into.nat0
              (Nat0.Fast.Positive (scale &g) * &u
                  * Nat0.Fast.Positive (scale (Bin.Signed.negate &g) * &v)%nat_fast
                + Nat0.Fast.Positive (scale &g) * &u'
                  * Nat0.Fast.Positive (scale (Bin.Signed.negate &g) * &v)%nat_fast)%nat0_fast)
            (Nat.Fast.convert.into.nat
              (scale (Bin.Signed.negate &g) * &v * (scale (Bin.Signed.negate &g) * &v))%nat_fast)
      := &h.
    leibniz &h in |- *.
    lemma facto
      : ((Nat0.Fast.Positive (scale &g) * &u
            * Nat0.Fast.Positive (scale (Bin.Signed.negate &g) * &v)%nat_fast
          + Nat0.Fast.Positive (scale &g) * &u'
            * Nat0.Fast.Positive (scale (Bin.Signed.negate &g) * &v)%nat_fast)
          * Nat0.Fast.Positive (scale (Bin.Signed.negate &g) * &v)%nat_fast
        = (Nat0.Fast.Positive (scale &g) * (&u + &u'))
          * (Nat0.Fast.Positive (scale (Bin.Signed.negate &g) * &v)%nat_fast
            * Nat0.Fast.Positive (scale (Bin.Signed.negate &g) * &v)%nat_fast))%nat0_fast.
    {
      match
        (Nat0.Fast.multiplication.distributivity.over.addition
          (Nat0.Fast.Positive (scale (Bin.Signed.negate &g) * &v)%nat_fast)
          (Nat0.Fast.Positive (scale &g) * &u)%nat0_fast
          (Nat0.Fast.Positive (scale &g) * &u')%nat0_fast)
        with | _ right end.
      match
        (Nat0.Fast.multiplication.distributivity.over.addition
          (Nat0.Fast.Positive (scale &g)) &u &u')
        with | left _ end.
      leibniz
        <- &right, <- &left,
        (Nat0.Fast.multiplication.associativity
          (Nat0.Fast.Positive (scale &g) * (&u + &u'))%nat0_fast
          (Nat0.Fast.Positive (scale (Bin.Signed.negate &g) * &v)%nat_fast)
          (Nat0.Fast.Positive (scale (Bin.Signed.negate &g) * &v)%nat_fast))
        in |- *.
      quod idem est.
    }
    ipso
      (modus aequans
        (fraction.equality
          (Nat0.Fast.Positive (scale &g) * &u
              * Nat0.Fast.Positive (scale (Bin.Signed.negate &g) * &v)%nat_fast
            + Nat0.Fast.Positive (scale &g) * &u'
              * Nat0.Fast.Positive (scale (Bin.Signed.negate &g) * &v)%nat_fast)%nat0_fast
          (scale (Bin.Signed.negate &g) * &v * (scale (Bin.Signed.negate &g) * &v))%nat_fast
          (Nat0.Fast.Positive (scale &g) * (&u + &u'))%nat0_fast
          (scale (Bin.Signed.negate &g) * &v)%nat_fast),
        &facto).
  }
  match &s with | | end.
  - ipso &base.
  - lemma facto
      : (value 1%bit &u &v &g + value 1%bit &u' &v &g)%q
        = Rational.negate (value 0%bit &u &v &g + value 0%bit &u' &v &g)%q.
    {
      leibniz
        (Group.Abelian.inversion.homomorphism (op := Rational.add)
          (value 0%bit &u &v &g) (value 0%bit &u' &v &g))
        in |- *.
      quod idem est.
    }
    leibniz &facto, &base in |- *.
    quod idem est.
Qed.

(* Opposite signs leave the difference of the numerators. *)
(* IEEE754.combination.cancellation *)
Local Lemma cancellation
  : forall (s : Bit) (u : Nat0.Fast) (u' : Nat0.Fast) (c : Nat0.Fast) (v : Nat.Fast)
      (g : Bin.Signed),
      u = (u' + c)%nat0_fast -> (value s u v g + value (~. s)%bit u' v g)%q = value s c v g.
Proof.
  intros s u u' c v g h.
  leibniz
    (combination.negation &s &u' &v &g), &h, <- (combination.sum &s &u' &c &v &g),
    <- (Rational.subtraction.specification
      (value &s &u' &v &g + value &s &c &v &g)%q (value &s &u' &v &g)),
    (Rational.addition.commutativity (value &s &u' &v &g) (value &s &c &v &g)),
    (Rational.subtraction.inversion.addition (value &s &c &v &g) (value &s &u' &v &g))
    in |- *.
  quod idem est.
Qed.

(* Two values at one exponent and one denominator sum to a value there. *)
(* IEEE754.combination.closure *)
Local Lemma closure
  : forall (s1 : Bit) (u1 : Nat0.Fast) (s2 : Bit) (u2 : Nat0.Fast) (v : Nat.Fast) (g : Bin.Signed),
      forsome (s : Bit) (u : Nat0.Fast), (value s1 u1 v g + value s2 u2 v g)%q = value s u v g.
Proof.
  lemma subtraction_saturating_specification
    : forall (m : Nat0.Fast) (n : Nat0.Fast),
        (n <= m)%nat0_fast -> (n + Nat0.Fast.sub.saturating m n = m)%nat0_fast.
  {
    intros m n h.
    mutatis mutandis in &h |- *.
    ipso (Nat0.subtraction.saturating.specification &h).
  }
  intros s1 u1 s2 u2 v g.
  lemma opposite
    : forall (s : Bit) (a : Nat0.Fast) (b : Nat0.Fast),
        forsome (t : Bit) (u : Nat0.Fast),
          (value s a &v &g + value (~. s)%bit b &v &g)%q = value t u &v &g.
  {
    intros s a b.
    match (Nat0.Fast.less_than &a &b) with | | end |- c.
    - let proof lt
        := modus aequans (Ordered.order.strict.reflection (compare := Nat0.Fast.compare) _ _), &c.
      let proof back
        := &subtraction_saturating_specification _ _ (Closure.Reflexive.inclusion _ _ &lt).
      exists (~. &s)%bit, (Nat0.Fast.sub.saturating &b &a).
      leibniz
        (Rational.addition.commutativity (value &s &a &v &g) (value (~. &s)%bit &b &v &g))
        in |- *.
      lemma flip : value &s &a &v &g = value (~. ~. &s)%bit &a &v &g.
      {
        leibniz (Bit.flipping.involution &s) in |- *.
        quod idem est.
      }
      leibniz &flip in |- *.
      ipso
        (combination.cancellation
          (~. &s)%bit &b &a (Nat0.Fast.sub.saturating &b &a) &v &g (symm &back)).
    - let proof le
        := modus aequans (Ordered.order.strict.refutation (compare := Nat0.Fast.compare) _ _), &c.
      let proof back := &subtraction_saturating_specification _ _ &le.
      exists &s, (Nat0.Fast.sub.saturating &a &b).
      ipso (combination.cancellation &s &a &b (Nat0.Fast.sub.saturating &a &b) &v &g (symm &back)).
  }
  match &s1 with | | end; match &s2 with | | end.
  - exists 0%bit, (&u1 + &u2)%nat0_fast.
    ipso (combination.sum 0%bit &u1 &u2 &v &g).
  - ipso (opposite 0%bit &u1 &u2).
  - ipso (opposite 1%bit &u1 &u2).
  - exists 1%bit, (&u1 + &u2)%nat0_fast.
    ipso (combination.sum 1%bit &u1 &u2 &v &g).
Qed.

(* IEEE754.combination.product *)
Local Lemma product
  : forall (s1 : Bit) (n1 : Nat0.Fast) (d1 : Nat.Fast) (e1 : Bin.Signed)
      (s2 : Bit) (n2 : Nat0.Fast) (d2 : Nat.Fast) (e2 : Bin.Signed),
      (value s1 n1 d1 e1 * value s2 n2 d2 e2)%q
      = value (s1 ^. s2)%bit (n1 * n2)%nat0_fast (d1 * d2)%nat_fast (e1 + e2)%b.
Proof.
  lemma multiplication_interchange
    : forall (a : Nat0.Fast) (b : Nat0.Fast) (c : Nat0.Fast) (d : Nat0.Fast),
        ((a * b) * (c * d) = (a * c) * (b * d))%nat0_fast.
  {
    intros a b c d.
    mutatis mutandis in |- *.
    let proof facto := Nat0.multiplication.interchange
      (Nat0.Fast.convert.into.nat0 &a) (Nat0.Fast.convert.into.nat0 &b)
      (Nat0.Fast.convert.into.nat0 &c) (Nat0.Fast.convert.into.nat0 &d).
    ipso facto.
  }
  intros s1 n1 d1 e1 s2 n2 d2 e2.
  lemma magnitude
    : (value 0%bit &n1 &d1 &e1 * value 0%bit &n2 &d2 &e2)%q
      = value 0%bit (&n1 * &n2)%nat0_fast (&d1 * &d2)%nat_fast (&e1 + &e2)%b.
  {
    lemma integer
      : forall (a : Nat0.Fast) (b : Nat0.Fast),
          (Integer.convert.from.nat0 (Nat0.Fast.convert.into.nat0 a)
            * Integer.convert.from.nat0 (Nat0.Fast.convert.into.nat0 b))%z
          = Integer.convert.from.nat0 (Nat0.Fast.convert.into.nat0 (a * b)%nat0_fast).
    {
      intros a b.
      match &a with | | p end; match &b with | | r end.
      - quod idem est.
      - quod idem est.
      - quod idem est.
      - simpl in |- *.
        leibniz (Nat.Fast.conversion.multiplication &p &r) in |- *.
        quod idem est.
    }
    let proof h
      := Rational.making.multiplication.homomorphism
        (Nat0.Fast.convert.into.nat0 (Nat0.Fast.Positive (scale &e1) * &n1)%nat0_fast)
        (Nat.Fast.convert.into.nat (scale (Bin.Signed.negate &e1) * &d1)%nat_fast)
        (Nat0.Fast.convert.into.nat0 (Nat0.Fast.Positive (scale &e2) * &n2)%nat0_fast)
        (Nat.Fast.convert.into.nat (scale (Bin.Signed.negate &e2) * &d2)%nat_fast).
    leibniz
      (integer
        (Nat0.Fast.Positive (scale &e1) * &n1)%nat0_fast
        (Nat0.Fast.Positive (scale &e2) * &n2)%nat0_fast),
      <- (Nat.Fast.conversion.multiplication
        (scale (Bin.Signed.negate &e1) * &d1)%nat_fast
        (scale (Bin.Signed.negate &e2) * &d2)%nat_fast)
      in &h.
    lemma balance
      : ((Nat0.Fast.Positive (scale &e1) * Nat0.Fast.Positive (scale &e2))
          * Nat0.Fast.Positive (scale (Bin.Signed.negate (&e1 + &e2)%b))
        = Nat0.Fast.Positive (scale (&e1 + &e2)%b)
          * (Nat0.Fast.Positive (scale (Bin.Signed.negate &e1))
            * Nat0.Fast.Positive (scale (Bin.Signed.negate &e2))))%nat0_fast.
    {
      let proof a := congru Nat0.Fast.Positive, (scaling.addition &e1 &e2).
      let proof b
        : (Nat0.Fast.Positive (scale (&e1 + &e2)%b)
            * (Nat0.Fast.Positive (scale (Bin.Signed.negate &e1))
              * Nat0.Fast.Positive (scale (Bin.Signed.negate &e2)))
          = Nat0.Fast.Positive (scale (Bin.Signed.negate (&e1 + &e2)%b))
            * (Nat0.Fast.Positive (scale &e1) * Nat0.Fast.Positive (scale &e2)))%nat0_fast
        := &a.
      leibniz
        &b,
        (Nat0.Fast.multiplication.commutativity
          (Nat0.Fast.Positive (scale &e1) * Nat0.Fast.Positive (scale &e2))%nat0_fast
          (Nat0.Fast.Positive (scale (Bin.Signed.negate (&e1 + &e2)%b))))
        in |- *.
      quod idem est.
    }
    lemma facto
      : (((Nat0.Fast.Positive (scale &e1) * &n1) * (Nat0.Fast.Positive (scale &e2) * &n2))
          * (Nat0.Fast.Positive (scale (Bin.Signed.negate (&e1 + &e2)%b))
            * (Nat0.Fast.Positive &d1 * Nat0.Fast.Positive &d2))
        = (Nat0.Fast.Positive (scale (&e1 + &e2)%b) * (&n1 * &n2))
          * ((Nat0.Fast.Positive (scale (Bin.Signed.negate &e1)) * Nat0.Fast.Positive &d1)
            * (Nat0.Fast.Positive (scale (Bin.Signed.negate &e2))
              * Nat0.Fast.Positive &d2)))%nat0_fast.
    {
      leibniz
        (&multiplication_interchange
          (Nat0.Fast.Positive (scale &e1)) &n1 (Nat0.Fast.Positive (scale &e2)) &n2),
        (&multiplication_interchange
          (Nat0.Fast.Positive (scale &e1) * Nat0.Fast.Positive (scale &e2))%nat0_fast
          (&n1 * &n2)%nat0_fast
          (Nat0.Fast.Positive (scale (Bin.Signed.negate (&e1 + &e2)%b)))
          (Nat0.Fast.Positive &d1 * Nat0.Fast.Positive &d2)%nat0_fast),
        (&multiplication_interchange
          (Nat0.Fast.Positive (scale (Bin.Signed.negate &e1))) (Nat0.Fast.Positive &d1)
          (Nat0.Fast.Positive (scale (Bin.Signed.negate &e2))) (Nat0.Fast.Positive &d2)),
        (&multiplication_interchange
          (Nat0.Fast.Positive (scale (&e1 + &e2)%b)) (&n1 * &n2)%nat0_fast
          (Nat0.Fast.Positive (scale (Bin.Signed.negate &e1))
            * Nat0.Fast.Positive (scale (Bin.Signed.negate &e2)))%nat0_fast
          (Nat0.Fast.Positive &d1 * Nat0.Fast.Positive &d2)%nat0_fast),
        &balance
        in |- *.
      quod idem est.
    }
    let proof f
      := fraction.equality
        ((Nat0.Fast.Positive (scale &e1) * &n1) * (Nat0.Fast.Positive (scale &e2) * &n2))%nat0_fast
        ((scale (Bin.Signed.negate &e1) * &d1) * (scale (Bin.Signed.negate &e2) * &d2))%nat_fast
        (Nat0.Fast.Positive (scale (&e1 + &e2)%b) * (&n1 * &n2))%nat0_fast
        (scale (Bin.Signed.negate (&e1 + &e2)%b) * (&d1 * &d2))%nat_fast.
    ipso (trans &h, (modus aequans &f, &facto)).
  }
  match &s1 with | | end; match &s2 with | | end.
  - ipso &magnitude.
  - lemma facto : value 1%bit &n2 &d2 &e2 = Rational.negate (value 0%bit &n2 &d2 &e2).
    {
      quod idem est.
    }
    leibniz
      &facto,
      (Ring.multiplication.right.negation (mul := Rational.mul)
        (value 0%bit &n1 &d1 &e1) (value 0%bit &n2 &d2 &e2)),
      &magnitude
      in |- *.
    quod idem est.
  - lemma facto : value 1%bit &n1 &d1 &e1 = Rational.negate (value 0%bit &n1 &d1 &e1).
    {
      quod idem est.
    }
    leibniz
      &facto,
      (Ring.multiplication.left.negation (mul := Rational.mul)
        (value 0%bit &n1 &d1 &e1) (value 0%bit &n2 &d2 &e2)),
      &magnitude
      in |- *.
    quod idem est.
  - lemma facto1 : value 1%bit &n1 &d1 &e1 = Rational.negate (value 0%bit &n1 &d1 &e1).
    {
      quod idem est.
    }
    lemma facto2 : value 1%bit &n2 &d2 &e2 = Rational.negate (value 0%bit &n2 &d2 &e2).
    {
      quod idem est.
    }
    leibniz
      &facto1, &facto2,
      (Ring.multiplication.left.negation (mul := Rational.mul)
        (value 0%bit &n1 &d1 &e1) (Rational.negate (value 0%bit &n2 &d2 &e2))),
      (Ring.multiplication.right.negation (mul := Rational.mul)
        (value 0%bit &n1 &d1 &e1) (value 0%bit &n2 &d2 &e2)),
      (Group.inversion.involution (op := Rational.add)
        (value 0%bit &n1 &d1 &e1 * value 0%bit &n2 &d2 &e2)%q),
      &magnitude
      in |- *.
    quod idem est.
Qed.

(* A positive numerator gives a value that is not zero. *)
(* IEEE754.combination.nonvanishing *)
Local Lemma nonvanishing
  : forall (s : Bit) (a : Nat.Fast) (d : Nat.Fast) (e : Bin.Signed),
      ~ (value s (Nat0.Fast.Positive a) d e = Rational.Zero).
Proof.
  intros s a d e.
  simpl (~ _) in |- *.
  intro h.
  match &s with | | end.
  - let proof p := value.positivity &a &d &e.
    leibniz &h in &p.
    ipso (Ordered.order.strict.irreflexivity (compare := Rational.compare) _ &p).
  - let proof p := value.negativity &a &d &e.
    leibniz &h in &p.
    ipso (Ordered.order.strict.irreflexivity (compare := Rational.compare) _ &p).
Qed.

End combination. (* IEEE754.combination *)

(* Distances of values [value s u v g] at one exponent [g] and one
 * denominator [v], read off their numerators.
 *)
Module distance. (* IEEE754.distance *)

(* IEEE754.distance.nonnegativity *)
Local Lemma nonnegativity
  : forall (u : Nat0.Fast) (v : Nat.Fast) (g : Bin.Signed), (Rational.Zero <= value 0%bit u v g)%q.
Proof.
  intros u v g.
  match &u with | | p end.
  - leibniz (value.zero 0%bit &v &g) in |- *.
    ipso (Closure.Reflexive.reflexivity _).
  - ipso (Closure.Reflexive.inclusion _ _ (value.positivity &p &v &g)).
Qed.

(* IEEE754.distance.forward *)
Local Lemma forward
  : forall (s : Bit) (u : Nat0.Fast) (u' : Nat0.Fast) (c : Nat0.Fast) (v : Nat.Fast) (g :
    Bin.Signed),
      u = (u' + c)%nat0_fast -> Rational.abs (value s u v g - value s u' v g)%q = value 0%bit c v g.
Proof.
  intros s u u' c v g h.
  leibniz &h in |- *.
  lemma base
    : (value 0%bit (&u' + &c)%nat0_fast &v &g - value 0%bit &u' &v &g)%q = value 0%bit &c &v &g.
  {
    leibniz
      <- (combination.sum 0%bit &u' &c &v &g),
      (Rational.addition.commutativity (value 0%bit &u' &v &g) (value 0%bit &c &v &g))
      in |- *.
    ipso (Rational.subtraction.inversion.addition (value 0%bit &c &v &g) (value 0%bit &u' &v &g)).
  }
  match &s with | | end.
  - leibniz &base in |- *.
    ipso (Rational.magnitude.identity _ (distance.nonnegativity &c &v &g)).
  - lemma turned
      : (value 1%bit (&u' + &c)%nat0_fast &v &g - value 1%bit &u' &v &g)%q
        = Rational.negate
            (value 0%bit (&u' + &c)%nat0_fast &v &g - value 0%bit &u' &v &g)%q.
    {
      lemma facto
        : (Rational.negate (value 0%bit (&u' + &c)%nat0_fast &v &g)
            - Rational.negate (value 0%bit &u' &v &g))%q
          = Rational.negate (value 0%bit (&u' + &c)%nat0_fast &v &g - value 0%bit &u' &v &g)%q.
      {
        leibniz
          (Rational.subtraction.specification
            (Rational.negate (value 0%bit (&u' + &c)%nat0_fast &v &g))
            (Rational.negate (value 0%bit &u' &v &g))),
          (Rational.subtraction.specification
            (value 0%bit (&u' + &c)%nat0_fast &v &g) (value 0%bit &u' &v &g)),
          (Group.Abelian.inversion.homomorphism (op := Rational.add)
            (value 0%bit (&u' + &c)%nat0_fast &v &g) (Rational.negate (value 0%bit &u' &v &g)))
          in |- *.
        quod idem est.
      }
      ipso &facto.
    }
    leibniz
      &turned,
      (Rational.negation.magnitude
        (value 0%bit (&u' + &c)%nat0_fast &v &g - value 0%bit &u' &v &g)%q),
      &base
      in |- *.
    ipso (Rational.magnitude.identity _ (distance.nonnegativity &c &v &g)).
Qed.

(* IEEE754.distance.backward *)
Local Lemma backward
  : forall (s : Bit) (u : Nat0.Fast) (u' : Nat0.Fast) (c : Nat0.Fast) (v : Nat.Fast) (g :
    Bin.Signed),
      u = (u' + c)%nat0_fast -> Rational.abs (value s u' v g - value s u v g)%q = value 0%bit c v g.
Proof.
  intros s u u' c v g h.
  leibniz
    <- (Rational.subtraction.anticommutativity (value &s &u' &v &g) (value &s &u &v &g)),
    (Rational.negation.magnitude (value &s &u &v &g - value &s &u' &v &g)%q)
    in |- *.
  ipso (distance.forward &s &u &u' &c &v &g &h).
Qed.

(* IEEE754.distance.opposite *)
Local Lemma opposite
  : forall (s : Bit) (u : Nat0.Fast) (u' : Nat0.Fast) (v : Nat.Fast) (g : Bin.Signed),
      Rational.abs (value s u v g - value (Bit.flip s) u' v g)%q = value 0%bit (u + u')%nat0_fast v g.
Proof.
  intros s u u' v g.
  match &s with | | end.
  - lemma turned
      : (value 0%bit &u &v &g - value (Bit.flip 0%bit) &u' &v &g)%q
        = (value 0%bit &u &v &g + value 0%bit &u' &v &g)%q.
    {
      lemma facto
        : (value 0%bit &u &v &g - Rational.negate (value 0%bit &u' &v &g))%q
          = (value 0%bit &u &v &g + value 0%bit &u' &v &g)%q.
      {
        leibniz
          (Rational.subtraction.specification
            (value 0%bit &u &v &g) (Rational.negate (value 0%bit &u' &v &g))),
          (Group.inversion.involution (op := Rational.add) (value 0%bit &u' &v &g))
          in |- *.
        quod idem est.
      }
      ipso &facto.
    }
    leibniz &turned, (combination.sum 0%bit &u &u' &v &g) in |- *.
    ipso (Rational.magnitude.identity _ (distance.nonnegativity _ &v &g)).
  - lemma turned
      : (value 1%bit &u &v &g - value (Bit.flip 1%bit) &u' &v &g)%q
        = Rational.negate (value 0%bit &u &v &g + value 0%bit &u' &v &g)%q.
    {
      lemma facto
        : (Rational.negate (value 0%bit &u &v &g) - value 0%bit &u' &v &g)%q
          = Rational.negate (value 0%bit &u &v &g + value 0%bit &u' &v &g)%q.
      {
        leibniz
          (Rational.subtraction.specification
            (Rational.negate (value 0%bit &u &v &g)) (value 0%bit &u' &v &g)),
          (Group.Abelian.inversion.homomorphism (op := Rational.add)
            (value 0%bit &u &v &g) (value 0%bit &u' &v &g))
          in |- *.
        quod idem est.
      }
      ipso &facto.
    }
    leibniz
      &turned,
      (Rational.negation.magnitude (value 0%bit &u &v &g + value 0%bit &u' &v &g)%q),
      (combination.sum 0%bit &u &u' &v &g)
      in |- *.
    ipso (Rational.magnitude.identity _ (distance.nonnegativity _ &v &g)).
Qed.

(* IEEE754.distance.order *)
Local Lemma order
  : forall (c : Nat0.Fast) (c' : Nat0.Fast) (v : Nat.Fast) (g : Bin.Signed),
      (c <= c')%nat0_fast -> (value 0%bit c v g <= value 0%bit c' v g)%q.
Proof.
  lemma multiplication_left_order_strict_monotonicity
    : forall (k : Nat0.Fast) (m : Nat0.Fast) (n : Nat0.Fast),
        (0 < k -> m < n -> k * m < k * n)%nat0_fast.
  {
    intros k m n h l.
    match &k with | | c end.
    - mutatis mutandis in &h.
      ex (Nat0.order.strict.irreflexivity _ &h) quodlibet.
    - mutatis mutandis in &l |- *.
      let proof facto := Nat0.multiplication.left.order.strict.monotonicity
        (Nat.Fast.convert.into.nat &c) (Nat0.Fast.convert.into.nat0 &m)
        (Nat0.Fast.convert.into.nat0 &n) &l.
      ipso facto.
  }
  lemma positive_order_positivity
    : forall (x : Nat.Fast), (0 < Nat0.Fast.Positive x)%nat0_fast.
  {
    intro x.
    mutatis mutandis in |- *.
    ipso (Nat0.positive.order.positivity (Nat.Fast.convert.into.nat &x)).
  }
  intros c c' v g h.
  simpl Nat0.Fast.LessThanOrEqualTo, Closure.Reflexive.T in &h.
  simpl Rational.LessThanOrEqualTo, Closure.Reflexive.T in |- *.
  match &h with | same | less end.
  - leibniz &same in |- *.
    ipso (disjoin (refl _), _).
  - let proof l
      := &multiplication_left_order_strict_monotonicity
        (Nat0.Fast.Positive &v) _ _ (&positive_order_positivity &v) &less.
    leibniz
      (Nat0.Fast.multiplication.commutativity (Nat0.Fast.Positive &v) &c),
      (Nat0.Fast.multiplication.commutativity (Nat0.Fast.Positive &v) &c')
      in &l.
    ipso (disjoin _, (modus aequans (value.order &c &v &c' &v &g), &l)).
Qed.

(* IEEE754.distance.equality *)
Local Lemma equality
  : forall (c : Nat0.Fast) (c' : Nat0.Fast) (v : Nat.Fast) (g : Bin.Signed),
      value 0%bit c v g = value 0%bit c' v g -> c = c'.
Proof.
  lemma multiplication_left_cancellation
    : forall (k : Nat0.Fast) (m : Nat0.Fast) (n : Nat0.Fast),
        (0 < k)%nat0_fast -> (k * m = k * n)%nat0_fast -> m = n.
  {
    intros k m n h e.
    mutatis mutandis in &h, &e |- *.
    let proof facto := Nat0.multiplication.left.cancellation
      (Nat0.Fast.convert.into.nat0 &k) (Nat0.Fast.convert.into.nat0 &m)
      (Nat0.Fast.convert.into.nat0 &n) &h &e.
    ipso facto.
  }
  lemma positive_order_positivity
    : forall (x : Nat.Fast), (0 < Nat0.Fast.Positive x)%nat0_fast.
  {
    intro x.
    mutatis mutandis in |- *.
    ipso (Nat0.positive.order.positivity (Nat.Fast.convert.into.nat &x)).
  }
  intros c c' v g h.
  let proof l := modus aequans (value.equality &c &v &c' &v &g), &h.
  leibniz
    (Nat0.Fast.multiplication.commutativity &c (Nat0.Fast.Positive &v)),
    (Nat0.Fast.multiplication.commutativity &c' (Nat0.Fast.Positive &v))
    in &l.
  ipso (&multiplication_left_cancellation _ _ _ (&positive_order_positivity &v) &l).
Qed.

(* [value.scaling] for either sign. *)
(* IEEE754.distance.rescaling *)
Local Lemma rescaling
  : forall (s : Bit) (n : Nat0.Fast) (d : Nat.Fast) (t : Bin.Signed) (g : Bin.Signed),
      value s n d (t + g)%b
      = value s (Nat0.Fast.Positive (scale t) * n)%nat0_fast (scale (Bin.Signed.negate t) *
        d)%nat_fast g.
Proof.
  intros s n d t g.
  match &s with | | end.
  - ipso (value.scaling &n &d &t &g).
  - ipso (congru Rational.negate, (value.scaling &n &d &t &g)).
Qed.

(* A numerator and a denominator multiplied by one number give one value. *)
(* IEEE754.distance.expansion *)
Local Lemma expansion
  : forall (s : Bit) (n : Nat0.Fast) (v : Nat.Fast) (g : Bin.Signed) (c : Nat.Fast),
      value s n v g = value s (n * Nat0.Fast.Positive c)%nat0_fast (v * c)%nat_fast g.
Proof.
  intros s n v g c.
  lemma base : value 0%bit &n &v &g = value 0%bit (&n * Nat0.Fast.Positive &c)%nat0_fast (&v *
    &c)%nat_fast &g.
  {
    lemma facto
      : (&n * Nat0.Fast.Positive (&v * &c)%nat_fast
        = (&n * Nat0.Fast.Positive &c) * Nat0.Fast.Positive &v)%nat0_fast.
    {
      leibniz
        (Nat0.Fast.multiplication.associativity &n (Nat0.Fast.Positive &c) (Nat0.Fast.Positive &v)),
        (Nat0.Fast.multiplication.commutativity (Nat0.Fast.Positive &c) (Nat0.Fast.Positive &v))
        in |- *.
      quod idem est.
    }
    ipso
      (modus aequans
        (value.equality
          &n &v (&n * Nat0.Fast.Positive &c)%nat0_fast (&v * &c)%nat_fast &g),
        &facto).
  }
  match &s with | | end.
  - ipso &base.
  - ipso (congru Rational.negate, &base).
Qed.

(* IEEE754.distance.magnitude *)
Local Lemma magnitude
  : forall (s : Bit) (u : Nat0.Fast) (v : Nat.Fast) (g : Bin.Signed),
      Rational.abs (value s u v g) = value 0%bit u v g.
Proof.
  intros s u v g.
  match &s with | | end.
  - ipso (Rational.magnitude.identity _ (distance.nonnegativity &u &v &g)).
  - let proof n := Rational.negation.magnitude (value 0%bit &u &v &g).
    leibniz (Rational.magnitude.identity _ (distance.nonnegativity &u &v &g)) in &n.
    ipso &n.
Qed.

(* IEEE754.distance.comparison *)
Local Lemma comparison
  : forall (u : Nat0.Fast) (v : Nat.Fast) (u' : Nat0.Fast) (v' : Nat.Fast) (g : Bin.Signed),
      (u * Nat0.Fast.Positive v' <= u' * Nat0.Fast.Positive v)%nat0_fast
      -> (value 0%bit u v g <= value 0%bit u' v' g)%q.
Proof.
  intros u v u' v' g h.
  simpl Nat0.Fast.LessThanOrEqualTo, Closure.Reflexive.T in &h.
  simpl Rational.LessThanOrEqualTo, Closure.Reflexive.T in |- *.
  match &h with | same | less end.
  - ipso (disjoin (modus aequans (value.equality &u &v &u' &v' &g), &same), _).
  - ipso (disjoin _, (modus aequans (value.order &u &v &u' &v' &g), &less)).
Qed.

(* Multiplying by [2^-c] multiplies the denominator by [2^c]. *)
(* IEEE754.distance.contraction *)
Local Lemma contraction
  : forall (u : Nat0.Fast) (v : Nat.Fast) (g : Bin.Signed) (c : Nat.Fast),
      (value 0%bit u v g
        * value 0%bit 1%nat0_fast Nat.Fast.Unity (Bin.Signed.negate (Bin.Signed.Positive c)))%q
      = value 0%bit u (v * 10 ^ c)%nat_fast g.
Proof.
  intros u v g c.
  let proof h
    : (value 0%bit &u &v &g
        * value 0%bit 1%nat0_fast Nat.Fast.Unity (Bin.Signed.negate (Bin.Signed.Positive &c)))%q
      = Rational.make
          (Nat0.Fast.convert.into.nat0 (Nat0.Fast.Positive (scale &g) * &u)%nat0_fast
            * Nat.Fast.convert.into.nat Nat.Fast.Unity)%z
          (Nat.Fast.convert.into.nat (scale (Bin.Signed.negate &g) * &v)%nat_fast
            * Nat.Fast.convert.into.nat (10 ^ &c * Nat.Fast.Unity)%nat_fast)%n
    := Rational.making.multiplication.homomorphism
      (Nat0.Fast.convert.into.nat0 (Nat0.Fast.Positive (scale &g) * &u)%nat0_fast)
      (Nat.Fast.convert.into.nat (scale (Bin.Signed.negate &g) * &v)%nat_fast)
      (Nat0.Fast.convert.into.nat0 (Nat0.Fast.Positive Nat.Fast.Unity * 1%nat0_fast)%nat0_fast)
      (Nat.Fast.convert.into.nat (10 ^ &c * Nat.Fast.Unity)%nat_fast).
  match (Nat.Fast.multiplication.identity (10 ^ &c)%nat_fast) with | _ cunit end.
  match (Nat0.Fast.multiplication.identity (Nat0.Fast.Positive (scale &g) * &u)%nat0_fast)
    with | _ uunit end.
  leibniz
    (fraction.embedding (Nat0.Fast.Positive (scale &g) * &u)%nat0_fast Nat.Fast.Unity),
    &uunit,
    <- (Nat.Fast.conversion.multiplication
      (scale (Bin.Signed.negate &g) * &v)%nat_fast (10 ^ &c * Nat.Fast.Unity)%nat_fast),
    &cunit,
    (Nat.Fast.multiplication.associativity (scale (Bin.Signed.negate &g)) &v (10 ^ &c)%nat_fast)
    in &h.
  leibniz &h in |- *.
  quod idem est.
Qed.

End distance. (* IEEE754.distance *)

(* The value [x / y * 2^g], with [x = t * (q * y + r)], against a value
 * [t * m * 2^g] that rounds [x / (t * y)] to the integer [q] or [q + 1], and
 * against any value [w * 2^g] with [w] outside the open interval between
 * [t * q] and [t * (q + 1)]: the rounded one is never farther, and as near
 * only when it is the other one, both are zero, or both candidates are as
 * near.
 *)
Module closeness. (* IEEE754.closeness *)

(* IEEE754.closeness.specification *)
Local Lemma specification
  : forall (s : Bit) (sz : Bit) (y : Nat.Fast) (g : Bin.Signed) (t : Nat.Fast)
      (q : Nat0.Fast) (r : Nat0.Fast) (r' : Nat.Fast) (m : Nat0.Fast) (w : Nat0.Fast),
      (r + Nat0.Fast.Positive r' = Nat0.Fast.Positive y)%nat0_fast
      -> ((m = q /\ (r <= Nat0.Fast.Positive r')%nat0_fast)
        \/ (m = (++ q)%nat0_fast /\ (Nat0.Fast.Positive r' <= r)%nat0_fast))
      -> ((w <= Nat0.Fast.Positive t * q)%nat0_fast \/ (Nat0.Fast.Positive t * ++ q <= w)%nat0_fast)
      -> (Rational.abs
            (value s (Nat0.Fast.Positive t * (q * Nat0.Fast.Positive y + r))%nat0_fast y g
              - value s (Nat0.Fast.Positive t * m * Nat0.Fast.Positive y)%nat0_fast y g)%q
          <= Rational.abs
            (value s (Nat0.Fast.Positive t * (q * Nat0.Fast.Positive y + r))%nat0_fast y g
              - value sz (w * Nat0.Fast.Positive y)%nat0_fast y g)%q)%q
        /\ (Rational.abs
              (value s (Nat0.Fast.Positive t * (q * Nat0.Fast.Positive y + r))%nat0_fast y g
                - value s (Nat0.Fast.Positive t * m * Nat0.Fast.Positive y)%nat0_fast y g)%q
            = Rational.abs
              (value s (Nat0.Fast.Positive t * (q * Nat0.Fast.Positive y + r))%nat0_fast y g
                - value sz (w * Nat0.Fast.Positive y)%nat0_fast y g)%q
          -> (sz = s /\ w = (Nat0.Fast.Positive t * m)%nat0_fast)
            \/ (w = 0%nat0_fast /\ m = 0%nat0_fast)
            \/ (r = Nat0.Fast.Positive r'
              /\ (w = (Nat0.Fast.Positive t * q)%nat0_fast
                \/ w = (Nat0.Fast.Positive t * ++ q)%nat0_fast))).
Proof.
  lemma addition_right_order_extensivity
    : forall (m : Nat0.Fast) (n : Nat0.Fast), (n <= m + n)%nat0_fast.
  {
    intros m n.
    mutatis mutandis in |- *.
    let proof facto := Nat0.addition.right.order.extensivity
      (Nat0.Fast.convert.into.nat0 &m) (Nat0.Fast.convert.into.nat0 &n).
    ipso facto.
  }
  lemma incrementation_specification
    : forall (n : Nat0.Fast), ((++ n) = n + (Nat0.Fast.Positive Nat.Fast.Unity))%nat0_fast.
  {
    intro n.
    mutatis mutandis in |- *.
    leibniz
      (Nat0.incrementation.specification (Nat0.Fast.convert.into.nat0 &n)),
      (Nat0.addition.commutativity (Nat0.Positive Nat.One) (Nat0.Fast.convert.into.nat0 &n))
      in |- *.
    quod idem est.
  }
  lemma multiplication_left_cancellation
    : forall (k : Nat0.Fast) (m : Nat0.Fast) (n : Nat0.Fast),
        (0 < k)%nat0_fast -> (k * m = k * n)%nat0_fast -> m = n.
  {
    intros k m n h e.
    mutatis mutandis in &h, &e |- *.
    let proof facto := Nat0.multiplication.left.cancellation
      (Nat0.Fast.convert.into.nat0 &k) (Nat0.Fast.convert.into.nat0 &m)
      (Nat0.Fast.convert.into.nat0 &n) &h &e.
    ipso facto.
  }
  lemma multiplication_left_order_monotonicity
    : forall (k : Nat0.Fast) (m : Nat0.Fast) (n : Nat0.Fast), (m <= n -> k * m <= k * n)%nat0_fast.
  {
    intros k m n h.
    mutatis mutandis in &h |- *.
    let proof facto := Nat0.multiplication.left.order.monotonicity
      (Nat0.Fast.convert.into.nat0 &k) (Nat0.Fast.convert.into.nat0 &m)
      (Nat0.Fast.convert.into.nat0 &n) &h.
    ipso facto.
  }
  lemma multiplication_left_order_strict_monotonicity
    : forall (k : Nat0.Fast) (m : Nat0.Fast) (n : Nat0.Fast),
        (0 < k -> m < n -> k * m < k * n)%nat0_fast.
  {
    intros k m n h l.
    match &k with | | c end.
    - mutatis mutandis in &h.
      ex (Nat0.order.strict.irreflexivity _ &h) quodlibet.
    - mutatis mutandis in &l |- *.
      let proof facto := Nat0.multiplication.left.order.strict.monotonicity
        (Nat.Fast.convert.into.nat &c) (Nat0.Fast.convert.into.nat0 &m)
        (Nat0.Fast.convert.into.nat0 &n) &l.
      ipso facto.
  }
  lemma order_strict_irreflexivity : forall (n : Nat0.Fast), ~ (n < n)%nat0_fast.
  {
    intro n.
    mutatis mutandis in |- *.
    ipso (Nat0.order.strict.irreflexivity (Nat0.Fast.convert.into.nat0 &n)).
  }
  lemma positive_order_positivity
    : forall (x : Nat.Fast), (0 < Nat0.Fast.Positive x)%nat0_fast.
  {
    intro x.
    mutatis mutandis in |- *.
    ipso (Nat0.positive.order.positivity (Nat.Fast.convert.into.nat &x)).
  }
  lemma subtraction_saturating_specification
    : forall (m : Nat0.Fast) (n : Nat0.Fast),
        (n <= m)%nat0_fast -> (n + Nat0.Fast.sub.saturating m n = m)%nat0_fast.
  {
    intros m n h.
    mutatis mutandis in &h |- *.
    ipso (Nat0.subtraction.saturating.specification &h).
  }
  intros s sz y g t q r r' m w split choice gap.
  let X := (Nat0.Fast.Positive &t * (&q * Nat0.Fast.Positive &y + &r))%nat0_fast in |- *.
  lemma low
    : (&X = Nat0.Fast.Positive &t * &q * Nat0.Fast.Positive &y + Nat0.Fast.Positive &t *
      &r)%nat0_fast.
  {
    match
      (Nat0.Fast.multiplication.distributivity.over.addition
        (Nat0.Fast.Positive &t) (&q * Nat0.Fast.Positive &y)%nat0_fast &r)
      with | left _ end.
    simpl &X in |- *.
    leibniz
      &left,
      <- (Nat0.Fast.multiplication.associativity (Nat0.Fast.Positive &t) &q (Nat0.Fast.Positive &y))
      in |- *.
    quod idem est.
  }
  lemma below : (Nat0.Fast.Positive &t * &r <= &X)%nat0_fast.
  {
    leibniz &low in |- *.
    ipso
      (&addition_right_order_extensivity
        (Nat0.Fast.Positive &t * &q * Nat0.Fast.Positive &y)%nat0_fast _).
  }
  lemma high
    : (Nat0.Fast.Positive &t * (++ &q) * Nat0.Fast.Positive &y
      = &X + Nat0.Fast.Positive &t * Nat0.Fast.Positive &r')%nat0_fast.
  {
    match
      (Nat0.Fast.multiplication.distributivity.over.addition
        (Nat0.Fast.Positive &y) &q (Nat0.Fast.Positive Nat.Fast.Unity))
      with | _ right end.
    match
      (Nat0.Fast.multiplication.distributivity.over.addition
        (Nat0.Fast.Positive &t) (&q * Nat0.Fast.Positive &y + &r)%nat0_fast
        (Nat0.Fast.Positive &r'))
      with | left _ end.
    match (Nat0.Fast.multiplication.identity (Nat0.Fast.Positive &y)) with | one _ end.
    simpl &X in |- *.
    leibniz
      (Nat0.Fast.multiplication.associativity
        (Nat0.Fast.Positive &t) (++ &q)%nat0_fast (Nat0.Fast.Positive &y)),
      (&incrementation_specification &q), &right, &one, <- &left,
      (Nat0.Fast.addition.associativity
        (&q * Nat0.Fast.Positive &y)%nat0_fast &r (Nat0.Fast.Positive &r')),
      &split
      in |- *.
    quod idem est.
  }
  lemma zero
    : forall (n : Nat0.Fast) (c : Nat0.Fast), n = (c + n)%nat0_fast -> c = 0%nat0_fast.
  {
    intros n c h.
    match (Nat0.Fast.addition.cancellativity 0%nat0_fast &n &c) with | _ right end.
    ipso (symm (&right &h)).
  }
  lemma unit
    : forall (n : Nat0.Fast) (c : Nat.Fast),
        (n * Nat0.Fast.Positive c)%nat0_fast = 0%nat0_fast -> n = 0%nat0_fast.
  {
    intros n c h.
    match (Nat0.Fast.multiplication.integrality _ _ &h) with | z | p end.
    - ipso &z.
    - ex &p quodlibet.
  }
  lemma sides : &sz = &s \/ &sz = Bit.flip &s.
  {
    match &s with | | end; match &sz with | | end.
    - ipso (disjoin (refl _), _).
    - ipso (disjoin _, (refl _)).
    - ipso (disjoin _, (refl _)).
    - ipso (disjoin (refl _), _).
  }
  let proof tpos := &positive_order_positivity &t.
  match &choice with | down | up end.
  - match &down with | mq rr end.
    lemma ex1
      : (&X = Nat0.Fast.Positive &t * &m * Nat0.Fast.Positive &y + Nat0.Fast.Positive &t *
        &r)%nat0_fast.
    {
      leibniz &mq in |- *.
      ipso &low.
    }
    leibniz
      (distance.forward &s &X (Nat0.Fast.Positive &t * &m * Nat0.Fast.Positive &y)%nat0_fast
        (Nat0.Fast.Positive &t * &r)%nat0_fast &y &g &ex1)
      in |- *.
    match &sides with | same | opp end.
    + leibniz &same in |- *.
      match &gap with | lw | hw end.
      * let proof hj := &subtraction_saturating_specification _ _ &lw.
        let j := (Nat0.Fast.sub.saturating (Nat0.Fast.Positive &t * &q) &w)%nat0_fast in &hj.
        let proof j := &j.
        lemma ex2
          : (&X = &w * Nat0.Fast.Positive &y
              + (&j * Nat0.Fast.Positive &y + Nat0.Fast.Positive &t * &r))%nat0_fast.
        {
          match
            (Nat0.Fast.multiplication.distributivity.over.addition (Nat0.Fast.Positive &y) &w &j)
            with | _ right end.
          leibniz
            &low, <- &hj, &right,
            (Nat0.Fast.addition.associativity
              (&w * Nat0.Fast.Positive &y)%nat0_fast (&j * Nat0.Fast.Positive &y)%nat0_fast
              (Nat0.Fast.Positive &t * &r)%nat0_fast)
            in |- *.
          quod idem est.
        }
        leibniz
          (distance.forward &s &X (&w * Nat0.Fast.Positive &y)%nat0_fast
            (&j * Nat0.Fast.Positive &y + Nat0.Fast.Positive &t * &r)%nat0_fast &y &g &ex2)
          in |- *.
        divide et impera.
        --  ipso
              (distance.order _ _ &y &g
                (&addition_right_order_extensivity (&j * Nat0.Fast.Positive &y)%nat0_fast
                  _)).
        --  intro e.
            let proof c := distance.equality _ _ _ _ &e.
            let proof jz := &unit _ _ (&zero _ _ &c).
            match (Nat0.Fast.addition.identity &w) with | _ wz end.
            leibniz &jz, &wz, <- &mq in &hj.
            ipso (disjoin (conjoin (refl _), &hj), _).
      * let proof hj := &subtraction_saturating_specification _ _ &hw.
        let j := (Nat0.Fast.sub.saturating &w (Nat0.Fast.Positive &t * ++ &q))%nat0_fast in &hj.
        let proof j := &j.
        lemma ex3
          : (&w * Nat0.Fast.Positive &y
            = &X + (Nat0.Fast.Positive &t * Nat0.Fast.Positive &r' + &j * Nat0.Fast.Positive
              &y))%nat0_fast.
        {
          match
            (Nat0.Fast.multiplication.distributivity.over.addition
              (Nat0.Fast.Positive &y) (Nat0.Fast.Positive &t * ++ &q)%nat0_fast &j)
            with | _ right end.
          leibniz
            <- &hj, &right, &high,
            (Nat0.Fast.addition.associativity
              &X (Nat0.Fast.Positive &t * Nat0.Fast.Positive &r')%nat0_fast
              (&j * Nat0.Fast.Positive &y)%nat0_fast)
            in |- *.
          quod idem est.
        }
        leibniz
          (distance.backward &s (&w * Nat0.Fast.Positive &y)%nat0_fast &X
            (Nat0.Fast.Positive &t * Nat0.Fast.Positive &r' + &j * Nat0.Fast.Positive &y)%nat0_fast
            &y &g &ex3)
          in |- *.
        let proof up
          := &addition_right_order_extensivity
            (&j * Nat0.Fast.Positive &y)%nat0_fast (Nat0.Fast.Positive &t * Nat0.Fast.Positive
              &r')%nat0_fast.
        leibniz
          (Nat0.Fast.addition.commutativity
            (&j * Nat0.Fast.Positive &y)%nat0_fast (Nat0.Fast.Positive &t * Nat0.Fast.Positive
              &r')%nat0_fast)
          in &up.
        let proof tr := &multiplication_left_order_monotonicity (Nat0.Fast.Positive &t) _
          _ &rr.
        divide et impera.
        --  ipso (distance.order _ _ &y &g (Closure.Reflexive.transitivity _ _ _ &tr &up)).
        --  intro e.
            let proof c := distance.equality _ _ _ _ &e.
            simpl Nat0.Fast.LessThanOrEqualTo, Closure.Reflexive.T in &rr.
            match &rr with | tie | less end.
            ++  leibniz &tie in &c.
                leibniz
                  (Nat0.Fast.addition.commutativity
                    (Nat0.Fast.Positive &t * Nat0.Fast.Positive &r')%nat0_fast
                    (&j * Nat0.Fast.Positive &y)%nat0_fast)
                  in &c.
                let proof jz := &unit _ _ (&zero _ _ &c).
                match (Nat0.Fast.addition.identity (Nat0.Fast.Positive &t * ++ &q)%nat0_fast)
                  with | _ wz end.
                leibniz &jz, &wz in &hj.
                ipso (disjoin _, (disjoin _, (conjoin &tie, (disjoin _, (symm &hj))))).
            ++  let proof l
                  := &multiplication_left_order_strict_monotonicity
                    (Nat0.Fast.Positive &t) _ _ &tpos &less.
                leibniz &c in &l.
                ex
                  (&order_strict_irreflexivity _ (Closure.Reflexive.right.absorption &l
                    &up))
                  quodlibet.
    + leibniz &opp in |- *.
      leibniz (distance.opposite &s &X (&w * Nat0.Fast.Positive &y)%nat0_fast &y &g) in |- *.
      let proof up
        := &addition_right_order_extensivity (&w * Nat0.Fast.Positive &y)%nat0_fast &X.
      leibniz (Nat0.Fast.addition.commutativity (&w * Nat0.Fast.Positive &y)%nat0_fast &X) in &up.
      divide et impera.
      * ipso (distance.order _ _ &y &g (Closure.Reflexive.transitivity _ _ _ &below &up)).
      * intro e.
        let proof c := distance.equality _ _ _ _ &e.
        leibniz &low in &c.
        leibniz
          (Nat0.Fast.addition.associativity
            (Nat0.Fast.Positive &t * &q * Nat0.Fast.Positive &y)%nat0_fast
            (Nat0.Fast.Positive &t * &r)%nat0_fast (&w * Nat0.Fast.Positive &y)%nat0_fast),
          (Nat0.Fast.addition.commutativity
            (Nat0.Fast.Positive &t * &r)%nat0_fast (&w * Nat0.Fast.Positive &y)%nat0_fast),
          <- (Nat0.Fast.addition.associativity
            (Nat0.Fast.Positive &t * &q * Nat0.Fast.Positive &y)%nat0_fast
            (&w * Nat0.Fast.Positive &y)%nat0_fast (Nat0.Fast.Positive &t * &r)%nat0_fast)
          in &c.
        match (Nat0.Fast.addition.conicality _ _ (&zero _ _ &c)) with | qz wz end.
        let proof wz := &unit _ _ &wz.
        let proof qz := &unit _ _ &qz.
        match (Nat0.Fast.multiplication.integrality _ _ &qz) with | tz | qz' end.
        --  ex &tz quodlibet.
        --  leibniz <- &mq in &qz'.
            ipso (disjoin _, (disjoin (conjoin &wz, &qz'), _)).
  - match &up with | mq rr end.
    lemma ex1
      : (Nat0.Fast.Positive &t * &m * Nat0.Fast.Positive &y
        = &X + Nat0.Fast.Positive &t * Nat0.Fast.Positive &r')%nat0_fast.
    {
      leibniz &mq in |- *.
      ipso &high.
    }
    leibniz
      (distance.backward &s (Nat0.Fast.Positive &t * &m * Nat0.Fast.Positive &y)%nat0_fast &X
        (Nat0.Fast.Positive &t * Nat0.Fast.Positive &r')%nat0_fast &y &g &ex1)
      in |- *.
    let proof tr := &multiplication_left_order_monotonicity (Nat0.Fast.Positive &t) _ _
      &rr.
    match &sides with | same | opp end.
    + leibniz &same in |- *.
      match &gap with | lw | hw end.
      * let proof hj := &subtraction_saturating_specification _ _ &lw.
        let j := (Nat0.Fast.sub.saturating (Nat0.Fast.Positive &t * &q) &w)%nat0_fast in &hj.
        let proof j := &j.
        lemma ex2
          : (&X = &w * Nat0.Fast.Positive &y
              + (&j * Nat0.Fast.Positive &y + Nat0.Fast.Positive &t * &r))%nat0_fast.
        {
          match
            (Nat0.Fast.multiplication.distributivity.over.addition (Nat0.Fast.Positive &y) &w &j)
            with | _ right end.
          leibniz
            &low, <- &hj, &right,
            (Nat0.Fast.addition.associativity
              (&w * Nat0.Fast.Positive &y)%nat0_fast (&j * Nat0.Fast.Positive &y)%nat0_fast
              (Nat0.Fast.Positive &t * &r)%nat0_fast)
            in |- *.
          quod idem est.
        }
        leibniz
          (distance.forward &s &X (&w * Nat0.Fast.Positive &y)%nat0_fast
            (&j * Nat0.Fast.Positive &y + Nat0.Fast.Positive &t * &r)%nat0_fast &y &g &ex2)
          in |- *.
        let proof ext
          := &addition_right_order_extensivity (&j * Nat0.Fast.Positive &y)%nat0_fast
            (Nat0.Fast.Positive &t * &r)%nat0_fast.
        divide et impera.
        --  ipso (distance.order _ _ &y &g (Closure.Reflexive.transitivity _ _ _ &tr &ext)).
        --  intro e.
            let proof c := distance.equality _ _ _ _ &e.
            simpl Nat0.Fast.LessThanOrEqualTo, Closure.Reflexive.T in &rr.
            match &rr with | tie | less end.
            ++  leibniz <- &tie in &c.
                let proof jz := &unit _ _ (&zero _ _ &c).
                match (Nat0.Fast.addition.identity &w) with | _ wz end.
                leibniz &jz, &wz in &hj.
                ipso (disjoin _, (disjoin _, (conjoin (symm &tie), (disjoin &hj, _)))).
            ++  let proof l
                  := &multiplication_left_order_strict_monotonicity
                    (Nat0.Fast.Positive &t) _ _ &tpos &less.
                let proof l' := Closure.Reflexive.right.absorption &l &ext.
                leibniz <- &c in &l'.
                ex (&order_strict_irreflexivity _ &l') quodlibet.
      * let proof hj := &subtraction_saturating_specification _ _ &hw.
        let j := (Nat0.Fast.sub.saturating &w (Nat0.Fast.Positive &t * ++ &q))%nat0_fast in &hj.
        let proof j := &j.
        lemma ex3
          : (&w * Nat0.Fast.Positive &y
            = &X + (Nat0.Fast.Positive &t * Nat0.Fast.Positive &r' + &j * Nat0.Fast.Positive
              &y))%nat0_fast.
        {
          match
            (Nat0.Fast.multiplication.distributivity.over.addition
              (Nat0.Fast.Positive &y) (Nat0.Fast.Positive &t * ++ &q)%nat0_fast &j)
            with | _ right end.
          leibniz
            <- &hj, &right, &high,
            (Nat0.Fast.addition.associativity
              &X (Nat0.Fast.Positive &t * Nat0.Fast.Positive &r')%nat0_fast
              (&j * Nat0.Fast.Positive &y)%nat0_fast)
            in |- *.
          quod idem est.
        }
        leibniz
          (distance.backward &s (&w * Nat0.Fast.Positive &y)%nat0_fast &X
            (Nat0.Fast.Positive &t * Nat0.Fast.Positive &r' + &j * Nat0.Fast.Positive &y)%nat0_fast
            &y &g &ex3)
          in |- *.
        let proof up
          := &addition_right_order_extensivity
            (&j * Nat0.Fast.Positive &y)%nat0_fast (Nat0.Fast.Positive &t * Nat0.Fast.Positive
              &r')%nat0_fast.
        leibniz
          (Nat0.Fast.addition.commutativity
            (&j * Nat0.Fast.Positive &y)%nat0_fast (Nat0.Fast.Positive &t * Nat0.Fast.Positive
              &r')%nat0_fast)
          in &up.
        divide et impera.
        --  ipso (distance.order _ _ &y &g &up).
        --  intro e.
            let proof c := distance.equality _ _ _ _ &e.
            leibniz
              (Nat0.Fast.addition.commutativity
                (Nat0.Fast.Positive &t * Nat0.Fast.Positive &r')%nat0_fast
                (&j * Nat0.Fast.Positive &y)%nat0_fast)
              in &c.
            let proof jz := &unit _ _ (&zero _ _ &c).
            match (Nat0.Fast.addition.identity (Nat0.Fast.Positive &t * ++ &q)%nat0_fast)
              with | _ wz end.
            leibniz &jz, &wz, <- &mq in &hj.
            ipso (disjoin (conjoin (refl _), (symm &hj)), _).
    + leibniz &opp in |- *.
      leibniz (distance.opposite &s &X (&w * Nat0.Fast.Positive &y)%nat0_fast &y &g) in |- *.
      let proof upw
        := &addition_right_order_extensivity (&w * Nat0.Fast.Positive &y)%nat0_fast &X.
      leibniz (Nat0.Fast.addition.commutativity (&w * Nat0.Fast.Positive &y)%nat0_fast &X) in &upw.
      let proof chain := Closure.Reflexive.transitivity _ _ _ &below &upw.
      divide et impera.
      * ipso (distance.order _ _ &y &g (Closure.Reflexive.transitivity _ _ _ &tr &chain)).
      * intro e.
        let proof c := distance.equality _ _ _ _ &e.
        let proof a1 := &tr.
        leibniz &c in &a1.
        let proof eq1 := Closure.Reflexive.antisymmetry _ _ &chain &a1.
        let proof tie := &multiplication_left_cancellation _ _ _ &tpos (trans &c, (symm &eq1)).
        let proof a2 := &upw.
        leibniz <- &eq1 in &a2.
        let proof xr := Closure.Reflexive.antisymmetry _ _ &a2 &below.
        let proof c' := &eq1.
        leibniz <- &xr in &c'.
        leibniz (Nat0.Fast.addition.commutativity &X (&w * Nat0.Fast.Positive &y)%nat0_fast) in &c'.
        let proof wz := &unit _ _ (&zero _ _ &c').
        let proof d := &low.
        leibniz <- &xr in &d.
        let proof qz := &unit _ _ (&zero _ _ &d).
        match (Nat0.Fast.multiplication.integrality _ _ &qz) with | tz | qz' end.
        --  ex &tz quodlibet.
        --  leibniz &qz' in |- *.
            ipso (disjoin _, (disjoin _, (conjoin (symm &tie), (disjoin &wz, _)))).
Qed.

End closeness. (* IEEE754.closeness *)

(* Laws of the nearer of two values. *)
Module nearness. (* IEEE754.nearness *)

(* When [r] is no farther from [c] than [w], their sum is at most [c + c] for
 * [w] below [r] and at least [c + c] for [w] above it.
 *)
(* IEEE754.nearness.midpoint *)
Local Lemma midpoint
  : forall (c : Rational) (r : Rational) (w : Rational),
      (Rational.abs (c - r)%q <= Rational.abs (c - w)%q)%q
      -> ((w < r)%q -> (r + w <= c + c)%q) /\ ((r < w)%q -> (c + c <= r + w)%q).
Proof.
  intros c r w near.
  lemma lift : forall (x : Rational) (y : Rational) (z : Rational), (x < y)%q -> (x + z < y + z)%q.
  {
    intros x y z h.
    let proof s := Rational.addition.order.strict.monotonicity &z &x &y &h.
    leibniz (Rational.addition.commutativity &z &x), (Rational.addition.commutativity &z &y) in &s.
    ipso &s.
  }
  lemma shift
    : forall (x : Rational) (y : Rational) (z : Rational), (x <= y)%q -> (x + z <= y + z)%q.
  {
    intros x y z h.
    simpl Rational.LessThanOrEqualTo, Closure.Reflexive in &h.
    match &h with | same | less end.
    - leibniz &same in |- *.
      ipso (Closure.Reflexive.reflexivity _).
    - ipso (Closure.Reflexive.inclusion _ _ (&lift &x &y &z &less)).
  }
  divide et impera.
  - intro below.
    match (Ordered.order.strict.trichotomy (compare := Rational.compare) &c &r)
      with | cr | rest end.
    + leibniz
        <- (Rational.subtraction.anticommutativity &c &r),
        (Rational.negation.magnitude (&r - &c)%q),
        (Rational.magnitude.identity (&r - &c)%q
          (Closure.Reflexive.inclusion _ _
            (modus aequans (Rational.order.subtraction.positivity &c &r), &cr)))
        in &near.
      match (Ordered.order.strict.trichotomy (compare := Rational.compare) &c &w)
        with | cw | rest' end.
      * leibniz
          <- (Rational.subtraction.anticommutativity &c &w),
          (Rational.negation.magnitude (&w - &c)%q),
          (Rational.magnitude.identity (&w - &c)%q
            (Closure.Reflexive.inclusion _ _
              (modus aequans (Rational.order.subtraction.positivity &c &w), &cw)))
          in &near.
        let proof d := Rational.order.subtraction.left.monotonicity &w &r &c &below.
        ex
          (Ordered.order.strict.irreflexivity (compare := Rational.compare) _
            (Closure.Reflexive.left.absorption &near &d))
          quodlibet.
      * match &rest' with | cw | wc end.
        --  leibniz
              <- &cw,
              (Rational.subtraction.specification &c &c),
              (Rational.addition.right.inverse &c),
              (Rational.magnitude.identity Rational.Zero (Closure.Reflexive.reflexivity _))
              in &near.
            let proof p := modus aequans (Rational.order.subtraction.positivity &c &r), &cr.
            ex
              (Ordered.order.strict.irreflexivity (compare := Rational.compare) _
                (Closure.Reflexive.left.absorption &near &p))
              quodlibet.
        --  leibniz
              (Rational.magnitude.identity (&c - &w)%q
                (Closure.Reflexive.inclusion _ _
                  (modus aequans (Rational.order.subtraction.positivity &w &c), &wc)))
              in &near.
            let proof s := &shift _ _ (&c + &w)%q &near.
            leibniz
              <- (Rational.addition.associativity (&r - &c)%q &c &w),
              (Rational.addition.inversion.subtraction &r &c),
              (Rational.addition.commutativity &c &w),
              <- (Rational.addition.associativity (&c - &w)%q &w &c),
              (Rational.addition.inversion.subtraction &c &w)
              in &s.
            ipso &s.
    + match &rest with | cr | rc end.
      * leibniz <- &cr in &below |- *.
        let proof s := Rational.addition.order.strict.monotonicity &c &w &c &below.
        ipso (Closure.Reflexive.inclusion _ _ &s).
      * let proof wc := Rational.order.strict.transitivity _ _ _ &below &rc.
        let proof s1 := Rational.addition.order.strict.monotonicity &r &w &c &wc.
        let proof s2 := &lift &r &c &c &rc.
        ipso (Closure.Reflexive.inclusion _ _ (Rational.order.strict.transitivity _ _ _ &s1 &s2)).
  - intro above.
    match (Ordered.order.strict.trichotomy (compare := Rational.compare) &c &r)
      with | cr | rest end.
    + let proof cw := Rational.order.strict.transitivity _ _ _ &cr &above.
      let proof s1 := &lift &c &r &c &cr.
      let proof s2 := Rational.addition.order.strict.monotonicity &r &c &w &cw.
      ipso (Closure.Reflexive.inclusion _ _ (Rational.order.strict.transitivity _ _ _ &s1 &s2)).
    + match &rest with | cr | rc end.
      * leibniz <- &cr in &above |- *.
        let proof s := Rational.addition.order.strict.monotonicity &c &c &w &above.
        ipso (Closure.Reflexive.inclusion _ _ &s).
      * leibniz
          (Rational.magnitude.identity (&c - &r)%q
            (Closure.Reflexive.inclusion _ _
              (modus aequans (Rational.order.subtraction.positivity &r &c), &rc)))
          in &near.
        match (Ordered.order.strict.trichotomy (compare := Rational.compare) &c &w)
          with | cw | rest' end.
        --  leibniz
              <- (Rational.subtraction.anticommutativity &c &w),
              (Rational.negation.magnitude (&w - &c)%q),
              (Rational.magnitude.identity (&w - &c)%q
                (Closure.Reflexive.inclusion _ _
                  (modus aequans (Rational.order.subtraction.positivity &c &w), &cw)))
              in &near.
            let proof s := &shift _ _ (&r + &c)%q &near.
            leibniz
              <- (Rational.addition.associativity (&c - &r)%q &r &c),
              (Rational.addition.inversion.subtraction &c &r),
              (Rational.addition.commutativity &r &c),
              <- (Rational.addition.associativity (&w - &c)%q &c &r),
              (Rational.addition.inversion.subtraction &w &c),
              (Rational.addition.commutativity &w &r)
              in &s.
            ipso &s.
        --  match &rest' with | cw | wc end.
            ++  leibniz
                  <- &cw,
                  (Rational.subtraction.specification &c &c),
                  (Rational.addition.right.inverse &c),
                  (Rational.magnitude.identity Rational.Zero (Closure.Reflexive.reflexivity _))
                  in &near.
                let proof p := modus aequans (Rational.order.subtraction.positivity &r &c), &rc.
                ex
                  (Ordered.order.strict.irreflexivity (compare := Rational.compare) _
                    (Closure.Reflexive.left.absorption &near &p))
                  quodlibet.
            ++  leibniz
                  (Rational.magnitude.identity (&c - &w)%q
                    (Closure.Reflexive.inclusion _ _
                      (modus aequans (Rational.order.subtraction.positivity &w &c), &wc)))
                  in &near.
                let proof d := Rational.order.subtraction.right.antitonicity &r &w &c &above.
                ex
                  (Ordered.order.strict.irreflexivity (compare := Rational.compare) _
                    (Closure.Reflexive.left.absorption &near &d))
                  quodlibet.
Qed.

End nearness. (* IEEE754.nearness *)

(* A number of a format [F]: its bits, read as IEEE 754 reads them, and the
 * laws of that reading.
 *)
Module Laws (F : Format). (* IEEE754.Laws *)

(* IEEE754.Laws.T *)
Inductive T : Type :=
  | introduction : F.Bits -> T.

(* What the bits of a number stand for: zero or an infinity with its sign, a
 * NaN with its sign and payload, or a finite value [m * 2^e] with its sign,
 * [e] the exponent of the least significant bit of [m].
 *)
Module Representation. (* IEEE754.Laws.Representation *)

Module bounds. (* IEEE754.Laws.Representation.bounds *)

(* A payload is not zero and has at most [t] bits. *)
(* IEEE754.Laws.Representation.bounds.payload *)
(* [Nat0.Fast -> Bool] *)
Definition payload := fun (n : Nat0.Fast) .
  (Nat0.Fast.less_than 0%nat0_fast n
    && Nat0.Fast.less_than n (10 ^ F.width.significand.trailing)%nat_fast)%bool.

(* [m] has exactly [p] bits and [e] runs from [emin - (p - 1)] to
 * [emax - (p - 1)], [p - 1] being [t].
 *)
(* IEEE754.Laws.Representation.bounds.normal *)
(* [Nat0.Fast -> Bin.Signed -> Bool] *)
Definition normal := fun (m : Nat0.Fast) (e : Bin.Signed) .
  (Nat0.Fast.less_than_or_equal_to (10 ^ F.width.significand.trailing)%nat_fast m
    && Nat0.Fast.less_than m (10 ^ F.precision)%nat_fast
    && Bin.Signed.less_than_or_equal_to
      (F.exponent.minimum - F.width.significand.trailing)%b e
    && Bin.Signed.less_than_or_equal_to
      e (F.exponent.maximum - F.width.significand.trailing)%b)%bool.

(* [m] is positive with fewer than [p] bits and [e] is [emin - (p - 1)]. *)
(* IEEE754.Laws.Representation.bounds.subnormal *)
(* [Nat0.Fast -> Bin.Signed -> Bool] *)
Definition subnormal := fun (m : Nat0.Fast) (e : Bin.Signed) .
  (Nat0.Fast.less_than 0%nat0_fast m
    && Nat0.Fast.less_than m (10 ^ F.width.significand.trailing)%nat_fast
    && Bin.Signed.equal_to e (F.exponent.minimum - F.width.significand.trailing)%b)%bool.

End bounds. (* IEEE754.Laws.Representation.bounds *)

(* IEEE754.Laws.Representation.T *)
Inductive T : Type :=
  | Zero     : Bit -> T
  | Infinity : Bit -> T
  | NaN
    : forall (s : Bit) (payload : Nat0.Fast),
        Assert (bounds.payload payload) -> T
  | Finite
    : forall (s : Bit) (m : Nat0.Fast) (e : Bin.Signed),
        Assert (bounds.normal m e || bounds.subnormal m e)%bool -> T.

Abbreviation Representation := T.

Module test. (* IEEE754.Laws.Representation.test *)

Module bounds := bounds. (* IEEE754.Laws.Representation.test.bounds *)

(* The leading bit of a payload of [t] bits is 1: twice the payload reaches
 * [2^t].
 *)
(* IEEE754.Laws.Representation.test.quiet *)
(* [Nat0.Fast -> Bool] *)
Definition quiet := fun (n : Nat0.Fast) .
  Nat0.Fast.less_than_or_equal_to (10 ^ F.width.significand.trailing)%nat_fast (10 * n)%nat0_fast.

End test. (* IEEE754.Laws.Representation.test *)

End Representation. (* IEEE754.Laws.Representation *)

Abbreviation Representation := Representation.T.

Module field. (* IEEE754.Laws.field *)

(* The sign bit, the highest. *)
(* IEEE754.Laws.field.sign *)
(* [F.Bits -> Bit] *)
Local Definition sign := fun (x : F.Bits) .
  match ((F.convert.into.nat0.fast x /. (10 ^ F.width.significand.trailing)%nat_fast)
          /. (10 ^ F.width.exponent)%nat_fast)%nat0_fast with
  | Nat0.Fast.Zero       => 0%bit
  | Nat0.Fast.Positive _ => 1%bit
  end.

(* The biased exponent, the [w] bits below the sign bit. *)
(* IEEE754.Laws.field.exponent *)
(* [F.Bits -> Nat0.Fast] *)
Local Definition exponent := fun (x : F.Bits) .
  ((F.convert.into.nat0.fast x /. (10 ^ F.width.significand.trailing)%nat_fast)
    %. (10 ^ F.width.exponent)%nat_fast)%nat0_fast.

Module significand. (* IEEE754.Laws.field.significand *)

(* The [t] lowest bits. *)
(* IEEE754.Laws.field.significand.trailing *)
(* [F.Bits -> Nat0.Fast] *)
Local Definition trailing := fun (x : F.Bits) .
  (F.convert.into.nat0.fast x %. (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast.

End significand. (* IEEE754.Laws.field.significand *)

End field. (* IEEE754.Laws.field *)

(* The bits with the sign [s], the biased exponent [exponent] and the trailing
 * significand [trailing].
 *)
(* IEEE754.Laws.assemble *)
(* [Bit -> Nat0.Fast -> Nat0.Fast -> F.Bits] *)
Local Definition assemble := fun (s : Bit) (exponent : Nat0.Fast) (trailing : Nat0.Fast) .
  F.convert.from.nat0.fast
    ((Bit.convert.into.nat0.fast s * (10 ^ F.width.exponent)%nat_fast + exponent)
      * (10 ^ F.width.significand.trailing)%nat_fast
      + trailing)%nat0_fast.

(* The three fields read as IEEE 754 reads them; a biased exponent of all
 * ones, [bias :: 1], is an infinity or a NaN. The fields of a format always
 * pass the checks and never exceed all ones; the branches for the other case
 * answer a zero or an infinity of the same sign.
 *)
(* IEEE754.Laws.decode *)
(* [Bit -> Nat0.Fast -> Nat0.Fast -> Representation] *)
Local Definition decode := fun (s : Bit) (exponent : Nat0.Fast) (trailing : Nat0.Fast) .
  match exponent with
  | Nat0.Fast.Zero =>
      match trailing with
      | Nat0.Fast.Zero       => Representation.Zero s
      | Nat0.Fast.Positive _ =>
          Option.unwrap.or (Representation.Zero s)
            (Assert.guard
              (Representation.test.bounds.normal
                trailing (F.exponent.minimum - F.width.significand.trailing)%b
                || Representation.test.bounds.subnormal
                  trailing (F.exponent.minimum - F.width.significand.trailing)%b)%bool
              (Representation.Finite
                s trailing (F.exponent.minimum - F.width.significand.trailing)%b))
      end
  | Nat0.Fast.Positive q =>
      match Nat.Fast.compare q (F.bias :: 1)%nat_fast with
      | Comparison.Less =>
          Option.unwrap.or (Representation.Zero s)
            (Assert.guard
              (Representation.test.bounds.normal
                (trailing + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
                (exponent - F.bias - F.width.significand.trailing)%b
                || Representation.test.bounds.subnormal
                  (trailing + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
                  (exponent - F.bias - F.width.significand.trailing)%b)%bool
              (Representation.Finite
                s
                (trailing + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
                (exponent - F.bias - F.width.significand.trailing)%b))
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

Module convert. (* IEEE754.Laws.convert *)

Module into. (* IEEE754.Laws.convert.into *)

(* IEEE754.Laws.convert.into.bits *)
(* [T -> F.Bits] *)
Definition bits := fun (x : T) .
  match x with
  | Laws.introduction b => b
  end.

(* IEEE754.Laws.convert.into.representation *)
(* [T -> Representation] *)
Definition representation := fun (x : T) .
  decode
    (field.sign (convert.into.bits x))
    (field.exponent (convert.into.bits x))
    (field.significand.trailing (convert.into.bits x)).

(* The value of a zero or a finite number, [None] for an infinity or a NaN.
 * The value is unary inside, so this states laws and is not for computing.
 *)
(* IEEE754.Laws.convert.into.rational *)
(* [T -> Option Rational] *)
Definition rational := fun (x : T) .
  match convert.into.representation x with
  | Representation.Zero _         => Some Rational.Zero
  | Representation.Infinity _     => None
  | Representation.NaN _ _ _      => None
  | Representation.Finite s m e _ =>
      let magnitude :=
        match e with
        | Bin.Signed.Negative k =>
            Rational.make
              (Nat0.Fast.convert.into.nat0 m) (Nat.Fast.convert.into.nat (10 ^ k)%nat_fast)
        | Bin.Signed.Zero =>
            Rational.make (Nat0.Fast.convert.into.nat0 m) Nat.One
        | Bin.Signed.Positive k =>
            Rational.make (Nat0.Fast.convert.into.nat0 (m * (10 ^ k)%nat_fast)%nat0_fast) Nat.One
        end
      in
      match s with
      | Bit.Zero => Some magnitude
      | Bit.One  => Some (Rational.negate magnitude)
      end
  end.

End into. (* IEEE754.Laws.convert.into *)

Module from. (* IEEE754.Laws.convert.from *)

(* IEEE754.Laws.convert.from.bits *)
(* [F.Bits -> T] *)
Definition bits := fun (b : F.Bits) . Laws.introduction b.

(* A normal value keeps [m] less its leading bit and its biased exponent
 * [e + t + bias]; a subnormal one keeps [m] over an exponent field of 0.
 *)
(* IEEE754.Laws.convert.from.representation *)
(* [Representation -> T] *)
Definition representation := fun (r : Representation) .
  match r with
  | Representation.Zero s => convert.from.bits (assemble s 0%nat0_fast 0%nat0_fast)
  | Representation.Infinity s =>
      convert.from.bits (assemble s (F.bias :: 1)%nat_fast 0%nat0_fast)
  | Representation.NaN s payload _ =>
      convert.from.bits (assemble s (F.bias :: 1)%nat_fast payload)
  | Representation.Finite s m e _ =>
      match Representation.test.bounds.normal m e with
      | true =>
          convert.from.bits
            (assemble s
              (Option.unwrap.or 0%nat0_fast
                (Bin.Signed.convert.into.nat0.fast
                  (e + F.width.significand.trailing + F.bias)%b))
              (Nat0.Fast.sub.saturating m (10 ^ F.width.significand.trailing)%nat_fast))
      | false => convert.from.bits (assemble s 0%nat0_fast m)
      end
  end.

End from. (* IEEE754.Laws.convert.from *)

End convert. (* IEEE754.Laws.convert *)

(* IEEE754.Laws.classify *)
(* [T -> Classification] *)
Definition classify := fun (x : T) .
  match convert.into.representation x with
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

Module test. (* IEEE754.Laws.test *)

(* IEEE754.Laws.test.zero *)
(* [T -> Bool] *)
Definition zero := fun (x : T) .
  match classify x with
  | Classification.PositiveZero => true
  | Classification.NegativeZero => true
  | _                           => false
  end.

(* IEEE754.Laws.test.subnormal *)
(* [T -> Bool] *)
Definition subnormal := fun (x : T) .
  match classify x with
  | Classification.PositiveSubnormal => true
  | Classification.NegativeSubnormal => true
  | _                                => false
  end.

(* IEEE754.Laws.test.normal *)
(* [T -> Bool] *)
Definition normal := fun (x : T) .
  match classify x with
  | Classification.PositiveNormal => true
  | Classification.NegativeNormal => true
  | _                             => false
  end.

(* Zero, subnormal or normal. *)
(* IEEE754.Laws.test.finite *)
(* [T -> Bool] *)
Definition finite := fun (x : T) .
  match classify x with
  | Classification.PositiveZero      => true
  | Classification.NegativeZero      => true
  | Classification.PositiveSubnormal => true
  | Classification.NegativeSubnormal => true
  | Classification.PositiveNormal    => true
  | Classification.NegativeNormal    => true
  | _                                => false
  end.

(* IEEE754.Laws.test.infinite *)
(* [T -> Bool] *)
Definition infinite := fun (x : T) .
  match classify x with
  | Classification.PositiveInfinity => true
  | Classification.NegativeInfinity => true
  | _                               => false
  end.

(* IEEE754.Laws.test.nan *)
(* [T -> Bool] *)
Definition nan := fun (x : T) .
  match classify x with
  | Classification.SignalingNaN => true
  | Classification.QuietNaN     => true
  | _                           => false
  end.

Module nan. (* IEEE754.Laws.test.nan *)

(* IEEE754.Laws.test.nan.signaling *)
(* [T -> Bool] *)
Definition signaling := fun (x : T) .
  match classify x with
  | Classification.SignalingNaN => true
  | _                           => false
  end.

(* IEEE754.Laws.test.nan.quiet *)
(* [T -> Bool] *)
Definition quiet := fun (x : T) .
  match classify x with
  | Classification.QuietNaN => true
  | _                       => false
  end.

End nan. (* IEEE754.Laws.test.nan *)

Module sign. (* IEEE754.Laws.test.sign *)

(* The sign bit is 1, a NaN's included, as IEEE 754's isSignMinus reads it. *)
(* IEEE754.Laws.test.sign.minus *)
(* [T -> Bool] *)
Definition minus := fun (x : T) .
  match convert.into.representation x with
  | Representation.Zero s         => Bit.convert.into.bool s
  | Representation.Infinity s     => Bit.convert.into.bool s
  | Representation.NaN s _ _      => Bit.convert.into.bool s
  | Representation.Finite s _ _ _ => Bit.convert.into.bool s
  end.

End sign. (* IEEE754.Laws.test.sign *)

End test. (* IEEE754.Laws.test *)

Module zero. (* IEEE754.Laws.zero *)

(* IEEE754.Laws.zero.positive *)
(* [T] *)
Definition positive := convert.from.representation (Representation.Zero 0%bit).

(* IEEE754.Laws.zero.negative *)
(* [T] *)
Definition negative := convert.from.representation (Representation.Zero 1%bit).

End zero. (* IEEE754.Laws.zero *)

Module infinity. (* IEEE754.Laws.infinity *)

(* IEEE754.Laws.infinity.positive *)
(* [T] *)
Definition positive := convert.from.representation (Representation.Infinity 0%bit).

(* IEEE754.Laws.infinity.negative *)
(* [T] *)
Definition negative := convert.from.representation (Representation.Infinity 1%bit).

End infinity. (* IEEE754.Laws.infinity *)

Module nan. (* IEEE754.Laws.nan *)

(* The quiet NaN of sign 0 whose payload is its leading bit alone, [2^(t - 1)]. *)
(* IEEE754.Laws.nan.quiet *)
(* [T] *)
Definition quiet :=
  convert.from.bits
    (assemble 0%bit (F.bias :: 1)%nat_fast
      (Nat0.Fast.halve (10 ^ F.width.significand.trailing)%nat_fast)).

End nan. (* IEEE754.Laws.nan *)

Module compare. (* IEEE754.Laws.compare *)

(* IEEE 754's [totalOrder], the standard's own term, spelled as it spells it.
 * It reads the bits as sign and magnitude: every negative value comes before
 * every positive one, and within one sign the biased exponent decides, then
 * the trailing significand, in reverse for the negative values. So -0 comes
 * before +0, and a NaN lies beyond the infinity of its sign, where the
 * numeric order places neither.
 *)
(* IEEE754.Laws.compare.totalOrder *)
(* [T -> T -> Comparison] *)
Definition totalOrder := fun (x : T) (y : T) .
  let a := convert.into.bits x in
  let b := convert.into.bits y in
  match field.sign a, field.sign b with
  | Bit.Zero, Bit.Zero =>
      Product.compare Nat0.Fast.compare Nat0.Fast.compare
        (Product.introduction (field.exponent a) (field.significand.trailing a))
        (Product.introduction (field.exponent b) (field.significand.trailing b))
  | Bit.One, Bit.One =>
      Product.compare Nat0.Fast.compare Nat0.Fast.compare
        (Product.introduction (field.exponent b) (field.significand.trailing b))
        (Product.introduction (field.exponent a) (field.significand.trailing a))
  | Bit.Zero, Bit.One => Comparison.Greater
  | Bit.One, Bit.Zero => Comparison.Less
  end.

(* IEEE 754's comparison of values: [None], unordered, when either is a NaN,
 * [Equal] for two zeros of any signs, and otherwise [totalOrder], which is
 * the numeric order on numbers that are not both zero.
 *)
(* IEEE754.Laws.compare.numeric *)
(* [T -> T -> Option Comparison] *)
Definition numeric := fun (x : T) (y : T) .
  match (test.nan x || test.nan y)%bool with
  | true  => None
  | false =>
      match (test.zero x && test.zero y)%bool with
      | true  => Some Comparison.Equal
      | false => Some (compare.totalOrder x y)
      end
  end.

End compare. (* IEEE754.Laws.compare *)

(* The relations of IEEE 754's [totalOrder], the standard's own term, spelled
 * as it spells it.
 *)
Module totalOrder. (* IEEE754.Laws.totalOrder *)

(* IEEE754.Laws.totalOrder.LessThan *)
(* [T -> T -> Prop] *)
Definition LessThan := fun (x : T) (y : T) . compare.totalOrder x y = Comparison.Less.

End totalOrder. (* IEEE754.Laws.totalOrder *)

(* The two modes round to nearest and differ only at a tie, a value
 * exactly halfway between two neighbours: ties.away rounds half away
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
Module round. (* IEEE754.Laws.round *)

(* The exponent of the leading bit of [a / d * 2^e]: [a / d] lies between
 * [2^(c - 1)] and [2^(c + 1)] for [c] the difference of the lengths, and one
 * comparison tells which side of [2^c] it is on.
 *)
(* IEEE754.Laws.round.exponent *)
(* [Nat.Fast -> Nat.Fast -> Bin.Signed -> Bin.Signed] *)
Local Definition exponent := fun (a : Nat.Fast) (d : Nat.Fast) (e : Bin.Signed) .
  match Nat0.Fast.less_than (10 ^ Nat.Fast.length d * a)%nat_fast (10 ^ Nat.Fast.length a * d)%nat_fast with
  | true  => (Nat.Fast.length a - Nat.Fast.length d + e - 1)%b
  | false => (Nat.Fast.length a - Nat.Fast.length d + e)%b
  end.

(* The exponent of the least significant bit the result keeps, its quantum:
 * [p] bits from the leading one, and never below the least exponent.
 *)
(* IEEE754.Laws.round.quantum *)
(* [Nat.Fast -> Nat.Fast -> Bin.Signed -> Bin.Signed] *)
Local Definition quantum := fun (a : Nat.Fast) (d : Nat.Fast) (e : Bin.Signed) .
  Bin.Signed.max
    (round.exponent a d e - F.width.significand.trailing)%b
    (F.exponent.minimum - F.width.significand.trailing)%b.

(* [x / y] rounded to the nearest integer; at a tie it goes up when [up] says
 * so of the integer below.
 *)
(* IEEE754.Laws.round.division *)
(* [(Nat0.Fast -> Bool) -> Nat.Fast -> Nat.Fast -> Nat0.Fast] *)
Local Definition division := fun (up : Nat0.Fast -> Bool) (x : Nat.Fast) (y : Nat.Fast) .
  match Nat0.Fast.compare (x %. y + x %. y)%nat0_fast y with
  | Comparison.Less    => (x /. y)%nat0_fast
  | Comparison.Equal   =>
      match up (x /. y)%nat0_fast with
      | true  => (++ (x /. y))%nat0_fast
      | false => (x /. y)%nat0_fast
      end
  | Comparison.Greater => (++ (x /. y))%nat0_fast
  end.

(* [a / d * 2^t] rounded to the nearest integer, the power of two in the
 * numerator or the denominator.
 *)
(* IEEE754.Laws.round.quotient *)
(* [(Nat0.Fast -> Bool) -> Nat.Fast -> Nat.Fast -> Bin.Signed -> Nat0.Fast] *)
Local Definition quotient :=
  fun (up : Nat0.Fast -> Bool) (a : Nat.Fast) (d : Nat.Fast) (t : Bin.Signed) .
  round.division up (scale t * a)%nat_fast (scale (Bin.Signed.negate t) * d)%nat_fast.

(* The representation of [m * 2^k] with the sign [s], for [m] at most [2^p]:
 * zero, [2^p] carried to the next exponent, the infinity of that sign past
 * the largest exponent, or the finite value.
 *)
(* IEEE754.Laws.round.representation *)
(* [Bit -> Nat0.Fast -> Bin.Signed -> Representation] *)
Local Definition representation := fun (s : Bit) (m : Nat0.Fast) (k : Bin.Signed) .
  let significand :=
    match Nat0.Fast.less_than m (10 ^ F.precision)%nat_fast with
    | true  => m
    | false => Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast
    end
  in
  let exponent :=
    match Nat0.Fast.less_than m (10 ^ F.precision)%nat_fast with
    | true  => k
    | false => (k + 1)%b
    end
  in
  match significand with
  | Nat0.Fast.Zero       => Representation.Zero s
  | Nat0.Fast.Positive _ =>
      match
        Bin.Signed.less_than_or_equal_to
          exponent (F.exponent.maximum - F.width.significand.trailing)%b
      with
      | true  =>
          Option.unwrap.or (Representation.Infinity s)
            (Assert.guard
              (Representation.test.bounds.normal significand exponent
                || Representation.test.bounds.subnormal significand exponent)%bool
              (Representation.Finite s significand exponent))
      | false => Representation.Infinity s
      end
  end.

(* The value [a / d * 2^e], rounded at its quantum. *)
(* IEEE754.Laws.round.nearest *)
(* [(Nat0.Fast -> Bool) -> Bit -> Nat0.Fast -> Nat.Fast -> Bin.Signed -> Representation] *)
Local Definition nearest :=
  fun (up : Nat0.Fast -> Bool) (s : Bit) (n : Nat0.Fast) (d : Nat.Fast) (e : Bin.Signed) .
  match n with
  | Nat0.Fast.Zero       => Representation.Zero 0%bit
  | Nat0.Fast.Positive a =>
      round.representation s
        (round.quotient up a d (e - round.quantum a d e)%b) (round.quantum a d e)
  end.

Module ties. (* IEEE754.Laws.round.ties *)

(* A tie goes up exactly when the integer below is odd. *)
(* IEEE754.Laws.round.ties.even *)
(* [Bit -> Nat0.Fast -> Nat.Fast -> Bin.Signed -> T] *)
Definition even := fun (s : Bit) (n : Nat0.Fast) (d : Nat.Fast) (e : Bin.Signed) .
  convert.from.representation
    (round.nearest
      (fun (q : Nat0.Fast) .
        match q with
        | Nat0.Fast.Zero                             => false
        | Nat0.Fast.Positive Nat.Fast.Unity          => true
        | Nat0.Fast.Positive (Nat.Fast.AppendZero _) => false
        | Nat0.Fast.Positive (Nat.Fast.AppendOne _)  => true
        end)
      s n d e).

(* A tie always goes up, away from zero. *)
(* IEEE754.Laws.round.ties.away *)
(* [Bit -> Nat0.Fast -> Nat.Fast -> Bin.Signed -> T] *)
Definition away := fun (s : Bit) (n : Nat0.Fast) (d : Nat.Fast) (e : Bin.Signed) .
  convert.from.representation (round.nearest (fun (_ : Nat0.Fast) . true) s n d e).

End ties. (* IEEE754.Laws.round.ties *)

End round. (* IEEE754.Laws.round *)

(* IEEE754.Laws.round *)
(* [Rounding -> Bit -> Nat0.Fast -> Nat.Fast -> Bin.Signed -> T] *)
Definition round := fun (m : Rounding) .
  match m with
  | Rounding.TiesToEven => round.ties.even
  | Rounding.TiesToAway => round.ties.away
  end.

(* The sign bit flipped, a NaN's included. *)
(* IEEE754.Laws.negate *)
(* [T -> T] *)
Definition negate := fun (x : T) .
  convert.from.representation
    (match convert.into.representation x with
      | Representation.Zero s         => Representation.Zero (~. s)%bit
      | Representation.Infinity s     => Representation.Infinity (~. s)%bit
      | Representation.NaN s n a      => Representation.NaN (~. s)%bit n a
      | Representation.Finite s n e a => Representation.Finite (~. s)%bit n e a
      end).

(* The sign bit cleared, a NaN's included. *)
(* IEEE754.Laws.abs *)
(* [T -> T] *)
Definition abs := fun (x : T) .
  convert.from.representation
    (match convert.into.representation x with
      | Representation.Zero _         => Representation.Zero 0%bit
      | Representation.Infinity _     => Representation.Infinity 0%bit
      | Representation.NaN _ n a      => Representation.NaN 0%bit n a
      | Representation.Finite _ n e a => Representation.Finite 0%bit n e a
      end).

Module add. (* IEEE754.Laws.add *)

(* The sum of [(-1)^sx * mx * 2^ex] and [(-1)^sy * my * 2^ey], both read at
 * the lower exponent, rounded once; equal magnitudes of opposite signs give
 * [+0].
 *)
(* IEEE754.Laws.add.finite *)
(* [Rounding -> Bit -> Nat0.Fast -> Bin.Signed -> Bit -> Nat0.Fast -> Bin.Signed -> T] *)
Local Definition finite :=
  fun (m : Rounding) (sx : Bit) (mx : Nat0.Fast) (ex : Bin.Signed) (sy : Bit) (my : Nat0.Fast)
    (ey : Bin.Signed) .
  let e  := Bin.Signed.min ex ey in
  let ax := (Nat0.Fast.Positive (scale (ex - e)%b) * mx)%nat0_fast in
  let ay := (Nat0.Fast.Positive (scale (ey - e)%b) * my)%nat0_fast in
  match Bit.equal_to sx sy with
  | true  => round m sx (ax + ay)%nat0_fast Nat.Fast.Unity e
  | false =>
      match Nat0.Fast.compare ax ay with
      | Comparison.Less    => round m sy (Nat0.Fast.sub.saturating ay ax) Nat.Fast.Unity e
      | Comparison.Equal   => round m sx (Nat0.Fast.sub.saturating ax ay) Nat.Fast.Unity e
      | Comparison.Greater => round m sx (Nat0.Fast.sub.saturating ax ay) Nat.Fast.Unity e
      end
  end.

End add. (* IEEE754.Laws.add *)

(* A NaN operand or infinities of opposite signs give [nan.quiet], an
 * infinity otherwise wins, two zeros give [-0] only when both are [-0], and a
 * zero leaves the other operand's value.
 *)
(* IEEE754.Laws.add *)
(* [Rounding -> T -> T -> T] *)
Definition add := fun (m : Rounding) (x : T) (y : T) .
  match convert.into.representation x, convert.into.representation y with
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
      convert.from.representation (Representation.Zero (sx &. sy)%bit)
  | Representation.Zero _, Representation.Finite sy my ey _ => round m sy my Nat.Fast.Unity ey
  | Representation.Finite sx mx ex _, Representation.Zero _ => round m sx mx Nat.Fast.Unity ex
  | Representation.Finite sx mx ex _, Representation.Finite sy my ey _ =>
      add.finite m sx mx ex sy my ey
  end.

(* IEEE754.Laws.sub *)
(* [Rounding -> T -> T -> T] *)
Definition sub := fun (m : Rounding) (x : T) (y : T) . add m x (negate y).

(* A NaN operand, zero by infinity and infinity by zero give [nan.quiet];
 * otherwise the sign is the xor of the signs, and an infinity or a zero
 * operand gives an infinity or a zero.
 *)
(* IEEE754.Laws.mul *)
(* [Rounding -> T -> T -> T] *)
Definition mul := fun (m : Rounding) (x : T) (y : T) .
  match convert.into.representation x, convert.into.representation y with
  | Representation.NaN _ _ _, _ => nan.quiet
  | _, Representation.NaN _ _ _ => nan.quiet
  | Representation.Infinity _, Representation.Zero _ => nan.quiet
  | Representation.Zero _, Representation.Infinity _ => nan.quiet
  | Representation.Infinity sx, Representation.Infinity sy =>
      convert.from.representation (Representation.Infinity (sx ^. sy)%bit)
  | Representation.Infinity sx, Representation.Finite sy _ _ _ =>
      convert.from.representation (Representation.Infinity (sx ^. sy)%bit)
  | Representation.Finite sx _ _ _, Representation.Infinity sy =>
      convert.from.representation (Representation.Infinity (sx ^. sy)%bit)
  | Representation.Zero sx, Representation.Zero sy =>
      convert.from.representation (Representation.Zero (sx ^. sy)%bit)
  | Representation.Zero sx, Representation.Finite sy _ _ _ =>
      convert.from.representation (Representation.Zero (sx ^. sy)%bit)
  | Representation.Finite sx _ _ _, Representation.Zero sy =>
      convert.from.representation (Representation.Zero (sx ^. sy)%bit)
  | Representation.Finite sx mx ex _, Representation.Finite sy my ey _ =>
      round m (sx ^. sy)%bit (mx * my)%nat0_fast Nat.Fast.Unity (ex + ey)%b
  end.

(* A NaN operand, two zeros and two infinities give [nan.quiet]; otherwise
 * the sign is the xor of the signs, an infinity or a zero divisor gives an
 * infinity, and a zero or an infinite divisor a zero. A finite significand is
 * never zero, so the branch for one reads it as a zero divisor.
 *)
(* IEEE754.Laws.div *)
(* [Rounding -> T -> T -> T] *)
Definition div := fun (m : Rounding) (x : T) (y : T) .
  match convert.into.representation x, convert.into.representation y with
  | Representation.NaN _ _ _, _ => nan.quiet
  | _, Representation.NaN _ _ _ => nan.quiet
  | Representation.Infinity _, Representation.Infinity _ => nan.quiet
  | Representation.Zero _, Representation.Zero _ => nan.quiet
  | Representation.Infinity sx, Representation.Zero sy =>
      convert.from.representation (Representation.Infinity (sx ^. sy)%bit)
  | Representation.Infinity sx, Representation.Finite sy _ _ _ =>
      convert.from.representation (Representation.Infinity (sx ^. sy)%bit)
  | Representation.Finite sx _ _ _, Representation.Zero sy =>
      convert.from.representation (Representation.Infinity (sx ^. sy)%bit)
  | Representation.Zero sx, Representation.Infinity sy =>
      convert.from.representation (Representation.Zero (sx ^. sy)%bit)
  | Representation.Finite sx _ _ _, Representation.Infinity sy =>
      convert.from.representation (Representation.Zero (sx ^. sy)%bit)
  | Representation.Zero sx, Representation.Finite sy _ _ _ =>
      convert.from.representation (Representation.Zero (sx ^. sy)%bit)
  | Representation.Finite sx mx ex _, Representation.Finite sy my ey _ =>
      match my with
      | Nat0.Fast.Zero       =>
          convert.from.representation (Representation.Infinity (sx ^. sy)%bit)
      | Nat0.Fast.Positive b => round m (sx ^. sy)%bit mx b (ex - ey)%b
      end
  end.

Module root. (* IEEE754.Laws.root *)

(* A NaN, [-inf] and a negative nonzero value give [nan.quiet], and a zero
 * or [+inf] is its own root. A positive value is [n * 4^k] for
 * [k = -(bias + t)], one below the least exponent, and its root is [q * 2^k]
 * for the root [q] of [n] when no remainder is left, and lies strictly
 * between [q * 2^k] and [(q + 1) * 2^k] otherwise, where [(q + 1/2) * 2^k]
 * stands for it; a finite significand is never zero, so its branch gives [x].
 *)
(* IEEE754.Laws.root.square *)
(* [Rounding -> T -> T] *)
Definition square := fun (m : Rounding) (x : T) .
  match convert.into.representation x with
  | Representation.Zero _              => x
  | Representation.Infinity Bit.Zero   => x
  | Representation.Infinity Bit.One    => nan.quiet
  | Representation.NaN _ _ _           => nan.quiet
  | Representation.Finite Bit.One _ _ _ => nan.quiet
  | Representation.Finite Bit.Zero mx ex _ =>
      let k := Bin.Signed.Negative (F.bias + F.width.significand.trailing)%nat_fast in
      match mx with
      | Nat0.Fast.Zero       => x
      | Nat0.Fast.Positive b =>
          match Nat0.Fast.root.square.nat.fast (scale (ex - k - k)%b * b)%nat_fast with
          | Product.introduction q Nat0.Fast.Zero => round m 0%bit q Nat.Fast.Unity k
          | Product.introduction q (Nat0.Fast.Positive _) =>
              round m 0%bit (Nat0.Fast.Positive 10%nat_fast * q + 1)%nat0_fast 10%nat_fast k
          end
      end
  end.

End root. (* IEEE754.Laws.root *)

Module precision. (* IEEE754.Laws.precision *)

(* IEEE754.Laws.precision.doubling *)
Local Lemma doubling
  : (10 ^ F.precision = (10 ^ F.width.significand.trailing) :: 0)%nat_fast.
Proof.
  leibniz F.precision.specification in |- *.
  (* Stated for every [t], so that no step computes with the width itself. *)
  lemma general : forall (t : Nat.Fast), (10 ^ (++ t) = (10 ^ t) :: 0)%nat_fast.
  {
    intro t.
    lemma facto
      : Nat.Fast.convert.into.nat (10 ^ (++ t))%nat_fast
        = Nat.Fast.convert.into.nat ((10 ^ t) :: 0)%nat_fast.
    {
      lemma appended
        : Nat.Fast.convert.into.nat ((10 ^ t) :: 0)%nat_fast
          = (Nat.Fast.convert.into.nat (10 ^ t)%nat_fast
            + Nat.Fast.convert.into.nat (10 ^ t)%nat_fast)%n.
      {
        quod idem est.
      }
      leibniz
        &appended,
        (Nat.Fast.conversion.exponentiation 10%nat_fast (++ &t)%nat_fast),
        (Nat.Fast.conversion.exponentiation 10%nat_fast &t),
        (Nat.Fast.conversion.incrementation &t)
        in |- *.
      quod idem est.
    }
    ipso (Nat.Fast.conversion.injectivity &facto).
  }
  ipso (&general F.width.significand.trailing).
Qed.

End precision. (* IEEE754.Laws.precision *)

Module assembly. (* IEEE754.Laws.assembly *)

(* Below [2^w] and [2^t] the fields are read back as they were written. *)
(* IEEE754.Laws.assembly.retraction *)
Local Lemma retraction
  : forall (s : Bit) (exponent : Nat0.Fast) (trailing : Nat0.Fast),
      (exponent < (10 ^ F.width.exponent)%nat_fast)%nat0_fast
      -> (trailing < (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
      -> field.sign (assemble s exponent trailing) = s
        /\ field.exponent (assemble s exponent trailing) = exponent
        /\ field.significand.trailing (assemble s exponent trailing) = trailing.
Proof.
  lemma addition_order_strict_monotonicity
    : forall (a : Nat0.Fast) (b : Nat0.Fast) (c : Nat0.Fast) (d : Nat0.Fast),
        (a <= c -> b < d -> a + b < c + d)%nat0_fast.
  {
    intros a b c d h k.
    mutatis mutandis in &h, &k |- *.
    let proof right
      := Nat0.addition.order.strict.monotonicity
          (Nat0.Fast.convert.into.nat0 &a) (Nat0.Fast.convert.into.nat0 &b)
          (Nat0.Fast.convert.into.nat0 &d) &k.
    let proof left
      := Nat0.addition.order.monotonicity
          (Nat0.Fast.convert.into.nat0 &d) (Nat0.Fast.convert.into.nat0 &a)
          (Nat0.Fast.convert.into.nat0 &c) &h.
    leibniz
      (Nat0.addition.commutativity
        (Nat0.Fast.convert.into.nat0 &d) (Nat0.Fast.convert.into.nat0 &a)),
      (Nat0.addition.commutativity
        (Nat0.Fast.convert.into.nat0 &d) (Nat0.Fast.convert.into.nat0 &c))
      in &left.
    ipso (Closure.Reflexive.right.absorption &right &left).
  }
  lemma division_uniqueness
    : forall (n : Nat0.Fast) (d : Nat.Fast) (m : Nat0.Fast) (r : Nat0.Fast),
        ((m * (Nat0.Fast.Positive d)) + r = n /\ r < (Nat0.Fast.Positive d)
        -> (n /. d) = m /\ (n %. d) = r)%nat0_fast.
  {
    intros n d m r h.
    match &h with | e l end.
    mutatis mutandis in &e, &l.
    match
      (Nat0.division.uniqueness
        (Nat0.Fast.convert.into.nat0 &n) (Nat.Fast.convert.into.nat &d)
        (Nat0.Fast.convert.into.nat0 &m) (Nat0.Fast.convert.into.nat0 &r) (conjoin &e, &l))
      with | q s end.
    divide et impera.
    - mutatis mutandis in |- *.
      ipso &q.
    - mutatis mutandis in |- *.
      ipso &s.
  }
  lemma modulo_identity
    : forall (n : Nat0.Fast) (d : Nat.Fast), (n < Nat0.Fast.Positive d -> n %. d = n)%nat0_fast.
  {
    intros n d h.
    mutatis mutandis in &h |- *.
    let proof facto := Nat0.modulo.identity
      (Nat0.Fast.convert.into.nat0 &n) (Nat.Fast.convert.into.nat &d) &h.
    ipso facto.
  }
  lemma order_positional_boundedness
    : forall (k : Nat0.Fast) (q : Nat0.Fast) (b : Nat0.Fast) (r : Nat0.Fast),
        (q < b -> r < k -> k * q + r < k * b)%nat0_fast.
  {
    intros k q b r h l.
    mutatis mutandis in &h, &l |- *.
    let proof facto := Nat0.order.positional.boundedness
      (Nat0.Fast.convert.into.nat0 &k) (Nat0.Fast.convert.into.nat0 &q)
      (Nat0.Fast.convert.into.nat0 &b) (Nat0.Fast.convert.into.nat0 &r) &h &l.
    ipso facto.
  }
  lemma nat_fast_addition_doubling : forall (b : Nat.Fast), (b + b = b :: 0)%nat_fast.
  {
    intro b.
    mutatis mutandis in |- *.
    quod idem est.
  }
  intros s exponent trailing h k.
  lemma twice
    : (Nat0.Fast.Positive (10 ^ F.width.exponent)%nat_fast
      < Nat0.Fast.Positive (10 * 10 ^ F.width.exponent)%nat_fast)%nat0_fast.
  {
    simpl Nat0.Fast.LessThan in |- *.
    exists (10 ^ F.width.exponent)%nat_fast.
    simpl in |- *.
    leibniz (&nat_fast_addition_doubling (10 ^ F.width.exponent)%nat_fast) in |- *.
    quod idem est.
  }
  lemma high
    : (Bit.convert.into.nat0.fast &s * (10 ^ F.width.exponent)%nat_fast + &exponent
      < Nat0.Fast.Positive (10 * 10 ^ F.width.exponent)%nat_fast)%nat0_fast.
  {
    match &s with | | end.
    - simpl in |- *.
      ipso (Nat0.Fast.order.strict.transitivity &h &twice).
    - simpl in |- *.
      let proof sum :=
        &addition_order_strict_monotonicity
          (Nat0.Fast.Positive (10 ^ F.width.exponent)%nat_fast) &exponent
          (Nat0.Fast.Positive (10 ^ F.width.exponent)%nat_fast)
          (Nat0.Fast.Positive (10 ^ F.width.exponent)%nat_fast)
          (disjoin (refl (Nat0.Fast.Positive (10 ^ F.width.exponent)%nat_fast)), _) &h.
      simpl in &sum.
      leibniz (&nat_fast_addition_doubling (10 ^ F.width.exponent)%nat_fast) in &sum.
      ipso &sum.
  }
  lemma below
    : ((Bit.convert.into.nat0.fast &s * (10 ^ F.width.exponent)%nat_fast + &exponent)
        * (10 ^ F.width.significand.trailing)%nat_fast
      + &trailing
      < F.modulus)%nat0_fast.
  {
    leibniz F.modulus.specification in |- *.
    leibniz
      (Nat.Fast.multiplication.commutativity
        (10 * 10 ^ F.width.exponent)%nat_fast (10 ^ F.width.significand.trailing)%nat_fast),
      (Nat0.Fast.multiplication.commutativity
        (Bit.convert.into.nat0.fast &s * (10 ^ F.width.exponent)%nat_fast + &exponent)%nat0_fast
        (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast))
      in |- *.
    ipso
      (&order_positional_boundedness
        (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
        (Bit.convert.into.nat0.fast &s * (10 ^ F.width.exponent)%nat_fast + &exponent)%nat0_fast
        (Nat0.Fast.Positive (10 * 10 ^ F.width.exponent)%nat_fast)
        &trailing &high &k).
  }
  let proof r :=
    F.conversion.reduction
      ((Bit.convert.into.nat0.fast &s * (10 ^ F.width.exponent)%nat_fast + &exponent)
          * (10 ^ F.width.significand.trailing)%nat_fast
        + &trailing)%nat0_fast.
  leibniz
    (&modulo_identity
      ((Bit.convert.into.nat0.fast &s * (10 ^ F.width.exponent)%nat_fast + &exponent)
          * (10 ^ F.width.significand.trailing)%nat_fast
        + &trailing)%nat0_fast
      F.modulus &below)
    in &r.
  simpl field.sign, field.exponent, field.significand.trailing, assemble in |- *.
  leibniz &r in |- *.
  match
    (&division_uniqueness
      ((Bit.convert.into.nat0.fast &s * (10 ^ F.width.exponent)%nat_fast + &exponent)
          * (10 ^ F.width.significand.trailing)%nat_fast
        + &trailing)%nat0_fast
      (10 ^ F.width.significand.trailing)%nat_fast
      (Bit.convert.into.nat0.fast &s * (10 ^ F.width.exponent)%nat_fast + &exponent)%nat0_fast
      &trailing
      (conjoin (refl _), &k))
    with | quotient remainder end.
  leibniz &quotient, &remainder in |- *.
  match
    (&division_uniqueness
      (Bit.convert.into.nat0.fast &s * (10 ^ F.width.exponent)%nat_fast + &exponent)%nat0_fast
      (10 ^ F.width.exponent)%nat_fast
      (Bit.convert.into.nat0.fast &s)
      &exponent
      (conjoin (refl _), &h))
    with | high_quotient high_remainder end.
  leibniz &high_quotient, &high_remainder in |- *.
  match &s with | | end.
  - simpl in |- *.
    ipso (conjoin (refl 0%bit), (conjoin (refl &exponent), (refl &trailing))).
  - simpl in |- *.
    ipso (conjoin (refl 1%bit), (conjoin (refl &exponent), (refl &trailing))).
Qed.

(* The bits are below [2 * 2^w * 2^t], so what lies above the exponent field
 * is 0 or 1, the sign bit.
 *)
(* IEEE754.Laws.assembly.section *)
Local Lemma section
  : forall (x : F.Bits),
      assemble (field.sign x) (field.exponent x) (field.significand.trailing x) = x.
Proof.
  lemma division_characterization
    : forall (m : Nat0.Fast) (n : Nat0.Fast) (d : Nat.Fast),
        (m * (Nat0.Fast.Positive d) <= n <-> m <= n /. d)%nat0_fast.
  {
    intros m n d.
    divide et impera.
    - intro h.
      mutatis mutandis in &h |- *.
      let proof facto := modus aequans
        (Nat0.division.characterization
          (Nat0.Fast.convert.into.nat0 &m) (Nat0.Fast.convert.into.nat0 &n)
          (Nat.Fast.convert.into.nat &d)),
        &h.
      ipso facto.
    - intro h.
      mutatis mutandis in &h |- *.
      let proof facto := modus aequans
        (Nat0.division.characterization
          (Nat0.Fast.convert.into.nat0 &m) (Nat0.Fast.convert.into.nat0 &n)
          (Nat.Fast.convert.into.nat &d)),
        &h.
      ipso facto.
  }
  lemma division_specification
    : forall (n : Nat0.Fast) (d : Nat.Fast),
        (((n /. d) * (Nat0.Fast.Positive d)) + (n %. d) = n
        /\ (n %. d) < Nat0.Fast.Positive d)%nat0_fast.
  {
    intros n d.
    match
      (Nat0.division.specification (Nat0.Fast.convert.into.nat0 &n) (Nat.Fast.convert.into.nat &d))
      with | e l end.
    divide et impera.
    - mutatis mutandis in |- *.
      ipso &e.
    - mutatis mutandis in |- *.
      ipso &l.
  }
  lemma order_discreteness
    : forall (n : Nat0.Fast),
        (n < (Nat0.Fast.Positive Nat.Fast.Unity))%nat0_fast -> n = Nat0.Fast.Zero.
  {
    intros n h.
    mutatis mutandis in &h |- *.
    let proof below
      := modus aequans
          (Nat0.order.discreteness (Nat0.Fast.convert.into.nat0 &n) Nat0.Zero), &h.
    match &below with | same | less end.
    - ipso &same.
    - match &less with | k e end.
      match (Nat0.addition.conicality _ _ &e) with | _ f end.
      ex &f quodlibet.
  }
  lemma order_strict_irreflexivity : forall (n : Nat0.Fast), ~ (n < n)%nat0_fast.
  {
    intro n.
    mutatis mutandis in |- *.
    ipso (Nat0.order.strict.irreflexivity (Nat0.Fast.convert.into.nat0 &n)).
  }
  lemma order_succession
    : forall (m : Nat0.Fast) (n : Nat0.Fast),
        (m < n -> m + (Nat0.Fast.Positive Nat.Fast.Unity) <= n)%nat0_fast.
  {
    intros m n h.
    mutatis mutandis in &h |- *.
    let proof facto := Nat0.order.succession
      (Nat0.Fast.convert.into.nat0 &m) (Nat0.Fast.convert.into.nat0 &n) &h.
    ipso facto.
  }
  intro x.
  let proof bound := F.conversion.boundedness &x.
  leibniz F.modulus.specification in &bound.
  lemma narrow
    : ~ (Nat0.Fast.Positive 10%nat_fast
        <= (F.convert.into.nat0.fast &x /. (10 ^ F.width.significand.trailing)%nat_fast)
          /. (10 ^ F.width.exponent)%nat_fast)%nat0_fast.
  {
    simpl (~ _) in |- *.
    intro h.
    let proof q :=
      modus aequans
        (&division_characterization
          (Nat0.Fast.Positive 10%nat_fast)
          (F.convert.into.nat0.fast &x /. (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
          (10 ^ F.width.exponent)%nat_fast),
        &h.
    let proof n :=
      modus aequans
        (&division_characterization
          (Nat0.Fast.Positive 10%nat_fast * (10 ^ F.width.exponent)%nat_fast)%nat0_fast
          (F.convert.into.nat0.fast &x)
          (10 ^ F.width.significand.trailing)%nat_fast),
        &q.
    ex (&order_strict_irreflexivity
          (Nat0.Fast.Positive
            (10 * 10 ^ F.width.exponent * 10 ^ F.width.significand.trailing)%nat_fast)
          (Closure.Reflexive.left.absorption &n &bound))
      quodlibet.
  }
  lemma cases
    : ((F.convert.into.nat0.fast &x /. (10 ^ F.width.significand.trailing)%nat_fast)
          /. (10 ^ F.width.exponent)%nat_fast = 0
      \/ (F.convert.into.nat0.fast &x /. (10 ^ F.width.significand.trailing)%nat_fast)
          /. (10 ^ F.width.exponent)%nat_fast = Nat0.Fast.Positive Nat.Fast.Unity)%nat0_fast.
  {
    match
      (Ordered.order.strict.trichotomy
        ((F.convert.into.nat0.fast &x /. (10 ^ F.width.significand.trailing)%nat_fast)
          /. (10 ^ F.width.exponent)%nat_fast)%nat0_fast
        (Nat0.Fast.Positive Nat.Fast.Unity))
      with | smaller | rest end.
    - ipso (disjoin (&order_discreteness _ &smaller), _).
    - match &rest with | same | greater end.
      + ipso (disjoin _, &same).
      + let proof g
          : (Nat0.Fast.Positive 10%nat_fast
            <= (F.convert.into.nat0.fast &x /. (10 ^ F.width.significand.trailing)%nat_fast)
              /. (10 ^ F.width.exponent)%nat_fast)%nat0_fast
          := &order_succession _ _ &greater.
        ex (&narrow &g) quodlibet.
  }
  simpl assemble, field.sign, field.exponent, field.significand.trailing in |- *.
  lemma bit
    : Bit.convert.into.nat0.fast
        match
          ((F.convert.into.nat0.fast &x /. (10 ^ F.width.significand.trailing)%nat_fast)
            /. (10 ^ F.width.exponent)%nat_fast)%nat0_fast
        with
        | Nat0.Fast.Zero       => 0%bit
        | Nat0.Fast.Positive _ => 1%bit
        end
      = ((F.convert.into.nat0.fast &x /. (10 ^ F.width.significand.trailing)%nat_fast)
        /. (10 ^ F.width.exponent)%nat_fast)%nat0_fast.
  {
    match &cases with | zero | one end.
    - leibniz &zero in |- *.
      quod idem est.
    - leibniz &one in |- *.
      quod idem est.
  }
  leibniz &bit in |- *.
  match
    (&division_specification
      (F.convert.into.nat0.fast &x /. (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
      (10 ^ F.width.exponent)%nat_fast)
    with | high _ end.
  leibniz &high in |- *.
  match
    (&division_specification
      (F.convert.into.nat0.fast &x) (10 ^ F.width.significand.trailing)%nat_fast)
    with | whole _ end.
  leibniz &whole in |- *.
  ipso (F.conversion.section &x).
Qed.

End assembly. (* IEEE754.Laws.assembly *)

(* The exponent [e] of a normal value and its biased exponent [e + t + bias]
 * meet the bounds at the same places.
 *)
Module biasing. (* IEEE754.Laws.biasing *)

(* IEEE754.Laws.biasing.minimum *)
Local Lemma minimum
  : forall (e : Bin.Signed),
      Bin.Signed.less_than_or_equal_to
        (F.exponent.minimum - F.width.significand.trailing)%b e
      = Bin.Signed.less_than_or_equal_to
          1%b (e + F.width.significand.trailing + F.bias)%b.
Proof.
  lemma signed_addition_inversion_subtraction
    : forall (x : Bin.Signed) (y : Bin.Signed), ((x - y) + y = x)%b.
  {
    intros x y.
    mutatis mutandis in |- *.
    let proof facto := Integer.addition.inversion.subtraction
      (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y).
    ipso facto.
  }
  lemma signed_comparison_right_translation
    : forall (x : Bin.Signed) (y : Bin.Signed) (z : Bin.Signed),
        Bin.Signed.compare (x + z)%b (y + z)%b = Bin.Signed.compare x y.
  {
    intros x y z.
    mutatis mutandis in |- *.
    let proof facto := Integer.comparison.right.translation
      (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y)
      (Bin.Signed.convert.into.integer &z).
    ipso facto.
  }
  intro e.
  simpl Ordered.less_than_or_equal_to in |- *.
  leibniz
    <- (&signed_comparison_right_translation
          (F.exponent.minimum - F.width.significand.trailing)%b &e
          F.width.significand.trailing),
    <- (&signed_comparison_right_translation
          (F.exponent.minimum - F.width.significand.trailing
            + F.width.significand.trailing)%b
          (&e + F.width.significand.trailing)%b
          F.bias),
    (&signed_addition_inversion_subtraction F.exponent.minimum F.width.significand.trailing),
    F.exponent.minimum.specification,
    F.exponent.maximum.specification,
    (&signed_addition_inversion_subtraction 1%b F.bias)
    in |- *.
  quod idem est.
Qed.

(* IEEE754.Laws.biasing.maximum *)
Local Lemma maximum
  : forall (e : Bin.Signed),
      Bin.Signed.less_than_or_equal_to
        e (F.exponent.maximum - F.width.significand.trailing)%b
      = Bin.Signed.less_than_or_equal_to
          (e + F.width.significand.trailing + F.bias)%b (F.bias :: 0)%nat_fast.
Proof.
  lemma signed_addition_inversion_subtraction
    : forall (x : Bin.Signed) (y : Bin.Signed), ((x - y) + y = x)%b.
  {
    intros x y.
    mutatis mutandis in |- *.
    let proof facto := Integer.addition.inversion.subtraction
      (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y).
    ipso facto.
  }
  lemma signed_comparison_right_translation
    : forall (x : Bin.Signed) (y : Bin.Signed) (z : Bin.Signed),
        Bin.Signed.compare (x + z)%b (y + z)%b = Bin.Signed.compare x y.
  {
    intros x y z.
    mutatis mutandis in |- *.
    let proof facto := Integer.comparison.right.translation
      (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y)
      (Bin.Signed.convert.into.integer &z).
    ipso facto.
  }
  lemma nat_fast_addition_doubling : forall (b : Nat.Fast), (b + b = b :: 0)%nat_fast.
  {
    intro b.
    mutatis mutandis in |- *.
    quod idem est.
  }
  intro e.
  lemma twice
    : (Bin.Signed.Positive F.bias + Bin.Signed.Positive F.bias)%b
      = Bin.Signed.Positive (F.bias :: 0)%nat_fast.
  {
    ipso (congru Bin.Signed.Positive, (&nat_fast_addition_doubling F.bias)).
  }
  simpl Ordered.less_than_or_equal_to in |- *.
  leibniz
    <- (&signed_comparison_right_translation
          &e (F.exponent.maximum - F.width.significand.trailing)%b
          F.width.significand.trailing),
    <- (&signed_comparison_right_translation
          (&e + F.width.significand.trailing)%b
          (F.exponent.maximum - F.width.significand.trailing
            + F.width.significand.trailing)%b
          F.bias),
    (&signed_addition_inversion_subtraction F.exponent.maximum F.width.significand.trailing),
    F.exponent.maximum.specification,
    &twice
    in |- *.
  quod idem est.
Qed.

End biasing. (* IEEE754.Laws.biasing *)

Module conversion. (* IEEE754.Laws.conversion *)

Module bits. (* IEEE754.Laws.conversion.bits *)

(* IEEE754.Laws.conversion.bits.retraction *)
Theorem retraction : forall (b : F.Bits), convert.into.bits (convert.from.bits b) = b.
Proof.
  intro b.
  quod idem est.
Qed.

(* IEEE754.Laws.conversion.bits.section *)
Theorem section : forall (x : T), convert.from.bits (convert.into.bits x) = x.
Proof.
  intro x.
  match &x with | introduction b end.
  quod idem est.
Qed.

End bits. (* IEEE754.Laws.conversion.bits *)

Module representation. (* IEEE754.Laws.conversion.representation *)

(* IEEE754.Laws.conversion.representation.reading *)
Local Lemma reading
  : forall (s : Bit) (exponent : Nat0.Fast) (trailing : Nat0.Fast),
      (exponent < (10 ^ F.width.exponent)%nat_fast)%nat0_fast
      -> (trailing < (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
      -> convert.into.representation (convert.from.bits (assemble s exponent trailing))
        = decode s exponent trailing.
Proof.
  intros s exponent trailing h k.
  match (assembly.retraction &s &exponent &trailing &h &k) with | sign rest end.
  match &rest with | biased low end.
  simpl convert.into.representation in |- *.
  leibniz
    (conversion.bits.retraction (assemble &s &exponent &trailing)), &sign, &biased, &low
    in |- *.
  quod idem est.
Qed.

(* IEEE754.Laws.conversion.representation.decoding *)
Local Lemma decoding
  : forall (s : Bit) (exponent : Nat0.Fast) (trailing : Nat0.Fast),
      (exponent < (10 ^ F.width.exponent)%nat_fast)%nat0_fast
      -> (trailing < (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
      -> convert.from.representation (decode s exponent trailing)
        = convert.from.bits (assemble s exponent trailing).
Proof.
  lemma signed_addition_inversion_subtraction
    : forall (x : Bin.Signed) (y : Bin.Signed), ((x - y) + y = x)%b.
  {
    intros x y.
    mutatis mutandis in |- *.
    let proof facto := Integer.addition.inversion.subtraction
      (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y).
    ipso facto.
  }
  lemma signed_order_discreteness
    : forall (x : Bin.Signed) (y : Bin.Signed),
        (x < y + (Bin.Signed.Positive Nat.Fast.Unity) <-> x <= y)%b.
  {
    intros x y.
    divide et impera.
    - intro h.
      mutatis mutandis in &h |- *.
      let proof facto := modus aequans
        (Integer.order.discreteness
          (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y)),
        &h.
      ipso facto.
    - intro h.
      mutatis mutandis in &h |- *.
      let proof facto := modus aequans
        (Integer.order.discreteness
          (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y)),
        &h.
      ipso facto.
  }
  lemma signed_order_incrementation_specification
    : forall (x : Bin.Signed) (y : Bin.Signed),
        (x < y <-> x + (Bin.Signed.Positive Nat.Fast.Unity) <= y)%b.
  {
    intros x y.
    divide et impera.
    - intro h.
      mutatis mutandis in &h |- *.
      let proof facto := modus aequans
        (Integer.order.incrementation.specification
          (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y)),
        &h.
      ipso facto.
    - intro h.
      mutatis mutandis in &h |- *.
      let proof facto := modus aequans
        (Integer.order.incrementation.specification
          (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y)),
        &h.
      ipso facto.
  }
  lemma signed_order_sign_positivity : forall (p : Nat.Fast), (0 < Bin.Signed.Positive p)%b.
  {
    intro p.
    mutatis mutandis in |- *.
    ipso (Integer.order.sign.positivity (Nat.Fast.convert.into.nat &p)).
  }
  lemma addition_order_strict_monotonicity
    : forall (a : Nat0.Fast) (b : Nat0.Fast) (c : Nat0.Fast) (d : Nat0.Fast),
        (a <= c -> b < d -> a + b < c + d)%nat0_fast.
  {
    intros a b c d h k.
    mutatis mutandis in &h, &k |- *.
    let proof right
      := Nat0.addition.order.strict.monotonicity
          (Nat0.Fast.convert.into.nat0 &a) (Nat0.Fast.convert.into.nat0 &b)
          (Nat0.Fast.convert.into.nat0 &d) &k.
    let proof left
      := Nat0.addition.order.monotonicity
          (Nat0.Fast.convert.into.nat0 &d) (Nat0.Fast.convert.into.nat0 &a)
          (Nat0.Fast.convert.into.nat0 &c) &h.
    leibniz
      (Nat0.addition.commutativity
        (Nat0.Fast.convert.into.nat0 &d) (Nat0.Fast.convert.into.nat0 &a)),
      (Nat0.addition.commutativity
        (Nat0.Fast.convert.into.nat0 &d) (Nat0.Fast.convert.into.nat0 &c))
      in &left.
    ipso (Closure.Reflexive.right.absorption &right &left).
  }
  lemma addition_right_order_extensivity
    : forall (m : Nat0.Fast) (n : Nat0.Fast), (n <= m + n)%nat0_fast.
  {
    intros m n.
    mutatis mutandis in |- *.
    let proof facto := Nat0.addition.right.order.extensivity
      (Nat0.Fast.convert.into.nat0 &m) (Nat0.Fast.convert.into.nat0 &n).
    ipso facto.
  }
  lemma order_strict_irreflexivity : forall (n : Nat0.Fast), ~ (n < n)%nat0_fast.
  {
    intro n.
    mutatis mutandis in |- *.
    ipso (Nat0.order.strict.irreflexivity (Nat0.Fast.convert.into.nat0 &n)).
  }
  lemma order_succession
    : forall (m : Nat0.Fast) (n : Nat0.Fast),
        (m < n -> m + (Nat0.Fast.Positive Nat.Fast.Unity) <= n)%nat0_fast.
  {
    intros m n h.
    mutatis mutandis in &h |- *.
    let proof facto := Nat0.order.succession
      (Nat0.Fast.convert.into.nat0 &m) (Nat0.Fast.convert.into.nat0 &n) &h.
    ipso facto.
  }
  lemma subtraction_saturating_inversion_addition
    : forall (m : Nat0.Fast) (n : Nat0.Fast), Nat0.Fast.sub.saturating (m + n)%nat0_fast n = m.
  {
    intros m n.
    mutatis mutandis in |- *.
    let proof facto := Nat0.subtraction.saturating.inversion.addition
      (Nat0.Fast.convert.into.nat0 &m) (Nat0.Fast.convert.into.nat0 &n).
    ipso facto.
  }
  lemma nat_fast_addition_doubling : forall (b : Nat.Fast), (b + b = b :: 0)%nat_fast.
  {
    intro b.
    mutatis mutandis in |- *.
    quod idem est.
  }
  intros s exponent trailing h k.
  match &exponent with | | q end.
  - match &trailing with | | r end.
    + quod idem est.
    + lemma short
        : Representation.test.bounds.normal
            (Nat0.Fast.Positive &r) (F.exponent.minimum - F.width.significand.trailing)%b
          = false.
      {
        simpl Representation.test.bounds.normal in |- *.
        leibniz
          (modus aequans
            (Ordered.order.refutation (compare := Nat0.Fast.compare)
              (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
              (Nat0.Fast.Positive &r)),
            &k)
          in |- *.
        quod idem est.
      }
      lemma sub
        : Representation.test.bounds.subnormal
            (Nat0.Fast.Positive &r) (F.exponent.minimum - F.width.significand.trailing)%b
          = true.
      {
        simpl Representation.test.bounds.subnormal in |- *.
        leibniz
          (modus aequans
            (Ordered.order.strict.reflection (compare := Nat0.Fast.compare)
              (Nat0.Fast.Positive &r)
              (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)),
            &k),
          (modus aequans
            (Ordered.comparison.equality.reflection (compare := Bin.Signed.compare)
              (F.exponent.minimum - F.width.significand.trailing)%b
              (F.exponent.minimum - F.width.significand.trailing)%b),
            (refl (F.exponent.minimum - F.width.significand.trailing)%b))
          in |- *.
        quod idem est.
      }
      lemma a
        : Assert
            (Representation.test.bounds.normal
              (Nat0.Fast.Positive &r) (F.exponent.minimum - F.width.significand.trailing)%b
            || Representation.test.bounds.subnormal
              (Nat0.Fast.Positive &r)
              (F.exponent.minimum - F.width.significand.trailing)%b)%bool.
      {
        leibniz &short, &sub in |- *.
        simpl in |- *.
        ipso I.
      }
      simpl decode in |- *.
      leibniz
        (Assert.guarding.evaluation _
          (Representation.Finite
            &s (Nat0.Fast.Positive &r) (F.exponent.minimum - F.width.significand.trailing)%b)
          &a)
        in |- *.
      simpl Option.unwrap.or, convert.from.representation in |- *.
      leibniz &short in |- *.
      quod idem est.
  - match (Nat.Fast.compare &q (F.bias :: 1)%nat_fast) with | | | end |- c.
    + lemma above
        : (&trailing + (10 ^ F.width.significand.trailing)%nat_fast
          < (10 ^ F.precision)%nat_fast)%nat0_fast.
      {
        leibniz precision.doubling in |- *.
        let proof m :=
          &addition_order_strict_monotonicity
            (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast) &trailing
            (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
            (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
            (disjoin (refl (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)), _)
            &k.
        leibniz
          (Nat0.Fast.addition.commutativity
            (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast) &trailing)
          in &m.
        let proof sum
          : (&trailing + (10 ^ F.width.significand.trailing)%nat_fast
            < Nat0.Fast.Positive
              (10 ^ F.width.significand.trailing
                + 10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
          := &m.
        leibniz (&nat_fast_addition_doubling (10 ^ F.width.significand.trailing)%nat_fast) in &sum.
        ipso &sum.
      }
      let proof one
        : (1 <= Bin.Signed.Positive &q)%b
        := modus aequans
          (&signed_order_incrementation_specification 0%b (Bin.Signed.Positive &q)),
          (&signed_order_sign_positivity &q).
      let proof below
        : (Bin.Signed.Positive &q < Bin.Signed.Positive (F.bias :: 0)%nat_fast + 1)%b
        := modus aequans
          (Ordered.comparison.strict.specification (compare := Bin.Signed.compare)
            (Bin.Signed.Positive &q) (Bin.Signed.Positive (F.bias :: 1)%nat_fast)),
          &c.
      let proof top
        : (Bin.Signed.Positive &q <= Bin.Signed.Positive (F.bias :: 0)%nat_fast)%b
        := modus aequans
          (&signed_order_discreteness
            (Bin.Signed.Positive &q) (Bin.Signed.Positive (F.bias :: 0)%nat_fast)),
          &below.
      lemma normal
        : Representation.test.bounds.normal
            (&trailing + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
            (Bin.Signed.Positive &q - F.bias - F.width.significand.trailing)%b
          = true.
      {
        simpl Representation.test.bounds.normal in |- *.
        leibniz
          (biasing.minimum
            (Bin.Signed.Positive &q - F.bias - F.width.significand.trailing)%b),
          (biasing.maximum
            (Bin.Signed.Positive &q - F.bias - F.width.significand.trailing)%b),
          (&signed_addition_inversion_subtraction
            (Bin.Signed.Positive &q - F.bias)%b F.width.significand.trailing),
          (&signed_addition_inversion_subtraction (Bin.Signed.Positive &q) F.bias),
          (modus aequans
            (Ordered.order.reflection (compare := Nat0.Fast.compare)
              (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
              (&trailing + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast),
            (&addition_right_order_extensivity
              &trailing (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast))),
          (modus aequans
            (Ordered.order.strict.reflection (compare := Nat0.Fast.compare)
              (&trailing + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
              (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast)),
            &above),
          (modus aequans
            (Ordered.order.reflection (compare := Bin.Signed.compare)
              1%b (Bin.Signed.Positive &q)),
            &one),
          (modus aequans
            (Ordered.order.reflection (compare := Bin.Signed.compare)
              (Bin.Signed.Positive &q) (Bin.Signed.Positive (F.bias :: 0)%nat_fast)),
            &top)
          in |- *.
        quod idem est.
      }
      lemma a
        : Assert
            (Representation.test.bounds.normal
              (&trailing + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
              (Bin.Signed.Positive &q - F.bias - F.width.significand.trailing)%b
            || Representation.test.bounds.subnormal
              (&trailing + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
              (Bin.Signed.Positive &q - F.bias - F.width.significand.trailing)%b)%bool.
      {
        leibniz &normal in |- *.
        simpl in |- *.
        ipso I.
      }
      lemma facto
        : decode &s (Nat0.Fast.Positive &q) &trailing
          = Option.unwrap.or (Representation.Zero &s)
              (Assert.guard
                (Representation.test.bounds.normal
                  (&trailing + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
                  (Bin.Signed.Positive &q - F.bias - F.width.significand.trailing)%b
                || Representation.test.bounds.subnormal
                  (&trailing + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
                  (Bin.Signed.Positive &q - F.bias - F.width.significand.trailing)%b)%bool
                (Representation.Finite
                  &s
                  (&trailing + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
                  (Bin.Signed.Positive &q - F.bias - F.width.significand.trailing)%b)).
      {
        simpl decode in |- *.
        leibniz &c in |- *.
        quod idem est.
      }
      lemma back
        : convert.from.representation
            (Representation.Finite
              &s
              (&trailing + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
              (Bin.Signed.Positive &q - F.bias - F.width.significand.trailing)%b
              &a)
          = convert.from.bits
              (assemble &s
                (Option.unwrap.or 0%nat0_fast
                  (Bin.Signed.convert.into.nat0.fast
                    (Bin.Signed.Positive &q - F.bias - F.width.significand.trailing
                      + F.width.significand.trailing + F.bias)%b))
                (Nat0.Fast.sub.saturating
                  (&trailing + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
                  (10 ^ F.width.significand.trailing)%nat_fast)).
      {
        simpl convert.from.representation in |- *.
        leibniz &normal in |- *.
        quod idem est.
      }
      leibniz
        &facto,
        (Assert.guarding.evaluation _
          (Representation.Finite
            &s
            (&trailing + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
            (Bin.Signed.Positive &q - F.bias - F.width.significand.trailing)%b)
          &a)
        in |- *.
      simpl Option.unwrap.or in |- *.
      leibniz
        &back,
        (&signed_addition_inversion_subtraction
          (Bin.Signed.Positive &q - F.bias)%b F.width.significand.trailing),
        (&signed_addition_inversion_subtraction (Bin.Signed.Positive &q) F.bias),
        (&subtraction_saturating_inversion_addition
          &trailing (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast))
        in |- *.
      quod idem est.
    + let proof same
        := modus aequans
          (Ordered.comparison.equality.specification (compare := Nat.Fast.compare)
            &q (F.bias :: 1)%nat_fast),
          &c.
      match &trailing with | | r end.
      * lemma facto
          : decode &s (Nat0.Fast.Positive &q) 0%nat0_fast = Representation.Infinity &s.
        {
          simpl decode in |- *.
          leibniz &c in |- *.
          quod idem est.
        }
        leibniz &facto, &same in |- *.
        quod idem est.
      * lemma payload : Representation.test.bounds.payload (Nat0.Fast.Positive &r) = true.
        {
          simpl Representation.test.bounds.payload in |- *.
          leibniz
            (modus aequans
              (Ordered.order.strict.reflection (compare := Nat0.Fast.compare)
                (Nat0.Fast.Positive &r)
                (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)),
              &k)
            in |- *.
          quod idem est.
        }
        lemma a : Assert (Representation.test.bounds.payload (Nat0.Fast.Positive &r)).
        {
          leibniz &payload in |- *.
          simpl in |- *.
          ipso I.
        }
        lemma facto
          : decode &s (Nat0.Fast.Positive &q) (Nat0.Fast.Positive &r)
            = Option.unwrap.or (Representation.Infinity &s)
                (Assert.guard (Representation.test.bounds.payload (Nat0.Fast.Positive &r))
                  (Representation.NaN &s (Nat0.Fast.Positive &r))).
        {
          simpl decode in |- *.
          leibniz &c in |- *.
          quod idem est.
        }
        leibniz
          &facto,
          (Assert.guarding.evaluation _ (Representation.NaN &s (Nat0.Fast.Positive &r)) &a),
          &same
          in |- *.
        quod idem est.
    + lemma reversed : Nat.Fast.compare (F.bias :: 1)%nat_fast &q = Comparison.Less.
      {
        leibniz (Nat.Fast.comparison.antisymmetry (F.bias :: 1)%nat_fast &q), &c in |- *.
        quod idem est.
      }
      let proof above
        : (Nat0.Fast.Positive (F.bias :: 1)%nat_fast < Nat0.Fast.Positive &q)%nat0_fast
        := modus aequans
          (Ordered.comparison.strict.specification (compare := Nat0.Fast.compare)
            (Nat0.Fast.Positive (F.bias :: 1)%nat_fast) (Nat0.Fast.Positive &q)),
          &reversed.
      let proof next
        : (Nat0.Fast.Positive (10 * (++ F.bias))%nat_fast <= Nat0.Fast.Positive &q)%nat0_fast
        := &order_succession _ _ &above.
      leibniz <- F.bias.specification in &h.
      ex (&order_strict_irreflexivity
            (Nat0.Fast.Positive (10 * (++ F.bias))%nat_fast)
            (Closure.Reflexive.left.absorption &next &h))
        quodlibet.
Qed.

(* IEEE754.Laws.conversion.representation.retraction *)
Theorem retraction
  : forall (r : Representation), convert.into.representation (convert.from.representation r) = r.
Proof.
  lemma signed_order_discreteness
    : forall (x : Bin.Signed) (y : Bin.Signed),
        (x < y + (Bin.Signed.Positive Nat.Fast.Unity) <-> x <= y)%b.
  {
    intros x y.
    divide et impera.
    - intro h.
      mutatis mutandis in &h |- *.
      let proof facto := modus aequans
        (Integer.order.discreteness
          (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y)),
        &h.
      ipso facto.
    - intro h.
      mutatis mutandis in &h |- *.
      let proof facto := modus aequans
        (Integer.order.discreteness
          (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y)),
        &h.
      ipso facto.
  }
  lemma signed_subtraction_inversion_addition
    : forall (x : Bin.Signed) (y : Bin.Signed), ((x + y) - y = x)%b.
  {
    intros x y.
    mutatis mutandis in |- *.
    let proof facto := Integer.subtraction.inversion.addition
      (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y).
    ipso facto.
  }
  lemma addition_order_monotonicity
    : forall (k : Nat0.Fast) (m : Nat0.Fast) (n : Nat0.Fast), (m <= n -> k + m <= k + n)%nat0_fast.
  {
    intros k m n h.
    mutatis mutandis in &h |- *.
    let proof facto := Nat0.addition.order.monotonicity
      (Nat0.Fast.convert.into.nat0 &k) (Nat0.Fast.convert.into.nat0 &m)
      (Nat0.Fast.convert.into.nat0 &n) &h.
    ipso facto.
  }
  lemma order_strict_irreflexivity : forall (n : Nat0.Fast), ~ (n < n)%nat0_fast.
  {
    intro n.
    mutatis mutandis in |- *.
    ipso (Nat0.order.strict.irreflexivity (Nat0.Fast.convert.into.nat0 &n)).
  }
  lemma subtraction_saturating_specification
    : forall (m : Nat0.Fast) (n : Nat0.Fast),
        (n <= m)%nat0_fast -> (n + Nat0.Fast.sub.saturating m n = m)%nat0_fast.
  {
    intros m n h.
    mutatis mutandis in &h |- *.
    ipso (Nat0.subtraction.saturating.specification &h).
  }
  lemma nat_fast_addition_doubling : forall (b : Nat.Fast), (b + b = b :: 0)%nat_fast.
  {
    intro b.
    mutatis mutandis in |- *.
    quod idem est.
  }
  intro r.
  lemma zero_exponent : (0 < (10 ^ F.width.exponent)%nat_fast)%nat0_fast.
  {
    simpl Nat0.Fast.LessThan in |- *.
    exists (10 ^ F.width.exponent)%nat_fast.
    quod idem est.
  }
  lemma zero_trailing : (0 < (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast.
  {
    simpl Nat0.Fast.LessThan in |- *.
    exists (10 ^ F.width.significand.trailing)%nat_fast.
    quod idem est.
  }
  lemma all_ones
    : (Nat0.Fast.Positive (F.bias :: 1)%nat_fast < (10 ^ F.width.exponent)%nat_fast)%nat0_fast.
  {
    leibniz <- F.bias.specification in |- *.
    simpl Nat0.Fast.LessThan in |- *.
    exists Nat.Fast.Unity.
    quod idem est.
  }
  match &r with | s | s | s payload a | s m e a end.
  - simpl convert.from.representation in |- *.
    leibniz
      (conversion.representation.reading
        &s 0%nat0_fast 0%nat0_fast &zero_exponent &zero_trailing)
      in |- *.
    quod idem est.
  - simpl convert.from.representation in |- *.
    leibniz
      (conversion.representation.reading
        &s (Nat0.Fast.Positive (F.bias :: 1)%nat_fast) 0%nat0_fast &all_ones &zero_trailing)
      in |- *.
    simpl decode in |- *.
    leibniz
      (Ordered.comparison.reflexivity (compare := Nat.Fast.compare) (F.bias :: 1)%nat_fast)
      in |- *.
    quod idem est.
  - let proof t
      : (Nat0.Fast.less_than 0%nat0_fast &payload
        && Nat0.Fast.less_than &payload (10 ^ F.width.significand.trailing)%nat_fast)%bool
        = true
      := modus aequans (Assert.specification (Representation.test.bounds.payload &payload)), &a.
    modus aequans (Bool.conjunction.truth.specification _ _), &t |- parts.
    match &parts with | positive small end.
    let proof below
      := modus aequans
        (Ordered.order.strict.reflection (compare := Nat0.Fast.compare)
          &payload (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)),
        &small.
    match &payload with | | p end.
    + let proof f : false = true := &positive.
      ex &f quodlibet.
    + simpl convert.from.representation in |- *.
      leibniz
        (conversion.representation.reading
          &s (Nat0.Fast.Positive (F.bias :: 1)%nat_fast) (Nat0.Fast.Positive &p)
          &all_ones &below)
        in |- *.
      lemma facto
        : decode &s (Nat0.Fast.Positive (F.bias :: 1)%nat_fast) (Nat0.Fast.Positive &p)
          = Option.unwrap.or (Representation.Infinity &s)
              (Assert.guard (Representation.test.bounds.payload (Nat0.Fast.Positive &p))
                (Representation.NaN &s (Nat0.Fast.Positive &p))).
      {
        simpl decode in |- *.
        leibniz
          (Ordered.comparison.reflexivity (compare := Nat.Fast.compare) (F.bias :: 1)%nat_fast)
          in |- *.
        quod idem est.
      }
      leibniz
        &facto,
        (Assert.guarding.evaluation _ (Representation.NaN &s (Nat0.Fast.Positive &p)) &a)
        in |- *.
      quod idem est.
  - lemma cases
      : Representation.test.bounds.normal &m &e = true \/ Representation.test.bounds.normal &m &e = false.
    {
      match (Representation.test.bounds.normal &m &e) with | | end.
      - ipso (disjoin (refl true), _).
      - ipso (disjoin _, (refl false)).
    }
    match &cases with | n | n end.
    + lemma back
        : convert.from.representation (Representation.Finite &s &m &e &a)
          = convert.from.bits
              (assemble &s
                (Option.unwrap.or 0%nat0_fast
                  (Bin.Signed.convert.into.nat0.fast
                    (&e + F.width.significand.trailing + F.bias)%b))
                (Nat0.Fast.sub.saturating &m (10 ^ F.width.significand.trailing)%nat_fast)).
      {
        simpl convert.from.representation in |- *.
        leibniz &n in |- *.
        quod idem est.
      }
      let proof t := &n.
      simpl Representation.test.bounds.normal in &t.
      modus aequans (Bool.conjunction.truth.specification _ _), &t |- t1.
      match &t1 with | t2 upper end.
      modus aequans (Bool.conjunction.truth.specification _ _), &t2 |- t3.
      match &t3 with | t4 lower end.
      modus aequans (Bool.conjunction.truth.specification _ _), &t4 |- t5.
      match &t5 with | wide narrow end.
      leibniz (biasing.minimum &e) in &lower.
      leibniz (biasing.maximum &e) in &upper.
      let proof least
        := modus aequans
          (Ordered.order.reflection (compare := Nat0.Fast.compare)
            (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast) &m),
          &wide.
      let proof most
        := modus aequans
          (Ordered.order.strict.reflection (compare := Nat0.Fast.compare)
            &m (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast)),
          &narrow.
      let proof whole := &subtraction_saturating_specification _ _ &least.
      lemma rest
        : (Nat0.Fast.sub.saturating &m (10 ^ F.width.significand.trailing)%nat_fast
          < (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast.
      {
        leibniz
          precision.doubling,
          <- (&nat_fast_addition_doubling (10 ^ F.width.significand.trailing)%nat_fast),
          <- &whole
          in &most.
        let proof sum
          : ((10 ^ F.width.significand.trailing)%nat_fast
              + Nat0.Fast.sub.saturating &m (10 ^ F.width.significand.trailing)%nat_fast
            < Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast
              + Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
          := &most.
        match
          (Nat0.Fast.less_than_or_equal_to
            (10 ^ F.width.significand.trailing)%nat_fast
            (Nat0.Fast.sub.saturating &m (10 ^ F.width.significand.trailing)%nat_fast))
          with | | end |- f.
        - let proof g
            := modus aequans
              (Ordered.order.reflection (compare := Nat0.Fast.compare)
                (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
                (Nat0.Fast.sub.saturating &m (10 ^ F.width.significand.trailing)%nat_fast)),
              &f.
          let proof raised
            := &addition_order_monotonicity
              (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
              (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
              (Nat0.Fast.sub.saturating &m (10 ^ F.width.significand.trailing)%nat_fast)
              &g.
          ex (&order_strict_irreflexivity
                (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast
                  + Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
                (Closure.Reflexive.left.absorption &raised &sum))
            quodlibet.
        - ipso
            (modus aequans
              (Ordered.order.refutation (compare := Nat0.Fast.compare)
                (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
                (Nat0.Fast.sub.saturating &m (10 ^ F.width.significand.trailing)%nat_fast)),
              &f).
      }
      match ((&e + F.width.significand.trailing + F.bias)%b) with | p | | q end |- y.
      * let proof f : false = true := &lower.
        ex &f quodlibet.
      * let proof f : false = true := &lower.
        ex &f quodlibet.
      * let proof top
          := modus aequans
            (Ordered.order.reflection (compare := Bin.Signed.compare)
              (Bin.Signed.Positive &q) (Bin.Signed.Positive (F.bias :: 0)%nat_fast)),
            &upper.
        let proof below
          : (Bin.Signed.Positive &q < Bin.Signed.Positive (F.bias :: 1)%nat_fast)%b
          := modus aequans
            (&signed_order_discreteness
              (Bin.Signed.Positive &q) (Bin.Signed.Positive (F.bias :: 0)%nat_fast)),
            &top.
        let proof c
          : Nat.Fast.compare &q (F.bias :: 1)%nat_fast = Comparison.Less
          := modus aequans
            (Ordered.comparison.strict.specification (compare := Bin.Signed.compare)
              (Bin.Signed.Positive &q) (Bin.Signed.Positive (F.bias :: 1)%nat_fast)),
            &below.
        let proof below_all_ones
          : (Nat0.Fast.Positive &q < Nat0.Fast.Positive (F.bias :: 1)%nat_fast)%nat0_fast
          := modus aequans
            (Ordered.comparison.strict.specification (compare := Nat0.Fast.compare)
              (Nat0.Fast.Positive &q) (Nat0.Fast.Positive (F.bias :: 1)%nat_fast)),
            &c.
        let proof fits := Nat0.Fast.order.strict.transitivity &below_all_ones &all_ones.
        leibniz &back in |- *.
        simpl Bin.Signed.convert.into.nat0.fast, Option.unwrap.or in |- *.
        leibniz
          (conversion.representation.reading &s (Nat0.Fast.Positive &q) _ &fits &rest)
          in |- *.
        lemma facto
          : decode &s (Nat0.Fast.Positive &q)
              (Nat0.Fast.sub.saturating &m (10 ^ F.width.significand.trailing)%nat_fast)
            = Option.unwrap.or (Representation.Zero &s)
                (Assert.guard
                  (Representation.test.bounds.normal
                    (Nat0.Fast.sub.saturating &m (10 ^ F.width.significand.trailing)%nat_fast
                      + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
                    (Bin.Signed.Positive &q - F.bias - F.width.significand.trailing)%b
                  || Representation.test.bounds.subnormal
                    (Nat0.Fast.sub.saturating &m (10 ^ F.width.significand.trailing)%nat_fast
                      + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
                    (Bin.Signed.Positive &q - F.bias - F.width.significand.trailing)%b)%bool
                  (Representation.Finite
                    &s
                    (Nat0.Fast.sub.saturating &m (10 ^ F.width.significand.trailing)%nat_fast
                      + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
                    (Bin.Signed.Positive &q - F.bias - F.width.significand.trailing)%b)).
        {
          simpl decode in |- *.
          leibniz &c in |- *.
          quod idem est.
        }
        leibniz
          &facto,
          (Nat0.Fast.addition.commutativity
            (Nat0.Fast.sub.saturating &m (10 ^ F.width.significand.trailing)%nat_fast)
            (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)),
          &whole,
          <- &y,
          (&signed_subtraction_inversion_addition
            (&e + F.width.significand.trailing)%b F.bias),
          (&signed_subtraction_inversion_addition &e F.width.significand.trailing),
          (Assert.guarding.evaluation _ (Representation.Finite &s &m &e) &a)
          in |- *.
        quod idem est.
    + lemma back
        : convert.from.representation (Representation.Finite &s &m &e &a)
          = convert.from.bits (assemble &s 0%nat0_fast &m).
      {
        simpl convert.from.representation in |- *.
        leibniz &n in |- *.
        quod idem est.
      }
      let proof either
        := modus aequans
          (Assert.specification
            (Representation.test.bounds.normal &m &e || Representation.test.bounds.subnormal &m &e)%bool),
          &a.
      leibniz &n in &either.
      let proof t : Representation.test.bounds.subnormal &m &e = true := &either.
      simpl Representation.test.bounds.subnormal in &t.
      modus aequans (Bool.conjunction.truth.specification _ _), &t |- t1.
      match &t1 with | t2 same end.
      modus aequans (Bool.conjunction.truth.specification _ _), &t2 |- t3.
      match &t3 with | positive small end.
      let proof exponent
        := modus aequans
          (Ordered.comparison.equality.reflection (compare := Bin.Signed.compare)
            &e (F.exponent.minimum - F.width.significand.trailing)%b),
          &same.
      let proof below
        := modus aequans
          (Ordered.order.strict.reflection (compare := Nat0.Fast.compare)
            &m (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)),
          &small.
      match &m with | | p end.
      * let proof f : false = true := &positive.
        ex &f quodlibet.
      * leibniz
          &back,
          (conversion.representation.reading
            &s 0%nat0_fast (Nat0.Fast.Positive &p) &zero_exponent &below)
          in |- *.
        simpl decode in |- *.
        leibniz
          <- &exponent,
          (Assert.guarding.evaluation _ (Representation.Finite &s (Nat0.Fast.Positive &p) &e) &a)
          in |- *.
        quod idem est.
Qed.

(* IEEE754.Laws.conversion.representation.section *)
Theorem section
  : forall (x : T), convert.from.representation (convert.into.representation x) = x.
Proof.
  lemma division_specification
    : forall (n : Nat0.Fast) (d : Nat.Fast),
        (((n /. d) * (Nat0.Fast.Positive d)) + (n %. d) = n
        /\ (n %. d) < Nat0.Fast.Positive d)%nat0_fast.
  {
    intros n d.
    match
      (Nat0.division.specification (Nat0.Fast.convert.into.nat0 &n) (Nat.Fast.convert.into.nat &d))
      with | e l end.
    divide et impera.
    - mutatis mutandis in |- *.
      ipso &e.
    - mutatis mutandis in |- *.
      ipso &l.
  }
  intro x.
  match &x with | introduction b end.
  match
    (&division_specification
      (F.convert.into.nat0.fast &b /. (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
      (10 ^ F.width.exponent)%nat_fast)
    with | _ exponent end.
  match
    (&division_specification
      (F.convert.into.nat0.fast &b) (10 ^ F.width.significand.trailing)%nat_fast)
    with | _ trailing end.
  simpl convert.into.representation, convert.into.bits in |- *.
  leibniz
    (conversion.representation.decoding
      (field.sign &b) (field.exponent &b) (field.significand.trailing &b) &exponent &trailing),
    (assembly.section &b)
    in |- *.
  quod idem est.
Qed.

(* Two numbers of one representation are one number. *)
(* IEEE754.Laws.conversion.representation.injectivity *)
Theorem injectivity
  : forall (x : T) (y : T), convert.into.representation x = convert.into.representation y -> x = y.
Proof.
  intros x y h.
  let proof f := congru convert.from.representation, &h.
  leibniz (conversion.representation.section &x), (conversion.representation.section &y) in &f.
  ipso &f.
Qed.

End representation. (* IEEE754.Laws.conversion.representation *)

End conversion. (* IEEE754.Laws.conversion *)

(* Each class names the representations it is read from. *)
Module classification. (* IEEE754.Laws.classification *)

Module zero. (* IEEE754.Laws.classification.zero *)

(* IEEE754.Laws.classification.zero.positive *)
Theorem positive
  : forall (x : T),
      classify x = Classification.PositiveZero
      <-> convert.into.representation x = Representation.Zero 0%bit.
Proof.
  intro x.
  divide et impera.
  - intro h.
    simpl classify in &h.
    match (convert.into.representation &x) with | s | s | s p a | s m e a end.
    + match &s with | | end.
      *quod idem est.
      * ex &h quodlibet.
    + match &s with | | end; ex &h quodlibet.
    + match (Bool.dichotomy (Representation.test.quiet &p)) with | q | q end;
        leibniz &q in &h; ex &h quodlibet.
    + match (Bool.dichotomy (Representation.test.bounds.normal &m &e)) with | n | n end;
        leibniz &n in &h; match &s with | | end; ex &h quodlibet.
  - intro r.
    simpl classify in |- *.
    leibniz &r in |- *.
    quod idem est.
Qed.

(* IEEE754.Laws.classification.zero.negative *)
Theorem negative
  : forall (x : T),
      classify x = Classification.NegativeZero
      <-> convert.into.representation x = Representation.Zero 1%bit.
Proof.
  intro x.
  divide et impera.
  - intro h.
    simpl classify in &h.
    match (convert.into.representation &x) with | s | s | s p a | s m e a end.
    + match &s with | | end.
      *ex &h quodlibet.
      * quod idem est.
    + match &s with | | end; ex &h quodlibet.
    + match (Bool.dichotomy (Representation.test.quiet &p)) with | q | q end;
        leibniz &q in &h; ex &h quodlibet.
    + match (Bool.dichotomy (Representation.test.bounds.normal &m &e)) with | n | n end;
        leibniz &n in &h; match &s with | | end; ex &h quodlibet.
  - intro r.
    simpl classify in |- *.
    leibniz &r in |- *.
    quod idem est.
Qed.

End zero. (* IEEE754.Laws.classification.zero *)

Module infinity. (* IEEE754.Laws.classification.infinity *)

(* IEEE754.Laws.classification.infinity.positive *)
Theorem positive
  : forall (x : T),
      classify x = Classification.PositiveInfinity
      <-> convert.into.representation x = Representation.Infinity 0%bit.
Proof.
  intro x.
  divide et impera.
  - intro h.
    simpl classify in &h.
    match (convert.into.representation &x) with | s | s | s p a | s m e a end.
    + match &s with | | end; ex &h quodlibet.
    + match &s with | | end.
      *quod idem est.
      * ex &h quodlibet.
    + match (Bool.dichotomy (Representation.test.quiet &p)) with | q | q end;
        leibniz &q in &h; ex &h quodlibet.
    + match (Bool.dichotomy (Representation.test.bounds.normal &m &e)) with | n | n end;
        leibniz &n in &h; match &s with | | end; ex &h quodlibet.
  - intro r.
    simpl classify in |- *.
    leibniz &r in |- *.
    quod idem est.
Qed.

(* IEEE754.Laws.classification.infinity.negative *)
Theorem negative
  : forall (x : T),
      classify x = Classification.NegativeInfinity
      <-> convert.into.representation x = Representation.Infinity 1%bit.
Proof.
  intro x.
  divide et impera.
  - intro h.
    simpl classify in &h.
    match (convert.into.representation &x) with | s | s | s p a | s m e a end.
    + match &s with | | end; ex &h quodlibet.
    + match &s with | | end.
      *ex &h quodlibet.
      * quod idem est.
    + match (Bool.dichotomy (Representation.test.quiet &p)) with | q | q end;
        leibniz &q in &h; ex &h quodlibet.
    + match (Bool.dichotomy (Representation.test.bounds.normal &m &e)) with | n | n end;
        leibniz &n in &h; match &s with | | end; ex &h quodlibet.
  - intro r.
    simpl classify in |- *.
    leibniz &r in |- *.
    quod idem est.
Qed.

End infinity. (* IEEE754.Laws.classification.infinity *)

Module nan. (* IEEE754.Laws.classification.nan *)

(* IEEE754.Laws.classification.nan.quiet *)
Theorem quiet
  : forall (x : T),
      classify x = Classification.QuietNaN
      <-> forsome (s : Bit) (p : Nat0.Fast) (a : Assert (Representation.test.bounds.payload p)),
            convert.into.representation x = Representation.NaN s p a
            /\ Representation.test.quiet p = true.
Proof.
  intro x.
  divide et impera.
  - intro h.
    simpl classify in &h.
    match (convert.into.representation &x) with | s | s | s p a | s m e a end.
    + match &s with | | end; ex &h quodlibet.
    + match &s with | | end; ex &h quodlibet.
    + match (Bool.dichotomy (Representation.test.quiet &p)) with | q | q end.
      * exists &s, &p, &a.
        ipso (conjoin (refl (Representation.NaN &s &p &a)), &q).
      * leibniz &q in &h.
        ex &h quodlibet.
    + match (Bool.dichotomy (Representation.test.bounds.normal &m &e)) with | n | n end;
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
      simpl classify in |- *.
      leibniz &r in |- *.
      quod idem est.
    }
    leibniz &facto, &q in |- *.
    quod idem est.
Qed.

(* IEEE754.Laws.classification.nan.signaling *)
Theorem signaling
  : forall (x : T),
      classify x = Classification.SignalingNaN
      <-> forsome (s : Bit) (p : Nat0.Fast) (a : Assert (Representation.test.bounds.payload p)),
            convert.into.representation x = Representation.NaN s p a
            /\ Representation.test.quiet p = false.
Proof.
  intro x.
  divide et impera.
  - intro h.
    simpl classify in &h.
    match (convert.into.representation &x) with | s | s | s p a | s m e a end.
    + match &s with | | end; ex &h quodlibet.
    + match &s with | | end; ex &h quodlibet.
    + match (Bool.dichotomy (Representation.test.quiet &p)) with | q | q end.
      * leibniz &q in &h.
        ex &h quodlibet.
      * exists &s, &p, &a.
        ipso (conjoin (refl (Representation.NaN &s &p &a)), &q).
    + match (Bool.dichotomy (Representation.test.bounds.normal &m &e)) with | n | n end;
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
      simpl classify in |- *.
      leibniz &r in |- *.
      quod idem est.
    }
    leibniz &facto, &q in |- *.
    quod idem est.
Qed.

End nan. (* IEEE754.Laws.classification.nan *)

Module normal. (* IEEE754.Laws.classification.normal *)

(* IEEE754.Laws.classification.normal.positive *)
Theorem positive
  : forall (x : T),
      classify x = Classification.PositiveNormal
      <-> forsome (m : Nat0.Fast) (e : Bin.Signed)
            (a : Assert (Representation.test.bounds.normal m e || Representation.test.bounds.subnormal m e)%bool),
            convert.into.representation x = Representation.Finite 0%bit m e a
            /\ Representation.test.bounds.normal m e = true.
Proof.
  intro x.
  divide et impera.
  - intro h.
    simpl classify in &h.
    match (convert.into.representation &x) with | s | s | s p a | s m e a end.
    + match &s with | | end; ex &h quodlibet.
    + match &s with | | end; ex &h quodlibet.
    + match (Bool.dichotomy (Representation.test.quiet &p)) with | q | q end;
        leibniz &q in &h; ex &h quodlibet.
    + match (Bool.dichotomy (Representation.test.bounds.normal &m &e)) with | n | n end;
        leibniz &n in &h; match &s with | | end.
      * exists &m, &e, &a.
        ipso (conjoin (refl (Representation.Finite 0%bit &m &e &a)), &n).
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
      simpl classify in |- *.
      leibniz &r in |- *.
      quod idem est.
    }
    leibniz &facto, &n in |- *.
    quod idem est.
Qed.

(* IEEE754.Laws.classification.normal.negative *)
Theorem negative
  : forall (x : T),
      classify x = Classification.NegativeNormal
      <-> forsome (m : Nat0.Fast) (e : Bin.Signed)
            (a : Assert (Representation.test.bounds.normal m e || Representation.test.bounds.subnormal m e)%bool),
            convert.into.representation x = Representation.Finite 1%bit m e a
            /\ Representation.test.bounds.normal m e = true.
Proof.
  intro x.
  divide et impera.
  - intro h.
    simpl classify in &h.
    match (convert.into.representation &x) with | s | s | s p a | s m e a end.
    + match &s with | | end; ex &h quodlibet.
    + match &s with | | end; ex &h quodlibet.
    + match (Bool.dichotomy (Representation.test.quiet &p)) with | q | q end;
        leibniz &q in &h; ex &h quodlibet.
    + match (Bool.dichotomy (Representation.test.bounds.normal &m &e)) with | n | n end;
        leibniz &n in &h; match &s with | | end.
      * ex &h quodlibet.
      * exists &m, &e, &a.
        ipso (conjoin (refl (Representation.Finite 1%bit &m &e &a)), &n).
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
      simpl classify in |- *.
      leibniz &r in |- *.
      quod idem est.
    }
    leibniz &facto, &n in |- *.
    quod idem est.
Qed.

End normal. (* IEEE754.Laws.classification.normal *)

Module subnormal. (* IEEE754.Laws.classification.subnormal *)

(* IEEE754.Laws.classification.subnormal.positive *)
Theorem positive
  : forall (x : T),
      classify x = Classification.PositiveSubnormal
      <-> forsome (m : Nat0.Fast) (e : Bin.Signed)
            (a : Assert (Representation.test.bounds.normal m e || Representation.test.bounds.subnormal m e)%bool),
            convert.into.representation x = Representation.Finite 0%bit m e a
            /\ Representation.test.bounds.normal m e = false.
Proof.
  intro x.
  divide et impera.
  - intro h.
    simpl classify in &h.
    match (convert.into.representation &x) with | s | s | s p a | s m e a end.
    + match &s with | | end; ex &h quodlibet.
    + match &s with | | end; ex &h quodlibet.
    + match (Bool.dichotomy (Representation.test.quiet &p)) with | q | q end;
        leibniz &q in &h; ex &h quodlibet.
    + match (Bool.dichotomy (Representation.test.bounds.normal &m &e)) with | n | n end;
        leibniz &n in &h; match &s with | | end.
      * ex &h quodlibet.
      * ex &h quodlibet.
      * exists &m, &e, &a.
        ipso (conjoin (refl (Representation.Finite 0%bit &m &e &a)), &n).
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
      simpl classify in |- *.
      leibniz &r in |- *.
      quod idem est.
    }
    leibniz &facto, &n in |- *.
    quod idem est.
Qed.

(* IEEE754.Laws.classification.subnormal.negative *)
Theorem negative
  : forall (x : T),
      classify x = Classification.NegativeSubnormal
      <-> forsome (m : Nat0.Fast) (e : Bin.Signed)
            (a : Assert (Representation.test.bounds.normal m e || Representation.test.bounds.subnormal m e)%bool),
            convert.into.representation x = Representation.Finite 1%bit m e a
            /\ Representation.test.bounds.normal m e = false.
Proof.
  intro x.
  divide et impera.
  - intro h.
    simpl classify in &h.
    match (convert.into.representation &x) with | s | s | s p a | s m e a end.
    + match &s with | | end; ex &h quodlibet.
    + match &s with | | end; ex &h quodlibet.
    + match (Bool.dichotomy (Representation.test.quiet &p)) with | q | q end;
        leibniz &q in &h; ex &h quodlibet.
    + match (Bool.dichotomy (Representation.test.bounds.normal &m &e)) with | n | n end;
        leibniz &n in &h; match &s with | | end.
      * ex &h quodlibet.
      * ex &h quodlibet.
      * ex &h quodlibet.
      * exists &m, &e, &a.
        ipso (conjoin (refl (Representation.Finite 1%bit &m &e &a)), &n).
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
      simpl classify in |- *.
      leibniz &r in |- *.
      quod idem est.
    }
    leibniz &facto, &n in |- *.
    quod idem est.
Qed.

End subnormal. (* IEEE754.Laws.classification.subnormal *)

End classification. (* IEEE754.Laws.classification *)

Module narrowing. (* IEEE754.Laws.narrowing *)

Module rational. (* IEEE754.Laws.narrowing.rational *)

(* IEEE754.Laws.narrowing.rational.failure *)
Theorem failure : forall (x : T), convert.into.rational x = None <-> test.finite x = false.
Proof.
  intro x.
  simpl convert.into.rational, test.finite, classify in |- *.
  match (convert.into.representation &x) with | s | s | s p a | s m e a end.
  - match &s with | | end; divide et impera; intro h; ex &h quodlibet.
  - match &s with | | end; divide et impera; intro h; quod idem est.
  - match (Bool.dichotomy (Representation.test.quiet &p)) with | q | q end;
      leibniz &q in |- *; simpl in |- *; divide et impera; intro h; quod idem est.
  - match (Bool.dichotomy (Representation.test.bounds.normal &m &e)) with | n | n end;
      leibniz &n in |- *; match &s with | | end;
      divide et impera; intro h; ex &h quodlibet.
Qed.

(* IEEE754.Laws.narrowing.rational.finite *)
Theorem finite
  : forall (x : T) (s : Bit) (m : Nat0.Fast) (e : Bin.Signed)
      (a : Assert (Representation.test.bounds.normal m e || Representation.test.bounds.subnormal m e)%bool),
      convert.into.representation x = Representation.Finite s m e a
      -> convert.into.rational x = Some (value s m Nat.Fast.Unity e).
Proof.
  intros x s m e a r.
  simpl convert.into.rational, value in |- *.
  leibniz &r in |- *.
  match &e with | k | | k end.
  - match (Nat.Fast.multiplication.identity (10 ^ &k)%nat_fast) with | _ right end.
    simpl scale, Bin.Signed.negate in |- *.
    leibniz &right in |- *.
    match &m with | | q end; match &s with | | end; quod idem est.
  - match &m with | | q end; match &s with | | end; quod idem est.
  - simpl scale, Bin.Signed.negate in |- *.
    leibniz
      (Nat0.Fast.multiplication.commutativity
        (Nat0.Fast.Positive (10 ^ &k)%nat_fast) &m)
      in |- *.
    match &s with | | end; quod idem est.
Qed.

(* IEEE754.Laws.narrowing.rational.zero *)
Theorem zero
  : forall (x : T) (s : Bit),
      convert.into.representation x = Representation.Zero s
      -> convert.into.rational x = Some Rational.Zero.
Proof.
  intros x s r.
  simpl convert.into.rational in |- *.
  leibniz &r in |- *.
  quod idem est.
Qed.

End rational. (* IEEE754.Laws.narrowing.rational *)

End narrowing. (* IEEE754.Laws.narrowing *)

(* IEEE754.Laws.guarding *)
Local Lemma guarding
  : forall {X : Type} (x : X) (b : Bool) (f : Assert b -> X),
      Option.unwrap.or x (Assert.guard b f) = x
      \/ forsome (p : Assert b), Option.unwrap.or x (Assert.guard b f) = f p.
Proof.
  intros X x b f.
  match &b with | | end.
  - ipso (disjoin _, (Exists.introduction I (refl _))).
  - ipso (disjoin (refl _), _).
Qed.

(* The laws both modes satisfy, each stated once for any [f] that is one of
 * them.
 *)
Module rounding. (* IEEE754.Laws.rounding *)

(* Every value [round.representation] gives carries the sign [s]. *)
(* IEEE754.Laws.rounding.representation *)
Local Lemma representation
  : forall (s : Bit) (m : Nat0.Fast) (k : Bin.Signed),
      test.sign.minus (convert.from.representation (round.representation s m k))
      = Bit.convert.into.bool s.
Proof.
  intros s m k.
  simpl test.sign.minus in |- *.
  leibniz (conversion.representation.retraction (round.representation &s &m &k)) in |- *.
  simpl round.representation in |- *.
  let m' :=
    match Nat0.Fast.less_than &m (10 ^ F.precision)%nat_fast with
    | true  => &m
    | false => Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast
    end
    in |- *.
  let k' :=
    match Nat0.Fast.less_than &m (10 ^ F.precision)%nat_fast with
    | true  => &k
    | false => (&k + 1)%b
    end
    in |- *.
  let proof m' := &m'.
  let proof k' := &k'.
  match &m' with | | a end.
  - quod idem est.
  - match
      (Bin.Signed.less_than_or_equal_to
        &k' (F.exponent.maximum - F.width.significand.trailing)%b)
      with | | end.
    + match
        (guarding
          (Representation.Infinity &s)
          (Representation.test.bounds.normal (Nat0.Fast.Positive &a) &k'
            || Representation.test.bounds.subnormal (Nat0.Fast.Positive &a) &k')%bool
          (Representation.Finite &s (Nat0.Fast.Positive &a) &k'))
        with | g | g end.
      * leibniz &g in |- *.
        quod idem est.
      * match &g with | p q end.
        leibniz &q in |- *.
        quod idem est.
    + quod idem est.
Qed.

(* IEEE754.Laws.rounding.signing *)
Local Lemma signing
  : forall (up : Nat0.Fast -> Bool) (s : Bit) (a : Nat.Fast) (d : Nat.Fast) (e : Bin.Signed),
      test.sign.minus (convert.from.representation (round.nearest up s a d e))
      = Bit.convert.into.bool s.
Proof.
  intros up s a d e.
  simpl round.nearest in |- *.
  ipso (rounding.representation &s _ _).
Qed.

(* IEEE754.Laws.rounding.precision *)
Local Lemma precision
  : (F.width.significand.trailing + 1)%b = Bin.Signed.Positive F.precision.
Proof.
  lemma nat_fast_incrementation_specification
    : forall (b : Nat.Fast), (++ b = b + Nat.Fast.Unity)%nat_fast.
  {
    intro b.
    mutatis mutandis in |- *.
    leibniz (Nat.addition.commutativity (Nat.Fast.convert.into.nat &b) Nat.One) in |- *.
    quod idem est.
  }
  leibniz F.precision.specification, (&nat_fast_incrementation_specification F.width.significand.trailing) in |- *.
  quod idem est.
Qed.

(* The quantum is [p] bits below the leading one, or the least exponent
 * above that.
 *)
(* IEEE754.Laws.rounding.quantum *)
Local Lemma quantum
  : forall (a : Nat.Fast) (d : Nat.Fast) (e : Bin.Signed),
      (round.quantum a d e = (round.exponent a d e - F.width.significand.trailing)%b
        /\ (F.exponent.minimum - F.width.significand.trailing
          <= round.exponent a d e - F.width.significand.trailing)%b)
      \/ (round.quantum a d e = (F.exponent.minimum - F.width.significand.trailing)%b
        /\ (round.exponent a d e - F.width.significand.trailing
          < F.exponent.minimum - F.width.significand.trailing)%b).
Proof.
  intros a d e.
  simpl round.quantum, Ordered.max, Bin.Signed.LessThanOrEqualTo, Closure.Reflexive.T in |- *.
  match
    (Bin.Signed.compare
      (round.exponent &a &d &e - F.width.significand.trailing)%b
      (F.exponent.minimum - F.width.significand.trailing)%b)
    with | | | end |- c.
  - ipso
      (disjoin
        _,
        (conjoin
          (refl _),
          (modus aequans
            (Ordered.comparison.strict.specification (compare := Bin.Signed.compare) _ _), &c))).
  - let proof same
      := modus aequans
        (Ordered.comparison.equality.specification (compare := Bin.Signed.compare) _ _), &c.
    ipso (disjoin (conjoin (refl _), (disjoin (symm &same), _)), _).
  - let proof greater
      := modus aequans
        (Ordered.comparison.strict.transposition.specification (compare := Bin.Signed.compare) _ _),
        &c.
    ipso (disjoin (conjoin (refl _), (disjoin _, &greater)), _).
Qed.

(* At the quantum [k] the value is [x / y * 2^k] with [x / y] below [2^p],
 * and at least [2^(p - 1)] unless [k] is the least exponent.
 *)
(* IEEE754.Laws.rounding.range *)
Local Lemma range
  : forall (a : Nat.Fast) (d : Nat.Fast) (e : Bin.Signed),
      ((Nat0.Fast.Positive (scale (e - round.quantum a d e)%b) * a)
        < Nat0.Fast.Positive (10 ^ F.precision)%nat_fast
          * Nat0.Fast.Positive
              (scale (Bin.Signed.negate (e - round.quantum a d e)%b) * d)%nat_fast)%nat0_fast
      /\ (round.quantum a d e = (F.exponent.minimum - F.width.significand.trailing)%b
        \/ (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast
            * Nat0.Fast.Positive
                (scale (Bin.Signed.negate (e - round.quantum a d e)%b) * d)%nat_fast
          <= Nat0.Fast.Positive (scale (e - round.quantum a d e)%b) * a)%nat0_fast).
Proof.
  lemma signed_addition_inversion_subtraction
    : forall (x : Bin.Signed) (y : Bin.Signed), ((x - y) + y = x)%b.
  {
    intros x y.
    mutatis mutandis in |- *.
    let proof facto := Integer.addition.inversion.subtraction
      (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y).
    ipso facto.
  }
  lemma signed_addition_order_monotonicity
    : forall (x : Bin.Signed) (y : Bin.Signed) (z : Bin.Signed), (y <= z -> x + y <= x + z)%b.
  {
    intros x y z h.
    mutatis mutandis in &h |- *.
    let proof facto := Integer.addition.order.monotonicity
      (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y)
      (Bin.Signed.convert.into.integer &z) &h.
    ipso facto.
  }
  lemma signed_order_incrementation_specification
    : forall (x : Bin.Signed) (y : Bin.Signed),
        (x < y <-> x + (Bin.Signed.Positive Nat.Fast.Unity) <= y)%b.
  {
    intros x y.
    divide et impera.
    - intro h.
      mutatis mutandis in &h |- *.
      let proof facto := modus aequans
        (Integer.order.incrementation.specification
          (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y)),
        &h.
      ipso facto.
    - intro h.
      mutatis mutandis in &h |- *.
      let proof facto := modus aequans
        (Integer.order.incrementation.specification
          (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y)),
        &h.
      ipso facto.
  }
  lemma multiplication_left_order_strict_monotonicity
    : forall (k : Nat0.Fast) (m : Nat0.Fast) (n : Nat0.Fast),
        (0 < k -> m < n -> k * m < k * n)%nat0_fast.
  {
    intros k m n h l.
    match &k with | | c end.
    - mutatis mutandis in &h.
      ex (Nat0.order.strict.irreflexivity _ &h) quodlibet.
    - mutatis mutandis in &l |- *.
      let proof facto := Nat0.multiplication.left.order.strict.monotonicity
        (Nat.Fast.convert.into.nat &c) (Nat0.Fast.convert.into.nat0 &m)
        (Nat0.Fast.convert.into.nat0 &n) &l.
      ipso facto.
  }
  lemma positive_order_positivity
    : forall (x : Nat.Fast), (0 < Nat0.Fast.Positive x)%nat0_fast.
  {
    intro x.
    mutatis mutandis in |- *.
    ipso (Nat0.positive.order.positivity (Nat.Fast.convert.into.nat &x)).
  }
  lemma nat_fast_addition_doubling : forall (b : Nat.Fast), (b + b = b :: 0)%nat_fast.
  {
    intro b.
    mutatis mutandis in |- *.
    quod idem est.
  }
  lemma nat_fast_exponentiation_doubling
    : forall (l : Nat.Fast),
        ((Nat.Fast.Unity :: 0) ^ (++ l) = ((Nat.Fast.Unity :: 0) ^ l) :: 0)%nat_fast.
  {
    intro l.
    mutatis mutandis in |- *.
    quod idem est.
  }
  intros a d e.
  match (leading.bounds &a &d &e (round.exponent &a &d &e) (refl _)) with | lower upper end.
  let proof s
    := value.scaling a &d (e - round.quantum &a &d &e)%b (round.quantum &a &d &e).
  leibniz (&signed_addition_inversion_subtraction &e (round.quantum &a &d &e)) in &s.
  leibniz &s in &lower, &upper.
  let x := (Nat0.Fast.Positive (scale (e - round.quantum &a &d &e)%b) * a)%nat0_fast
    in &lower, &upper |- *.
  let y := (scale (Bin.Signed.negate (e - round.quantum &a &d &e)%b) * &d)%nat_fast
    in &lower, &upper |- *.
  let proof x := &x.
  let proof y := &y.
  match (Nat0.Fast.multiplication.identity &x) with | _ xunit end.
  match (Nat0.Fast.multiplication.identity (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast))
    with | _ punit end.
  match
    (Nat0.Fast.multiplication.identity
      (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast))
    with | _ tunit end.
  match (rounding.quantum &a &d &e) with | normal | subnormal end.
  - match &normal with | k bound end.
    let proof at_e
      := value.scaling
        1%nat0_fast Nat.Fast.Unity F.width.significand.trailing (round.quantum &a &d &e).
    leibniz
      &k,
      (Bin.Signed.addition.commutativity
        F.width.significand.trailing
        (round.exponent &a &d &e - F.width.significand.trailing)%b),
      (&signed_addition_inversion_subtraction
        (round.exponent &a &d &e) F.width.significand.trailing)
      in &at_e.
    lemma sum
      : (F.precision + (round.exponent &a &d &e - F.width.significand.trailing))%b
        = (round.exponent &a &d &e + 1)%b.
    {
      leibniz
        (Bin.Signed.addition.commutativity
          F.precision (round.exponent &a &d &e - F.width.significand.trailing)%b),
        <- rounding.precision,
        <- (Bin.Signed.addition.associativity
          (round.exponent &a &d &e - F.width.significand.trailing)%b
          F.width.significand.trailing 1%b),
        (&signed_addition_inversion_subtraction
          (round.exponent &a &d &e) F.width.significand.trailing)
        in |- *.
      quod idem est.
    }
    let proof at_e1
      := value.scaling 1%nat0_fast Nat.Fast.Unity F.precision (round.quantum &a &d &e).
    leibniz &k, &sum in &at_e1.
    leibniz &k in &lower, &upper |- *.
    leibniz &at_e in &lower.
    leibniz &at_e1 in &upper.
    divide et impera.
    + let proof u
        : (&x * Nat0.Fast.Positive Nat.Fast.Unity
          < (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast * 1%nat0_fast)
            * Nat0.Fast.Positive &y)%nat0_fast
        := modus aequans (value.order _ _ _ _ _), &upper.
      leibniz &xunit, &punit in &u.
      ipso &u.
    + simpl Rational.LessThanOrEqualTo, Closure.Reflexive.T in &lower.
      simpl Nat0.Fast.LessThanOrEqualTo, Closure.Reflexive.T in |- *.
      match &lower with | same | below end.
      * let proof l
          : ((Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast * 1%nat0_fast)
              * Nat0.Fast.Positive &y
            = &x * Nat0.Fast.Positive Nat.Fast.Unity)%nat0_fast
          := modus aequans (value.equality _ _ _ _ _), &same.
        leibniz &xunit, &tunit in &l.
        ipso (disjoin _, (disjoin &l, _)).
      * let proof l
          : ((Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast * 1%nat0_fast)
              * Nat0.Fast.Positive &y
            < &x * Nat0.Fast.Positive Nat.Fast.Unity)%nat0_fast
          := modus aequans (value.order _ _ _ _ _), &below.
        leibniz &xunit, &tunit in &l.
        ipso (disjoin _, (disjoin _, &l)).
  - match &subnormal with | k bound end.
    divide et impera.
    + let proof step
        := modus aequans
          (&signed_order_incrementation_specification
            (round.exponent &a &d &e - F.width.significand.trailing)%b
            (F.exponent.minimum - F.width.significand.trailing)%b),
          &bound.
      let proof shifted
        := &signed_addition_order_monotonicity F.width.significand.trailing _ _ &step.
      leibniz
        <- (Bin.Signed.addition.associativity
          F.width.significand.trailing
          (round.exponent &a &d &e - F.width.significand.trailing)%b
          (Bin.Signed.Positive Nat.Fast.Unity)),
        (Bin.Signed.addition.commutativity
          F.width.significand.trailing
          (round.exponent &a &d &e - F.width.significand.trailing)%b),
        (&signed_addition_inversion_subtraction
          (round.exponent &a &d &e) F.width.significand.trailing),
        <- &k
        in &shifted.
      let proof rising := value.monotonicity _ _ &shifted.
      let proof at_k
        := value.scaling
          1%nat0_fast Nat.Fast.Unity F.width.significand.trailing (round.quantum &a &d &e).
      leibniz &at_k in &rising.
      let proof below := Closure.Reflexive.right.absorption &upper &rising.
      let proof u
        : (&x * Nat0.Fast.Positive Nat.Fast.Unity
          < (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast * 1%nat0_fast)
            * Nat0.Fast.Positive &y)%nat0_fast
        := modus aequans (value.order _ _ _ _ _), &below.
      leibniz &xunit, &tunit in &u.
      lemma twice
        : (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast
          < Nat0.Fast.Positive (10 ^ F.precision)%nat_fast)%nat0_fast.
      {
        leibniz F.precision.specification, (&nat_fast_exponentiation_doubling F.width.significand.trailing) in |- *.
        simpl Nat0.Fast.LessThan in |- *.
        exists (10 ^ F.width.significand.trailing)%nat_fast.
        let proof two := &nat_fast_addition_doubling (10 ^ F.width.significand.trailing)%nat_fast.
        ipso (congru Nat0.Fast.Positive, &two).
      }
      let proof wider
        := &multiplication_left_order_strict_monotonicity
          (Nat0.Fast.Positive &y) _ _ (&positive_order_positivity &y) &twice.
      leibniz
        (Nat0.Fast.multiplication.commutativity
          (Nat0.Fast.Positive &y)
          (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)),
        (Nat0.Fast.multiplication.commutativity
          (Nat0.Fast.Positive &y) (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast))
        in &wider.
      ipso (Nat0.Fast.order.strict.transitivity &u &wider).
    + ipso (disjoin &k, _).
Qed.

(* [2^p] is twice [2^(p - 1)]. *)
(* IEEE754.Laws.rounding.binade *)
Local Lemma binade
  : (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast
    = Nat0.Fast.Positive 10%nat_fast
      * Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast.
Proof.
  lemma nat_fast_exponentiation_doubling
    : forall (l : Nat.Fast),
        ((Nat.Fast.Unity :: 0) ^ (++ l) = ((Nat.Fast.Unity :: 0) ^ l) :: 0)%nat_fast.
  {
    intro l.
    mutatis mutandis in |- *.
    quod idem est.
  }
  leibniz F.precision.specification, (&nat_fast_exponentiation_doubling F.width.significand.trailing) in |- *.
  quod idem est.
Qed.

(* The least exponent is at most the largest. *)
(* IEEE754.Laws.rounding.span *)
Local Lemma span
  : (F.exponent.minimum - F.width.significand.trailing
    <= F.exponent.maximum - F.width.significand.trailing)%b.
Proof.
  lemma signed_addition_inversion_subtraction
    : forall (x : Bin.Signed) (y : Bin.Signed), ((x - y) + y = x)%b.
  {
    intros x y.
    mutatis mutandis in |- *.
    let proof facto := Integer.addition.inversion.subtraction
      (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y).
    ipso facto.
  }
  lemma signed_addition_order_strict_monotonicity
    : forall (x : Bin.Signed) (y : Bin.Signed) (z : Bin.Signed), (y < z -> x + y < x + z)%b.
  {
    intros x y z h.
    mutatis mutandis in &h |- *.
    let proof facto := Integer.addition.order.strict.monotonicity
      (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y)
      (Bin.Signed.convert.into.integer &z) &h.
    ipso facto.
  }
  lemma signed_order_embedding_preservation
    : forall (m : Nat0.Fast) (n : Nat0.Fast),
        (m < n)%nat0_fast
        <-> (Bin.Signed.convert.from.nat0.fast m < Bin.Signed.convert.from.nat0.fast n)%b.
  {
    intros m n.
    divide et impera.
    - intro h.
      mutatis mutandis in &h |- *.
      let proof facto := modus aequans
        (Integer.order.embedding.preservation
          (Nat0.Fast.convert.into.nat0 &m) (Nat0.Fast.convert.into.nat0 &n)),
        &h.
      ipso facto.
    - intro h.
      mutatis mutandis in &h |- *.
      let proof facto := modus aequans
        (Integer.order.embedding.preservation
          (Nat0.Fast.convert.into.nat0 &m) (Nat0.Fast.convert.into.nat0 &n)),
        &h.
      ipso facto.
  }
  lemma signed_order_strict_irreflexivity : forall (x : Bin.Signed), ~ (x < x)%b.
  {
    intro x.
    mutatis mutandis in |- *.
    ipso (Integer.order.strict.irreflexivity (Bin.Signed.convert.into.integer &x)).
  }
  lemma signed_order_subtraction_left_monotonicity
    : forall (x : Bin.Signed) (y : Bin.Signed) (z : Bin.Signed), (y < z -> y - x < z - x)%b.
  {
    intros x y z h.
    mutatis mutandis in &h |- *.
    let proof facto := Integer.order.subtraction.left.monotonicity
      (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y)
      (Bin.Signed.convert.into.integer &z) &h.
    ipso facto.
  }
  lemma order_succession
    : forall (m : Nat0.Fast) (n : Nat0.Fast),
        (m < n -> m + (Nat0.Fast.Positive Nat.Fast.Unity) <= n)%nat0_fast.
  {
    intros m n h.
    mutatis mutandis in &h |- *.
    let proof facto := Nat0.order.succession
      (Nat0.Fast.convert.into.nat0 &m) (Nat0.Fast.convert.into.nat0 &n) &h.
    ipso facto.
  }
  lemma positive_order_positivity
    : forall (x : Nat.Fast), (0 < Nat0.Fast.Positive x)%nat0_fast.
  {
    intro x.
    mutatis mutandis in |- *.
    ipso (Nat0.positive.order.positivity (Nat.Fast.convert.into.nat &x)).
  }
  lemma order : (F.exponent.minimum <= F.exponent.maximum)%b.
  {
    leibniz F.exponent.minimum.specification, F.exponent.maximum.specification in |- *.
    simpl Bin.Signed.LessThanOrEqualTo, Closure.Reflexive.T in |- *.
    match
      (Ordered.order.strict.trichotomy (compare := Bin.Signed.compare) (1 - F.bias)%b F.bias)
      with | less | rest end.
    - ipso (disjoin _, &less).
    - match &rest with | same | greater end.
      + ipso (disjoin &same, _).
      + let proof g := &signed_addition_order_strict_monotonicity F.bias _ _ &greater.
        leibniz
          (Bin.Signed.addition.commutativity F.bias (1 - F.bias)%b),
          (&signed_addition_inversion_subtraction 1%b F.bias)
          in &g.
        let proof one
          : (Nat0.Fast.Positive Nat.Fast.Unity
            <= Nat0.Fast.Positive (F.bias + F.bias)%nat_fast)%nat0_fast
          := &order_succession _ _ (&positive_order_positivity (F.bias + F.bias)%nat_fast).
        simpl Nat0.Fast.LessThanOrEqualTo, Closure.Reflexive.T in &one.
        match &one with | equal | below end.
        * let proof e
            : Bin.Signed.convert.from.nat0.fast (Nat0.Fast.Positive Nat.Fast.Unity)
              = Bin.Signed.convert.from.nat0.fast (Nat0.Fast.Positive (F.bias + F.bias)%nat_fast)
            := congru Bin.Signed.convert.from.nat0.fast, &equal.
          let proof e' : 1%b = (F.bias + F.bias)%b := &e.
          leibniz <- &e' in &g.
          ex (&signed_order_strict_irreflexivity _ &g) quodlibet.
        * let proof b
            : (1 < F.bias + F.bias)%b
            := modus aequans (&signed_order_embedding_preservation _ _), &below.
          ex (&signed_order_strict_irreflexivity _ (Bin.Signed.order.strict.transitivity &g &b))
            quodlibet.
  }
  simpl Bin.Signed.LessThanOrEqualTo, Closure.Reflexive.T in &order |- *.
  match &order with | same | less end.
  - leibniz &same in |- *.
    ipso (disjoin (refl _), _).
  - ipso (disjoin _, (&signed_order_subtraction_left_monotonicity _ _ _ &less)).
Qed.

(* What the assertion of a finite representation says of its significand
 * and exponent.
 *)
(* IEEE754.Laws.rounding.unpacking *)
Local Lemma unpacking
  : forall (m : Nat0.Fast) (e : Bin.Signed),
      Assert (Representation.test.bounds.normal m e || Representation.test.bounds.subnormal m e)%bool
      -> (0 < m)%nat0_fast
        /\ (m < Nat0.Fast.Positive (10 ^ F.precision)%nat_fast)%nat0_fast
        /\ (F.exponent.minimum - F.width.significand.trailing <= e)%b
        /\ (e <= F.exponent.maximum - F.width.significand.trailing)%b
        /\ ((Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast <= m)%nat0_fast
          \/ e = (F.exponent.minimum - F.width.significand.trailing)%b).
Proof.
  lemma positive_order_positivity
    : forall (x : Nat.Fast), (0 < Nat0.Fast.Positive x)%nat0_fast.
  {
    intro x.
    mutatis mutandis in |- *.
    ipso (Nat0.positive.order.positivity (Nat.Fast.convert.into.nat &x)).
  }
  lemma nat_fast_addition_doubling : forall (b : Nat.Fast), (b + b = b :: 0)%nat_fast.
  {
    intro b.
    mutatis mutandis in |- *.
    quod idem est.
  }
  intros m e h.
  modus aequans (Assert.disjunction _ _), &h |- cases.
  lemma below
    : (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast
      < Nat0.Fast.Positive (10 ^ F.precision)%nat_fast)%nat0_fast.
  {
    leibniz rounding.binade in |- *.
    simpl Nat0.Fast.LessThan in |- *.
    exists (10 ^ F.width.significand.trailing)%nat_fast.
    let proof two := &nat_fast_addition_doubling (10 ^ F.width.significand.trailing)%nat_fast.
    ipso (congru Nat0.Fast.Positive, &two).
  }
  match &cases with | normal | subnormal end.
  - simpl Representation.test.bounds.normal in &normal.
    modus aequans (Assert.conjunction _ _), &normal |- n1.
    match &n1 with | n2 top end.
    modus aequans (Assert.conjunction _ _), &n2 |- n3.
    match &n3 with | n4 bottom end.
    modus aequans (Assert.conjunction _ _), &n4 |- n5.
    match &n5 with | wide narrow end.
    modus aequans (Assert.specification _), &wide |- wide'.
    modus aequans (Assert.specification _), &narrow |- narrow'.
    modus aequans (Assert.specification _), &bottom |- bottom'.
    modus aequans (Assert.specification _), &top |- top'.
    modus aequans (Ordered.order.reflection (compare := Nat0.Fast.compare) _ _), &wide' |- w.
    modus aequans
      (Ordered.order.strict.reflection (compare := Nat0.Fast.compare) _ _), &narrow' |- n.
    modus aequans (Ordered.order.reflection (compare := Bin.Signed.compare) _ _), &bottom' |- b.
    modus aequans (Ordered.order.reflection (compare := Bin.Signed.compare) _ _), &top' |- t.
    ipso
      (conjoin
        (Closure.Reflexive.right.absorption (&positive_order_positivity _) &w),
        (conjoin &n, (conjoin &b, (conjoin &t, (disjoin &w, _))))).
  - simpl Representation.test.bounds.subnormal in &subnormal.
    modus aequans (Assert.conjunction _ _), &subnormal |- s1.
    match &s1 with | s2 same end.
    modus aequans (Assert.conjunction _ _), &s2 |- s3.
    match &s3 with | positive narrow end.
    modus aequans (Assert.specification _), &positive |- positive'.
    modus aequans (Assert.specification _), &narrow |- narrow'.
    modus aequans (Assert.specification _), &same |- same'.
    modus aequans
      (Ordered.order.strict.reflection (compare := Nat0.Fast.compare) _ _), &positive' |- p.
    modus aequans
      (Ordered.order.strict.reflection (compare := Nat0.Fast.compare) _ _), &narrow' |- n.
    modus aequans
      (Ordered.comparison.equality.reflection (compare := Bin.Signed.compare) _ _), &same' |- q.
    leibniz &q in |- *.
    ipso
      (conjoin
        &p,
        (conjoin
          (Nat0.Fast.order.strict.transitivity &n &below),
          (conjoin
            (Closure.Reflexive.reflexivity _),
            (conjoin rounding.span, (disjoin _, (refl _)))))).
Qed.

(* The quantum is never below the least exponent. *)
(* IEEE754.Laws.rounding.floor *)
Local Lemma floor
  : forall (a : Nat.Fast) (d : Nat.Fast) (e : Bin.Signed),
      (F.exponent.minimum - F.width.significand.trailing <= round.quantum a d e)%b.
Proof.
  intros a d e.
  match (rounding.quantum &a &d &e) with | normal | subnormal end.
  - match &normal with | k bound end.
    leibniz &k in |- *.
    ipso &bound.
  - match &subnormal with | k _ end.
    leibniz &k in |- *.
    ipso (Closure.Reflexive.reflexivity _).
Qed.

(* A significand and exponent that pass the test are encoded as they are. *)
(* IEEE754.Laws.rounding.encoding *)
Local Lemma encoding
  : forall (s : Bit) (m : Nat0.Fast) (k : Bin.Signed)
      (h : Assert (Representation.test.bounds.normal m k || Representation.test.bounds.subnormal m k)%bool),
      round.representation s m k = Representation.Finite s m k h.
Proof.
  lemma order_strict_irreflexivity : forall (n : Nat0.Fast), ~ (n < n)%nat0_fast.
  {
    intro n.
    mutatis mutandis in |- *.
    ipso (Nat0.order.strict.irreflexivity (Nat0.Fast.convert.into.nat0 &n)).
  }
  intros s m k h.
  match (rounding.unpacking &m &k &h) with | positive rest end.
  match &rest with | narrow rest1 end.
  match &rest1 with | _ rest2 end.
  match &rest2 with | top _ end.
  let proof lt
    := modus aequans
      (Ordered.order.strict.reflection (compare := Nat0.Fast.compare)
        &m (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast)),
      &narrow.
  let proof le
    := modus aequans
      (Ordered.order.reflection (compare := Bin.Signed.compare)
        &k (F.exponent.maximum - F.width.significand.trailing)%b),
      &top.
  lemma unfolded
    : round.representation &s &m &k
      = match &m with
        | Nat0.Fast.Zero       => Representation.Zero &s
        | Nat0.Fast.Positive _ =>
            match
              Bin.Signed.less_than_or_equal_to
                &k (F.exponent.maximum - F.width.significand.trailing)%b
            with
            | true  =>
                Option.unwrap.or (Representation.Infinity &s)
                  (Assert.guard
                    (Representation.test.bounds.normal &m &k || Representation.test.bounds.subnormal &m &k)%bool
                    (Representation.Finite &s &m &k))
            | false => Representation.Infinity &s
            end
        end.
  {
    simpl round.representation in |- *.
    leibniz &lt in |- *.
    quod idem est.
  }
  leibniz &unfolded, &le in |- *.
  match &m with | | mm end.
  - ex (&order_strict_irreflexivity _ &positive) quodlibet.
  - leibniz
      (Assert.guarding.evaluation _ (Representation.Finite &s (Nat0.Fast.Positive &mm) &k) &h)
      in |- *.
    quod idem est.
Qed.

(* A positive significand past the largest exponent is an infinity, carried
 * or not.
 *)
(* IEEE754.Laws.rounding.infinity *)
Local Lemma infinity
  : forall (s : Bit) (m : Nat0.Fast) (k : Bin.Signed),
      (0 < m)%nat0_fast
      -> (F.exponent.maximum - F.width.significand.trailing <= k)%b
      -> (m = Nat0.Fast.Positive (10 ^ F.precision)%nat_fast
        \/ (F.exponent.maximum - F.width.significand.trailing < k)%b)
      -> round.representation s m k = Representation.Infinity s.
Proof.
  lemma signed_order_incrementation_extensivity
    : forall (x : Bin.Signed), (x < x + (Bin.Signed.Positive Nat.Fast.Unity))%b.
  {
    intro x.
    mutatis mutandis in |- *.
    ipso (Integer.order.incrementation.extensivity (Bin.Signed.convert.into.integer &x)).
  }
  lemma order_strict_irreflexivity : forall (n : Nat0.Fast), ~ (n < n)%nat0_fast.
  {
    intro n.
    mutatis mutandis in |- *.
    ipso (Nat0.order.strict.irreflexivity (Nat0.Fast.convert.into.nat0 &n)).
  }
  intros s m k p h c.
  match (Nat0.Fast.less_than &m (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast))
    with | | end |- lt.
  - match &m with | | mm end.
    + ex (&order_strict_irreflexivity _ &p) quodlibet.
    + lemma unfolded
        : round.representation &s (Nat0.Fast.Positive &mm) &k
          = match
              Bin.Signed.less_than_or_equal_to
                &k (F.exponent.maximum - F.width.significand.trailing)%b
            with
            | true  =>
                Option.unwrap.or (Representation.Infinity &s)
                  (Assert.guard
                    (Representation.test.bounds.normal (Nat0.Fast.Positive &mm) &k
                      || Representation.test.bounds.subnormal (Nat0.Fast.Positive &mm) &k)%bool
                    (Representation.Finite &s (Nat0.Fast.Positive &mm) &k))
            | false => Representation.Infinity &s
            end.
      {
        simpl round.representation in |- *.
        leibniz &lt in |- *.
        quod idem est.
      }
      match &c with | equal | above end.
      * leibniz &equal in &lt.
        let proof l
          := modus aequans
            (Ordered.order.strict.reflection (compare := Nat0.Fast.compare) _ _), &lt.
        ex (&order_strict_irreflexivity _ &l) quodlibet.
      * let proof le
          := modus aequans
            (Ordered.order.refutation (compare := Bin.Signed.compare)
              &k (F.exponent.maximum - F.width.significand.trailing)%b),
            &above.
        leibniz &unfolded, &le in |- *.
        quod idem est.
  - lemma unfolded
      : round.representation &s &m &k
        = match
            Bin.Signed.less_than_or_equal_to
              (&k + 1)%b (F.exponent.maximum - F.width.significand.trailing)%b
          with
          | true  =>
              Option.unwrap.or (Representation.Infinity &s)
                (Assert.guard
                  (Representation.test.bounds.normal
                    (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
                    (&k + 1)%b
                    || Representation.test.bounds.subnormal
                      (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
                      (&k + 1)%b)%bool
                  (Representation.Finite
                    &s (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
                    (&k + 1)%b))
          | false => Representation.Infinity &s
          end.
    {
      simpl round.representation in |- *.
      leibniz &lt in |- *.
      quod idem est.
    }
    let proof next
      := Closure.Reflexive.left.absorption &h (&signed_order_incrementation_extensivity &k).
    let proof le
      := modus aequans
        (Ordered.order.refutation (compare := Bin.Signed.compare)
          (&k + 1)%b (F.exponent.maximum - F.width.significand.trailing)%b),
        &next.
    leibniz &unfolded, &le in |- *.
    quod idem est.
Qed.

(* The exponent [emax - p] of the threshold is one below the largest
 * exponent of a least significant bit.
 *)
(* IEEE754.Laws.rounding.halfway *)
Local Lemma halfway
  : (F.exponent.maximum - F.precision)%b
    = (Bin.Signed.negate 1 + (F.exponent.maximum - F.width.significand.trailing))%b.
Proof.
  lemma signed_negation_additivity
    : forall (x : Bin.Signed) (y : Bin.Signed),
        Bin.Signed.negate (x + y)%b = (Bin.Signed.negate x + Bin.Signed.negate y)%b.
  {
    intros x y.
    mutatis mutandis in |- *.
    let proof facto := Integer.negation.additivity
      (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y).
    ipso facto.
  }
  lemma signed_subtraction_specification
    : forall (x : Bin.Signed) (y : Bin.Signed), (x - y = x + Bin.Signed.negate y)%b.
  {
    intros x y.
    mutatis mutandis in |- *.
    let proof facto := Integer.subtraction.specification
      (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y).
    ipso facto.
  }
  leibniz
    <- rounding.precision,
    (&signed_subtraction_specification
      F.exponent.maximum (F.width.significand.trailing + 1)%b),
    (&signed_negation_additivity F.width.significand.trailing 1%b),
    <- (Bin.Signed.addition.associativity
      F.exponent.maximum (Bin.Signed.negate F.width.significand.trailing)
      (Bin.Signed.negate 1%b)),
    (Bin.Signed.addition.commutativity
      (F.exponent.maximum + Bin.Signed.negate F.width.significand.trailing)%b
      (Bin.Signed.negate 1%b)),
    <- (&signed_subtraction_specification F.exponent.maximum F.width.significand.trailing)
    in |- *.
  quod idem est.
Qed.

(* The numerator [2^(p + 1) - 1] of the threshold, one below [2 * 2^p] and
 * at least [2^p].
 *)
(* IEEE754.Laws.rounding.threshold *)
Local Lemma threshold
  : (1%nat0_fast
      + Nat0.Fast.sub.saturating (Nat0.Fast.Positive ((10 ^ F.precision) :: 0)%nat_fast) 1%nat0_fast
    = Nat0.Fast.Positive 10%nat_fast * Nat0.Fast.Positive (10 ^ F.precision)%nat_fast)%nat0_fast
    /\ (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast
      <= Nat0.Fast.sub.saturating
          (Nat0.Fast.Positive ((10 ^ F.precision) :: 0)%nat_fast) 1%nat0_fast)%nat0_fast.
Proof.
  lemma addition_order_accumulation
    : forall (a : Nat0.Fast) (b : Nat0.Fast) (c : Nat0.Fast) (d : Nat0.Fast),
        (a <= c -> b <= d -> a + b <= c + d)%nat0_fast.
  {
    intros a b c d h k.
    mutatis mutandis in &h, &k |- *.
    let proof facto := Nat0.addition.order.accumulation
      (Nat0.Fast.convert.into.nat0 &a) (Nat0.Fast.convert.into.nat0 &b)
      (Nat0.Fast.convert.into.nat0 &c) (Nat0.Fast.convert.into.nat0 &d) &h &k.
    ipso facto.
  }
  lemma addition_order_cancellation
    : forall (k : Nat0.Fast) (m : Nat0.Fast) (n : Nat0.Fast), (k + m <= k + n -> m <= n)%nat0_fast.
  {
    intros k m n h.
    mutatis mutandis in &h |- *.
    let proof facto := Nat0.addition.order.cancellation
      (Nat0.Fast.convert.into.nat0 &k) (Nat0.Fast.convert.into.nat0 &m)
      (Nat0.Fast.convert.into.nat0 &n) &h.
    ipso facto.
  }
  lemma order_succession
    : forall (m : Nat0.Fast) (n : Nat0.Fast),
        (m < n -> m + (Nat0.Fast.Positive Nat.Fast.Unity) <= n)%nat0_fast.
  {
    intros m n h.
    mutatis mutandis in &h |- *.
    let proof facto := Nat0.order.succession
      (Nat0.Fast.convert.into.nat0 &m) (Nat0.Fast.convert.into.nat0 &n) &h.
    ipso facto.
  }
  lemma positive_order_positivity
    : forall (x : Nat.Fast), (0 < Nat0.Fast.Positive x)%nat0_fast.
  {
    intro x.
    mutatis mutandis in |- *.
    ipso (Nat0.positive.order.positivity (Nat.Fast.convert.into.nat &x)).
  }
  lemma subtraction_saturating_specification
    : forall (m : Nat0.Fast) (n : Nat0.Fast),
        (n <= m)%nat0_fast -> (n + Nat0.Fast.sub.saturating m n = m)%nat0_fast.
  {
    intros m n h.
    mutatis mutandis in &h |- *.
    ipso (Nat0.subtraction.saturating.specification &h).
  }
  lemma nat_fast_addition_doubling : forall (b : Nat.Fast), (b + b = b :: 0)%nat_fast.
  {
    intro b.
    mutatis mutandis in |- *.
    quod idem est.
  }
  let proof one
    : (1%nat0_fast <= Nat0.Fast.Positive ((10 ^ F.precision) :: 0)%nat_fast)%nat0_fast
    := &order_succession _ _ (&positive_order_positivity ((10 ^ F.precision) :: 0)%nat_fast).
  let proof whole := &subtraction_saturating_specification _ _ &one.
  divide et impera.
  - ipso &whole.
  - let proof low
      : (1%nat0_fast <= Nat0.Fast.Positive (10 ^ F.precision)%nat_fast)%nat0_fast
      := &order_succession _ _ (&positive_order_positivity (10 ^ F.precision)%nat_fast).
    let proof sum
      := &addition_order_accumulation _ _ _ _
        &low (Closure.Reflexive.reflexivity (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast)).
    let proof two
      : (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast
          + Nat0.Fast.Positive (10 ^ F.precision)%nat_fast
        = Nat0.Fast.Positive ((10 ^ F.precision) :: 0)%nat_fast)%nat0_fast
      := congru Nat0.Fast.Positive, (&nat_fast_addition_doubling (10 ^ F.precision)%nat_fast).
    leibniz &two, <- &whole in &sum.
    ipso (&addition_order_cancellation _ _ _ &sum).
Qed.

(* A value at or past the threshold [(2^(p + 1) - 1) * 2^(emax - p)] rounds
 * to the infinity of its sign, at a tie rule that goes up from [2^p - 1].
 *)
(* IEEE754.Laws.rounding.saturation *)
Local Lemma saturation
  : forall (up : Nat0.Fast -> Bool),
      (forall (q : Nat0.Fast),
        (++ q)%nat0_fast = Nat0.Fast.Positive (10 ^ F.precision)%nat_fast -> up q = true)
      -> forall (s : Bit) (a : Nat.Fast) (d : Nat.Fast) (e : Bin.Signed),
            (value 0%bit
              (Nat0.Fast.sub.saturating
                (Nat0.Fast.Positive ((10 ^ F.precision) :: 0)%nat_fast) 1%nat0_fast)
              Nat.Fast.Unity (F.exponent.maximum - F.precision)%b
            <= value 0%bit a d e)%q
            -> round.nearest up s a d e = Representation.Infinity s.
Proof.
  lemma signed_addition_inversion_subtraction
    : forall (x : Bin.Signed) (y : Bin.Signed), ((x - y) + y = x)%b.
  {
    intros x y.
    mutatis mutandis in |- *.
    let proof facto := Integer.addition.inversion.subtraction
      (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y).
    ipso facto.
  }
  lemma signed_addition_left_identity : forall (x : Bin.Signed), (0 + x = x)%b.
  {
    intro x.
    mutatis mutandis in |- *.
    ipso (Integer.addition.left.identity (Bin.Signed.convert.into.integer &x)).
  }
  lemma signed_addition_left_inverse : forall (x : Bin.Signed), (Bin.Signed.negate x + x = 0)%b.
  {
    intro x.
    mutatis mutandis in |- *.
    ipso (Integer.addition.left.inverse (Bin.Signed.convert.into.integer &x)).
  }
  lemma signed_addition_order_monotonicity
    : forall (x : Bin.Signed) (y : Bin.Signed) (z : Bin.Signed), (y <= z -> x + y <= x + z)%b.
  {
    intros x y z h.
    mutatis mutandis in &h |- *.
    let proof facto := Integer.addition.order.monotonicity
      (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y)
      (Bin.Signed.convert.into.integer &z) &h.
    ipso facto.
  }
  lemma signed_order_incrementation_specification
    : forall (x : Bin.Signed) (y : Bin.Signed),
        (x < y <-> x + (Bin.Signed.Positive Nat.Fast.Unity) <= y)%b.
  {
    intros x y.
    divide et impera.
    - intro h.
      mutatis mutandis in &h |- *.
      let proof facto := modus aequans
        (Integer.order.incrementation.specification
          (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y)),
        &h.
      ipso facto.
    - intro h.
      mutatis mutandis in &h |- *.
      let proof facto := modus aequans
        (Integer.order.incrementation.specification
          (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y)),
        &h.
      ipso facto.
  }
  lemma signed_order_strict_irreflexivity : forall (x : Bin.Signed), ~ (x < x)%b.
  {
    intro x.
    mutatis mutandis in |- *.
    ipso (Integer.order.strict.irreflexivity (Bin.Signed.convert.into.integer &x)).
  }
  lemma signed_order_subtraction_nonnegativity
    : forall (x : Bin.Signed) (y : Bin.Signed), (x <= y <-> 0 <= y - x)%b.
  {
    intros x y.
    divide et impera.
    - intro h.
      mutatis mutandis in &h |- *.
      let proof facto := modus aequans
        (Integer.order.subtraction.nonnegativity
          (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y)),
        &h.
      ipso facto.
    - intro h.
      mutatis mutandis in &h |- *.
      let proof facto := modus aequans
        (Integer.order.subtraction.nonnegativity
          (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y)),
        &h.
      ipso facto.
  }
  lemma addition_order_cancellation
    : forall (k : Nat0.Fast) (m : Nat0.Fast) (n : Nat0.Fast), (k + m <= k + n -> m <= n)%nat0_fast.
  {
    intros k m n h.
    mutatis mutandis in &h |- *.
    let proof facto := Nat0.addition.order.cancellation
      (Nat0.Fast.convert.into.nat0 &k) (Nat0.Fast.convert.into.nat0 &m)
      (Nat0.Fast.convert.into.nat0 &n) &h.
    ipso facto.
  }
  lemma addition_order_strict_monotonicity
    : forall (a : Nat0.Fast) (b : Nat0.Fast) (c : Nat0.Fast) (d : Nat0.Fast),
        (a <= c -> b < d -> a + b < c + d)%nat0_fast.
  {
    intros a b c d h k.
    mutatis mutandis in &h, &k |- *.
    let proof right
      := Nat0.addition.order.strict.monotonicity
          (Nat0.Fast.convert.into.nat0 &a) (Nat0.Fast.convert.into.nat0 &b)
          (Nat0.Fast.convert.into.nat0 &d) &k.
    let proof left
      := Nat0.addition.order.monotonicity
          (Nat0.Fast.convert.into.nat0 &d) (Nat0.Fast.convert.into.nat0 &a)
          (Nat0.Fast.convert.into.nat0 &c) &h.
    leibniz
      (Nat0.addition.commutativity
        (Nat0.Fast.convert.into.nat0 &d) (Nat0.Fast.convert.into.nat0 &a)),
      (Nat0.addition.commutativity
        (Nat0.Fast.convert.into.nat0 &d) (Nat0.Fast.convert.into.nat0 &c))
      in &left.
    ipso (Closure.Reflexive.right.absorption &right &left).
  }
  lemma addition_right_order_extensivity
    : forall (m : Nat0.Fast) (n : Nat0.Fast), (n <= m + n)%nat0_fast.
  {
    intros m n.
    mutatis mutandis in |- *.
    let proof facto := Nat0.addition.right.order.extensivity
      (Nat0.Fast.convert.into.nat0 &m) (Nat0.Fast.convert.into.nat0 &n).
    ipso facto.
  }
  lemma division_characterization
    : forall (m : Nat0.Fast) (n : Nat0.Fast) (d : Nat.Fast),
        (m * (Nat0.Fast.Positive d) <= n <-> m <= n /. d)%nat0_fast.
  {
    intros m n d.
    divide et impera.
    - intro h.
      mutatis mutandis in &h |- *.
      let proof facto := modus aequans
        (Nat0.division.characterization
          (Nat0.Fast.convert.into.nat0 &m) (Nat0.Fast.convert.into.nat0 &n)
          (Nat.Fast.convert.into.nat &d)),
        &h.
      ipso facto.
    - intro h.
      mutatis mutandis in &h |- *.
      let proof facto := modus aequans
        (Nat0.division.characterization
          (Nat0.Fast.convert.into.nat0 &m) (Nat0.Fast.convert.into.nat0 &n)
          (Nat.Fast.convert.into.nat &d)),
        &h.
      ipso facto.
  }
  lemma division_specification
    : forall (n : Nat0.Fast) (d : Nat.Fast),
        (((n /. d) * (Nat0.Fast.Positive d)) + (n %. d) = n
        /\ (n %. d) < Nat0.Fast.Positive d)%nat0_fast.
  {
    intros n d.
    match
      (Nat0.division.specification (Nat0.Fast.convert.into.nat0 &n) (Nat.Fast.convert.into.nat &d))
      with | e l end.
    divide et impera.
    - mutatis mutandis in |- *.
      ipso &e.
    - mutatis mutandis in |- *.
      ipso &l.
  }
  lemma incrementation_order_positivity : forall (n : Nat0.Fast), (0 < ++ n)%nat0_fast.
  {
    intro n.
    mutatis mutandis in |- *.
    ipso (Nat0.incrementation.order.positivity (Nat0.Fast.convert.into.nat0 &n)).
  }
  lemma incrementation_specification
    : forall (n : Nat0.Fast), ((++ n) = n + (Nat0.Fast.Positive Nat.Fast.Unity))%nat0_fast.
  {
    intro n.
    mutatis mutandis in |- *.
    leibniz
      (Nat0.incrementation.specification (Nat0.Fast.convert.into.nat0 &n)),
      (Nat0.addition.commutativity (Nat0.Positive Nat.One) (Nat0.Fast.convert.into.nat0 &n))
      in |- *.
    quod idem est.
  }
  lemma multiplication_left_doubling
    : forall (n : Nat0.Fast), ((Nat0.Fast.Positive 10%nat_fast) * n = n + n)%nat0_fast.
  {
    intro n.
    mutatis mutandis in |- *.
    ipso (Nat0.multiplication.left.doubling (Nat0.Fast.convert.into.nat0 &n)).
  }
  lemma multiplication_left_order_cancellation
    : forall (k : Nat0.Fast) (m : Nat0.Fast) (n : Nat0.Fast),
        (0 < k -> k * m <= k * n -> m <= n)%nat0_fast.
  {
    intros k m n h l.
    mutatis mutandis in &h, &l |- *.
    let proof facto := Nat0.multiplication.left.order.cancellation
      (Nat0.Fast.convert.into.nat0 &k) (Nat0.Fast.convert.into.nat0 &m)
      (Nat0.Fast.convert.into.nat0 &n) &h &l.
    ipso facto.
  }
  lemma multiplication_left_order_monotonicity
    : forall (k : Nat0.Fast) (m : Nat0.Fast) (n : Nat0.Fast), (m <= n -> k * m <= k * n)%nat0_fast.
  {
    intros k m n h.
    mutatis mutandis in &h |- *.
    let proof facto := Nat0.multiplication.left.order.monotonicity
      (Nat0.Fast.convert.into.nat0 &k) (Nat0.Fast.convert.into.nat0 &m)
      (Nat0.Fast.convert.into.nat0 &n) &h.
    ipso facto.
  }
  lemma multiplication_left_order_strict_cancellation
    : forall (k : Nat0.Fast) (m : Nat0.Fast) (n : Nat0.Fast), (k * m < k * n -> m < n)%nat0_fast.
  {
    intros k m n l.
    mutatis mutandis in &l |- *.
    let proof facto := Nat0.multiplication.left.order.strict.cancellation
      (Nat0.Fast.convert.into.nat0 &k) (Nat0.Fast.convert.into.nat0 &m)
      (Nat0.Fast.convert.into.nat0 &n) &l.
    ipso facto.
  }
  lemma multiplication_left_order_strict_monotonicity
    : forall (k : Nat0.Fast) (m : Nat0.Fast) (n : Nat0.Fast),
        (0 < k -> m < n -> k * m < k * n)%nat0_fast.
  {
    intros k m n h l.
    match &k with | | c end.
    - mutatis mutandis in &h.
      ex (Nat0.order.strict.irreflexivity _ &h) quodlibet.
    - mutatis mutandis in &l |- *.
      let proof facto := Nat0.multiplication.left.order.strict.monotonicity
        (Nat.Fast.convert.into.nat &c) (Nat0.Fast.convert.into.nat0 &m)
        (Nat0.Fast.convert.into.nat0 &n) &l.
      ipso facto.
  }
  lemma order_strict_irreflexivity : forall (n : Nat0.Fast), ~ (n < n)%nat0_fast.
  {
    intro n.
    mutatis mutandis in |- *.
    ipso (Nat0.order.strict.irreflexivity (Nat0.Fast.convert.into.nat0 &n)).
  }
  lemma order_succession
    : forall (m : Nat0.Fast) (n : Nat0.Fast),
        (m < n -> m + (Nat0.Fast.Positive Nat.Fast.Unity) <= n)%nat0_fast.
  {
    intros m n h.
    mutatis mutandis in &h |- *.
    let proof facto := Nat0.order.succession
      (Nat0.Fast.convert.into.nat0 &m) (Nat0.Fast.convert.into.nat0 &n) &h.
    ipso facto.
  }
  lemma positive_order_positivity
    : forall (x : Nat.Fast), (0 < Nat0.Fast.Positive x)%nat0_fast.
  {
    intro x.
    mutatis mutandis in |- *.
    ipso (Nat0.positive.order.positivity (Nat.Fast.convert.into.nat &x)).
  }
  intros up tie s a d e h.
  simpl round.nearest in |- *.
  match (rounding.range &a &d &e) with | upper lower end.
  let proof floor := rounding.floor &a &d &e.
  let proof sa
    := value.scaling a &d (e - round.quantum &a &d &e)%b (round.quantum &a &d &e).
  leibniz (&signed_addition_inversion_subtraction &e (round.quantum &a &d &e)) in &sa.
  leibniz &sa in &h.
  let k := round.quantum &a &d &e in &upper, &lower, &floor, &h |- *.
  let proof k := &k.
  simpl round.quotient, round.division in |- *.
  let x := (scale (&e - &k)%b * &a)%nat_fast in |- *.
  let y := (scale (Bin.Signed.negate (&e - &k)%b) * &d)%nat_fast in |- *.
  let proof upper
    : (Nat0.Fast.Positive &x
      < Nat0.Fast.Positive (10 ^ F.precision)%nat_fast * Nat0.Fast.Positive &y)%nat0_fast
    := &upper.
  let proof lower
    : &k = (F.exponent.minimum - F.width.significand.trailing)%b
      \/ (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast * Nat0.Fast.Positive &y
        <= Nat0.Fast.Positive &x)%nat0_fast
    := &lower.
  let proof h
    : (value 0%bit
        (Nat0.Fast.sub.saturating
          (Nat0.Fast.Positive ((10 ^ F.precision) :: 0)%nat_fast) 1%nat0_fast)
        Nat.Fast.Unity (F.exponent.maximum - F.precision)%b
      <= value 0%bit (Nat0.Fast.Positive &x) &y &k)%q
    := &h.
  let proof x := &x.
  let proof y := &y.
  let T :=
    Nat0.Fast.sub.saturating (Nat0.Fast.Positive ((10 ^ F.precision) :: 0)%nat_fast) 1%nat0_fast
    in &h.
  match rounding.threshold with | succeeded wide end.
  let &T in &succeeded, &wide.
  let proof T := &T.
  match (&division_specification (Nat0.Fast.Positive &x) &y) with | whole small end.
  let q := (Nat0.Fast.Positive &x /. &y)%nat0_fast in &whole |- *.
  let rr := (Nat0.Fast.Positive &x %. &y)%nat0_fast in &whole, &small |- *.
  match
    (Ordered.order.strict.trichotomy (compare := Bin.Signed.compare)
      &k (F.exponent.maximum - F.width.significand.trailing)%b)
    with | before | rest end.
  - lemma below : (&k <= F.exponent.maximum - F.precision)%b.
    {
      let proof step
        := modus aequans
          (&signed_order_incrementation_specification
            &k (F.exponent.maximum - F.width.significand.trailing)%b),
          &before.
      let proof shifted
        := &signed_addition_order_monotonicity (Bin.Signed.negate 1%b) _ _ &step.
      leibniz
        (Bin.Signed.addition.commutativity &k (Bin.Signed.Positive Nat.Fast.Unity)),
        <- (Bin.Signed.addition.associativity
          (Bin.Signed.negate 1%b) (Bin.Signed.Positive Nat.Fast.Unity) &k),
        (&signed_addition_left_inverse (Bin.Signed.Positive Nat.Fast.Unity)),
        (&signed_addition_left_identity &k),
        <- rounding.halfway
        in &shifted.
      ipso &shifted.
    }
    let proof j := modus aequans (&signed_order_subtraction_nonnegativity _ _), &below.
    let proof th
      := value.scaling
        &T Nat.Fast.Unity ((F.exponent.maximum - F.precision) - &k)%b &k.
    leibniz
      (&signed_addition_inversion_subtraction (F.exponent.maximum - F.precision)%b &k),
      (scaling.negation _ &j)
      in &th.
    leibniz &th in &h.
    let proof one
      : (Nat0.Fast.Positive Nat.Fast.Unity
        <= Nat0.Fast.Positive (scale ((F.exponent.maximum - F.precision) - &k)%b))%nat0_fast
      := &order_succession _ _
        (&positive_order_positivity (scale ((F.exponent.maximum - F.precision) - &k)%b)).
    let proof grown
      := &multiplication_left_order_monotonicity &T _ _ &one.
    match (Nat0.Fast.multiplication.identity &T) with | _ tunit end.
    leibniz
      &tunit,
      (Nat0.Fast.multiplication.commutativity
        &T (Nat0.Fast.Positive (scale ((F.exponent.maximum - F.precision) - &k)%b)))
      in &grown.
    let proof chain
      := Closure.Reflexive.transitivity _ _ _
        (&multiplication_left_order_monotonicity (Nat0.Fast.Positive &y) _ _ &wide)
        (&multiplication_left_order_monotonicity (Nat0.Fast.Positive &y) _ _ &grown).
    leibniz
      (Nat0.Fast.multiplication.commutativity
        (Nat0.Fast.Positive &y) (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast)),
      (Nat0.Fast.multiplication.commutativity
        (Nat0.Fast.Positive &y)
        (Nat0.Fast.Positive (scale ((F.exponent.maximum - F.precision) - &k)%b)
          * &T)%nat0_fast)
      in &chain.
    let proof past := Closure.Reflexive.right.absorption &upper &chain.
    match (Nat0.Fast.multiplication.identity (Nat0.Fast.Positive &x)) with | _ xunit end.
    simpl Rational.LessThanOrEqualTo, Closure.Reflexive.T in &h.
    match &h with | same | less end.
    + let proof l
        : ((Nat0.Fast.Positive (scale ((F.exponent.maximum - F.precision) - &k)%b) * &T)
            * Nat0.Fast.Positive &y
          = Nat0.Fast.Positive &x * Nat0.Fast.Positive Nat.Fast.Unity)%nat0_fast
        := modus aequans (value.equality _ _ _ _ _), &same.
      leibniz &xunit in &l.
      leibniz &l in &past.
      ex (&order_strict_irreflexivity _ &past) quodlibet.
    + let proof l
        : ((Nat0.Fast.Positive (scale ((F.exponent.maximum - F.precision) - &k)%b) * &T)
            * Nat0.Fast.Positive &y
          < Nat0.Fast.Positive &x * Nat0.Fast.Positive Nat.Fast.Unity)%nat0_fast
        := modus aequans (value.order _ _ _ _ _), &less.
      leibniz &xunit in &l.
      ex
        (&order_strict_irreflexivity _ (Nat0.Fast.order.strict.transitivity &past &l))
        quodlibet.
  - match &rest with | same | after end.
    + lemma top : (F.exponent.maximum - F.width.significand.trailing <= &k)%b.
      {
        leibniz &same in |- *.
        ipso (Closure.Reflexive.reflexivity _).
      }
      leibniz rounding.halfway, <- &same in &h.
      let proof th := value.scaling &T Nat.Fast.Unity (Bin.Signed.negate 1%b) &k.
      leibniz &th in &h.
      match (Nat0.Fast.multiplication.identity &T) with | tleft _ end.
      lemma hB
        : (&T * Nat0.Fast.Positive &y
          <= Nat0.Fast.Positive &x * Nat0.Fast.Positive 10%nat_fast)%nat0_fast.
      {
        simpl Rational.LessThanOrEqualTo, Closure.Reflexive.T in &h.
        simpl Nat0.Fast.LessThanOrEqualTo, Closure.Reflexive.T in |- *.
        match &h with | equal | less end.
        - let proof l
            : ((Nat0.Fast.Positive Nat.Fast.Unity * &T) * Nat0.Fast.Positive &y
              = Nat0.Fast.Positive &x * Nat0.Fast.Positive 10%nat_fast)%nat0_fast
            := modus aequans (value.equality _ _ _ _ _), &equal.
          leibniz &tleft in &l.
          ipso (disjoin &l, _).
        - let proof l
            : ((Nat0.Fast.Positive Nat.Fast.Unity * &T) * Nat0.Fast.Positive &y
              < Nat0.Fast.Positive &x * Nat0.Fast.Positive 10%nat_fast)%nat0_fast
            := modus aequans (value.order _ _ _ _ _), &less.
          leibniz &tleft in &l.
          ipso (disjoin _, &l).
      }
      let proof extended
        := &addition_right_order_extensivity &rr (&q * Nat0.Fast.Positive &y)%nat0_fast.
      leibniz (Nat0.Fast.addition.commutativity &rr (&q * Nat0.Fast.Positive &y)%nat0_fast), &whole
        in &extended.
      let proof qlow := Closure.Reflexive.left.absorption &extended &upper.
      leibniz
        (Nat0.Fast.multiplication.commutativity &q (Nat0.Fast.Positive &y)),
        (Nat0.Fast.multiplication.commutativity
          (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast) (Nat0.Fast.Positive &y))
        in &qlow.
      let proof qlt := &multiplication_left_order_strict_cancellation _ _ _ &qlow.
      lemma stepped
        : ((++ &q) * Nat0.Fast.Positive &y
          = &q * Nat0.Fast.Positive &y + Nat0.Fast.Positive &y)%nat0_fast.
      {
        match (Nat0.Fast.multiplication.distributivity.over.addition
          (Nat0.Fast.Positive &y) &q (Nat0.Fast.Positive Nat.Fast.Unity)) with | _ right end.
        match (Nat0.Fast.multiplication.identity (Nat0.Fast.Positive &y)) with | yleft _ end.
        leibniz (&incrementation_specification &q), &right, &yleft in |- *.
        quod idem est.
      }
      let proof shy
        := &addition_order_strict_monotonicity
          (&q * Nat0.Fast.Positive &y)%nat0_fast &rr
          (&q * Nat0.Fast.Positive &y)%nat0_fast (Nat0.Fast.Positive &y)
          (Closure.Reflexive.reflexivity _) &small.
      leibniz &whole, <- &stepped in &shy.
      let proof doubled
        := &multiplication_left_order_strict_monotonicity
          (Nat0.Fast.Positive 10%nat_fast) _ _ (&positive_order_positivity 10%nat_fast) &shy.
      leibniz
        <- (Nat0.Fast.multiplication.associativity
          (Nat0.Fast.Positive 10%nat_fast) (++ &q)%nat0_fast (Nat0.Fast.Positive &y))
        in &doubled.
      let proof hB' := &hB.
      leibniz
        (Nat0.Fast.multiplication.commutativity
          (Nat0.Fast.Positive &x) (Nat0.Fast.Positive 10%nat_fast))
        in &hB'.
      let proof tq := Closure.Reflexive.left.absorption &hB' &doubled.
      leibniz
        (Nat0.Fast.multiplication.commutativity &T (Nat0.Fast.Positive &y)),
        (Nat0.Fast.multiplication.commutativity
          (Nat0.Fast.Positive 10%nat_fast * (++ &q))%nat0_fast (Nat0.Fast.Positive &y))
        in &tq.
      let proof tlt := &multiplication_left_order_strict_cancellation _ _ _ &tq.
      let proof tsucc := &order_succession _ _ &tlt.
      leibniz (Nat0.Fast.addition.commutativity &T (Nat0.Fast.Positive Nat.Fast.Unity)), &succeeded
        in &tsucc.
      let proof plow
        := &multiplication_left_order_cancellation _ _ _ (&positive_order_positivity 10%nat_fast) &tsucc.
      let proof phigh := &order_succession _ _ &qlt.
      leibniz <- (&incrementation_specification &q) in &phigh.
      let proof carry := Closure.Reflexive.antisymmetry _ _ &phigh &plow.
      lemma tvalue
        : &T = (Nat0.Fast.Positive 10%nat_fast * &q + Nat0.Fast.Positive Nat.Fast.Unity)%nat0_fast.
      {
        lemma ones
          : (Nat0.Fast.Positive 10%nat_fast * &q + Nat0.Fast.Positive 10%nat_fast
            = (Nat0.Fast.Positive 10%nat_fast * &q + Nat0.Fast.Positive Nat.Fast.Unity)
              + Nat0.Fast.Positive Nat.Fast.Unity)%nat0_fast.
        {
          leibniz
            (Nat0.Fast.addition.associativity
              (Nat0.Fast.Positive 10%nat_fast * &q)%nat0_fast
              (Nat0.Fast.Positive Nat.Fast.Unity) (Nat0.Fast.Positive Nat.Fast.Unity))
            in |- *.
          quod idem est.
        }
        let proof s1 := &succeeded.
        match
          (Nat0.Fast.multiplication.distributivity.over.addition
            (Nat0.Fast.Positive 10%nat_fast) &q (Nat0.Fast.Positive Nat.Fast.Unity))
          with | left _ end.
        match (Nat0.Fast.multiplication.identity (Nat0.Fast.Positive 10%nat_fast))
          with | _ tright end.
        leibniz <- &carry, (&incrementation_specification &q), &left, &tright, &ones in &s1.
        leibniz
          (Nat0.Fast.addition.commutativity
            (Nat0.Fast.Positive 10%nat_fast * &q + Nat0.Fast.Positive Nat.Fast.Unity)%nat0_fast
            (Nat0.Fast.Positive Nat.Fast.Unity))
          in &s1.
        match (Nat0.Fast.addition.cancellativity (Nat0.Fast.Positive Nat.Fast.Unity) &T
          (Nat0.Fast.Positive 10%nat_fast * &q + Nat0.Fast.Positive Nat.Fast.Unity)%nat0_fast)
          with | cancel _ end.
        ipso (&cancel &s1).
      }
      lemma remainder : (Nat0.Fast.Positive &y <= &rr + &rr)%nat0_fast.
      {
        let proof hB'' := &hB'.
        match (Nat0.Fast.multiplication.distributivity.over.addition
          (Nat0.Fast.Positive &y) (Nat0.Fast.Positive 10%nat_fast * &q)%nat0_fast
          (Nat0.Fast.Positive Nat.Fast.Unity)) with | _ right end.
        match (Nat0.Fast.multiplication.identity (Nat0.Fast.Positive &y)) with | yleft _ end.
        match
          (Nat0.Fast.multiplication.distributivity.over.addition
            (Nat0.Fast.Positive 10%nat_fast) (&q * Nat0.Fast.Positive &y)%nat0_fast &rr)
          with | left _ end.
        leibniz
          &tvalue, &right, &yleft, <- &whole, &left,
          (Nat0.Fast.multiplication.associativity
            (Nat0.Fast.Positive 10%nat_fast) &q (Nat0.Fast.Positive &y)),
          (&multiplication_left_doubling &rr)
          in &hB''.
        ipso (&addition_order_cancellation _ _ _ &hB'').
      }
      match (Nat0.Fast.compare (&rr + &rr)%nat0_fast (Nat0.Fast.Positive &y)) with | | | end |- c.
      * let proof l
          := modus aequans
            (Ordered.comparison.strict.specification (compare := Nat0.Fast.compare) _ _), &c.
        ex
          (&order_strict_irreflexivity _ (Closure.Reflexive.left.absorption &remainder &l))
          quodlibet.
      * leibniz (&tie &q &carry), &carry in |- *.
        ipso
          (rounding.infinity &s (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast) &k
            (&positive_order_positivity _) &top (disjoin (refl _), _)).
      * leibniz &carry in |- *.
        ipso
          (rounding.infinity &s (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast) &k
            (&positive_order_positivity _) &top (disjoin (refl _), _)).
    + let proof past := Closure.Reflexive.left.absorption rounding.span &after.
      match &lower with | least | low end.
      * leibniz &least in &past.
        ex (&signed_order_strict_irreflexivity _ &past) quodlibet.
      * let proof qbound
          := modus aequans (&division_characterization _ (Nat0.Fast.Positive &x) &y), &low.
        let proof qpos
          := Closure.Reflexive.right.absorption
            (&positive_order_positivity (10 ^ F.width.significand.trailing)%nat_fast) &qbound.
        let proof top := Closure.Reflexive.inclusion _ _ &after.
        match (Nat0.Fast.compare (&rr + &rr)%nat0_fast (Nat0.Fast.Positive &y)) with | | | end.
        --  ipso (rounding.infinity &s &q &k &qpos &top (disjoin _, &after)).
        --  match (&up &q) with | | end.
            ++  ipso
                  (rounding.infinity &s (++ &q)%nat0_fast &k (&incrementation_order_positivity &q) &top
                    (disjoin _, &after)).
            ++  ipso (rounding.infinity &s &q &k &qpos &top (disjoin _, &after)).
        --  ipso
              (rounding.infinity &s (++ &q)%nat0_fast &k (&incrementation_order_positivity &q) &top
                (disjoin _, &after)).
Qed.

(* The integer [2^p - 1] below [2^p] is odd, so the rule of [ties.even] goes
 * up from it.
 *)
(* IEEE754.Laws.rounding.oddness *)
Local Lemma oddness
  : forall (q : Nat0.Fast),
      (++ q)%nat0_fast = Nat0.Fast.Positive (10 ^ F.precision)%nat_fast
      -> (fun (q : Nat0.Fast) .
            match q with
            | Nat0.Fast.Zero                             => false
            | Nat0.Fast.Positive Nat.Fast.Unity          => true
            | Nat0.Fast.Positive (Nat.Fast.AppendZero _) => false
            | Nat0.Fast.Positive (Nat.Fast.AppendOne _)  => true
            end) q
        = true.
Proof.
  lemma positive_injectivity
    : forall (x : Nat.Fast) (y : Nat.Fast), Nat0.Fast.Positive x = Nat0.Fast.Positive y -> x = y.
  {
    intros x y e.
    mutatis mutandis in &e |- *.
    ipso (Nat0.positive.injectivity &e).
  }
  intros q h.
  leibniz rounding.binade in &h.
  match &q with | | p end.
  - let proof h
      : Nat0.Fast.Positive Nat.Fast.Unity
        = Nat0.Fast.Positive ((10 ^ F.width.significand.trailing) :: 0)%nat_fast
      := &h.
    let proof i := &positive_injectivity _ _ &h.
    ex &i quodlibet.
  - match &p with | | c | c end.
    + quod idem est.
    + let proof h
        : Nat0.Fast.Positive (&c :: 1)%nat_fast
          = Nat0.Fast.Positive ((10 ^ F.width.significand.trailing) :: 0)%nat_fast
        := &h.
      let proof i := &positive_injectivity _ _ &h.
      ex &i quodlibet.
    + quod idem est.
Qed.

(* A value that a finite number has is rounded, at any tie rule, to a
 * finite number of that value.
 *)
(* IEEE754.Laws.rounding.exactness *)
Local Lemma exactness
  : forall (up : Nat0.Fast -> Bool) (s : Bit) (a : Nat.Fast) (d : Nat.Fast) (e : Bin.Signed)
      (x : T),
      convert.into.rational x = Some (value s a d e)
      -> convert.into.rational (convert.from.representation (round.nearest up s a d e))
        = Some (value s a d e).
Proof.
  lemma signed_addition_inversion_subtraction
    : forall (x : Bin.Signed) (y : Bin.Signed), ((x - y) + y = x)%b.
  {
    intros x y.
    mutatis mutandis in |- *.
    let proof facto := Integer.addition.inversion.subtraction
      (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y).
    ipso facto.
  }
  lemma signed_addition_left_identity : forall (x : Bin.Signed), (0 + x = x)%b.
  {
    intro x.
    mutatis mutandis in |- *.
    ipso (Integer.addition.left.identity (Bin.Signed.convert.into.integer &x)).
  }
  lemma signed_order_sign_positivity : forall (p : Nat.Fast), (0 < Bin.Signed.Positive p)%b.
  {
    intro p.
    mutatis mutandis in |- *.
    ipso (Integer.order.sign.positivity (Nat.Fast.convert.into.nat &p)).
  }
  lemma signed_order_strict_irreflexivity : forall (x : Bin.Signed), ~ (x < x)%b.
  {
    intro x.
    mutatis mutandis in |- *.
    ipso (Integer.order.strict.irreflexivity (Bin.Signed.convert.into.integer &x)).
  }
  lemma signed_order_subtraction_positivity
    : forall (x : Bin.Signed) (y : Bin.Signed), (x < y <-> 0 < y - x)%b.
  {
    intros x y.
    divide et impera.
    - intro h.
      mutatis mutandis in &h |- *.
      let proof facto := modus aequans
        (Integer.order.subtraction.positivity
          (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y)),
        &h.
      ipso facto.
    - intro h.
      mutatis mutandis in &h |- *.
      let proof facto := modus aequans
        (Integer.order.subtraction.positivity
          (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y)),
        &h.
      ipso facto.
  }
  lemma signed_subtraction_anticommutativity
    : forall (x : Bin.Signed) (y : Bin.Signed), Bin.Signed.negate (x - y)%b = (y - x)%b.
  {
    intros x y.
    mutatis mutandis in |- *.
    let proof facto := Integer.subtraction.anticommutativity
      (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y).
    ipso facto.
  }
  lemma division_uniqueness
    : forall (n : Nat0.Fast) (d : Nat.Fast) (m : Nat0.Fast) (r : Nat0.Fast),
        ((m * (Nat0.Fast.Positive d)) + r = n /\ r < (Nat0.Fast.Positive d)
        -> (n /. d) = m /\ (n %. d) = r)%nat0_fast.
  {
    intros n d m r h.
    match &h with | e l end.
    mutatis mutandis in &e, &l.
    match
      (Nat0.division.uniqueness
        (Nat0.Fast.convert.into.nat0 &n) (Nat.Fast.convert.into.nat &d)
        (Nat0.Fast.convert.into.nat0 &m) (Nat0.Fast.convert.into.nat0 &r) (conjoin &e, &l))
      with | q s end.
    divide et impera.
    - mutatis mutandis in |- *.
      ipso &q.
    - mutatis mutandis in |- *.
      ipso &s.
  }
  lemma multiplication_left_order_cancellation
    : forall (k : Nat0.Fast) (m : Nat0.Fast) (n : Nat0.Fast),
        (0 < k -> k * m <= k * n -> m <= n)%nat0_fast.
  {
    intros k m n h l.
    mutatis mutandis in &h, &l |- *.
    let proof facto := Nat0.multiplication.left.order.cancellation
      (Nat0.Fast.convert.into.nat0 &k) (Nat0.Fast.convert.into.nat0 &m)
      (Nat0.Fast.convert.into.nat0 &n) &h &l.
    ipso facto.
  }
  lemma multiplication_left_order_monotonicity
    : forall (k : Nat0.Fast) (m : Nat0.Fast) (n : Nat0.Fast), (m <= n -> k * m <= k * n)%nat0_fast.
  {
    intros k m n h.
    mutatis mutandis in &h |- *.
    let proof facto := Nat0.multiplication.left.order.monotonicity
      (Nat0.Fast.convert.into.nat0 &k) (Nat0.Fast.convert.into.nat0 &m)
      (Nat0.Fast.convert.into.nat0 &n) &h.
    ipso facto.
  }
  lemma order_strict_irreflexivity : forall (n : Nat0.Fast), ~ (n < n)%nat0_fast.
  {
    intro n.
    mutatis mutandis in |- *.
    ipso (Nat0.order.strict.irreflexivity (Nat0.Fast.convert.into.nat0 &n)).
  }
  lemma positive_order_positivity
    : forall (x : Nat.Fast), (0 < Nat0.Fast.Positive x)%nat0_fast.
  {
    intro x.
    mutatis mutandis in |- *.
    ipso (Nat0.positive.order.positivity (Nat.Fast.convert.into.nat &x)).
  }
  lemma nat_fast_exponentiation_order_extensivity
    : forall (b : Nat.Fast) (r : Nat.Fast), (b <= b ^ r)%nat_fast.
  {
    intros b r.
    mutatis mutandis in |- *.
    let proof facto := Nat.exponentiation.order.extensivity
      (Nat.Fast.convert.into.nat &b) (Nat.Fast.convert.into.nat &r).
    ipso facto.
  }
  intros up s a d e x v.
  match (convert.into.representation &x) with | sx | sx | sx p ap | sx m ex ax end |- r.
  - let proof z := narrowing.rational.zero &x &sx &r.
    leibniz &z in &v.
    let proof w := Option.some.injectivity &v.
    match &s with | | end.
    + let proof p := value.positivity &a &d &e.
      leibniz <- &w in &p.
      ex (Ordered.order.strict.irreflexivity (compare := Rational.compare) _ &p) quodlibet.
    + let proof p := value.negativity &a &d &e.
      leibniz <- &w in &p.
      ex (Ordered.order.strict.irreflexivity (compare := Rational.compare) _ &p) quodlibet.
  - simpl convert.into.rational in &v.
    leibniz &r in &v.
    ex &v quodlibet.
  - simpl convert.into.rational in &v.
    leibniz &r in &v.
    ex &v quodlibet.
  - let proof f := narrowing.rational.finite &x &sx &m &ex &ax &r.
    leibniz &f in &v.
    let proof w := Option.some.injectivity &v.
    match (rounding.unpacking &m &ex &ax) with | positive rest end.
    match &rest with | narrow rest1 end.
    match &rest1 with | bottom rest2 end.
    match &rest2 with | top kind end.
    match &m with | | mm end.
    + ex (&order_strict_irreflexivity _ &positive) quodlibet.
    + match (value.sign &sx &mm Nat.Fast.Unity &ex &s &a &d &e &w) with | sign magnitude end.
      simpl round.nearest in |- *.
      match (rounding.range &a &d &e) with | upper lower end.
      let proof floor := rounding.floor &a &d &e.
      let proof sa
        := value.scaling a &d (e - round.quantum &a &d &e)%b (round.quantum &a &d &e).
      leibniz (&signed_addition_inversion_subtraction &e (round.quantum &a &d &e)) in &sa.
      let proof sm
        := value.scaling
          mm Nat.Fast.Unity (ex - round.quantum &a &d &e)%b (round.quantum &a &d &e).
      leibniz (&signed_addition_inversion_subtraction &ex (round.quantum &a &d &e)) in &sm.
      leibniz &sa, &sm in &magnitude.
      let proof same := modus aequans (value.equality _ _ _ _ _), &magnitude.
      let k := round.quantum &a &d &e in &same, &upper, &lower, &floor |- *.
      let proof k := &k.
      let num := (Nat0.Fast.Positive (scale (e - k)%b) * a)%nat0_fast
        in &same, &upper, &lower.
      let den := (scale (Bin.Signed.negate (e - k)%b) * &d)%nat_fast
        in &same, &upper, &lower.
      match (Nat0.Fast.multiplication.identity &num) with | _ unit end.
      lemma exponent
        : &ex = &k /\ (&num = Nat0.Fast.Positive &mm * Nat0.Fast.Positive &den)%nat0_fast.
      {
        let proof num := &num.
        let proof den := &den.
        match ((&ex - &k)%b) with | j | | j end |- c.
        - let proof same
            : (Nat0.Fast.Positive &mm * Nat0.Fast.Positive &den
              = &num * Nat0.Fast.Positive (10 ^ &j * Nat.Fast.Unity)%nat_fast)%nat0_fast
            := &same.
          match (Nat.Fast.multiplication.identity (10 ^ &j)%nat_fast) with | _ junit end.
          leibniz &junit in &same.
          lemma flip : (&k - &ex)%b = Bin.Signed.Positive &j.
          {
            leibniz <- (&signed_subtraction_anticommutativity &ex &k), &c in |- *.
            quod idem est.
          }
          let proof gap := &signed_order_sign_positivity &j.
          leibniz <- &flip in &gap.
          let proof later := modus aequans (&signed_order_subtraction_positivity &ex &k), &gap.
          let proof above := Closure.Reflexive.left.absorption &bottom &later.
          match &lower with | least | wide end.
          + leibniz &least in &above.
            ex (&signed_order_strict_irreflexivity _ &above) quodlibet.
          + let proof raised
              := &multiplication_left_order_monotonicity
                (Nat0.Fast.Positive (10 ^ &j)%nat_fast) _ _ &wide.
            leibniz
              (Nat0.Fast.multiplication.commutativity (Nat0.Fast.Positive (10 ^ &j)%nat_fast) &num),
              <- &same,
              <- (Nat0.Fast.multiplication.associativity
                (Nat0.Fast.Positive (10 ^ &j)%nat_fast)
                (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
                (Nat0.Fast.Positive &den)),
              (Nat0.Fast.multiplication.commutativity
                (Nat0.Fast.Positive (10 ^ &j)%nat_fast
                  * Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
                (Nat0.Fast.Positive &den)),
              (Nat0.Fast.multiplication.commutativity
                (Nat0.Fast.Positive &mm) (Nat0.Fast.Positive &den))
              in &raised.
            let proof bound
              := &multiplication_left_order_cancellation
                _ _ _ (&positive_order_positivity &den) &raised.
            lemma powered
              : (Nat0.Fast.Positive 10%nat_fast <= Nat0.Fast.Positive (10 ^ &j)%nat_fast)%nat0_fast.
            {
              match (&nat_fast_exponentiation_order_extensivity 10%nat_fast &j)
                with | level | rise end.
              - leibniz <- &level in |- *.
                ipso (Closure.Reflexive.reflexivity _).
              - match &rise with | witness reached end.
                lemma risen
                  : (Nat0.Fast.Positive 10%nat_fast
                    < Nat0.Fast.Positive (10 ^ &j)%nat_fast)%nat0_fast.
                {
                  simpl Nat0.Fast.LessThan in |- *.
                  exists &witness.
                  ipso (congru Nat0.Fast.Positive, &reached).
                }
                ipso (Closure.Reflexive.inclusion _ _ &risen).
            }
            let proof wider
              := &multiplication_left_order_monotonicity
                (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast) _ _ &powered.
            leibniz
              (Nat0.Fast.multiplication.commutativity
                (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
                (Nat0.Fast.Positive 10%nat_fast)),
              <- rounding.binade,
              (Nat0.Fast.multiplication.commutativity
                (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
                (Nat0.Fast.Positive (10 ^ &j)%nat_fast))
              in &wider.
            let proof most := Closure.Reflexive.transitivity _ _ _ &wider &bound.
            ex
              (&order_strict_irreflexivity _
                (Closure.Reflexive.left.absorption &most &narrow))
              quodlibet.
        - let proof same
            : (Nat0.Fast.Positive &mm * Nat0.Fast.Positive &den
              = &num * Nat0.Fast.Positive Nat.Fast.Unity)%nat0_fast
            := &same.
          leibniz &unit in &same.
          divide et impera.
          + let proof back := &signed_addition_inversion_subtraction &ex &k.
            leibniz &c, (&signed_addition_left_identity &k) in &back.
            ipso (symm &back).
          + ipso (symm &same).
        - let proof same
            : ((Nat0.Fast.Positive (10 ^ &j)%nat_fast * Nat0.Fast.Positive &mm)
                * Nat0.Fast.Positive &den
              = &num * Nat0.Fast.Positive Nat.Fast.Unity)%nat0_fast
            := &same.
          leibniz &unit in &same.
          let proof gap := &signed_order_sign_positivity &j.
          leibniz <- &c in &gap.
          let proof earlier := modus aequans (&signed_order_subtraction_positivity &k &ex), &gap.
          match &kind with | wide | least end.
          + let proof first
              := &multiplication_left_order_monotonicity
                (Nat0.Fast.Positive (10 ^ &j)%nat_fast) _ _ &wide.
            lemma powered
              : (Nat0.Fast.Positive 10%nat_fast <= Nat0.Fast.Positive (10 ^ &j)%nat_fast)%nat0_fast.
            {
              match (&nat_fast_exponentiation_order_extensivity 10%nat_fast &j)
                with | level | rise end.
              - leibniz <- &level in |- *.
                ipso (Closure.Reflexive.reflexivity _).
              - match &rise with | witness reached end.
                lemma risen
                  : (Nat0.Fast.Positive 10%nat_fast
                    < Nat0.Fast.Positive (10 ^ &j)%nat_fast)%nat0_fast.
                {
                  simpl Nat0.Fast.LessThan in |- *.
                  exists &witness.
                  ipso (congru Nat0.Fast.Positive, &reached).
                }
                ipso (Closure.Reflexive.inclusion _ _ &risen).
            }
            let proof second
              := &multiplication_left_order_monotonicity
                (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast) _ _ &powered.
            leibniz
              (Nat0.Fast.multiplication.commutativity
                (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
                (Nat0.Fast.Positive 10%nat_fast)),
              <- rounding.binade,
              (Nat0.Fast.multiplication.commutativity
                (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
                (Nat0.Fast.Positive (10 ^ &j)%nat_fast))
              in &second.
            let proof most := Closure.Reflexive.transitivity _ _ _ &second &first.
            let proof scaled
              := &multiplication_left_order_monotonicity
                (Nat0.Fast.Positive &den) _ _ &most.
            leibniz
              (Nat0.Fast.multiplication.commutativity
                (Nat0.Fast.Positive &den) (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast)),
              (Nat0.Fast.multiplication.commutativity
                (Nat0.Fast.Positive &den)
                (Nat0.Fast.Positive (10 ^ &j)%nat_fast * Nat0.Fast.Positive &mm)%nat0_fast),
              &same
              in &scaled.
            ex
              (&order_strict_irreflexivity _
                (Closure.Reflexive.left.absorption &scaled &upper))
              quodlibet.
          + leibniz &least in &earlier.
            ex
              (&signed_order_strict_irreflexivity _
                (Closure.Reflexive.left.absorption &floor &earlier))
              quodlibet.
      }
      match &exponent with | at_k divided end.
      lemma quotient : round.quotient &up &a &d (&e - &k)%b = Nat0.Fast.Positive &mm.
      {
        simpl round.quotient, round.division in |- *.
        match
          (&division_uniqueness
            (Nat0.Fast.Positive (scale (&e - &k)%b * &a)%nat_fast)
            (scale (Bin.Signed.negate (&e - &k)%b) * &d)%nat_fast
            (Nat0.Fast.Positive &mm) 0%nat0_fast
            (conjoin (symm &divided), (&positive_order_positivity _)))
          with | q0 r0 end.
        leibniz &q0, &r0 in |- *.
        quod idem est.
      }
      leibniz &quotient, <- &at_k, (rounding.encoding &s (Nat0.Fast.Positive &mm) &ex &ax) in |- *.
      leibniz
        (narrowing.rational.finite _ &s (Nat0.Fast.Positive &mm) &ex &ax
          (conversion.representation.retraction _))
        in |- *.
      leibniz &sign in &w.
      leibniz &w in |- *.
      quod idem est.
Qed.

(* A finite value [convert.from.representation] gives back is the value of its
 * significand at its exponent, the carry changing nothing.
 *)
(* IEEE754.Laws.rounding.reading *)
Local Lemma reading
  : forall (s : Bit) (m : Nat0.Fast) (k : Bin.Signed) (r : Rational),
      (m <= Nat0.Fast.Positive (10 ^ F.precision)%nat_fast)%nat0_fast
      -> convert.into.rational (convert.from.representation (round.representation s m k)) = Some r
      -> r = value s m Nat.Fast.Unity k.
Proof.
  intros s m k r h v.
  lemma empty
    : convert.into.rational (convert.from.representation (Representation.Infinity &s)) = None.
  {
    simpl convert.into.rational in |- *.
    leibniz (conversion.representation.retraction (Representation.Infinity &s)) in |- *.
    quod idem est.
  }
  lemma guarded
    : forall (m' : Nat0.Fast) (k' : Bin.Signed),
        convert.into.rational
          (convert.from.representation
            (Option.unwrap.or (Representation.Infinity &s)
              (Assert.guard
                (Representation.test.bounds.normal m' k' || Representation.test.bounds.subnormal m' k')%bool
                (Representation.Finite &s m' k'))))
        = Some &r
        -> &r = value &s m' Nat.Fast.Unity k'.
  {
    intros m' k' g.
    match
      (guarding (Representation.Infinity &s)
        (Representation.test.bounds.normal &m' &k' || Representation.test.bounds.subnormal &m' &k')%bool
        (Representation.Finite &s &m' &k'))
      with | i | f end.
    - leibniz &i, &empty in &g.
      ex &g quodlibet.
    - match &f with | p e end.
      leibniz
        &e,
        (narrowing.rational.finite _ &s &m' &k' &p (conversion.representation.retraction _))
        in &g.
      ipso (symm (Option.some.injectivity &g)).
  }
  match (Nat0.Fast.less_than &m (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast))
    with | | end |- lt.
  - lemma unfolded
      : round.representation &s &m &k
        = match &m with
          | Nat0.Fast.Zero       => Representation.Zero &s
          | Nat0.Fast.Positive _ =>
              match
                Bin.Signed.less_than_or_equal_to
                  &k (F.exponent.maximum - F.width.significand.trailing)%b
              with
              | true  =>
                  Option.unwrap.or (Representation.Infinity &s)
                    (Assert.guard
                      (Representation.test.bounds.normal &m &k || Representation.test.bounds.subnormal &m &k)%bool
                      (Representation.Finite &s &m &k))
              | false => Representation.Infinity &s
              end
          end.
    {
      simpl round.representation in |- *.
      leibniz &lt in |- *.
      quod idem est.
    }
    leibniz &unfolded in &v.
    match &m with | | mm end.
    + let proof v
        : convert.into.rational (convert.from.representation (Representation.Zero &s)) = Some &r
        := &v.
      leibniz (narrowing.rational.zero _ &s (conversion.representation.retraction _)) in &v.
      leibniz (value.zero &s Nat.Fast.Unity &k) in |- *.
      ipso (symm (Option.some.injectivity &v)).
    + match
        (Bin.Signed.less_than_or_equal_to
          &k (F.exponent.maximum - F.width.significand.trailing)%b)
        with | | end |- c.
      * ipso (&guarded _ _ &v).
      * let proof v
          : convert.into.rational (convert.from.representation (Representation.Infinity &s))
            = Some &r
          := &v.
        leibniz &empty in &v.
        ex &v quodlibet.
  - let proof top
      := modus aequans
        (Ordered.order.strict.refutation (compare := Nat0.Fast.compare)
          &m (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast)),
        &lt.
    let proof em := Closure.Reflexive.antisymmetry _ _ &h &top.
    lemma unfolded
      : round.representation &s &m &k
        = match
            Bin.Signed.less_than_or_equal_to
              (&k + 1)%b (F.exponent.maximum - F.width.significand.trailing)%b
          with
          | true  =>
              Option.unwrap.or (Representation.Infinity &s)
                (Assert.guard
                  (Representation.test.bounds.normal
                    (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
                    (&k + 1)%b
                    || Representation.test.bounds.subnormal
                      (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
                      (&k + 1)%b)%bool
                  (Representation.Finite
                    &s (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
                    (&k + 1)%b))
          | false => Representation.Infinity &s
          end.
    {
      simpl round.representation in |- *.
      leibniz &lt in |- *.
      quod idem est.
    }
    leibniz &unfolded in &v.
    match
      (Bin.Signed.less_than_or_equal_to
        (&k + 1)%b (F.exponent.maximum - F.width.significand.trailing)%b)
      with | | end |- c.
    + leibniz (&guarded _ _ &v) in |- *.
      leibniz
        &em, (Bin.Signed.addition.commutativity &k 1%b),
        (distance.rescaling
          &s (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast) Nat.Fast.Unity
          1%b &k),
        rounding.binade
        in |- *.
      quod idem est.
    + let proof v
        : convert.into.rational (convert.from.representation (Representation.Infinity &s))
          = Some &r
        := &v.
      leibniz &empty in &v.
      ex &v quodlibet.
Qed.

(* How [round.division] chose, with [r'] what the remainder lacks of the
 * divisor: down when the remainder is at most [r'], up when at least, and at
 * a tie as [up] says.
 *)
(* IEEE754.Laws.rounding.choice *)
Local Lemma choice
  : forall (up : Nat0.Fast -> Bool) (x : Nat.Fast) (y : Nat.Fast) (r' : Nat.Fast),
      ((x %. y) + Nat0.Fast.Positive r' = Nat0.Fast.Positive y)%nat0_fast
      -> (round.division up x y = (x /. y)%nat0_fast
          /\ ((x %. y) <= Nat0.Fast.Positive r')%nat0_fast
          /\ ((x %. y)%nat0_fast = Nat0.Fast.Positive r' -> up (x /. y)%nat0_fast = false))
        \/ (round.division up x y = (++ (x /. y))%nat0_fast
          /\ (Nat0.Fast.Positive r' <= (x %. y))%nat0_fast
          /\ ((x %. y)%nat0_fast = Nat0.Fast.Positive r' -> up (x /. y)%nat0_fast = true)).
Proof.
  lemma addition_order_cancellation
    : forall (k : Nat0.Fast) (m : Nat0.Fast) (n : Nat0.Fast), (k + m <= k + n -> m <= n)%nat0_fast.
  {
    intros k m n h.
    mutatis mutandis in &h |- *.
    let proof facto := Nat0.addition.order.cancellation
      (Nat0.Fast.convert.into.nat0 &k) (Nat0.Fast.convert.into.nat0 &m)
      (Nat0.Fast.convert.into.nat0 &n) &h.
    ipso facto.
  }
  lemma order_strict_irreflexivity : forall (n : Nat0.Fast), ~ (n < n)%nat0_fast.
  {
    intro n.
    mutatis mutandis in |- *.
    ipso (Nat0.order.strict.irreflexivity (Nat0.Fast.convert.into.nat0 &n)).
  }
  intros up x y r' h.
  simpl round.division in |- *.
  let R := (Nat0.Fast.Positive &x %. &y)%nat0_fast in &h |- *.
  let Q := (Nat0.Fast.Positive &x /. &y)%nat0_fast in |- *.
  match (Nat0.Fast.compare (&R + &R)%nat0_fast (Nat0.Fast.Positive &y)) with | | | end |- c.
  - let proof l
      := modus aequans
        (Ordered.comparison.strict.specification (compare := Nat0.Fast.compare) _ _), &c.
    leibniz <- &h in &l.
    lemma no : &R = Nat0.Fast.Positive &r' -> &up &Q = false.
    {
      intro e.
      leibniz &e in &l.
      ex (&order_strict_irreflexivity _ &l) quodlibet.
    }
    ipso
      (disjoin
        (conjoin
          (refl _),
          (conjoin
            (&addition_order_cancellation _ _ _ (Closure.Reflexive.inclusion _ _ &l)),
            &no)),
        _).
  - let proof e
      := modus aequans
        (Ordered.comparison.equality.specification (compare := Nat0.Fast.compare) _ _), &c.
    leibniz <- &h in &e.
    match (Nat0.Fast.addition.cancellativity &R &R (Nat0.Fast.Positive &r')) with | left _ end.
    let proof tie := &left &e.
    lemma ge : (Nat0.Fast.Positive &r' <= &R)%nat0_fast.
    {
      leibniz &tie in |- *.
      ipso (Closure.Reflexive.reflexivity _).
    }
    lemma le : (&R <= Nat0.Fast.Positive &r')%nat0_fast.
    {
      leibniz &tie in |- *.
      ipso (Closure.Reflexive.reflexivity _).
    }
    match (&up &Q) with | | end |- u.
    + ipso
        (disjoin
          _, (conjoin (refl _), (conjoin &ge, (fun (_ : &R = Nat0.Fast.Positive &r') . refl
            true)))).
    + ipso
        (disjoin
          (conjoin (refl _), (conjoin &le, (fun (_ : &R = Nat0.Fast.Positive &r') . refl false))),
            _).
  - let proof l
      := modus aequans
        (Ordered.comparison.strict.transposition.specification (compare := Nat0.Fast.compare) _ _),
        &c.
    leibniz <- &h in &l.
    lemma no : &R = Nat0.Fast.Positive &r' -> &up &Q = true.
    {
      intro e.
      leibniz &e in &l.
      ex (&order_strict_irreflexivity _ &l) quodlibet.
    }
    ipso
      (disjoin
        _,
        (conjoin
          (refl _),
          (conjoin
            (&addition_order_cancellation _ _ _ (Closure.Reflexive.inclusion _ _ &l)),
            &no))).
Qed.

(* The rounded quotient at the quantum is at most [2^p]. *)
(* IEEE754.Laws.rounding.ceiling *)
Local Lemma ceiling
  : forall (up : Nat0.Fast -> Bool) (a : Nat.Fast) (d : Nat.Fast) (e : Bin.Signed),
      (round.quotient up a d (e - round.quantum a d e)%b
        <= Nat0.Fast.Positive (10 ^ F.precision)%nat_fast)%nat0_fast.
Proof.
  lemma addition_right_order_extensivity
    : forall (m : Nat0.Fast) (n : Nat0.Fast), (n <= m + n)%nat0_fast.
  {
    intros m n.
    mutatis mutandis in |- *.
    let proof facto := Nat0.addition.right.order.extensivity
      (Nat0.Fast.convert.into.nat0 &m) (Nat0.Fast.convert.into.nat0 &n).
    ipso facto.
  }
  lemma division_specification
    : forall (n : Nat0.Fast) (d : Nat.Fast),
        (((n /. d) * (Nat0.Fast.Positive d)) + (n %. d) = n
        /\ (n %. d) < Nat0.Fast.Positive d)%nat0_fast.
  {
    intros n d.
    match
      (Nat0.division.specification (Nat0.Fast.convert.into.nat0 &n) (Nat.Fast.convert.into.nat &d))
      with | e l end.
    divide et impera.
    - mutatis mutandis in |- *.
      ipso &e.
    - mutatis mutandis in |- *.
      ipso &l.
  }
  lemma incrementation_specification
    : forall (n : Nat0.Fast), ((++ n) = n + (Nat0.Fast.Positive Nat.Fast.Unity))%nat0_fast.
  {
    intro n.
    mutatis mutandis in |- *.
    leibniz
      (Nat0.incrementation.specification (Nat0.Fast.convert.into.nat0 &n)),
      (Nat0.addition.commutativity (Nat0.Positive Nat.One) (Nat0.Fast.convert.into.nat0 &n))
      in |- *.
    quod idem est.
  }
  lemma multiplication_left_order_strict_cancellation
    : forall (k : Nat0.Fast) (m : Nat0.Fast) (n : Nat0.Fast), (k * m < k * n -> m < n)%nat0_fast.
  {
    intros k m n l.
    mutatis mutandis in &l |- *.
    let proof facto := Nat0.multiplication.left.order.strict.cancellation
      (Nat0.Fast.convert.into.nat0 &k) (Nat0.Fast.convert.into.nat0 &m)
      (Nat0.Fast.convert.into.nat0 &n) &l.
    ipso facto.
  }
  lemma order_succession
    : forall (m : Nat0.Fast) (n : Nat0.Fast),
        (m < n -> m + (Nat0.Fast.Positive Nat.Fast.Unity) <= n)%nat0_fast.
  {
    intros m n h.
    mutatis mutandis in &h |- *.
    let proof facto := Nat0.order.succession
      (Nat0.Fast.convert.into.nat0 &m) (Nat0.Fast.convert.into.nat0 &n) &h.
    ipso facto.
  }
  intros up a d e.
  match (rounding.range &a &d &e) with | upper _ end.
  simpl round.quotient in |- *.
  let x := (scale (&e - round.quantum &a &d &e)%b * &a)%nat_fast in |- *.
  let y := (scale (Bin.Signed.negate (&e - round.quantum &a &d &e)%b) * &d)%nat_fast in |- *.
  let proof upper
    : (Nat0.Fast.Positive &x
      < Nat0.Fast.Positive (10 ^ F.precision)%nat_fast * Nat0.Fast.Positive &y)%nat0_fast
    := &upper.
  let proof x := &x.
  let proof y := &y.
  match (&division_specification (Nat0.Fast.Positive &x) &y) with | whole small end.
  simpl Nat0.Fast.LessThan in &small.
  match &small with | r' hr end.
  let proof extended
    := &addition_right_order_extensivity
      (Nat0.Fast.Positive &x %. &y)%nat0_fast ((Nat0.Fast.Positive &x /. &y) * Nat0.Fast.Positive
        &y)%nat0_fast.
  leibniz
    (Nat0.Fast.addition.commutativity
      (Nat0.Fast.Positive &x %. &y)%nat0_fast ((Nat0.Fast.Positive &x /. &y) * Nat0.Fast.Positive
        &y)%nat0_fast),
    &whole
    in &extended.
  let proof qlow := Closure.Reflexive.left.absorption &extended &upper.
  leibniz
    (Nat0.Fast.multiplication.commutativity
      (Nat0.Fast.Positive &x /. &y)%nat0_fast (Nat0.Fast.Positive &y)),
    (Nat0.Fast.multiplication.commutativity
      (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast) (Nat0.Fast.Positive &y))
    in &qlow.
  let proof qlt := &multiplication_left_order_strict_cancellation _ _ _ &qlow.
  match (rounding.choice &up &x &y &r' &hr) with | lo | hi end.
  - match &lo with | m1 _ end.
    leibniz &m1 in |- *.
    ipso (Closure.Reflexive.inclusion _ _ &qlt).
  - match &hi with | m1 _ end.
    leibniz &m1, (&incrementation_specification (Nat0.Fast.Positive &x /. &y)%nat0_fast) in |- *.
    ipso (&order_succession _ _ &qlt).
Qed.

(* The value of a finite result is the rounded quotient at the quantum. *)
(* IEEE754.Laws.rounding.result *)
Local Lemma result
  : forall (up : Nat0.Fast -> Bool) (s : Bit) (a : Nat.Fast) (d : Nat.Fast) (e : Bin.Signed)
      (r : Rational),
      convert.into.rational (convert.from.representation (round.nearest up s a d e)) = Some r
      -> r
        = value s (round.quotient up a d (e - round.quantum a d e)%b) Nat.Fast.Unity
            (round.quantum a d e).
Proof.
  intros up s a d e r h.
  simpl round.nearest in &h.
  ipso (rounding.reading _ _ _ _ (rounding.ceiling &up &a &d &e) &h).
Qed.

(* Every finite value is a significand below [2^p] at an exponent no lower
 * than the least, normal unless at the least.
 *)
(* IEEE754.Laws.rounding.finiteness *)
Local Lemma finiteness
  : forall (z : T) (w : Rational),
      convert.into.rational z = Some w
      -> forsome (sz : Bit) (mz : Nat0.Fast) (ez : Bin.Signed),
            w = value sz mz Nat.Fast.Unity ez
            /\ (mz < Nat0.Fast.Positive (10 ^ F.precision)%nat_fast)%nat0_fast
            /\ (F.exponent.minimum - F.width.significand.trailing <= ez)%b
            /\ ((Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast <= mz)%nat0_fast
              \/ ez = (F.exponent.minimum - F.width.significand.trailing)%b).
Proof.
  lemma positive_order_positivity
    : forall (x : Nat.Fast), (0 < Nat0.Fast.Positive x)%nat0_fast.
  {
    intro x.
    mutatis mutandis in |- *.
    ipso (Nat0.positive.order.positivity (Nat.Fast.convert.into.nat &x)).
  }
  intros z w h.
  match (convert.into.representation &z) with | sz | sz | sz p ap | sz m ez ax end |- rr.
  - let proof v := narrowing.rational.zero &z &sz &rr.
    leibniz &v in &h.
    exists &sz, 0%nat0_fast, (F.exponent.minimum - F.width.significand.trailing)%b.
    leibniz
      (value.zero &sz Nat.Fast.Unity (F.exponent.minimum - F.width.significand.trailing)%b)
      in |- *.
    ipso
      (conjoin
        (symm (Option.some.injectivity &h)),
        (conjoin
          (&positive_order_positivity _),
          (conjoin (Closure.Reflexive.reflexivity _), (disjoin _, (refl _))))).
  - simpl convert.into.rational in &h.
    leibniz &rr in &h.
    ex &h quodlibet.
  - simpl convert.into.rational in &h.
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
      (conjoin (symm (Option.some.injectivity &h)), (conjoin &narrow, (conjoin &bottom, &kind))).
Qed.

(* The result of any tie rule is no farther from the exact value than any
 * finite value, and as near only when it is that value or the value lies
 * halfway, the rule having decided, between the two neighbours at the
 * quantum, one of which the finite value then is.
 *)
(* IEEE754.Laws.rounding.proximity *)
Local Lemma proximity
  : forall (up : Nat0.Fast -> Bool) (s : Bit) (a : Nat.Fast) (d : Nat.Fast) (e : Bin.Signed)
      (z : T) (r : Rational) (w : Rational),
      convert.into.rational (convert.from.representation (round.nearest up s a d e)) = Some r
      -> convert.into.rational z = Some w
      -> (Rational.abs (value s a d e - r)%q <= Rational.abs (value s a d e - w)%q)%q
        /\ (Rational.abs (value s a d e - r)%q = Rational.abs (value s a d e - w)%q
          -> w = r
            \/ (((round.quotient up a d (e - round.quantum a d e)%b
                  = (Nat0.Fast.Positive (scale (e - round.quantum a d e)%b * a)%nat_fast
                    /. (scale (Bin.Signed.negate (e - round.quantum a d e)%b) *
                      d)%nat_fast)%nat0_fast
                /\ up
                    (Nat0.Fast.Positive (scale (e - round.quantum a d e)%b * a)%nat_fast
                      /. (scale (Bin.Signed.negate (e - round.quantum a d e)%b) *
                        d)%nat_fast)%nat0_fast
                  = false)
              \/ (round.quotient up a d (e - round.quantum a d e)%b
                  = (++ (Nat0.Fast.Positive (scale (e - round.quantum a d e)%b * a)%nat_fast
                    /. (scale (Bin.Signed.negate (e - round.quantum a d e)%b) *
                      d)%nat_fast))%nat0_fast
                /\ up
                    (Nat0.Fast.Positive (scale (e - round.quantum a d e)%b * a)%nat_fast
                      /. (scale (Bin.Signed.negate (e - round.quantum a d e)%b) *
                        d)%nat_fast)%nat0_fast
                  = true))
              /\ (Rational.abs w
                  = value 0%bit
                      (Nat0.Fast.Positive (scale (e - round.quantum a d e)%b * a)%nat_fast
                        /. (scale (Bin.Signed.negate (e - round.quantum a d e)%b) *
                          d)%nat_fast)%nat0_fast
                      Nat.Fast.Unity (round.quantum a d e)
                \/ Rational.abs w
                  = value 0%bit
                      (++ (Nat0.Fast.Positive (scale (e - round.quantum a d e)%b *
                        a)%nat_fast
                        /. (scale (Bin.Signed.negate (e - round.quantum a d e)%b) *
                          d)%nat_fast))%nat0_fast
                      Nat.Fast.Unity (round.quantum a d e)))).
Proof.
  lemma signed_addition_inversion_subtraction
    : forall (x : Bin.Signed) (y : Bin.Signed), ((x - y) + y = x)%b.
  {
    intros x y.
    mutatis mutandis in |- *.
    let proof facto := Integer.addition.inversion.subtraction
      (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y).
    ipso facto.
  }
  lemma signed_order_sign_negativity : forall (p : Nat.Fast), (Bin.Signed.Negative p < 0)%b.
  {
    intro p.
    mutatis mutandis in |- *.
    ipso (Integer.order.sign.negativity (Nat.Fast.convert.into.nat &p)).
  }
  lemma signed_order_strict_irreflexivity : forall (x : Bin.Signed), ~ (x < x)%b.
  {
    intro x.
    mutatis mutandis in |- *.
    ipso (Integer.order.strict.irreflexivity (Bin.Signed.convert.into.integer &x)).
  }
  lemma signed_order_subtraction_nonnegativity
    : forall (x : Bin.Signed) (y : Bin.Signed), (x <= y <-> 0 <= y - x)%b.
  {
    intros x y.
    divide et impera.
    - intro h.
      mutatis mutandis in &h |- *.
      let proof facto := modus aequans
        (Integer.order.subtraction.nonnegativity
          (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y)),
        &h.
      ipso facto.
    - intro h.
      mutatis mutandis in &h |- *.
      let proof facto := modus aequans
        (Integer.order.subtraction.nonnegativity
          (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y)),
        &h.
      ipso facto.
  }
  lemma signed_order_subtraction_positivity
    : forall (x : Bin.Signed) (y : Bin.Signed), (x < y <-> 0 < y - x)%b.
  {
    intros x y.
    divide et impera.
    - intro h.
      mutatis mutandis in &h |- *.
      let proof facto := modus aequans
        (Integer.order.subtraction.positivity
          (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y)),
        &h.
      ipso facto.
    - intro h.
      mutatis mutandis in &h |- *.
      let proof facto := modus aequans
        (Integer.order.subtraction.positivity
          (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y)),
        &h.
      ipso facto.
  }
  lemma division_characterization
    : forall (m : Nat0.Fast) (n : Nat0.Fast) (d : Nat.Fast),
        (m * (Nat0.Fast.Positive d) <= n <-> m <= n /. d)%nat0_fast.
  {
    intros m n d.
    divide et impera.
    - intro h.
      mutatis mutandis in &h |- *.
      let proof facto := modus aequans
        (Nat0.division.characterization
          (Nat0.Fast.convert.into.nat0 &m) (Nat0.Fast.convert.into.nat0 &n)
          (Nat.Fast.convert.into.nat &d)),
        &h.
      ipso facto.
    - intro h.
      mutatis mutandis in &h |- *.
      let proof facto := modus aequans
        (Nat0.division.characterization
          (Nat0.Fast.convert.into.nat0 &m) (Nat0.Fast.convert.into.nat0 &n)
          (Nat.Fast.convert.into.nat &d)),
        &h.
      ipso facto.
  }
  lemma division_specification
    : forall (n : Nat0.Fast) (d : Nat.Fast),
        (((n /. d) * (Nat0.Fast.Positive d)) + (n %. d) = n
        /\ (n %. d) < Nat0.Fast.Positive d)%nat0_fast.
  {
    intros n d.
    match
      (Nat0.division.specification (Nat0.Fast.convert.into.nat0 &n) (Nat.Fast.convert.into.nat &d))
      with | e l end.
    divide et impera.
    - mutatis mutandis in |- *.
      ipso &e.
    - mutatis mutandis in |- *.
      ipso &l.
  }
  lemma incrementation_specification
    : forall (n : Nat0.Fast), ((++ n) = n + (Nat0.Fast.Positive Nat.Fast.Unity))%nat0_fast.
  {
    intro n.
    mutatis mutandis in |- *.
    leibniz
      (Nat0.incrementation.specification (Nat0.Fast.convert.into.nat0 &n)),
      (Nat0.addition.commutativity (Nat0.Positive Nat.One) (Nat0.Fast.convert.into.nat0 &n))
      in |- *.
    quod idem est.
  }
  lemma multiplication_left_order_monotonicity
    : forall (k : Nat0.Fast) (m : Nat0.Fast) (n : Nat0.Fast), (m <= n -> k * m <= k * n)%nat0_fast.
  {
    intros k m n h.
    mutatis mutandis in &h |- *.
    let proof facto := Nat0.multiplication.left.order.monotonicity
      (Nat0.Fast.convert.into.nat0 &k) (Nat0.Fast.convert.into.nat0 &m)
      (Nat0.Fast.convert.into.nat0 &n) &h.
    ipso facto.
  }
  lemma order_succession
    : forall (m : Nat0.Fast) (n : Nat0.Fast),
        (m < n -> m + (Nat0.Fast.Positive Nat.Fast.Unity) <= n)%nat0_fast.
  {
    intros m n h.
    mutatis mutandis in &h |- *.
    let proof facto := Nat0.order.succession
      (Nat0.Fast.convert.into.nat0 &m) (Nat0.Fast.convert.into.nat0 &n) &h.
    ipso facto.
  }
  lemma nat_fast_exponentiation_order_extensivity
    : forall (b : Nat.Fast) (r : Nat.Fast), (b <= b ^ r)%nat_fast.
  {
    intros b r.
    mutatis mutandis in |- *.
    let proof facto := Nat.exponentiation.order.extensivity
      (Nat.Fast.convert.into.nat &b) (Nat.Fast.convert.into.nat &r).
    ipso facto.
  }
  intros up s a d e z r w hr hw.
  let proof rv := rounding.result &up &s &a &d &e &r &hr.
  match (rounding.finiteness &z &w &hw) with | sz f1 end.
  match &f1 with | mz f2 end.
  match &f2 with | ez f3 end.
  match &f3 with | wv f4 end.
  match &f4 with | narrow f5 end.
  match &f5 with | bottom kind end.
  leibniz &rv, &wv in |- *.
  match (rounding.range &a &d &e) with | upper lower end.
  let proof floor := rounding.floor &a &d &e.
  simpl round.quotient in |- *.
  let k := round.quantum &a &d &e in &upper, &lower, &floor |- *.
  let x := (scale (&e - &k)%b * &a)%nat_fast in |- *.
  let y := (scale (Bin.Signed.negate (&e - &k)%b) * &d)%nat_fast in |- *.
  lemma qk : value &s a &d &e = value &s (Nat0.Fast.Positive &x) &y &k.
  {
    let proof t := distance.rescaling &s a &d (&e - &k)%b &k.
    leibniz (&signed_addition_inversion_subtraction &e &k) in &t.
    ipso &t.
  }
  leibniz &qk in |- *.
  let proof upper
    : (Nat0.Fast.Positive &x
      < Nat0.Fast.Positive (10 ^ F.precision)%nat_fast * Nat0.Fast.Positive &y)%nat0_fast
    := &upper.
  let proof lower
    : &k = (F.exponent.minimum - F.width.significand.trailing)%b
      \/ (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast * Nat0.Fast.Positive &y
        <= Nat0.Fast.Positive &x)%nat0_fast
    := &lower.
  let proof x := &x.
  let proof y := &y.
  let proof k := &k.
  let m := round.division &up &x &y in |- *.
  let Q := (Nat0.Fast.Positive &x /. &y)%nat0_fast in |- *.
  let R := (Nat0.Fast.Positive &x %. &y)%nat0_fast.
  match (&division_specification (Nat0.Fast.Positive &x) &y) with | whole small end.
  let &Q in &whole.
  let &R in &whole, &small.
  simpl Nat0.Fast.LessThan in &small.
  match &small with | r' hr' end.
  let proof ch := rounding.choice &up &x &y &r' &hr'.
  let &m in &ch.
  let &Q in &ch.
  let &R in &ch.
  lemma choice'
    : (&m = &Q /\ (&R <= Nat0.Fast.Positive &r')%nat0_fast)
      \/ (&m = (++ &Q)%nat0_fast /\ (Nat0.Fast.Positive &r' <= &R)%nat0_fast).
  {
    match &ch with | lo | hi end.
    - match &lo with | l1 l2 end.
      match &l2 with | l3 _ end.
      ipso (disjoin (conjoin &l1, &l3), _).
    - match &hi with | h1 h2 end.
      match &h2 with | h3 _ end.
      ipso (disjoin _, (conjoin &h1, &h3)).
  }
  lemma normal
    : forsome (g : Bin.Signed) (t : Nat.Fast) (v : Nat0.Fast),
        value &s (Nat0.Fast.Positive &x) &y &k
          = value &s (Nat0.Fast.Positive &t * (&Q * Nat0.Fast.Positive &y + &R))%nat0_fast &y &g
        /\ value &s &m Nat.Fast.Unity &k
          = value &s (Nat0.Fast.Positive &t * &m * Nat0.Fast.Positive &y)%nat0_fast &y &g
        /\ value &sz &mz Nat.Fast.Unity &ez = value &sz (&v * Nat0.Fast.Positive &y)%nat0_fast &y &g
        /\ ((&v <= Nat0.Fast.Positive &t * &Q)%nat0_fast
          \/ (Nat0.Fast.Positive &t * ++ &Q <= &v)%nat0_fast)
        /\ value 0%bit &Q Nat.Fast.Unity &k
          = value 0%bit (Nat0.Fast.Positive &t * &Q)%nat0_fast Nat.Fast.Unity &g
        /\ value 0%bit (++ &Q)%nat0_fast Nat.Fast.Unity &k
          = value 0%bit (Nat0.Fast.Positive &t * ++ &Q)%nat0_fast Nat.Fast.Unity &g.
  {
    match (Ordered.order.strict.trichotomy (compare := Bin.Signed.compare) &ez &k)
      with | before | rest end.
    - let proof gap0 := modus aequans (&signed_order_subtraction_positivity &ez &k), &before.
      match ((&k - &ez)%b) with | j | | j end |- c.
      + ex
          (&signed_order_strict_irreflexivity _
            (Bin.Signed.order.strict.transitivity &gap0 (&signed_order_sign_negativity &j)))
          quodlibet.
      + ex (&signed_order_strict_irreflexivity _ &gap0) quodlibet.
      + lemma move
          : forall (s' : Bit) (n : Nat0.Fast) (u : Nat.Fast),
              value s' n u &k
              = value s' (Nat0.Fast.Positive (10 ^ &j)%nat_fast * n)%nat0_fast
                  (Nat.Fast.Unity * u)%nat_fast &ez.
        {
          intros s' n u.
          let proof t := distance.rescaling &s' &n &u (&k - &ez)%b &ez.
          leibniz (&signed_addition_inversion_subtraction &k &ez), &c in &t.
          ipso &t.
        }
        exists &ez, (10 ^ &j)%nat_fast, &mz.
        lemma qb : (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast <=
          &Q)%nat0_fast.
        {
          let proof past := Closure.Reflexive.left.absorption &bottom &before.
          match &lower with | least | wide end.
          - leibniz &least in &past.
            ex (&signed_order_strict_irreflexivity _ &past) quodlibet.
          - ipso (modus aequans (&division_characterization _ _ _), &wide).
        }
        lemma powered
          : (Nat0.Fast.Positive 10%nat_fast <= Nat0.Fast.Positive (10 ^ &j)%nat_fast)%nat0_fast.
        {
          match (&nat_fast_exponentiation_order_extensivity 10%nat_fast &j) with | level | rise end.
          - leibniz <- &level in |- *.
            ipso (Closure.Reflexive.reflexivity _).
          - match &rise with | witness reached end.
            lemma risen
              : (Nat0.Fast.Positive 10%nat_fast < Nat0.Fast.Positive (10 ^ &j)%nat_fast)%nat0_fast.
            {
              simpl Nat0.Fast.LessThan in |- *.
              exists &witness.
              ipso (congru Nat0.Fast.Positive, &reached).
            }
            ipso (Closure.Reflexive.inclusion _ _ &risen).
        }
        let proof two
          := &multiplication_left_order_monotonicity
            (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast) _ _ &powered.
        leibniz
          (Nat0.Fast.multiplication.commutativity
            (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
            (Nat0.Fast.Positive 10%nat_fast)),
          <- rounding.binade,
          (Nat0.Fast.multiplication.commutativity
            (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
            (Nat0.Fast.Positive (10 ^ &j)%nat_fast))
          in &two.
        let proof three
          := &multiplication_left_order_monotonicity
            (Nat0.Fast.Positive (10 ^ &j)%nat_fast) _ _ &qb.
        let proof chain := Closure.Reflexive.transitivity _ _ _ &two &three.
        divide et impera.
        * leibniz &whole in |- *.
          ipso (&move &s (Nat0.Fast.Positive &x) &y).
        * divide et impera.
          --  leibniz (&move &s &m Nat.Fast.Unity) in |- *.
              ipso
                (distance.expansion
                  &s (Nat0.Fast.Positive (10 ^ &j)%nat_fast * &m)%nat0_fast Nat.Fast.Unity &ez &y).
          --  divide et impera.
              ++  ipso (distance.expansion &sz &mz Nat.Fast.Unity &ez &y).
              ++  divide et impera.
                  **  ipso (disjoin (Closure.Reflexive.inclusion _ _
                      (Closure.Reflexive.right.absorption &narrow &chain)), _).
                  **  divide et impera.
                      --- ipso (&move 0%bit &Q Nat.Fast.Unity).
                      --- ipso (&move 0%bit (++ &Q)%nat0_fast Nat.Fast.Unity).
    - lemma kle : (&k <= &ez)%b.
      {
        match &rest with | same | after end.
        - leibniz &same in |- *.
          ipso (Closure.Reflexive.reflexivity _).
        - ipso (Closure.Reflexive.inclusion _ _ &after).
      }
      let proof nn := modus aequans (&signed_order_subtraction_nonnegativity _ _), &kle.
      exists &k, Nat.Fast.Unity, (Nat0.Fast.Positive (scale (&ez - &k)%b) * &mz)%nat0_fast.
      match (Nat0.Fast.multiplication.identity (&Q * Nat0.Fast.Positive &y + &R)%nat0_fast)
        with | one_q _ end.
      match (Nat0.Fast.multiplication.identity &m) with | one_m _ end.
      match (Nat0.Fast.multiplication.identity &Q) with | one_low _ end.
      match (Nat0.Fast.multiplication.identity (++ &Q)%nat0_fast) with | one_high _ end.
      divide et impera.
      + leibniz &one_q, &whole in |- *.
        quod idem est.
      + divide et impera.
        * leibniz &one_m in |- *.
          ipso (distance.expansion &s &m Nat.Fast.Unity &k &y).
        * divide et impera.
          --  let proof t := distance.rescaling &sz &mz Nat.Fast.Unity (&ez - &k)%b &k.
              leibniz
                (&signed_addition_inversion_subtraction &ez &k), (scaling.negation _ &nn)
                in &t.
              leibniz &t in |- *.
              ipso
                (distance.expansion
                  &sz (Nat0.Fast.Positive (scale (&ez - &k)%b) * &mz)%nat0_fast
                  Nat.Fast.Unity &k &y).
          --  divide et impera.
              ++  leibniz &one_low, &one_high in |- *.
                  match
                    (Ordered.order.strict.trichotomy (compare := Nat0.Fast.compare)
                      (Nat0.Fast.Positive (scale (&ez - &k)%b) * &mz)%nat0_fast &Q)
                    with | less | rest' end.
                  **  ipso (disjoin (Closure.Reflexive.inclusion _ _ &less), _).
                  **  match &rest' with | same | more end.
                      --- leibniz &same in |- *.
                          ipso (disjoin (Closure.Reflexive.reflexivity _), _).
                      --- let proof s1 := &order_succession _ _ &more.
                          leibniz <- (&incrementation_specification &Q) in &s1.
                          ipso (disjoin _, &s1).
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
  leibniz &eqq, &eqr, &eqw in |- *.
  match
    (closeness.specification &s &sz &y &g &t &Q &R &r' &m &v &hr' &choice' &gap)
    with | near same end.
  divide et impera.
  - ipso &near.
  - intro h.
    match (&same &h) with | one | rest end.
    + match &one with | ss vv end.
      leibniz &ss, &vv in |- *.
      ipso (disjoin (refl _), _).
    + match &rest with | both | tie end.
      * match &both with | vz mz' end.
        leibniz &vz, &mz' in |- *.
        ipso (disjoin (trans (value.zero &sz &y &g), (symm (value.zero &s &y &g))), _).
      * match &tie with | rt vq end.
        lemma av
          : Rational.abs (value &sz (&v * Nat0.Fast.Positive &y)%nat0_fast &y &g)
            = value 0%bit &v Nat.Fast.Unity &g.
        {
          leibniz (distance.magnitude &sz (&v * Nat0.Fast.Positive &y)%nat0_fast &y &g) in |- *.
          ipso (symm (distance.expansion 0%bit &v Nat.Fast.Unity &g &y)).
        }
        lemma decided
          : (&m = &Q /\ &up &Q = false) \/ (&m = (++ &Q)%nat0_fast /\ &up &Q = true).
        {
          match &ch with | lo | hi end.
          - match &lo with | l1 l2 end.
            match &l2 with | _ l3 end.
            ipso (disjoin (conjoin &l1, (&l3 &rt)), _).
          - match &hi with | h1 h2 end.
            match &h2 with | _ h3 end.
            ipso (disjoin _, (conjoin &h1, (&h3 &rt))).
        }
        lemma which
          : Rational.abs (value &sz (&v * Nat0.Fast.Positive &y)%nat0_fast &y &g)
              = value 0%bit &Q Nat.Fast.Unity &k
            \/ Rational.abs (value &sz (&v * Nat0.Fast.Positive &y)%nat0_fast &y &g)
              = value 0%bit (++ &Q)%nat0_fast Nat.Fast.Unity &k.
        {
          leibniz &av in |- *.
          match &vq with | lq | hq end.
          - leibniz &lq, <- &eqlow in |- *.
            ipso (disjoin (refl _), _).
          - leibniz &hq, <- &eqhigh in |- *.
            ipso (disjoin _, (refl _)).
        }
        ipso (disjoin _, (conjoin &decided, &which)).
Qed.

(* An exact zero rounds to [+0] whatever its sign. *)
(* IEEE754.Laws.rounding.zero *)
Theorem zero
  : forall (m : Rounding) (s : Bit) (d : Nat.Fast) (e : Bin.Signed),
      round m s 0%nat0_fast d e = zero.positive.
Proof.
  intros m s d e.
  match &m with | | end; quod idem est.
Qed.

(* A value that is not zero keeps its sign, also when it rounds to zero or
 * overflows.
 *)
(* IEEE754.Laws.rounding.sign *)
Theorem sign
  : forall (m : Rounding) (s : Bit) (a : Nat.Fast) (d : Nat.Fast) (e : Bin.Signed),
      test.sign.minus (round m s a d e) = Bit.convert.into.bool s.
Proof.
  intros m s a d e.
  match &m with | | end.
  - ipso (rounding.signing _ &s &a &d &e).
  - ipso (rounding.signing _ &s &a &d &e).
Qed.

(* A value that a finite number already has is returned unchanged, the sign
 * of zero aside.
 *)
(* IEEE754.Laws.rounding.representability *)
Theorem representability
  : forall (m : Rounding) (s : Bit) (n : Nat0.Fast) (d : Nat.Fast) (e : Bin.Signed) (x : T),
      convert.into.rational x = Some (value s n d e)
      -> convert.into.rational (round m s n d e) = Some (value s n d e).
Proof.
  intros m s n d e x v.
  match &n with | | a end.
  - leibniz (rounding.zero &m &s &d &e), (value.zero &s &d &e) in |- *.
    ipso (narrowing.rational.zero zero.positive 0%bit (conversion.representation.retraction _)).
  - match &m with | | end.
    + ipso (rounding.exactness _ &s &a &d &e &x &v).
    + ipso (rounding.exactness _ &s &a &d &e &x &v).
Qed.

(* A value at or past [(2^(p + 1) - 1) * 2^(emax - p)], which is
 * [2^emax * (2 - 2^-p)], rounds to the infinity of its sign.
 *)
(* IEEE754.Laws.rounding.overflow *)
Theorem overflow
  : forall (m : Rounding) (s : Bit) (n : Nat0.Fast) (d : Nat.Fast) (e : Bin.Signed),
      (value 0%bit
        (Nat0.Fast.sub.saturating
          (Nat0.Fast.Positive ((10 ^ F.precision) :: 0)%nat_fast) 1%nat0_fast)
        Nat.Fast.Unity (F.exponent.maximum - F.precision)%b
      <= value 0%bit n d e)%q
      -> round m s n d e = convert.from.representation (Representation.Infinity s).
Proof.
  lemma order_strict_irreflexivity : forall (n : Nat0.Fast), ~ (n < n)%nat0_fast.
  {
    intro n.
    mutatis mutandis in |- *.
    ipso (Nat0.order.strict.irreflexivity (Nat0.Fast.convert.into.nat0 &n)).
  }
  lemma positive_order_positivity
    : forall (x : Nat.Fast), (0 < Nat0.Fast.Positive x)%nat0_fast.
  {
    intro x.
    mutatis mutandis in |- *.
    ipso (Nat0.positive.order.positivity (Nat.Fast.convert.into.nat &x)).
  }
  intros m s n d e t.
  match &n with | | a end.
  - leibniz (value.zero 0%bit &d &e) in &t.
    match rounding.threshold with | _ wide end.
    match
      (Nat0.Fast.sub.saturating
        (Nat0.Fast.Positive ((10 ^ F.precision) :: 0)%nat_fast) 1%nat0_fast)
      with | | r end |- c.
    + ex
        (&order_strict_irreflexivity _
          (Closure.Reflexive.right.absorption
            (&positive_order_positivity (10 ^ F.precision)%nat_fast) &wide))
        quodlibet.
    + let proof p := value.positivity &r Nat.Fast.Unity (F.exponent.maximum - F.precision)%b.
      ex
        (Ordered.order.strict.irreflexivity (compare := Rational.compare) _
          (Closure.Reflexive.right.absorption &p &t))
        quodlibet.
  - match &m with | | end.
    + ipso
        (congru convert.from.representation,
          (rounding.saturation _ rounding.oddness &s &a &d &e &t)).
    + ipso
        (congru convert.from.representation,
          (rounding.saturation
            (fun (_ : Nat0.Fast) . true)
            (fun (q : Nat0.Fast)
                (_ : (++ q)%nat0_fast = Nat0.Fast.Positive (10 ^ F.precision)%nat_fast) .
              refl true)
            &s &a &d &e &t)).
Qed.

(* IEEE754.Laws.rounding.null *)
Local Lemma null
  : forall (m : Rounding) (s : Bit) (d : Nat.Fast) (e : Bin.Signed) (r : Rational),
      convert.into.rational (round m s 0%nat0_fast d e) = Some r -> r = Rational.Zero.
Proof.
  intros m s d e r v.
  leibniz
    (rounding.zero &m &s &d &e),
    (narrowing.rational.zero zero.positive 0%bit (conversion.representation.retraction _))
    in &v.
  ipso (symm (Option.some.injectivity &v)).
Qed.

(* IEEE754.Laws.rounding.encoded *)
Local Lemma encoded
  : forall (r : Representation) (s : Bit) (m : Nat0.Fast) (e : Bin.Signed)
      (a : Assert (Representation.test.bounds.normal m e || Representation.test.bounds.subnormal m e)%bool),
      convert.into.representation (convert.from.representation r) = Representation.Finite s m e a
      -> r = Representation.Finite s m e a.
Proof.
  intros r s m e a h.
  leibniz (conversion.representation.retraction &r) in &h.
  ipso &h.
Qed.

(* The significand of a finite result is the rounded quotient, or [2^(p - 1)]
 * when that carried.
 *)
(* IEEE754.Laws.rounding.significand *)
Local Lemma significand
  : forall (s : Bit) (m0 : Nat0.Fast) (k : Bin.Signed) (s' : Bit) (m : Nat0.Fast) (e' : Bin.Signed)
      (a : Assert (Representation.test.bounds.normal m e' || Representation.test.bounds.subnormal m e')%bool),
      round.representation s m0 k = Representation.Finite s' m e' a
      -> m = m0 \/ m = Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast.
Proof.
  intros s m0 k s' m e' a h.
  lemma pick
    : forall (r : Representation),
        r = Representation.Finite &s' &m &e' &a
        -> match r with
            | Representation.Finite _ m1 _ _ => &m = m1
            | _                              => Falsum
            end.
  {
    intros r e.
    leibniz &e in |- *.
    quod idem est.
  }
  lemma guarded
    : forall (m1 : Nat0.Fast) (k1 : Bin.Signed),
        Option.unwrap.or (Representation.Infinity &s)
          (Assert.guard
            (Representation.test.bounds.normal m1 k1 || Representation.test.bounds.subnormal m1 k1)%bool
            (Representation.Finite &s m1 k1))
        = Representation.Finite &s' &m &e' &a
        -> &m = m1.
  {
    intros m1 k1 g.
    match
      (guarding (Representation.Infinity &s)
        (Representation.test.bounds.normal &m1 &k1 || Representation.test.bounds.subnormal &m1 &k1)%bool
        (Representation.Finite &s &m1 &k1))
      with | i | f end.
    - leibniz &i in &g.
      ex &g quodlibet.
    - match &f with | p q end.
      leibniz &q in &g.
      ipso (&pick _ &g).
  }
  match (Nat0.Fast.less_than &m0 (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast))
    with | | end |- lt.
  - lemma unfolded
      : round.representation &s &m0 &k
        = match &m0 with
          | Nat0.Fast.Zero       => Representation.Zero &s
          | Nat0.Fast.Positive _ =>
              match
                Bin.Signed.less_than_or_equal_to
                  &k (F.exponent.maximum - F.width.significand.trailing)%b
              with
              | true  =>
                  Option.unwrap.or (Representation.Infinity &s)
                    (Assert.guard
                      (Representation.test.bounds.normal &m0 &k || Representation.test.bounds.subnormal &m0
                        &k)%bool
                      (Representation.Finite &s &m0 &k))
              | false => Representation.Infinity &s
              end
          end.
    {
      simpl round.representation in |- *.
      leibniz &lt in |- *.
      quod idem est.
    }
    leibniz &unfolded in &h.
    match &m0 with | | mm end.
    + ex &h quodlibet.
    + match
        (Bin.Signed.less_than_or_equal_to
          &k (F.exponent.maximum - F.width.significand.trailing)%b)
        with | | end |- c.
      * ipso (disjoin (&guarded _ _ &h), _).
      * let proof h : Representation.Infinity &s = Representation.Finite &s' &m &e' &a := &h.
        ex &h quodlibet.
  - lemma unfolded
      : round.representation &s &m0 &k
        = match
            Bin.Signed.less_than_or_equal_to
              (&k + 1)%b (F.exponent.maximum - F.width.significand.trailing)%b
          with
          | true  =>
              Option.unwrap.or (Representation.Infinity &s)
                (Assert.guard
                  (Representation.test.bounds.normal
                    (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
                    (&k + 1)%b
                    || Representation.test.bounds.subnormal
                      (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
                      (&k + 1)%b)%bool
                  (Representation.Finite
                    &s (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
                    (&k + 1)%b))
          | false => Representation.Infinity &s
          end.
    {
      simpl round.representation in |- *.
      leibniz &lt in |- *.
      quod idem est.
    }
    leibniz &unfolded in &h.
    match
      (Bin.Signed.less_than_or_equal_to
        (&k + 1)%b (F.exponent.maximum - F.width.significand.trailing)%b)
      with | | end |- c.
    + ipso (disjoin _, (&guarded _ _ &h)).
    + let proof h : Representation.Infinity &s = Representation.Finite &s' &m &e' &a := &h.
      ex &h quodlibet.
Qed.

(* Every power [2^b] is even. *)
(* IEEE754.Laws.rounding.evenness *)
Local Lemma evenness
  : forall (b : Nat.Fast),
      forsome (h : Nat0.Fast),
        Nat0.Fast.Positive (10 ^ b)%nat_fast = (Nat0.Fast.Positive 10%nat_fast * h)%nat0_fast.
Proof.
  intro b.
  match &b with | | c by IH | c by IH end per Nat.Fast.induction.
  - exists (Nat0.Fast.Positive Nat.Fast.Unity).
    quod idem est.
  - match &IH with | h0 e0 end.
    exists (&h0 * Nat0.Fast.Positive (10 ^ &c)%nat_fast)%nat0_fast.
    lemma square
      : Nat0.Fast.Positive (10 ^ (&c :: 0))%nat_fast
        = (Nat0.Fast.Positive (10 ^ &c)%nat_fast * Nat0.Fast.Positive (10 ^ &c)%nat_fast)%nat0_fast.
    {
      quod idem est.
    }
    leibniz &square, &e0 in |- *.
    ipso
      (Nat0.Fast.multiplication.associativity
        (Nat0.Fast.Positive 10%nat_fast) &h0 (Nat0.Fast.Positive 10%nat_fast * &h0)%nat0_fast).
  - exists (Nat0.Fast.Positive (10 ^ &c * 10 ^ &c)%nat_fast).
    quod idem est.
Qed.

(* The rule of [ties.even] leaves an even integer, zero aside. *)
(* IEEE754.Laws.rounding.balance *)
Local Lemma balance
  : forall (q : Nat0.Fast) (m : Nat0.Fast),
      (m = q
        /\ (fun (q : Nat0.Fast) .
              match q with
              | Nat0.Fast.Zero                             => false
              | Nat0.Fast.Positive Nat.Fast.Unity          => true
              | Nat0.Fast.Positive (Nat.Fast.AppendZero _) => false
              | Nat0.Fast.Positive (Nat.Fast.AppendOne _)  => true
              end) q
          = false)
      \/ (m = (++ q)%nat0_fast
        /\ (fun (q : Nat0.Fast) .
              match q with
              | Nat0.Fast.Zero                             => false
              | Nat0.Fast.Positive Nat.Fast.Unity          => true
              | Nat0.Fast.Positive (Nat.Fast.AppendZero _) => false
              | Nat0.Fast.Positive (Nat.Fast.AppendOne _)  => true
              end) q
          = true)
      -> (0 < m)%nat0_fast
      -> forsome (h : Nat0.Fast), m = (Nat0.Fast.Positive 10%nat_fast * h)%nat0_fast.
Proof.
  lemma order_strict_irreflexivity : forall (n : Nat0.Fast), ~ (n < n)%nat0_fast.
  {
    intro n.
    mutatis mutandis in |- *.
    ipso (Nat0.order.strict.irreflexivity (Nat0.Fast.convert.into.nat0 &n)).
  }
  intros q m c p.
  match &q with | | t end.
  - match &c with | lo | hi end.
    + match &lo with | mq _ end.
      leibniz &mq in &p.
      ex (&order_strict_irreflexivity _ &p) quodlibet.
    + match &hi with | _ f end.
      let proof f : false = true := &f.
      ex &f quodlibet.
  - match &t with | | u | u end.
    + match &c with | lo | hi end.
      * match &lo with | _ f end.
        let proof f : true = false := &f.
        ex &f quodlibet.
      * match &hi with | mq _ end.
        exists (Nat0.Fast.Positive Nat.Fast.Unity).
        leibniz &mq in |- *.
        quod idem est.
    + match &c with | lo | hi end.
      * match &lo with | mq _ end.
        exists (Nat0.Fast.Positive &u).
        leibniz &mq in |- *.
        quod idem est.
      * match &hi with | _ f end.
        let proof f : false = true := &f.
        ex &f quodlibet.
    + match &c with | lo | hi end.
      * match &lo with | _ f end.
        let proof f : true = false := &f.
        ex &f quodlibet.
      * match &hi with | mq _ end.
        exists (Nat0.Fast.Positive (++ &u)%nat_fast).
        leibniz &mq in |- *.
        quod idem est.
Qed.

(* The result, when finite, is a finite value nearest to the exact value. *)
(* IEEE754.Laws.rounding.nearest *)
Theorem nearest
  : forall (m : Rounding) (s : Bit) (n : Nat0.Fast) (d : Nat.Fast) (e : Bin.Signed) (z : T)
      (r : Rational) (w : Rational),
      convert.into.rational (round m s n d e) = Some r
      -> convert.into.rational z = Some w
      -> (Rational.abs (value s n d e - r)%q <= Rational.abs (value s n d e - w)%q)%q.
Proof.
  intros m s n d e z r w hr hw.
  match &n with | | a end.
  - leibniz
      (rounding.null &m &s &d &e &r &hr), (value.zero &s &d &e),
      (Rational.subtraction.specification Rational.Zero Rational.Zero),
      (Rational.addition.right.inverse Rational.Zero),
      (Rational.magnitude.identity Rational.Zero (Closure.Reflexive.reflexivity _)),
      (Rational.subtraction.specification Rational.Zero &w),
      (Rational.addition.left.identity (Rational.negate &w)),
      (Rational.negation.magnitude &w)
      in |- *.
    ipso (Rational.magnitude.nonnegativity &w).
  - match &m with | | end.
    + match (rounding.proximity _ &s &a &d &e &z &r &w &hr &hw) with | near _ end.
      ipso &near.
    + match (rounding.proximity _ &s &a &d &e &z &r &w &hr &hw) with | near _ end.
      ipso &near.
Qed.

(* In the normal range the result of any tie rule is within [|q| * 2^-p] of
 * the exact value [q].
 *)
(* IEEE754.Laws.rounding.bound *)
Local Lemma bound
  : forall (up : Nat0.Fast -> Bool) (s : Bit) (a : Nat.Fast) (d : Nat.Fast) (e : Bin.Signed)
      (r : Rational),
      (value 0%bit 1%nat0_fast Nat.Fast.Unity F.exponent.minimum <= Rational.abs (value s a d e))%q
      -> convert.into.rational (convert.from.representation (round.nearest up s a d e)) = Some r
      -> (Rational.abs (r - value s a d e)%q
          <= Rational.abs (value s a d e)
            * value 0%bit 1%nat0_fast Nat.Fast.Unity (Bin.Signed.negate F.precision))%q.
Proof.
  lemma signed_addition_inversion_subtraction
    : forall (x : Bin.Signed) (y : Bin.Signed), ((x - y) + y = x)%b.
  {
    intros x y.
    mutatis mutandis in |- *.
    let proof facto := Integer.addition.inversion.subtraction
      (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y).
    ipso facto.
  }
  lemma addition_order_accumulation
    : forall (a : Nat0.Fast) (b : Nat0.Fast) (c : Nat0.Fast) (d : Nat0.Fast),
        (a <= c -> b <= d -> a + b <= c + d)%nat0_fast.
  {
    intros a b c d h k.
    mutatis mutandis in &h, &k |- *.
    let proof facto := Nat0.addition.order.accumulation
      (Nat0.Fast.convert.into.nat0 &a) (Nat0.Fast.convert.into.nat0 &b)
      (Nat0.Fast.convert.into.nat0 &c) (Nat0.Fast.convert.into.nat0 &d) &h &k.
    ipso facto.
  }
  lemma addition_order_monotonicity
    : forall (k : Nat0.Fast) (m : Nat0.Fast) (n : Nat0.Fast), (m <= n -> k + m <= k + n)%nat0_fast.
  {
    intros k m n h.
    mutatis mutandis in &h |- *.
    let proof facto := Nat0.addition.order.monotonicity
      (Nat0.Fast.convert.into.nat0 &k) (Nat0.Fast.convert.into.nat0 &m)
      (Nat0.Fast.convert.into.nat0 &n) &h.
    ipso facto.
  }
  lemma division_specification
    : forall (n : Nat0.Fast) (d : Nat.Fast),
        (((n /. d) * (Nat0.Fast.Positive d)) + (n %. d) = n
        /\ (n %. d) < Nat0.Fast.Positive d)%nat0_fast.
  {
    intros n d.
    match
      (Nat0.division.specification (Nat0.Fast.convert.into.nat0 &n) (Nat.Fast.convert.into.nat &d))
      with | e l end.
    divide et impera.
    - mutatis mutandis in |- *.
      ipso &e.
    - mutatis mutandis in |- *.
      ipso &l.
  }
  lemma incrementation_specification
    : forall (n : Nat0.Fast), ((++ n) = n + (Nat0.Fast.Positive Nat.Fast.Unity))%nat0_fast.
  {
    intro n.
    mutatis mutandis in |- *.
    leibniz
      (Nat0.incrementation.specification (Nat0.Fast.convert.into.nat0 &n)),
      (Nat0.addition.commutativity (Nat0.Positive Nat.One) (Nat0.Fast.convert.into.nat0 &n))
      in |- *.
    quod idem est.
  }
  lemma multiplication_left_doubling
    : forall (n : Nat0.Fast), ((Nat0.Fast.Positive 10%nat_fast) * n = n + n)%nat0_fast.
  {
    intro n.
    mutatis mutandis in |- *.
    ipso (Nat0.multiplication.left.doubling (Nat0.Fast.convert.into.nat0 &n)).
  }
  lemma multiplication_left_order_monotonicity
    : forall (k : Nat0.Fast) (m : Nat0.Fast) (n : Nat0.Fast), (m <= n -> k * m <= k * n)%nat0_fast.
  {
    intros k m n h.
    mutatis mutandis in &h |- *.
    let proof facto := Nat0.multiplication.left.order.monotonicity
      (Nat0.Fast.convert.into.nat0 &k) (Nat0.Fast.convert.into.nat0 &m)
      (Nat0.Fast.convert.into.nat0 &n) &h.
    ipso facto.
  }
  intros up s a d e r hn hr.
  let proof rv := rounding.result &up &s &a &d &e &r &hr.
  leibniz &rv in |- *.
  leibniz (distance.magnitude &s a &d &e) in &hn |- *.
  leibniz (distance.contraction a &d &e F.precision) in |- *.
  match (rounding.range &a &d &e) with | upper lower end.
  simpl round.quotient in |- *.
  let k := round.quantum &a &d &e in &upper, &lower |- *.
  lemma qk
    : forall (s' : Bit),
        value s' a &d &e
        = value s' (Nat0.Fast.Positive (scale (&e - &k)%b * &a)%nat_fast)
            (scale (Bin.Signed.negate (&e - &k)%b) * &d)%nat_fast &k.
  {
    intro s'.
    let proof t := distance.rescaling &s' a &d (&e - &k)%b &k.
    leibniz (&signed_addition_inversion_subtraction &e &k) in &t.
    ipso &t.
  }
  lemma tk
    : value 0%bit a (&d * 10 ^ F.precision)%nat_fast &e
      = value 0%bit (Nat0.Fast.Positive (scale (&e - &k)%b * &a)%nat_fast)
          (scale (Bin.Signed.negate (&e - &k)%b) * &d * 10 ^ F.precision)%nat_fast &k.
  {
    let proof t := distance.rescaling 0%bit a (&d * 10 ^ F.precision)%nat_fast (&e - &k)%b
      &k.
    leibniz
      (&signed_addition_inversion_subtraction &e &k),
      <- (Nat.Fast.multiplication.associativity
        (scale (Bin.Signed.negate (&e - &k)%b)) &d (10 ^ F.precision)%nat_fast)
      in &t.
    ipso &t.
  }
  leibniz (&qk &s), &tk in |- *.
  leibniz (&qk 0%bit) in &hn.
  let x := (scale (&e - &k)%b * &a)%nat_fast in &hn |- *.
  let y := (scale (Bin.Signed.negate (&e - &k)%b) * &d)%nat_fast in &hn |- *.
  let proof upper
    : (Nat0.Fast.Positive &x
      < Nat0.Fast.Positive (10 ^ F.precision)%nat_fast * Nat0.Fast.Positive &y)%nat0_fast
    := &upper.
  let proof lower
    : &k = (F.exponent.minimum - F.width.significand.trailing)%b
      \/ (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast * Nat0.Fast.Positive &y
        <= Nat0.Fast.Positive &x)%nat0_fast
    := &lower.
  let proof x := &x.
  let proof y := &y.
  let proof k := &k.
  lemma normal
    : (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast * Nat0.Fast.Positive &y
      <= Nat0.Fast.Positive &x)%nat0_fast.
  {
    match &lower with | least | wide end.
    - match
        (Ordered.order.strict.trichotomy (compare := Nat0.Fast.compare)
          (Nat0.Fast.Positive &x)
          (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast * Nat0.Fast.Positive
            &y)%nat0_fast)
        with | less | rest end.
      + let proof t
          := distance.rescaling 0%bit 1%nat0_fast Nat.Fast.Unity F.width.significand.trailing &k.
        leibniz
          &least,
          (Bin.Signed.addition.commutativity
            F.width.significand.trailing (F.exponent.minimum -
              F.width.significand.trailing)%b),
          (&signed_addition_inversion_subtraction F.exponent.minimum
            F.width.significand.trailing)
          in &t.
        leibniz &least in &hn.
        leibniz &t in &hn.
        match (Nat0.Fast.multiplication.identity (Nat0.Fast.Positive &x)) with | _ xunit end.
        match
          (Nat0.Fast.multiplication.identity
            (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast))
          with | _ tunit end.
        lemma l
          : (Nat0.Fast.Positive &x * Nat0.Fast.Positive Nat.Fast.Unity
            < (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast * 1%nat0_fast)
              * Nat0.Fast.Positive &y)%nat0_fast.
        {
          leibniz &xunit, &tunit in |- *.
          ipso &less.
        }
        let proof l'
          := modus aequans
            (value.order
              (Nat0.Fast.Positive &x) &y
              (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast *
                1%nat0_fast)%nat0_fast
              (Nat.Fast.Unity * Nat.Fast.Unity)%nat_fast
              (F.exponent.minimum - F.width.significand.trailing)%b),
            &l.
        ex
          (Ordered.order.strict.irreflexivity (compare := Rational.compare) _
            (Closure.Reflexive.left.absorption &hn &l'))
          quodlibet.
      + match &rest with | same | greater end.
        * leibniz &same in |- *.
          ipso (Closure.Reflexive.reflexivity _).
        * ipso (Closure.Reflexive.inclusion _ _ &greater).
    - ipso &wide.
  }
  lemma finish
    : forall (c : Nat0.Fast),
        (c + c <= Nat0.Fast.Positive &y)%nat0_fast
        -> (value 0%bit c &y &k
          <= value 0%bit (Nat0.Fast.Positive &x) (&y * 10 ^ F.precision)%nat_fast &k)%q.
  {
    intros c h.
    leibniz <- (&multiplication_left_doubling &c) in &h.
    let proof one
      := &multiplication_left_order_monotonicity
        (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast) _ _ &h.
    let proof two := Closure.Reflexive.transitivity _ _ _ &one &normal.
    leibniz
      <- (Nat0.Fast.multiplication.associativity
        (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
        (Nat0.Fast.Positive 10%nat_fast) &c),
      (Nat0.Fast.multiplication.commutativity
        (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
        (Nat0.Fast.Positive 10%nat_fast)),
      <- rounding.binade,
      (Nat0.Fast.multiplication.commutativity (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast) &c)
      in &two.
    let proof three
      := &multiplication_left_order_monotonicity (Nat0.Fast.Positive &y) _ _ &two.
    leibniz
      (Nat0.Fast.multiplication.commutativity
        (Nat0.Fast.Positive &y) (&c * Nat0.Fast.Positive (10 ^ F.precision)%nat_fast)%nat0_fast),
      (Nat0.Fast.multiplication.associativity
        &c (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast) (Nat0.Fast.Positive &y)),
      (Nat0.Fast.multiplication.commutativity
        (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast) (Nat0.Fast.Positive &y)),
      (Nat0.Fast.multiplication.commutativity (Nat0.Fast.Positive &y) (Nat0.Fast.Positive &x))
      in &three.
    ipso (distance.comparison _ _ _ _ _ &three).
  }
  match (&division_specification (Nat0.Fast.Positive &x) &y) with | whole small end.
  simpl Nat0.Fast.LessThan in &small.
  match &small with | r' hr' end.
  lemma ry
    : value &s (round.division &up &x &y) Nat.Fast.Unity &k
      = value &s (round.division &up &x &y * Nat0.Fast.Positive &y)%nat0_fast &y &k.
  {
    ipso (distance.expansion &s (round.division &up &x &y) Nat.Fast.Unity &k &y).
  }
  leibniz &ry in |- *.
  match (rounding.choice &up &x &y &r' &hr') with | lo | hi end.
  - match &lo with | md l2 end.
    match &l2 with | rr _ end.
    lemma split
      : Nat0.Fast.Positive &x
        = (round.division &up &x &y * Nat0.Fast.Positive &y + (Nat0.Fast.Positive &x %.
          &y))%nat0_fast.
    {
      leibniz &md in |- *.
      ipso (symm &whole).
    }
    leibniz
      (distance.backward &s (Nat0.Fast.Positive &x)
        (round.division &up &x &y * Nat0.Fast.Positive &y)%nat0_fast
        (Nat0.Fast.Positive &x %. &y)%nat0_fast &y &k &split)
      in |- *.
    let proof c := &addition_order_monotonicity (Nat0.Fast.Positive &x %. &y)%nat0_fast _
      _ &rr.
    leibniz &hr' in &c.
    ipso (&finish _ &c).
  - match &hi with | mu h2 end.
    match &h2 with | rr _ end.
    lemma split
      : (round.division &up &x &y * Nat0.Fast.Positive &y
        = Nat0.Fast.Positive &x + Nat0.Fast.Positive &r')%nat0_fast.
    {
      match
        (Nat0.Fast.multiplication.distributivity.over.addition
          (Nat0.Fast.Positive &y) (Nat0.Fast.Positive &x /. &y)%nat0_fast
          (Nat0.Fast.Positive Nat.Fast.Unity))
        with | _ right end.
      match (Nat0.Fast.multiplication.identity (Nat0.Fast.Positive &y)) with | one _ end.
      let proof w2
        : (((Nat0.Fast.Positive &x /. &y) * Nat0.Fast.Positive &y + (Nat0.Fast.Positive &x %. &y))
            + Nat0.Fast.Positive &r'
          = Nat0.Fast.Positive &x + Nat0.Fast.Positive &r')%nat0_fast
        := congru (fun (n : Nat0.Fast) . (n + Nat0.Fast.Positive &r')%nat0_fast), &whole.
      leibniz
        (Nat0.Fast.addition.associativity
          ((Nat0.Fast.Positive &x /. &y) * Nat0.Fast.Positive &y)%nat0_fast
          (Nat0.Fast.Positive &x %. &y)%nat0_fast (Nat0.Fast.Positive &r')),
        &hr'
        in &w2.
      leibniz
        &mu, (&incrementation_specification (Nat0.Fast.Positive &x /. &y)%nat0_fast), &right, &one in |- *.
      ipso &w2.
    }
    leibniz
      (distance.forward &s (round.division &up &x &y * Nat0.Fast.Positive &y)%nat0_fast
        (Nat0.Fast.Positive &x) (Nat0.Fast.Positive &r') &y &k &split)
      in |- *.
    let proof c
      := &addition_order_accumulation _ _ _ _ &rr
        (Closure.Reflexive.reflexivity (Nat0.Fast.Positive &r')).
    leibniz &hr' in &c.
    ipso (&finish _ &c).
Qed.

(* In the normal range the result is within [|q| * 2^-p] of the exact value
 * [q].
 *)
(* IEEE754.Laws.rounding.error *)
Theorem error
  : forall (m : Rounding) (s : Bit) (n : Nat0.Fast) (d : Nat.Fast) (e : Bin.Signed) (r : Rational),
      (value 0%bit 1%nat0_fast Nat.Fast.Unity F.exponent.minimum <= Rational.abs (value s n d e))%q
      -> convert.into.rational (round m s n d e) = Some r
      -> (Rational.abs (r - value s n d e)%q
          <= Rational.abs (value s n d e)
           * value 0%bit 1%nat0_fast Nat.Fast.Unity (Bin.Signed.negate F.precision))%q.
Proof.
  intros m s n d e r hn hr.
  match &n with | | a end.
  - leibniz
      (value.zero &s &d &e),
      (Rational.magnitude.identity Rational.Zero (Closure.Reflexive.reflexivity _))
      in &hn.
    ex
      (Ordered.order.strict.irreflexivity (compare := Rational.compare) _
        (Closure.Reflexive.right.absorption
          (value.positivity Nat.Fast.Unity Nat.Fast.Unity F.exponent.minimum) &hn))
      quodlibet.
  - match &m with | | end.
    + ipso (rounding.bound _ &s &a &d &e &r &hn &hr).
    + ipso (rounding.bound _ &s &a &d &e &r &hn &hr).
Qed.

(* Two fractions of one value round to one integer. *)
(* IEEE754.Laws.rounding.proportion *)
Local Lemma proportion
  : forall (up : Nat0.Fast -> Bool) (x1 : Nat.Fast) (y1 : Nat.Fast) (x2 : Nat.Fast) (y2 : Nat.Fast),
      (Nat0.Fast.Positive x1 * Nat0.Fast.Positive y2
      = Nat0.Fast.Positive x2 * Nat0.Fast.Positive y1)%nat0_fast
      -> round.division up x1 y1 = round.division up x2 y2.
Proof.
  lemma comparison_right_scaling
    : forall (a : Nat0.Fast) (b : Nat0.Fast) (c : Nat.Fast),
        Nat0.Fast.compare (a * (Nat0.Fast.Positive c))%nat0_fast
          (b * (Nat0.Fast.Positive c))%nat0_fast
        = Nat0.Fast.compare a b.
  {
    intros a b c.
    mutatis mutandis in |- *.
    let proof facto := Nat0.comparison.right.scaling
      (Nat0.Fast.convert.into.nat0 &a) (Nat0.Fast.convert.into.nat0 &b)
      (Nat.Fast.convert.into.nat &c).
    ipso facto.
  }
  lemma division_specification
    : forall (n : Nat0.Fast) (d : Nat.Fast),
        (((n /. d) * (Nat0.Fast.Positive d)) + (n %. d) = n
        /\ (n %. d) < Nat0.Fast.Positive d)%nat0_fast.
  {
    intros n d.
    match
      (Nat0.division.specification (Nat0.Fast.convert.into.nat0 &n) (Nat.Fast.convert.into.nat &d))
      with | e l end.
    divide et impera.
    - mutatis mutandis in |- *.
      ipso &e.
    - mutatis mutandis in |- *.
      ipso &l.
  }
  lemma division_uniqueness
    : forall (n : Nat0.Fast) (d : Nat.Fast) (m : Nat0.Fast) (r : Nat0.Fast),
        ((m * (Nat0.Fast.Positive d)) + r = n /\ r < (Nat0.Fast.Positive d)
        -> (n /. d) = m /\ (n %. d) = r)%nat0_fast.
  {
    intros n d m r h.
    match &h with | e l end.
    mutatis mutandis in &e, &l.
    match
      (Nat0.division.uniqueness
        (Nat0.Fast.convert.into.nat0 &n) (Nat.Fast.convert.into.nat &d)
        (Nat0.Fast.convert.into.nat0 &m) (Nat0.Fast.convert.into.nat0 &r) (conjoin &e, &l))
      with | q s end.
    divide et impera.
    - mutatis mutandis in |- *.
      ipso &q.
    - mutatis mutandis in |- *.
      ipso &s.
  }
  lemma multiplication_left_order_strict_monotonicity
    : forall (k : Nat0.Fast) (m : Nat0.Fast) (n : Nat0.Fast),
        (0 < k -> m < n -> k * m < k * n)%nat0_fast.
  {
    intros k m n h l.
    match &k with | | c end.
    - mutatis mutandis in &h.
      ex (Nat0.order.strict.irreflexivity _ &h) quodlibet.
    - mutatis mutandis in &l |- *.
      let proof facto := Nat0.multiplication.left.order.strict.monotonicity
        (Nat.Fast.convert.into.nat &c) (Nat0.Fast.convert.into.nat0 &m)
        (Nat0.Fast.convert.into.nat0 &n) &l.
      ipso facto.
  }
  lemma positive_order_positivity
    : forall (x : Nat.Fast), (0 < Nat0.Fast.Positive x)%nat0_fast.
  {
    intro x.
    mutatis mutandis in |- *.
    ipso (Nat0.positive.order.positivity (Nat.Fast.convert.into.nat &x)).
  }
  intros up x1 y1 x2 y2 h.
  match (&division_specification (Nat0.Fast.Positive &x1) &y1) with | w1 s1 end.
  match (&division_specification (Nat0.Fast.Positive &x2) &y2) with | w2 s2 end.
  let proof d1
    : (((Nat0.Fast.Positive &x1 /. &y1) * Nat0.Fast.Positive &y1 + (Nat0.Fast.Positive &x1 %. &y1))
        * Nat0.Fast.Positive &y2
      = Nat0.Fast.Positive &x1 * Nat0.Fast.Positive &y2)%nat0_fast
    := congru (fun (n : Nat0.Fast) . (n * Nat0.Fast.Positive &y2)%nat0_fast), &w1.
  match
    (Nat0.Fast.multiplication.distributivity.over.addition
      (Nat0.Fast.Positive &y2)
      ((Nat0.Fast.Positive &x1 /. &y1) * Nat0.Fast.Positive &y1)%nat0_fast
      (Nat0.Fast.Positive &x1 %. &y1)%nat0_fast)
    with | _ right1 end.
  leibniz
    &right1,
    (Nat0.Fast.multiplication.associativity
      (Nat0.Fast.Positive &x1 /. &y1)%nat0_fast (Nat0.Fast.Positive &y1) (Nat0.Fast.Positive &y2))
    in &d1.
  let proof d2
    : (((Nat0.Fast.Positive &x2 /. &y2) * Nat0.Fast.Positive &y2 + (Nat0.Fast.Positive &x2 %. &y2))
        * Nat0.Fast.Positive &y1
      = Nat0.Fast.Positive &x2 * Nat0.Fast.Positive &y1)%nat0_fast
    := congru (fun (n : Nat0.Fast) . (n * Nat0.Fast.Positive &y1)%nat0_fast), &w2.
  match
    (Nat0.Fast.multiplication.distributivity.over.addition
      (Nat0.Fast.Positive &y1)
      ((Nat0.Fast.Positive &x2 /. &y2) * Nat0.Fast.Positive &y2)%nat0_fast
      (Nat0.Fast.Positive &x2 %. &y2)%nat0_fast)
    with | _ right2 end.
  leibniz
    &right2,
    (Nat0.Fast.multiplication.associativity
      (Nat0.Fast.Positive &x2 /. &y2)%nat0_fast (Nat0.Fast.Positive &y2) (Nat0.Fast.Positive &y1)),
    (Nat0.Fast.multiplication.commutativity (Nat0.Fast.Positive &y2) (Nat0.Fast.Positive &y1)),
    <- &h
    in &d2.
  let proof b1
    := &multiplication_left_order_strict_monotonicity
      (Nat0.Fast.Positive &y2) _ _ (&positive_order_positivity &y2) &s1.
  leibniz
    (Nat0.Fast.multiplication.commutativity
      (Nat0.Fast.Positive &y2) (Nat0.Fast.Positive &x1 %. &y1)%nat0_fast),
    (Nat0.Fast.multiplication.commutativity (Nat0.Fast.Positive &y2) (Nat0.Fast.Positive &y1))
    in &b1.
  let proof b2
    := &multiplication_left_order_strict_monotonicity
      (Nat0.Fast.Positive &y1) _ _ (&positive_order_positivity &y1) &s2.
  leibniz
    (Nat0.Fast.multiplication.commutativity
      (Nat0.Fast.Positive &y1) (Nat0.Fast.Positive &x2 %. &y2)%nat0_fast)
    in &b2.
  match
    (&division_uniqueness
      (Nat0.Fast.Positive &x1 * Nat0.Fast.Positive &y2)%nat0_fast (&y1 * &y2)%nat_fast
      (Nat0.Fast.Positive &x1 /. &y1)%nat0_fast
      ((Nat0.Fast.Positive &x1 %. &y1) * Nat0.Fast.Positive &y2)%nat0_fast
      (conjoin &d1, &b1))
    with | q1 r1 end.
  match
    (&division_uniqueness
      (Nat0.Fast.Positive &x1 * Nat0.Fast.Positive &y2)%nat0_fast (&y1 * &y2)%nat_fast
      (Nat0.Fast.Positive &x2 /. &y2)%nat0_fast
      ((Nat0.Fast.Positive &x2 %. &y2) * Nat0.Fast.Positive &y1)%nat0_fast
      (conjoin &d2, &b2))
    with | q2 r2 end.
  let proof qe := trans (symm &q1), &q2.
  let proof re := trans (symm &r1), &r2.
  lemma ce
    : Nat0.Fast.compare
        (Nat0.Fast.Positive &x1 %. &y1 + Nat0.Fast.Positive &x1 %. &y1)%nat0_fast
        (Nat0.Fast.Positive &y1)
      = Nat0.Fast.compare
          (Nat0.Fast.Positive &x2 %. &y2 + Nat0.Fast.Positive &x2 %. &y2)%nat0_fast
          (Nat0.Fast.Positive &y2).
  {
    leibniz
      <- (&comparison_right_scaling
        (Nat0.Fast.Positive &x1 %. &y1 + Nat0.Fast.Positive &x1 %. &y1)%nat0_fast
        (Nat0.Fast.Positive &y1) &y2),
      <- (&comparison_right_scaling
        (Nat0.Fast.Positive &x2 %. &y2 + Nat0.Fast.Positive &x2 %. &y2)%nat0_fast
        (Nat0.Fast.Positive &y2) &y1)
      in |- *.
    match
      (Nat0.Fast.multiplication.distributivity.over.addition
        (Nat0.Fast.Positive &y2)
        (Nat0.Fast.Positive &x1 %. &y1)%nat0_fast (Nat0.Fast.Positive &x1 %. &y1)%nat0_fast)
      with | _ e1 end.
    match
      (Nat0.Fast.multiplication.distributivity.over.addition
        (Nat0.Fast.Positive &y1)
        (Nat0.Fast.Positive &x2 %. &y2)%nat0_fast (Nat0.Fast.Positive &x2 %. &y2)%nat0_fast)
      with | _ e2 end.
    leibniz
      &e1, &e2, &re,
      (Nat0.Fast.multiplication.commutativity (Nat0.Fast.Positive &y1) (Nat0.Fast.Positive &y2))
      in |- *.
    quod idem est.
  }
  simpl round.division in |- *.
  leibniz &ce, &qe in |- *.
  quod idem est.
Qed.

(* One value rounds alike however it is written. *)
(* IEEE754.Laws.rounding.coincidence *)
Local Lemma coincidence
  : forall (up : Nat0.Fast -> Bool) (s1 : Bit) (n1 : Nat0.Fast) (d1 : Nat.Fast) (e1 : Bin.Signed)
      (s2 : Bit) (n2 : Nat0.Fast) (d2 : Nat.Fast) (e2 : Bin.Signed),
      value s1 n1 d1 e1 = value s2 n2 d2 e2
      -> round.nearest up s1 n1 d1 e1 = round.nearest up s2 n2 d2 e2.
Proof.
  lemma signed_addition_inversion_subtraction
    : forall (x : Bin.Signed) (y : Bin.Signed), ((x - y) + y = x)%b.
  {
    intros x y.
    mutatis mutandis in |- *.
    let proof facto := Integer.addition.inversion.subtraction
      (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y).
    ipso facto.
  }
  intros up s1 n1 d1 e1 s2 n2 d2 e2 h.
  lemma nonzero
    : forall (s : Bit) (a : Nat.Fast) (d : Nat.Fast) (e : Bin.Signed),
        Rational.Zero = value s a d e -> Falsum.
  {
    intros s a d e z.
    match &s with | | end.
    - let proof p := value.positivity &a &d &e.
      leibniz <- &z in &p.
      ipso (Ordered.order.strict.irreflexivity (compare := Rational.compare) _ &p).
    - let proof p := value.negativity &a &d &e.
      leibniz <- &z in &p.
      ipso (Ordered.order.strict.irreflexivity (compare := Rational.compare) _ &p).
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
      simpl round.quantum in |- *.
      leibniz &ee in |- *.
      quod idem est.
    }
    simpl round.nearest, round.quotient in |- *.
    leibniz &se, &ke in |- *.
    lemma prop
      : (Nat0.Fast.Positive (scale (&e1 - round.quantum &a2 &d2 &e2)%b * &a1)%nat_fast
          * Nat0.Fast.Positive
              (scale (Bin.Signed.negate (&e2 - round.quantum &a2 &d2 &e2)%b) * &d2)%nat_fast
        = Nat0.Fast.Positive (scale (&e2 - round.quantum &a2 &d2 &e2)%b * &a2)%nat_fast
          * Nat0.Fast.Positive
              (scale (Bin.Signed.negate (&e1 - round.quantum &a2 &d2 &e2)%b) *
                &d1)%nat_fast)%nat0_fast.
    {
      let proof t1
        := distance.rescaling 0%bit a1 &d1 (&e1 - round.quantum &a2 &d2 &e2)%b
          (round.quantum &a2 &d2 &e2).
      leibniz (&signed_addition_inversion_subtraction &e1 (round.quantum &a2 &d2 &e2)) in &t1.
      let proof t2
        := distance.rescaling 0%bit a2 &d2 (&e2 - round.quantum &a2 &d2 &e2)%b
          (round.quantum &a2 &d2 &e2).
      leibniz (&signed_addition_inversion_subtraction &e2 (round.quantum &a2 &d2 &e2)) in &t2.
      let proof m := &mag.
      leibniz &t1, &t2 in &m.
      ipso (modus aequans (value.equality _ _ _ _ _), &m).
    }
    leibniz (rounding.proportion &up _ _ _ _ &prop) in |- *.
    quod idem est.
Qed.

(* IEEE754.Laws.rounding.monotonicity *)
Theorem monotonicity
  : forall (m : Rounding) (s1 : Bit) (n1 : Nat0.Fast) (d1 : Nat.Fast) (e1 : Bin.Signed)
      (s2 : Bit) (n2 : Nat0.Fast) (d2 : Nat.Fast) (e2 : Bin.Signed) (r1 : Rational)
      (r2 : Rational),
      (value s1 n1 d1 e1 <= value s2 n2 d2 e2)%q
      -> convert.into.rational (round m s1 n1 d1 e1) = Some r1
      -> convert.into.rational (round m s2 n2 d2 e2) = Some r2
      -> (r1 <= r2)%q.
Proof.
  intros m s1 n1 d1 e1 s2 n2 d2 e2 r1 r2 hq h1 h2.
  let proof N1 := rounding.nearest &m &s1 &n1 &d1 &e1 (round &m &s2 &n2 &d2 &e2) &r1 &r2 &h1 &h2.
  let proof N2 := rounding.nearest &m &s2 &n2 &d2 &e2 (round &m &s1 &n1 &d1 &e1) &r2 &r1 &h2 &h1.
  simpl Rational.LessThanOrEqualTo, Closure.Reflexive.T in |- *.
  match (Ordered.order.strict.trichotomy (compare := Rational.compare) &r1 &r2) with | less | rest
    end.
  - ipso (disjoin _, &less).
  - match &rest with | same | greater end.
    + ipso (disjoin &same, _).
    + lemma absurd : Falsum.
      {
        simpl Rational.LessThanOrEqualTo, Closure.Reflexive.T in &hq.
        match &hq with | qe | ql end.
        - lemma eqf : round &m &s1 &n1 &d1 &e1 = round &m &s2 &n2 &d2 &e2.
          {
            match &m with | | end.
            - ipso (congru convert.from.representation, (rounding.coincidence _ _ _ _ _ _ _ _ _
              &qe)).
            - ipso (congru convert.from.representation, (rounding.coincidence _ _ _ _ _ _ _ _ _
              &qe)).
          }
          leibniz &eqf, &h2 in &h1.
          let proof rr := Option.some.injectivity &h1.
          leibniz &rr in &greater.
          ipso (Ordered.order.strict.irreflexivity (compare := Rational.compare) _ &greater).
        - let q1 := value &s1 &n1 &d1 &e1 in &ql, &N1.
          let q2 := value &s2 &n2 &d2 &e2 in &ql, &N2.
          match (Ordered.order.strict.trichotomy (compare := Rational.compare) &q1 &r2)
            with | a1 | arest end.
          + let proof qr1 := Rational.order.strict.transitivity _ _ _ &a1 &greater.
            leibniz
              <- (Rational.subtraction.anticommutativity &q1 &r1),
              (Rational.negation.magnitude (&r1 - &q1)%q),
              (Rational.magnitude.identity (&r1 - &q1)%q
                (Closure.Reflexive.inclusion _ _
                  (modus aequans (Rational.order.subtraction.positivity &q1 &r1), &qr1))),
              <- (Rational.subtraction.anticommutativity &q1 &r2),
              (Rational.negation.magnitude (&r2 - &q1)%q),
              (Rational.magnitude.identity (&r2 - &q1)%q
                (Closure.Reflexive.inclusion _ _
                  (modus aequans (Rational.order.subtraction.positivity &q1 &r2), &a1)))
              in &N1.
            let proof d := Rational.order.subtraction.left.monotonicity _ _ &q1 &greater.
            ipso
              (Ordered.order.strict.irreflexivity (compare := Rational.compare) _
                (Closure.Reflexive.left.absorption &N1 &d)).
          + match &arest with | aq | a2 end.
            * leibniz &aq in &N1.
              leibniz
                <- (Rational.subtraction.anticommutativity &r2 &r1),
                (Rational.negation.magnitude (&r1 - &r2)%q),
                (Rational.magnitude.identity (&r1 - &r2)%q
                  (Closure.Reflexive.inclusion _ _
                    (modus aequans (Rational.order.subtraction.positivity &r2 &r1), &greater))),
                (Rational.subtraction.specification &r2 &r2),
                (Rational.addition.right.inverse &r2),
                (Rational.magnitude.identity Rational.Zero (Closure.Reflexive.reflexivity _))
                in &N1.
              let proof p
                := modus aequans (Rational.order.subtraction.positivity &r2 &r1), &greater.
              ipso
                (Ordered.order.strict.irreflexivity (compare := Rational.compare) _
                  (Closure.Reflexive.left.absorption &N1 &p)).
            * match (Ordered.order.strict.trichotomy (compare := Rational.compare) &r1 &q2)
                with | b1 | brest end.
              --  let proof r2q2 := Rational.order.strict.transitivity _ _ _ &greater &b1.
                  leibniz
                    (Rational.magnitude.identity (&q2 - &r2)%q
                      (Closure.Reflexive.inclusion _ _
                        (modus aequans (Rational.order.subtraction.positivity &r2 &q2), &r2q2))),
                    (Rational.magnitude.identity (&q2 - &r1)%q
                      (Closure.Reflexive.inclusion _ _
                        (modus aequans (Rational.order.subtraction.positivity &r1 &q2), &b1)))
                    in &N2.
                  let proof d := Rational.order.subtraction.right.antitonicity _ _ &q2 &greater.
                  ipso
                    (Ordered.order.strict.irreflexivity (compare := Rational.compare) _
                      (Closure.Reflexive.left.absorption &N2 &d)).
              --  match &brest with | bq | b2 end.
                  ++  leibniz <- &bq in &N2.
                      leibniz
                        (Rational.magnitude.identity (&r1 - &r2)%q
                          (Closure.Reflexive.inclusion _ _
                            (modus aequans
                              (Rational.order.subtraction.positivity &r2 &r1), &greater))),
                        (Rational.subtraction.specification &r1 &r1),
                        (Rational.addition.right.inverse &r1),
                        (Rational.magnitude.identity
                          Rational.Zero (Closure.Reflexive.reflexivity _))
                        in &N2.
                      let proof p
                        := modus aequans (Rational.order.subtraction.positivity &r2 &r1), &greater.
                      ipso
                        (Ordered.order.strict.irreflexivity (compare := Rational.compare) _
                          (Closure.Reflexive.left.absorption &N2 &p)).
                  ++  let proof q1r1 := Rational.order.strict.transitivity _ _ _ &ql &b2.
                      let proof r2q2 := Rational.order.strict.transitivity _ _ _ &a2 &ql.
                      leibniz
                        <- (Rational.subtraction.anticommutativity &q1 &r1),
                        (Rational.negation.magnitude (&r1 - &q1)%q),
                        (Rational.magnitude.identity (&r1 - &q1)%q
                          (Closure.Reflexive.inclusion _ _
                            (modus aequans
                              (Rational.order.subtraction.positivity &q1 &r1), &q1r1))),
                        (Rational.magnitude.identity (&q1 - &r2)%q
                          (Closure.Reflexive.inclusion _ _
                            (modus aequans (Rational.order.subtraction.positivity &r2 &q1), &a2)))
                        in &N1.
                      leibniz
                        (Rational.magnitude.identity (&q2 - &r2)%q
                          (Closure.Reflexive.inclusion _ _
                            (modus aequans
                              (Rational.order.subtraction.positivity &r2 &q2), &r2q2))),
                        <- (Rational.subtraction.anticommutativity &q2 &r1),
                        (Rational.negation.magnitude (&r1 - &q2)%q),
                        (Rational.magnitude.identity (&r1 - &q2)%q
                          (Closure.Reflexive.inclusion _ _
                            (modus aequans (Rational.order.subtraction.positivity &q2 &r1), &b2)))
                        in &N2.
                      let proof x1 := Rational.order.subtraction.left.monotonicity _ _ &r2 &ql.
                      let proof x2 := Rational.order.subtraction.right.antitonicity _ _ &r1 &ql.
                      let proof c1 := Closure.Reflexive.left.absorption &N1 &x1.
                      let proof c2 := Closure.Reflexive.right.absorption &c1 &N2.
                      let proof c3 := Rational.order.strict.transitivity _ _ _ &c2 &x2.
                      ipso (Ordered.order.strict.irreflexivity (compare := Rational.compare) _ &c3).
      }
      ex &absurd quodlibet.
Qed.

Module ties. (* IEEE754.Laws.rounding.ties *)

Module even. (* IEEE754.Laws.rounding.ties.even *)

(* At a tie, a value as near as the result and not its value, the
 * significand of the result is even.
 *)
(* IEEE754.Laws.rounding.ties.even.parity *)
Theorem parity
  : forall (s : Bit) (n : Nat0.Fast) (d : Nat.Fast) (e : Bin.Signed) (z : T) (r : Rational)
      (w : Rational) (s' : Bit) (m : Nat0.Fast) (e' : Bin.Signed)
      (a : Assert (Representation.test.bounds.normal m e' || Representation.test.bounds.subnormal m e')%bool),
      convert.into.representation (round.ties.even s n d e) = Representation.Finite s' m e' a
      -> convert.into.rational (round.ties.even s n d e) = Some r
      -> convert.into.rational z = Some w
      -> ~ (w = r)
      -> Rational.abs (value s n d e - r)%q = Rational.abs (value s n d e - w)%q
      -> forsome (h : Nat0.Fast), m = (Nat0.Fast.Positive 10%nat_fast * h)%nat0_fast.
Proof.
  intros s n d e z r w s' m e' a hrep hr hw ne h.
  match &n with | | b end.
  - let proof hrep
      : convert.into.representation (convert.from.representation (Representation.Zero 0%bit))
        = Representation.Finite &s' &m &e' &a
      := &hrep.
    leibniz (conversion.representation.retraction (Representation.Zero 0%bit)) in &hrep.
    ex &hrep quodlibet.
  - match (rounding.proximity _ &s &b &d &e &z &r &w &hr &hw) with | _ eqcase end.
    match (&eqcase &h) with | same | tie end.
    + ex (&ne &same) quodlibet.
    + match &tie with | decided _ end.
      let proof hr2 := rounding.encoded _ _ _ _ _ &hrep.
      simpl round.nearest in &hr2.
      match (rounding.significand _ _ _ _ _ _ _ &hr2) with | mm | carry end.
      * leibniz <- &mm in &decided.
        match (rounding.unpacking &m &e' &a) with | positive _ end.
        ipso (rounding.balance _ _ &decided &positive).
      * match (rounding.evenness F.width.significand.trailing) with | h0 e0 end.
        exists &h0.
        leibniz &carry in |- *.
        ipso &e0.
Qed.

End even. (* IEEE754.Laws.rounding.ties.even *)

Module away. (* IEEE754.Laws.rounding.ties.away *)

(* At a tie, every value as near as the result is of no larger magnitude. *)
(* IEEE754.Laws.rounding.ties.away.magnitude *)
Theorem magnitude
  : forall (s : Bit) (n : Nat0.Fast) (d : Nat.Fast) (e : Bin.Signed) (z : T) (r : Rational)
      (w : Rational),
      convert.into.rational (round.ties.away s n d e) = Some r
      -> convert.into.rational z = Some w
      -> Rational.abs (value s n d e - r)%q = Rational.abs (value s n d e - w)%q
      -> (Rational.abs w <= Rational.abs r)%q.
Proof.
  lemma incrementation_order_extensivity : forall (n : Nat0.Fast), (n < ++ n)%nat0_fast.
  {
    intro n.
    mutatis mutandis in |- *.
    ipso (Nat0.incrementation.order.extensivity (Nat0.Fast.convert.into.nat0 &n)).
  }
  intros s n d e z r w hr hw h.
  match &n with | | a end.
  - let proof rz := rounding.null Rounding.TiesToAway &s &d &e &r &hr.
    leibniz
      &rz, (value.zero &s &d &e),
      (Rational.subtraction.specification Rational.Zero Rational.Zero),
      (Rational.addition.right.inverse Rational.Zero),
      (Rational.magnitude.identity Rational.Zero (Closure.Reflexive.reflexivity _)),
      (Rational.subtraction.specification Rational.Zero &w),
      (Rational.addition.left.identity (Rational.negate &w)),
      (Rational.negation.magnitude &w)
      in &h.
    leibniz &rz, <- &h in |- *.
    ipso (Closure.Reflexive.reflexivity _).
  - match (rounding.proximity _ &s &a &d &e &z &r &w &hr &hw) with | _ eqcase end.
    match (&eqcase &h) with | same | tie end.
    + leibniz &same in |- *.
      ipso (Closure.Reflexive.reflexivity _).
    + match &tie with | decided which end.
      match &decided with | down | up end.
      * match &down with | _ f0 end.
        let proof f0 : true = false := &f0.
        ex &f0 quodlibet.
      * match &up with | mq _ end.
        let proof ar
          := trans (congru Rational.abs, (rounding.result _ &s &a &d &e &r &hr)),
            (distance.magnitude &s _ Nat.Fast.Unity _).
        leibniz &ar, &mq in |- *.
        match &which with | lw | hw' end.
        --  leibniz &lw in |- *.
            ipso
              (distance.order _ _ Nat.Fast.Unity _
                (Closure.Reflexive.inclusion _ _ (&incrementation_order_extensivity _))).
        --  leibniz &hw' in |- *.
            ipso (Closure.Reflexive.reflexivity _).
Qed.

End away. (* IEEE754.Laws.rounding.ties.away *)

End ties. (* IEEE754.Laws.rounding.ties *)

End rounding. (* IEEE754.Laws.rounding *)

(* Each test read off the kind of the representation. *)
Module testing. (* IEEE754.Laws.testing *)

(* IEEE754.Laws.testing.nan *)
Local Lemma nan
  : forall (x : T),
      test.nan x
      = match convert.into.representation x with
        | Representation.NaN _ _ _ => true
        | _                        => false
        end.
Proof.
  intro x.
  simpl test.nan, classify in |- *.
  match (convert.into.representation &x) with | s | s | s p a | s n e a end.
  - match &s with | | end; quod idem est.
  - match &s with | | end; quod idem est.
  - match (Representation.test.quiet &p) with | | end; quod idem est.
  - match (Representation.test.bounds.normal &n &e) with | | end; match &s with | | end; quod idem est.
Qed.

(* IEEE754.Laws.testing.infinite *)
Local Lemma infinite
  : forall (x : T),
      test.infinite x
      = match convert.into.representation x with
        | Representation.Infinity _ => true
        | _                         => false
        end.
Proof.
  intro x.
  simpl test.infinite, classify in |- *.
  match (convert.into.representation &x) with | s | s | s p a | s n e a end.
  - match &s with | | end; quod idem est.
  - match &s with | | end; quod idem est.
  - match (Representation.test.quiet &p) with | | end; quod idem est.
  - match (Representation.test.bounds.normal &n &e) with | | end; match &s with | | end; quod idem est.
Qed.

(* IEEE754.Laws.testing.zero *)
Local Lemma zero
  : forall (x : T),
      test.zero x
      = match convert.into.representation x with
        | Representation.Zero _ => true
        | _                     => false
        end.
Proof.
  intro x.
  simpl test.zero, classify in |- *.
  match (convert.into.representation &x) with | s | s | s p a | s n e a end.
  - match &s with | | end; quod idem est.
  - match &s with | | end; quod idem est.
  - match (Representation.test.quiet &p) with | | end; quod idem est.
  - match (Representation.test.bounds.normal &n &e) with | | end; match &s with | | end; quod idem est.
Qed.

(* IEEE754.Laws.testing.finite *)
Local Lemma finite
  : forall (x : T),
      test.finite x
      = match convert.into.representation x with
        | Representation.Zero _         => true
        | Representation.Finite _ _ _ _ => true
        | _                             => false
        end.
Proof.
  intro x.
  simpl test.finite, classify in |- *.
  match (convert.into.representation &x) with | s | s | s p a | s n e a end.
  - match &s with | | end; quod idem est.
  - match &s with | | end; quod idem est.
  - match (Representation.test.quiet &p) with | | end; quod idem est.
  - match (Representation.test.bounds.normal &n &e) with | | end; match &s with | | end; quod idem est.
Qed.

End testing. (* IEEE754.Laws.testing *)

(* Laws of [negate]. *)
Module negation. (* IEEE754.Laws.negation *)

(* IEEE754.Laws.negation.representation *)
Local Lemma representation
  : forall (x : T),
      convert.into.representation (negate x)
      = match convert.into.representation x with
        | Representation.Zero s         => Representation.Zero (~. s)%bit
        | Representation.Infinity s     => Representation.Infinity (~. s)%bit
        | Representation.NaN s n a      => Representation.NaN (~. s)%bit n a
        | Representation.Finite s n e a => Representation.Finite (~. s)%bit n e a
        end.
Proof.
  intro x.
  simpl negate in |- *.
  ipso (conversion.representation.retraction _).
Qed.

(* IEEE754.Laws.negation.involution *)
Theorem involution : forall (x : T), negate (negate x) = x.
Proof.
  intro x.
  lemma inner : convert.into.representation (negate (negate &x)) = convert.into.representation &x.
  {
    leibniz (negation.representation (negate &x)), (negation.representation &x) in |- *.
    match (convert.into.representation &x) with | s | s | s p a | s n e a end;
      leibniz (Bit.flipping.involution &s) in |- *; quod idem est.
  }
  let proof f := congru convert.from.representation, &inner.
  leibniz
    (conversion.representation.section (negate (negate &x))), (conversion.representation.section &x)
    in &f.
  ipso &f.
Qed.

(* IEEE754.Laws.negation.nan *)
Local Lemma nan : forall (x : T), test.nan (negate x) = test.nan x.
Proof.
  intro x.
  leibniz (testing.nan (negate &x)), (testing.nan &x), (negation.representation &x) in |- *.
  match (convert.into.representation &x) with | s | s | s p a | s n e a end; quod idem est.
Qed.

(* IEEE754.Laws.negation.infinity *)
Local Lemma infinity : forall (x : T), test.infinite (negate x) = test.infinite x.
Proof.
  intro x.
  leibniz (testing.infinite (negate &x)), (testing.infinite &x), (negation.representation &x)
    in |- *.
  match (convert.into.representation &x) with | s | s | s p a | s n e a end; quod idem est.
Qed.

(* IEEE754.Laws.negation.finiteness *)
Local Lemma finiteness : forall (x : T), test.finite (negate x) = test.finite x.
Proof.
  intro x.
  leibniz (testing.finite (negate &x)), (testing.finite &x), (negation.representation &x) in |- *.
  match (convert.into.representation &x) with | s | s | s p a | s n e a end; quod idem est.
Qed.

(* IEEE754.Laws.negation.sign *)
Theorem sign : forall (x : T), test.sign.minus (negate x) = Bool.negate (test.sign.minus x).
Proof.
  intro x.
  simpl test.sign.minus in |- *.
  leibniz (negation.representation &x) in |- *.
  match (convert.into.representation &x) with | s | s | s p a | s n e a end;
    match &s with | | end; quod idem est.
Qed.

(* IEEE754.Laws.negation.rational *)
Local Lemma rational
  : forall (x : T) (v : Rational),
      convert.into.rational x = Some v
      -> convert.into.rational (negate x) = Some (Rational.negate v).
Proof.
  intros x v h.
  let proof r := negation.representation &x.
  match (convert.into.representation &x) with | s | s | s p a | s n e a end |- c.
  - leibniz (narrowing.rational.zero &x &s &c) in &h.
    let proof w := Option.some.injectivity &h.
    leibniz
      <- &w, (narrowing.rational.zero (negate &x) (~. &s)%bit &r),
      (Group.inversion.identity (op := Rational.add) (inv := Rational.negate))
      in |- *.
    quod idem est.
  - simpl convert.into.rational in &h.
    leibniz &c in &h.
    ex &h quodlibet.
  - simpl convert.into.rational in &h.
    leibniz &c in &h.
    ex &h quodlibet.
  - leibniz (narrowing.rational.finite &x &s &n &e &a &c) in &h.
    let proof w := Option.some.injectivity &h.
    leibniz
      <- &w, (narrowing.rational.finite (negate &x) (~. &s)%bit &n &e &a &r),
      (combination.negation &s &n Nat.Fast.Unity &e)
      in |- *.
    quod idem est.
Qed.

End negation. (* IEEE754.Laws.negation *)

(* One value rounds alike however it is written, in either rounding. *)
(* IEEE754.Laws.coincidence *)
Local Lemma coincidence
  : forall (m : Rounding) (s1 : Bit) (n1 : Nat0.Fast) (d1 : Nat.Fast) (e1 : Bin.Signed)
      (s2 : Bit) (n2 : Nat0.Fast) (d2 : Nat.Fast) (e2 : Bin.Signed),
      value s1 n1 d1 e1 = value s2 n2 d2 e2 -> round m s1 n1 d1 e1 = round m s2 n2 d2 e2.
Proof.
  intros m s1 n1 d1 e1 s2 n2 d2 e2 h.
  match &m with | | end.
  - ipso (congru convert.from.representation, (rounding.coincidence _ _ _ _ _ _ _ _ _ &h)).
  - ipso (congru convert.from.representation, (rounding.coincidence _ _ _ _ _ _ _ _ _ &h)).
Qed.

Module addition. (* IEEE754.Laws.addition *)

Module finite. (* IEEE754.Laws.addition.finite *)

(* IEEE754.Laws.addition.finite.unfolding *)
Local Lemma unfolding
  : forall (m : Rounding) (sx : Bit) (mx : Nat0.Fast) (ex : Bin.Signed) (sy : Bit) (my : Nat0.Fast)
      (ey : Bin.Signed),
      add.finite m sx mx ex sy my ey
      = match Bit.equal_to sx sy with
        | true  =>
            round m sx
              ((Nat0.Fast.Positive (scale (ex - Bin.Signed.min ex ey)%b) * mx)
                + (Nat0.Fast.Positive (scale (ey - Bin.Signed.min ex ey)%b) * my))%nat0_fast
              Nat.Fast.Unity (Bin.Signed.min ex ey)
        | false =>
            match
              Nat0.Fast.compare
                (Nat0.Fast.Positive (scale (ex - Bin.Signed.min ex ey)%b) * mx)%nat0_fast
                (Nat0.Fast.Positive (scale (ey - Bin.Signed.min ex ey)%b) * my)%nat0_fast
            with
            | Comparison.Less    =>
                round m sy
                  (Nat0.Fast.sub.saturating
                    (Nat0.Fast.Positive (scale (ey - Bin.Signed.min ex ey)%b) * my)
                    (Nat0.Fast.Positive (scale (ex - Bin.Signed.min ex ey)%b) * mx)
                  )%nat0_fast
                  Nat.Fast.Unity (Bin.Signed.min ex ey)
            | Comparison.Equal   =>
                round m sx
                  (Nat0.Fast.sub.saturating
                    (Nat0.Fast.Positive (scale (ex - Bin.Signed.min ex ey)%b) * mx)
                    (Nat0.Fast.Positive (scale (ey - Bin.Signed.min ex ey)%b) * my)
                  )%nat0_fast
                  Nat.Fast.Unity (Bin.Signed.min ex ey)
            | Comparison.Greater =>
                round m sx
                  (Nat0.Fast.sub.saturating
                    (Nat0.Fast.Positive (scale (ex - Bin.Signed.min ex ey)%b) * mx)
                    (Nat0.Fast.Positive (scale (ey - Bin.Signed.min ex ey)%b) * my)
                  )%nat0_fast
                  Nat.Fast.Unity (Bin.Signed.min ex ey)
            end
        end.
Proof.
  intros m sx mx ex sy my ey.
  quod idem est.
Qed.

(* The sum [add.finite] gives is [round m] of the exact sum, at the lower
 * exponent.
 *)
(* IEEE754.Laws.addition.finite.alignment *)
Local Lemma alignment
  : forall (m : Rounding) (sx : Bit) (mx : Nat0.Fast) (ex : Bin.Signed) (sy : Bit) (my : Nat0.Fast)
      (ey : Bin.Signed),
      forsome (s : Bit) (n : Nat0.Fast),
        add.finite m sx mx ex sy my ey = round m s n Nat.Fast.Unity (Bin.Signed.min ex ey)
        /\ value s n Nat.Fast.Unity (Bin.Signed.min ex ey)
          = (value sx mx Nat.Fast.Unity ex + value sy my Nat.Fast.Unity ey)%q.
Proof.
  lemma signed_addition_inversion_subtraction
    : forall (x : Bin.Signed) (y : Bin.Signed), ((x - y) + y = x)%b.
  {
    intros x y.
    mutatis mutandis in |- *.
    let proof facto := Integer.addition.inversion.subtraction
      (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y).
    ipso facto.
  }
  lemma signed_order_subtraction_nonnegativity
    : forall (x : Bin.Signed) (y : Bin.Signed), (x <= y <-> 0 <= y - x)%b.
  {
    intros x y.
    divide et impera.
    - intro h.
      mutatis mutandis in &h |- *.
      let proof facto := modus aequans
        (Integer.order.subtraction.nonnegativity
          (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y)),
        &h.
      ipso facto.
    - intro h.
      mutatis mutandis in &h |- *.
      let proof facto := modus aequans
        (Integer.order.subtraction.nonnegativity
          (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y)),
        &h.
      ipso facto.
  }
  lemma subtraction_saturating_specification
    : forall (m : Nat0.Fast) (n : Nat0.Fast),
        (n <= m)%nat0_fast -> (n + Nat0.Fast.sub.saturating m n = m)%nat0_fast.
  {
    intros m n h.
    mutatis mutandis in &h |- *.
    ipso (Nat0.subtraction.saturating.specification &h).
  }
  intros m sx mx ex sy my ey.
  lemma rescale
    : forall (s : Bit) (k : Nat0.Fast) (f : Bin.Signed),
        (Bin.Signed.min &ex &ey <= f)%b
        -> value s k Nat.Fast.Unity f
          = value s (Nat0.Fast.Positive (scale (f - Bin.Signed.min &ex &ey)%b) * k)%nat0_fast
              Nat.Fast.Unity (Bin.Signed.min &ex &ey).
  {
    intros s k f h.
    let proof r
      := distance.rescaling &s &k Nat.Fast.Unity (&f - Bin.Signed.min &ex &ey)%b
        (Bin.Signed.min &ex &ey).
    leibniz
      (&signed_addition_inversion_subtraction &f (Bin.Signed.min &ex &ey)),
      (scaling.negation
        (&f - Bin.Signed.min &ex &ey)%b
        (modus aequans (&signed_order_subtraction_nonnegativity _ _), &h))
      in &r.
    ipso &r.
  }
  let proof vx
    := rescale &sx &mx &ex
      (Ordered.minimum.left.projection (compare := Bin.Signed.compare) &ex &ey).
  let proof vy
    := rescale &sy &my &ey
      (Ordered.minimum.right.projection (compare := Bin.Signed.compare) &ex &ey).
  leibniz &vx, &vy, (addition.finite.unfolding &m &sx &mx &ex &sy &my &ey) in |- *.
  let e := Bin.Signed.min &ex &ey in |- *.
  let ax := (Nat0.Fast.Positive (scale (&ex - &e)%b) * &mx)%nat0_fast in |- *.
  let ay := (Nat0.Fast.Positive (scale (&ey - &e)%b) * &my)%nat0_fast in |- *.
  match (Bit.equal_to &sx &sy) with | | end |- c.
  - leibniz <- (modus aequans (Bit.equality.reflection &sx &sy), &c) in |- *.
    exists &sx, (&ax + &ay)%nat0_fast.
    ipso (conjoin (refl _), (symm (combination.sum &sx &ax &ay Nat.Fast.Unity &e))).
  - leibniz (modus aequans (Bit.equality.refutation &sx &sy), &c) in |- *.
    match (Nat0.Fast.compare &ax &ay) with | | | end |- d.
    + let proof lt
        := modus aequans
          (Ordered.comparison.strict.specification (compare := Nat0.Fast.compare) _ _), &d.
      let proof back
        := &subtraction_saturating_specification _ _ (Closure.Reflexive.inclusion _ _ &lt).
      exists (~. &sx)%bit, (Nat0.Fast.sub.saturating &ay &ax).
      lemma twice : value &sx &ax Nat.Fast.Unity &e = value (~. ~. &sx)%bit &ax Nat.Fast.Unity &e.
      {
        leibniz (Bit.flipping.involution &sx) in |- *.
        quod idem est.
      }
      leibniz
        (Rational.addition.commutativity
          (value &sx &ax Nat.Fast.Unity &e) (value (~. &sx)%bit &ay Nat.Fast.Unity &e)),
        &twice
        in |- *.
      ipso
        (conjoin
          (refl _),
          (symm
            (combination.cancellation
              (~. &sx)%bit &ay &ax (Nat0.Fast.sub.saturating &ay &ax) Nat.Fast.Unity &e
              (symm &back)))).
    + let proof same
        := modus aequans
          (Ordered.comparison.equality.specification (compare := Nat0.Fast.compare) _ _), &d.
      let proof le : (&ay <= &ax)%nat0_fast := disjoin (symm &same), _.
      let proof back := &subtraction_saturating_specification _ _ &le.
      exists &sx, (Nat0.Fast.sub.saturating &ax &ay).
      ipso
        (conjoin
          (refl _),
          (symm
            (combination.cancellation
              &sx &ax &ay (Nat0.Fast.sub.saturating &ax &ay) Nat.Fast.Unity &e (symm &back)))).
    + let proof gt
        := modus aequans
          (Ordered.comparison.strict.transposition.specification
            (compare := Nat0.Fast.compare) _ _),
          &d.
      let proof back
        := &subtraction_saturating_specification _ _ (Closure.Reflexive.inclusion _ _ &gt).
      exists &sx, (Nat0.Fast.sub.saturating &ax &ay).
      ipso
        (conjoin
          (refl _),
          (symm
            (combination.cancellation
              &sx &ax &ay (Nat0.Fast.sub.saturating &ax &ay) Nat.Fast.Unity &e (symm &back)))).
Qed.

(* [add.finite] is symmetric in its two operands. *)
(* IEEE754.Laws.addition.finite.commutativity *)
Local Lemma commutativity
  : forall (m : Rounding) (sx : Bit) (mx : Nat0.Fast) (ex : Bin.Signed) (sy : Bit) (my : Nat0.Fast)
      (ey : Bin.Signed),
      add.finite m sx mx ex sy my ey = add.finite m sy my ey sx mx ex.
Proof.
  lemma subtraction_saturating_inversion_addition
    : forall (m : Nat0.Fast) (n : Nat0.Fast), Nat0.Fast.sub.saturating (m + n)%nat0_fast n = m.
  {
    intros m n.
    mutatis mutandis in |- *.
    let proof facto := Nat0.subtraction.saturating.inversion.addition
      (Nat0.Fast.convert.into.nat0 &m) (Nat0.Fast.convert.into.nat0 &n).
    ipso facto.
  }
  intros m sx mx ex sy my ey.
  leibniz
    (addition.finite.unfolding &m &sx &mx &ex &sy &my &ey),
    (addition.finite.unfolding &m &sy &my &ey &sx &mx &ex),
    (Ordered.minimum.commutativity (compare := Bin.Signed.compare) &ey &ex)
    in |- *.
  let e := Bin.Signed.min &ex &ey in |- *.
  let ax := (Nat0.Fast.Positive (scale (&ex - &e)%b) * &mx)%nat0_fast in |- *.
  let ay := (Nat0.Fast.Positive (scale (&ey - &e)%b) * &my)%nat0_fast in |- *.
  leibniz
    (Ordered.antisymmetry (compare := Nat0.Fast.compare) &ay &ax),
    (Nat0.Fast.addition.commutativity &ay &ax)
    in |- *.
  lemma null
    : Nat0.Fast.compare &ax &ay = Comparison.Equal
      -> Nat0.Fast.sub.saturating &ax &ay = 0%nat0_fast
        /\ Nat0.Fast.sub.saturating &ay &ax = 0%nat0_fast.
  {
    intro c.
    let proof same
      := modus aequans
        (Ordered.comparison.equality.specification (compare := Nat0.Fast.compare) _ _), &c.
    leibniz <- &same in |- *.
    let proof z : Nat0.Fast.sub.saturating &ax &ax = 0%nat0_fast
      := &subtraction_saturating_inversion_addition 0%nat0_fast &ax.
    ipso (conjoin &z, &z).
  }
  match &sx with | | end; match &sy with | | end.
  - quod idem est.
  - match (Nat0.Fast.compare &ax &ay) with | | | end |- c.
    + quod idem est.
    + match (&null (refl _)) with | z1 z2 end.
      leibniz &z1, &z2 in |- *.
      match &m with | | end; quod idem est.
    + quod idem est.
  - match (Nat0.Fast.compare &ax &ay) with | | | end |- c.
    + quod idem est.
    + match (&null (refl _)) with | z1 z2 end.
      leibniz &z1, &z2 in |- *.
      match &m with | | end; quod idem est.
    + quod idem est.
  - quod idem est.
Qed.

End finite. (* IEEE754.Laws.addition.finite *)

(* The sum of finite numbers whose exact sum [q] is not zero is [q] rounded
 * once, whichever [value s n d e] writes [q].
 *)
(* IEEE754.Laws.addition.specification *)
Theorem specification
  : forall (m : Rounding) (x : T) (y : T) (vx : Rational) (vy : Rational) (s : Bit) (n : Nat0.Fast)
      (d : Nat.Fast) (e : Bin.Signed),
      convert.into.rational x = Some vx
      -> convert.into.rational y = Some vy
      -> value s n d e = (vx + vy)%q
      -> ~ ((vx + vy)%q = Rational.Zero)
      -> add m x y = round m s n d e.
Proof.
  intros m x y vx vy s n d e hx hy hq hz.
  simpl add in |- *.
  match (convert.into.representation &x) with | sx | sx | sx px ax | sx mx ex ax end |- rx.
  - leibniz (narrowing.rational.zero &x &sx &rx) in &hx.
    let proof wx := Option.some.injectivity &hx.
    match (convert.into.representation &y) with | sy | sy | sy py ay | sy my ey ay end |- ry.
    + leibniz (narrowing.rational.zero &y &sy &ry) in &hy.
      let proof wy := Option.some.injectivity &hy.
      leibniz <- &wx, <- &wy, (Rational.addition.left.identity Rational.Zero) in &hz.
      ex (&hz (refl _)) quodlibet.
    + simpl convert.into.rational in &hy.
      leibniz &ry in &hy.
      ex &hy quodlibet.
    + simpl convert.into.rational in &hy.
      leibniz &ry in &hy.
      ex &hy quodlibet.
    + leibniz (narrowing.rational.finite &y &sy &my &ey &ay &ry) in &hy.
      let proof wy := Option.some.injectivity &hy.
      leibniz <- &wx, (Rational.addition.left.identity &vy), <- &wy in &hq.
      ipso (coincidence &m &sy &my Nat.Fast.Unity &ey &s &n &d &e (symm &hq)).
  - simpl convert.into.rational in &hx.
    leibniz &rx in &hx.
    ex &hx quodlibet.
  - simpl convert.into.rational in &hx.
    leibniz &rx in &hx.
    ex &hx quodlibet.
  - leibniz (narrowing.rational.finite &x &sx &mx &ex &ax &rx) in &hx.
    let proof wx := Option.some.injectivity &hx.
    match (convert.into.representation &y) with | sy | sy | sy py ay | sy my ey ay end |- ry.
    + leibniz (narrowing.rational.zero &y &sy &ry) in &hy.
      let proof wy := Option.some.injectivity &hy.
      leibniz <- &wy, (Rational.addition.right.identity &vx), <- &wx in &hq.
      ipso (coincidence &m &sx &mx Nat.Fast.Unity &ex &s &n &d &e (symm &hq)).
    + simpl convert.into.rational in &hy.
      leibniz &ry in &hy.
      ex &hy quodlibet.
    + simpl convert.into.rational in &hy.
      leibniz &ry in &hy.
      ex &hy quodlibet.
    + leibniz (narrowing.rational.finite &y &sy &my &ey &ay &ry) in &hy.
      let proof wy := Option.some.injectivity &hy.
      match (addition.finite.alignment &m &sx &mx &ex &sy &my &ey) with | s' rest end.
      match &rest with | n' both end.
      match &both with | f v end.
      leibniz <- &wx, <- &wy, <- &v in &hq.
      ipso
        (trans
          &f,
          (coincidence &m &s' &n' Nat.Fast.Unity (Bin.Signed.min &ex &ey) &s &n &d &e (symm &hq))).
Qed.

(* A NaN operand, and infinities of opposite signs, give [nan.quiet]. *)
(* IEEE754.Laws.addition.nan *)
Theorem nan
  : forall (m : Rounding) (x : T) (y : T),
      test.nan x = true
      \/ test.nan y = true
      \/ (test.infinite x = true /\ test.infinite y = true
        /\ ~ (test.sign.minus x = test.sign.minus y))
      -> add m x y = nan.quiet.
Proof.
  intros m x y h.
  simpl add in |- *.
  match &h with | nx | rest end.
  - leibniz (testing.nan &x) in &nx.
    match (convert.into.representation &x) with | sx | sx | sx px ax | sx mx ex ax end |- rx.
    + ex &nx quodlibet.
    + ex &nx quodlibet.
    + quod idem est.
    + ex &nx quodlibet.
  - match &rest with | ny | both end.
    + leibniz (testing.nan &y) in &ny.
      match (convert.into.representation &y) with | sy | sy | sy py ay | sy my ey ay end |- ry.
      * ex &ny quodlibet.
      * ex &ny quodlibet.
      * match (convert.into.representation &x) with | sx | sx | sx px ax | sx mx ex ax end;
          quod idem est.
      * ex &ny quodlibet.
    + match &both with | ix rest' end.
      match &rest' with | iy differ end.
      leibniz (testing.infinite &x) in &ix.
      leibniz (testing.infinite &y) in &iy.
      simpl test.sign.minus in &differ.
      match (convert.into.representation &x) with | sx | sx | sx px ax | sx mx ex ax end |- rx.
      * ex &ix quodlibet.
      * match (convert.into.representation &y) with | sy | sy | sy py ay | sy my ey ay end |- ry.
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
(* IEEE754.Laws.addition.infinity *)
Theorem infinity
  : forall (m : Rounding) (x : T) (y : T),
      test.infinite x = true -> test.finite y = true \/ y = x -> add m x y = x /\ add m y x = x.
Proof.
  intros m x y hx hy.
  leibniz (testing.infinite &x) in &hx.
  simpl add in |- *.
  match &hy with | fy | same end.
  - leibniz (testing.finite &y) in &fy.
    match (convert.into.representation &x) with | sx | sx | sx px ax | sx mx ex ax end |- rx.
    + ex &hx quodlibet.
    + match (convert.into.representation &y) with | sy | sy | sy py ay | sy my ey ay end |- ry.
      * ipso (conjoin (refl _), (refl _)).
      * ex &fy quodlibet.
      * ex &fy quodlibet.
      * ipso (conjoin (refl _), (refl _)).
    + ex &hx quodlibet.
    + ex &hx quodlibet.
  - leibniz &same in |- *.
    match (convert.into.representation &x) with | sx | sx | sx px ax | sx mx ex ax end |- rx.
    + ex &hx quodlibet.
    + match &sx with | | end; ipso (conjoin (refl _), (refl _)).
    + ex &hx quodlibet.
    + ex &hx quodlibet.
Qed.

(* An exact sum of zero is [-0] when both operands are negative and [+0]
 * otherwise.
 *)
(* IEEE754.Laws.addition.zero *)
Theorem zero
  : forall (m : Rounding) (x : T) (y : T) (vx : Rational) (vy : Rational),
      convert.into.rational x = Some vx
      -> convert.into.rational y = Some vy
      -> (vx + vy)%q = Rational.Zero
      -> add m x y
        = match (test.sign.minus x && test.sign.minus y)%bool with
          | true  => zero.negative
          | false => zero.positive
          end.
Proof.
  lemma order_strict_irreflexivity : forall (n : Nat0.Fast), ~ (n < n)%nat0_fast.
  {
    intro n.
    mutatis mutandis in |- *.
    ipso (Nat0.order.strict.irreflexivity (Nat0.Fast.convert.into.nat0 &n)).
  }
  intros m x y vx vy hx hy hz.
  simpl add, test.sign.minus in |- *.
  match (convert.into.representation &x) with | sx | sx | sx px ax | sx mx ex ax end |- rx.
  - leibniz (narrowing.rational.zero &x &sx &rx) in &hx.
    let proof wx := Option.some.injectivity &hx.
    match (convert.into.representation &y) with | sy | sy | sy py ay | sy my ey ay end |- ry.
    + match &sx with | | end; match &sy with | | end; quod idem est.
    + simpl convert.into.rational in &hy.
      leibniz &ry in &hy.
      ex &hy quodlibet.
    + simpl convert.into.rational in &hy.
      leibniz &ry in &hy.
      ex &hy quodlibet.
    + leibniz (narrowing.rational.finite &y &sy &my &ey &ay &ry) in &hy.
      let proof wy := Option.some.injectivity &hy.
      leibniz <- &wx, (Rational.addition.left.identity &vy), <- &wy in &hz.
      match (rounding.unpacking &my &ey &ay) with | py _ end.
      match &my with | | b end.
      * ex (&order_strict_irreflexivity _ &py) quodlibet.
      * ex (combination.nonvanishing &sy &b Nat.Fast.Unity &ey &hz) quodlibet.
  - simpl convert.into.rational in &hx.
    leibniz &rx in &hx.
    ex &hx quodlibet.
  - simpl convert.into.rational in &hx.
    leibniz &rx in &hx.
    ex &hx quodlibet.
  - leibniz (narrowing.rational.finite &x &sx &mx &ex &ax &rx) in &hx.
    let proof wx := Option.some.injectivity &hx.
    match (rounding.unpacking &mx &ex &ax) with | px _ end.
    match (convert.into.representation &y) with | sy | sy | sy py ay | sy my ey ay end |- ry.
    + leibniz (narrowing.rational.zero &y &sy &ry) in &hy.
      let proof wy := Option.some.injectivity &hy.
      leibniz <- &wy, (Rational.addition.right.identity &vx), <- &wx in &hz.
      match &mx with | | a end.
      * ex (&order_strict_irreflexivity _ &px) quodlibet.
      * ex (combination.nonvanishing &sx &a Nat.Fast.Unity &ex &hz) quodlibet.
    + simpl convert.into.rational in &hy.
      leibniz &ry in &hy.
      ex &hy quodlibet.
    + simpl convert.into.rational in &hy.
      leibniz &ry in &hy.
      ex &hy quodlibet.
    + leibniz (narrowing.rational.finite &y &sy &my &ey &ay &ry) in &hy.
      let proof wy := Option.some.injectivity &hy.
      leibniz <- &wx, <- &wy in &hz.
      match (addition.finite.alignment &m &sx &mx &ex &sy &my &ey) with | s' rest end.
      match &rest with | n' both end.
      match &both with | f v end.
      let proof hn := trans &v, &hz.
      lemma vanishing : add.finite &m &sx &mx &ex &sy &my &ey = zero.positive.
      {
        match &n' with | | c end.
        - leibniz &f in |- *.
          match &m with | | end; quod idem est.
        - ex (combination.nonvanishing &s' &c Nat.Fast.Unity (Bin.Signed.min &ex &ey) &hn)
            quodlibet.
      }
      match (rounding.unpacking &my &ey &ay) with | py _ end.
      match &mx with | | a end.
      * ex (&order_strict_irreflexivity _ &px) quodlibet.
      * match &my with | | b end.
        --  ex (&order_strict_irreflexivity _ &py) quodlibet.
        --  match &sx with | | end; match &sy with | | end.
            ++  ipso &vanishing.
            ++  ipso &vanishing.
            ++  ipso &vanishing.
            ++  let proof below
                  := Rational.addition.order.strict.monotonicity
                    (value 1%bit (Nat0.Fast.Positive &a) Nat.Fast.Unity &ex) _ _
                    (value.negativity &b Nat.Fast.Unity &ey).
                leibniz
                  (Rational.addition.right.identity
                    (value 1%bit (Nat0.Fast.Positive &a) Nat.Fast.Unity &ex)),
                  &hz
                  in &below.
                let proof under
                  := Rational.order.strict.transitivity _ _ _ &below
                    (value.negativity &a Nat.Fast.Unity &ex).
                ex (Ordered.order.strict.irreflexivity (compare := Rational.compare) _ &under)
                  quodlibet.
Qed.

(* IEEE754.Laws.addition.commutativity *)
Theorem commutativity : forall (m : Rounding) (x : T) (y : T), add m x y = add m y x.
Proof.
  intros m x y.
  simpl add in |- *.
  match (convert.into.representation &x) with | sx | sx | sx px ax | sx mx ex ax end |- rx;
    match (convert.into.representation &y) with | sy | sy | sy py ay | sy my ey ay end |- ry.
  - leibniz (Bit.conjunction.commutativity &sx &sy) in |- *.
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

End addition. (* IEEE754.Laws.addition *)

Module subtraction. (* IEEE754.Laws.subtraction *)

(* The difference of finite numbers whose exact difference [q] is not zero
 * is [q] rounded once, whichever [value s n d e] writes [q].
 *)
(* IEEE754.Laws.subtraction.specification *)
Theorem specification
  : forall (m : Rounding) (x : T) (y : T) (vx : Rational) (vy : Rational) (s : Bit) (n : Nat0.Fast)
      (d : Nat.Fast) (e : Bin.Signed),
      convert.into.rational x = Some vx
      -> convert.into.rational y = Some vy
      -> value s n d e = (vx - vy)%q
      -> ~ ((vx - vy)%q = Rational.Zero)
      -> sub m x y = round m s n d e.
Proof.
  intros m x y vx vy s n d e hx hy hq hz.
  simpl sub in |- *.
  leibniz (Rational.subtraction.specification &vx &vy) in &hq, &hz.
  ipso
    (addition.specification
      &m &x (negate &y) &vx (Rational.negate &vy) &s &n &d &e &hx (negation.rational &y &vy &hy)
      &hq &hz).
Qed.

(* A NaN operand, and infinities of one sign, give [nan.quiet]. *)
(* IEEE754.Laws.subtraction.nan *)
Theorem nan
  : forall (m : Rounding) (x : T) (y : T),
      test.nan x = true
      \/ test.nan y = true
      \/ (test.infinite x = true /\ test.infinite y = true
        /\ test.sign.minus x = test.sign.minus y)
      -> sub m x y = nan.quiet.
Proof.
  intros m x y h.
  simpl sub in |- *.
  leibniz <- (negation.nan &y), <- (negation.infinity &y) in &h.
  match &h with | nx | rest end.
  - ipso (addition.nan &m &x (negate &y) (disjoin &nx, _)).
  - match &rest with | ny | both end.
    + ipso (addition.nan &m &x (negate &y) (disjoin _, (disjoin &ny, _))).
    + match &both with | ix rest' end.
      match &rest' with | iy same end.
      lemma contrary : forall (b : Bool), ~ (b = Bool.negate b).
      {
        intro b.
        simpl (~ _) in |- *.
        match &b with | | end; intro e; ex &e quodlibet.
      }
      lemma differ : ~ (test.sign.minus &x = test.sign.minus (negate &y)).
      {
        leibniz (negation.sign &y), &same in |- *.
        ipso (&contrary (test.sign.minus &y)).
      }
      ipso
        (addition.nan &m &x (negate &y)
          (disjoin _, (disjoin _, (conjoin &ix, (conjoin &iy, &differ))))).
Qed.

(* An infinity less a finite number or less its own negation is that
 * infinity, and a finite number or the negation less it is its negation.
 *)
(* IEEE754.Laws.subtraction.infinity *)
Theorem infinity
  : forall (m : Rounding) (x : T) (y : T),
      test.infinite x = true
      -> test.finite y = true \/ y = negate x
      -> sub m x y = x /\ sub m y x = negate x.
Proof.
  intros m x y hx hy.
  simpl sub in |- *.
  lemma nx : test.infinite (negate &x) = true.
  {
    leibniz (negation.infinity &x) in |- *.
    ipso &hx.
  }
  match &hy with | fy | same end.
  - lemma ny : test.finite (negate &y) = true.
    {
      leibniz (negation.finiteness &y) in |- *.
      ipso &fy.
    }
    match (addition.infinity &m &x (negate &y) &hx (disjoin &ny, _)) with | first _ end.
    match (addition.infinity &m (negate &x) &y &nx (disjoin &fy, _)) with | _ second end.
    ipso (conjoin &first, &second).
  - lemma back : negate &y = &x.
    {
      leibniz &same, (negation.involution &x) in |- *.
      quod idem est.
    }
    match (addition.infinity &m &x (negate &y) &hx (disjoin _, &back)) with | first _ end.
    match (addition.infinity &m (negate &x) &y &nx (disjoin _, &same)) with | _ second end.
    ipso (conjoin &first, &second).
Qed.

(* An exact difference of zero is [-0] when the first operand is negative
 * and the second positive, and [+0] otherwise.
 *)
(* IEEE754.Laws.subtraction.zero *)
Theorem zero
  : forall (m : Rounding) (x : T) (y : T) (vx : Rational) (vy : Rational),
      convert.into.rational x = Some vx
      -> convert.into.rational y = Some vy
      -> (vx - vy)%q = Rational.Zero
      -> sub m x y
        = match (test.sign.minus x && ! test.sign.minus y)%bool with
          | true  => zero.negative
          | false => zero.positive
          end.
Proof.
  intros m x y vx vy hx hy hz.
  simpl sub in |- *.
  leibniz (Rational.subtraction.specification &vx &vy) in &hz.
  leibniz <- (negation.sign &y) in |- *.
  ipso
    (addition.zero &m &x (negate &y) &vx (Rational.negate &vy) &hx (negation.rational &y &vy &hy)
      &hz).
Qed.

End subtraction. (* IEEE754.Laws.subtraction *)

Module multiplication. (* IEEE754.Laws.multiplication *)

(* The product of finite numbers whose exact product [q] is not zero is [q]
 * rounded once, whichever [value s n d e] writes [q].
 *)
(* IEEE754.Laws.multiplication.specification *)
Theorem specification
  : forall (m : Rounding) (x : T) (y : T) (vx : Rational) (vy : Rational) (s : Bit) (n : Nat0.Fast)
      (d : Nat.Fast) (e : Bin.Signed),
      convert.into.rational x = Some vx
      -> convert.into.rational y = Some vy
      -> value s n d e = (vx * vy)%q
      -> ~ ((vx * vy)%q = Rational.Zero)
      -> mul m x y = round m s n d e.
Proof.
  intros m x y vx vy s n d e hx hy hq hz.
  simpl mul in |- *.
  match (convert.into.representation &x) with | sx | sx | sx px ax | sx mx ex ax end |- rx.
  - leibniz (narrowing.rational.zero &x &sx &rx) in &hx.
    let proof wx := Option.some.injectivity &hx.
    leibniz <- &wx, (Rational.multiplication.left.annihilation &vy) in &hz.
    ex (&hz (refl _)) quodlibet.
  - simpl convert.into.rational in &hx.
    leibniz &rx in &hx.
    ex &hx quodlibet.
  - simpl convert.into.rational in &hx.
    leibniz &rx in &hx.
    ex &hx quodlibet.
  - leibniz (narrowing.rational.finite &x &sx &mx &ex &ax &rx) in &hx.
    let proof wx := Option.some.injectivity &hx.
    match (convert.into.representation &y) with | sy | sy | sy py ay | sy my ey ay end |- ry.
    + leibniz (narrowing.rational.zero &y &sy &ry) in &hy.
      let proof wy := Option.some.injectivity &hy.
      leibniz <- &wy, (Rational.multiplication.right.annihilation &vx) in &hz.
      ex (&hz (refl _)) quodlibet.
    + simpl convert.into.rational in &hy.
      leibniz &ry in &hy.
      ex &hy quodlibet.
    + simpl convert.into.rational in &hy.
      leibniz &ry in &hy.
      ex &hy quodlibet.
    + leibniz (narrowing.rational.finite &y &sy &my &ey &ay &ry) in &hy.
      let proof wy := Option.some.injectivity &hy.
      let proof p
        : (value &sx &mx Nat.Fast.Unity &ex * value &sy &my Nat.Fast.Unity &ey)%q
          = value (&sx ^. &sy)%bit (&mx * &my)%nat0_fast Nat.Fast.Unity (&ex + &ey)%b
        := combination.product &sx &mx Nat.Fast.Unity &ex &sy &my Nat.Fast.Unity &ey.
      leibniz <- &wx, <- &wy, &p in &hq.
      ipso (coincidence &m _ _ _ _ &s &n &d &e (symm &hq)).
Qed.

(* A NaN operand, and zero by infinity either way, give [nan.quiet]. *)
(* IEEE754.Laws.multiplication.nan *)
Theorem nan
  : forall (m : Rounding) (x : T) (y : T),
      test.nan x = true
      \/ test.nan y = true
      \/ (test.zero x = true /\ test.infinite y = true)
      \/ (test.infinite x = true /\ test.zero y = true)
      -> mul m x y = nan.quiet.
Proof.
  intros m x y h.
  simpl mul in |- *.
  leibniz
    (testing.nan &x), (testing.nan &y), (testing.zero &x), (testing.zero &y),
    (testing.infinite &x), (testing.infinite &y)
    in &h.
  lemma none
    : forall (a : Prop) (b : Prop) (c : Prop) (d : Prop),
        ~ a -> ~ b -> ~ c -> ~ d -> a \/ b \/ c \/ d -> forall (P : Prop), P.
  {
    intros a b c d na nb nc nd hh P.
    match &hh with | ha | rest end.
    - ex (&na &ha) quodlibet.
    - match &rest with | hb | rest' end.
      + ex (&nb &hb) quodlibet.
      + match &rest' with | hc | hd end.
        * ex (&nc &hc) quodlibet.
        * ex (&nd &hd) quodlibet.
  }
  lemma differ : ~ (false = true).
  {
    simpl (~ _) in |- *.
    intro f.
    ex &f quodlibet.
  }
  lemma first : forall (A : Prop), ~ (false = true /\ A).
  {
    intro A.
    simpl (~ _) in |- *.
    intro f.
    match &f with | g _ end.
    ex &g quodlibet.
  }
  lemma second : forall (A : Prop), ~ (A /\ false = true).
  {
    intro A.
    simpl (~ _) in |- *.
    intro f.
    match &f with | _ g end.
    ex &g quodlibet.
  }
  match (convert.into.representation &x) with | sx | sx | sx px ax | sx mx ex ax end |- rx;
    match (convert.into.representation &y) with | sy | sy | sy py ay | sy my ey ay end |- ry.
  - ipso (none _ _ _ _ &differ &differ (second _) (first _) &h _).
  - quod idem est.
  - quod idem est.
  - ipso (none _ _ _ _ &differ &differ (second _) (first _) &h _).
  - quod idem est.
  - ipso (none _ _ _ _ &differ &differ (first _) (second _) &h _).
  - quod idem est.
  - ipso (none _ _ _ _ &differ &differ (first _) (second _) &h _).
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - ipso (none _ _ _ _ &differ &differ (first _) (first _) &h _).
  - ipso (none _ _ _ _ &differ &differ (first _) (first _) &h _).
  - quod idem est.
  - ipso (none _ _ _ _ &differ &differ (first _) (first _) &h _).
Qed.

(* An infinite operand by a nonzero one that is no NaN gives the infinity
 * of the xor of the signs.
 *)
(* IEEE754.Laws.multiplication.infinity *)
Theorem infinity
  : forall (m : Rounding) (x : T) (y : T),
      test.infinite x = true \/ test.infinite y = true
      -> test.nan x = false
      -> test.nan y = false
      -> test.zero x = false
      -> test.zero y = false
      -> mul m x y
        = match (test.sign.minus x ^^ test.sign.minus y)%bool with
          | true  => infinity.negative
          | false => infinity.positive
          end.
Proof.
  intros m x y hi nx ny zx zy.
  simpl mul, test.sign.minus in |- *.
  leibniz (testing.infinite &x), (testing.infinite &y) in &hi.
  leibniz (testing.nan &x) in &nx.
  leibniz (testing.nan &y) in &ny.
  leibniz (testing.zero &x) in &zx.
  leibniz (testing.zero &y) in &zy.
  match (convert.into.representation &x) with | sx | sx | sx px ax | sx mx ex ax end |- rx.
  - ex &zx quodlibet.
  - match (convert.into.representation &y) with | sy | sy | sy py ay | sy my ey ay end |- ry.
    + ex &zy quodlibet.
    + match &sx with | | end; match &sy with | | end; quod idem est.
    + ex &ny quodlibet.
    + match &sx with | | end; match &sy with | | end; quod idem est.
  - ex &nx quodlibet.
  - match (convert.into.representation &y) with | sy | sy | sy py ay | sy my ey ay end |- ry.
    + ex &zy quodlibet.
    + match &sx with | | end; match &sy with | | end; quod idem est.
    + ex &ny quodlibet.
    + match &hi with | a | b end.
      * ex &a quodlibet.
      * ex &b quodlibet.
Qed.

(* A zero operand by a finite one gives the zero of the xor of the signs. *)
(* IEEE754.Laws.multiplication.zero *)
Theorem zero
  : forall (m : Rounding) (x : T) (y : T),
      test.zero x = true \/ test.zero y = true
      -> test.finite x = true
      -> test.finite y = true
      -> mul m x y
        = match (test.sign.minus x ^^ test.sign.minus y)%bool with
          | true  => zero.negative
          | false => zero.positive
          end.
Proof.
  intros m x y hz fx fy.
  simpl mul, test.sign.minus in |- *.
  leibniz (testing.zero &x), (testing.zero &y) in &hz.
  leibniz (testing.finite &x) in &fx.
  leibniz (testing.finite &y) in &fy.
  match (convert.into.representation &x) with | sx | sx | sx px ax | sx mx ex ax end |- rx.
  - match (convert.into.representation &y) with | sy | sy | sy py ay | sy my ey ay end |- ry.
    + match &sx with | | end; match &sy with | | end; quod idem est.
    + ex &fy quodlibet.
    + ex &fy quodlibet.
    + match &sx with | | end; match &sy with | | end; quod idem est.
  - ex &fx quodlibet.
  - ex &fx quodlibet.
  - match (convert.into.representation &y) with | sy | sy | sy py ay | sy my ey ay end |- ry.
    + match &sx with | | end; match &sy with | | end; quod idem est.
    + ex &fy quodlibet.
    + ex &fy quodlibet.
    + match &hz with | a | b end.
      * ex &a quodlibet.
      * ex &b quodlibet.
Qed.

(* IEEE754.Laws.multiplication.commutativity *)
Theorem commutativity : forall (m : Rounding) (x : T) (y : T), mul m x y = mul m y x.
Proof.
  intros m x y.
  simpl mul in |- *.
  lemma zeros
    : forall (a : Bit) (b : Bit),
        convert.from.representation (Representation.Zero (a ^. b)%bit)
        = convert.from.representation (Representation.Zero (b ^. a)%bit).
  {
    intros a b.
    leibniz (Bit.sejunction.commutativity &a &b) in |- *.
    quod idem est.
  }
  lemma infinities
    : forall (a : Bit) (b : Bit),
        convert.from.representation (Representation.Infinity (a ^. b)%bit)
        = convert.from.representation (Representation.Infinity (b ^. a)%bit).
  {
    intros a b.
    leibniz (Bit.sejunction.commutativity &a &b) in |- *.
    quod idem est.
  }
  match (convert.into.representation &x) with | sx | sx | sx px ax | sx mx ex ax end |- rx;
    match (convert.into.representation &y) with | sy | sy | sy py ay | sy my ey ay end |- ry.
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
      : round &m (&sx ^. &sy)%bit (&mx * &my)%nat0_fast Nat.Fast.Unity (&ex + &ey)%b
        = round &m (&sy ^. &sx)%bit (&my * &mx)%nat0_fast Nat.Fast.Unity (&ey + &ex)%b.
    {
      leibniz
        (Bit.sejunction.commutativity &sx &sy),
        (Nat0.Fast.multiplication.commutativity &mx &my),
        (Bin.Signed.addition.commutativity &ex &ey)
        in |- *.
      quod idem est.
    }
    ipso &swap.
Qed.

End multiplication. (* IEEE754.Laws.multiplication *)

Module division. (* IEEE754.Laws.division *)

(* The quotient of finite numbers whose exact quotient [q], [vx] times the
 * inverse of [vy], is not zero is [q] rounded once, whichever
 * [value s n d e] writes [q].
 *)
(* IEEE754.Laws.division.specification *)
Theorem specification
  : forall (m : Rounding) (x : T) (y : T) (vx : Rational) (vy : Rational) (iy : Rational) (s : Bit)
      (n : Nat0.Fast) (d : Nat.Fast) (e : Bin.Signed),
      convert.into.rational x = Some vx
      -> convert.into.rational y = Some vy
      -> Rational.inverse vy = Some iy
      -> value s n d e = (vx * iy)%q
      -> ~ ((vx * iy)%q = Rational.Zero)
      -> div m x y = round m s n d e.
Proof.
  lemma signed_addition_inversion_subtraction
    : forall (x : Bin.Signed) (y : Bin.Signed), ((x - y) + y = x)%b.
  {
    intros x y.
    mutatis mutandis in |- *.
    let proof facto := Integer.addition.inversion.subtraction
      (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y).
    ipso facto.
  }
  lemma order_strict_irreflexivity : forall (n : Nat0.Fast), ~ (n < n)%nat0_fast.
  {
    intro n.
    mutatis mutandis in |- *.
    ipso (Nat0.order.strict.irreflexivity (Nat0.Fast.convert.into.nat0 &n)).
  }
  intros m x y vx vy iy s n d e hx hy hi hq hz.
  simpl div in |- *.
  match (convert.into.representation &x) with | sx | sx | sx px ax | sx mx ex ax end |- rx.
  - leibniz (narrowing.rational.zero &x &sx &rx) in &hx.
    let proof wx := Option.some.injectivity &hx.
    leibniz <- &wx, (Rational.multiplication.left.annihilation &iy) in &hz.
    ex (&hz (refl _)) quodlibet.
  - simpl convert.into.rational in &hx.
    leibniz &rx in &hx.
    ex &hx quodlibet.
  - simpl convert.into.rational in &hx.
    leibniz &rx in &hx.
    ex &hx quodlibet.
  - leibniz (narrowing.rational.finite &x &sx &mx &ex &ax &rx) in &hx.
    let proof wx := Option.some.injectivity &hx.
    match (convert.into.representation &y) with | sy | sy | sy py ay | sy my ey ay end |- ry.
    + leibniz (narrowing.rational.zero &y &sy &ry) in &hy.
      let proof wy := Option.some.injectivity &hy.
      leibniz <- &wy in &hi.
      let proof hi : None = Some &iy := &hi.
      ex &hi quodlibet.
    + simpl convert.into.rational in &hy.
      leibniz &ry in &hy.
      ex &hy quodlibet.
    + simpl convert.into.rational in &hy.
      leibniz &ry in &hy.
      ex &hy quodlibet.
    + leibniz (narrowing.rational.finite &y &sy &my &ey &ay &ry) in &hy.
      let proof wy := Option.some.injectivity &hy.
      match (rounding.unpacking &my &ey &ay) with | py _ end.
      match &my with | | b end.
      * ex (&order_strict_irreflexivity _ &py) quodlibet.
      * lemma back : ((&sx ^. &sy) ^. &sy)%bit = &sx.
        {
          match &sx with | | end; match &sy with | | end; quod idem est.
        }
        let proof p
          : (value (&sx ^. &sy)%bit &mx &b (&ex - &ey)%b
              * value &sy (Nat0.Fast.Positive &b) Nat.Fast.Unity &ey)%q
            = value ((&sx ^. &sy) ^. &sy)%bit (&mx * Nat0.Fast.Positive &b)%nat0_fast
                (&b * Nat.Fast.Unity)%nat_fast ((&ex - &ey) + &ey)%b
          := combination.product
            (&sx ^. &sy)%bit &mx &b (&ex - &ey)%b
            &sy (Nat0.Fast.Positive &b) Nat.Fast.Unity &ey.
        match (Nat.Fast.multiplication.identity &b) with | _ unit end.
        let proof widened
          : value &sx (&mx * Nat0.Fast.Positive &b)%nat0_fast &b &ex
            = value &sx &mx Nat.Fast.Unity &ex
          := symm (distance.expansion &sx &mx Nat.Fast.Unity &ex &b).
        leibniz
          &back, &unit, (&signed_addition_inversion_subtraction &ex &ey), &widened, &wx, &wy
          in &p.
        let proof one := Rational.inverse.specification _ _ &hi.
        lemma quotient : value (&sx ^. &sy)%bit &mx &b (&ex - &ey)%b = (&vx * &iy)%q.
        {
          leibniz
            <- &p,
            (Rational.multiplication.associativity
              (value (&sx ^. &sy)%bit &mx &b (&ex - &ey)%b) &vy &iy),
            &one, (Rational.multiplication.right.identity
              (value (&sx ^. &sy)%bit &mx &b (&ex - &ey)%b))
            in |- *.
          quod idem est.
        }
        ipso (coincidence &m _ _ _ _ &s &n &d &e (trans &quotient, (symm &hq))).
Qed.

(* A NaN operand, two zeros and two infinities give [nan.quiet]. *)
(* IEEE754.Laws.division.nan *)
Theorem nan
  : forall (m : Rounding) (x : T) (y : T),
      test.nan x = true
      \/ test.nan y = true
      \/ (test.zero x = true /\ test.zero y = true)
      \/ (test.infinite x = true /\ test.infinite y = true)
      -> div m x y = nan.quiet.
Proof.
  intros m x y h.
  simpl div in |- *.
  leibniz
    (testing.nan &x), (testing.nan &y), (testing.zero &x), (testing.zero &y),
    (testing.infinite &x), (testing.infinite &y)
    in &h.
  lemma none
    : forall (a : Prop) (b : Prop) (c : Prop) (d : Prop),
        ~ a -> ~ b -> ~ c -> ~ d -> a \/ b \/ c \/ d -> forall (P : Prop), P.
  {
    intros a b c d na nb nc nd hh P.
    match &hh with | ha | rest end.
    - ex (&na &ha) quodlibet.
    - match &rest with | hb | rest' end.
      + ex (&nb &hb) quodlibet.
      + match &rest' with | hc | hd end.
        * ex (&nc &hc) quodlibet.
        * ex (&nd &hd) quodlibet.
  }
  lemma differ : ~ (false = true).
  {
    simpl (~ _) in |- *.
    intro f.
    ex &f quodlibet.
  }
  lemma first : forall (A : Prop), ~ (false = true /\ A).
  {
    intro A.
    simpl (~ _) in |- *.
    intro f.
    match &f with | g _ end.
    ex &g quodlibet.
  }
  lemma second : forall (A : Prop), ~ (A /\ false = true).
  {
    intro A.
    simpl (~ _) in |- *.
    intro f.
    match &f with | _ g end.
    ex &g quodlibet.
  }
  match (convert.into.representation &x) with | sx | sx | sx px ax | sx mx ex ax end |- rx;
    match (convert.into.representation &y) with | sy | sy | sy py ay | sy my ey ay end |- ry.
  - quod idem est.
  - ipso (none _ _ _ _ &differ &differ (second _) (first _) &h _).
  - quod idem est.
  - ipso (none _ _ _ _ &differ &differ (second _) (first _) &h _).
  - ipso (none _ _ _ _ &differ &differ (first _) (second _) &h _).
  - quod idem est.
  - quod idem est.
  - ipso (none _ _ _ _ &differ &differ (first _) (second _) &h _).
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - ipso (none _ _ _ _ &differ &differ (first _) (first _) &h _).
  - ipso (none _ _ _ _ &differ &differ (first _) (first _) &h _).
  - quod idem est.
  - ipso (none _ _ _ _ &differ &differ (first _) (first _) &h _).
Qed.

(* An infinity over a finite number, and a nonzero number that is no NaN
 * over a zero, give the infinity of the xor of the signs.
 *)
(* IEEE754.Laws.division.infinity *)
Theorem infinity
  : forall (m : Rounding) (x : T) (y : T),
      test.nan x = false
      -> test.zero x = false
      -> test.finite y = true
      -> test.infinite x = true \/ test.zero y = true
      -> div m x y
        = match (test.sign.minus x ^^ test.sign.minus y)%bool with
          | true  => infinity.negative
          | false => infinity.positive
          end.
Proof.
  intros m x y nx zx fy h.
  simpl div, test.sign.minus in |- *.
  leibniz (testing.nan &x) in &nx.
  leibniz (testing.zero &x) in &zx.
  leibniz (testing.finite &y) in &fy.
  leibniz (testing.infinite &x), (testing.zero &y) in &h.
  match (convert.into.representation &x) with | sx | sx | sx px ax | sx mx ex ax end |- rx.
  - ex &zx quodlibet.
  - match (convert.into.representation &y) with | sy | sy | sy py ay | sy my ey ay end |- ry.
    + match &sx with | | end; match &sy with | | end; quod idem est.
    + ex &fy quodlibet.
    + ex &fy quodlibet.
    + match &sx with | | end; match &sy with | | end; quod idem est.
  - ex &nx quodlibet.
  - match (convert.into.representation &y) with | sy | sy | sy py ay | sy my ey ay end |- ry.
    + match &sx with | | end; match &sy with | | end; quod idem est.
    + ex &fy quodlibet.
    + ex &fy quodlibet.
    + match &h with | a | b end.
      * ex &a quodlibet.
      * ex &b quodlibet.
Qed.

(* A zero over a nonzero number that is no NaN, and a finite number over an
 * infinity, give the zero of the xor of the signs.
 *)
(* IEEE754.Laws.division.zero *)
Theorem zero
  : forall (m : Rounding) (x : T) (y : T),
      test.finite x = true
      -> test.nan y = false
      -> test.zero y = false
      -> test.zero x = true \/ test.infinite y = true
      -> div m x y
        = match (test.sign.minus x ^^ test.sign.minus y)%bool with
          | true  => zero.negative
          | false => zero.positive
          end.
Proof.
  intros m x y fx ny zy h.
  simpl div, test.sign.minus in |- *.
  leibniz (testing.finite &x) in &fx.
  leibniz (testing.nan &y) in &ny.
  leibniz (testing.zero &y) in &zy.
  leibniz (testing.zero &x), (testing.infinite &y) in &h.
  match (convert.into.representation &x) with | sx | sx | sx px ax | sx mx ex ax end |- rx.
  - match (convert.into.representation &y) with | sy | sy | sy py ay | sy my ey ay end |- ry.
    + ex &zy quodlibet.
    + match &sx with | | end; match &sy with | | end; quod idem est.
    + ex &ny quodlibet.
    + match &sx with | | end; match &sy with | | end; quod idem est.
  - ex &fx quodlibet.
  - ex &fx quodlibet.
  - match (convert.into.representation &y) with | sy | sy | sy py ay | sy my ey ay end |- ry.
    + ex &zy quodlibet.
    + match &sx with | | end; match &sy with | | end; quod idem est.
    + ex &ny quodlibet.
    + match &h with | a | b end.
      * ex &a quodlibet.
      * ex &b quodlibet.
Qed.

End division. (* IEEE754.Laws.division *)

(* The laws of [root.square], the square root. *)
Module radication. (* IEEE754.Laws.radication *)

Module square. (* IEEE754.Laws.radication.square *)

(* Every finite value is a whole multiple of [2^(emin - t)]. *)
(* IEEE754.Laws.radication.square.grid *)
Local Lemma grid
  : forall (z : T) (w : Rational),
      convert.into.rational z = Some w
      -> forsome (s : Bit) (u : Nat0.Fast),
            w
            = value s u Nat.Fast.Unity (F.exponent.minimum - F.width.significand.trailing)%b.
Proof.
  lemma signed_addition_inversion_subtraction
    : forall (x : Bin.Signed) (y : Bin.Signed), ((x - y) + y = x)%b.
  {
    intros x y.
    mutatis mutandis in |- *.
    let proof facto := Integer.addition.inversion.subtraction
      (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y).
    ipso facto.
  }
  lemma signed_order_subtraction_nonnegativity
    : forall (x : Bin.Signed) (y : Bin.Signed), (x <= y <-> 0 <= y - x)%b.
  {
    intros x y.
    divide et impera.
    - intro h.
      mutatis mutandis in &h |- *.
      let proof facto := modus aequans
        (Integer.order.subtraction.nonnegativity
          (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y)),
        &h.
      ipso facto.
    - intro h.
      mutatis mutandis in &h |- *.
      let proof facto := modus aequans
        (Integer.order.subtraction.nonnegativity
          (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y)),
        &h.
      ipso facto.
  }
  intros z w h.
  match (rounding.finiteness &z &w &h) with | sz rest end.
  match &rest with | mz rest1 end.
  match &rest1 with | ez both end.
  match &both with | reading rest2 end.
  match &rest2 with | _ rest3 end.
  match &rest3 with | low _ end.
  let proof r
    := distance.rescaling
      &sz &mz Nat.Fast.Unity (&ez - (F.exponent.minimum - F.width.significand.trailing))%b
      (F.exponent.minimum - F.width.significand.trailing)%b.
  leibniz
    (&signed_addition_inversion_subtraction
      &ez (F.exponent.minimum - F.width.significand.trailing)%b),
    (scaling.negation
      (&ez - (F.exponent.minimum - F.width.significand.trailing))%b
      (modus aequans (&signed_order_subtraction_nonnegativity _ _), &low))
    in &r.
  exists &sz,
    (Nat0.Fast.Positive
      (scale (&ez - (F.exponent.minimum - F.width.significand.trailing))%b) * &mz)%nat0_fast.
  leibniz &reading in |- *.
  ipso &r.
Qed.

(* A NaN, a negative infinity and a negative nonzero value give
 * [nan.quiet].
 *)
(* IEEE754.Laws.radication.square.nan *)
Theorem nan
  : forall (m : Rounding) (x : T),
      test.nan x = true \/ (test.sign.minus x = true /\ test.zero x = false)
      -> root.square m x = nan.quiet.
Proof.
  intros m x h.
  leibniz (testing.nan &x), (testing.zero &x) in &h.
  simpl test.sign.minus in &h.
  simpl root.square in |- *.
  match (convert.into.representation &x) with | s | s | s p a | s n e a end |- rx.
  - match &h with | f | g end.
    + ex &f quodlibet.
    + match &g with | _ g' end.
      ex &g' quodlibet.
  - match &s with | | end.
    + match &h with | f | g end.
      * ex &f quodlibet.
      * match &g with | g' _ end.
        let proof g' : false = true := &g'.
        ex &g' quodlibet.
    + quod idem est.
  - quod idem est.
  - match &s with | | end.
    + match &h with | f | g end.
      * ex &f quodlibet.
      * match &g with | g' _ end.
        let proof g' : false = true := &g'.
        ex &g' quodlibet.
    + quod idem est.
Qed.

(* IEEE754.Laws.radication.square.infinity *)
Theorem infinity : forall (m : Rounding), root.square m infinity.positive = infinity.positive.
Proof.
  intro m.
  lemma r : convert.into.representation infinity.positive = Representation.Infinity 0%bit.
  {
    ipso (conversion.representation.retraction _).
  }
  simpl root.square in |- *.
  leibniz &r in |- *.
  quod idem est.
Qed.

(* A zero, [+0] or [-0], is its own root. *)
(* IEEE754.Laws.radication.square.zero *)
Theorem zero : forall (m : Rounding) (x : T), test.zero x = true -> root.square m x = x.
Proof.
  intros m x h.
  leibniz (testing.zero &x) in &h.
  simpl root.square in |- *.
  match (convert.into.representation &x) with | s | s | s p a | s n e a end |- rx.
  - quod idem est.
  - ex &h quodlibet.
  - ex &h quodlibet.
  - ex &h quodlibet.
Qed.

(* A finite result [r] of a finite [x] that is not negative is a nearest
 * value to the square root of [x]: a finite [w] below [r] leaves [r + w] at
 * most twice the root, and one above [r] at least twice the root, compared on
 * squares with [4 * x], [value 0 1 1 2] being 4.
 *)
(* IEEE754.Laws.radication.square.specification *)
Theorem specification
  : forall (m : Rounding) (x : T) (vx : Rational) (r : Rational) (z : T) (w : Rational),
      convert.into.rational x = Some vx
      -> (Rational.Zero <= vx)%q
      -> convert.into.rational (root.square m x) = Some r
      -> convert.into.rational z = Some w
      -> ((w < r)%q
          -> (r + w < Rational.Zero)%q
            \/ ((r + w) * (r + w) <= value 0%bit 1%nat0_fast Nat.Fast.Unity 10%b * vx)%q)
        /\ ((r < w)%q
          -> (value 0%bit 1%nat0_fast Nat.Fast.Unity 10%b * vx <= (r + w) * (r + w))%q).
Proof.
  lemma signed_addition_inversion_subtraction
    : forall (x : Bin.Signed) (y : Bin.Signed), ((x - y) + y = x)%b.
  {
    intros x y.
    mutatis mutandis in |- *.
    let proof facto := Integer.addition.inversion.subtraction
      (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y).
    ipso facto.
  }
  lemma signed_order_sign_negativity : forall (p : Nat.Fast), (Bin.Signed.Negative p < 0)%b.
  {
    intro p.
    mutatis mutandis in |- *.
    ipso (Integer.order.sign.negativity (Nat.Fast.convert.into.nat &p)).
  }
  lemma signed_order_sign_positivity : forall (p : Nat.Fast), (0 < Bin.Signed.Positive p)%b.
  {
    intro p.
    mutatis mutandis in |- *.
    ipso (Integer.order.sign.positivity (Nat.Fast.convert.into.nat &p)).
  }
  lemma signed_order_subtraction_left_monotonicity
    : forall (x : Bin.Signed) (y : Bin.Signed) (z : Bin.Signed), (y < z -> y - x < z - x)%b.
  {
    intros x y z h.
    mutatis mutandis in &h |- *.
    let proof facto := Integer.order.subtraction.left.monotonicity
      (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y)
      (Bin.Signed.convert.into.integer &z) &h.
    ipso facto.
  }
  lemma signed_order_subtraction_nonnegativity
    : forall (x : Bin.Signed) (y : Bin.Signed), (x <= y <-> 0 <= y - x)%b.
  {
    intros x y.
    divide et impera.
    - intro h.
      mutatis mutandis in &h |- *.
      let proof facto := modus aequans
        (Integer.order.subtraction.nonnegativity
          (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y)),
        &h.
      ipso facto.
    - intro h.
      mutatis mutandis in &h |- *.
      let proof facto := modus aequans
        (Integer.order.subtraction.nonnegativity
          (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y)),
        &h.
      ipso facto.
  }
  lemma signed_subtraction_inversion_addition
    : forall (x : Bin.Signed) (y : Bin.Signed), ((x + y) - y = x)%b.
  {
    intros x y.
    mutatis mutandis in |- *.
    let proof facto := Integer.subtraction.inversion.addition
      (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y).
    ipso facto.
  }
  lemma addition_order_strict_monotonicity
    : forall (a : Nat0.Fast) (b : Nat0.Fast) (c : Nat0.Fast) (d : Nat0.Fast),
        (a <= c -> b < d -> a + b < c + d)%nat0_fast.
  {
    intros a b c d h k.
    mutatis mutandis in &h, &k |- *.
    let proof right
      := Nat0.addition.order.strict.monotonicity
          (Nat0.Fast.convert.into.nat0 &a) (Nat0.Fast.convert.into.nat0 &b)
          (Nat0.Fast.convert.into.nat0 &d) &k.
    let proof left
      := Nat0.addition.order.monotonicity
          (Nat0.Fast.convert.into.nat0 &d) (Nat0.Fast.convert.into.nat0 &a)
          (Nat0.Fast.convert.into.nat0 &c) &h.
    leibniz
      (Nat0.addition.commutativity
        (Nat0.Fast.convert.into.nat0 &d) (Nat0.Fast.convert.into.nat0 &a)),
      (Nat0.addition.commutativity
        (Nat0.Fast.convert.into.nat0 &d) (Nat0.Fast.convert.into.nat0 &c))
      in &left.
    ipso (Closure.Reflexive.right.absorption &right &left).
  }
  lemma incrementation_order_positivity : forall (n : Nat0.Fast), (0 < ++ n)%nat0_fast.
  {
    intro n.
    mutatis mutandis in |- *.
    ipso (Nat0.incrementation.order.positivity (Nat0.Fast.convert.into.nat0 &n)).
  }
  lemma incrementation_specification
    : forall (n : Nat0.Fast), ((++ n) = n + (Nat0.Fast.Positive Nat.Fast.Unity))%nat0_fast.
  {
    intro n.
    mutatis mutandis in |- *.
    leibniz
      (Nat0.incrementation.specification (Nat0.Fast.convert.into.nat0 &n)),
      (Nat0.addition.commutativity (Nat0.Positive Nat.One) (Nat0.Fast.convert.into.nat0 &n))
      in |- *.
    quod idem est.
  }
  lemma multiplication_interchange
    : forall (a : Nat0.Fast) (b : Nat0.Fast) (c : Nat0.Fast) (d : Nat0.Fast),
        ((a * b) * (c * d) = (a * c) * (b * d))%nat0_fast.
  {
    intros a b c d.
    mutatis mutandis in |- *.
    let proof facto := Nat0.multiplication.interchange
      (Nat0.Fast.convert.into.nat0 &a) (Nat0.Fast.convert.into.nat0 &b)
      (Nat0.Fast.convert.into.nat0 &c) (Nat0.Fast.convert.into.nat0 &d).
    ipso facto.
  }
  lemma multiplication_left_doubling
    : forall (n : Nat0.Fast), ((Nat0.Fast.Positive 10%nat_fast) * n = n + n)%nat0_fast.
  {
    intro n.
    mutatis mutandis in |- *.
    ipso (Nat0.multiplication.left.doubling (Nat0.Fast.convert.into.nat0 &n)).
  }
  lemma multiplication_left_order_cancellation
    : forall (k : Nat0.Fast) (m : Nat0.Fast) (n : Nat0.Fast),
        (0 < k -> k * m <= k * n -> m <= n)%nat0_fast.
  {
    intros k m n h l.
    mutatis mutandis in &h, &l |- *.
    let proof facto := Nat0.multiplication.left.order.cancellation
      (Nat0.Fast.convert.into.nat0 &k) (Nat0.Fast.convert.into.nat0 &m)
      (Nat0.Fast.convert.into.nat0 &n) &h &l.
    ipso facto.
  }
  lemma multiplication_left_order_monotonicity
    : forall (k : Nat0.Fast) (m : Nat0.Fast) (n : Nat0.Fast), (m <= n -> k * m <= k * n)%nat0_fast.
  {
    intros k m n h.
    mutatis mutandis in &h |- *.
    let proof facto := Nat0.multiplication.left.order.monotonicity
      (Nat0.Fast.convert.into.nat0 &k) (Nat0.Fast.convert.into.nat0 &m)
      (Nat0.Fast.convert.into.nat0 &n) &h.
    ipso facto.
  }
  lemma multiplication_left_order_strict_cancellation
    : forall (k : Nat0.Fast) (m : Nat0.Fast) (n : Nat0.Fast), (k * m < k * n -> m < n)%nat0_fast.
  {
    intros k m n l.
    mutatis mutandis in &l |- *.
    let proof facto := Nat0.multiplication.left.order.strict.cancellation
      (Nat0.Fast.convert.into.nat0 &k) (Nat0.Fast.convert.into.nat0 &m)
      (Nat0.Fast.convert.into.nat0 &n) &l.
    ipso facto.
  }
  lemma order_strict_irreflexivity : forall (n : Nat0.Fast), ~ (n < n)%nat0_fast.
  {
    intro n.
    mutatis mutandis in |- *.
    ipso (Nat0.order.strict.irreflexivity (Nat0.Fast.convert.into.nat0 &n)).
  }
  lemma order_succession
    : forall (m : Nat0.Fast) (n : Nat0.Fast),
        (m < n -> m + (Nat0.Fast.Positive Nat.Fast.Unity) <= n)%nat0_fast.
  {
    intros m n h.
    mutatis mutandis in &h |- *.
    let proof facto := Nat0.order.succession
      (Nat0.Fast.convert.into.nat0 &m) (Nat0.Fast.convert.into.nat0 &n) &h.
    ipso facto.
  }
  lemma positive_order_positivity
    : forall (x : Nat.Fast), (0 < Nat0.Fast.Positive x)%nat0_fast.
  {
    intro x.
    mutatis mutandis in |- *.
    ipso (Nat0.positive.order.positivity (Nat.Fast.convert.into.nat &x)).
  }
  intros m x vx r z w hx hn hr hz.
  lemma compare
    : forall (a : Nat0.Fast) (b : Nat0.Fast) (g : Bin.Signed),
        (a <= b)%nat0_fast -> (value 0%bit a Nat.Fast.Unity g <= value 0%bit b Nat.Fast.Unity g)%q.
  {
    intros a b g h.
    match (Nat0.Fast.multiplication.identity &a) with | _ ia end.
    match (Nat0.Fast.multiplication.identity &b) with | _ ib end.
    lemma p
      : (&a * Nat0.Fast.Positive Nat.Fast.Unity
        <= &b * Nat0.Fast.Positive Nat.Fast.Unity)%nat0_fast.
    {
      leibniz &ia, &ib in |- *.
      ipso &h.
    }
    ipso (distance.comparison &a Nat.Fast.Unity &b Nat.Fast.Unity &g &p).
  }
  lemma reading
    : forall (a : Nat0.Fast) (b : Nat0.Fast) (g : Bin.Signed),
        (value 0%bit a Nat.Fast.Unity g <= value 0%bit b Nat.Fast.Unity g)%q -> (a <= b)%nat0_fast.
  {
    intros a b g h.
    match (Nat0.Fast.multiplication.identity &a) with | _ ia end.
    match (Nat0.Fast.multiplication.identity &b) with | _ ib end.
    simpl Rational.LessThanOrEqualTo, Closure.Reflexive in &h.
    match &h with | same | less end.
    - let proof e := modus aequans (value.equality &a Nat.Fast.Unity &b Nat.Fast.Unity &g), &same.
      leibniz &ia, &ib in &e.
      leibniz &e in |- *.
      ipso (Closure.Reflexive.reflexivity _).
    - let proof l := modus aequans (value.order &a Nat.Fast.Unity &b Nat.Fast.Unity &g), &less.
      leibniz &ia, &ib in &l.
      ipso (Closure.Reflexive.inclusion _ _ &l).
  }
  match (convert.into.representation &x) with | sx | sx | sx px ax | sx mx ex ax end |- rx.
  - lemma same : root.square &m &x = &x.
    {
      simpl root.square in |- *.
      leibniz &rx in |- *.
      quod idem est.
    }
    leibniz &same in &hr.
    leibniz (narrowing.rational.zero &x &sx &rx) in &hx, &hr.
    let proof wx := Option.some.injectivity &hx.
    let proof wr := Option.some.injectivity &hr.
    leibniz
      <- &wx, <- &wr, (Rational.addition.left.identity &w),
      (Rational.multiplication.right.annihilation
        (value 0%bit 1%nat0_fast Nat.Fast.Unity 10%b))
      in |- *.
    divide et impera.
    + intro lt.
      ipso (disjoin &lt, _).
    + intro gt.
      let proof p
        := Rational.multiplication.left.order.strict.monotonicity &w Rational.Zero &w &gt &gt.
      leibniz (Rational.multiplication.right.annihilation &w) in &p.
      ipso (Closure.Reflexive.inclusion _ _ &p).
  - simpl convert.into.rational in &hx.
    leibniz &rx in &hx.
    ex &hx quodlibet.
  - simpl convert.into.rational in &hx.
    leibniz &rx in &hx.
    ex &hx quodlibet.
  - leibniz (narrowing.rational.finite &x &sx &mx &ex &ax &rx) in &hx.
    let proof wx := Option.some.injectivity &hx.
    match (rounding.unpacking &mx &ex &ax) with | px rest end.
    match &rest with | _ rest1 end.
    match &rest1 with | low _ end.
    match &mx with | | b end.
    + ex (&order_strict_irreflexivity _ &px) quodlibet.
    + match &sx with | | end.
      * let k := Bin.Signed.Negative (F.bias + F.width.significand.trailing)%nat_fast.
        lemma base
          : (F.exponent.minimum - F.width.significand.trailing)%b = (1 + &k)%b.
        {
          leibniz F.exponent.minimum.specification, F.exponent.maximum.specification in |- *.
          ipso
            (Bin.Signed.addition.associativity
              1%b (Bin.Signed.Negative F.bias)
              (Bin.Signed.Negative F.width.significand.trailing)).
        }
        match (radication.square.grid _ _ &hr) with | sr rest2 end.
        match &rest2 with | ur vr end.
        match (radication.square.grid _ _ &hz) with | sw rest3 end.
        match &rest3 with | uw vw end.
        match
          (combination.closure &sr &ur &sw &uw Nat.Fast.Unity
            (F.exponent.minimum - F.width.significand.trailing)%b)
          with | s rest4 end.
        match &rest4 with | u sum end.
        lemma total
          : (&r + &w)%q
            = value &s (Nat0.Fast.Positive 10%nat_fast * &u)%nat0_fast Nat.Fast.Unity &k.
        {
          leibniz &vr, &vw, &sum, &base in |- *.
          ipso (distance.rescaling &s &u Nat.Fast.Unity 1%b &k).
        }
        lemma room : (0 <= &ex - &k - &k)%b.
        {
          leibniz &base in &low.
          simpl Bin.Signed.LessThanOrEqualTo, Closure.Reflexive in &low.
          lemma one : (1 <= &ex - &k)%b.
          {
            match &low with | same | less end.
            - leibniz <- &same, (&signed_subtraction_inversion_addition 1%b &k) in |- *.
              ipso (Closure.Reflexive.reflexivity _).
            - let proof l := &signed_order_subtraction_left_monotonicity &k _ _ &less.
              leibniz (&signed_subtraction_inversion_addition 1%b &k) in &l.
              ipso (Closure.Reflexive.inclusion _ _ &l).
          }
          lemma negative : (&k < 1)%b.
          {
            ipso
              (Bin.Signed.order.strict.transitivity
                (&signed_order_sign_negativity _)
                (&signed_order_sign_positivity Nat.Fast.Unity)).
          }
          ipso
            (modus aequans (&signed_order_subtraction_nonnegativity _ _),
              (Closure.Reflexive.inclusion _ _
                (Closure.Reflexive.right.absorption &negative &one))).
        }
        let proof r0
          := distance.rescaling
            0%bit (Nat0.Fast.Positive &b) Nat.Fast.Unity (&ex - &k - &k)%b
            (&k + &k)%b.
        lemma back : ((&ex - &k - &k) + (&k + &k))%b = &ex.
        {
          leibniz
            <- (Bin.Signed.addition.associativity (&ex - &k - &k)%b &k &k),
            (&signed_addition_inversion_subtraction (&ex - &k)%b &k),
            (&signed_addition_inversion_subtraction &ex &k)
            in |- *.
          quod idem est.
        }
        leibniz &back, (scaling.negation (&ex - &k - &k)%b &room), &wx in &r0.
        lemma four
          : (value 0%bit 1%nat0_fast Nat.Fast.Unity 10%b * &vx)%q
            = value 0%bit
                (Nat0.Fast.Positive 100%nat_fast
                  * Nat0.Fast.Positive (scale (&ex - &k - &k)%b * &b)%nat_fast)%nat0_fast
                Nat.Fast.Unity (&k + &k)%b.
        {
          leibniz
            &r0,
            (combination.product
              0%bit 1%nat0_fast Nat.Fast.Unity 10%b
              0%bit
              (Nat0.Fast.Positive (scale (&ex - &k - &k)%b)
                * Nat0.Fast.Positive &b)%nat0_fast
              (Nat.Fast.Unity * Nat.Fast.Unity)%nat_fast (&k + &k)%b)
            in |- *.
          ipso
            (distance.rescaling
              0%bit (Nat0.Fast.Positive (scale (&ex - &k - &k)%b * &b)%nat_fast)
              Nat.Fast.Unity 10%b (&k + &k)%b).
        }
        lemma square
          : ((&r + &w) * (&r + &w))%q
            = value 0%bit
                (Nat0.Fast.Positive 100%nat_fast * (&u * &u))%nat0_fast Nat.Fast.Unity
                (&k + &k)%b.
        {
          leibniz
            &total,
            (combination.product
              &s (Nat0.Fast.Positive 10%nat_fast * &u)%nat0_fast Nat.Fast.Unity &k
              &s (Nat0.Fast.Positive 10%nat_fast * &u)%nat0_fast Nat.Fast.Unity &k),
            (Bit.sejunction.irreflexivity &s),
            (&multiplication_interchange
              (Nat0.Fast.Positive 10%nat_fast) &u (Nat0.Fast.Positive 10%nat_fast) &u)
            in |- *.
          quod idem est.
        }
        lemma unfolded
          : root.square &m &x
            = match Nat0.Fast.root.square.nat.fast (scale (&ex - &k - &k)%b * &b)%nat_fast with
              | Product.introduction q Nat0.Fast.Zero => round &m 0%bit q Nat.Fast.Unity &k
              | Product.introduction q (Nat0.Fast.Positive _) =>
                  round &m 0%bit (Nat0.Fast.Positive 10%nat_fast * q + 1)%nat0_fast 10%nat_fast &k
              end.
        {
          simpl root.square in |- *.
          leibniz &rx in |- *.
          quod idem est.
        }
        leibniz &unfolded in &hr.
        match (Nat0.Fast.root.square.nat.fast (scale (&ex - &k - &k)%b * &b)%nat_fast) with | q rho end |- c.
        match (Nat0.Fast.radication.square.nat.fast.specification _ &q &rho &c) with | hq hb end.
        lemma bracket
          : forsome (cc : Rational) (A : Nat0.Fast),
              (Rational.abs (cc - &r)%q <= Rational.abs (cc - &w)%q)%q
              /\ (cc + cc)%q = value 0%bit A Nat.Fast.Unity &k
              /\ (0 < A)%nat0_fast
              /\ ((Nat0.Fast.Positive 10%nat_fast * &u <= A)%nat0_fast
                -> (&u * &u
                  <= Nat0.Fast.Positive (scale (&ex - &k - &k)%b * &b)%nat_fast)%nat0_fast)
              /\ ((A <= Nat0.Fast.Positive 10%nat_fast * &u)%nat0_fast
                -> (Nat0.Fast.Positive (scale (&ex - &k - &k)%b * &b)%nat_fast
                  <= &u * &u)%nat0_fast).
        {
          match &rho with | | p end.
          - let proof hr
              : convert.into.rational (round &m 0%bit &q Nat.Fast.Unity &k) = Some &r
              := &hr.
            lemma near
              : (Rational.abs (value 0%bit &q Nat.Fast.Unity &k - &r)%q
                <= Rational.abs (value 0%bit &q Nat.Fast.Unity &k - &w)%q)%q.
            {
              ipso (rounding.nearest &m 0%bit &q Nat.Fast.Unity &k &z &r &w &hr &hz).
            }
            exists (value 0%bit &q Nat.Fast.Unity &k), (&q + &q)%nat0_fast.
            divide et impera.
            + ipso &near.
            + divide et impera.
              * ipso (combination.sum 0%bit &q &q Nat.Fast.Unity &k).
              * divide et impera.
                --  match &q with | | c' end.
                    ++  let proof hq
                          : Nat0.Fast.Zero
                            = Nat0.Fast.Positive (scale (&ex - &k - &k)%b * &b)%nat_fast
                          := &hq.
                        ex &hq quodlibet.
                    ++  ipso (&positive_order_positivity (&c' + &c')%nat_fast).
                --  divide et impera.
                    ++  intro le.
                        leibniz <- (&multiplication_left_doubling &q) in &le.
                        let proof uq
                          := &multiplication_left_order_cancellation
                            (Nat0.Fast.Positive 10%nat_fast) _ _ (&positive_order_positivity 10%nat_fast) &le.
                        ipso
                          (modus aequans
                            (Nat0.Fast.radication.square.characterization
                              (Nat0.Fast.Positive (scale (&ex - &k - &k)%b * &b)%nat_fast)
                              &q 0%nat0_fast &u &c),
                            &uq).
                    ++  intro le.
                        leibniz <- (&multiplication_left_doubling &q) in &le.
                        let proof qu
                          := &multiplication_left_order_cancellation
                            (Nat0.Fast.Positive 10%nat_fast) _ _ (&positive_order_positivity 10%nat_fast) &le.
                        simpl Nat0.Fast.LessThanOrEqualTo, Closure.Reflexive in &qu.
                        match &qu with | same | less end.
                        **  match (Nat0.Fast.addition.identity (&q * &q)%nat0_fast) with | _ i end.
                            leibniz &i, &same in &hq.
                            leibniz <- &hq in |- *.
                            ipso (Closure.Reflexive.reflexivity _).
                        **  lemma beyond
                              : (Nat0.Fast.Positive (scale (&ex - &k - &k)%b * &b)%nat_fast
                                < &u * &u)%nat0_fast.
                            {
                              match
                                (Ordered.order.strict.trichotomy (compare := Nat0.Fast.compare)
                                  (Nat0.Fast.Positive
                                    (scale (&ex - &k - &k)%b * &b)%nat_fast)
                                  (&u * &u)%nat0_fast)
                                with | under | others end.
                              - ipso &under.
                              - lemma within
                                  : (&u * &u
                                    <= Nat0.Fast.Positive
                                      (scale (&ex - &k - &k)%b * &b)%nat_fast)%nat0_fast.
                                {
                                  match &others with | level | over end.
                                  - leibniz &level in |- *.
                                    ipso (Closure.Reflexive.reflexivity _).
                                  - ipso (Closure.Reflexive.inclusion _ _ &over).
                                }
                                let proof uq
                                  := modus aequans
                                    (Nat0.Fast.radication.square.characterization
                                      (Nat0.Fast.Positive
                                        (scale (&ex - &k - &k)%b * &b)%nat_fast)
                                      &q 0%nat0_fast &u &c),
                                    &within.
                                ex
                                  (&order_strict_irreflexivity _
                                    (Closure.Reflexive.right.absorption &less &uq))
                                  quodlibet.
                            }
                            ipso (Closure.Reflexive.inclusion _ _ &beyond).
          - let proof hr
              : convert.into.rational
                  (round &m 0%bit
                    (Nat0.Fast.Positive 10%nat_fast * &q + 1)%nat0_fast 10%nat_fast &k)
                = Some &r
              := &hr.
            lemma near
              : (Rational.abs
                  (value 0%bit (Nat0.Fast.Positive 10%nat_fast * &q + 1)%nat0_fast 10%nat_fast &k
                    - &r)%q
                <= Rational.abs
                  (value 0%bit (Nat0.Fast.Positive 10%nat_fast * &q + 1)%nat0_fast 10%nat_fast &k
                    - &w)%q)%q.
            {
              ipso
                (rounding.nearest
                  &m 0%bit (Nat0.Fast.Positive 10%nat_fast * &q + 1)%nat0_fast 10%nat_fast &k
                  &z &r &w &hr &hz).
            }
            exists
              (value 0%bit (Nat0.Fast.Positive 10%nat_fast * &q + 1)%nat0_fast 10%nat_fast &k),
              (Nat0.Fast.Positive 10%nat_fast * &q + 1)%nat0_fast.
            divide et impera.
            + ipso &near.
            + divide et impera.
              * let proof doubled
                  := combination.sum
                    0%bit (Nat0.Fast.Positive 10%nat_fast * &q + 1)%nat0_fast
                    (Nat0.Fast.Positive 10%nat_fast * &q + 1)%nat0_fast 10%nat_fast &k.
                let proof spread
                  := distance.expansion
                    0%bit (Nat0.Fast.Positive 10%nat_fast * &q + 1)%nat0_fast Nat.Fast.Unity &k
                    10%nat_fast.
                leibniz
                  (Nat0.Fast.multiplication.commutativity
                    (Nat0.Fast.Positive 10%nat_fast * &q + 1)%nat0_fast
                    (Nat0.Fast.Positive 10%nat_fast)),
                  (&multiplication_left_doubling (Nat0.Fast.Positive 10%nat_fast * &q + 1)%nat0_fast)
                  in &spread.
                ipso (trans &doubled, (symm &spread)).
              * divide et impera.
                --  leibniz <- (&incrementation_specification (Nat0.Fast.Positive 10%nat_fast * &q)%nat0_fast)
                      in |- *.
                    ipso (&incrementation_order_positivity _).
                --  divide et impera.
                    ++  intro le.
                        lemma uq : (&u <= &q)%nat0_fast.
                        {
                          match
                            (Ordered.order.strict.trichotomy (compare := Nat0.Fast.compare) &u &q)
                            with | lt | rest5 end.
                          - ipso (Closure.Reflexive.inclusion _ _ &lt).
                          - match &rest5 with | same | gt end.
                            + leibniz &same in |- *.
                              ipso (Closure.Reflexive.reflexivity _).
                            + let proof next := &order_succession _ _ &gt.
                              let proof wide
                                := &multiplication_left_order_monotonicity
                                  (Nat0.Fast.Positive 10%nat_fast) _ _ &next.
                              match
                                (Nat0.Fast.multiplication.distributivity.over.addition
                                  (Nat0.Fast.Positive 10%nat_fast) &q 1%nat0_fast)
                                with | spread _ end.
                              match
                                (Nat0.Fast.multiplication.identity (Nat0.Fast.Positive 10%nat_fast))
                                with | _ unit end.
                              leibniz &spread, &unit in &wide.
                              lemma gap : (1 < Nat0.Fast.Positive 10%nat_fast)%nat0_fast.
                              {
                                simpl Nat0.Fast.LessThan in |- *.
                                exists Nat.Fast.Unity.
                                quod idem est.
                              }
                              let proof wider
                                := &addition_order_strict_monotonicity
                                  (Nat0.Fast.Positive 10%nat_fast * &q)%nat0_fast _
                                  (Nat0.Fast.Positive 10%nat_fast * &q)%nat0_fast _
                                  (Closure.Reflexive.reflexivity _) &gap.
                              let proof loop
                                := Closure.Reflexive.right.absorption
                                  (Closure.Reflexive.right.absorption &wider &wide) &le.
                              ex (&order_strict_irreflexivity _ &loop) quodlibet.
                        }
                        ipso
                          (modus aequans
                            (Nat0.Fast.radication.square.characterization
                              (Nat0.Fast.Positive (scale (&ex - &k - &k)%b * &b)%nat_fast)
                              &q (Nat0.Fast.Positive &p) &u &c),
                            &uq).
                    ++  intro le.
                        lemma step
                          : (Nat0.Fast.Positive 10%nat_fast * &q
                            < Nat0.Fast.Positive 10%nat_fast * &q + 1)%nat0_fast.
                        {
                          simpl Nat0.Fast.LessThan in |- *.
                          exists Nat.Fast.Unity.
                          quod idem est.
                        }
                        let proof qu
                          := &multiplication_left_order_strict_cancellation _ _ _
                            (Closure.Reflexive.right.absorption &step &le).
                        lemma beyond
                          : (Nat0.Fast.Positive (scale (&ex - &k - &k)%b * &b)%nat_fast
                            < &u * &u)%nat0_fast.
                        {
                          match
                            (Ordered.order.strict.trichotomy (compare := Nat0.Fast.compare)
                              (Nat0.Fast.Positive (scale (&ex - &k - &k)%b * &b)%nat_fast)
                              (&u * &u)%nat0_fast)
                            with | under | others end.
                          - ipso &under.
                          - lemma within
                              : (&u * &u
                                <= Nat0.Fast.Positive
                                  (scale (&ex - &k - &k)%b * &b)%nat_fast)%nat0_fast.
                            {
                              match &others with | level | over end.
                              - leibniz &level in |- *.
                                ipso (Closure.Reflexive.reflexivity _).
                              - ipso (Closure.Reflexive.inclusion _ _ &over).
                            }
                            let proof uq
                              := modus aequans
                                (Nat0.Fast.radication.square.characterization
                                  (Nat0.Fast.Positive
                                    (scale (&ex - &k - &k)%b * &b)%nat_fast)
                                  &q (Nat0.Fast.Positive &p) &u &c),
                                &within.
                            ex
                              (&order_strict_irreflexivity _
                                (Closure.Reflexive.right.absorption &qu &uq))
                              quodlibet.
                        }
                        ipso (Closure.Reflexive.inclusion _ _ &beyond).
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
            leibniz &total, &twice in &mid.
            match &s with | | end.
            ++  let proof le := &reading _ _ _ &mid.
                let proof sq := &multiplication_left_order_monotonicity
                  (Nat0.Fast.Positive 100%nat_fast) _ _ (&lower &le).
                leibniz &square, &four in |- *.
                ipso (disjoin _, (&compare _ _ _ &sq)).
            ++  match &u with | | c' end.
                **  leibniz &square, &four in |- *.
                    let proof zero
                      := value.zero
                        0%bit Nat.Fast.Unity (&k + &k)%b.
                    let proof nonnegative
                      := distance.nonnegativity
                        (Nat0.Fast.Positive 100%nat_fast
                          * Nat0.Fast.Positive (scale (&ex - &k - &k)%b * &b)%nat_fast
                        )%nat0_fast
                        Nat.Fast.Unity (&k + &k)%b.
                    leibniz <- &zero in &nonnegative.
                    ipso (disjoin _, &nonnegative).
                **  leibniz &total in |- *.
                    ipso (disjoin (value.negativity (10 * &c')%nat_fast Nat.Fast.Unity &k), _).
        --  intro gt.
            let proof mid := &right &gt.
            leibniz &total, &twice in &mid.
            match &s with | | end.
            ++  let proof le := &reading _ _ _ &mid.
                let proof sq := &multiplication_left_order_monotonicity
                  (Nat0.Fast.Positive 100%nat_fast) _ _ (&upper &le).
                leibniz &square, &four in |- *.
                ipso (&compare _ _ _ &sq).
            ++  match &A with | | a' end.
                **  ex (&order_strict_irreflexivity _ &pos) quodlibet.
                **  let proof above := value.positivity &a' Nat.Fast.Unity &k.
                    let proof up := Closure.Reflexive.right.absorption &above &mid.
                    match &u with | | c' end.
                    --- let proof zero : value 1%bit 0%nat0_fast Nat.Fast.Unity &k = Rational.Zero
                          := value.zero 1%bit Nat.Fast.Unity &k.
                        let proof up
                          : (Rational.Zero < value 1%bit 0%nat0_fast Nat.Fast.Unity &k)%q
                          := &up.
                        leibniz &zero in &up.
                        ex
                          (Ordered.order.strict.irreflexivity (compare := Rational.compare) _ &up)
                          quodlibet.
                    --- let proof under := value.negativity (10 * &c')%nat_fast Nat.Fast.Unity &k.
                        let proof loop := Rational.order.strict.transitivity _ _ _ &up &under.
                        ex
                          (Ordered.order.strict.irreflexivity (compare := Rational.compare) _ &loop)
                          quodlibet.
      * let proof neg := value.negativity &b Nat.Fast.Unity &ex.
        leibniz <- &wx in &hn.
        ex
          (Ordered.order.strict.irreflexivity (compare := Rational.compare) _
            (Closure.Reflexive.right.absorption &neg &hn))
          quodlibet.
Qed.

End square. (* IEEE754.Laws.radication.square *)

End radication. (* IEEE754.Laws.radication *)

Module comparison. (* IEEE754.Laws.comparison *)

Module reading. (* IEEE754.Laws.comparison.reading *)

(* A zero is its sign over an exponent field and a trailing significand of 0. *)
(* IEEE754.Laws.comparison.reading.zero *)
Local Lemma zero
  : forall (x : T) (s : Bit),
      convert.into.representation x = Representation.Zero s
      -> field.sign (convert.into.bits x) = s
        /\ field.exponent (convert.into.bits x) = 0%nat0_fast
        /\ field.significand.trailing (convert.into.bits x) = 0%nat0_fast.
Proof.
  lemma positive_order_positivity
    : forall (x : Nat.Fast), (0 < Nat0.Fast.Positive x)%nat0_fast.
  {
    intro x.
    mutatis mutandis in |- *.
    ipso (Nat0.positive.order.positivity (Nat.Fast.convert.into.nat &x)).
  }
  intros x s h.
  let proof back := conversion.representation.section &x.
  leibniz &h in &back.
  leibniz <- &back in |- *.
  ipso
    (assembly.retraction &s 0%nat0_fast 0%nat0_fast
      (&positive_order_positivity _) (&positive_order_positivity _)).
Qed.

(* A finite number decodes from its fields: an exponent field of 0 holds the
 * significand itself at the least exponent, a positive one, below all ones,
 * adds the leading bit and the exponent less the bias.
 *)
(* IEEE754.Laws.comparison.reading.finite *)
Local Lemma finite
  : forall (x : T) (s : Bit) (m : Nat0.Fast) (e : Bin.Signed)
      (a : Assert (Representation.test.bounds.normal m e
                    || Representation.test.bounds.subnormal m e)%bool),
      convert.into.representation x = Representation.Finite s m e a
      -> field.sign (convert.into.bits x) = s
        /\ ((field.exponent (convert.into.bits x) = 0%nat0_fast
              /\ m = field.significand.trailing (convert.into.bits x)
              /\ e = (F.exponent.minimum - F.width.significand.trailing)%b)
            \/ (forsome (p : Nat.Fast),
                  field.exponent (convert.into.bits x) = Nat0.Fast.Positive p
                  /\ Nat.Fast.compare p (F.bias :: 1)%nat_fast = Comparison.Less
                  /\ m
                    = (field.significand.trailing (convert.into.bits x)
                      + Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
                  /\ e = (Nat0.Fast.Positive p - F.bias - F.width.significand.trailing)%b)).
Proof.
  lemma guarded
    : forall (c : Bool) (R : Type) (f : Assert c -> R) (d : R) (r : R),
        Option.unwrap.or d (Assert.guard c f) = r -> d = r \/ forsome (p : Assert c), f p = r.
  {
    intros c R f d r h.
    match &c with | | end.
    - ipso (disjoin _, (Exists.introduction I &h)).
    - ipso (disjoin &h, _).
  }
  lemma injectivity
    : forall (s1 : Bit) (m1 : Nat0.Fast) (e1 : Bin.Signed)
        (a1 : Assert (Representation.test.bounds.normal m1 e1
                      || Representation.test.bounds.subnormal m1 e1)%bool)
        (s2 : Bit) (m2 : Nat0.Fast) (e2 : Bin.Signed)
        (a2 : Assert (Representation.test.bounds.normal m2 e2
                      || Representation.test.bounds.subnormal m2 e2)%bool),
        Representation.Finite s1 m1 e1 a1 = Representation.Finite s2 m2 e2 a2
        -> s1 = s2 /\ m1 = m2 /\ e1 = e2.
  {
    intros s1 m1 e1 a1 s2 m2 e2 a2 h.
    divide et impera.
    - congru
        (fun (r : Representation) .
          match r with | Representation.Finite s _ _ _ => s | _ => &s1 end),
        &h |- f.
      ipso &f.
    - divide et impera.
      + congru
          (fun (r : Representation) .
            match r with | Representation.Finite _ m _ _ => m | _ => &m1 end),
          &h |- f.
        ipso &f.
      + congru
          (fun (r : Representation) .
            match r with | Representation.Finite _ _ e _ => e | _ => &e1 end),
          &h |- f.
        ipso &f.
  }
  intros x s m e a h.
  simpl convert.into.representation, decode in &h.
  match (field.exponent (convert.into.bits &x)) with | | p end.
  - match (field.significand.trailing (convert.into.bits &x)) with | | q end.
    + ex &h quodlibet.
    + match (&guarded _ _ _ _ _ &h) with | z | w end.
      * ex &z quodlibet.
      * match &w with | g k end.
        match (&injectivity _ _ _ _ _ _ _ _ &k) with | es rest end.
        match &rest with | em ee end.
        ipso (conjoin &es, (disjoin (conjoin (refl _), (conjoin (symm &em), (symm &ee))), _)).
  - match (Nat.Fast.compare &p (F.bias :: 1)%nat_fast) with | | | end |- c.
    + match (&guarded _ _ _ _ _ &h) with | z | w end.
      * ex &z quodlibet.
      * match &w with | g k end.
        match (&injectivity _ _ _ _ _ _ _ _ &k) with | es rest end.
        match &rest with | em ee end.
        ipso
          (conjoin &es,
            (disjoin _,
              (Exists.introduction &p
                (conjoin (refl _), (conjoin &c, (conjoin (symm &em), (symm &ee))))))).
    + match (field.significand.trailing (convert.into.bits &x)) with | | q end.
      * ex &h quodlibet.
      * match (&guarded _ _ _ _ _ &h) with | z | w end.
        -- ex &z quodlibet.
        -- match &w with | g k end.
          ex &k quodlibet.
    + match (field.significand.trailing (convert.into.bits &x)) with | | q end.
      * ex &h quodlibet.
      * match (&guarded _ _ _ _ _ &h) with | z | w end.
        -- ex &z quodlibet.
        -- match &w with | g k end.
          ex &k quodlibet.
Qed.

(* A NaN decodes from an exponent field of all ones, or more, and a trailing
 * significand that is its payload.
 *)
(* IEEE754.Laws.comparison.reading.nan *)
Local Lemma nan
  : forall (x : T) (s : Bit) (n : Nat0.Fast) (a : Assert (Representation.test.bounds.payload n)),
      convert.into.representation x = Representation.NaN s n a
      -> field.sign (convert.into.bits x) = s
        /\ field.significand.trailing (convert.into.bits x) = n
        /\ forsome (q : Nat.Fast),
            field.exponent (convert.into.bits x) = Nat0.Fast.Positive q
            /\ ~ (Nat.Fast.compare q (F.bias :: 1)%nat_fast = Comparison.Less).
Proof.
  lemma guarded
    : forall (c : Bool) (R : Type) (f : Assert c -> R) (d : R) (r : R),
        Option.unwrap.or d (Assert.guard c f) = r -> d = r \/ forsome (p : Assert c), f p = r.
  {
    intros c R f d r h.
    match &c with | | end.
    - ipso (disjoin _, (Exists.introduction I &h)).
    - ipso (disjoin &h, _).
  }
  lemma injectivity
    : forall (s1 : Bit) (n1 : Nat0.Fast) (a1 : Assert (Representation.test.bounds.payload n1))
        (s2 : Bit) (n2 : Nat0.Fast) (a2 : Assert (Representation.test.bounds.payload n2)),
        Representation.NaN s1 n1 a1 = Representation.NaN s2 n2 a2 -> s1 = s2 /\ n1 = n2.
  {
    intros s1 n1 a1 s2 n2 a2 h.
    divide et impera.
    - congru
        (fun (r : Representation) . match r with | Representation.NaN s _ _ => s | _ => &s1 end),
        &h |- f.
      ipso &f.
    - congru
        (fun (r : Representation) . match r with | Representation.NaN _ n _ => n | _ => &n1 end),
        &h |- f.
      ipso &f.
  }
  intros x s n a h.
  simpl convert.into.representation, decode in &h.
  match (field.exponent (convert.into.bits &x)) with | | p end |- eE.
  - match (field.significand.trailing (convert.into.bits &x)) with | | q end.
    + ex &h quodlibet.
    + match (&guarded _ _ _ _ _ &h) with | z | w end.
      * ex &z quodlibet.
      * match &w with | g k end.
        ex &k quodlibet.
  - match (Nat.Fast.compare &p (F.bias :: 1)%nat_fast) with | | | end |- c.
    + match (&guarded _ _ _ _ _ &h) with | z | w end.
      * ex &z quodlibet.
      * match &w with | g k end.
        ex &k quodlibet.
    + match (field.significand.trailing (convert.into.bits &x)) with | | q end |- eT.
      * ex &h quodlibet.
      * match (&guarded _ _ _ _ _ &h) with | z | w end.
        -- ex &z quodlibet.
        -- match &w with | g k end.
          match (&injectivity _ _ _ _ _ _ &k) with | es en end.
          lemma differs : ~ (Nat.Fast.compare &p (F.bias :: 1)%nat_fast = Comparison.Less).
          {
            simpl (~ _) in |- *.
            intro l.
            leibniz &c in &l.
            ex &l quodlibet.
          }
          ipso
            (conjoin &es,
              (conjoin &en, (Exists.introduction &p (conjoin (refl _), &differs)))).
    + match (field.significand.trailing (convert.into.bits &x)) with | | q end |- eT.
      * ex &h quodlibet.
      * match (&guarded _ _ _ _ _ &h) with | z | w end.
        -- ex &z quodlibet.
        -- match &w with | g k end.
          match (&injectivity _ _ _ _ _ _ &k) with | es en end.
          lemma differs : ~ (Nat.Fast.compare &p (F.bias :: 1)%nat_fast = Comparison.Less).
          {
            simpl (~ _) in |- *.
            intro l.
            leibniz &c in &l.
            ex &l quodlibet.
          }
          ipso
            (conjoin &es,
              (conjoin &en, (Exists.introduction &p (conjoin (refl _), &differs)))).
Qed.

(* An infinity is its sign over an exponent field of all ones and a trailing
 * significand of 0.
 *)
(* IEEE754.Laws.comparison.reading.infinity *)
Local Lemma infinity
  : forall (s : Bit),
      field.sign (convert.into.bits (convert.from.representation (Representation.Infinity s))) = s
      /\ field.exponent
          (convert.into.bits (convert.from.representation (Representation.Infinity s)))
        = Nat0.Fast.Positive (F.bias :: 1)%nat_fast
      /\ field.significand.trailing
          (convert.into.bits (convert.from.representation (Representation.Infinity s)))
        = 0%nat0_fast.
Proof.
  lemma positive_order_positivity
    : forall (x : Nat.Fast), (0 < Nat0.Fast.Positive x)%nat0_fast.
  {
    intro x.
    mutatis mutandis in |- *.
    ipso (Nat0.positive.order.positivity (Nat.Fast.convert.into.nat &x)).
  }
  lemma nat_fast_incrementation_specification
    : forall (b : Nat.Fast), (++ b = b + Nat.Fast.Unity)%nat_fast.
  {
    intro b.
    mutatis mutandis in |- *.
    leibniz (Nat.addition.commutativity (Nat.Fast.convert.into.nat &b) Nat.One) in |- *.
    quod idem est.
  }
  lemma ones
    : (Nat0.Fast.Positive (F.bias :: 1)%nat_fast
      < Nat0.Fast.Positive (10 ^ F.width.exponent)%nat_fast)%nat0_fast.
  {
    simpl Nat0.Fast.LessThan in |- *.
    exists Nat.Fast.Unity.
    leibniz <- F.bias.specification in |- *.
    lemma step : ((F.bias :: 1) + Nat.Fast.Unity = 10 * (++ F.bias))%nat_fast.
    {
      leibniz <- (&nat_fast_incrementation_specification (F.bias :: 1)%nat_fast) in |- *.
      quod idem est.
    }
    ipso (congru Nat0.Fast.Positive, &step).
  }
  intro s.
  ipso
    (assembly.retraction &s (Nat0.Fast.Positive (F.bias :: 1)%nat_fast) 0%nat0_fast
      &ones (&positive_order_positivity _)).
Qed.

End reading. (* IEEE754.Laws.comparison.reading *)

Module magnitude. (* IEEE754.Laws.comparison.magnitude *)

(* The magnitudes of two finite numbers compare as their fields do, the
 * biased exponent first, then the trailing significand: an exponent field of
 * 0 holds a zero or a subnormal at the least exponent, a positive one a normal
 * value with its leading bit, and every normal value exceeds every subnormal.
 *)
(* IEEE754.Laws.comparison.magnitude.order *)
Local Lemma order
  : forall (E1 : Nat0.Fast) (T1 : Nat0.Fast) (q1 : Rational)
      (E2 : Nat0.Fast) (T2 : Nat0.Fast) (q2 : Rational),
      (T1 < Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
      -> (E1 = 0%nat0_fast
          /\ q1
            = value 0%bit T1 Nat.Fast.Unity
                (F.exponent.minimum - F.width.significand.trailing)%b)
        \/ (forsome (p : Nat.Fast),
              E1 = Nat0.Fast.Positive p
              /\ q1
                  = value 0%bit
                      (T1
                        + Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
                      Nat.Fast.Unity
                      (Nat0.Fast.Positive p - F.bias - F.width.significand.trailing)%b)
      -> (E2 = 0%nat0_fast
          /\ q2
            = value 0%bit T2 Nat.Fast.Unity
                (F.exponent.minimum - F.width.significand.trailing)%b)
        \/ (forsome (p : Nat.Fast),
              E2 = Nat0.Fast.Positive p
              /\ q2
                  = value 0%bit
                      (T2
                        + Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
                      Nat.Fast.Unity
                      (Nat0.Fast.Positive p - F.bias - F.width.significand.trailing)%b)
      -> Product.compare Nat0.Fast.compare Nat0.Fast.compare
          (Product.introduction E1 T1) (Product.introduction E2 T2)
        = Comparison.Less
      -> (q1 < q2)%q.
Proof.
  lemma signed_order_embedding_preservation
    : forall (m : Nat0.Fast) (n : Nat0.Fast),
        (m < n)%nat0_fast
        <-> (Bin.Signed.convert.from.nat0.fast m < Bin.Signed.convert.from.nat0.fast n)%b.
  {
    intros m n.
    divide et impera.
    - intro h.
      mutatis mutandis in &h |- *.
      let proof facto := modus aequans
        (Integer.order.embedding.preservation
          (Nat0.Fast.convert.into.nat0 &m) (Nat0.Fast.convert.into.nat0 &n)),
        &h.
      ipso facto.
    - intro h.
      mutatis mutandis in &h |- *.
      let proof facto := modus aequans
        (Integer.order.embedding.preservation
          (Nat0.Fast.convert.into.nat0 &m) (Nat0.Fast.convert.into.nat0 &n)),
        &h.
      ipso facto.
  }
  lemma signed_order_sign_negativity : forall (p : Nat.Fast), (Bin.Signed.Negative p < 0)%b.
  {
    intro p.
    mutatis mutandis in |- *.
    ipso (Integer.order.sign.negativity (Nat.Fast.convert.into.nat &p)).
  }
  lemma signed_order_strict_irreflexivity : forall (x : Bin.Signed), ~ (x < x)%b.
  {
    intro x.
    mutatis mutandis in |- *.
    ipso (Integer.order.strict.irreflexivity (Bin.Signed.convert.into.integer &x)).
  }
  lemma signed_order_subtraction_positivity
    : forall (x : Bin.Signed) (y : Bin.Signed), (x < y <-> 0 < y - x)%b.
  {
    intros x y.
    divide et impera.
    - intro h.
      mutatis mutandis in &h |- *.
      let proof facto := modus aequans
        (Integer.order.subtraction.positivity
          (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y)),
        &h.
      ipso facto.
    - intro h.
      mutatis mutandis in &h |- *.
      let proof facto := modus aequans
        (Integer.order.subtraction.positivity
          (Bin.Signed.convert.into.integer &x) (Bin.Signed.convert.into.integer &y)),
        &h.
      ipso facto.
  }
  lemma addition_order_strict_monotonicity
    : forall (a : Nat0.Fast) (b : Nat0.Fast) (c : Nat0.Fast) (d : Nat0.Fast),
        (a <= c -> b < d -> a + b < c + d)%nat0_fast.
  {
    intros a b c d h k.
    mutatis mutandis in &h, &k |- *.
    let proof right
      := Nat0.addition.order.strict.monotonicity
          (Nat0.Fast.convert.into.nat0 &a) (Nat0.Fast.convert.into.nat0 &b)
          (Nat0.Fast.convert.into.nat0 &d) &k.
    let proof left
      := Nat0.addition.order.monotonicity
          (Nat0.Fast.convert.into.nat0 &d) (Nat0.Fast.convert.into.nat0 &a)
          (Nat0.Fast.convert.into.nat0 &c) &h.
    leibniz
      (Nat0.addition.commutativity
        (Nat0.Fast.convert.into.nat0 &d) (Nat0.Fast.convert.into.nat0 &a)),
      (Nat0.addition.commutativity
        (Nat0.Fast.convert.into.nat0 &d) (Nat0.Fast.convert.into.nat0 &c))
      in &left.
    ipso (Closure.Reflexive.right.absorption &right &left).
  }
  lemma addition_right_order_extensivity
    : forall (m : Nat0.Fast) (n : Nat0.Fast), (n <= m + n)%nat0_fast.
  {
    intros m n.
    mutatis mutandis in |- *.
    let proof facto := Nat0.addition.right.order.extensivity
      (Nat0.Fast.convert.into.nat0 &m) (Nat0.Fast.convert.into.nat0 &n).
    ipso facto.
  }
  lemma multiplication_left_doubling
    : forall (n : Nat0.Fast), ((Nat0.Fast.Positive 10%nat_fast) * n = n + n)%nat0_fast.
  {
    intro n.
    mutatis mutandis in |- *.
    ipso (Nat0.multiplication.left.doubling (Nat0.Fast.convert.into.nat0 &n)).
  }
  lemma multiplication_left_order_monotonicity
    : forall (k : Nat0.Fast) (m : Nat0.Fast) (n : Nat0.Fast), (m <= n -> k * m <= k * n)%nat0_fast.
  {
    intros k m n h.
    mutatis mutandis in &h |- *.
    let proof facto := Nat0.multiplication.left.order.monotonicity
      (Nat0.Fast.convert.into.nat0 &k) (Nat0.Fast.convert.into.nat0 &m)
      (Nat0.Fast.convert.into.nat0 &n) &h.
    ipso facto.
  }
  lemma multiplication_left_order_strict_monotonicity
    : forall (k : Nat0.Fast) (m : Nat0.Fast) (n : Nat0.Fast),
        (0 < k -> m < n -> k * m < k * n)%nat0_fast.
  {
    intros k m n h l.
    match &k with | | c end.
    - mutatis mutandis in &h.
      ex (Nat0.order.strict.irreflexivity _ &h) quodlibet.
    - mutatis mutandis in &l |- *.
      let proof facto := Nat0.multiplication.left.order.strict.monotonicity
        (Nat.Fast.convert.into.nat &c) (Nat0.Fast.convert.into.nat0 &m)
        (Nat0.Fast.convert.into.nat0 &n) &l.
      ipso facto.
  }
  lemma order_strict_irreflexivity : forall (n : Nat0.Fast), ~ (n < n)%nat0_fast.
  {
    intro n.
    mutatis mutandis in |- *.
    ipso (Nat0.order.strict.irreflexivity (Nat0.Fast.convert.into.nat0 &n)).
  }
  lemma positive_injectivity
    : forall (x : Nat.Fast) (y : Nat.Fast), Nat0.Fast.Positive x = Nat0.Fast.Positive y -> x = y.
  {
    intros x y e.
    mutatis mutandis in &e |- *.
    ipso (Nat0.positive.injectivity &e).
  }
  lemma positive_order_positivity
    : forall (x : Nat.Fast), (0 < Nat0.Fast.Positive x)%nat0_fast.
  {
    intro x.
    mutatis mutandis in |- *.
    ipso (Nat0.positive.order.positivity (Nat.Fast.convert.into.nat &x)).
  }
  lemma integer_rearrangement
    : forall (a : Integer) (b : Integer) (c : Integer), ((a - b) - c = a + ((0 - b) - c))%z.
  {
    intros a b c.
    leibniz
      (Integer.subtraction.specification (&a - &b)%z &c),
      (Integer.subtraction.specification &a &b),
      (Integer.subtraction.specification (0 - &b)%z &c),
      (Integer.subtraction.specification 0%z &b),
      (Integer.addition.left.identity (Integer.negate &b)),
      (Integer.addition.associativity &a (Integer.negate &b) (Integer.negate &c))
      in |- *.
    quod idem est.
  }
  lemma signed_rearrangement
    : forall (a : Bin.Signed) (b : Bin.Signed) (c : Bin.Signed),
        ((a - b) - c = a + ((0 - b) - c))%b.
  {
    intros a b c.
    mutatis mutandis in |- *.
    ipso (&integer_rearrangement _ _ _).
  }
  lemma integer_regrouping
    : forall (a : Integer) (b : Integer) (c : Integer) (d : Integer),
        ((a - c) - d = (a - b) + ((b - c) - d))%z.
  {
    intros a b c d.
    leibniz
      (Integer.subtraction.specification (&a - &c)%z &d),
      (Integer.subtraction.specification &a &c),
      (Integer.subtraction.specification (&b - &c)%z &d),
      (Integer.subtraction.specification &b &c),
      (Integer.subtraction.specification &a &b),
      (Integer.addition.associativity &a (Integer.negate &c) (Integer.negate &d)),
      (Integer.addition.associativity &b (Integer.negate &c) (Integer.negate &d)),
      (Integer.addition.associativity
        &a (Integer.negate &b) (&b + (Integer.negate &c + Integer.negate &d))%z),
      <- (Integer.addition.associativity
          (Integer.negate &b) &b (Integer.negate &c + Integer.negate &d)%z),
      (Integer.addition.left.inverse &b),
      (Integer.addition.left.identity (Integer.negate &c + Integer.negate &d)%z)
      in |- *.
    quod idem est.
  }
  lemma signed_regrouping
    : forall (a : Bin.Signed) (b : Bin.Signed) (c : Bin.Signed) (d : Bin.Signed),
        ((a - c) - d = (a - b) + ((b - c) - d))%b.
  {
    intros a b c d.
    mutatis mutandis in |- *.
    ipso (&integer_regrouping _ _ _ _).
  }
  lemma power
    : forall (r : Nat.Fast),
        (Nat0.Fast.Positive 10%nat_fast <= Nat0.Fast.Positive (10 ^ r)%nat_fast)%nat0_fast.
  {
    intro r.
    mutatis mutandis in |- *.
    let proof w
      := Nat.exponentiation.order.extensivity
          (Nat.append.bit Bool.false Nat.One) (Nat.Fast.convert.into.nat &r).
    match &w with | same | less end.
    - leibniz <- &same in |- *.
      ipso (Closure.Reflexive.reflexivity _).
    - ipso
        (Closure.Reflexive.inclusion _ _
          (modus aequans (Nat0.positive.order.embedding _ _), &less)).
  }
  lemma identity
    : forall (n : Nat0.Fast), (n * Nat0.Fast.Positive Nat.Fast.Unity = n)%nat0_fast.
  {
    intro n.
    match (Nat0.Fast.multiplication.identity &n) with | _ right end.
    ipso &right.
  }
  lemma doubled
    : forall (t : Nat0.Fast) (x : Nat0.Fast),
        (t < x -> t + x < Nat0.Fast.Positive 10%nat_fast * x)%nat0_fast.
  {
    intros t x h.
    leibniz (&multiplication_left_doubling &x), (Nat0.Fast.addition.commutativity &t &x) in |- *.
    ipso (&addition_order_strict_monotonicity &x &t &x &x (Closure.Reflexive.reflexivity &x) &h).
  }
  lemma widened
    : forall (r : Nat.Fast) (x : Nat0.Fast) (y : Nat0.Fast),
        (x <= y
        -> Nat0.Fast.Positive 10%nat_fast * x
            <= Nat0.Fast.Positive (10 ^ r)%nat_fast * y)%nat0_fast.
  {
    intros r x y h.
    let proof a := &multiplication_left_order_monotonicity (Nat0.Fast.Positive 10%nat_fast) _ _ &h.
    let proof b := &multiplication_left_order_monotonicity &y _ _ (&power &r).
    leibniz
      (Nat0.Fast.multiplication.commutativity &y (Nat0.Fast.Positive 10%nat_fast)),
      (Nat0.Fast.multiplication.commutativity &y (Nat0.Fast.Positive (10 ^ &r)%nat_fast))
      in &b.
    ipso (Closure.Reflexive.transitivity _ _ _ &a &b).
  }
  intros E1 T1 q1 E2 T2 q2 bound h1 h2 c.
  simpl Product.compare in &c.
  match (Nat0.Fast.compare &E1 &E2) with | | | end |- k.
  - let proof less := modus aequans (Ordered.comparison.strict.specification _ _), &k.
    match &h1 with | z1 | n1 end; match &h2 with | z2 | n2 end.
    + match &z1 with | e1 r1 end.
      match &z2 with | e2 r2 end.
      leibniz &e1, &e2 in &less.
      ex (&order_strict_irreflexivity _ &less) quodlibet.
    + match &z1 with | e1 r1 end.
      match &n2 with | p rest end.
      match &rest with | e2 r2 end.
      leibniz &r1, &r2 in |- *.
      leibniz F.exponent.minimum.specification, F.exponent.maximum.specification in |- *.
      leibniz
        (&signed_rearrangement 1%b F.bias F.width.significand.trailing),
        (&signed_rearrangement (Nat0.Fast.Positive &p) F.bias F.width.significand.trailing),
        (value.scaling &T1 Nat.Fast.Unity 1%b (0 - F.bias - F.width.significand.trailing)%b),
        (value.scaling
          (&T2 + Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
          Nat.Fast.Unity (Nat0.Fast.Positive &p) (0 - F.bias - F.width.significand.trailing)%b)
        in |- *.
      lemma key
        : (Nat0.Fast.Positive 10%nat_fast * &T1 * Nat0.Fast.Positive Nat.Fast.Unity
          < Nat0.Fast.Positive (10 ^ &p)%nat_fast
               * (&T2 + Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
             * Nat0.Fast.Positive Nat.Fast.Unity)%nat0_fast.
      {
        leibniz
          (&identity (Nat0.Fast.Positive 10%nat_fast * &T1)%nat0_fast),
          (&identity
            (Nat0.Fast.Positive (10 ^ &p)%nat_fast
              * (&T2 + Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast))%nat0_fast)
          in |- *.
        let proof a
          := &multiplication_left_order_strict_monotonicity
              (Nat0.Fast.Positive 10%nat_fast) _ _ (&positive_order_positivity _) &bound.
        let proof b
          := &widened &p _ _
              (&addition_right_order_extensivity &T2
                (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)).
        ipso (Closure.Reflexive.right.absorption &a &b).
      }
      ipso
        (modus aequans
          (value.order
            (Nat0.Fast.Positive 10%nat_fast * &T1)%nat0_fast Nat.Fast.Unity
            (Nat0.Fast.Positive (10 ^ &p)%nat_fast
              * (&T2 + Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast))%nat0_fast
            Nat.Fast.Unity (0 - F.bias - F.width.significand.trailing)%b),
          &key).
    + match &n1 with | p rest end.
      match &rest with | e1 r1 end.
      match &z2 with | e2 r2 end.
      leibniz &e1, &e2 in &less.
      match &less with | d e end.
      ex &e quodlibet.
    + match &n1 with | p1 rest1 end.
      match &rest1 with | e1 r1 end.
      match &n2 with | p2 rest2 end.
      match &rest2 with | e2 r2 end.
      leibniz &e1, &e2 in &less.
      leibniz &r1, &r2 in |- *.
      leibniz
        (&signed_regrouping
          (Nat0.Fast.Positive &p2) (Nat0.Fast.Positive &p1) F.bias F.width.significand.trailing)
        in |- *.
      let proof up := modus aequans (&signed_order_embedding_preservation _ _), &less.
      let proof gap := modus aequans (&signed_order_subtraction_positivity _ _), &up.
      leibniz
        (value.scaling
          (&T2 + Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
          Nat.Fast.Unity (Nat0.Fast.Positive &p2 - Nat0.Fast.Positive &p1)%b
          (Nat0.Fast.Positive &p1 - F.bias - F.width.significand.trailing)%b)
        in |- *.
      match ((Nat0.Fast.Positive &p2 - Nat0.Fast.Positive &p1)%b) with | r | | r end.
      * ex
          (&signed_order_strict_irreflexivity _
            (Bin.Signed.order.strict.transitivity &gap (&signed_order_sign_negativity &r)))
          quodlibet.
      * ex (&signed_order_strict_irreflexivity _ &gap) quodlibet.
      * lemma key
          : ((&T1 + Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
               * Nat0.Fast.Positive Nat.Fast.Unity
            < Nat0.Fast.Positive (10 ^ &r)%nat_fast
                 * (&T2 + Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
               * Nat0.Fast.Positive Nat.Fast.Unity)%nat0_fast.
        {
          leibniz
            (&identity
              (&T1 + Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast),
            (&identity
              (Nat0.Fast.Positive (10 ^ &r)%nat_fast
                * (&T2
                  + Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast))%nat0_fast)
            in |- *.
          let proof a := &doubled _ _ &bound.
          let proof b
            := &widened &r _ _
                (&addition_right_order_extensivity &T2
                  (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)).
          ipso (Closure.Reflexive.right.absorption &a &b).
        }
        ipso
          (modus aequans
            (value.order
              (&T1 + Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
              Nat.Fast.Unity
              (Nat0.Fast.Positive (10 ^ &r)%nat_fast
                * (&T2 + Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast))%nat0_fast
              Nat.Fast.Unity (Nat0.Fast.Positive &p1 - F.bias - F.width.significand.trailing)%b),
            &key).
  - let proof same := modus aequans (Ordered.comparison.equality.specification _ _), &k.
    let proof less := modus aequans (Ordered.comparison.strict.specification _ _), &c.
    match &h1 with | z1 | n1 end; match &h2 with | z2 | n2 end.
    + match &z1 with | e1 r1 end.
      match &z2 with | e2 r2 end.
      leibniz &r1, &r2 in |- *.
      lemma key
        : (&T1 * Nat0.Fast.Positive Nat.Fast.Unity
          < &T2 * Nat0.Fast.Positive Nat.Fast.Unity)%nat0_fast.
      {
        leibniz (&identity &T1), (&identity &T2) in |- *.
        ipso &less.
      }
      ipso
        (modus aequans
          (value.order &T1 Nat.Fast.Unity &T2 Nat.Fast.Unity
            (F.exponent.minimum - F.width.significand.trailing)%b),
          &key).
    + match &z1 with | e1 r1 end.
      match &n2 with | p rest end.
      match &rest with | e2 r2 end.
      leibniz &e1, &e2 in &same.
      ex &same quodlibet.
    + match &n1 with | p rest end.
      match &rest with | e1 r1 end.
      match &z2 with | e2 r2 end.
      leibniz &e1, &e2 in &same.
      ex &same quodlibet.
    + match &n1 with | p1 rest1 end.
      match &rest1 with | e1 r1 end.
      match &n2 with | p2 rest2 end.
      match &rest2 with | e2 r2 end.
      leibniz &e1, &e2 in &same.
      let proof pp := &positive_injectivity _ _ &same.
      leibniz &r1, &r2, &pp in |- *.
      lemma key
        : ((&T1 + Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
             * Nat0.Fast.Positive Nat.Fast.Unity
          < (&T2 + Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
             * Nat0.Fast.Positive Nat.Fast.Unity)%nat0_fast.
      {
        leibniz
          (&identity
            (&T1 + Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast),
          (&identity
            (&T2 + Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast),
          (Nat0.Fast.addition.commutativity
            &T1 (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)),
          (Nat0.Fast.addition.commutativity
            &T2 (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast))
          in |- *.
        ipso
          (&addition_order_strict_monotonicity _ _ _ _ (Closure.Reflexive.reflexivity _) &less).
      }
      ipso
        (modus aequans
          (value.order
            (&T1 + Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
            Nat.Fast.Unity
            (&T2 + Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
            Nat.Fast.Unity (Nat0.Fast.Positive &p2 - F.bias - F.width.significand.trailing)%b),
          &key).
  - ex &c quodlibet.
Qed.

(* Negative magnitudes compare the other way round. *)
(* IEEE754.Laws.comparison.magnitude.reversal *)
Local Lemma reversal
  : forall (E1 : Nat0.Fast) (T1 : Nat0.Fast) (q1 : Rational)
      (E2 : Nat0.Fast) (T2 : Nat0.Fast) (q2 : Rational),
      (T1 < Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
      -> (E1 = 0%nat0_fast
          /\ q1
            = value 1%bit T1 Nat.Fast.Unity
                (F.exponent.minimum - F.width.significand.trailing)%b)
        \/ (forsome (p : Nat.Fast),
              E1 = Nat0.Fast.Positive p
              /\ q1
                  = value 1%bit
                      (T1
                        + Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
                      Nat.Fast.Unity
                      (Nat0.Fast.Positive p - F.bias - F.width.significand.trailing)%b)
      -> (E2 = 0%nat0_fast
          /\ q2
            = value 1%bit T2 Nat.Fast.Unity
                (F.exponent.minimum - F.width.significand.trailing)%b)
        \/ (forsome (p : Nat.Fast),
              E2 = Nat0.Fast.Positive p
              /\ q2
                  = value 1%bit
                      (T2
                        + Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
                      Nat.Fast.Unity
                      (Nat0.Fast.Positive p - F.bias - F.width.significand.trailing)%b)
      -> Product.compare Nat0.Fast.compare Nat0.Fast.compare
          (Product.introduction E1 T1) (Product.introduction E2 T2)
        = Comparison.Less
      -> (q2 < q1)%q.
Proof.
  intros E1 T1 q1 E2 T2 q2 bound h1 h2 c.
  match &h1 with | z1 | n1 end; match &h2 with | z2 | n2 end.
  - match &z1 with | e1 r1 end.
    match &z2 with | e2 r2 end.
    let proof mo
      := magnitude.order
          _ _
          (value 0%bit &T1 Nat.Fast.Unity (F.exponent.minimum - F.width.significand.trailing)%b)
          _ _
          (value 0%bit &T2 Nat.Fast.Unity (F.exponent.minimum - F.width.significand.trailing)%b)
          &bound (disjoin (conjoin &e1, (refl _)), _) (disjoin (conjoin &e2, (refl _)), _) &c.
    leibniz &r1, &r2 in |- *.
    ipso (Rational.order.negation.strict.reversal _ _ &mo).
  - match &z1 with | e1 r1 end.
    match &n2 with | p rest end.
    match &rest with | e2 r2 end.
    let proof mo
      := magnitude.order
          _ _
          (value 0%bit &T1 Nat.Fast.Unity (F.exponent.minimum - F.width.significand.trailing)%b)
          _ _
          (value 0%bit
            (&T2 + Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
            Nat.Fast.Unity (Nat0.Fast.Positive &p - F.bias - F.width.significand.trailing)%b)
          &bound (disjoin (conjoin &e1, (refl _)), _)
          (disjoin _, (Exists.introduction &p (conjoin &e2, (refl _)))) &c.
    leibniz &r1, &r2 in |- *.
    ipso (Rational.order.negation.strict.reversal _ _ &mo).
  - match &n1 with | p rest end.
    match &rest with | e1 r1 end.
    match &z2 with | e2 r2 end.
    let proof mo
      := magnitude.order
          _ _
          (value 0%bit
            (&T1 + Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
            Nat.Fast.Unity (Nat0.Fast.Positive &p - F.bias - F.width.significand.trailing)%b)
          _ _
          (value 0%bit &T2 Nat.Fast.Unity (F.exponent.minimum - F.width.significand.trailing)%b)
          &bound (disjoin _, (Exists.introduction &p (conjoin &e1, (refl _))))
          (disjoin (conjoin &e2, (refl _)), _) &c.
    leibniz &r1, &r2 in |- *.
    ipso (Rational.order.negation.strict.reversal _ _ &mo).
  - match &n1 with | p1 rest1 end.
    match &rest1 with | e1 r1 end.
    match &n2 with | p2 rest2 end.
    match &rest2 with | e2 r2 end.
    let proof mo
      := magnitude.order
          _ _
          (value 0%bit
            (&T1 + Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
            Nat.Fast.Unity (Nat0.Fast.Positive &p1 - F.bias - F.width.significand.trailing)%b)
          _ _
          (value 0%bit
            (&T2 + Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
            Nat.Fast.Unity (Nat0.Fast.Positive &p2 - F.bias - F.width.significand.trailing)%b)
          &bound (disjoin _, (Exists.introduction &p1 (conjoin &e1, (refl _))))
          (disjoin _, (Exists.introduction &p2 (conjoin &e2, (refl _)))) &c.
    leibniz &r1, &r2 in |- *.
    ipso (Rational.order.negation.strict.reversal _ _ &mo).
Qed.

(* The value of a finite number read from its fields: an exponent field of 0
 * gives the trailing significand at the least exponent, a positive one adds
 * the leading bit.
 *)
(* IEEE754.Laws.comparison.magnitude.reading *)
Local Lemma reading
  : forall (x : T) (q : Rational),
      convert.into.rational x = Some q
      -> (field.exponent (convert.into.bits x) = 0%nat0_fast
          /\ q
            = value (field.sign (convert.into.bits x))
                (field.significand.trailing (convert.into.bits x)) Nat.Fast.Unity
                (F.exponent.minimum - F.width.significand.trailing)%b)
        \/ (forsome (p : Nat.Fast),
              field.exponent (convert.into.bits x) = Nat0.Fast.Positive p
              /\ q
                  = value (field.sign (convert.into.bits x))
                      (field.significand.trailing (convert.into.bits x)
                        + Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
                      Nat.Fast.Unity
                      (Nat0.Fast.Positive p - F.bias - F.width.significand.trailing)%b).
Proof.
  intros x q h.
  match (convert.into.representation &x) with | s | s | s n a | s m e a end |- r.
  - let proof v := narrowing.rational.zero &x &s &r.
    leibniz &v in &h.
    let proof qz := Option.some.injectivity &h.
    match (reading.zero &x &s &r) with | es rest end.
    match &rest with | ee et end.
    lemma valued
      : &q = value &s 0%nat0_fast Nat.Fast.Unity
          (F.exponent.minimum - F.width.significand.trailing)%b.
    {
      leibniz (value.zero &s Nat.Fast.Unity (F.exponent.minimum - F.width.significand.trailing)%b)
        in |- *.
      ipso (symm &qz).
    }
    leibniz &es, &et in |- *.
    ipso (disjoin (conjoin &ee, &valued), _).
  - let proof k := &h.
    simpl convert.into.rational in &k.
    leibniz &r in &k.
    ex &k quodlibet.
  - let proof k := &h.
    simpl convert.into.rational in &k.
    leibniz &r in &k.
    ex &k quodlibet.
  - let proof v := narrowing.rational.finite &x &s &m &e &a &r.
    leibniz &v in &h.
    let proof qv := Option.some.injectivity &h.
    match (reading.finite &x &s &m &e &a &r) with | es rest end.
    leibniz &es in |- *.
    match &rest with | sub | nor end.
    + match &sub with | ee rest' end.
      match &rest' with | em eexp end.
      leibniz &em, &eexp in &qv.
      ipso (disjoin (conjoin &ee, (symm &qv)), _).
    + match &nor with | p rest' end.
      match &rest' with | ee rest'' end.
      match &rest'' with | pl rest''' end.
      match &rest''' with | em eexp end.
      leibniz &em, &eexp in &qv.
      ipso (disjoin _, (Exists.introduction &p (conjoin &ee, (symm &qv)))).
Qed.

End magnitude. (* IEEE754.Laws.comparison.magnitude *)

(* The laws of IEEE 754's [totalOrder] that make it an [Ordered] comparison. *)
Module totalOrder. (* IEEE754.Laws.comparison.totalOrder *)

(* IEEE754.Laws.comparison.totalOrder.antisymmetry *)
Theorem antisymmetry
  : forall (x : T) (y : T), compare.totalOrder x y = Comparison.transpose (compare.totalOrder y x).
Proof.
  intros x y.
  simpl compare.totalOrder in |- *.
  match (field.sign (convert.into.bits &x)) with | | end;
    match (field.sign (convert.into.bits &y)) with | | end.
  - ipso (Product.comparison.antisymmetry _ _ _ _).
  - quod idem est.
  - quod idem est.
  - ipso (Product.comparison.antisymmetry _ _ _ _).
Qed.

(* IEEE754.Laws.comparison.totalOrder.transitivity *)
Theorem transitivity
  : forall (x : T) (y : T) (z : T),
      totalOrder.LessThan x y -> totalOrder.LessThan y z -> totalOrder.LessThan x z.
Proof.
  intros x y z h k.
  simpl totalOrder.LessThan, compare.totalOrder in &h, &k |- *.
  match (field.sign (convert.into.bits &x)) with | | end;
    match (field.sign (convert.into.bits &y)) with | | end;
    match (field.sign (convert.into.bits &z)) with | | end.
  - ipso (Product.comparison.transitivity _ _ _ _ _ &h &k).
  - ex &k quodlibet.
  - ex &h quodlibet.
  - ex &h quodlibet.
  - quod idem est.
  - ex &k quodlibet.
  - quod idem est.
  - ipso (Product.comparison.transitivity _ _ _ _ _ &k &h).
Qed.

(* Equal answers come only from one sign and equal fields, and the fields
 * put back together give the bits.
 *)
(* IEEE754.Laws.comparison.totalOrder.specification *)
Theorem specification
  : forall (x : T) (y : T),
      (compare.totalOrder x y = Comparison.Less <-> totalOrder.LessThan x y)
      /\ (compare.totalOrder x y = Comparison.Equal <-> x = y).
Proof.
  intros x y.
  divide et impera.
  - simpl totalOrder.LessThan in |- *.
    divide et impera; intro e; ipso &e.
  - divide et impera.
    + intro e.
      simpl compare.totalOrder in &e.
      lemma bits : convert.into.bits &x = convert.into.bits &y.
      {
        let proof sx := assembly.section (convert.into.bits &x).
        let proof sy := assembly.section (convert.into.bits &y).
        match (field.sign (convert.into.bits &x)) with | | end;
          match (field.sign (convert.into.bits &y)) with | | end.
        - let proof fields := modus aequans (Ordered.comparison.equality.specification _ _), &e.
          match (Product.introduction.injectivity &fields) with | ee et end.
          leibniz &ee, &et in &sx.
          ipso (trans (symm &sx), &sy).
        - ex &e quodlibet.
        - ex &e quodlibet.
        - let proof fields := modus aequans (Ordered.comparison.equality.specification _ _), &e.
          match (Product.introduction.injectivity &fields) with | ee et end.
          leibniz &ee, &et in &sy.
          ipso (trans (symm &sx), &sy).
      }
      leibniz
        <- (conversion.bits.section &x), <- (conversion.bits.section &y), &bits
        in |- *.
      quod idem est.
    + intro e.
      leibniz &e in |- *.
      simpl compare.totalOrder in |- *.
      match (field.sign (convert.into.bits &y)) with | | end.
      * ipso (Ordered.comparison.reflexivity _).
      * ipso (Ordered.comparison.reflexivity _).
Qed.

(* Two finite numbers in the numeric order are in this order too. *)
(* IEEE754.Laws.comparison.totalOrder.agreement *)
Theorem agreement
  : forall (x : T) (y : T) (qx : Rational) (qy : Rational),
      convert.into.rational x = Some qx
      -> convert.into.rational y = Some qy
      -> (qx < qy)%q
      -> compare.totalOrder x y = Comparison.Less.
Proof.
  lemma division_specification
    : forall (n : Nat0.Fast) (d : Nat.Fast),
        (((n /. d) * (Nat0.Fast.Positive d)) + (n %. d) = n
        /\ (n %. d) < Nat0.Fast.Positive d)%nat0_fast.
  {
    intros n d.
    match
      (Nat0.division.specification (Nat0.Fast.convert.into.nat0 &n) (Nat.Fast.convert.into.nat &d))
      with | e l end.
    divide et impera.
    - mutatis mutandis in |- *.
      ipso &e.
    - mutatis mutandis in |- *.
      ipso &l.
  }
  lemma nonnegative
    : forall (m : Nat0.Fast) (e : Bin.Signed), (Rational.Zero <= value 0%bit m Nat.Fast.Unity e)%q.
  {
    intros m e.
    match &m with | | a end.
    - leibniz (value.zero 0%bit Nat.Fast.Unity &e) in |- *.
      ipso (Closure.Reflexive.reflexivity _).
    - ipso (Closure.Reflexive.inclusion _ _ (value.positivity &a Nat.Fast.Unity &e)).
  }
  lemma nonpositive
    : forall (m : Nat0.Fast) (e : Bin.Signed), (value 1%bit m Nat.Fast.Unity e <= Rational.Zero)%q.
  {
    intros m e.
    match &m with | | a end.
    - leibniz (value.zero 1%bit Nat.Fast.Unity &e) in |- *.
      ipso (Closure.Reflexive.reflexivity _).
    - ipso (Closure.Reflexive.inclusion _ _ (value.negativity &a Nat.Fast.Unity &e)).
  }
  lemma flip
    : forall (a : Product Nat0.Fast Nat0.Fast) (b : Product Nat0.Fast Nat0.Fast),
        Product.compare Nat0.Fast.compare Nat0.Fast.compare a b = Comparison.Greater
        -> Product.compare Nat0.Fast.compare Nat0.Fast.compare b a = Comparison.Less.
  {
    intros a b h.
    leibniz (Product.comparison.antisymmetry _ _ &a &b) in &h.
    match (Product.compare Nat0.Fast.compare Nat0.Fast.compare &b &a) with | | | end.
    - quod idem est.
    - ex &h quodlibet.
    - ex &h quodlibet.
  }
  intros x y qx qy hx hy l.
  let proof fx := magnitude.reading &x &qx &hx.
  let proof fy := magnitude.reading &y &qy &hy.
  match
    (&division_specification
      (F.convert.into.nat0.fast (convert.into.bits &x))
      (10 ^ F.width.significand.trailing)%nat_fast)
    with | _ tx end.
  match
    (&division_specification
      (F.convert.into.nat0.fast (convert.into.bits &y))
      (10 ^ F.width.significand.trailing)%nat_fast)
    with | _ ty end.
  let proof tx
    : (field.significand.trailing (convert.into.bits &x)
      < Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
    := &tx.
  let proof ty
    : (field.significand.trailing (convert.into.bits &y)
      < Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
    := &ty.
  lemma unequal : ~ (&x = &y).
  {
    simpl (~ _) in |- *.
    intro e.
    leibniz &e in &hx.
    leibniz &hx in &hy.
    let proof same := Option.some.injectivity &hy.
    leibniz &same in &l.
    ex (Ordered.order.strict.irreflexivity (compare := Rational.compare) _ &l) quodlibet.
  }
  match (specification &x &y) with | _ equality end.
  simpl compare.totalOrder in |- *.
  match (field.sign (convert.into.bits &x)) with | | end |- sx;
    match (field.sign (convert.into.bits &y)) with | | end |- sy.
  - match
      (Product.compare Nat0.Fast.compare Nat0.Fast.compare
        (Product.introduction
          (field.exponent (convert.into.bits &x))
          (field.significand.trailing (convert.into.bits &x)))
        (Product.introduction
          (field.exponent (convert.into.bits &y))
          (field.significand.trailing (convert.into.bits &y))))
      with | | | end |- c.
    + quod idem est.
    + lemma equal : compare.totalOrder &x &y = Comparison.Equal.
      {
        simpl compare.totalOrder in |- *.
        leibniz &sx, &sy in |- *.
        ipso &c.
      }
      ex (&unequal (modus aequans &equality, &equal)) quodlibet.
    + let proof mo := magnitude.order _ _ _ _ _ _ &ty &fy &fx (&flip _ _ &c).
      ex
        (Ordered.order.strict.irreflexivity (compare := Rational.compare) _
          (Rational.order.strict.transitivity _ _ _ &l &mo))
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
      (Ordered.order.strict.irreflexivity (compare := Rational.compare) _
        (Closure.Reflexive.left.absorption &above (Closure.Reflexive.right.absorption &l &below)))
      quodlibet.
  - quod idem est.
  - match
      (Product.compare Nat0.Fast.compare Nat0.Fast.compare
        (Product.introduction
          (field.exponent (convert.into.bits &y))
          (field.significand.trailing (convert.into.bits &y)))
        (Product.introduction
          (field.exponent (convert.into.bits &x))
          (field.significand.trailing (convert.into.bits &x))))
      with | | | end |- c.
    + quod idem est.
    + lemma equal : compare.totalOrder &x &y = Comparison.Equal.
      {
        simpl compare.totalOrder in |- *.
        leibniz &sx, &sy in |- *.
        ipso &c.
      }
      ex (&unequal (modus aequans &equality, &equal)) quodlibet.
    + let proof mo := magnitude.reversal _ _ _ _ _ _ &tx &fx &fy (&flip _ _ &c).
      ex
        (Ordered.order.strict.irreflexivity (compare := Rational.compare) _
          (Rational.order.strict.transitivity _ _ _ &l &mo))
        quodlibet.
Qed.

(* Two finite numbers in this order are in the numeric order, but for -0
 * before +0, which are one number.
 *)
(* IEEE754.Laws.comparison.totalOrder.monotonicity *)
Theorem monotonicity
  : forall (x : T) (y : T) (qx : Rational) (qy : Rational),
      convert.into.rational x = Some qx
      -> convert.into.rational y = Some qy
      -> compare.totalOrder x y = Comparison.Less
      -> (qx < qy)%q \/ (test.zero x = true /\ test.zero y = true).
Proof.
  lemma division_specification
    : forall (n : Nat0.Fast) (d : Nat.Fast),
        (((n /. d) * (Nat0.Fast.Positive d)) + (n %. d) = n
        /\ (n %. d) < Nat0.Fast.Positive d)%nat0_fast.
  {
    intros n d.
    match
      (Nat0.division.specification (Nat0.Fast.convert.into.nat0 &n) (Nat.Fast.convert.into.nat &d))
      with | e l end.
    divide et impera.
    - mutatis mutandis in |- *.
      ipso &e.
    - mutatis mutandis in |- *.
      ipso &l.
  }
  lemma zero
    : forall (z : T),
        field.exponent (convert.into.bits z) = 0%nat0_fast
        -> field.significand.trailing (convert.into.bits z) = 0%nat0_fast
        -> test.zero z = true.
  {
    intros z ee et.
    simpl test.zero, classify, convert.into.representation, decode in |- *.
    leibniz &ee, &et in |- *.
    match (field.sign (convert.into.bits &z)) with | | end.
    - quod idem est.
    - quod idem est.
  }
  lemma negative
    : forall (z : T) (q : Rational),
        convert.into.rational z = Some q
        -> field.sign (convert.into.bits z) = 1%bit
        -> (q < Rational.Zero)%q \/ (q = Rational.Zero /\ test.zero z = true).
  {
    intros z q h s.
    match (magnitude.reading &z &q &h) with | sub | nor end.
    - match &sub with | ee r end.
      leibniz &s in &r.
      match (field.significand.trailing (convert.into.bits &z)) with | | a end |- et.
      + leibniz
          (value.zero 1%bit Nat.Fast.Unity (F.exponent.minimum - F.width.significand.trailing)%b)
          in &r.
        ipso (disjoin _, (conjoin &r, (&zero _ &ee &et))).
      + leibniz &r in |- *.
        ipso (disjoin (value.negativity &a Nat.Fast.Unity _), _).
    - match &nor with | p rest end.
      match &rest with | ee r end.
      leibniz &s in &r.
      leibniz &r in |- *.
      match (field.significand.trailing (convert.into.bits &z)) with | | a end.
      + ipso
          (disjoin
            (value.negativity (10 ^ F.width.significand.trailing)%nat_fast Nat.Fast.Unity _),
            _).
      + ipso
          (disjoin
            (value.negativity (&a + 10 ^ F.width.significand.trailing)%nat_fast Nat.Fast.Unity _),
            _).
  }
  lemma positive
    : forall (z : T) (q : Rational),
        convert.into.rational z = Some q
        -> field.sign (convert.into.bits z) = 0%bit
        -> (Rational.Zero < q)%q \/ (q = Rational.Zero /\ test.zero z = true).
  {
    intros z q h s.
    match (magnitude.reading &z &q &h) with | sub | nor end.
    - match &sub with | ee r end.
      leibniz &s in &r.
      match (field.significand.trailing (convert.into.bits &z)) with | | a end |- et.
      + leibniz
          (value.zero 0%bit Nat.Fast.Unity (F.exponent.minimum - F.width.significand.trailing)%b)
          in &r.
        ipso (disjoin _, (conjoin &r, (&zero _ &ee &et))).
      + leibniz &r in |- *.
        ipso (disjoin (value.positivity &a Nat.Fast.Unity _), _).
    - match &nor with | p rest end.
      match &rest with | ee r end.
      leibniz &s in &r.
      leibniz &r in |- *.
      match (field.significand.trailing (convert.into.bits &z)) with | | a end.
      + ipso
          (disjoin
            (value.positivity (10 ^ F.width.significand.trailing)%nat_fast Nat.Fast.Unity _),
            _).
      + ipso
          (disjoin
            (value.positivity (&a + 10 ^ F.width.significand.trailing)%nat_fast Nat.Fast.Unity _),
            _).
  }
  intros x y qx qy hx hy l.
  let proof fx := magnitude.reading &x &qx &hx.
  let proof fy := magnitude.reading &y &qy &hy.
  match
    (&division_specification
      (F.convert.into.nat0.fast (convert.into.bits &x))
      (10 ^ F.width.significand.trailing)%nat_fast)
    with | _ tx end.
  match
    (&division_specification
      (F.convert.into.nat0.fast (convert.into.bits &y))
      (10 ^ F.width.significand.trailing)%nat_fast)
    with | _ ty end.
  let proof tx
    : (field.significand.trailing (convert.into.bits &x)
      < Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
    := &tx.
  let proof ty
    : (field.significand.trailing (convert.into.bits &y)
      < Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
    := &ty.
  simpl compare.totalOrder in &l.
  match (field.sign (convert.into.bits &x)) with | | end |- sx;
    match (field.sign (convert.into.bits &y)) with | | end |- sy.
  - ipso (disjoin (magnitude.order _ _ _ _ _ _ &tx &fx &fy &l), _).
  - ex &l quodlibet.
  - match (&negative &x &qx &hx &sx) with | nx | zx end;
      match (&positive &y &qy &hy &sy) with | py | zy end.
    + ipso (disjoin (Rational.order.strict.transitivity _ _ _ &nx &py), _).
    + match &zy with | ey ty' end.
      leibniz &ey in |- *.
      ipso (disjoin &nx, _).
    + match &zx with | ex' tx' end.
      leibniz &ex' in |- *.
      ipso (disjoin &py, _).
    + match &zx with | ex' tx' end.
      match &zy with | ey ty' end.
      ipso (disjoin _, (conjoin &tx', &ty')).
  - ipso (disjoin (magnitude.reversal _ _ _ _ _ _ &ty &fy &fx &l), _).
Qed.

(* -0 comes before +0, which the numeric order holds equal. *)
(* IEEE754.Laws.comparison.totalOrder.zero *)
Theorem zero : compare.totalOrder zero.negative zero.positive = Comparison.Less.
Proof.
  lemma positive_order_positivity
    : forall (x : Nat.Fast), (0 < Nat0.Fast.Positive x)%nat0_fast.
  {
    intro x.
    mutatis mutandis in |- *.
    ipso (Nat0.positive.order.positivity (Nat.Fast.convert.into.nat &x)).
  }
  match
    (assembly.retraction 1%bit 0%nat0_fast 0%nat0_fast
      (&positive_order_positivity _) (&positive_order_positivity _))
    with | sn _ end.
  match
    (assembly.retraction 0%bit 0%nat0_fast 0%nat0_fast
      (&positive_order_positivity _) (&positive_order_positivity _))
    with | sp _ end.
  let proof sn : field.sign (convert.into.bits zero.negative) = 1%bit := &sn.
  let proof sp : field.sign (convert.into.bits zero.positive) = 0%bit := &sp.
  simpl compare.totalOrder in |- *.
  leibniz &sn, &sp in |- *.
  quod idem est.
Qed.

(* A NaN lies beyond the infinity of its sign, its exponent field being all
 * ones and its payload not zero.
 *)
Module nan. (* IEEE754.Laws.comparison.totalOrder.nan *)

(* IEEE754.Laws.comparison.totalOrder.nan.positive *)
Theorem positive
  : forall (x : T),
      test.nan x = true
      -> test.sign.minus x = false
      -> compare.totalOrder infinity.positive x = Comparison.Less.
Proof.
  lemma beyond
    : forall (q : Nat.Fast) (n : Nat0.Fast),
        Assert (Representation.test.bounds.payload n)
        -> ~ (Nat.Fast.compare q (F.bias :: 1)%nat_fast = Comparison.Less)
        -> Product.compare Nat0.Fast.compare Nat0.Fast.compare
            (Product.introduction (Nat0.Fast.Positive (F.bias :: 1)%nat_fast) 0%nat0_fast)
            (Product.introduction (Nat0.Fast.Positive q) n)
          = Comparison.Less.
  {
    intros q n a l.
    simpl Product.compare in |- *.
    match (Nat0.Fast.compare (Nat0.Fast.Positive (F.bias :: 1)%nat_fast) (Nat0.Fast.Positive &q))
      with | | | end |- c.
    - quod idem est.
    - match &n with | | t end.
      + ex &a quodlibet.
      + quod idem est.
    - let proof c : Nat.Fast.compare (F.bias :: 1)%nat_fast &q = Comparison.Greater := &c.
      lemma reversed : Nat.Fast.compare &q (F.bias :: 1)%nat_fast = Comparison.Less.
      {
        leibniz (Nat.Fast.comparison.antisymmetry &q (F.bias :: 1)%nat_fast), &c in |- *.
        quod idem est.
      }
      ex (&l &reversed) quodlibet.
  }
  intros x h m.
  match (reading.infinity 0%bit) with | si rest end.
  match &rest with | ei ti end.
  let proof si : field.sign (convert.into.bits infinity.positive) = 0%bit := &si.
  let proof ei
    : field.exponent (convert.into.bits infinity.positive)
      = Nat0.Fast.Positive (F.bias :: 1)%nat_fast
    := &ei.
  let proof ti
    : field.significand.trailing (convert.into.bits infinity.positive) = 0%nat0_fast
    := &ti.
  leibniz (testing.nan &x) in &h.
  match (convert.into.representation &x) with | s | s | s n a | s m' e a end |- r.
  - ex &h quodlibet.
  - ex &h quodlibet.
  - simpl test.sign.minus in &m.
    leibniz &r in &m.
    simpl in &m.
    match (reading.nan &x &s &n &a &r) with | sx rest' end.
    match &rest' with | tx rest'' end.
    match &rest'' with | q rest''' end.
    match &rest''' with | ee l end.
    match &s with | | end.
    + simpl compare.totalOrder in |- *.
      leibniz &si, &ei, &ti, &sx, &ee, &tx in |- *.
      ipso (&beyond _ _ &a &l).
    + ex &m quodlibet.
  - ex &h quodlibet.
Qed.

(* IEEE754.Laws.comparison.totalOrder.nan.negative *)
Theorem negative
  : forall (x : T),
      test.nan x = true
      -> test.sign.minus x = true
      -> compare.totalOrder x infinity.negative = Comparison.Less.
Proof.
  lemma beyond
    : forall (q : Nat.Fast) (n : Nat0.Fast),
        Assert (Representation.test.bounds.payload n)
        -> ~ (Nat.Fast.compare q (F.bias :: 1)%nat_fast = Comparison.Less)
        -> Product.compare Nat0.Fast.compare Nat0.Fast.compare
            (Product.introduction (Nat0.Fast.Positive (F.bias :: 1)%nat_fast) 0%nat0_fast)
            (Product.introduction (Nat0.Fast.Positive q) n)
          = Comparison.Less.
  {
    intros q n a l.
    simpl Product.compare in |- *.
    match (Nat0.Fast.compare (Nat0.Fast.Positive (F.bias :: 1)%nat_fast) (Nat0.Fast.Positive &q))
      with | | | end |- c.
    - quod idem est.
    - match &n with | | t end.
      + ex &a quodlibet.
      + quod idem est.
    - let proof c : Nat.Fast.compare (F.bias :: 1)%nat_fast &q = Comparison.Greater := &c.
      lemma reversed : Nat.Fast.compare &q (F.bias :: 1)%nat_fast = Comparison.Less.
      {
        leibniz (Nat.Fast.comparison.antisymmetry &q (F.bias :: 1)%nat_fast), &c in |- *.
        quod idem est.
      }
      ex (&l &reversed) quodlibet.
  }
  intros x h m.
  match (reading.infinity 1%bit) with | si rest end.
  match &rest with | ei ti end.
  let proof si : field.sign (convert.into.bits infinity.negative) = 1%bit := &si.
  let proof ei
    : field.exponent (convert.into.bits infinity.negative)
      = Nat0.Fast.Positive (F.bias :: 1)%nat_fast
    := &ei.
  let proof ti
    : field.significand.trailing (convert.into.bits infinity.negative) = 0%nat0_fast
    := &ti.
  leibniz (testing.nan &x) in &h.
  match (convert.into.representation &x) with | s | s | s n a | s m' e a end |- r.
  - ex &h quodlibet.
  - ex &h quodlibet.
  - simpl test.sign.minus in &m.
    leibniz &r in &m.
    simpl in &m.
    match (reading.nan &x &s &n &a &r) with | sx rest' end.
    match &rest' with | tx rest'' end.
    match &rest'' with | q rest''' end.
    match &rest''' with | ee l end.
    match &s with | | end.
    + ex &m quodlibet.
    + simpl compare.totalOrder in |- *.
      leibniz &si, &ei, &ti, &sx, &ee, &tx in |- *.
      ipso (&beyond _ _ &a &l).
  - ex &h quodlibet.
Qed.

End nan. (* IEEE754.Laws.comparison.totalOrder.nan *)

End totalOrder. (* IEEE754.Laws.comparison.totalOrder *)

(* The laws of IEEE 754's comparison of values. *)
Module numeric. (* IEEE754.Laws.comparison.numeric *)

(* A NaN is unordered against everything, itself included. *)
(* IEEE754.Laws.comparison.numeric.nan *)
Theorem nan
  : forall (x : T) (y : T), test.nan x = true \/ test.nan y = true -> compare.numeric x y = None.
Proof.
  intros x y h.
  simpl compare.numeric in |- *.
  match &h with | a | b end.
  - leibniz &a in |- *.
    quod idem est.
  - leibniz &b in |- *.
    match (test.nan &x) with | | end.
    + quod idem est.
    + quod idem est.
Qed.

(* On two finite numbers the comparison of values is that of their rational
 * values: -0 and +0 are equal, and every other pair is in [totalOrder].
 *)
(* IEEE754.Laws.comparison.numeric.agreement *)
Theorem agreement
  : forall (x : T) (y : T) (qx : Rational) (qy : Rational),
      convert.into.rational x = Some qx
      -> convert.into.rational y = Some qy
      -> compare.numeric x y = Some (Rational.compare qx qy).
Proof.
  lemma finite
    : forall (z : T) (q : Rational), convert.into.rational z = Some q -> test.nan z = false.
  {
    intros z q h.
    leibniz (testing.nan &z) in |- *.
    match (convert.into.representation &z) with | s | s | s n a | s m e a end |- r.
    - quod idem est.
    - quod idem est.
    - let proof k := &h.
      simpl convert.into.rational in &k.
      leibniz &r in &k.
      ex &k quodlibet.
    - quod idem est.
  }
  lemma zeroed
    : forall (z : T) (q : Rational),
        convert.into.rational z = Some q -> test.zero z = true -> q = Rational.Zero.
  {
    intros z q h t.
    simpl test.zero, classify in &t.
    match (convert.into.representation &z) with | s | s | s n a | s m e a end |- r.
    - let proof v := narrowing.rational.zero &z &s &r.
      leibniz &v in &h.
      ipso (symm (Option.some.injectivity &h)).
    - match &s with | | end; ex &t quodlibet.
    - match (Representation.test.quiet &n) with | | end; ex &t quodlibet.
    - let w := Representation.test.bounds.normal &m &e in &t.
      let proof w := &w.
      match &w with | | end; match &s with | | end; ex &t quodlibet.
  }
  intros x y qx qy hx hy.
  simpl compare.numeric in |- *.
  leibniz (&finite &x &qx &hx), (&finite &y &qy &hy) in |- *.
  simpl Bool.or in |- *.
  match (test.zero &x && test.zero &y)%bool with | | end |- zz.
  - match (test.zero &x) with | | end |- zx.
    + match (test.zero &y) with | | end |- zy.
      * leibniz (&zeroed &x &qx &hx &zx), (&zeroed &y &qy &hy &zy) in |- *.
        leibniz (Ordered.comparison.reflexivity Rational.Zero) in |- *.
        quod idem est.
      * ex &zz quodlibet.
    + ex &zz quodlibet.
  - lemma bothless
      : ~ (test.zero &x = true /\ test.zero &y = true).
    {
      simpl (~ _) in |- *.
      intro b.
      match &b with | zx zy end.
      leibniz &zx, &zy in &zz.
      ex &zz quodlibet.
    }
    match (Rational.compare &qx &qy) with | | | end |- c.
    + let proof lt := modus aequans (Ordered.comparison.strict.specification _ _), &c.
      leibniz (totalOrder.agreement &x &y &qx &qy &hx &hy &lt) in |- *.
      quod idem est.
    + let proof same := modus aequans (Ordered.comparison.equality.specification _ _), &c.
      match (compare.totalOrder &x &y) with | | | end |- d.
      * match (totalOrder.monotonicity &x &y &qx &qy &hx &hy &d) with | lt | both end.
        -- leibniz &same in &lt.
          ex (Ordered.order.strict.irreflexivity (compare := Rational.compare) _ &lt) quodlibet.
        -- ex (&bothless &both) quodlibet.
      * quod idem est.
      * lemma reversed : compare.totalOrder &y &x = Comparison.Less.
        {
          leibniz (totalOrder.antisymmetry &y &x), &d in |- *.
          quod idem est.
        }
        match (totalOrder.monotonicity &y &x &qy &qx &hy &hx &reversed) with | lt | both end.
        -- leibniz &same in &lt.
          ex (Ordered.order.strict.irreflexivity (compare := Rational.compare) _ &lt) quodlibet.
        -- match &both with | zy zx end.
          ex (&bothless (conjoin &zx, &zy)) quodlibet.
    + lemma flipped : Rational.compare &qy &qx = Comparison.Less.
      {
        leibniz (Ordered.antisymmetry &qy &qx), &c in |- *.
        quod idem est.
      }
      let proof lt := modus aequans (Ordered.comparison.strict.specification _ _), &flipped.
      let proof up := totalOrder.agreement &y &x &qy &qx &hy &hx &lt.
      leibniz (totalOrder.antisymmetry &x &y), &up in |- *.
      quod idem est.
Qed.

(* Every value but a NaN equals itself, an infinity included. *)
(* IEEE754.Laws.comparison.numeric.reflexivity *)
Theorem reflexivity
  : forall (x : T), test.nan x = false -> compare.numeric x x = Some Comparison.Equal.
Proof.
  intros x h.
  simpl compare.numeric in |- *.
  leibniz &h in |- *.
  simpl Bool.or in |- *.
  match (totalOrder.specification &x &x) with | l e end.
  match (test.zero &x) with | | end.
  - quod idem est.
  - ipso (congru Some, (modus aequans &e, (refl &x))).
Qed.

(* Swapping the two sides transposes the answer, [None] staying [None]. *)
(* IEEE754.Laws.comparison.numeric.antisymmetry *)
Theorem antisymmetry
  : forall (x : T) (y : T),
      compare.numeric x y = Option.map Comparison.transpose (compare.numeric y x).
Proof.
  intros x y.
  simpl compare.numeric in |- *.
  match (test.nan &x) with | | end; match (test.nan &y) with | | end.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - match (test.zero &x) with | | end; match (test.zero &y) with | | end.
    + quod idem est.
    + ipso (congru Some, (totalOrder.antisymmetry &x &y)).
    + ipso (congru Some, (totalOrder.antisymmetry &x &y)).
    + ipso (congru Some, (totalOrder.antisymmetry &x &y)).
Qed.

(* An infinity ends the comparison of values: +inf lies above every value but
 * itself and a NaN, -inf below.
 *)
Module infinity. (* IEEE754.Laws.comparison.numeric.infinity *)

(* IEEE754.Laws.comparison.numeric.infinity.positive *)
Theorem positive
  : forall (x : T),
      test.nan x = false
      -> x = infinity.positive \/ compare.numeric x infinity.positive = Some Comparison.Less.
Proof.
  lemma classified
    : test.nan infinity.positive = false /\ test.zero infinity.positive = false.
  {
    let proof back
      : convert.into.representation infinity.positive = Representation.Infinity 0%bit
      := conversion.representation.retraction (Representation.Infinity 0%bit).
    simpl test.nan, test.zero, classify in |- *.
    leibniz &back in |- *.
    ipso (conjoin (refl _), (refl _)).
  }
  lemma below
    : forall (p : Nat.Fast) (t : Nat0.Fast) (u : Nat0.Fast),
        Nat.Fast.compare p (F.bias :: 1)%nat_fast = Comparison.Less
        -> Product.compare Nat0.Fast.compare Nat0.Fast.compare
            (Product.introduction (Nat0.Fast.Positive p) t)
            (Product.introduction (Nat0.Fast.Positive (F.bias :: 1)%nat_fast) u)
          = Comparison.Less.
  {
    intros p t u l.
    simpl Product.compare in |- *.
    let proof c
      : Nat0.Fast.compare (Nat0.Fast.Positive &p) (Nat0.Fast.Positive (F.bias :: 1)%nat_fast)
        = Comparison.Less
      := &l.
    leibniz &c in |- *.
    quod idem est.
  }
  intros x h.
  match (reading.infinity 0%bit) with | si rest end.
  match &rest with | ei ti end.
  let proof si : field.sign (convert.into.bits infinity.positive) = 0%bit := &si.
  let proof ei
    : field.exponent (convert.into.bits infinity.positive)
      = Nat0.Fast.Positive (F.bias :: 1)%nat_fast
    := &ei.
  match &classified with | ni zi end.
  match (Bool.conjunction.annihilation (test.zero &x)) with | za zb end.
  simpl compare.numeric in |- *.
  leibniz &h, &ni in |- *.
  simpl Bool.or in |- *.
  leibniz &zi, &zb in |- *.
  leibniz (testing.nan &x) in &h.
  match (convert.into.representation &x) with | s | s | s n a | s m e a end |- r.
  - match (reading.zero &x &s &r) with | sx rest' end.
    match &rest' with | ee te end.
    simpl compare.totalOrder in |- *.
    leibniz &sx, &ee, &si, &ei in |- *.
    match &s with | | end.
    + ipso (disjoin _, (refl _)).
    + ipso (disjoin _, (refl _)).
  - let proof back := conversion.representation.section &x.
    leibniz &r in &back.
    match &s with | | end.
    + ipso (disjoin (symm &back), _).
    + match (reading.infinity 1%bit) with | sn rest' end.
      leibniz &back in &sn.
      simpl compare.totalOrder in |- *.
      leibniz &sn, &si in |- *.
      ipso (disjoin _, (refl _)).
  - ex &h quodlibet.
  - match (reading.finite &x &s &m &e &a &r) with | sx rest' end.
    simpl compare.totalOrder in |- *.
    leibniz &sx, &si, &ei in |- *.
    match &rest' with | sub | nor end.
    + match &sub with | ee rest'' end.
      leibniz &ee in |- *.
      match &s with | | end.
      * ipso (disjoin _, (refl _)).
      * ipso (disjoin _, (refl _)).
    + match &nor with | p rest'' end.
      match &rest'' with | ee rest''' end.
      match &rest''' with | pl rest'''' end.
      leibniz &ee in |- *.
      match &s with | | end.
      * ipso
          (disjoin _,
            (congru Some,
              (&below &p (field.significand.trailing (convert.into.bits &x))
                (field.significand.trailing (convert.into.bits infinity.positive)) &pl))).
      * ipso (disjoin _, (refl _)).
Qed.

(* IEEE754.Laws.comparison.numeric.infinity.negative *)
Theorem negative
  : forall (x : T),
      test.nan x = false
      -> x = infinity.negative \/ compare.numeric infinity.negative x = Some Comparison.Less.
Proof.
  lemma classified
    : test.nan infinity.negative = false /\ test.zero infinity.negative = false.
  {
    let proof back
      : convert.into.representation infinity.negative = Representation.Infinity 1%bit
      := conversion.representation.retraction (Representation.Infinity 1%bit).
    simpl test.nan, test.zero, classify in |- *.
    leibniz &back in |- *.
    ipso (conjoin (refl _), (refl _)).
  }
  lemma below
    : forall (p : Nat.Fast) (t : Nat0.Fast) (u : Nat0.Fast),
        Nat.Fast.compare p (F.bias :: 1)%nat_fast = Comparison.Less
        -> Product.compare Nat0.Fast.compare Nat0.Fast.compare
            (Product.introduction (Nat0.Fast.Positive p) t)
            (Product.introduction (Nat0.Fast.Positive (F.bias :: 1)%nat_fast) u)
          = Comparison.Less.
  {
    intros p t u l.
    simpl Product.compare in |- *.
    let proof c
      : Nat0.Fast.compare (Nat0.Fast.Positive &p) (Nat0.Fast.Positive (F.bias :: 1)%nat_fast)
        = Comparison.Less
      := &l.
    leibniz &c in |- *.
    quod idem est.
  }
  intros x h.
  match (reading.infinity 1%bit) with | si rest end.
  match &rest with | ei ti end.
  let proof si : field.sign (convert.into.bits infinity.negative) = 1%bit := &si.
  let proof ei
    : field.exponent (convert.into.bits infinity.negative)
      = Nat0.Fast.Positive (F.bias :: 1)%nat_fast
    := &ei.
  match &classified with | ni zi end.
  match (Bool.conjunction.annihilation (test.zero &x)) with | za zb end.
  simpl compare.numeric in |- *.
  leibniz &ni, &h in |- *.
  simpl Bool.or in |- *.
  leibniz &zi, &za in |- *.
  leibniz (testing.nan &x) in &h.
  match (convert.into.representation &x) with | s | s | s n a | s m e a end |- r.
  - match (reading.zero &x &s &r) with | sx rest' end.
    match &rest' with | ee te end.
    simpl compare.totalOrder in |- *.
    leibniz &si, &sx, &ei, &ee in |- *.
    match &s with | | end.
    + ipso (disjoin _, (refl _)).
    + ipso (disjoin _, (refl _)).
  - let proof back := conversion.representation.section &x.
    leibniz &r in &back.
    match &s with | | end.
    + match (reading.infinity 0%bit) with | sp rest' end.
      leibniz &back in &sp.
      simpl compare.totalOrder in |- *.
      leibniz &si, &sp in |- *.
      ipso (disjoin _, (refl _)).
    + ipso (disjoin (symm &back), _).
  - ex &h quodlibet.
  - match (reading.finite &x &s &m &e &a &r) with | sx rest' end.
    simpl compare.totalOrder in |- *.
    leibniz &si, &sx, &ei in |- *.
    match &rest' with | sub | nor end.
    + match &sub with | ee rest'' end.
      leibniz &ee in |- *.
      match &s with | | end.
      * ipso (disjoin _, (refl _)).
      * ipso (disjoin _, (refl _)).
    + match &nor with | p rest'' end.
      match &rest'' with | ee rest''' end.
      match &rest''' with | pl rest'''' end.
      leibniz &ee in |- *.
      match &s with | | end.
      * ipso (disjoin _, (refl _)).
      * ipso
          (disjoin _,
            (congru Some,
              (&below &p (field.significand.trailing (convert.into.bits &x))
                (field.significand.trailing (convert.into.bits infinity.negative)) &pl))).
Qed.

End infinity. (* IEEE754.Laws.comparison.numeric.infinity *)

End numeric. (* IEEE754.Laws.comparison.numeric *)

End comparison. (* IEEE754.Laws.comparison *)

End Laws. (* IEEE754.Laws *)
