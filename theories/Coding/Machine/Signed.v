(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Coding.Machine.Bit.
From Principia Require Import Coding.Machine.Modular.
From Principia Require Import Core.All.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Literal.Literal.
From Principia Require Import Types.Number.Binary.Bin.
From Principia Require Import Types.Number.Integer.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat.Fast.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Number.Nat0.Fast.
From Principia Require Import Types.Typeclass.Ordered.

Import Nat.Fast.Bits.

Local Unset Elimination Schemes.

(* Two numbers below [h] do not add up to twice [h] or more. *)
(* Signed.low_low_exclusion *)
Local Lemma low_low_exclusion
  : forall (a : Nat0) (b : Nat0) (s : Nat0) (h : Nat0),
      (a < h -> b < h -> a + b = (h + h) + s -> Falsum)%n0.
Proof.
  intros a b s h la lb e.
  let proof first := Nat0.addition.order.strict.monotonicity &a &b &h &lb.
  let proof second := Nat0.addition.order.strict.monotonicity &h &a &h &la.
  leibniz (Nat0.addition.commutativity &h &a) in &second.
  let proof below := Nat0.order.strict.transitivity &first &second.
  leibniz &e in &below.
  let proof wide := Nat0.addition.right.order.extensivity &s (&h + &h)%n0.
  leibniz (Nat0.addition.commutativity &s (&h + &h)%n0) in &wide.
  ex
    (Nat0.order.strict.irreflexivity _ (Closure.Reflexive.left.absorption &wide &below))
    quodlibet.
Qed.

(* A number at or above [h] and any other do not add up to less than [h]. *)
(* Signed.high_low_exclusion *)
Local Lemma high_low_exclusion
  : forall (a : Nat0) (b : Nat0) (s : Nat0) (h : Nat0),
      (h <= b -> s < h -> a + b = s -> Falsum)%n0.
Proof.
  intros a b s h hb ls e.
  let proof wide := Nat0.addition.right.order.extensivity &a &b.
  leibniz &e in &wide.
  let proof small := Closure.Reflexive.left.absorption &wide &ls.
  ex
    (Nat0.order.strict.irreflexivity _ (Closure.Reflexive.right.absorption &small &hb))
    quodlibet.
Qed.

(* A number below [h] and one below twice [h] do not add up to twice [h] and
 * [h] more.
 *)
(* Signed.low_high_exclusion *)
Local Lemma low_high_exclusion
  : forall (a : Nat0) (b : Nat0) (s : Nat0) (h : Nat0),
      (a < h -> b < h + h -> h <= s -> a + b = (h + h) + s -> Falsum)%n0.
Proof.
  intros a b s h la lb above e.
  let proof first := Nat0.addition.order.strict.monotonicity &b &a &h &la.
  leibniz
    (Nat0.addition.commutativity &b &a),
    (Nat0.addition.commutativity &b &h)
    in &first.
  let proof second := Nat0.addition.order.strict.monotonicity &h &b (&h + &h)%n0 &lb.
  let proof below := Nat0.order.strict.transitivity &first &second.
  leibniz &e, (Nat0.addition.commutativity &h (&h + &h)%n0) in &below.
  let proof wide := Nat0.addition.order.monotonicity (&h + &h)%n0 &h &s &above.
  ex
    (Nat0.order.strict.irreflexivity _ (Closure.Reflexive.left.absorption &wide &below))
    quodlibet.
Qed.

(* Two numbers at or above [h] do not add up to less than twice [h]. *)
(* Signed.high_high_exclusion *)
Local Lemma high_high_exclusion
  : forall (a : Nat0) (b : Nat0) (s : Nat0) (h : Nat0),
      (h <= a -> h <= b -> s < h + h -> a + b = s -> Falsum)%n0.
Proof.
  intros a b s h ha hb ls e.
  let proof wide := Nat0.addition.order.accumulation &h &h &a &b &ha &hb.
  leibniz &e in &wide.
  ex
    (Nat0.order.strict.irreflexivity _ (Closure.Reflexive.left.absorption &wide &ls))
    quodlibet.
Qed.

(* Stated for every [n], so that no step compares two closed numbers of the
 * size of the modulus.
 *)
(* Signed.subtraction_vanishing *)
Local Lemma subtraction_vanishing : forall (n : Integer), (n - n)%z = Integer.Zero.
Proof.
  intro n.
  simpl Integer.sub in |- *.
  ipso (Integer.addition.right.inverse &n).
Qed.

(* Twice a value is the value added to itself; [10] is two in binary digits. *)
(* Signed.bin_doubling *)
Local Lemma bin_doubling : forall (z : Bin.Signed), (10 * z = z + z)%b.
Proof.
  intro z.
  mutatis mutandis in |- *.
  let w := Bin.Signed.convert.into.integer &z in |- *.
  lemma two : Integer.Positive (Nat.append.bit Bool.false Nat.One) = (1 + 1)%z.
  {
    quod idem est.
  }
  leibniz
    &two,
    (Integer.multiplication.right.distributivity.over.addition &w 1%z 1%z),
    (Integer.multiplication.left.identity &w)
    in |- *.
  quod idem est.
Qed.

(* A number is twice its half plus its remainder by two. *)
(* Signed.halving_reconstruction *)
Local Lemma halving_reconstruction
  : forall (u : Nat0.Fast),
      (Nat0.Fast.halve u + Nat0.Fast.halve u + u %. 10%nat_fast = u)%nat0_fast.
Proof.
  intro u.
  mutatis mutandis in |- *.
  let w := Nat0.Fast.convert.into.nat0 &u in |- *.
  match (Nat0.division.specification &w (Nat.append.bit Bool.false Nat.One)) with
  | sum _ end.
  lemma twice
    : forall (n : Nat0), (n * Nat0.Positive (Nat.append.bit Bool.false Nat.One) = n + n)%n0.
  {
    intro n.
    ipso (Nat0.multiplication.right.doubling &n).
  }
  leibniz (&twice (&w /. Nat.append.bit Bool.false Nat.One)%n0) in &sum.
  ipso &sum.
Qed.

(* Signed.halving_rearrangement *)
Local Lemma halving_rearrangement
  : forall (q : Nat0) (r : Nat0) (h : Nat0),
      (((q + q) + r) + (((h + h) + (h + h)) + 0)
        = (((q + h) + (q + h)) + r) + (h + h))%n0.
Proof.
  intros q r h.
  lemma paired : ((&q + &h) + (&q + &h) = (&q + &q) + (&h + &h))%n0.
  {
    leibniz
      (Nat0.addition.associativity &q &h (&q + &h)%n0),
      (Nat0.addition.left.commutativity &h &q &h),
      <- (Nat0.addition.associativity &q &q (&h + &h)%n0)
      in |- *.
    quod idem est.
  }
  leibniz
    (Nat0.addition.right.identity ((&h + &h) + (&h + &h))%n0),
    &paired,
    (Nat0.addition.associativity (&q + &q)%n0 (&h + &h)%n0 &r),
    (Nat0.addition.commutativity (&h + &h)%n0 &r),
    <- (Nat0.addition.associativity (&q + &q)%n0 &r (&h + &h)%n0),
    (Nat0.addition.associativity ((&q + &q) + &r)%n0 (&h + &h)%n0 (&h + &h)%n0)
    in |- *.
  quod idem est.
Qed.

(* The half of a number below [d] is not [d] or more. *)
(* Signed.kept_low_exclusion *)
Local Lemma kept_low_exclusion
  : forall (u : Nat0.Fast) (v : Nat0.Fast) (d : Nat.Fast),
      v = (Nat0.Fast.halve u + Bit.convert.into.nat0.fast 0%bit * Nat0.Fast.Positive d)%nat0_fast ->
      (u < Nat0.Fast.Positive d)%nat0_fast ->
      (Nat0.Fast.Positive d <= v)%nat0_fast ->
      Falsum.
Proof.
  intros u v d e small big.
  lemma shape : &v = Nat0.Fast.halve &u.
  {
    match (Nat0.Fast.addition.identity (Nat0.Fast.halve &u)) with | _ right end.
    leibniz &e in |- *.
    ipso &right.
  }
  mutatis mutandis in &shape, &small, &big.
  let proof bound
    : (Nat0.halve (Nat0.Fast.convert.into.nat0 &u) <= Nat0.Fast.convert.into.nat0 &u)%n0
    := Nat0.division.quotient.boundedness
         (Nat0.Fast.convert.into.nat0 &u) (Nat.append.bit Bool.false Nat.One).
  leibniz <- &shape in &bound.
  let proof below := Closure.Reflexive.left.absorption &bound &small.
  ex
    (Nat0.order.strict.irreflexivity _ (Closure.Reflexive.right.absorption &below &big))
    quodlibet.
Qed.

(* The half of a number with [d] added is not below [d]. *)
(* Signed.kept_high_exclusion *)
Local Lemma kept_high_exclusion
  : forall (u : Nat0.Fast) (v : Nat0.Fast) (d : Nat.Fast),
      v = (Nat0.Fast.halve u + Bit.convert.into.nat0.fast 1%bit * Nat0.Fast.Positive d)%nat0_fast ->
      (v < Nat0.Fast.Positive d)%nat0_fast ->
      Falsum.
Proof.
  intros u v d e small.
  lemma shape : &v = (Nat0.Fast.halve &u + Nat0.Fast.Positive &d)%nat0_fast.
  {
    ipso &e.
  }
  mutatis mutandis in &shape, &small.
  let proof wide
    := Nat0.addition.right.order.extensivity
         (Nat0.halve (Nat0.Fast.convert.into.nat0 &u))
         (Nat0.Positive (Nat.Fast.convert.into.nat &d)).
  leibniz <- &shape in &wide.
  ex
    (Nat0.order.strict.irreflexivity _ (Closure.Reflexive.left.absorption &wide &small))
    quodlibet.
Qed.

(* Signed.remainder_difference *)
Local Lemma remainder_difference
  : forall (r : Nat0.Fast),
      Bin.Signed.convert.from.nat0.fast r = Bin.Signed.sub.nat0.fast r 0%nat0_fast.
Proof.
  intro r.
  match &r with | Zero | Positive p end; quod idem est.
Qed.

(* What a signed fixed-width integer in two's complement is made from: its
 * bits, how they are read as a number and written from one, their highest
 * bit, their shifts, the constants of the width, and the laws of these. Each
 * [Parameter] is a field that every width fills, not an axiom.
 *)
Module Type Width. (* Signed.Width *)

(* Signed.Width.Bits *)
Parameter Inline Bits : Type.

(* The number of values. *)
(* Signed.Width.modulus *)
Parameter Inline modulus : Nat.Fast.

(* Half the number of values: the values run from its negative to one below
 * it.
 *)
(* Signed.Width.half *)
Parameter Inline half : Nat.Fast.

(* The number of values and a half more. *)
(* Signed.Width.beyond *)
Parameter Inline beyond : Nat.Fast.

Module half. (* Signed.Width.half *)

(* Signed.Width.half.exceedance *)
Parameter exceedance : (1 < Nat0.Fast.Positive half)%nat0_fast.

End half. (* Signed.Width.half *)

Module modulus. (* Signed.Width.modulus *)

(* Signed.Width.modulus.specification *)
Parameter specification : modulus = (half + half)%nat_fast.

End modulus. (* Signed.Width.modulus *)

Module beyond. (* Signed.Width.beyond *)

(* Signed.Width.beyond.specification *)
Parameter specification : beyond = (modulus + half)%nat_fast.

End beyond. (* Signed.Width.beyond *)

Module bit. (* Signed.Width.bit *)

(* Signed.Width.bit.highest *)
Parameter Inline highest : Bits -> Bit.

End bit. (* Signed.Width.bit *)

Module convert. (* Signed.Width.convert *)

Module into. (* Signed.Width.convert.into *)

Module nat0. (* Signed.Width.convert.into.nat0 *)

(* Signed.Width.convert.into.nat0.fast *)
Parameter Inline fast : Bits -> Nat0.Fast.

End nat0. (* Signed.Width.convert.into.nat0 *)

End into. (* Signed.Width.convert.into *)

Module from. (* Signed.Width.convert.from *)

Module nat0. (* Signed.Width.convert.from.nat0 *)

(* Signed.Width.convert.from.nat0.fast *)
Parameter Inline fast : Nat0.Fast -> Bits.

End nat0. (* Signed.Width.convert.from.nat0 *)

End from. (* Signed.Width.convert.from *)

End convert. (* Signed.Width.convert *)

Module shift. (* Signed.Width.shift *)

(* Signed.Width.shift.left *)
Parameter Inline left : Bits -> Nat0.Fast -> Bits.

(* To the right, a copy of the highest bit at each place the bits leave. *)
(* Signed.Width.shift.right *)
Parameter Inline right : Bits -> Nat0.Fast -> Bits.

End shift. (* Signed.Width.shift *)

Module conversion. (* Signed.Width.conversion *)

(* Signed.Width.conversion.boundedness *)
Parameter boundedness
  : forall (x : Bits), (convert.into.nat0.fast x < Nat0.Fast.Positive modulus)%nat0_fast.

(* Signed.Width.conversion.reduction *)
Parameter reduction
  : forall (n : Nat0.Fast),
      convert.into.nat0.fast (convert.from.nat0.fast n) = (n %. modulus)%nat0_fast.

(* Signed.Width.conversion.section *)
Parameter section
  : forall (x : Bits), convert.from.nat0.fast (convert.into.nat0.fast x) = x.

Module highest. (* Signed.Width.conversion.highest *)

(* Signed.Width.conversion.highest.clear *)
Parameter clear
  : forall (x : Bits),
      bit.highest x = Bit.Zero ->
      (convert.into.nat0.fast x < Nat0.Fast.Positive half)%nat0_fast.

(* Signed.Width.conversion.highest.set *)
Parameter set
  : forall (x : Bits),
      bit.highest x = Bit.One ->
      (Nat0.Fast.Positive half <= convert.into.nat0.fast x)%nat0_fast.

End highest. (* Signed.Width.conversion.highest *)

Module shifting. (* Signed.Width.conversion.shifting *)

Module right. (* Signed.Width.conversion.shifting.right *)

(* Signed.Width.conversion.shifting.right.halving *)
Parameter halving
  : forall (x : Bits),
      (convert.into.nat0.fast (shift.right x 1)
        = Nat0.Fast.halve (convert.into.nat0.fast x)
          + Bit.convert.into.nat0.fast (bit.highest x) * Nat0.Fast.Positive half)%nat0_fast.

End right. (* Signed.Width.conversion.shifting.right *)

End shifting. (* Signed.Width.conversion.shifting *)

End conversion. (* Signed.Width.conversion *)

End Width. (* Signed.Width *)

(* The signed integer of a width in two's complement: its type, its
 * operations through the number its bits are read as, and their laws, for
 * every width.
 *)
Module Theory (W : Width). (* Signed.Theory *)

(* Signed.Theory.T *)
Inductive T : Type :=
  | introduction : W.Bits -> T.

(* The number of values, the arithmetic wrapping modulo it. *)
(* Signed.Theory.modulus *)
(* [Nat.Fast] *)
Definition modulus := W.modulus.

(* Half the number of values. *)
(* Signed.Theory.half *)
(* [Nat.Fast] *)
Definition half := W.half.

(* The number of values and a half more. *)
(* Signed.Theory.beyond *)
(* [Nat.Fast] *)
Definition beyond := W.beyond.

Module reinterpret. (* Signed.Theory.reinterpret *)

(* The bits read as a number in base two, the most significant first, from 0
 * to one below the modulus. The arithmetic is proved through this value, and
 * [convert.into.bin.signed] takes the signed value from it.
 *)
(* Signed.Theory.reinterpret.unsigned *)
(* [T -> Nat0.Fast] *)
Definition unsigned := fun (x : T) .
  match x with
  | Theory.introduction a => W.convert.into.nat0.fast a
  end.

End reinterpret. (* Signed.Theory.reinterpret *)

Module bit. (* Signed.Theory.bit *)

(* The top bit, [1] for a negative value. *)
(* Signed.Theory.bit.sign *)
(* [T -> Bit] *)
Definition sign := fun (x : T) .
  match x with
  | Theory.introduction a => W.bit.highest a
  end.

End bit. (* Signed.Theory.bit *)

(* Signed.Theory.Zero *)
(* [T] *)
Definition Zero := Theory.introduction (W.convert.from.nat0.fast 0%nat0_fast).

(* Signed.Theory.One *)
(* [T] *)
Definition One := Theory.introduction (W.convert.from.nat0.fast 1%nat0_fast).

(* The least value, the negative of [half]: the top bit alone. *)
(* Signed.Theory.Min *)
(* [T] *)
Definition Min := Theory.introduction (W.convert.from.nat0.fast (Nat0.Fast.Positive half)).

(* The greatest value, one below [half]: every bit but the top one. *)
(* Signed.Theory.Max *)
(* [T] *)
Definition Max :=
  Theory.introduction
    (W.convert.from.nat0.fast
      (Nat0.Fast.sub.saturating (Nat0.Fast.Positive half) 1%nat0_fast)).

Module shift. (* Signed.Theory.shift *)

(* Signed.Theory.shift.left *)
(* [T -> Nat0.Fast -> T] *)
Definition left := fun (x : T) (k : Nat0.Fast) .
  match x with
  | Theory.introduction a => Theory.introduction (W.shift.left a k)
  end.

(* [k] places toward the least significant end, the sign bit copied in at the
 * other.
 *)
(* Signed.Theory.shift.right *)
(* [T -> Nat0.Fast -> T] *)
Definition right := fun (x : T) (k : Nat0.Fast) .
  match x with
  | Theory.introduction a => Theory.introduction (W.shift.right a k)
  end.

End shift. (* Signed.Theory.shift *)

Module append. (* Signed.Theory.append *)

(* [x] with [b] written after its lowest bit, the highest bit dropped; [10]
 * is two in binary digits.
 *)
(* Signed.Theory.append.bit *)
(* [Bit -> T -> T] *)
Definition bit := fun (b : Bit) (x : T) .
  match x with
  | Theory.introduction a =>
      Theory.introduction
        (W.convert.from.nat0.fast
          (10 * W.convert.into.nat0.fast a + Bit.convert.into.nat0.fast b)%nat0_fast)
  end.

End append. (* Signed.Theory.append *)

Module add. (* Signed.Theory.add *)

Module with'. (* Signed.Theory.add.with' *)

(* The carry out and the sum of [carried + x + y] read without a sign: the
 * carry is set when the sum of the numbers is not below the modulus.
 *)
(* Signed.Theory.add.with'.carry *)
(* [Bit -> T -> T -> Product Bit T] *)
Definition carry := fun (carried : Bit) (x : T) (y : T) .
  match x, y with
  | Theory.introduction a, Theory.introduction b =>
      let sum :=
        (Bit.convert.into.nat0.fast carried
          + W.convert.into.nat0.fast a + W.convert.into.nat0.fast b)%nat0_fast in
      (match Nat0.Fast.compare sum (Nat0.Fast.Positive modulus) with
        | Comparison.Less    => 0%bit
        | Comparison.Equal   => 1%bit
        | Comparison.Greater => 1%bit
        end,
        Theory.introduction (W.convert.from.nat0.fast sum))%prod
  end.

(* The overflow flag and the sum of [x + y]: the flag is set when [x] and [y]
 * have the same sign and the sum the other, the true sum lying outside the
 * range.
 *)
(* Signed.Theory.add.with'.overflow *)
(* [T -> T -> Product Bit T] *)
Definition overflow := fun (x : T) (y : T) .
  let flag :=
    Bit.and
      (Bit.flip (Bit.xor (bit.sign x) (bit.sign y)))
      (Bit.xor (bit.sign (pi_2 (add.with'.carry 0 x y))%prod) (bit.sign x)) in
  (flag, pi_2 (add.with'.carry 0 x y))%prod.

End with'. (* Signed.Theory.add.with' *)

End add. (* Signed.Theory.add *)

(* Signed.Theory.add *)
(* [T -> T -> T] *)
Definition add := fun (x : T) (y : T) .
  match x, y with
  | Theory.introduction a, Theory.introduction b =>
      Theory.introduction
        (W.convert.from.nat0.fast
          (W.convert.into.nat0.fast a + W.convert.into.nat0.fast b)%nat0_fast)
  end.

Module sub. (* Signed.Theory.sub *)

Module with'. (* Signed.Theory.sub.with' *)

(* The borrow out and the difference of [x - y - borrowed] read without a
 * sign: the borrow is set when the number of [x] is below what is taken from
 * it, and the modulus is lent to [x] before the subtraction.
 *)
(* Signed.Theory.sub.with'.borrow *)
(* [Bit -> T -> T -> Product Bit T] *)
Definition borrow := fun (borrowed : Bit) (x : T) (y : T) .
  match x, y with
  | Theory.introduction a, Theory.introduction b =>
      let taken :=
        (Bit.convert.into.nat0.fast borrowed + W.convert.into.nat0.fast b)%nat0_fast in
      (match Nat0.Fast.compare (W.convert.into.nat0.fast a) taken with
        | Comparison.Less    => 1%bit
        | Comparison.Equal   => 0%bit
        | Comparison.Greater => 0%bit
        end,
        Theory.introduction
          (W.convert.from.nat0.fast
            (Nat0.Fast.sub.saturating
              (W.convert.into.nat0.fast a + Nat0.Fast.Positive modulus)%nat0_fast taken)))%prod
  end.

(* The overflow flag and the difference of [x - y]: the flag is set when [x]
 * and [y] have different signs and the difference has the sign of [y], the
 * true difference lying outside the range.
 *)
(* Signed.Theory.sub.with'.overflow *)
(* [T -> T -> Product Bit T] *)
Definition overflow := fun (x : T) (y : T) .
  let flag :=
    Bit.and
      (Bit.xor (bit.sign x) (bit.sign y))
      (Bit.xor (bit.sign (pi_2 (sub.with'.borrow 0 x y))%prod) (bit.sign x)) in
  (flag, pi_2 (sub.with'.borrow 0 x y))%prod.

End with'. (* Signed.Theory.sub.with' *)

End sub. (* Signed.Theory.sub *)

(* Signed.Theory.sub *)
(* [T -> T -> T] *)
Definition sub := fun (x : T) (y : T) .
  match x, y with
  | Theory.introduction a, Theory.introduction b =>
      Theory.introduction
        (W.convert.from.nat0.fast
          (Nat0.Fast.sub.saturating
            (W.convert.into.nat0.fast a + Nat0.Fast.Positive modulus)%nat0_fast
            (W.convert.into.nat0.fast b)))
  end.

(* The two's complement: [x] taken from [Zero], wrapping. *)
(* Signed.Theory.negate *)
(* [T -> T] *)
Definition negate := fun (x : T) . sub Zero x.

(* Signed.Theory.mul *)
(* [T -> T -> T] *)
Definition mul := fun (x : T) (y : T) .
  match x, y with
  | Theory.introduction a, Theory.introduction b =>
      Theory.introduction
        (W.convert.from.nat0.fast
          (W.convert.into.nat0.fast a * W.convert.into.nat0.fast b)%nat0_fast)
  end.

Module convert. (* Signed.Theory.convert *)

Module into. (* Signed.Theory.convert.into *)

(* Signed.Theory.convert.into.bits *)
(* [T -> W.Bits] *)
Definition bits := fun (x : T) .
  match x with
  | Theory.introduction a => a
  end.

Module bin. (* Signed.Theory.convert.into.bin *)

(* The value in two's complement: the unsigned value, less the modulus when
 * the sign bit is set.
 *)
(* Signed.Theory.convert.into.bin.signed *)
(* [T -> Bin.Signed] *)
Definition signed := fun (x : T) .
  Bin.Signed.sub.nat0.fast
    (reinterpret.unsigned x)
    (Nat0.Fast.Positive modulus * Bit.convert.into.nat0.fast (bit.sign x))%nat0_fast.

End bin. (* Signed.Theory.convert.into.bin *)

(* [x] as a literal, in decimal; zero prints as [0], not [-0]. *)
(* Signed.Theory.convert.into.numeral *)
(* [T -> Literal.Signed] *)
Definition numeral := fun (x : T) .
  match convert.into.bin.signed x with
  | Bin.Signed.Negative p =>
      Literal.Signed.DEC
        (Literal.DEC.Signed.Negative (Nat0.Fast.convert.into.dec (Nat0.Fast.Positive p)))
  | Bin.Signed.Zero =>
      Literal.Signed.DEC
        (Literal.DEC.Signed.Positive
          (Literal.DEC.Unsigned.Zero Literal.DEC.Unsigned.End))
  | Bin.Signed.Positive p =>
      Literal.Signed.DEC
        (Literal.DEC.Signed.Positive (Nat0.Fast.convert.into.dec (Nat0.Fast.Positive p)))
  end.

End into. (* Signed.Theory.convert.into *)

Module from. (* Signed.Theory.convert.from *)

(* Signed.Theory.convert.from.bits *)
(* [W.Bits -> T] *)
Definition bits := fun (a : W.Bits) . Theory.introduction a.

Module nat. (* Signed.Theory.convert.from.nat *)

(* [p] modulo the modulus, read back in two's complement. *)
(* Signed.Theory.convert.from.nat.fast *)
(* [Nat.Fast -> T] *)
Definition fast := fun (p : Nat.Fast) .
  Theory.introduction (W.convert.from.nat0.fast (Nat0.Fast.Positive p)).

End nat. (* Signed.Theory.convert.from.nat *)

Module nat0. (* Signed.Theory.convert.from.nat0 *)

(* [n] modulo the modulus. The case analysis comes first, so that the
 * conversion of a number that is a variable does not unfold into its bits.
 *)
(* Signed.Theory.convert.from.nat0.fast *)
(* [Nat0.Fast -> T] *)
Definition fast := fun (n : Nat0.Fast) .
  match n with
  | Nat0.Fast.Zero       => Zero
  | Nat0.Fast.Positive p => convert.from.nat.fast p
  end.

End nat0. (* Signed.Theory.convert.from.nat0 *)

Module bin. (* Signed.Theory.convert.from.bin *)

(* [z] modulo the modulus into the range: its positive part less its negative
 * part, wrapping.
 *)
(* Signed.Theory.convert.from.bin.signed *)
(* [Bin.Signed -> T] *)
Definition signed := fun (z : Bin.Signed) .
  add
    (convert.from.nat0.fast (Bin.Signed.ramp z))
    (negate (convert.from.nat0.fast (Bin.Signed.ramp (Bin.Signed.negate z)))).

End bin. (* Signed.Theory.convert.from.bin *)

(* A literal within the range, in decimal or hexadecimal, read in binary; any
 * wider is refused.
 *)
(* Signed.Theory.convert.from.numeral *)
(* [Literal.Signed -> Option T] *)
Definition numeral := fun (s : Literal.Signed) .
  let positive := fun (v : Nat0.Fast) .
    match Nat0.Fast.compare v (Nat0.Fast.Positive half) with
    | Comparison.Less    => Some (convert.from.nat0.fast v)
    | Comparison.Equal   => None
    | Comparison.Greater => None
    end in
  let negative := fun (v : Nat0.Fast) .
    match Nat0.Fast.compare v (Nat0.Fast.Positive half) with
    | Comparison.Less    => Some (negate (convert.from.nat0.fast v))
    | Comparison.Equal   => Some (negate (convert.from.nat0.fast v))
    | Comparison.Greater => None
    end in
  match s with
  | Literal.Signed.DEC (Literal.DEC.Signed.Positive d) =>
      positive (Nat0.Fast.convert.from.dec 0%nat0_fast d)
  | Literal.Signed.DEC (Literal.DEC.Signed.Negative d) =>
      negative (Nat0.Fast.convert.from.dec 0%nat0_fast d)
  | Literal.Signed.HEX (Literal.HEX.Signed.Positive h) =>
      positive (Nat0.Fast.convert.from.hex 0%nat0_fast h)
  | Literal.Signed.HEX (Literal.HEX.Signed.Negative h) =>
      negative (Nat0.Fast.convert.from.hex 0%nat0_fast h)
  end.

End from. (* Signed.Theory.convert.from *)

End convert. (* Signed.Theory.convert *)

(* From here to the end of the module a [T] stands where a [Bin.Signed] is
 * expected, read as its value; the conversion is printed.
 *)
Local Coercion convert.into.bin.signed : T >-> Bin.Signed.
Add Printing Coercion convert.into.bin.signed.

Module mul. (* Signed.Theory.mul *)

Module with'. (* Signed.Theory.mul.with' *)

(* The flag and the wrapped product: the flag is set when the product of the
 * signed values lies outside the range, below [Min] or above [Max].
 *)
(* Signed.Theory.mul.with'.overflow *)
(* [T -> T -> Product Bit T] *)
Definition overflow := fun (x : T) (y : T) .
  (match Bin.Signed.compare (convert.into.bin.signed x * convert.into.bin.signed y)%b (convert.into.bin.signed Min) with
    | Comparison.Less    => 1%bit
    | Comparison.Equal   => 0%bit
    | Comparison.Greater =>
      match Bin.Signed.compare (convert.into.bin.signed x * convert.into.bin.signed y)%b (convert.into.bin.signed Max) with
      | Comparison.Less    => 0%bit
      | Comparison.Equal   => 0%bit
      | Comparison.Greater => 1%bit
      end
    end,
    mul x y)%prod.

End with'. (* Signed.Theory.mul.with' *)

End mul. (* Signed.Theory.mul *)

(* The quotient through [Bin.Signed], toward zero, [None] when [y] is zero.
 * [Bin.Signed.divide] takes a positive divisor, so the divisor's sign is
 * matched here; [Min] over -1 wraps to itself.
 *)
(* Signed.Theory.divide *)
(* [T -> T -> Option T] *)
Definition divide := fun (x : T) (y : T) .
  match convert.into.bin.signed y with
  | Bin.Signed.Negative d => Some (convert.from.bin.signed (Bin.Signed.negate (x /. d)%b))
  | Bin.Signed.Zero       => None
  | Bin.Signed.Positive d => Some (convert.from.bin.signed (x /. d)%b)
  end.

(* The remainder of [divide] through [Bin.Signed], with the sign of [x], [None]
 * when [y] is zero; it is always below [y] in size, so it fits.
 *)
(* Signed.Theory.modulo *)
(* [T -> T -> Option T] *)
Definition modulo := fun (x : T) (y : T) .
  match convert.into.bin.signed y with
  | Bin.Signed.Negative d => Some (convert.from.bin.signed (x %. d)%b)
  | Bin.Signed.Zero       => None
  | Bin.Signed.Positive d => Some (convert.from.bin.signed (x %. d)%b)
  end.

(* Signed.Theory.LessThan *)
(* [T -> T -> Prop] *)
Definition LessThan := fun (x : T) (y : T) .
  (convert.into.bin.signed x < convert.into.bin.signed y)%b.

(* Signed.Theory.LessThanOrEqualTo *)
(* [T -> T -> Prop] *)
Definition LessThanOrEqualTo := Closure.Reflexive LessThan.

(* Signed.Theory.compare *)
(* [T -> T -> Comparison] *)
Definition compare := fun (x : T) (y : T) .
  Bin.Signed.compare (convert.into.bin.signed x) (convert.into.bin.signed y).

Local Notation "x + y" := (add x y) (only parsing)
  : principia_signed_scope.
Local Notation "x - y" := (sub x y) (only parsing)
  : principia_signed_scope.
Local Notation "x * y" := (mul x y) (only parsing)
  : principia_signed_scope.
Local Notation "- x" := (negate x)
  (at level 35, right associativity, only parsing)
  : principia_signed_scope.
Local Notation "x /. y" := (divide x y) (only parsing)
  : principia_signed_scope.
Local Notation "x %. y" := (modulo x y) (only parsing)
  : principia_signed_scope.
Local Notation "x < y" := (LessThan x y) (only parsing)
  : principia_signed_scope.
Local Notation "x <= y" := (LessThanOrEqualTo x y) (only parsing)
  : principia_signed_scope.
#[local] Bind Scope principia_signed_scope with T.
Local Open Scope principia_signed_scope.

(* [half] is below the modulus, twice [half]. *)
(* Signed.Theory.half_boundedness *)
Local Lemma half_boundedness
  : (Nat0.Fast.Positive half < Nat0.Fast.Positive modulus)%nat0_fast.
Proof.
  simpl Nat0.Fast.LessThan in |- *.
  exists half.
  ipso (symm (congru Nat0.Fast.Positive, W.modulus.specification)).
Qed.

(* Signed.Theory.half_doubling *)
Local Lemma half_doubling
  : (Nat0.Fast.Positive half + Nat0.Fast.Positive half = Nat0.Fast.Positive modulus)%nat0_fast.
Proof.
  ipso (symm (congru Nat0.Fast.Positive, W.modulus.specification)).
Qed.

(* The modulus, taken once or not at all, leaves no remainder by itself. *)
(* Signed.Theory.modulus_vanishing *)
Local Lemma modulus_vanishing
  : forall (c : Bit),
      ((Nat0.Fast.Positive modulus * Bit.convert.into.nat0.fast c) %. modulus = 0)%nat0_fast.
Proof.
  intro c.
  match &c with | Zero | One end.
  - ipso
      (Modular.remainder.identity 0%nat0_fast modulus (Modular.divisor.positivity modulus)).
  - match (Nat0.Fast.multiplication.identity (Nat0.Fast.Positive modulus)) with | _ right end.
    lemma shape
      : (Nat0.Fast.Positive modulus * Bit.convert.into.nat0.fast 1%bit)%nat0_fast
        = Nat0.Fast.Positive modulus.
    {
      ipso &right.
    }
    leibniz &shape in |- *.
    mutatis mutandis in |- *.
    let u := Nat.Fast.convert.into.nat modulus in |- *.
    lemma sum : ((Nat0.Positive Nat.One * Nat0.Positive &u) + Nat0.Zero = Nat0.Positive &u)%n0.
    {
      leibniz
        (Nat0.multiplication.left.identity (Nat0.Positive &u)),
        (Nat0.addition.right.identity (Nat0.Positive &u))
        in |- *.
      quod idem est.
    }
    match
      (Nat0.division.uniqueness _ _ _ _ (conjoin &sum, (Nat0.positive.order.positivity &u)))
      with | _ rest end.
    ipso &rest.
Qed.

(* The modulus taken once is the modulus. *)
(* Signed.Theory.modulus_unit *)
Local Lemma modulus_unit
  : (Nat0.Fast.Positive modulus * Bit.convert.into.nat0.fast 1%bit)%nat0_fast
    = Nat0.Fast.Positive modulus.
Proof.
  match (Nat0.Fast.multiplication.identity (Nat0.Fast.Positive modulus)) with | _ right end.
  ipso &right.
Qed.

(* Signed.Theory.modulus_remainder *)
Local Lemma modulus_remainder : (Nat0.Fast.Positive modulus %. modulus = 0)%nat0_fast.
Proof.
  let proof vanished := modulus_vanishing 1%bit.
  leibniz modulus_unit in &vanished.
  ipso &vanished.
Qed.

Module reinterpretation. (* Signed.Theory.reinterpretation *)

(* Signed.Theory.reinterpretation.boundedness *)
Theorem boundedness : forall (x : T), (reinterpret.unsigned x < modulus)%nat0_fast.
Proof.
  intros x.
  match &x with | introduction a end.
  ipso (W.conversion.boundedness &a).
Qed.

(* Signed.Theory.reinterpretation.reduction *)
Theorem reduction
  : forall (n : Nat0.Fast),
      reinterpret.unsigned (convert.from.nat0.fast n) = (n %. modulus)%nat0_fast.
Proof.
  intros n.
  match &n with | Zero | Positive p end.
  - ipso (W.conversion.reduction 0%nat0_fast).
  - ipso (W.conversion.reduction (Nat0.Fast.Positive &p)).
Qed.

(* Signed.Theory.reinterpretation.zero *)
Theorem zero : reinterpret.unsigned Zero = 0%nat0_fast.
Proof.
  let proof read := reinterpretation.reduction 0%nat0_fast.
  leibniz
    (Modular.remainder.identity 0%nat0_fast modulus (Modular.divisor.positivity modulus))
    in &read.
  ipso &read.
Qed.

(* Signed.Theory.reinterpretation.one *)
Theorem one : reinterpret.unsigned One = 1%nat0_fast.
Proof.
  let proof read := reinterpretation.reduction 1%nat0_fast.
  leibniz
    (Modular.remainder.identity 1%nat0_fast modulus
      (Nat0.Fast.order.strict.transitivity W.half.exceedance half_boundedness))
    in &read.
  ipso &read.
Qed.

(* Signed.Theory.reinterpretation.injectivity *)
Theorem injectivity
  : forall {x : T} {y : T}, reinterpret.unsigned x = reinterpret.unsigned y -> x = y.
Proof.
  intros x y e.
  match &x with | introduction a end.
  match &y with | introduction b end.
  lemma same
    : W.convert.from.nat0.fast (W.convert.into.nat0.fast &a)
      = W.convert.from.nat0.fast (W.convert.into.nat0.fast &b).
  {
    ipso (congru W.convert.from.nat0.fast, &e).
  }
  leibniz (W.conversion.section &a), (W.conversion.section &b) in &same.
  leibniz &same in |- *.
  quod idem est.
Qed.

(* The sum of the numbers is below twice the modulus, so it is its remainder,
 * plus the modulus where the carry is set.
 *)
(* Signed.Theory.reinterpretation.carry *)
Theorem carry
  : forall (carry : Bit) (x : T) (y : T),
      (Bit.convert.into.nat0.fast carry + reinterpret.unsigned x + reinterpret.unsigned y
        = modulus * Bit.convert.into.nat0.fast (pi_1 (add.with'.carry carry x y))%prod
          + reinterpret.unsigned (pi_2 (add.with'.carry carry x y))%prod)%nat0_fast.
Proof.
  intros carry x y.
  match &x with | introduction a end.
  match &y with | introduction b end.
  let u := W.convert.into.nat0.fast &a.
  let v := W.convert.into.nat0.fast &b.
  lemma below
    : (Bit.convert.into.nat0.fast &carry + &u + &v
        < Nat0.Fast.Positive modulus + Nat0.Fast.Positive modulus)%nat0_fast.
  {
    lemma unary
      : forall (c : Nat0) (m : Nat0) (n : Nat0) (k : Nat0),
          (c + m <= k)%n0 -> (n < k)%n0 -> (c + m + n < k + k)%n0.
    {
      intros c m n k le less.
      let proof first := Nat0.addition.order.strict.monotonicity (&c + &m)%n0 &n &k &less.
      let proof second := Nat0.addition.order.monotonicity &k (&c + &m)%n0 &k &le.
      leibniz (Nat0.addition.commutativity &k (&c + &m)%n0) in &second.
      ipso (Closure.Reflexive.right.absorption &first &second).
    }
    let proof left := W.conversion.boundedness &a.
    let proof right := W.conversion.boundedness &b.
    lemma least
      : (Bit.convert.into.nat0.fast &carry + &u <= Nat0.Fast.Positive modulus)%nat0_fast.
    {
      match &carry with | Zero | One end.
      - ipso (disjoin _, &left).
      - lemma facto
          : (1 + W.convert.into.nat0.fast &a <= Nat0.Fast.Positive modulus)%nat0_fast.
        {
          mutatis mutandis in &left |- *.
          let proof next := Nat0.order.succession _ _ &left.
          leibniz
            (Nat0.addition.commutativity
              (Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &a))
              (Nat0.Positive Nat.One))
            in &next.
          ipso &next.
        }
        ipso facto.
    }
    mutatis mutandis in &least, &right |- *.
    ipso (&unary _ _ _ _ &least &right).
  }
  let proof wrapped
    := Modular.sum.wrapping
         (Bit.convert.into.nat0.fast &carry + &u + &v)%nat0_fast modulus &below.
  leibniz
    (Nat0.Fast.multiplication.commutativity
      (Nat0.Fast.Positive modulus)
      (Bit.convert.into.nat0.fast
        (pi_1
          (add.with'.carry &carry (Theory.introduction &a) (Theory.introduction &b)))%prod))
    in |- *.
  lemma read
    : forall (n : Nat0.Fast),
        W.convert.into.nat0.fast (W.convert.from.nat0.fast n) = (n %. modulus)%nat0_fast.
  {
    intro n.
    ipso (W.conversion.reduction &n).
  }
  leibniz <- (&read (Bit.convert.into.nat0.fast &carry + &u + &v)%nat0_fast) in &wrapped.
  ipso &wrapped.
Qed.

(* Signed.Theory.reinterpretation.borrow *)
Theorem borrow
  : forall (borrow : Bit) (x : T) (y : T),
      (reinterpret.unsigned x
        + modulus * Bit.convert.into.nat0.fast (pi_1 (sub.with'.borrow borrow x y))%prod
        = reinterpret.unsigned y + Bit.convert.into.nat0.fast borrow
          + reinterpret.unsigned (pi_2 (sub.with'.borrow borrow x y))%prod)%nat0_fast.
Proof.
  intros borrow x y.
  match &x with | introduction a end.
  match &y with | introduction b end.
  let u := W.convert.into.nat0.fast &a.
  let v := W.convert.into.nat0.fast &b.
  let proof left := W.conversion.boundedness &a.
  let proof right := W.conversion.boundedness &b.
  lemma least
    : (Bit.convert.into.nat0.fast &borrow + &v <= Nat0.Fast.Positive modulus)%nat0_fast.
  {
    match &borrow with | Zero | One end.
    - ipso (disjoin _, &right).
    - lemma facto
        : (1 + W.convert.into.nat0.fast &b <= Nat0.Fast.Positive modulus)%nat0_fast.
      {
        mutatis mutandis in &right |- *.
        let proof next := Nat0.order.succession _ _ &right.
        leibniz
          (Nat0.addition.commutativity
            (Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &b))
            (Nat0.Positive Nat.One))
          in &next.
        ipso &next.
      }
      ipso facto.
  }
  let proof wrapped
    := Modular.difference.wrapping
         &u (Bit.convert.into.nat0.fast &borrow + &v)%nat0_fast modulus &left &least.
  leibniz
    (Nat0.Fast.multiplication.commutativity
      (Nat0.Fast.Positive modulus)
      (Bit.convert.into.nat0.fast
        (pi_1
          (sub.with'.borrow &borrow (Theory.introduction &a) (Theory.introduction &b)))%prod)),
    (Nat0.Fast.addition.commutativity
      (reinterpret.unsigned (Theory.introduction &b)) (Bit.convert.into.nat0.fast &borrow))
    in |- *.
  lemma read
    : forall (n : Nat0.Fast),
        W.convert.into.nat0.fast (W.convert.from.nat0.fast n) = (n %. modulus)%nat0_fast.
  {
    intro n.
    ipso (W.conversion.reduction &n).
  }
  leibniz
    <- (&read
         (Nat0.Fast.sub.saturating
           (&u + Nat0.Fast.Positive modulus)%nat0_fast
           (Bit.convert.into.nat0.fast &borrow + &v)%nat0_fast))
    in &wrapped.
  ipso &wrapped.
Qed.

(* Signed.Theory.reinterpretation.addition *)
Theorem addition
  : forall (x : T) (y : T),
      (reinterpret.unsigned (x + y)%signed
        = (reinterpret.unsigned x + reinterpret.unsigned y) %. modulus)%nat0_fast.
Proof.
  intros x y.
  match &x with | introduction a end.
  match &y with | introduction b end.
  ipso
    (W.conversion.reduction
      (W.convert.into.nat0.fast &a + W.convert.into.nat0.fast &b)%nat0_fast).
Qed.

(* Signed.Theory.reinterpretation.subtraction *)
Theorem subtraction
  : forall (x : T) (y : T),
      ((reinterpret.unsigned (sub x y) + reinterpret.unsigned y) %. modulus
        = reinterpret.unsigned x)%nat0_fast.
Proof.
  intros x y.
  lemma difference : sub &x &y = (pi_2 (sub.with'.borrow 0 &x &y))%prod.
  {
    match &x with | introduction a end.
    match &y with | introduction b end.
    quod idem est.
  }
  lemma witness
    : (Bit.convert.into.nat0.fast (pi_1 (sub.with'.borrow 0 &x &y))%prod * modulus
        + reinterpret.unsigned &x
        = reinterpret.unsigned (sub &x &y) + reinterpret.unsigned &y
      /\ reinterpret.unsigned &x < modulus)%nat0_fast.
  {
    divide et impera.
    - leibniz
        &difference,
        (Nat0.Fast.multiplication.commutativity
          (Bit.convert.into.nat0.fast (pi_1 (sub.with'.borrow 0 &x &y))%prod)
          modulus),
        (Nat0.Fast.addition.commutativity
          (modulus
            * Bit.convert.into.nat0.fast (pi_1 (sub.with'.borrow 0 &x &y))%prod)%nat0_fast
          (reinterpret.unsigned &x)),
        (reinterpretation.borrow 0 &x &y),
        (Nat0.Fast.addition.commutativity
          (reinterpret.unsigned &y) (Bit.convert.into.nat0.fast 0))
        in |- *.
      simpl in |- *.
      leibniz
        (Nat0.Fast.addition.commutativity
          (reinterpret.unsigned &y)
          (reinterpret.unsigned (pi_2 (sub.with'.borrow 0 &x &y))%prod))
        in |- *.
      quod idem est.
    - ipso (reinterpretation.boundedness &x).
  }
  match &witness with | sum below end.
  mutatis mutandis in &sum, &below |- *.
  match (Nat0.division.uniqueness _ _ _ _ (conjoin &sum, &below)) with | _ facto end.
  ipso facto.
Qed.

(* Signed.Theory.reinterpretation.negation *)
Theorem negation
  : forall (x : T),
      ((reinterpret.unsigned (- x)%signed + reinterpret.unsigned x) %. modulus = 0)%nat0_fast.
Proof.
  intros x.
  simpl negate in |- *.
  leibniz (reinterpretation.subtraction Zero &x), reinterpretation.zero in |- *.
  quod idem est.
Qed.

(* Signed.Theory.reinterpretation.appending *)
Theorem appending
  : forall (b : Bit) (x : T),
      (reinterpret.unsigned (append.bit b x)
        = (10 * reinterpret.unsigned x + Bit.convert.into.nat0.fast b) %. modulus)%nat0_fast.
Proof.
  intros b x.
  match &x with | introduction a end.
  ipso
    (W.conversion.reduction
      (10 * W.convert.into.nat0.fast &a + Bit.convert.into.nat0.fast &b)%nat0_fast).
Qed.

(* Signed.Theory.reinterpretation.section *)
Theorem section : forall (x : T), convert.from.nat0.fast (reinterpret.unsigned x) = x.
Proof.
  intros x.
  match &x with | introduction a end.
  lemma unfolded
    : forall (n : Nat0.Fast),
        convert.from.nat0.fast n = Theory.introduction (W.convert.from.nat0.fast n).
  {
    intro n.
    match &n with | Zero | Positive p end; quod idem est.
  }
  ipso
    (trans
      (&unfolded (W.convert.into.nat0.fast &a)),
      (congru Theory.introduction, (W.conversion.section &a))).
Qed.

Module reduction. (* Signed.Theory.reinterpretation.reduction *)

(* Signed.Theory.reinterpretation.reduction.zero *)
Theorem zero : convert.from.nat0.fast Nat0.Fast.Zero = Zero.
Proof.
  quod idem est.
Qed.

(* Signed.Theory.reinterpretation.reduction.additivity *)
Theorem additivity
  : forall (m : Nat0.Fast) (n : Nat0.Fast),
      convert.from.nat0.fast (m + n)%nat0_fast = convert.from.nat0.fast m + convert.from.nat0.fast n.
Proof.
  intros m n.
  lemma facto
    : reinterpret.unsigned (convert.from.nat0.fast (&m + &n)%nat0_fast)
      = reinterpret.unsigned (convert.from.nat0.fast &m + convert.from.nat0.fast &n).
  {
    leibniz
      (reinterpretation.reduction (&m + &n)%nat0_fast),
      (reinterpretation.addition (convert.from.nat0.fast &m) (convert.from.nat0.fast &n)),
      (reinterpretation.reduction &m),
      (reinterpretation.reduction &n)
      in |- *.
    mutatis mutandis in |- *.
    let u := Nat.Fast.convert.into.nat modulus in |- *.
    let m' := Nat0.Fast.convert.into.nat0 &m in |- *.
    let n' := Nat0.Fast.convert.into.nat0 &n in |- *.
    leibniz
      (Nat0.modulo.sum.left.absorption &m' (&n' %. &u)%n0 &u),
      (Nat0.modulo.sum.right.absorption &m' &n' &u)
      in |- *.
    quod idem est.
  }
  ipso (reinterpretation.injectivity &facto).
Qed.

End reduction. (* Signed.Theory.reinterpretation.reduction *)

(* Signed.Theory.reinterpretation.multiplication *)
Theorem multiplication
  : forall (x : T) (y : T),
      (reinterpret.unsigned (x * y)%signed
        = (reinterpret.unsigned x * reinterpret.unsigned y) %. modulus)%nat0_fast.
Proof.
  intros x y.
  match &x with | introduction a end.
  match &y with | introduction b end.
  ipso
    (W.conversion.reduction
      (W.convert.into.nat0.fast &a * W.convert.into.nat0.fast &b)%nat0_fast).
Qed.

Module sign. (* Signed.Theory.reinterpretation.sign *)

(* Signed.Theory.reinterpretation.sign.clear *)
Theorem clear
  : forall (x : T), bit.sign x = 0%bit -> (reinterpret.unsigned x < half)%nat0_fast.
Proof.
  intros x e.
  match &x with | introduction a end.
  ipso (W.conversion.highest.clear &a &e).
Qed.

(* Signed.Theory.reinterpretation.sign.set *)
Theorem set
  : forall (x : T), bit.sign x = 1%bit -> (half <= reinterpret.unsigned x)%nat0_fast.
Proof.
  intros x e.
  match &x with | introduction a end.
  ipso (W.conversion.highest.set &a &e).
Qed.

End sign. (* Signed.Theory.reinterpretation.sign *)

End reinterpretation. (* Signed.Theory.reinterpretation *)

(* The values read without a sign as the residues modulo the modulus: the
 * laws of addition, subtraction and multiplication are read through them.
 *)
Module Residue <: Modular.Width. (* Signed.Theory.Residue *)

(* Signed.Theory.Residue.T *)
Definition T := T.
(* Signed.Theory.Residue.Zero *)
Definition Zero := Zero.
(* Signed.Theory.Residue.One *)
Definition One := One.

Module convert. (* Signed.Theory.Residue.convert *)

Module into. (* Signed.Theory.Residue.convert.into *)

Module nat0. (* Signed.Theory.Residue.convert.into.nat0 *)

(* Signed.Theory.Residue.convert.into.nat0.fast *)
Definition fast := reinterpret.unsigned.

End nat0. (* Signed.Theory.Residue.convert.into.nat0 *)

End into. (* Signed.Theory.Residue.convert.into *)

End convert. (* Signed.Theory.Residue.convert *)

(* Signed.Theory.Residue.add *)
Definition add := add.
(* Signed.Theory.Residue.sub *)
Definition sub := sub.
(* Signed.Theory.Residue.negate *)
Definition negate := negate.
(* Signed.Theory.Residue.mul *)
Definition mul := mul.
(* Signed.Theory.Residue.modulus *)
Definition modulus := modulus.

Module conversion. (* Signed.Theory.Residue.conversion *)

(* Signed.Theory.Residue.conversion.zero *)
Definition zero := Theory.reinterpretation.zero.
(* Signed.Theory.Residue.conversion.one *)
Definition one := Theory.reinterpretation.one.
(* Signed.Theory.Residue.conversion.boundedness *)
Definition boundedness := Theory.reinterpretation.boundedness.
(* Signed.Theory.Residue.conversion.injectivity *)
Definition injectivity := @Theory.reinterpretation.injectivity.
(* Signed.Theory.Residue.conversion.addition *)
Definition addition := Theory.reinterpretation.addition.
(* Signed.Theory.Residue.conversion.subtraction *)
Definition subtraction := Theory.reinterpretation.subtraction.
(* Signed.Theory.Residue.conversion.negation *)
Definition negation := Theory.reinterpretation.negation.
(* Signed.Theory.Residue.conversion.multiplication *)
Definition multiplication := Theory.reinterpretation.multiplication.

End conversion. (* Signed.Theory.Residue.conversion *)

End Residue. (* Signed.Theory.Residue *)

Include Modular.Theory Residue.

Module conversion. (* Signed.Theory.conversion *)

(* Laws of [Integer] stated for [Bin.Signed], which the proofs below share. *)
(* Signed.Theory.conversion.difference_nat0_additivity *)
Local Lemma difference_nat0_additivity
  : forall (a : Nat0.Fast) (b : Nat0.Fast) (c : Nat0.Fast) (d : Nat0.Fast),
      (Bin.Signed.sub.nat0.fast a b + Bin.Signed.sub.nat0.fast c d
      = Bin.Signed.sub.nat0.fast (a + c)%nat0_fast (b + d)%nat0_fast)%b.
Proof.
  intros m n i j.
  mutatis mutandis in |- *.
  ipso (Integer.difference.nat0.additivity _ _ _ _).
Qed.

(* Signed.Theory.conversion.difference_nat0_invariance *)
Local Lemma difference_nat0_invariance
  : forall (a : Nat0.Fast) (b : Nat0.Fast) (c : Nat0.Fast) (d : Nat0.Fast),
      (a + d = c + b)%nat0_fast -> Bin.Signed.sub.nat0.fast a b = Bin.Signed.sub.nat0.fast c d.
Proof.
  intros m n i j equal.
  mutatis mutandis in &equal |- *.
  ipso (Integer.difference.nat0.invariance &equal).
Qed.

(* The bit pattern of [a - b] is that of [a] less that of [b]. *)
(* Signed.Theory.conversion.difference *)
Lemma difference
  : forall (a : Nat0.Fast) (b : Nat0.Fast),
      convert.from.bin.signed (Bin.Signed.sub.nat0.fast a b)
      = convert.from.nat0.fast a + - convert.from.nat0.fast b.
Proof.
  intros a b.
  lemma balanced
    : (Bin.Signed.ramp (Bin.Signed.sub.nat0.fast a b) + b
      = Bin.Signed.ramp (Bin.Signed.negate (Bin.Signed.sub.nat0.fast a b)) + a)%nat0_fast.
  {
    mutatis mutandis in |- *.
    ipso (Integer.difference.nat0.specification _ _).
  }
  let proof e := congru convert.from.nat0.fast, &balanced.
  leibniz
    (reinterpretation.reduction.additivity (Bin.Signed.ramp (Bin.Signed.sub.nat0.fast &a &b)) &b),
    (reinterpretation.reduction.additivity
      (Bin.Signed.ramp (Bin.Signed.negate (Bin.Signed.sub.nat0.fast &a &b))) &a)
    in &e.
  simpl convert.from.bin.signed in |- *.
  let p := convert.from.nat0.fast (Bin.Signed.ramp (Bin.Signed.sub.nat0.fast &a &b)) in &e |- *.
  let q :=
    convert.from.nat0.fast (Bin.Signed.ramp (Bin.Signed.negate (Bin.Signed.sub.nat0.fast &a &b)))
    in &e |- *.
  lemma rewritten : &p = (&q + convert.from.nat0.fast &a) + - convert.from.nat0.fast &b.
  {
    match (addition.inverse (convert.from.nat0.fast &b)) with | _ cancel end.
    match (addition.identity &p) with | _ unit end.
    leibniz
      <- &e,
      (addition.associativity &p (convert.from.nat0.fast &b) (- convert.from.nat0.fast &b)),
      &cancel,
      &unit
      in |- *.
    quod idem est.
  }
  match (addition.inverse &q) with | _ cancel end.
  match (addition.identity (- convert.from.nat0.fast &b)) with | _ unit end.
  leibniz
    &rewritten,
    (addition.commutativity &q (convert.from.nat0.fast &a)),
    (addition.associativity (convert.from.nat0.fast &a) &q (- convert.from.nat0.fast &b)),
    (addition.commutativity &q (- convert.from.nat0.fast &b)),
    (addition.associativity (convert.from.nat0.fast &a) (- convert.from.nat0.fast &b + &q) (- &q)),
    (addition.associativity (- convert.from.nat0.fast &b) &q (- &q)),
    &cancel,
    &unit
    in |- *.
  quod idem est.
Qed.

(* Signed.Theory.conversion.section *)
Theorem section : forall (x : T), convert.from.bin.signed (convert.into.bin.signed x) = x.
Proof.
  intros x.
  lemma vanishing
    : convert.from.nat0.fast (modulus * Bit.convert.into.nat0.fast (bit.sign &x))%nat0_fast = Zero.
  {
    lemma facto
      : reinterpret.unsigned
          (convert.from.nat0.fast (modulus * Bit.convert.into.nat0.fast (bit.sign &x))%nat0_fast)
        = reinterpret.unsigned Zero.
    {
      leibniz
        (reinterpretation.reduction (modulus * Bit.convert.into.nat0.fast (bit.sign &x))%nat0_fast),
        reinterpretation.zero
        in |- *.
      ipso (modulus_vanishing (bit.sign &x)).
    }
    ipso (reinterpretation.injectivity &facto).
  }
  lemma unsigned : - Zero = Zero.
  {
    match (addition.inverse Zero) with | _ right end.
    match (addition.identity (- Zero)) with | left _ end.
    ipso (trans (symm &left), &right).
  }
  match (addition.identity &x) with | _ right end.
  simpl convert.into.bin.signed in |- *.
  leibniz
    (conversion.difference
      (reinterpret.unsigned &x) (modulus * Bit.convert.into.nat0.fast (bit.sign &x))%nat0_fast),
    (reinterpretation.section &x),
    &vanishing,
    &unsigned,
    &right
    in |- *.
  quod idem est.
Qed.

(* Signed.Theory.conversion.injectivity *)
Theorem injectivity : forall {x : T} {y : T}, convert.into.bin.signed x = convert.into.bin.signed y -> x = y.
Proof.
  intros x y e.
  leibniz <- (conversion.section &x), <- (conversion.section &y), &e in |- *.
  quod idem est.
Qed.

(* Without an overflow, the sign bits of [x] and [y] sum to the carry out of
 * [x + y] and its sign bit.
 *)
(* Signed.Theory.conversion.sign *)
Lemma sign
  : forall (x : T) (y : T),
      (pi_1 (add.with'.overflow x y))%prod = 0%bit ->
      (Bit.convert.into.nat0.fast (bit.sign x) + Bit.convert.into.nat0.fast (bit.sign y)
        = Bit.convert.into.nat0.fast (pi_1 (add.with'.carry 0 x y))%prod
          + Bit.convert.into.nat0.fast (bit.sign (x + y)%signed))%nat0_fast.
Proof.
  intros x y o.
  lemma summed : (&x + &y)%signed = (pi_2 (add.with'.carry 0 &x &y))%prod.
  {
    match &x with | introduction a end.
    match &y with | introduction b end.
    quod idem est.
  }
  lemma flag
    : Bit.and
        (Bit.flip (Bit.xor (bit.sign &x) (bit.sign &y)))
        (Bit.xor (bit.sign (&x + &y)%signed) (bit.sign &x))
      = 0%bit.
  {
    leibniz &summed in |- *.
    ipso &o.
  }
  let proof a
    : (reinterpret.unsigned &x + reinterpret.unsigned &y
        = modulus * Bit.convert.into.nat0.fast (pi_1 (add.with'.carry 0 &x &y))%prod
          + reinterpret.unsigned (pi_2 (add.with'.carry 0 &x &y))%prod)%nat0_fast
    := reinterpretation.carry 0 &x &y.
  leibniz <- &summed in &a.
  let proof bx := reinterpretation.boundedness &x.
  let proof bz := reinterpretation.boundedness &y.
  let proof bs := reinterpretation.boundedness (&x + &y)%signed.
  leibniz <- half_doubling in &bx, &bz, &bs.
  match (pi_1 (add.with'.carry 0 &x &y))%prod with | Zero | One end |- ec.
  - let proof a0
      : (reinterpret.unsigned &x + reinterpret.unsigned &y
          = reinterpret.unsigned (&x + &y)%signed)%nat0_fast
      := &a.
    match (bit.sign &x) with | Zero | One end |- sx.
    + match (bit.sign &y) with | Zero | One end |- sy.
      * match (bit.sign (&x + &y)%signed) with | Zero | One end |- ss.
        -- quod idem est.
        -- ex &flag quodlibet.
      * match (bit.sign (&x + &y)%signed) with | Zero | One end |- ss.
        -- let proof high := reinterpretation.sign.set &y &sy.
           let proof low := reinterpretation.sign.clear (&x + &y)%signed &ss.
           mutatis mutandis in &high, &low, &a0.
           ex (high_low_exclusion _ _ _ _ &high &low &a0) quodlibet.
        -- quod idem est.
    + match (bit.sign &y) with | Zero | One end |- sy.
      * match (bit.sign (&x + &y)%signed) with | Zero | One end |- ss.
        -- let proof high := reinterpretation.sign.set &x &sx.
           let proof low := reinterpretation.sign.clear (&x + &y)%signed &ss.
           leibniz
             (Nat0.Fast.addition.commutativity
               (reinterpret.unsigned &x) (reinterpret.unsigned &y))
             in &a0.
           mutatis mutandis in &high, &low, &a0.
           ex (high_low_exclusion _ _ _ _ &high &low &a0) quodlibet.
        -- quod idem est.
      * match (bit.sign (&x + &y)%signed) with | Zero | One end |- ss.
        -- ex &flag quodlibet.
        -- let proof left := reinterpretation.sign.set &x &sx.
           let proof right := reinterpretation.sign.set &y &sy.
           mutatis mutandis in &left, &right, &bs, &a0.
           ex (high_high_exclusion _ _ _ _ &left &right &bs &a0) quodlibet.
  - leibniz modulus_unit, <- half_doubling in &a.
    match (bit.sign &x) with | Zero | One end |- sx.
    + match (bit.sign &y) with | Zero | One end |- sy.
      * match (bit.sign (&x + &y)%signed) with | Zero | One end |- ss.
        -- let proof left := reinterpretation.sign.clear &x &sx.
           let proof right := reinterpretation.sign.clear &y &sy.
           mutatis mutandis in &left, &right, &a.
           ex (low_low_exclusion _ _ _ _ &left &right &a) quodlibet.
        -- ex &flag quodlibet.
      * match (bit.sign (&x + &y)%signed) with | Zero | One end |- ss.
        -- quod idem est.
        -- let proof low := reinterpretation.sign.clear &x &sx.
           let proof high := reinterpretation.sign.set (&x + &y)%signed &ss.
           mutatis mutandis in &low, &bz, &high, &a.
           ex (low_high_exclusion _ _ _ _ &low &bz &high &a) quodlibet.
    + match (bit.sign &y) with | Zero | One end |- sy.
      * match (bit.sign (&x + &y)%signed) with | Zero | One end |- ss.
        -- quod idem est.
        -- let proof low := reinterpretation.sign.clear &y &sy.
           let proof high := reinterpretation.sign.set (&x + &y)%signed &ss.
           leibniz
             (Nat0.Fast.addition.commutativity
               (reinterpret.unsigned &x) (reinterpret.unsigned &y))
             in &a.
           mutatis mutandis in &low, &bx, &high, &a.
           ex (low_high_exclusion _ _ _ _ &low &bx &high &a) quodlibet.
      * match (bit.sign (&x + &y)%signed) with | Zero | One end |- ss.
        -- ex &flag quodlibet.
        -- quod idem est.
Qed.

(* Signed.Theory.conversion.addition *)
Theorem addition
  : forall (x : T) (y : T),
      (pi_1 (add.with'.overflow x y))%prod = 0%bit ->
      convert.into.bin.signed (x + y) = (x + y)%b.
Proof.
  intros x y o.
  let proof t := conversion.sign &x &y &o.
  lemma summed : (&x + &y)%signed = (pi_2 (add.with'.carry 0 &x &y))%prod.
  {
    match &x with | introduction a end.
    match &y with | introduction b end.
    quod idem est.
  }
  let proof a
    : (reinterpret.unsigned &x + reinterpret.unsigned &y
        = modulus * Bit.convert.into.nat0.fast (pi_1 (add.with'.carry 0 &x &y))%prod
          + reinterpret.unsigned (pi_2 (add.with'.carry 0 &x &y))%prod)%nat0_fast
    := reinterpretation.carry 0 &x &y.
  leibniz <- &summed in &a.
  lemma balance
    : (reinterpret.unsigned (&x + &y)%signed
        + (modulus * Bit.convert.into.nat0.fast (bit.sign &x)
          + modulus * Bit.convert.into.nat0.fast (bit.sign &y))
        = (reinterpret.unsigned &x + reinterpret.unsigned &y)
          + modulus * Bit.convert.into.nat0.fast (bit.sign (&x + &y)%signed))%nat0_fast.
  {
    match (Nat0.Fast.multiplication.distributivity.over.addition
            modulus
            (Bit.convert.into.nat0.fast (bit.sign &x)) (Bit.convert.into.nat0.fast (bit.sign &y)))
    with | signs _ end.
    match (Nat0.Fast.multiplication.distributivity.over.addition
            modulus
            (Bit.convert.into.nat0.fast (pi_1 (add.with'.carry 0 &x &y))%prod)
            (Bit.convert.into.nat0.fast (bit.sign (&x + &y)%signed)))
    with | carries _ end.
    leibniz
      <- &signs,
      &t,
      &carries,
      <- (Nat0.Fast.addition.associativity
        (reinterpret.unsigned (&x + &y)%signed)
        (modulus
          * Bit.convert.into.nat0.fast (pi_1 (add.with'.carry 0 &x &y))%prod)%nat0_fast
        (modulus * Bit.convert.into.nat0.fast (bit.sign (&x + &y)%signed))%nat0_fast),
      (Nat0.Fast.addition.commutativity
        (reinterpret.unsigned (&x + &y)%signed)
        (modulus
          * Bit.convert.into.nat0.fast (pi_1 (add.with'.carry 0 &x &y))%prod)%nat0_fast),
      &a
      in |- *.
    quod idem est.
  }
  simpl convert.into.bin.signed in |- *.
  leibniz
    (difference_nat0_additivity
      (reinterpret.unsigned &x) (modulus * Bit.convert.into.nat0.fast (bit.sign &x))%nat0_fast
      (reinterpret.unsigned &y) (modulus * Bit.convert.into.nat0.fast (bit.sign &y))%nat0_fast)
    in |- *.
  ipso (difference_nat0_invariance _ _ _ _ &balance).
Qed.

(* A difference from a number is twice the difference from its half with the
 * sign's share of [h] added, plus the remainder by two: [m] is twice [h].
 *)
(* Signed.Theory.conversion.shift_halving *)
Local Lemma shift_halving
  : forall (u : Nat0.Fast) (s : Bit) (h : Nat.Fast) (m : Nat.Fast),
      (Nat0.Fast.Positive h + Nat0.Fast.Positive h = Nat0.Fast.Positive m)%nat0_fast ->
      Bin.Signed.sub.nat0.fast u
        (Nat0.Fast.Positive m * Bit.convert.into.nat0.fast s)%nat0_fast
      = (10
          * Bin.Signed.sub.nat0.fast
              (Nat0.Fast.halve u + Bit.convert.into.nat0.fast s * Nat0.Fast.Positive h)%nat0_fast
              (Nat0.Fast.Positive m * Bit.convert.into.nat0.fast s)%nat0_fast
          + Bin.Signed.convert.from.nat0.fast (u %. 10%nat_fast)%nat0_fast)%b.
Proof.
  intros u s h m e.
  match &s with | Zero | One end.
  - let a := (Nat0.Fast.halve &u + Bit.convert.into.nat0.fast 0%bit * Nat0.Fast.Positive &h)%nat0_fast
      in |- *.
    let b := (Nat0.Fast.Positive &m * Bit.convert.into.nat0.fast 0%bit)%nat0_fast in |- *.
    leibniz
      (remainder_difference (&u %. 10%nat_fast)%nat0_fast),
      (bin_doubling (Bin.Signed.sub.nat0.fast &a &b)),
      (difference_nat0_additivity &a &b &a &b),
      (difference_nat0_additivity
        (&a + &a)%nat0_fast (&b + &b)%nat0_fast (&u %. 10%nat_fast)%nat0_fast 0%nat0_fast)
      in |- *.
    match (Nat0.Fast.addition.identity &u) with | _ whole end.
    match (Nat0.Fast.addition.identity (Nat0.Fast.halve &u)) with | _ half end.
    match
      (Nat0.Fast.addition.identity
        (Nat0.Fast.halve &u + Nat0.Fast.halve &u + &u %. 10%nat_fast)%nat0_fast)
      with | _ sum end.
    lemma equal
      : (&u + 0
          = (((Nat0.Fast.halve &u + 0) + (Nat0.Fast.halve &u + 0)) + &u %. 10%nat_fast) + 0)%nat0_fast.
    {
      leibniz &whole, &half, &sum, (halving_reconstruction &u) in |- *.
      quod idem est.
    }
    ipso (difference_nat0_invariance _ _ _ _ &equal).
  - lemma unit
      : (Nat0.Fast.Positive &m * Bit.convert.into.nat0.fast 1%bit)%nat0_fast
        = Nat0.Fast.Positive &m.
    {
      match (Nat0.Fast.multiplication.identity (Nat0.Fast.Positive &m)) with | _ right end.
      ipso &right.
    }
    leibniz &unit in |- *.
    let a := (Nat0.Fast.halve &u + Bit.convert.into.nat0.fast 1%bit * Nat0.Fast.Positive &h)%nat0_fast
      in |- *.
    leibniz
      (remainder_difference (&u %. 10%nat_fast)%nat0_fast),
      (bin_doubling (Bin.Signed.sub.nat0.fast &a (Nat0.Fast.Positive &m))),
      (difference_nat0_additivity &a (Nat0.Fast.Positive &m) &a (Nat0.Fast.Positive &m)),
      (difference_nat0_additivity
        (&a + &a)%nat0_fast (Nat0.Fast.Positive &m + Nat0.Fast.Positive &m)%nat0_fast
        (&u %. 10%nat_fast)%nat0_fast 0%nat0_fast)
      in |- *.
    lemma equal
      : (&u + ((Nat0.Fast.Positive &m + Nat0.Fast.Positive &m) + 0)
          = (((Nat0.Fast.halve &u + Nat0.Fast.Positive &h)
              + (Nat0.Fast.halve &u + Nat0.Fast.Positive &h))
             + &u %. 10%nat_fast)
            + Nat0.Fast.Positive &m)%nat0_fast.
    {
      let proof split := halving_reconstruction &u.
      mutatis mutandis in &split, &e |- *.
      let w := Nat0.Fast.convert.into.nat0 &u in &split |- *.
      let k := Nat0.Positive (Nat.Fast.convert.into.nat &h) in &e |- *.
      let proof moved
        := halving_rearrangement
             (Nat0.halve &w) (&w %. Nat.append.bit Bool.false Nat.One)%n0 &k.
      leibniz &split, &e in &moved.
      ipso &moved.
    }
    ipso (difference_nat0_invariance _ _ _ _ &equal).
Qed.

Module shifting. (* Signed.Theory.conversion.shifting *)

Module right. (* Signed.Theory.conversion.shifting.right *)

(* A shift to the right by one place halves the value, rounding down: the
 * remainder by two is the bit that it drops, and the sign bit copied in keeps
 * the sign. [10] is two in binary digits.
 *)
(* Signed.Theory.conversion.shifting.right.halving *)
Theorem halving
  : forall (x : T),
      convert.into.bin.signed x
      = (10 * shift.right x 1%nat0_fast
          + Bin.Signed.convert.from.nat0.fast
              (reinterpret.unsigned x %. 10%nat_fast)%nat0_fast)%b.
Proof.
  intro x.
  lemma number
    : reinterpret.unsigned (shift.right &x 1%nat0_fast)
      = (Nat0.Fast.halve (reinterpret.unsigned &x)
          + Bit.convert.into.nat0.fast (bit.sign &x) * Nat0.Fast.Positive half)%nat0_fast.
  {
    match &x with | introduction a end.
    ipso (W.conversion.shifting.right.halving &a).
  }
  lemma kept : bit.sign (shift.right &x 1%nat0_fast) = bit.sign &x.
  {
    match (bit.sign &x) with | Zero | One end |- s.
    - match (bit.sign (shift.right &x 1%nat0_fast)) with | Zero | One end |- t.
      + quod idem est.
      + ex
          (kept_low_exclusion _ _ _ &number
            (reinterpretation.sign.clear &x &s)
            (reinterpretation.sign.set (shift.right &x 1%nat0_fast) &t))
          quodlibet.
    - match (bit.sign (shift.right &x 1%nat0_fast)) with | Zero | One end |- t.
      + ex
          (kept_high_exclusion _ _ _ &number
            (reinterpretation.sign.clear (shift.right &x 1%nat0_fast) &t))
          quodlibet.
      + quod idem est.
  }
  simpl convert.into.bin.signed in |- *.
  leibniz &kept, &number in |- *.
  ipso
    (conversion.shift_halving
      (reinterpret.unsigned &x) (bit.sign &x) half modulus half_doubling).
Qed.

End right. (* Signed.Theory.conversion.shifting.right *)

End shifting. (* Signed.Theory.conversion.shifting *)

Module bin. (* Signed.Theory.conversion.bin *)

Module signed. (* Signed.Theory.conversion.bin.signed *)

(* Signed.Theory.conversion.bin.signed.nonnegative *)
Lemma nonnegative
  : forall (n : Nat0.Fast), convert.from.bin.signed (Bin.Signed.convert.from.nat0.fast n) = convert.from.nat0.fast n.
Proof.
  intros n.
  lemma nothing : - convert.from.nat0.fast Nat0.Fast.Zero = Zero.
  {
    simpl convert.from.nat0.fast in |- *.
    match (addition.inverse Zero) with | _ right end.
    match (addition.identity (- Zero)) with | left _ end.
    ipso (trans (symm &left), &right).
  }
  match &n with | Zero | Positive p end.
  - simpl Bin.Signed.convert.from.nat0.fast, convert.from.bin.signed in |- *.
    simpl Bin.Signed.ramp, Bin.Signed.negate in |- *.
    leibniz &nothing in |- *.
    match (addition.identity (convert.from.nat0.fast Nat0.Fast.Zero)) with | _ right end.
    ipso &right.
  - simpl Bin.Signed.convert.from.nat0.fast, convert.from.bin.signed in |- *.
    simpl Bin.Signed.ramp, Bin.Signed.negate in |- *.
    leibniz &nothing in |- *.
    match (addition.identity (convert.from.nat0.fast (Nat0.Fast.Positive &p))) with
    | _ right end.
    ipso &right.
Qed.

(* Signed.Theory.conversion.bin.signed.negative *)
Lemma negative : forall (p : Nat.Fast), convert.from.bin.signed (Bin.Signed.Negative p) = - convert.from.nat.fast p.
Proof.
  intros p.
  simpl convert.from.bin.signed in |- *.
  simpl Bin.Signed.ramp, Bin.Signed.negate in |- *.
  lemma nothing : convert.from.nat0.fast Nat0.Fast.Zero = Zero.
  {
    quod idem est.
  }
  lemma unfolded : convert.from.nat0.fast (Nat0.Fast.Positive &p) = convert.from.nat.fast &p.
  {
    quod idem est.
  }
  leibniz &nothing, &unfolded in |- *.
  match (addition.identity (- convert.from.nat.fast &p)) with | left _ end.
  ipso &left.
Qed.

End signed. (* Signed.Theory.conversion.bin.signed *)

End bin. (* Signed.Theory.conversion.bin *)

Module boundedness. (* Signed.Theory.conversion.boundedness *)

(* Signed.Theory.conversion.boundedness.positive *)
Theorem positive
  : forall (x : T) (p : Nat.Fast), convert.into.bin.signed x = Bin.Signed.Positive p -> (p < half)%nat0_fast.
Proof.
  intros x p e.
  simpl convert.into.bin.signed in &e.
  match (bit.sign &x) with | Zero | One end |- s.
  - lemma scaled : (modulus * Bit.convert.into.nat0.fast 0 = 0)%nat0_fast.
    {
      quod idem est.
    }
    leibniz &scaled in &e.
    let proof small := reinterpretation.sign.clear &x &s.
    match (reinterpret.unsigned &x) with | Zero | Positive q end |- f.
    + ex &e quodlibet.
    + simpl Bin.Signed.sub.nat0.fast in &e.
      let proof g := congru Bin.Signed.ramp, &e.
      simpl Bin.Signed.ramp in &g.
      leibniz &g in &small.
      ipso &small.
  - lemma whole : (modulus * Bit.convert.into.nat0.fast 1 = modulus)%nat0_fast.
    {
      ipso modulus_unit.
    }
    leibniz &whole in &e.
    lemma sp
      : (Bin.Signed.ramp (Bin.Signed.sub.nat0.fast (reinterpret.unsigned x) modulus) + modulus
        = Bin.Signed.ramp
            (Bin.Signed.negate (Bin.Signed.sub.nat0.fast (reinterpret.unsigned x) modulus))
          + reinterpret.unsigned x)%nat0_fast.
    {
      mutatis mutandis in |- *.
      ipso (Integer.difference.nat0.specification _ _).
    }
    leibniz &e in &sp.
    simpl Bin.Signed.ramp, Bin.Signed.negate in &sp.
    match (Nat0.Fast.addition.identity (reinterpret.unsigned &x)) with | left _ end.
    leibniz &left in &sp.
    let proof bound := reinterpretation.boundedness &x.
    leibniz <- &sp in &bound.
    mutatis mutandis in &bound.
    ex
      (Nat0.order.strict.irreflexivity _
        (Closure.Reflexive.left.absorption
          (Nat0.addition.right.order.extensivity _ _) &bound))
      quodlibet.
Qed.

(* Signed.Theory.conversion.boundedness.negative *)
Theorem negative
  : forall (x : T) (p : Nat.Fast), convert.into.bin.signed x = Bin.Signed.Negative p -> (p <= half)%nat0_fast.
Proof.
  intros x p e.
  simpl convert.into.bin.signed in &e.
  match (bit.sign &x) with | Zero | One end |- s.
  - lemma scaled : (modulus * Bit.convert.into.nat0.fast 0 = 0)%nat0_fast.
    {
      quod idem est.
    }
    leibniz &scaled in &e.
    match (reinterpret.unsigned &x) with | Zero | Positive q end |- f.
    + ex &e quodlibet.
    + ex &e quodlibet.
  - lemma whole : (modulus * Bit.convert.into.nat0.fast 1 = modulus)%nat0_fast.
    {
      ipso modulus_unit.
    }
    leibniz &whole in &e.
    let proof big := reinterpretation.sign.set &x &s.
    lemma sp
      : (Bin.Signed.ramp (Bin.Signed.sub.nat0.fast (reinterpret.unsigned x) modulus) + modulus
        = Bin.Signed.ramp
            (Bin.Signed.negate (Bin.Signed.sub.nat0.fast (reinterpret.unsigned x) modulus))
          + reinterpret.unsigned x)%nat0_fast.
    {
      mutatis mutandis in |- *.
      ipso (Integer.difference.nat0.specification _ _).
    }
    leibniz &e in &sp.
    simpl Bin.Signed.ramp, Bin.Signed.negate in &sp.
    match (Nat0.Fast.addition.identity modulus) with | left _ end.
    leibniz &left in &sp.
    match (Ordered.order.strict.trichotomy (Nat0.Fast.Positive p) (Nat0.Fast.Positive half)) with
    | below | rest end.
    + simpl Nat0.Fast.LessThanOrEqualTo in |- *.
      ipso (disjoin _, &below).
    + match &rest with | same | above end.
      * simpl Nat0.Fast.LessThanOrEqualTo in |- *.
        ipso (disjoin &same, _).
      * lemma double : (half + half = modulus)%nat0_fast.
        {
          ipso half_doubling.
        }
        lemma total : (half + half < p + reinterpret.unsigned &x)%nat0_fast.
        {
          lemma step : (half + half < half + p)%nat0_fast.
          {
            mutatis mutandis in &above |- *.
            ipso (Nat0.addition.order.strict.monotonicity _ _ _ &above).
          }
          lemma widen : (half + p <= p + reinterpret.unsigned &x)%nat0_fast.
          {
            leibniz (Nat0.Fast.addition.commutativity (Nat0.Fast.Positive half) p) in |- *.
            mutatis mutandis in &big |- *.
            ipso (Nat0.addition.order.monotonicity _ _ _ &big).
          }
          ipso (Closure.Reflexive.right.absorption &step &widen).
        }
        leibniz &double, <- &sp in &total.
        mutatis mutandis in &total.
        ex (Nat0.order.strict.irreflexivity _ &total) quodlibet.
Qed.

End boundedness. (* Signed.Theory.conversion.boundedness *)

Module retraction. (* Signed.Theory.conversion.retraction *)

(* Signed.Theory.conversion.retraction.nonnegative *)
Theorem nonnegative
  : forall (n : Nat0.Fast),
      (n < half)%nat0_fast
      -> convert.into.bin.signed (convert.from.bin.signed (Bin.Signed.convert.from.nat0.fast n)) = Bin.Signed.convert.from.nat0.fast n.
Proof.
  intros n h.
  lemma under : (half < modulus)%nat0_fast.
  {
    ipso half_boundedness.
  }
  lemma value : reinterpret.unsigned (convert.from.nat0.fast &n) = &n.
  {
    leibniz (reinterpretation.reduction &n) in |- *.
    let proof bound := Nat0.Fast.order.strict.transitivity &h &under.
    mutatis mutandis in &bound |- *.
    ipso (Nat0.modulo.identity _ _ &bound).
  }
  lemma sign : bit.sign (convert.from.nat0.fast &n) = 0%bit.
  {
    match (bit.sign (convert.from.nat0.fast &n)) with | Zero | One end |- s.
    - quod idem est.
    - let proof big := reinterpretation.sign.set _ &s.
      leibniz &value in &big.
      mutatis mutandis in &big, &h.
      ex
        (Nat0.order.strict.irreflexivity _
          (Closure.Reflexive.left.absorption &big &h))
        quodlibet.
  }
  leibniz (conversion.bin.signed.nonnegative &n) in |- *.
  simpl convert.into.bin.signed in |- *.
  leibniz &value, &sign in |- *.
  match &n with | Zero | Positive p end.
  - quod idem est.
  - quod idem est.
Qed.

(* Signed.Theory.conversion.retraction.negative *)
Theorem negative
  : forall (p : Nat.Fast),
      (p <= half)%nat0_fast -> convert.into.bin.signed (convert.from.bin.signed (Bin.Signed.Negative p)) = Bin.Signed.Negative p.
Proof.
  intros p h.
  leibniz (conversion.bin.signed.negative &p) in |- *.
  lemma under : (half < modulus)%nat0_fast.
  {
    ipso half_boundedness.
  }
  lemma below : (p < modulus)%nat0_fast.
  {
    match &h with | same | smaller end.
    - leibniz &same in |- *.
      ipso &under.
    - ipso (Nat0.Fast.order.strict.transitivity &smaller &under).
  }
  let proof pbelow := &below.
  match &below with | k ek end.
  lemma kbelow : (k < modulus)%nat0_fast.
  {
    simpl Nat0.Fast.LessThan in |- *.
    exists &p.
    leibniz (Nat0.Fast.addition.commutativity k p) in |- *.
    ipso &ek.
  }
  lemma valuek : reinterpret.unsigned (convert.from.nat.fast &k) = k.
  {
    lemma through : convert.from.nat.fast &k = convert.from.nat0.fast k.
    {
      quod idem est.
    }
    leibniz &through, (reinterpretation.reduction k) in |- *.
    mutatis mutandis in &kbelow |- *.
    ipso (Nat0.modulo.identity _ _ &kbelow).
  }
  lemma valuep : reinterpret.unsigned (convert.from.nat.fast &p) = p.
  {
    lemma through : convert.from.nat.fast &p = convert.from.nat0.fast p.
    {
      quod idem est.
    }
    leibniz &through, (reinterpretation.reduction p) in |- *.
    mutatis mutandis in &pbelow |- *.
    ipso (Nat0.modulo.identity _ _ &pbelow).
  }
  lemma sum : convert.from.nat.fast &k + convert.from.nat.fast &p = Zero.
  {
    lemma facto : reinterpret.unsigned (convert.from.nat.fast &k + convert.from.nat.fast &p) = reinterpret.unsigned Zero.
    {
      leibniz
        (reinterpretation.addition (convert.from.nat.fast &k) (convert.from.nat.fast &p)),
        &valuek, &valuep, reinterpretation.zero,
        (Nat0.Fast.addition.commutativity k p),
        &ek
        in |- *.
      ipso modulus_remainder.
    }
    ipso (reinterpretation.injectivity &facto).
  }
  lemma complement : - convert.from.nat.fast &p = convert.from.nat.fast &k.
  {
    match (addition.identity (- convert.from.nat.fast &p)) with | left _ end.
    match (addition.inverse (convert.from.nat.fast &p)) with | _ right end.
    match (addition.identity (convert.from.nat.fast &k)) with | _ right' end.
    leibniz
      <- &left,
      <- &sum,
      (addition.associativity (convert.from.nat.fast &k) (convert.from.nat.fast &p) (- convert.from.nat.fast &p)),
      &right,
      &right'
      in |- *.
    quod idem est.
  }
  leibniz &complement in |- *.
  lemma double : (half + half = modulus)%nat0_fast.
  {
    ipso half_doubling.
  }
  lemma sign : bit.sign (convert.from.nat.fast &k) = 1%bit.
  {
    match (bit.sign (convert.from.nat.fast &k)) with | Zero | One end |- s.
    - let proof small := reinterpretation.sign.clear _ &s.
      leibniz &valuek in &small.
      lemma total : (p + k < half + half)%nat0_fast.
      {
        lemma step : (p + k < p + half)%nat0_fast.
        {
          mutatis mutandis in &small |- *.
          ipso (Nat0.addition.order.strict.monotonicity _ _ _ &small).
        }
        lemma widen : (p + half <= half + half)%nat0_fast.
        {
          leibniz (Nat0.Fast.addition.commutativity p (Nat0.Fast.Positive half)) in |- *.
          mutatis mutandis in &h |- *.
          ipso (Nat0.addition.order.monotonicity _ _ _ &h).
        }
        ipso (Closure.Reflexive.right.absorption &step &widen).
      }
      leibniz &ek, &double in &total.
      mutatis mutandis in &total.
      ex (Nat0.order.strict.irreflexivity _ &total) quodlibet.
    - quod idem est.
  }
  lemma whole : (modulus * Bit.convert.into.nat0.fast 1 = modulus)%nat0_fast.
  {
    ipso modulus_unit.
  }
  lemma swap : (k + p = 0 + modulus)%nat0_fast.
  {
    match (Nat0.Fast.addition.identity modulus) with | left _ end.
    leibniz (Nat0.Fast.addition.commutativity k p), &ek, &left in |- *.
    quod idem est.
  }
  simpl convert.into.bin.signed in |- *.
  leibniz &valuek, &sign, &whole, (difference_nat0_invariance _ _ _ _ &swap) in |- *.
  quod idem est.
Qed.

End retraction. (* Signed.Theory.conversion.retraction *)

Module division. (* Signed.Theory.conversion.division *)

(* Signed.Theory.conversion.division.positive *)
Theorem positive
  : forall (x : T) (y : T) (d : Nat.Fast),
      convert.into.bin.signed y = Bin.Signed.Positive d -> Option.map convert.into.bin.signed (x /. y)%signed = Some (x /. d)%b.
Proof.
  intros x y d e.
  lemma origin : convert.into.bin.signed (convert.from.bin.signed 0%b) = 0%b.
  {
    lemma nothing : (0 < half)%nat0_fast.
    {
      simpl Nat0.Fast.LessThan in |- *.
      exists half.
      quod idem est.
    }
    let proof r := conversion.retraction.nonnegative 0%nat0_fast &nothing.
    simpl Bin.Signed.convert.from.nat0.fast in &r.
    ipso &r.
  }
  lemma fits : convert.into.bin.signed (convert.from.bin.signed (x /. &d)%b) = (x /. &d)%b.
  {
    match (convert.into.bin.signed &x) with | Negative p | Zero | Positive p end |- t.
    - let proof r := conversion.boundedness.negative &x &p &t.
      lemma b : ((p /. &d) <= p)%nat0_fast.
      {
        mutatis mutandis in |- *.
        ipso (Nat0.division.quotient.boundedness _ _).
      }
      simpl Bin.Signed.divide in |- *.
      match ((p /. &d)%nat0_fast) with | Zero | Positive q end |- f.
      + simpl Bin.Signed.convert.from.nat0.fast, Bin.Signed.negate in |- *.
        ipso &origin.
      + simpl Bin.Signed.convert.from.nat0.fast, Bin.Signed.negate in |- *.
        lemma bounded : (q <= half)%nat0_fast.
        {
          match &r with | same | smaller end.
          - leibniz &same in &b.
            ipso &b.
          - simpl Nat0.Fast.LessThanOrEqualTo in |- *.
            ipso (disjoin _, (Closure.Reflexive.left.absorption &b &smaller)).
        }
        ipso (conversion.retraction.negative &q &bounded).
    - simpl Bin.Signed.divide in |- *.
      ipso &origin.
    - let proof r := conversion.boundedness.positive &x &p &t.
      lemma b : ((p /. &d) <= p)%nat0_fast.
      {
        mutatis mutandis in |- *.
        ipso (Nat0.division.quotient.boundedness _ _).
      }
      simpl Bin.Signed.divide in |- *.
      ipso
        (conversion.retraction.nonnegative (p /. &d)%nat0_fast
          (Closure.Reflexive.left.absorption &b &r)).
  }
  simpl divide in |- *.
  leibniz &e in |- *.
  simpl Option.map in |- *.
  leibniz &fits in |- *.
  quod idem est.
Qed.

(* Signed.Theory.conversion.division.negative *)
Theorem negative
  : forall (x : T) (y : T) (d : Nat.Fast),
      convert.into.bin.signed y = Bin.Signed.Negative d
      -> ~ (convert.into.bin.signed x = (Bin.Signed.Negative half) /\ d = Nat.Fast.Unity)
      -> Option.map convert.into.bin.signed (x /. y)%signed = Some (Bin.Signed.negate (x /. d)%b).
Proof.
  intros x y d e h.
  lemma origin : convert.into.bin.signed (convert.from.bin.signed 0%b) = 0%b.
  {
    lemma nothing : (0 < half)%nat0_fast.
    {
      simpl Nat0.Fast.LessThan in |- *.
      exists half.
      quod idem est.
    }
    let proof r := conversion.retraction.nonnegative 0%nat0_fast &nothing.
    simpl Bin.Signed.convert.from.nat0.fast in &r.
    ipso &r.
  }
  lemma fits : convert.into.bin.signed (convert.from.bin.signed (Bin.Signed.negate (x /. &d)%b)) = Bin.Signed.negate (x /. &d)%b.
  {
    match (convert.into.bin.signed &x) with | Negative p | Zero | Positive p end |- t.
    - let proof r := conversion.boundedness.negative &x &p &t.
      lemma below : ((p /. &d) < half)%nat0_fast.
      {
        match &r with | same | smaller end.
        - match &d with | Unity | AppendZero d' | AppendOne d' end.
          + let proof g := congru Nat0.Fast.convert.into.nat.fast, &same.
            simpl Nat0.Fast.convert.into.nat.fast in &g.
            let proof k := Option.some.injectivity &g.
            leibniz &k in &h.
            ex
              (&h
                (conjoin
                  (refl (Bin.Signed.Negative half)),
                  (refl Nat.Fast.Unity)))
              quodlibet.
          + lemma differ : ~ (Nat.Fast.convert.into.nat (&d' :: 0)%nat_fast = Nat.One).
            {
              intro k.
              lemma both
                : Nat.Fast.convert.into.nat (&d' :: 0)%nat_fast
                  = Nat.Fast.convert.into.nat Nat.Fast.Unity.
              {
                leibniz &k in |- *.
                quod idem est.
              }
              let proof j := Nat.Fast.conversion.injectivity &both.
              ex &j quodlibet.
            }
            leibniz <- &same in |- *.
            mutatis mutandis in |- *.
            ipso (Nat0.division.quotient.strict.boundedness _ _ &differ).
          + lemma differ : ~ (Nat.Fast.convert.into.nat (&d' :: 1)%nat_fast = Nat.One).
            {
              intro k.
              lemma both
                : Nat.Fast.convert.into.nat (&d' :: 1)%nat_fast
                  = Nat.Fast.convert.into.nat Nat.Fast.Unity.
              {
                leibniz &k in |- *.
                quod idem est.
              }
              let proof j := Nat.Fast.conversion.injectivity &both.
              ex &j quodlibet.
            }
            leibniz <- &same in |- *.
            mutatis mutandis in |- *.
            ipso (Nat0.division.quotient.strict.boundedness _ _ &differ).
        - mutatis mutandis in &smaller |- *.
          ipso
            (Closure.Reflexive.left.absorption
              (Nat0.division.quotient.boundedness _ _) &smaller).
      }
      simpl Bin.Signed.divide in |- *.
      lemma involution
        : Bin.Signed.negate
            (Bin.Signed.negate (Bin.Signed.convert.from.nat0.fast (p /. d)%nat0_fast))
          = Bin.Signed.convert.from.nat0.fast (p /. d)%nat0_fast.
      {
        mutatis mutandis in |- *.
        ipso (Integer.negation.involution _).
      }
      leibniz &involution in |- *.
      ipso (conversion.retraction.nonnegative (p /. &d)%nat0_fast &below).
    - simpl Bin.Signed.divide, Bin.Signed.negate in |- *.
      ipso &origin.
    - let proof r := conversion.boundedness.positive &x &p &t.
      lemma b : ((p /. &d) <= p)%nat0_fast.
      {
        mutatis mutandis in |- *.
        ipso (Nat0.division.quotient.boundedness _ _).
      }
      simpl Bin.Signed.divide in |- *.
      match ((p /. &d)%nat0_fast) with | Zero | Positive q end |- f.
      + simpl Bin.Signed.convert.from.nat0.fast, Bin.Signed.negate in |- *.
        ipso &origin.
      + simpl Bin.Signed.convert.from.nat0.fast, Bin.Signed.negate in |- *.
        lemma bounded : (q <= half)%nat0_fast.
        {
          simpl Nat0.Fast.LessThanOrEqualTo in |- *.
          ipso (disjoin _, (Closure.Reflexive.left.absorption &b &r)).
        }
        ipso (conversion.retraction.negative &q &bounded).
  }
  simpl divide in |- *.
  leibniz &e in |- *.
  simpl Option.map in |- *.
  leibniz &fits in |- *.
  quod idem est.
Qed.

End division. (* Signed.Theory.conversion.division *)

Module modulo. (* Signed.Theory.conversion.modulo *)

(* A remainder by a divisor no larger than [half] fits the width. *)
(* Signed.Theory.conversion.modulo.remainder_fitting *)
Local Lemma remainder_fitting
  : forall (x : T) (d : Nat.Fast),
      (d <= half)%nat0_fast
      -> convert.into.bin.signed (convert.from.bin.signed (x %. d)%b) = (x %. d)%b.
Proof.
  intros x d h.
  lemma origin : convert.into.bin.signed (convert.from.bin.signed 0%b) = 0%b.
  {
    lemma nothing : (0 < half)%nat0_fast.
    {
      simpl Nat0.Fast.LessThan in |- *.
      exists half.
      quod idem est.
    }
    let proof r := conversion.retraction.nonnegative 0%nat0_fast &nothing.
    simpl Bin.Signed.convert.from.nat0.fast in &r.
    ipso &r.
  }
  lemma under : forall (n : Nat0.Fast), ((n %. &d) < half)%nat0_fast.
  {
    intros n.
    lemma smaller : ((&n %. &d) < Nat0.Fast.Positive &d)%nat0_fast.
    {
      mutatis mutandis in |- *.
      ipso (Nat0.division.remainder.boundedness _ _).
    }
    ipso (Closure.Reflexive.right.absorption &smaller &h).
  }
  match (convert.into.bin.signed &x) with | Negative p | Zero | Positive p end |- t.
  - simpl Bin.Signed.modulo in |- *.
    let proof b := &under p.
    match ((p %. &d)%nat0_fast) with | Zero | Positive q end |- f.
    + simpl Bin.Signed.convert.from.nat0.fast, Bin.Signed.negate in |- *.
      ipso &origin.
    + simpl Bin.Signed.convert.from.nat0.fast, Bin.Signed.negate in |- *.
      lemma bounded : (q <= half)%nat0_fast.
      {
        simpl Nat0.Fast.LessThanOrEqualTo in |- *.
        ipso (disjoin _, &b).
      }
      ipso (conversion.retraction.negative &q &bounded).
  - simpl Bin.Signed.modulo in |- *.
    ipso &origin.
  - simpl Bin.Signed.modulo in |- *.
    ipso (conversion.retraction.nonnegative (p %. &d)%nat0_fast (&under p)).
Qed.

(* Signed.Theory.conversion.modulo.positive *)
Theorem positive
  : forall (x : T) (y : T) (d : Nat.Fast),
      convert.into.bin.signed y = Bin.Signed.Positive d -> Option.map convert.into.bin.signed (x %. y)%signed = Some (x %. d)%b.
Proof.
  intros x y d e.
  let proof r := conversion.boundedness.positive &y &d &e.
  lemma bounded : (d <= half)%nat0_fast.
  {
    simpl Nat0.Fast.LessThanOrEqualTo in |- *.
    ipso (disjoin _, &r).
  }
  simpl modulo in |- *.
  leibniz &e in |- *.
  simpl Option.map in |- *.
  leibniz (remainder_fitting &x &d &bounded) in |- *.
  quod idem est.
Qed.

(* Signed.Theory.conversion.modulo.negative *)
Theorem negative
  : forall (x : T) (y : T) (d : Nat.Fast),
      convert.into.bin.signed y = Bin.Signed.Negative d -> Option.map convert.into.bin.signed (x %. y)%signed = Some (x %. d)%b.
Proof.
  intros x y d e.
  simpl modulo in |- *.
  leibniz &e in |- *.
  simpl Option.map in |- *.
  leibniz (remainder_fitting &x &d (conversion.boundedness.negative &y &d &e)) in |- *.
  quod idem est.
Qed.

End modulo. (* Signed.Theory.conversion.modulo *)

Module bits. (* Signed.Theory.conversion.bits *)

(* Signed.Theory.conversion.bits.retraction *)
Theorem retraction : forall (a : W.Bits), convert.into.bits (convert.from.bits a) = a.
Proof.
  intros a.
  quod idem est.
Qed.

(* Signed.Theory.conversion.bits.section *)
Theorem section : forall (x : T), convert.from.bits (convert.into.bits x) = x.
Proof.
  intros x.
  match &x with | introduction a end.
  quod idem est.
Qed.

End bits. (* Signed.Theory.conversion.bits *)

(* Signed.Theory.conversion.comparison *)
Theorem comparison
  : forall (x : T) (y : T),
      compare x y = Bin.Signed.compare (convert.into.bin.signed x) (convert.into.bin.signed y).
Proof.
  intros x y.
  quod idem est.
Qed.

Module forward. (* Signed.Theory.conversion.forward *)

(* Signed.Theory.conversion.forward.specification *)
Theorem specification
  : forall (x : T),
      convert.into.bin.signed x
      = Bin.Signed.sub.nat0.fast (reinterpret.unsigned x)
          (Nat0.Fast.Positive modulus * Bit.convert.into.nat0.fast (bit.sign x))%nat0_fast.
Proof.
  intro x.
  quod idem est.
Qed.

End forward. (* Signed.Theory.conversion.forward *)

Module backward. (* Signed.Theory.conversion.backward *)

(* Signed.Theory.conversion.backward.specification *)
Theorem specification
  : forall (z : Bin.Signed),
      convert.from.bin.signed z
      = add (convert.from.nat0.fast (Bin.Signed.ramp z))
          (negate (convert.from.nat0.fast (Bin.Signed.ramp (Bin.Signed.negate z)))).
Proof.
  intro z.
  quod idem est.
Qed.

End backward. (* Signed.Theory.conversion.backward *)

End conversion. (* Signed.Theory.conversion *)

Module order. (* Signed.Theory.order *)

Module strict. (* Signed.Theory.order.strict *)

(* Signed.Theory.order.strict.specification *)
Theorem specification
  : forall (x : T) (y : T),
      LessThan x y <-> Bin.Signed.LessThan (convert.into.bin.signed x) (convert.into.bin.signed y).
Proof.
  intros x y.
  divide et impera.
  - intro h.
    ipso &h.
  - intro h.
    ipso &h.
Qed.

(* Signed.Theory.order.strict.transitivity *)
Theorem transitivity
  : forall {x : T} {y : T} {z : T}, x < y -> y < z -> x < z.
Proof.
  intros x y z h1 h2.
  let proof g1 := modus aequans (order.strict.specification &x &y), &h1.
  let proof g2 := modus aequans (order.strict.specification &y &z), &h2.
  let proof facto := modus aequans (order.strict.specification &x &z),
    (Bin.Signed.order.strict.transitivity &g1 &g2).
  ipso facto.
Qed.

End strict. (* Signed.Theory.order.strict *)

(* Signed.Theory.order.specification *)
Theorem specification : forall (x : T) (y : T), x <= y <-> x = y \/ x < y.
Proof.
  intros x y.
  divide et impera.
  - intro h.
    ipso &h.
  - intro h.
    ipso &h.
Qed.

End order. (* Signed.Theory.order *)

Module flag. (* Signed.Theory.flag *)

Module addition. (* Signed.Theory.flag.addition *)

(* Signed.Theory.flag.addition.specification *)
Theorem specification
  : forall (x : T) (y : T),
      (pi_1 (add.with'.overflow x y))%prod
      = Bit.and (Bit.flip (Bit.xor (bit.sign x) (bit.sign y)))
          (Bit.xor (bit.sign (add x y)) (bit.sign x)).
Proof.
  intros x y.
  match &x with | introduction a end.
  match &y with | introduction b end.
  quod idem est.
Qed.

End addition. (* Signed.Theory.flag.addition *)

Module subtraction. (* Signed.Theory.flag.subtraction *)

(* Signed.Theory.flag.subtraction.specification *)
Theorem specification
  : forall (x : T) (y : T),
      (pi_1 (sub.with'.overflow x y))%prod
      = Bit.and (Bit.xor (bit.sign x) (bit.sign y)) (Bit.xor (bit.sign (sub x y)) (bit.sign x)).
Proof.
  intros x y.
  match &x with | introduction a end.
  match &y with | introduction b end.
  quod idem est.
Qed.

End subtraction. (* Signed.Theory.flag.subtraction *)

Module multiplication. (* Signed.Theory.flag.multiplication *)

(* Signed.Theory.flag.multiplication.specification *)
Theorem specification
  : forall (x : T) (y : T),
      mul.with'.overflow x y
      = (match Bin.Signed.compare (convert.into.bin.signed x * convert.into.bin.signed y)%b (convert.into.bin.signed Min) with
        | Comparison.Less    => 1%bit
        | Comparison.Equal   => 0%bit
        | Comparison.Greater =>
            match Bin.Signed.compare (convert.into.bin.signed x * convert.into.bin.signed y)%b (convert.into.bin.signed Max) with
            | Comparison.Less    => 0%bit
            | Comparison.Equal   => 0%bit
            | Comparison.Greater => 1%bit
            end
        end,
        mul x y)%prod.
Proof.
  intros x y.
  quod idem est.
Qed.

End multiplication. (* Signed.Theory.flag.multiplication *)

End flag. (* Signed.Theory.flag *)

Module minimum. (* Signed.Theory.minimum *)

(* [Min] is read without a sign as [half], and its top bit is set. *)
(* Signed.Theory.minimum.specification *)
Theorem specification : convert.into.bin.signed Min = Bin.Signed.Negative half.
Proof.
  lemma value : reinterpret.unsigned Min = Nat0.Fast.Positive half.
  {
    let proof read
      : W.convert.into.nat0.fast (W.convert.from.nat0.fast (Nat0.Fast.Positive half))
        = (Nat0.Fast.Positive half %. modulus)%nat0_fast
      := W.conversion.reduction (Nat0.Fast.Positive half).
    leibniz
      (Modular.remainder.identity (Nat0.Fast.Positive half) modulus half_boundedness)
      in &read.
    ipso &read.
  }
  lemma top : bit.sign Min = 1%bit.
  {
    match (bit.sign Min) with | Zero | One end |- s.
    - let proof small := reinterpretation.sign.clear Min &s.
      leibniz &value in &small.
      mutatis mutandis in &small.
      ex (Nat0.order.strict.irreflexivity _ &small) quodlibet.
    - quod idem est.
  }
  simpl convert.into.bin.signed in |- *.
  leibniz &value, &top, modulus_unit in |- *.
  ipso
    (conversion.difference_nat0_invariance
      (Nat0.Fast.Positive half) (Nat0.Fast.Positive modulus)
      0%nat0_fast (Nat0.Fast.Positive half) half_doubling).
Qed.

(* Signed.Theory.minimum.negation *)
Theorem negation : negate Min = Min.
Proof.
  lemma value : reinterpret.unsigned Min = Nat0.Fast.Positive half.
  {
    let proof read
      : W.convert.into.nat0.fast (W.convert.from.nat0.fast (Nat0.Fast.Positive half))
        = (Nat0.Fast.Positive half %. modulus)%nat0_fast
      := W.conversion.reduction (Nat0.Fast.Positive half).
    leibniz
      (Modular.remainder.identity (Nat0.Fast.Positive half) modulus half_boundedness)
      in &read.
    ipso &read.
  }
  lemma doubled : Min + Min = Zero.
  {
    lemma facto : reinterpret.unsigned (Min + Min) = reinterpret.unsigned Zero.
    {
      leibniz
        (reinterpretation.addition Min Min), &value, half_doubling, reinterpretation.zero
        in |- *.
      ipso modulus_remainder.
    }
    ipso (reinterpretation.injectivity &facto).
  }
  match (addition.identity (- Min)) with | _ right end.
  match (addition.inverse Min) with | left _ end.
  match (addition.identity Min) with | unit _ end.
  leibniz
    <- &right,
    <- &doubled,
    <- (addition.associativity (- Min) Min Min),
    &left,
    &unit
    in |- *.
  quod idem est.
Qed.

End minimum. (* Signed.Theory.minimum *)

Module maximum. (* Signed.Theory.maximum *)

(* [Max] is read without a sign as one below [half], and its top bit is
 * clear.
 *)
(* Signed.Theory.maximum.reading *)
Local Lemma reading
  : convert.into.bin.signed Max
    = Bin.Signed.sub.nat0.fast
        (Nat0.Fast.sub.saturating (Nat0.Fast.Positive half) 1%nat0_fast) 0%nat0_fast.
Proof.
  match (Modular.predecessor.specification half) with | below sum end.
  lemma value
    : reinterpret.unsigned Max
      = Nat0.Fast.sub.saturating (Nat0.Fast.Positive half) 1%nat0_fast.
  {
    let proof read
      : W.convert.into.nat0.fast
          (W.convert.from.nat0.fast
            (Nat0.Fast.sub.saturating (Nat0.Fast.Positive half) 1%nat0_fast))
        = (Nat0.Fast.sub.saturating (Nat0.Fast.Positive half) 1 %. modulus)%nat0_fast
      := W.conversion.reduction
           (Nat0.Fast.sub.saturating (Nat0.Fast.Positive half) 1%nat0_fast).
    leibniz
      (Modular.remainder.identity _ modulus
        (Nat0.Fast.order.strict.transitivity &below half_boundedness))
      in &read.
    ipso &read.
  }
  lemma clear : bit.sign Max = 0%bit.
  {
    match (bit.sign Max) with | Zero | One end |- s.
    - quod idem est.
    - let proof big := reinterpretation.sign.set Max &s.
      leibniz &value in &big.
      mutatis mutandis in &big, &below.
      ex
        (Nat0.order.strict.irreflexivity _ (Closure.Reflexive.right.absorption &below &big))
        quodlibet.
  }
  simpl convert.into.bin.signed in |- *.
  leibniz &value, &clear in |- *.
  quod idem est.
Qed.

(* Signed.Theory.maximum.specification *)
Theorem specification : (convert.into.bin.signed Max + 1 = Bin.Signed.Positive half)%b.
Proof.
  match (Modular.predecessor.specification half) with | below sum end.
  let proof joined
    := conversion.difference_nat0_additivity
         (Nat0.Fast.sub.saturating (Nat0.Fast.Positive half) 1%nat0_fast) 0%nat0_fast
         1%nat0_fast 0%nat0_fast.
  leibniz &sum in &joined.
  leibniz maximum.reading in |- *.
  ipso &joined.
Qed.

(* Signed.Theory.maximum.positivity *)
Theorem positivity : (0 < convert.into.bin.signed Max)%b.
Proof.
  match (Modular.predecessor.specification half) with | below sum end.
  leibniz maximum.reading in |- *.
  match (Nat0.Fast.sub.saturating (Nat0.Fast.Positive half) 1%nat0_fast) with
  | Zero | Positive q end |- e.
  - let proof one : (1 < Nat0.Fast.Positive half)%nat0_fast := W.half.exceedance.
    leibniz <- &sum in &one.
    mutatis mutandis in &one.
    ex (Nat0.order.strict.irreflexivity _ &one) quodlibet.
  - simpl Bin.Signed.LessThan in |- *.
    exists &q.
    quod idem est.
Qed.

End maximum. (* Signed.Theory.maximum *)

Module one. (* Signed.Theory.one *)

(* Signed.Theory.one.specification *)
Theorem specification : convert.into.bin.signed One = 1%b.
Proof.
  lemma clear : bit.sign One = 0%bit.
  {
    match (bit.sign One) with | Zero | One end |- s.
    - quod idem est.
    - let proof big := reinterpretation.sign.set One &s.
      let proof small := W.half.exceedance.
      leibniz reinterpretation.one in &big.
      mutatis mutandis in &big, &small.
      ex
        (Nat0.order.strict.irreflexivity _ (Closure.Reflexive.right.absorption &small &big))
        quodlibet.
  }
  simpl convert.into.bin.signed in |- *.
  leibniz reinterpretation.one, &clear in |- *.
  quod idem est.
Qed.

End one. (* Signed.Theory.one *)

Module modulus. (* Signed.Theory.modulus *)

(* Signed.Theory.modulus.specification *)
Theorem specification
  : (Bin.Signed.Positive modulus = Bin.Signed.Positive half + Bin.Signed.Positive half)%b.
Proof.
  ipso (congru Bin.Signed.Positive, W.modulus.specification).
Qed.

(* Signed.Theory.modulus.wrapping *)
Theorem wrapping : convert.from.bin.signed (Bin.Signed.Positive modulus) = Zero.
Proof.
  lemma vanishing : convert.from.nat0.fast (Nat0.Fast.Positive modulus) = Zero.
  {
    lemma facto
      : reinterpret.unsigned (convert.from.nat0.fast (Nat0.Fast.Positive modulus))
        = reinterpret.unsigned Zero.
    {
      leibniz
        (reinterpretation.reduction (Nat0.Fast.Positive modulus)), reinterpretation.zero
        in |- *.
      ipso modulus_remainder.
    }
    ipso (reinterpretation.injectivity &facto).
  }
  let proof through := conversion.bin.signed.nonnegative (Nat0.Fast.Positive modulus).
  leibniz &vanishing in &through.
  ipso &through.
Qed.

End modulus. (* Signed.Theory.modulus *)

Module beyond. (* Signed.Theory.beyond *)

(* Signed.Theory.beyond.specification *)
Theorem specification
  : (Bin.Signed.Positive beyond = Bin.Signed.Positive modulus + Bin.Signed.Positive half)%b.
Proof.
  ipso (congru Bin.Signed.Positive, W.beyond.specification).
Qed.

End beyond. (* Signed.Theory.beyond *)

(* A value is fixed by its [Bin.Signed] reading. *)
(* Signed.Theory.injectivity *)
Lemma injectivity : forall {x : T} {y : T}, convert.into.bin.signed x = convert.into.bin.signed y -> x = y.
Proof.
  intros x y e.
  leibniz <- (conversion.section &x), <- (conversion.section &y), &e in |- *.
  quod idem est.
Qed.

(* The least value is at most the greatest. *)
(* Signed.Theory.ordered *)
Lemma ordered : (Bin.Signed.Negative half <= convert.into.bin.signed Max)%b.
Proof.
  let proof positive := maximum.positivity.
  mutatis mutandis in &positive |- *.
  ipso (disjoin _, (Integer.order.strict.transitivity (Integer.order.sign.negativity _) &positive)).
Qed.

(* [- (- x)] is [- (- x) + (- x + x)], and the first two add up to zero. *)
(* Signed.Theory.involution *)
Lemma involution : forall (x : T), (- (- x)) = x.
Proof.
  intro x.
  match (addition.identity (- (- &x))) with | _ i end.
  leibniz <- &i in |- *.
  match (addition.inverse &x) with | l _ end.
  leibniz <- &l in |- *.
  leibniz <- (addition.associativity (- (- &x)) (- &x) &x) in |- *.
  match (addition.inverse (- &x)) with | cancel _ end.
  leibniz &cancel in |- *.
  match (addition.identity &x) with | z _ end.
  ipso &z.
Qed.

(* Both sides have the unsigned reading [(m * n) %. modulus]. *)
(* Signed.Theory.multiplicativity *)
Lemma multiplicativity
  : forall (m : Nat0.Fast) (n : Nat0.Fast),
      convert.from.nat0.fast (m * n)%nat0_fast
      = convert.from.nat0.fast m * convert.from.nat0.fast n.
Proof.
  intros m n.
  lemma facto
    : reinterpret.unsigned (convert.from.nat0.fast (m * n)%nat0_fast)
      = reinterpret.unsigned (convert.from.nat0.fast m * convert.from.nat0.fast n).
  {
    leibniz
      (reinterpretation.reduction (&m * &n)%nat0_fast),
      (reinterpretation.multiplication (convert.from.nat0.fast &m) (convert.from.nat0.fast &n)),
      (reinterpretation.reduction &m),
      (reinterpretation.reduction &n)
      in |- *.
    mutatis mutandis in |- *.
    leibniz
      (Nat0.modulo.product.left.absorption
        (Nat0.Fast.convert.into.nat0 &m)
        (Nat0.Fast.convert.into.nat0 &n %. Nat.Fast.convert.into.nat modulus)%n0
        (Nat.Fast.convert.into.nat modulus)),
      (Nat0.modulo.product.right.absorption
        (Nat0.Fast.convert.into.nat0 &m) (Nat0.Fast.convert.into.nat0 &n)
        (Nat.Fast.convert.into.nat modulus))
      in |- *.
    quod idem est.
  }
  ipso (reinterpretation.injectivity &facto).
Qed.

Module bound. (* Signed.Theory.bound *)

(* The bounds of [conversion.boundedness.positive] and
 * [conversion.boundedness.negative], read in [Bin.Signed]'s order.
 *)
(* Signed.Theory.bound.range *)
Theorem range
  : forall (x : T), (Bin.Signed.Negative half <= convert.into.bin.signed x /\ convert.into.bin.signed x <= convert.into.bin.signed Max)%b.
Proof.
  intro x.
  match (convert.into.bin.signed &x) with | p | | p end |- e.
  - let proof b := conversion.boundedness.negative &x &p &e.
    divide et impera.
    + match &b with | same | smaller end.
      * lemma facto : half = p.
        {
          let proof facto := congru (fun (n : Nat0.Fast) .
            match n with
            | Nat0.Fast.Zero       => &p
            | Nat0.Fast.Positive q => q
            end), &same.
          ipso facto.
        }
        leibniz &facto in |- *.
        ipso (disjoin (refl (Bin.Signed.Negative &p)), _).
      * lemma facto : (Bin.Signed.Negative half < Bin.Signed.Negative p)%b.
        {
          mutatis mutandis in &smaller |- *.
          let proof lifted := modus aequans (Integer.order.embedding.preservation _ _), &smaller.
          ipso (modus aequans (Integer.order.negation.strict.reversal _ _), &lifted).
        }
        ipso (disjoin _, &facto).
    + let proof positive := maximum.positivity.
      mutatis mutandis in &positive |- *.
      ipso (disjoin _,
            (Integer.order.strict.transitivity (Integer.order.sign.negativity _) &positive)).
  - divide et impera.
    + mutatis mutandis in |- *.
      ipso (disjoin _, (Integer.order.sign.negativity _)).
    + ipso (disjoin _, maximum.positivity).
  - let proof b := conversion.boundedness.positive &x &p &e.
    divide et impera.
    + mutatis mutandis in |- *.
      ipso (disjoin _,
            (Integer.order.strict.transitivity
              (Integer.order.sign.negativity _) (Integer.order.sign.positivity _))).
    + lemma facto : (Bin.Signed.Positive p < convert.into.bin.signed Max + 1)%b.
      {
        leibniz maximum.specification in |- *.
        mutatis mutandis in &b |- *.
        ipso (modus aequans (Integer.order.embedding.preservation _ _), &b).
      }
      mutatis mutandis in &facto |- *.
      ipso (modus aequans (Integer.order.discreteness _ _), &facto).
Qed.

(* Signed.Theory.bound.lower *)
Theorem lower : forall (x : T), Min <= x.
Proof.
  intro x.
  match (bound.range &x) with | low _ end.
  match &low with | same | smaller end.
  - lemma facto : convert.into.bin.signed Min = convert.into.bin.signed x.
    {
      leibniz minimum.specification in |- *.
      ipso &same.
    }
    ipso (modus aequans (order.specification Min &x), (disjoin (injectivity &facto), _)).
  - lemma facto : Min < x.
    {
      leibniz <- minimum.specification in &smaller.
      ipso (modus aequans (order.strict.specification Min &x), &smaller).
    }
    ipso (modus aequans (order.specification Min &x), (disjoin _, &facto)).
Qed.

(* Signed.Theory.bound.upper *)
Theorem upper : forall (x : T), x <= Max.
Proof.
  intro x.
  match (bound.range &x) with | _ high end.
  match &high with | same | smaller end.
  - ipso (modus aequans (order.specification &x Max), (disjoin (injectivity &same), _)).
  - let proof facto := modus aequans (order.specification &x Max),
      (disjoin _, (modus aequans (order.strict.specification &x Max), &smaller)).
    ipso facto.
Qed.

End bound. (* Signed.Theory.bound *)

Module sign. (* Signed.Theory.sign *)

(* A clear sign bit leaves the reading the unsigned value itself. *)
(* Signed.Theory.sign.clear *)
Theorem clear : forall (x : T), bit.sign x = 0%bit -> (0 <= convert.into.bin.signed x)%b.
Proof.
  intros x s.
  leibniz (conversion.forward.specification &x), &s in |- *.
  lemma scaled : (Nat0.Fast.Positive modulus * Bit.convert.into.nat0.fast 0 = 0)%nat0_fast.
  {
    quod idem est.
  }
  leibniz &scaled in |- *.
  lemma facto
    : Bin.Signed.sub.nat0.fast (reinterpret.unsigned x) 0%nat0_fast
      = Bin.Signed.convert.from.nat0.fast (reinterpret.unsigned x).
  {
    match (reinterpret.unsigned &x) with | | p end; quod idem est.
  }
  leibniz &facto in |- *.
  mutatis mutandis in |- *.
  ipso (Integer.order.embedding.nonnegativity _).
Qed.

(* A set sign bit takes the modulus from an unsigned value below it. *)
(* Signed.Theory.sign.set *)
Theorem set : forall (x : T), bit.sign x = 1%bit -> (convert.into.bin.signed x < 0)%b.
Proof.
  intros x s.
  leibniz (conversion.forward.specification &x), &s in |- *.
  lemma whole
    : (Nat0.Fast.Positive modulus * Bit.convert.into.nat0.fast 1
      = Nat0.Fast.Positive modulus)%nat0_fast.
  {
    match (Nat0.Fast.multiplication.identity (Nat0.Fast.Positive modulus)) with | _ r end.
    ipso &r.
  }
  leibniz &whole in |- *.
  lemma split
    : forall (a : Nat0.Fast) (b : Nat0.Fast),
        Bin.Signed.sub.nat0.fast a b
        = (Bin.Signed.convert.from.nat0.fast a + Bin.Signed.negate (Bin.Signed.convert.from.nat0.fast b))%b.
  {
    intros a b.
    match &a with | | p end; match &b with | | q end;
      quod idem est.
  }
  leibniz (&split (reinterpret.unsigned &x) (Nat0.Fast.Positive modulus)) in |- *.
  let proof bound := reinterpretation.boundedness &x.
  mutatis mutandis in &bound |- *.
  let proof lifted := modus aequans (Integer.order.embedding.preservation _ _), &bound.
  let proof shifted :=
    Integer.order.subtraction.left.monotonicity
      (Integer.convert.from.nat0 (Nat0.Positive (Nat.Fast.convert.into.nat modulus))) _ _ &lifted.
  leibniz
    (subtraction_vanishing
      (Integer.convert.from.nat0 (Nat0.Positive (Nat.Fast.convert.into.nat modulus))))
    in &shifted.
  ipso &shifted.
Qed.

End sign. (* Signed.Theory.sign *)

Module wrapping. (* Signed.Theory.wrapping *)

(* [Bin.Signed.add] is the difference of the summed positive parts and the
 * summed negative parts, and [convert.from.bin.signed] carries a difference and
 * a sum over; what is left is regrouping the four parts.
 *)
(* Signed.Theory.wrapping.additivity *)
Theorem additivity
  : forall (a : Bin.Signed) (b : Bin.Signed), convert.from.bin.signed (a + b)%b = convert.from.bin.signed a + convert.from.bin.signed b.
Proof.
  intros a b.
  lemma inverted : forall (c : T) (d : T), (- (c + d)) = - c + - d.
  {
    intros c d.
    lemma undone : (c + d) + (- c + - d) = Zero.
    {
      leibniz
        (addition.commutativity (- &c) (- &d)),
        (addition.associativity &c &d (- &d + - &c)),
        <- (addition.associativity &d (- &d) (- &c))
        in |- *.
      match (addition.inverse &d) with | _ right_d end.
      match (addition.identity (- &c)) with | left_c _ end.
      match (addition.inverse &c) with | _ right_c end.
      leibniz &right_d, &left_c, &right_c in |- *.
      quod idem est.
    }
    match (addition.identity (- (&c + &d))) with | _ plus_zero end.
    leibniz <- &plus_zero, <- &undone in |- *.
    leibniz <- (addition.associativity (- (&c + &d)) (&c + &d) (- &c + - &d)) in |- *.
    match (addition.inverse (&c + &d)) with | left_inverse _ end.
    match (addition.identity (- &c + - &d)) with | left_identity _ end.
    leibniz &left_inverse, &left_identity in |- *.
    quod idem est.
  }
  simpl Bin.Signed.add in |- *.
  leibniz
    (conversion.difference
      (Bin.Signed.ramp &a + Bin.Signed.ramp &b)%nat0_fast
      (Bin.Signed.ramp (Bin.Signed.negate &a) + Bin.Signed.ramp (Bin.Signed.negate &b))%nat0_fast),
    (reinterpretation.reduction.additivity (Bin.Signed.ramp &a) (Bin.Signed.ramp &b)),
    (reinterpretation.reduction.additivity (Bin.Signed.ramp (Bin.Signed.negate &a)) (Bin.Signed.ramp (Bin.Signed.negate &b)))
    in |- *.
  leibniz
    (&inverted
      (convert.from.nat0.fast (Bin.Signed.ramp (Bin.Signed.negate &a)))
      (convert.from.nat0.fast (Bin.Signed.ramp (Bin.Signed.negate &b))))
    in |- *.
  leibniz
    (conversion.backward.specification &a),
    (conversion.backward.specification &b)
    in |- *.
  let pa := convert.from.nat0.fast (Bin.Signed.ramp &a) in |- *.
  let pb := convert.from.nat0.fast (Bin.Signed.ramp &b) in |- *.
  let na := (- convert.from.nat0.fast (Bin.Signed.ramp (Bin.Signed.negate &a))) in |- *.
  let nb := (- convert.from.nat0.fast (Bin.Signed.ramp (Bin.Signed.negate &b))) in |- *.
  leibniz
    (addition.associativity &pa &pb (&na + &nb)),
    <- (addition.associativity &pb &na &nb),
    (addition.commutativity &pb &na),
    (addition.associativity &na &pb &nb),
    <- (addition.associativity &pa &na (&pb + &nb))
    in |- *.
  quod idem est.
Qed.

(* [convert.from.bin.signed a] plus [convert.from.bin.signed (- a)] is
 * [convert.from.bin.signed 0], so the second is the inverse of the first.
 *)
(* Signed.Theory.wrapping.negation *)
Theorem negation : forall (a : Bin.Signed), convert.from.bin.signed (Bin.Signed.negate a) = - convert.from.bin.signed a.
Proof.
  intro a.
  lemma zero : convert.from.bin.signed a + convert.from.bin.signed (Bin.Signed.negate a) = Zero.
  {
    match (Bin.Signed.addition.inverse &a) with | _ cancel end.
    leibniz
      <- (wrapping.additivity &a (Bin.Signed.negate &a)),
      &cancel,
      (conversion.backward.specification 0%b)
      in |- *.
    lemma origin : convert.from.nat0.fast (Bin.Signed.ramp 0%b) = Zero.
    {
      ipso reinterpretation.reduction.zero.
    }
    lemma negated_origin : convert.from.nat0.fast (Bin.Signed.ramp (Bin.Signed.negate 0%b)) = Zero.
    {
      ipso reinterpretation.reduction.zero.
    }
    leibniz &origin, &negated_origin in |- *.
    match (addition.inverse Zero) with | _ right_inverse end.
    ipso &right_inverse.
  }
  match (addition.identity (convert.from.bin.signed (Bin.Signed.negate &a))) with | left_identity _ end.
  match (addition.inverse (convert.from.bin.signed &a)) with | left_inverse _ end.
  leibniz <- &left_identity, <- &left_inverse in |- *.
  leibniz
    (addition.associativity (- convert.from.bin.signed &a) (convert.from.bin.signed &a) (convert.from.bin.signed (Bin.Signed.negate &a))),
    &zero
    in |- *.
  match (addition.identity (- convert.from.bin.signed &a)) with | _ right_identity end.
  ipso &right_identity.
Qed.

(* Signed.Theory.wrapping.summation *)
Theorem summation
  : forall (x : T) (y : T), x + y = convert.from.bin.signed (convert.into.bin.signed x + convert.into.bin.signed y)%b.
Proof.
  intros x y.
  leibniz
    (wrapping.additivity (convert.into.bin.signed &x) (convert.into.bin.signed &y)),
    (conversion.section &x),
    (conversion.section &y)
    in |- *.
  quod idem est.
Qed.

(* Signed.Theory.wrapping.difference *)
Theorem difference
  : forall (x : T) (y : T), x - y = convert.from.bin.signed (convert.into.bin.signed x - convert.into.bin.signed y)%b.
Proof.
  intros x y.
  leibniz (subtraction.specification &x &y) in |- *.
  simpl Bin.Signed.sub in |- *.
  leibniz
    (wrapping.additivity (convert.into.bin.signed &x) (Bin.Signed.negate (convert.into.bin.signed &y))),
    (wrapping.negation (convert.into.bin.signed &y)),
    (conversion.section &x),
    (conversion.section &y)
    in |- *.
  quod idem est.
Qed.

(* By the signs of [a] and [b]: [convert.from.bin.signed] of a positive [p] is
 * [convert.from.nat0.fast p] and of a negative one its negation, [mul] takes
 * the signs out as [Bin.Signed.mul] does, and [convert.from.nat0.fast] is
 * multiplicative.
 *)
(* Signed.Theory.wrapping.multiplicativity *)
Theorem multiplicativity
  : forall (a : Bin.Signed) (b : Bin.Signed), convert.from.bin.signed (a * b)%b = convert.from.bin.signed a * convert.from.bin.signed b.
Proof.
  intros a b.
  lemma negated : - Zero = Zero.
  {
    match (addition.identity (- Zero)) with | left_identity _ end.
    match (addition.inverse Zero) with | _ right_inverse end.
    leibniz <- &left_identity in |- *.
    ipso &right_inverse.
  }
  lemma positive
    : forall (p : Nat.Fast),
        convert.from.bin.signed (Bin.Signed.Positive p) = convert.from.nat0.fast (Nat0.Fast.Positive p).
  {
    intro p.
    leibniz (conversion.backward.specification (Bin.Signed.Positive &p)) in |- *.
    lemma vanishing : convert.from.nat0.fast (Bin.Signed.ramp (Bin.Signed.negate (Bin.Signed.Positive &p))) = Zero.
    {
      ipso reinterpretation.reduction.zero.
    }
    leibniz &vanishing, &negated in |- *.
    match (addition.identity (convert.from.nat0.fast (Bin.Signed.ramp (Bin.Signed.Positive &p)))) with | _ i end.
    leibniz &i in |- *.
    quod idem est.
  }
  lemma negative
    : forall (p : Nat.Fast),
        convert.from.bin.signed (Bin.Signed.Negative p) = - convert.from.nat0.fast (Nat0.Fast.Positive p).
  {
    intro p.
    leibniz (conversion.backward.specification (Bin.Signed.Negative &p)) in |- *.
    lemma vanishing : convert.from.nat0.fast (Bin.Signed.ramp (Bin.Signed.Negative &p)) = Zero.
    {
      ipso reinterpretation.reduction.zero.
    }
    leibniz &vanishing in |- *.
    match (addition.identity (- convert.from.nat0.fast (Bin.Signed.ramp (Bin.Signed.negate (Bin.Signed.Negative &p)))))
      with | i _ end.
    leibniz &i in |- *.
    quod idem est.
  }
  lemma zero : convert.from.bin.signed 0%b = Zero.
  {
    leibniz (conversion.backward.specification 0%b) in |- *.
    lemma vanishing : convert.from.nat0.fast (Bin.Signed.ramp 0%b) = Zero.
    {
      ipso reinterpretation.reduction.zero.
    }
    lemma vanished : convert.from.nat0.fast (Bin.Signed.ramp (Bin.Signed.negate 0%b)) = Zero.
    {
      ipso reinterpretation.reduction.zero.
    }
    leibniz &vanishing, &vanished, &negated in |- *.
    match (addition.identity Zero) with | i _ end.
    ipso &i.
  }
  lemma product
    : forall (p : Nat.Fast) (q : Nat.Fast),
        convert.from.nat0.fast (Nat0.Fast.Positive (p * q)%nat_fast)
        = convert.from.nat0.fast (Nat0.Fast.Positive p)
          * convert.from.nat0.fast (Nat0.Fast.Positive q).
  {
    intros p q.
    ipso (multiplicativity (Nat0.Fast.Positive &p) (Nat0.Fast.Positive &q)).
  }
  match &a with | p | | p end.
  - match &b with | q | | q end.
    + let proof e
        : convert.from.bin.signed (Bin.Signed.Negative &p * Bin.Signed.Negative &q)%b
          = convert.from.nat0.fast (Nat0.Fast.Positive (&p * &q)%nat_fast)
        := &positive (&p * &q)%nat_fast.
      leibniz
        &e,
        (&negative &p),
        (&negative &q),
        (multiplication.left.negation
          (convert.from.nat0.fast (Nat0.Fast.Positive &p))
          (- convert.from.nat0.fast (Nat0.Fast.Positive &q))),
        (multiplication.right.negation
          (convert.from.nat0.fast (Nat0.Fast.Positive &p))
          (convert.from.nat0.fast (Nat0.Fast.Positive &q))),
        (involution
          (convert.from.nat0.fast (Nat0.Fast.Positive &p)
            * convert.from.nat0.fast (Nat0.Fast.Positive &q))),
        (&product &p &q)
        in |- *.
      quod idem est.
    + let proof e : convert.from.bin.signed (Bin.Signed.Negative &p * 0)%b = Zero := &zero.
      match (multiplication.annihilation (- convert.from.nat0.fast (Nat0.Fast.Positive &p)))
        with | _ r end.
      leibniz &e, (&negative &p), &zero, &r in |- *.
      quod idem est.
    + let proof e
        : convert.from.bin.signed (Bin.Signed.Negative &p * Bin.Signed.Positive &q)%b
          = - convert.from.nat0.fast (Nat0.Fast.Positive (&p * &q)%nat_fast)
        := &negative (&p * &q)%nat_fast.
      leibniz
        &e,
        (&negative &p),
        (&positive &q),
        (multiplication.left.negation
          (convert.from.nat0.fast (Nat0.Fast.Positive &p))
          (convert.from.nat0.fast (Nat0.Fast.Positive &q))),
        (&product &p &q)
        in |- *.
      quod idem est.
  - let proof e : convert.from.bin.signed (0 * &b)%b = Zero := &zero.
    match (multiplication.annihilation (convert.from.bin.signed &b)) with | l _ end.
    leibniz &e, &zero, &l in |- *.
    quod idem est.
  - match &b with | q | | q end.
    + let proof e
        : convert.from.bin.signed (Bin.Signed.Positive &p * Bin.Signed.Negative &q)%b
          = - convert.from.nat0.fast (Nat0.Fast.Positive (&p * &q)%nat_fast)
        := &negative (&p * &q)%nat_fast.
      leibniz
        &e,
        (&positive &p),
        (&negative &q),
        (multiplication.right.negation
          (convert.from.nat0.fast (Nat0.Fast.Positive &p))
          (convert.from.nat0.fast (Nat0.Fast.Positive &q))),
        (&product &p &q)
        in |- *.
      quod idem est.
    + let proof e : convert.from.bin.signed (Bin.Signed.Positive &p * 0)%b = Zero := &zero.
      match (multiplication.annihilation (convert.from.nat0.fast (Nat0.Fast.Positive &p)))
        with | _ r end.
      leibniz &e, (&positive &p), &zero, &r in |- *.
      quod idem est.
    + let proof e
        : convert.from.bin.signed (Bin.Signed.Positive &p * Bin.Signed.Positive &q)%b
          = convert.from.nat0.fast (Nat0.Fast.Positive (&p * &q)%nat_fast)
        := &positive (&p * &q)%nat_fast.
      leibniz &e, (&positive &p), (&positive &q), (&product &p &q) in |- *.
      quod idem est.
Qed.

(* [conversion.retraction.nonnegative] and [conversion.retraction.negative]
 * together, their bounds read in [Bin.Signed]'s order.
 *)
(* Signed.Theory.wrapping.retraction *)
Theorem retraction
  : forall (z : Bin.Signed),
      (Bin.Signed.Negative half <= z /\ z <= convert.into.bin.signed Max)%b -> convert.into.bin.signed (convert.from.bin.signed z) = z.
Proof.
  intros z h.
  match &h with | low high end.
  match &z with | p | | p end.
  - lemma b : (Nat0.Fast.Positive p <= Nat0.Fast.Positive half)%nat0_fast.
    {
      match &low with | same | smaller end.
      + lemma facto : half = p.
        {
          let proof facto := congru (fun (v : Bin.Signed) .
            match v with
            | Bin.Signed.Negative q => q
            | Bin.Signed.Zero       => &p
            | Bin.Signed.Positive q => q
            end), &same.
          ipso facto.
        }
        leibniz &facto in |- *.
        ipso (disjoin (refl (Nat0.Fast.Positive &p)), _).
      + mutatis mutandis in &smaller |- *.
        let proof reversed := modus aequans (Integer.order.negation.strict.reversal _ _), &smaller.
        ipso (disjoin _,
                (modus aequans
                  (Integer.order.embedding.preservation
                    (Nat0.Positive (Nat.Fast.convert.into.nat &p))
                    (Nat0.Positive (Nat.Fast.convert.into.nat half))),
                  &reversed)).
    }
    ipso (conversion.retraction.negative &p &b).
  - lemma small : (0 < Nat0.Fast.Positive half)%nat0_fast.
    {
      simpl Nat0.Fast.LessThan in |- *.
      exists half.
      quod idem est.
    }
    ipso (conversion.retraction.nonnegative 0%nat0_fast &small).
  - lemma small : (Nat0.Fast.Positive p < Nat0.Fast.Positive half)%nat0_fast.
    {
      lemma lifted : (Bin.Signed.Positive p < Bin.Signed.Positive half)%b.
      {
        leibniz <- maximum.specification in |- *.
        mutatis mutandis in &high |- *.
        ipso (modus aequans (Integer.order.discreteness _ _), &high).
      }
      mutatis mutandis in &lifted |- *.
      let proof facto := modus aequans
        (Integer.order.embedding.preservation
          (Nat0.Positive (Nat.Fast.convert.into.nat &p))
          (Nat0.Positive (Nat.Fast.convert.into.nat half))),
        &lifted.
      ipso facto.
    }
    ipso (conversion.retraction.nonnegative (Nat0.Fast.Positive &p) &small).
Qed.

(* [convert.from.bin.signed] of the modulus is [Zero], so shifting by the
 * modulus changes nothing that [convert.from.bin.signed] gives, and moves a
 * value just past either end back into range.
 *)
(* Signed.Theory.wrapping.upper *)
Theorem upper
  : forall (s : Bin.Signed),
      (convert.into.bin.signed Max < s /\ s < Bin.Signed.Positive beyond)%b
      -> convert.into.bin.signed (convert.from.bin.signed s) = (s - Bin.Signed.Positive modulus)%b.
Proof.
  intros s h.
  match &h with | above below end.
  lemma shifted : convert.from.bin.signed s = convert.from.bin.signed (s - Bin.Signed.Positive modulus)%b.
  {
    simpl Bin.Signed.sub in |- *.
    leibniz
      (wrapping.additivity &s (Bin.Signed.negate (Bin.Signed.Positive modulus))),
      (wrapping.negation (Bin.Signed.Positive modulus)),
      modulus.wrapping
      in |- *.
    lemma negated : - Zero = Zero.
    {
      match (addition.identity (- Zero)) with | left_identity _ end.
      match (addition.inverse Zero) with | _ right_inverse end.
      leibniz <- &left_identity in |- *.
      ipso &right_inverse.
    }
    leibniz &negated in |- *.
    match (addition.identity (convert.from.bin.signed &s)) with | _ right_identity end.
    ipso &right_identity.
  }
  (* [half - (half + half)] regrouped. *)
  lemma folded : (Bin.Signed.Positive half - Bin.Signed.Positive modulus = Bin.Signed.Negative half)%b.
  {
    leibniz modulus.specification in |- *.
    mutatis mutandis in |- *.
    let h := Integer.Positive (Nat.Fast.convert.into.nat half) in |- *.
    leibniz
      (Integer.subtraction.specification &h (&h + &h)%z),
      (Integer.negation.additivity &h &h),
      <- (Integer.addition.associativity &h (Integer.negate &h) (Integer.negate &h)),
      (Integer.addition.right.inverse &h),
      (Integer.addition.left.identity (Integer.negate &h))
      in |- *.
    quod idem est.
  }
  lemma low : (Bin.Signed.Negative half <= s - Bin.Signed.Positive modulus)%b.
  {
    lemma least : (convert.into.bin.signed Max + 1 <= s)%b.
    {
      mutatis mutandis in &above |- *.
      ipso (modus aequans (Integer.order.incrementation.specification _ _), &above).
    }
    leibniz maximum.specification in &least.
    match &least with | same | smaller end.
    + leibniz <- &same, &folded in |- *.
      ipso (disjoin (refl (Bin.Signed.Negative half)), _).
    + lemma lowered
        : (Bin.Signed.Positive half - Bin.Signed.Positive modulus
          < s - Bin.Signed.Positive modulus)%b.
      {
        mutatis mutandis in &smaller |- *.
        ipso (Integer.order.subtraction.left.monotonicity _ _ _ &smaller).
      }
      leibniz &folded in &lowered.
      ipso (disjoin _, &lowered).
  }
  (* [(modulus + half) - modulus] is [half]. *)
  lemma restored : (Bin.Signed.Positive beyond - Bin.Signed.Positive modulus = Bin.Signed.Positive half)%b.
  {
    leibniz
      beyond.specification,
      (Bin.Signed.addition.commutativity (Bin.Signed.Positive modulus) (Bin.Signed.Positive half))
      in |- *.
    mutatis mutandis in |- *.
    ipso (Integer.subtraction.inversion.addition _ _).
  }
  lemma high : (s - Bin.Signed.Positive modulus <= convert.into.bin.signed Max)%b.
  {
    lemma lowered
      : (s - Bin.Signed.Positive modulus
        < Bin.Signed.Positive beyond - Bin.Signed.Positive modulus)%b.
    {
      mutatis mutandis in &below |- *.
      ipso (Integer.order.subtraction.left.monotonicity _ _ _ &below).
    }
    leibniz &restored, <- maximum.specification in &lowered.
    mutatis mutandis in &lowered |- *.
    ipso (modus aequans (Integer.order.discreteness _ _), &lowered).
  }
  leibniz &shifted in |- *.
  ipso (wrapping.retraction (&s - Bin.Signed.Positive modulus)%b (conjoin &low, &high)).
Qed.

(* Signed.Theory.wrapping.lower *)
Theorem lower
  : forall (s : Bin.Signed),
      (s < Bin.Signed.Negative half /\ Bin.Signed.Negative beyond < s)%b
      -> convert.into.bin.signed (convert.from.bin.signed s) = (s + Bin.Signed.Positive modulus)%b.
Proof.
  intros s h.
  match &h with | below above end.
  lemma shifted : convert.from.bin.signed s = convert.from.bin.signed (s + Bin.Signed.Positive modulus)%b.
  {
    leibniz (wrapping.additivity &s (Bin.Signed.Positive modulus)), modulus.wrapping in |- *.
    match (addition.identity (convert.from.bin.signed &s)) with | _ right_identity end.
    ipso &right_identity.
  }
  (* [- (modulus + half) + modulus] regrouped. *)
  lemma folded
    : (Bin.Signed.negate (Bin.Signed.Positive beyond) + Bin.Signed.Positive modulus = Bin.Signed.Negative half)%b.
  {
    leibniz beyond.specification in |- *.
    mutatis mutandis in |- *.
    let m := Integer.Positive (Nat.Fast.convert.into.nat modulus) in |- *.
    let h := Integer.Positive (Nat.Fast.convert.into.nat half) in |- *.
    leibniz
      (Integer.negation.additivity &m &h),
      (Integer.addition.commutativity (Integer.negate &m) (Integer.negate &h)),
      (Integer.addition.associativity (Integer.negate &h) (Integer.negate &m) &m),
      (Integer.addition.left.inverse &m),
      (Integer.addition.right.identity (Integer.negate &h))
      in |- *.
    quod idem est.
  }
  lemma low : (Bin.Signed.Negative half <= s + Bin.Signed.Positive modulus)%b.
  {
    lemma raised
      : (Bin.Signed.Positive modulus + Bin.Signed.negate (Bin.Signed.Positive beyond)
        < Bin.Signed.Positive modulus + s)%b.
    {
      mutatis mutandis in &above |- *.
      ipso (Integer.addition.order.strict.monotonicity _ _ _ &above).
    }
    leibniz
      (Bin.Signed.addition.commutativity (Bin.Signed.Positive modulus) (Bin.Signed.negate (Bin.Signed.Positive beyond))),
      (Bin.Signed.addition.commutativity (Bin.Signed.Positive modulus) &s),
      &folded
      in &raised.
    ipso (disjoin _, &raised).
  }
  (* [- half + (half + half)] regrouped. *)
  lemma unfolded
    : (Bin.Signed.negate (Bin.Signed.Positive half) + Bin.Signed.Positive modulus = Bin.Signed.Positive half)%b.
  {
    match (Bin.Signed.addition.inverse (Bin.Signed.Positive half)) with | cancel _ end.
    match (Bin.Signed.addition.identity (Bin.Signed.Positive half)) with | vanishing _ end.
    leibniz
      modulus.specification,
      <- (Bin.Signed.addition.associativity (Bin.Signed.negate (Bin.Signed.Positive half)) (Bin.Signed.Positive half)
            (Bin.Signed.Positive half)),
      &cancel,
      &vanishing
      in |- *.
    quod idem est.
  }
  lemma high : (s + Bin.Signed.Positive modulus <= convert.into.bin.signed Max)%b.
  {
    lemma raised
      : (Bin.Signed.Positive modulus + s
        < Bin.Signed.Positive modulus + Bin.Signed.negate (Bin.Signed.Positive half))%b.
    {
      mutatis mutandis in &below |- *.
      ipso (Integer.addition.order.strict.monotonicity _ _ _ &below).
    }
    leibniz
      (Bin.Signed.addition.commutativity (Bin.Signed.Positive modulus) &s),
      (Bin.Signed.addition.commutativity (Bin.Signed.Positive modulus) (Bin.Signed.negate (Bin.Signed.Positive half))),
      &unfolded,
      <- maximum.specification
      in &raised.
    mutatis mutandis in &raised |- *.
    ipso (modus aequans (Integer.order.discreteness _ _), &raised).
  }
  leibniz &shifted in |- *.
  ipso (wrapping.retraction (&s + Bin.Signed.Positive modulus)%b (conjoin &low, &high)).
Qed.

End wrapping. (* Signed.Theory.wrapping *)

Module division. (* Signed.Theory.division *)

Module dividend. (* Signed.Theory.division.dividend *)

(* Signed.Theory.division.dividend.reconstruction *)
Theorem reconstruction
  : forall (x : T) (y : T) (q : T) (r : T),
      (x /. y)%signed = Some q -> (x %. y)%signed = Some r -> ((q * y) + r)%signed = x.
Proof.
  intros x y q r eq er.
  let proof s := conversion.section &y.
  match (convert.into.bin.signed &y) with | Negative d | Zero | Positive d end |- e.
  - simpl divide in &eq.
    leibniz &e in &eq.
    let proof quotient := Option.some.injectivity &eq.
    simpl modulo in &er.
    leibniz &e in &er.
    let proof remainder := Option.some.injectivity &er.
    lemma whole
      : forall (z : Bin.Signed) (m : Nat.Fast),
          ((Bin.Signed.negate (z /. m) * Bin.Signed.negate (Bin.Signed.Positive m)) + (z %. m) = z)%b.
    {
      intros z m.
      mutatis mutandis in |- *.
      let a := Bin.Signed.convert.into.integer &z in |- *.
      let n := Nat.Fast.convert.into.nat &m in |- *.
      euclid ((Integer.negate (&a /. &n) * Integer.negate (Integer.Positive &n)) + (&a %. &n))%z
        = (Integer.negate ((&a /. &n) * Integer.negate (Integer.Positive &n)) + (&a %. &n))%z
            per Integer.multiplication.left.negation
                  (&a /. &n)%z (Integer.negate (Integer.Positive &n))
        = (Integer.negate (Integer.negate ((&a /. &n) * Integer.Positive &n)) + (&a %. &n))%z
            per Integer.multiplication.right.negation (&a /. &n)%z (Integer.Positive &n)
        = (((&a /. &n) * Integer.Positive &n) + (&a %. &n))%z
            per Integer.negation.involution ((&a /. &n) * Integer.Positive &n)%z
        = &a
            per Integer.division.dividend.reconstruction &a &n.
    }
    euclid (&q * &y) + &r
      = (convert.from.bin.signed (Bin.Signed.negate (x /. &d)%b)
          * convert.from.bin.signed (Bin.Signed.Negative &d))
        + convert.from.bin.signed (x %. &d)%b
          per &quotient, &s, &remainder
      = convert.from.bin.signed (Bin.Signed.negate (x /. &d) * Bin.Signed.Negative &d)%b
        + convert.from.bin.signed (x %. &d)%b
          per wrapping.multiplicativity (Bin.Signed.negate (x /. &d))%b (Bin.Signed.Negative &d)
      = convert.from.bin.signed
          ((Bin.Signed.negate (x /. &d) * Bin.Signed.Negative &d) + (x %. &d))%b
          per wrapping.additivity
                (Bin.Signed.negate (x /. &d) * Bin.Signed.Negative &d)%b
                (x %. &d)%b
      = convert.from.bin.signed
          ((Bin.Signed.negate (x /. &d) * Bin.Signed.negate (Bin.Signed.Positive &d)) + (x %. &d))%b
          per definitionem
      = convert.from.bin.signed (convert.into.bin.signed &x)
          per &whole (convert.into.bin.signed &x) &d
      = &x
          per conversion.section &x.
  - lemma nothing : (x /. y)%signed = None.
    {
      simpl divide in |- *.
      leibniz &e in |- *.
      quod idem est.
    }
    leibniz &nothing in &eq.
    ex &eq quodlibet.
  - simpl divide in &eq.
    leibniz &e in &eq.
    let proof quotient := Option.some.injectivity &eq.
    simpl modulo in &er.
    leibniz &e in &er.
    let proof remainder := Option.some.injectivity &er.
    lemma whole
      : forall (z : Bin.Signed) (m : Nat.Fast),
          (((z /. m) * Bin.Signed.Positive m) + (z %. m) = z)%b.
    {
      intros z m.
      mutatis mutandis in |- *.
      ipso (Integer.division.dividend.reconstruction _ _).
    }
    euclid (&q * &y) + &r
      = (convert.from.bin.signed (x /. &d)%b * convert.from.bin.signed (Bin.Signed.Positive &d))
        + convert.from.bin.signed (x %. &d)%b
          per &quotient, &s, &remainder
      = convert.from.bin.signed ((x /. &d) * Bin.Signed.Positive &d)%b
        + convert.from.bin.signed (x %. &d)%b
          per wrapping.multiplicativity (x /. &d)%b (Bin.Signed.Positive &d)
      = convert.from.bin.signed (((x /. &d) * Bin.Signed.Positive &d) + (x %. &d))%b
          per wrapping.additivity ((x /. &d) * Bin.Signed.Positive &d)%b (x %. &d)%b
      = convert.from.bin.signed (convert.into.bin.signed &x)
          per &whole (convert.into.bin.signed &x) &d
      = &x
          per conversion.section &x.
Qed.

End dividend. (* Signed.Theory.division.dividend *)

End division. (* Signed.Theory.division *)

Module overflow. (* Signed.Theory.overflow *)

Module addition. (* Signed.Theory.overflow.addition *)

(* Clear flag: the sum is [convert.into.bin.signed (add x y)], which is in
 * range. Sum in range: [add x y] is [convert.from.bin.signed] of the
 * [Bin.Signed] sum, so its reading is that sum; a set flag would mean two
 * operands of one sign and a result of the other, which that equation rules
 * out.
 *)
(* Signed.Theory.overflow.addition.specification *)
Theorem specification
  : forall (x : T) (y : T),
      (pi_1 (add.with'.overflow x y))%prod = 0%bit
      <-> (Bin.Signed.Negative half <= convert.into.bin.signed x + convert.into.bin.signed y
          /\ convert.into.bin.signed x + convert.into.bin.signed y <= convert.into.bin.signed Max)%b.
Proof.
  intros x y.
  divide et impera.
  - intro f.
    leibniz <- (conversion.addition &x &y &f) in |- *.
    ipso (bound.range (&x + &y)).
  - intro r.
    lemma same : convert.into.bin.signed (x + y) = (convert.into.bin.signed x + convert.into.bin.signed y)%b.
    {
      leibniz (wrapping.summation &x &y) in |- *.
      ipso (wrapping.retraction (convert.into.bin.signed &x + convert.into.bin.signed &y)%b &r).
    }
    match ((pi_1 (add.with'.overflow &x &y))%prod) with | Zero | One end |- f.
    + quod idem est.
    + leibniz (flag.addition.specification &x &y) in &f.
      match (bit.sign &x) with | Zero | One end |- sx;
        match (bit.sign &y) with | Zero | One end |- sy;
        match (bit.sign (&x + &y)) with | Zero | One end |- sxy.
      * ex &f quodlibet.
      * (* Two operands of sign 0 and a negative sum. *)
        let proof cx := sign.clear &x &sx.
        let proof cy := sign.clear &y &sy.
        let proof negative := sign.set (&x + &y) &sxy.
        leibniz &same in &negative.
        mutatis mutandis in &cx, &cy, &negative.
        let proof nonnegative := Integer.addition.order.accumulation _ _ _ _ &cx &cy.
        ex (Integer.order.strict.irreflexivity Integer.Zero
              (Closure.Reflexive.left.absorption &nonnegative &negative))
          quodlibet.
      * ex &f quodlibet.
      * ex &f quodlibet.
      * ex &f quodlibet.
      * ex &f quodlibet.
      * (* Two negative operands and a sum of sign 0. *)
        let proof nx := sign.set &x &sx.
        let proof ny := sign.set &y &sy.
        let proof nonnegative := sign.clear (&x + &y) &sxy.
        leibniz &same in &nonnegative.
        mutatis mutandis in &nx, &ny, &nonnegative.
        let proof negative :=
          Integer.addition.order.mixed.monotonicity _ _ Integer.Zero Integer.Zero
            (Closure.Reflexive.inclusion _ Integer.Zero &nx) &ny.
        ex (Integer.order.strict.irreflexivity Integer.Zero
              (Closure.Reflexive.left.absorption &nonnegative &negative))
          quodlibet.
      * ex &f quodlibet.
Qed.

(* A set flag puts the [Bin.Signed] sum out of range, and the sum of two
 * readings lies between twice the least and twice the greatest, so it is past
 * one end by less than the modulus and [wrapping.upper] or [wrapping.lower]
 * brings it back.
 *)
(* Signed.Theory.overflow.addition.wrapping *)
Theorem wrapping
  : forall (x : T) (y : T),
      (pi_1 (add.with'.overflow x y))%prod = 1%bit
      -> convert.into.bin.signed (x + y) = (convert.into.bin.signed x + convert.into.bin.signed y - Bin.Signed.Positive modulus)%b
        \/ convert.into.bin.signed (x + y) = (convert.into.bin.signed x + convert.into.bin.signed y + Bin.Signed.Positive modulus)%b.
Proof.
  intros x y f.
  lemma outside
    : ~ ((Bin.Signed.Negative half <= convert.into.bin.signed x + convert.into.bin.signed y
          /\ convert.into.bin.signed x + convert.into.bin.signed y <= convert.into.bin.signed Max)%b).
  {
    simpl (~ _) in |- *.
    intro r.
    let proof c := modus aequans (overflow.addition.specification &x &y), &r.
    leibniz &f in &c.
    ex &c quodlibet.
  }
  match (bound.range &x) with | low_x high_x end.
  match (bound.range &y) with | low_y high_y end.
  lemma top
    : (convert.into.bin.signed x + convert.into.bin.signed y
      <= convert.into.bin.signed Max + convert.into.bin.signed Max)%b.
  {
    mutatis mutandis in &high_x, &high_y |- *.
    ipso (Integer.addition.order.accumulation _ _ _ _ &high_x &high_y).
  }
  lemma bottom
    : (Bin.Signed.Negative half + Bin.Signed.Negative half
      <= convert.into.bin.signed x + convert.into.bin.signed y)%b.
  {
    mutatis mutandis in &low_x, &low_y |- *.
    ipso (Integer.addition.order.accumulation _ _ _ _ &low_x &low_y).
  }
  leibniz (wrapping.summation &x &y) in |- *.
  (* [convert.into.bin.signed Max] is below [half], so twice it is below
   * [modulus], which is below [beyond].
   *)
  lemma max_below
    : (convert.into.bin.signed Max < convert.into.bin.signed Max + 1)%b.
  {
    mutatis mutandis in |- *.
    ipso (Integer.order.incrementation.extensivity _).
  }
  leibniz maximum.specification in &max_below.
  lemma max_at_most : (convert.into.bin.signed Max <= Bin.Signed.Positive half)%b.
  {
    ipso (disjoin _, &max_below).
  }
  lemma modulus_below : (Bin.Signed.Positive modulus < Bin.Signed.Positive beyond)%b.
  {
    simpl Bin.Signed.LessThan in |- *.
    exists half.
    ipso beyond.specification.
  }
  lemma sum_below : (convert.into.bin.signed Max + convert.into.bin.signed Max < Bin.Signed.Positive beyond)%b.
  {
    lemma doubled
      : (convert.into.bin.signed Max + convert.into.bin.signed Max
        < Bin.Signed.Positive half + Bin.Signed.Positive half)%b.
    {
      mutatis mutandis in &max_at_most, &max_below |- *.
      ipso (Integer.addition.order.mixed.monotonicity _ _ _ _ &max_at_most &max_below).
    }
    leibniz <- modulus.specification in &doubled.
    ipso (Bin.Signed.order.strict.transitivity &doubled &modulus_below).
  }
  lemma sum_above : (Bin.Signed.Negative beyond < Bin.Signed.Negative half + Bin.Signed.Negative half)%b.
  {
    let proof spec := modulus.specification.
    mutatis mutandis in &spec, &modulus_below |- *.
    let proof reversed :=
      modus aequans (Integer.order.negation.strict.reversal _ _), &modulus_below.
    leibniz
      &spec,
      (Integer.negation.additivity
        (Integer.Positive (Nat.Fast.convert.into.nat half))
        (Integer.Positive (Nat.Fast.convert.into.nat half)))
      in &reversed.
    ipso &reversed.
  }
  match (Ordered.order.strict.trichotomy (convert.into.bin.signed Max) (convert.into.bin.signed &x + convert.into.bin.signed &y)%b)
    with | above | rest end.
  - let proof below := Closure.Reflexive.left.absorption &top &sum_below.
    ipso (disjoin (wrapping.upper (convert.into.bin.signed &x + convert.into.bin.signed &y)%b (conjoin &above, &below)), _).
  - match &rest with | same | under end.
    + lemma inside
        : (Bin.Signed.Negative half <= convert.into.bin.signed x + convert.into.bin.signed y
          /\ convert.into.bin.signed x + convert.into.bin.signed y <= convert.into.bin.signed Max)%b.
      {
        leibniz <- &same in |- *.
        ipso (conjoin ordered, (disjoin (refl (convert.into.bin.signed Max)), _)).
      }
      ex (&outside &inside) quodlibet.
    + match (Ordered.order.strict.trichotomy (convert.into.bin.signed &x + convert.into.bin.signed &y)%b (Bin.Signed.Negative half))
        with | beneath | remainder end.
      * let proof above := Closure.Reflexive.right.absorption &sum_above &bottom.
        ipso (disjoin _, (wrapping.lower (convert.into.bin.signed &x + convert.into.bin.signed &y)%b (conjoin &beneath, &above))).
      * lemma inside
          : (Bin.Signed.Negative half <= convert.into.bin.signed x + convert.into.bin.signed y
            /\ convert.into.bin.signed x + convert.into.bin.signed y <= convert.into.bin.signed Max)%b.
        {
          lemma low : (Bin.Signed.Negative half <= convert.into.bin.signed x + convert.into.bin.signed y)%b.
          {
            match &remainder with | same | over end.
            - leibniz &same in |- *.
              ipso (disjoin (refl (Bin.Signed.Negative half)), _).
            - ipso (disjoin _, &over).
          }
          ipso (conjoin &low, (disjoin _, &under)).
        }
        ex (&outside &inside) quodlibet.
Qed.

(* Two clear flags make both sums exact, and [Bin.Signed]'s addition keeps the
 * order.
 *)
(* Signed.Theory.overflow.addition.monotonicity *)
Theorem monotonicity
  : forall (x : T) (y : T) (z : T),
      (pi_1 (add.with'.overflow x y))%prod = 0%bit
      -> (pi_1 (add.with'.overflow x z))%prod = 0%bit
      -> y < z -> x + y < x + z.
Proof.
  intros x y z fy fz h.
  let proof g := modus aequans (order.strict.specification &y &z), &h.
  lemma s
    : (convert.into.bin.signed x + convert.into.bin.signed y
      < convert.into.bin.signed x + convert.into.bin.signed z)%b.
  {
    mutatis mutandis in &g |- *.
    ipso (Integer.addition.order.strict.monotonicity _ _ _ &g).
  }
  leibniz <- (conversion.addition &x &y &fy), <- (conversion.addition &x &z &fz) in &s.
  ipso (modus aequans (order.strict.specification (&x + &y) (&x + &z)), &s).
Qed.

End addition. (* Signed.Theory.overflow.addition *)

Module subtraction. (* Signed.Theory.overflow.subtraction *)

(* Difference in range: [sub x y] is [convert.from.bin.signed] of the
 * [Bin.Signed] difference, so it is exact, and a set flag, which needs
 * operands of different signs and a result with the sign of [y], is ruled out
 * by the signs. Difference out of range: it is past one end by less than the
 * modulus, the result wraps to the other sign, and the operands' signs are
 * forced, which sets the flag.
 *)
(* Signed.Theory.overflow.subtraction.specification *)
Theorem specification
  : forall (x : T) (y : T),
      (pi_1 (sub.with'.overflow x y))%prod = 0%bit
      <-> (Bin.Signed.Negative half <= convert.into.bin.signed x - convert.into.bin.signed y
          /\ convert.into.bin.signed x - convert.into.bin.signed y <= convert.into.bin.signed Max)%b.
Proof.
  intros x y.
  match (bound.range &x) with | low_x high_x end.
  match (bound.range &y) with | low_y high_y end.
  lemma below_y : (Bin.Signed.negate (convert.into.bin.signed y) <= Bin.Signed.Positive half)%b.
  {
    mutatis mutandis in &low_y |- *.
    ipso (Integer.order.negation.reversal _ _ &low_y).
  }
  lemma above_y
    : (Bin.Signed.negate (convert.into.bin.signed Max)
      <= Bin.Signed.negate (convert.into.bin.signed y))%b.
  {
    mutatis mutandis in &high_y |- *.
    ipso (Integer.order.negation.reversal _ _ &high_y).
  }
  (* The ends of the range against [half], [modulus] and [beyond], from
   * [convert.into.bin.signed Max < half], [modulus = half + half] and
   * [beyond = modulus + half].
   *)
  lemma max_below
    : (convert.into.bin.signed Max < convert.into.bin.signed Max + 1)%b.
  {
    mutatis mutandis in |- *.
    ipso (Integer.order.incrementation.extensivity _).
  }
  leibniz maximum.specification in &max_below.
  lemma modulus_below : (Bin.Signed.Positive modulus < Bin.Signed.Positive beyond)%b.
  {
    simpl Bin.Signed.LessThan in |- *.
    exists half.
    ipso beyond.specification.
  }
  lemma negated_below : (Bin.Signed.Negative half < Bin.Signed.negate (convert.into.bin.signed Max))%b.
  {
    mutatis mutandis in &max_below |- *.
    ipso (modus aequans (Integer.order.negation.strict.reversal _ _), &max_below).
  }
  lemma sum_below : (convert.into.bin.signed Max + Bin.Signed.Positive half < Bin.Signed.Positive beyond)%b.
  {
    lemma raised
      : (Bin.Signed.Positive half + convert.into.bin.signed Max
        < Bin.Signed.Positive half + Bin.Signed.Positive half)%b.
    {
      mutatis mutandis in &max_below |- *.
      ipso (Integer.addition.order.strict.monotonicity _ _ _ &max_below).
    }
    leibniz
      (Bin.Signed.addition.commutativity (Bin.Signed.Positive half) (convert.into.bin.signed Max)),
      <- modulus.specification
      in &raised.
    ipso (Bin.Signed.order.strict.transitivity &raised &modulus_below).
  }
  lemma sum_successor
    : ((convert.into.bin.signed Max + Bin.Signed.Positive half) + 1 = Bin.Signed.Positive modulus)%b.
  {
    leibniz
      (Bin.Signed.addition.associativity (convert.into.bin.signed Max) (Bin.Signed.Positive half) 1%b),
      (Bin.Signed.addition.commutativity (Bin.Signed.Positive half) 1%b),
      <- (Bin.Signed.addition.associativity (convert.into.bin.signed Max) 1%b (Bin.Signed.Positive half)),
      maximum.specification,
      <- modulus.specification
      in |- *.
    quod idem est.
  }
  lemma halves_above
    : (Bin.Signed.negate (Bin.Signed.Positive modulus) < Bin.Signed.Negative half + Bin.Signed.negate (convert.into.bin.signed Max))%b.
  {
    leibniz modulus.specification in |- *.
    mutatis mutandis in &negated_below |- *.
    leibniz
      (Integer.negation.additivity
        (Integer.Positive (Nat.Fast.convert.into.nat half))
        (Integer.Positive (Nat.Fast.convert.into.nat half)))
      in |- *.
    ipso (Integer.addition.order.strict.monotonicity _ _ _ &negated_below).
  }
  lemma beyond_above
    : (Bin.Signed.Negative beyond < Bin.Signed.Negative half + Bin.Signed.negate (convert.into.bin.signed Max))%b.
  {
    lemma reversed
      : (Bin.Signed.negate (Bin.Signed.Positive beyond)
        < Bin.Signed.negate (Bin.Signed.Positive modulus))%b.
    {
      mutatis mutandis in &modulus_below |- *.
      ipso (modus aequans (Integer.order.negation.strict.reversal _ _), &modulus_below).
    }
    ipso (Bin.Signed.order.strict.transitivity &reversed &halves_above).
  }
  divide et impera.
  - intro f.
    lemma top : (convert.into.bin.signed x - convert.into.bin.signed y <= convert.into.bin.signed Max + Bin.Signed.Positive half)%b.
    {
      mutatis mutandis in &high_x, &below_y |- *.
      ipso (Integer.addition.order.accumulation _ _ _ _ &high_x &below_y).
    }
    lemma bottom
      : (Bin.Signed.Negative half + Bin.Signed.negate (convert.into.bin.signed Max) <= convert.into.bin.signed x - convert.into.bin.signed y)%b.
    {
      mutatis mutandis in &low_x, &above_y |- *.
      ipso (Integer.addition.order.accumulation _ _ _ _ &low_x &above_y).
    }
    match (Ordered.order.strict.trichotomy (convert.into.bin.signed Max) (convert.into.bin.signed &x - convert.into.bin.signed &y)%b)
      with | above | rest end.
    + (* Past the greatest: the result wraps below 0, [x] is nonnegative, [y]
       * negative.
       *)
      let proof below := Closure.Reflexive.left.absorption &top &sum_below.
      lemma wrapped
        : convert.into.bin.signed (x - y) = (convert.into.bin.signed x - convert.into.bin.signed y - Bin.Signed.Positive modulus)%b.
      {
        leibniz (wrapping.difference &x &y) in |- *.
        ipso (wrapping.upper (convert.into.bin.signed &x - convert.into.bin.signed &y)%b (conjoin &above, &below)).
      }
      lemma negative : (convert.into.bin.signed (x - y) < 0)%b.
      {
        lemma under
          : (convert.into.bin.signed x - convert.into.bin.signed y
            < (convert.into.bin.signed Max + Bin.Signed.Positive half) + 1)%b.
        {
          mutatis mutandis in &top |- *.
          ipso (modus aequans (Integer.order.discreteness _ _), &top).
        }
        leibniz &sum_successor in &under.
        leibniz &wrapped in |- *.
        mutatis mutandis in &under |- *.
        let proof lowered :=
          Integer.order.subtraction.left.monotonicity
            (Integer.Positive (Nat.Fast.convert.into.nat modulus)) _ _ &under.
        leibniz
          (subtraction_vanishing (Integer.Positive (Nat.Fast.convert.into.nat modulus)))
          in &lowered.
        ipso &lowered.
      }
      match (bit.sign (&x - &y)) with | Zero | One end |- sr.
      * ex (Ordered.order.strict.irreflexivity 0%b
              (Closure.Reflexive.left.absorption
                (sign.clear (&x - &y) &sr) &negative))
          quodlibet.
      * match (bit.sign &x) with | Zero | One end |- sx.
        -- match (bit.sign &y) with | Zero | One end |- sy.
          ++ lemma small : (convert.into.bin.signed x - convert.into.bin.signed y <= convert.into.bin.signed Max)%b.
              {
                let proof clear := sign.clear &y &sy.
                mutatis mutandis in &clear, &high_x |- *.
                lemma nonpositive
                  : (Integer.negate (Bin.Signed.convert.into.integer (convert.into.bin.signed y))
                    <= Integer.Zero)%z.
                {
                  ipso (Integer.order.negation.reversal _ _ &clear).
                }
                let proof sum := Integer.addition.order.accumulation _ _ _ _ &high_x &nonpositive.
                leibniz
                  (Integer.addition.right.identity
                    (Bin.Signed.convert.into.integer (convert.into.bin.signed Max)))
                  in &sum.
                ipso &sum.
              }
              ex (Ordered.order.strict.irreflexivity (convert.into.bin.signed Max)
                    (Closure.Reflexive.right.absorption &above &small))
                quodlibet.
          ++ leibniz (flag.subtraction.specification &x &y), &sx, &sy, &sr in &f.
              ex &f quodlibet.
        -- lemma small : (convert.into.bin.signed x - convert.into.bin.signed y <= convert.into.bin.signed Max)%b.
          {
            let proof negative := sign.set &x &sx.
            let proof spec := maximum.specification.
            mutatis mutandis in &below_y, &negative, &spec |- *.
            let proof shrunk :=
              Integer.addition.order.mixed.monotonicity _ _ _ _ &below_y &negative.
            leibniz
              (Integer.addition.commutativity
                (Integer.negate (Bin.Signed.convert.into.integer (convert.into.bin.signed &y)))
                (Bin.Signed.convert.into.integer (convert.into.bin.signed &x))),
              (Integer.addition.right.identity
                (Integer.Positive (Nat.Fast.convert.into.nat half))),
              <- &spec
              in &shrunk.
            ipso (modus aequans (Integer.order.discreteness _ _), &shrunk).
          }
          ex (Ordered.order.strict.irreflexivity (convert.into.bin.signed Max)
                (Closure.Reflexive.right.absorption &above &small))
            quodlibet.
    + match &rest with | same | under end.
      * lemma inside
          : (Bin.Signed.Negative half <= convert.into.bin.signed x - convert.into.bin.signed y
            /\ convert.into.bin.signed x - convert.into.bin.signed y <= convert.into.bin.signed Max)%b.
        {
          leibniz <- &same in |- *.
          ipso (conjoin ordered, (disjoin (refl (convert.into.bin.signed Max)), _)).
        }
        ipso &inside.
      * match (Ordered.order.strict.trichotomy (convert.into.bin.signed &x - convert.into.bin.signed &y)%b
                (Bin.Signed.Negative half))
          with | beneath | remainder end.
        -- (* Below the least: the result wraps above 0, [x] is negative, [y]
            * nonnegative.
            *)
          let proof above := Closure.Reflexive.right.absorption &beyond_above &bottom.
          lemma wrapped
            : convert.into.bin.signed (x - y) = (convert.into.bin.signed x - convert.into.bin.signed y + Bin.Signed.Positive modulus)%b.
          {
            leibniz (wrapping.difference &x &y) in |- *.
            ipso (wrapping.lower (convert.into.bin.signed &x - convert.into.bin.signed &y)%b (conjoin &beneath, &above)).
          }
          lemma nonnegative : (0 <= convert.into.bin.signed (x - y))%b.
          {
            let proof over := Closure.Reflexive.right.absorption &halves_above &bottom.
            leibniz &wrapped in |- *.
            lemma raised
              : (Bin.Signed.Positive modulus + Bin.Signed.negate (Bin.Signed.Positive modulus)
                < Bin.Signed.Positive modulus
                  + (convert.into.bin.signed x - convert.into.bin.signed y))%b.
            {
              mutatis mutandis in &over |- *.
              ipso (Integer.addition.order.strict.monotonicity _ _ _ &over).
            }
            match (Bin.Signed.addition.inverse (Bin.Signed.Positive modulus)) with | _ cancel end.
            leibniz
              &cancel,
              (Bin.Signed.addition.commutativity (Bin.Signed.Positive modulus) (convert.into.bin.signed &x - convert.into.bin.signed &y)%b)
              in &raised.
            ipso (disjoin _, &raised).
          }
          match (bit.sign (&x - &y)) with | Zero | One end |- sr.
          ++ match (bit.sign &x) with | Zero | One end |- sx.
              ** lemma large : (Bin.Signed.negate (convert.into.bin.signed Max) <= convert.into.bin.signed x - convert.into.bin.signed y)%b.
                {
                  let proof clear := sign.clear &x &sx.
                  mutatis mutandis in &clear, &above_y |- *.
                  let proof grown := Integer.addition.order.accumulation _ _ _ _ &clear &above_y.
                  leibniz
                    (Integer.addition.left.identity
                      (Integer.negate
                        (Bin.Signed.convert.into.integer (convert.into.bin.signed Max))))
                    in &grown.
                  ipso &grown.
                }
                ex (Ordered.order.strict.irreflexivity (Bin.Signed.Negative half)
                      (Bin.Signed.order.strict.transitivity &negated_below
                          (Closure.Reflexive.left.absorption &large &beneath)))
                  quodlibet.
              ** match (bit.sign &y) with | Zero | One end |- sy.
                --- leibniz (flag.subtraction.specification &x &y), &sx, &sy, &sr in &f.
                    ex &f quodlibet.
                --- lemma positive : (0 < Bin.Signed.negate (convert.into.bin.signed y))%b.
                    {
                      let proof negative := sign.set &y &sy.
                      mutatis mutandis in &negative |- *.
                      ipso (modus aequans (Integer.order.negation.strict.reversal _ _), &negative).
                    }
                    lemma grown
                      : (convert.into.bin.signed x + 0
                        < convert.into.bin.signed x
                          + Bin.Signed.negate (convert.into.bin.signed y))%b.
                    {
                      mutatis mutandis in &positive |- *.
                      ipso (Integer.addition.order.strict.monotonicity _ _ _ &positive).
                    }
                    match (Bin.Signed.addition.identity (convert.into.bin.signed &x))
                      with | _ vanishing end.
                    leibniz &vanishing in &grown.
                    lemma large : (Bin.Signed.Negative half < convert.into.bin.signed x - convert.into.bin.signed y)%b.
                    {
                      ipso (Closure.Reflexive.left.absorption &low_x &grown).
                    }
                    ex (Ordered.order.strict.irreflexivity (Bin.Signed.Negative half)
                          (Bin.Signed.order.strict.transitivity &large &beneath))
                      quodlibet.
          ++ ex (Ordered.order.strict.irreflexivity 0%b
                  (Closure.Reflexive.left.absorption &nonnegative
                      (sign.set (&x - &y) &sr)))
                quodlibet.
        -- lemma inside
            : (Bin.Signed.Negative half <= convert.into.bin.signed x - convert.into.bin.signed y
                /\ convert.into.bin.signed x - convert.into.bin.signed y <= convert.into.bin.signed Max)%b.
          {
            lemma low : (Bin.Signed.Negative half <= convert.into.bin.signed x - convert.into.bin.signed y)%b.
            {
              match &remainder with | same | over end.
              ++ leibniz &same in |- *.
                  ipso (disjoin (refl (Bin.Signed.Negative half)), _).
              ++ ipso (disjoin _, &over).
            }
            ipso (conjoin &low, (disjoin _, &under)).
          }
          ipso &inside.
  - intro r.
    lemma same : convert.into.bin.signed (x - y) = (convert.into.bin.signed x - convert.into.bin.signed y)%b.
    {
      leibniz (wrapping.difference &x &y) in |- *.
      ipso (wrapping.retraction (convert.into.bin.signed &x - convert.into.bin.signed &y)%b &r).
    }
    match ((pi_1 (sub.with'.overflow &x &y))%prod) with | Zero | One end |- f.
    + quod idem est.
    + leibniz (flag.subtraction.specification &x &y) in &f.
      match (bit.sign &x) with | Zero | One end |- sx;
        match (bit.sign &y) with | Zero | One end |- sy;
        match (bit.sign (&x - &y)) with | Zero | One end |- sr.
      * ex &f quodlibet.
      * ex &f quodlibet.
      * ex &f quodlibet.
      * (* [x] nonnegative, [y] negative, a negative difference. *)
        let proof negative := sign.set (&x - &y) &sr.
        leibniz &same in &negative.
        lemma positive : (0 < Bin.Signed.negate (convert.into.bin.signed y))%b.
        {
          let proof negative := sign.set &y &sy.
          mutatis mutandis in &negative |- *.
          ipso (modus aequans (Integer.order.negation.strict.reversal _ _), &negative).
        }
        lemma grown : (0 < convert.into.bin.signed x - convert.into.bin.signed y)%b.
        {
          let proof clear := sign.clear &x &sx.
          mutatis mutandis in &clear, &positive |- *.
          ipso (Integer.addition.order.mixed.monotonicity _ _ _ _ &clear &positive).
        }
        ex (Ordered.order.strict.irreflexivity 0%b (Bin.Signed.order.strict.transitivity &grown &negative))
          quodlibet.
      * (* [x] negative, [y] nonnegative, a nonnegative difference. *)
        let proof nonnegative := sign.clear (&x - &y) &sr.
        leibniz &same in &nonnegative.
        lemma negative : (convert.into.bin.signed x - convert.into.bin.signed y < 0)%b.
        {
          let proof clear := sign.clear &y &sy.
          let proof below := sign.set &x &sx.
          mutatis mutandis in &clear, &below |- *.
          lemma nonpositive
            : (Integer.negate (Bin.Signed.convert.into.integer (convert.into.bin.signed y))
              <= Integer.Zero)%z.
          {
            ipso (Integer.order.negation.reversal _ _ &clear).
          }
          let proof shrunk := Integer.addition.order.mixed.monotonicity _ _ _ _ &nonpositive &below.
          leibniz
            (Integer.addition.commutativity
              (Integer.negate (Bin.Signed.convert.into.integer (convert.into.bin.signed &y)))
              (Bin.Signed.convert.into.integer (convert.into.bin.signed &x)))
            in &shrunk.
          ipso &shrunk.
        }
        ex (Ordered.order.strict.irreflexivity 0%b
              (Closure.Reflexive.left.absorption &nonnegative &negative))
          quodlibet.
      * ex &f quodlibet.
      * ex &f quodlibet.
      * ex &f quodlibet.
Qed.

(* A clear flag puts the difference in range, where it is exact. *)
(* Signed.Theory.overflow.subtraction.exactness *)
Theorem exactness
  : forall (x : T) (y : T),
      (pi_1 (sub.with'.overflow x y))%prod = 0%bit
      -> convert.into.bin.signed (x - y) = (convert.into.bin.signed x - convert.into.bin.signed y)%b.
Proof.
  intros x y f.
  leibniz (wrapping.difference &x &y) in |- *.
  let proof facto :=
    wrapping.retraction (convert.into.bin.signed &x - convert.into.bin.signed &y)%b
      (modus aequans (overflow.subtraction.specification &x &y), &f).
  ipso facto.
Qed.

Module left. (* Signed.Theory.overflow.subtraction.left *)

(* Signed.Theory.overflow.subtraction.left.monotonicity *)
Theorem monotonicity
  : forall (x : T) (y : T) (z : T),
      (pi_1 (sub.with'.overflow y x))%prod = 0%bit
      -> (pi_1 (sub.with'.overflow z x))%prod = 0%bit
      -> y < z -> y - x < z - x.
Proof.
  intros x y z fy fz h.
  let proof g := modus aequans (order.strict.specification &y &z), &h.
  lemma s
    : (convert.into.bin.signed y - convert.into.bin.signed x
      < convert.into.bin.signed z - convert.into.bin.signed x)%b.
  {
    mutatis mutandis in &g |- *.
    ipso (Integer.order.subtraction.left.monotonicity _ _ _ &g).
  }
  leibniz
    <- (overflow.subtraction.exactness &y &x &fy),
    <- (overflow.subtraction.exactness &z &x &fz)
    in &s.
  ipso (modus aequans (order.strict.specification (&y - &x) (&z - &x)), &s).
Qed.

End left. (* Signed.Theory.overflow.subtraction.left *)

Module right. (* Signed.Theory.overflow.subtraction.right *)

(* Signed.Theory.overflow.subtraction.right.antitonicity *)
Theorem antitonicity
  : forall (x : T) (y : T) (z : T),
      (pi_1 (sub.with'.overflow x z))%prod = 0%bit
      -> (pi_1 (sub.with'.overflow x y))%prod = 0%bit
      -> y < z -> x - z < x - y.
Proof.
  intros x y z fz fy h.
  let proof g := modus aequans (order.strict.specification &y &z), &h.
  lemma s
    : (convert.into.bin.signed x - convert.into.bin.signed z
      < convert.into.bin.signed x - convert.into.bin.signed y)%b.
  {
    mutatis mutandis in &g |- *.
    ipso (Integer.order.subtraction.right.antitonicity _ _ _ &g).
  }
  leibniz
    <- (overflow.subtraction.exactness &x &z &fz),
    <- (overflow.subtraction.exactness &x &y &fy)
    in &s.
  ipso (modus aequans (order.strict.specification (&x - &z) (&x - &y)), &s).
Qed.

End right. (* Signed.Theory.overflow.subtraction.right *)

End subtraction. (* Signed.Theory.overflow.subtraction *)

Module multiplication. (* Signed.Theory.overflow.multiplication *)

(* The flag reads [Bin.Signed.compare] of the product against both ends of the
 * range: below the least or above the greatest sets it, anything between
 * clears it.
 *)
(* Signed.Theory.overflow.multiplication.specification *)
Theorem specification
  : forall (x : T) (y : T),
      (pi_1 (mul.with'.overflow x y))%prod = 0%bit
      <-> (Bin.Signed.Negative half <= convert.into.bin.signed x * convert.into.bin.signed y
          /\ convert.into.bin.signed x * convert.into.bin.signed y <= convert.into.bin.signed Max)%b.
Proof.
  intros x y.
  leibniz (flag.multiplication.specification &x &y), minimum.specification in |- *.
  let proof low :=
    Bin.Signed.comparison.specification (convert.into.bin.signed &x * convert.into.bin.signed &y)%b (Bin.Signed.Negative half).
  match &low with | below equal end.
  let proof above :=
    Ordered.comparison.strict.transposition.specification
      (convert.into.bin.signed &x * convert.into.bin.signed &y)%b (Bin.Signed.Negative half).
  let proof high := Bin.Signed.comparison.specification (convert.into.bin.signed &x * convert.into.bin.signed &y)%b (convert.into.bin.signed Max).
  match &high with | under top end.
  let proof past :=
    Ordered.comparison.strict.transposition.specification
      (convert.into.bin.signed &x * convert.into.bin.signed &y)%b (convert.into.bin.signed Max).
  match (Bin.Signed.compare (convert.into.bin.signed &x * convert.into.bin.signed &y)%b (Bin.Signed.Negative half))
    with | Less | Equal | Greater end |- c.
  - divide et impera.
    + intro e.
      ex &e quodlibet.
    + intro r.
      match &r with | l _ end.
      let proof s := modus aequans &below, (refl Comparison.Less).
      ex (Ordered.order.strict.irreflexivity (Bin.Signed.Negative half)
            (Closure.Reflexive.left.absorption &l &s))
        quodlibet.
  - divide et impera.
    + intro e.
      let proof q := modus aequans &equal, (refl Comparison.Equal).
      leibniz &q in |- *.
      ipso (conjoin (disjoin (refl (Bin.Signed.Negative half)), _), ordered).
    + intro r.
      quod idem est.
  - let proof g := modus aequans &above, (refl Comparison.Greater).
    match (Bin.Signed.compare (convert.into.bin.signed &x * convert.into.bin.signed &y)%b (convert.into.bin.signed Max))
      with | Less | Equal | Greater end |- d.
    + divide et impera.
      * intro e.
        ipso (conjoin (disjoin _, &g), (disjoin _, (modus aequans &under, (refl Comparison.Less)))).
      * intro r.
        quod idem est.
    + divide et impera.
      * intro e.
        ipso (conjoin (disjoin _, &g), (disjoin (modus aequans &top, (refl Comparison.Equal)), _)).
      * intro r.
        quod idem est.
    + divide et impera.
      * intro e.
        ex &e quodlibet.
      * intro r.
        match &r with | _ h end.
        let proof m := modus aequans &past, (refl Comparison.Greater).
        ex (Ordered.order.strict.irreflexivity (convert.into.bin.signed Max)
              (Closure.Reflexive.right.absorption &m &h))
          quodlibet.
Qed.

(* A clear flag puts the product in range, where [convert.from.bin.signed]
 * keeps it.
 *)
(* Signed.Theory.overflow.multiplication.exactness *)
Theorem exactness
  : forall (x : T) (y : T),
      (pi_1 (mul.with'.overflow x y))%prod = 0%bit
      -> convert.into.bin.signed (x * y) = (convert.into.bin.signed x * convert.into.bin.signed y)%b.
Proof.
  intros x y f.
  let proof r := modus aequans (overflow.multiplication.specification &x &y), &f.
  lemma lifted : &x * &y = convert.from.bin.signed (convert.into.bin.signed &x * convert.into.bin.signed &y)%b.
  {
    leibniz
      (wrapping.multiplicativity (convert.into.bin.signed &x) (convert.into.bin.signed &y)),
      (conversion.section &x),
      (conversion.section &y)
      in |- *.
    quod idem est.
  }
  leibniz &lifted in |- *.
  ipso (wrapping.retraction (convert.into.bin.signed &x * convert.into.bin.signed &y)%b &r).
Qed.

(* Two clear flags make both products exact, and a positive factor keeps
 * [Bin.Signed]'s order.
 *)
(* Signed.Theory.overflow.multiplication.monotonicity *)
Theorem monotonicity
  : forall (x : T) (y : T) (z : T),
      (pi_1 (mul.with'.overflow x y))%prod = 0%bit
      -> (pi_1 (mul.with'.overflow x z))%prod = 0%bit
      -> (0 < convert.into.bin.signed x)%b -> y < z -> x * y < x * z.
Proof.
  intros x y z fy fz hx h.
  let proof g := modus aequans (order.strict.specification &y &z), &h.
  lemma s
    : (convert.into.bin.signed x * convert.into.bin.signed y
      < convert.into.bin.signed x * convert.into.bin.signed z)%b.
  {
    mutatis mutandis in &hx, &g |- *.
    ipso (Integer.multiplication.left.order.strict.monotonicity _ _ _ &hx &g).
  }
  leibniz
    <- (overflow.multiplication.exactness &x &y &fy),
    <- (overflow.multiplication.exactness &x &z &fz)
    in &s.
  ipso (modus aequans (order.strict.specification (&x * &y) (&x * &z)), &s).
Qed.

End multiplication. (* Signed.Theory.overflow.multiplication *)

End overflow. (* Signed.Theory.overflow *)

Module negation. (* Signed.Theory.negation *)

(* [add (negate x) (negate y)] undoes [add x y], so it is the
 * inverse of [add x y].
 *)
(* Signed.Theory.negation.additivity *)
Theorem additivity
  : forall (x : T) (y : T), (- (x + y)) = - x + - y.
Proof.
  intros x y.
  lemma undone : (x + y) + (- x + - y) = Zero.
  {
    leibniz
      (addition.commutativity (- &x) (- &y)),
      (addition.associativity &x &y (- &y + - &x)),
      <- (addition.associativity &y (- &y) (- &x))
      in |- *.
    match (addition.inverse &y) with | _ right_y end.
    match (addition.identity (- &x)) with | left_x _ end.
    match (addition.inverse &x) with | _ right_x end.
    leibniz &right_y, &left_x, &right_x in |- *.
    quod idem est.
  }
  match (addition.identity (- (&x + &y))) with | _ plus_zero end.
  leibniz <- &plus_zero, <- &undone in |- *.
  leibniz <- (addition.associativity (- (&x + &y)) (&x + &y) (- &x + - &y)) in |- *.
  match (addition.inverse (&x + &y)) with | left_inverse _ end.
  match (addition.identity (- &x + - &y)) with | left_identity _ end.
  leibniz &left_inverse, &left_identity in |- *.
  quod idem est.
Qed.

(* The least value has no positive counterpart, so its negation wraps to it. *)
(* Signed.Theory.negation.minimum *)
Theorem minimum : - Min = Min.
Proof.
  ipso minimum.negation.
Qed.

(* Away from [Min], the reading lies above the least, so its negation is in
 * range.
 *)
(* Signed.Theory.negation.exactness *)
Theorem exactness
  : forall (x : T), ~ (x = Min) -> convert.into.bin.signed (- x) = Bin.Signed.negate (convert.into.bin.signed x).
Proof.
  intros x h.
  match (bound.range &x) with | low high end.
  lemma above : (Bin.Signed.Negative half < convert.into.bin.signed x)%b.
  {
    match &low with | same | larger end.
    - lemma e : convert.into.bin.signed Min = convert.into.bin.signed x.
      {
        leibniz minimum.specification in |- *.
        ipso &same.
      }
      ex (&h (symm (injectivity &e))) quodlibet.
    - ipso &larger.
  }
  lemma lifted : - x = convert.from.bin.signed (Bin.Signed.negate (convert.into.bin.signed x)).
  {
    leibniz (wrapping.negation (convert.into.bin.signed &x)), (conversion.section &x) in |- *.
    quod idem est.
  }
  leibniz &lifted in |- *.
  lemma negated_low : (Bin.Signed.Negative half <= Bin.Signed.negate (convert.into.bin.signed x))%b.
  {
    lemma max_below
      : (convert.into.bin.signed Max < convert.into.bin.signed Max + 1)%b.
    {
      mutatis mutandis in |- *.
      ipso (Integer.order.incrementation.extensivity _).
    }
    leibniz maximum.specification in &max_below.
    lemma negated_below : (Bin.Signed.Negative half < Bin.Signed.negate (convert.into.bin.signed Max))%b.
    {
      mutatis mutandis in &max_below |- *.
      ipso (modus aequans (Integer.order.negation.strict.reversal _ _), &max_below).
    }
    lemma reversed
      : (Bin.Signed.negate (convert.into.bin.signed Max)
        <= Bin.Signed.negate (convert.into.bin.signed x))%b.
    {
      mutatis mutandis in &high |- *.
      ipso (Integer.order.negation.reversal _ _ &high).
    }
    ipso (disjoin _, (Closure.Reflexive.right.absorption &negated_below &reversed)).
  }
  lemma negated_high : (Bin.Signed.negate (convert.into.bin.signed x) <= convert.into.bin.signed Max)%b.
  {
    lemma reversed : (Bin.Signed.negate (convert.into.bin.signed x) < Bin.Signed.Positive half)%b.
    {
      mutatis mutandis in &above |- *.
      ipso (modus aequans (Integer.order.negation.strict.reversal _ _), &above).
    }
    leibniz <- maximum.specification in &reversed.
    mutatis mutandis in &reversed |- *.
    ipso (modus aequans (Integer.order.discreteness _ _), &reversed).
  }
  ipso (wrapping.retraction (Bin.Signed.negate (convert.into.bin.signed &x)) (conjoin &negated_low, &negated_high)).
Qed.

(* Signed.Theory.negation.reversal *)
Theorem reversal
  : forall (x : T) (y : T),
      ~ (x = Min) -> ~ (y = Min)
      -> (x < y <-> - y < - x).
Proof.
  intros x y hx hy.
  divide et impera.
  - intro h.
    let proof g := modus aequans (order.strict.specification &x &y), &h.
    lemma r
      : (Bin.Signed.negate (convert.into.bin.signed y)
        < Bin.Signed.negate (convert.into.bin.signed x))%b.
    {
      mutatis mutandis in &g |- *.
      ipso (modus aequans (Integer.order.negation.strict.reversal _ _), &g).
    }
    leibniz <- (negation.exactness &x &hx), <- (negation.exactness &y &hy) in &r.
    ipso (modus aequans (order.strict.specification (- &y) (- &x)), &r).
  - intro h.
    let proof g := modus aequans (order.strict.specification (- &y) (- &x)), &h.
    leibniz (negation.exactness &x &hx), (negation.exactness &y &hy) in &g.
    lemma back : (convert.into.bin.signed x < convert.into.bin.signed y)%b.
    {
      mutatis mutandis in &g |- *.
      let proof facto := modus aequans
        (Integer.order.negation.strict.reversal
          (Bin.Signed.convert.into.integer (convert.into.bin.signed &x))
          (Bin.Signed.convert.into.integer (convert.into.bin.signed &y))),
        &g.
      ipso facto.
    }
    ipso (modus aequans (order.strict.specification &x &y), &back).
Qed.

End negation. (* Signed.Theory.negation *)

Module incrementation. (* Signed.Theory.incrementation *)

(* Away from [Max], the reading is below the greatest, so one more is in
 * range.
 *)
(* Signed.Theory.incrementation.exactness *)
Theorem exactness
  : forall (x : T), ~ (x = Max) -> convert.into.bin.signed (x + One) = (convert.into.bin.signed x + 1)%b.
Proof.
  intros x h.
  match (bound.range &x) with | low high end.
  lemma below : (convert.into.bin.signed x < convert.into.bin.signed Max)%b.
  {
    match &high with | same | smaller end.
    - ex (&h (injectivity &same)) quodlibet.
    - ipso &smaller.
  }
  lemma summed : x + One = convert.from.bin.signed (convert.into.bin.signed x + 1)%b.
  {
    leibniz (wrapping.summation &x One), one.specification in |- *.
    quod idem est.
  }
  leibniz &summed in |- *.
  lemma raised_low : (Bin.Signed.Negative half <= convert.into.bin.signed x + 1)%b.
  {
    lemma raised : (convert.into.bin.signed x < convert.into.bin.signed x + 1)%b.
    {
      mutatis mutandis in |- *.
      ipso (Integer.order.incrementation.extensivity _).
    }
    ipso (disjoin _, (Closure.Reflexive.left.absorption &low &raised)).
  }
  lemma raised_high : (convert.into.bin.signed x + 1 <= convert.into.bin.signed Max)%b.
  {
    mutatis mutandis in &below |- *.
    ipso (modus aequans (Integer.order.incrementation.specification _ _), &below).
  }
  ipso (wrapping.retraction (convert.into.bin.signed &x + 1)%b (conjoin &raised_low, &raised_high)).
Qed.

(* Signed.Theory.incrementation.extensivity *)
Theorem extensivity : forall (x : T), ~ (x = Max) -> x < x + One.
Proof.
  intros x h.
  lemma g : (convert.into.bin.signed x < convert.into.bin.signed x + 1)%b.
  {
    mutatis mutandis in |- *.
    ipso (Integer.order.incrementation.extensivity _).
  }
  leibniz <- (incrementation.exactness &x &h) in &g.
  ipso (modus aequans (order.strict.specification &x (&x + One)), &g).
Qed.

(* [x < y] keeps [x] below [Max], so [x + 1] is exact and at most [y]. *)
(* Signed.Theory.incrementation.specification *)
Theorem specification
  : forall (x : T) (y : T), x < y -> x + One <= y.
Proof.
  intros x y h.
  let proof g := modus aequans (order.strict.specification &x &y), &h.
  lemma below : ~ (x = Max).
  {
    simpl (~ _) in |- *.
    intro e.
    leibniz &e in &g.
    match (bound.range &y) with | _ high end.
    ex (Ordered.order.strict.irreflexivity (convert.into.bin.signed Max)
          (Closure.Reflexive.right.absorption &g &high))
      quodlibet.
  }
  lemma step : (convert.into.bin.signed x + 1 <= convert.into.bin.signed y)%b.
  {
    mutatis mutandis in &g |- *.
    ipso (modus aequans (Integer.order.incrementation.specification _ _), &g).
  }
  match &step with | same | smaller end.
  - lemma e : convert.into.bin.signed (x + One) = convert.into.bin.signed y.
    {
      leibniz (incrementation.exactness &x &below) in |- *.
      ipso &same.
    }
    ipso (modus aequans (order.specification (&x + One) &y), (disjoin (injectivity &e), _)).
  - leibniz <- (incrementation.exactness &x &below) in &smaller.
    let proof facto := modus aequans (order.specification (&x + One) &y),
      (disjoin _, (modus aequans (order.strict.specification (&x + One) &y), &smaller)).
    ipso facto.
Qed.

(* Signed.Theory.incrementation.sufficiency *)
Theorem sufficiency
  : forall (x : T) (y : T),
      ~ (x = Max) -> x + One <= y -> x < y.
Proof.
  intros x y h k.
  let proof first := incrementation.extensivity &x &h.
  match (modus aequans (order.specification (&x + One) &y), &k) with | e | smaller end.
  - leibniz <- &e in |- *.
    ipso &first.
  - let proof g := modus aequans (order.strict.specification &x (&x + One)), &first.
    let proof l := modus aequans (order.strict.specification (&x + One) &y), &smaller.
    let proof facto := modus aequans (order.strict.specification &x &y),
      (Bin.Signed.order.strict.transitivity &g &l).
    ipso facto.
Qed.

End incrementation. (* Signed.Theory.incrementation *)

Module decrementation. (* Signed.Theory.decrementation *)

(* Away from [Min], the reading is above the least, so one less is in range. *)
(* Signed.Theory.decrementation.exactness *)
Theorem exactness
  : forall (x : T), ~ (x = Min) -> convert.into.bin.signed (x - One) = (convert.into.bin.signed x - 1)%b.
Proof.
  intros x h.
  match (bound.range &x) with | low high end.
  lemma above : (Bin.Signed.Negative half < convert.into.bin.signed x)%b.
  {
    match &low with | same | larger end.
    - lemma e : convert.into.bin.signed Min = convert.into.bin.signed x.
      {
        leibniz minimum.specification in |- *.
        ipso &same.
      }
      ex (&h (symm (injectivity &e))) quodlibet.
    - ipso &larger.
  }
  lemma differenced : x - One = convert.from.bin.signed (convert.into.bin.signed x - 1)%b.
  {
    leibniz (wrapping.difference &x One), one.specification in |- *.
    quod idem est.
  }
  leibniz &differenced in |- *.
  lemma lowered_low : (Bin.Signed.Negative half <= convert.into.bin.signed x - 1)%b.
  {
    lemma least : (Bin.Signed.Negative half + 1 <= convert.into.bin.signed x)%b.
    {
      mutatis mutandis in &above |- *.
      ipso (modus aequans (Integer.order.incrementation.specification _ _), &above).
    }
    lemma restored : (Bin.Signed.Negative half + 1 - 1 = Bin.Signed.Negative half)%b.
    {
      mutatis mutandis in |- *.
      ipso (Integer.subtraction.inversion.addition _ _).
    }
    match &least with | same | smaller end.
    - leibniz <- &same, &restored in |- *.
      ipso (disjoin (refl (Bin.Signed.Negative half)), _).
    - lemma lowered
        : (Bin.Signed.Negative half + 1 - 1 < convert.into.bin.signed x - 1)%b.
      {
        mutatis mutandis in &smaller |- *.
        ipso (Integer.order.subtraction.left.monotonicity _ _ _ &smaller).
      }
      leibniz &restored in &lowered.
      ipso (disjoin _, &lowered).
  }
  lemma lowered_high : (convert.into.bin.signed x - 1 <= convert.into.bin.signed Max)%b.
  {
    lemma lowered : (convert.into.bin.signed x - 1 < convert.into.bin.signed x)%b.
    {
      mutatis mutandis in |- *.
      ipso (Integer.order.decrementation.extensivity _).
    }
    ipso (disjoin _, (Closure.Reflexive.right.absorption &lowered &high)).
  }
  ipso (wrapping.retraction (convert.into.bin.signed &x - 1)%b (conjoin &lowered_low, &lowered_high)).
Qed.

(* Signed.Theory.decrementation.extensivity *)
Theorem extensivity : forall (x : T), ~ (x = Min) -> x - One < x.
Proof.
  intros x h.
  lemma g : (convert.into.bin.signed x - 1 < convert.into.bin.signed x)%b.
  {
    mutatis mutandis in |- *.
    ipso (Integer.order.decrementation.extensivity _).
  }
  leibniz <- (decrementation.exactness &x &h) in &g.
  ipso (modus aequans (order.strict.specification (&x - One) &x), &g).
Qed.

End decrementation. (* Signed.Theory.decrementation *)

Module comparison. (* Signed.Theory.comparison *)

(* Signed.Theory.comparison.specification *)
Theorem specification
  : forall (x : T) (y : T),
      (compare x y = Comparison.Less <-> x < y) /\ (compare x y = Comparison.Equal <-> x = y).
Proof.
  intros x y.
  leibniz (conversion.comparison &x &y) in |- *.
  let proof s := Bin.Signed.comparison.specification (convert.into.bin.signed &x) (convert.into.bin.signed &y).
  match &s with | strict equality end.
  divide et impera.
  - divide et impera.
    + intro c.
      ipso (modus aequans (order.strict.specification &x &y), (modus aequans &strict, &c)).
    + intro h.
      ipso (modus aequans &strict, (modus aequans (order.strict.specification &x &y), &h)).
  - divide et impera.
    + intro c.
      ipso (injectivity (modus aequans &equality, &c)).
    + intro e.
      ipso (modus aequans &equality, (congru convert.into.bin.signed, &e)).
Qed.

(* Signed.Theory.comparison.antisymmetry *)
Theorem antisymmetry
  : forall (x : T) (y : T), compare x y = Comparison.transpose (compare y x).
Proof.
  intros x y.
  leibniz (conversion.comparison &x &y), (conversion.comparison &y &x) in |- *.
  ipso (Bin.Signed.comparison.antisymmetry (convert.into.bin.signed &x) (convert.into.bin.signed &y)).
Qed.

End comparison. (* Signed.Theory.comparison *)

End Theory. (* Signed.Theory *)
