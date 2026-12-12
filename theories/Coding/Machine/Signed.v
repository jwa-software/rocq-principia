(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Coding.Machine.Bit.
From Principia Require Import Coding.Machine.Modular.
From Principia Require Import Core.All.
From Principia Require Import Types.Base.Bool.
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
From Principia Require Import Types.Typeclass.Add.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Div.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Modulo.
From Principia Require Import Types.Typeclass.Mul.
From Principia Require Import Types.Typeclass.Negate.
From Principia Require Import Types.Typeclass.Not.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Sub.
From Principia Require Import Types.Typeclass.Xor.

Import Nat.Fast.Bits.

#[local]
Unset Elimination Schemes.

(* Two numbers below [h] do not add up to twice [h] or more. *)
(* Signed.low_low_exclusion *)
#[local]
Lemma low_low_exclusion
  : \forall (a : \Nat0) (b : \Nat0) (s : \Nat0) (h : \Nat0),
      (a < h -> b < h -> a \add b = (h \add h) \add s -> \Falsum)%n0.
Proof.
  intros a b s h la lb e.
  let proof first := Nat0.Law.addition.order.strict.monotonicity &a &b &h &lb.
  let proof second := Nat0.Law.addition.order.strict.monotonicity &h &a &h &la.
  leibniz (Nat0.Law.addition.commutativity &h &a) in &second.
  let proof below := Nat0.Law.order.strict.transitivity &first &second.
  leibniz &e in &below.
  let proof wide := Nat0.Law.addition.right.order.extensivity &s (&h \add &h).
  leibniz (Nat0.Law.addition.commutativity &s (&h \add &h)) in &wide.
  ex
    (Nat0.Law.order.strict.irreflexivity _ (Closure.Reflexive.Law.left.absorption &wide &below))
    quodlibet.
Qed.

(* A number at or above [h] and any other do not add up to less than [h]. *)
(* Signed.high_low_exclusion *)
#[local]
Lemma high_low_exclusion
  : \forall (a : \Nat0) (b : \Nat0) (s : \Nat0) (h : \Nat0),
      (h <= b -> s < h -> a \add b = s -> \Falsum)%n0.
Proof.
  intros a b s h hb ls e.
  let proof wide := Nat0.Law.addition.right.order.extensivity &a &b.
  leibniz &e in &wide.
  let proof small := Closure.Reflexive.Law.left.absorption &wide &ls.
  ex
    (Nat0.Law.order.strict.irreflexivity _ (Closure.Reflexive.Law.right.absorption &small &hb))
    quodlibet.
Qed.

(* A number below [h] and one below twice [h] do not add up to twice [h] and
 * [h] more.
 *)
(* Signed.low_high_exclusion *)
#[local]
Lemma low_high_exclusion
  : \forall (a : \Nat0) (b : \Nat0) (s : \Nat0) (h : \Nat0),
      (a < h -> b < h \add h -> h <= s -> a \add b = (h \add h) \add s -> \Falsum)%n0.
Proof.
  intros a b s h la lb above e.
  let proof first := Nat0.Law.addition.order.strict.monotonicity &b &a &h &la.
  leibniz
    -> (Nat0.Law.addition.commutativity &b &a),
    -> (Nat0.Law.addition.commutativity &b &h)
    in &first.
  let proof second := Nat0.Law.addition.order.strict.monotonicity &h &b (&h \add &h) &lb.
  let proof below := Nat0.Law.order.strict.transitivity &first &second.
  leibniz
    -> &e,
    -> (Nat0.Law.addition.commutativity &h (&h \add &h))
    in &below.
  let proof wide := Nat0.Law.addition.order.monotonicity (&h \add &h) &h &s &above.
  ex
    (Nat0.Law.order.strict.irreflexivity _ (Closure.Reflexive.Law.left.absorption &wide &below))
    quodlibet.
Qed.

(* Two numbers at or above [h] do not add up to less than twice [h]. *)
(* Signed.high_high_exclusion *)
#[local]
Lemma high_high_exclusion
  : \forall (a : \Nat0) (b : \Nat0) (s : \Nat0) (h : \Nat0),
      (h <= a -> h <= b -> s < h \add h -> a \add b = s -> \Falsum)%n0.
Proof.
  intros a b s h ha hb ls e.
  let proof wide := Nat0.Law.addition.order.accumulation &h &h &a &b &ha &hb.
  leibniz &e in &wide.
  ex
    (Nat0.Law.order.strict.irreflexivity _ (Closure.Reflexive.Law.left.absorption &wide &ls))
    quodlibet.
Qed.

(* Stated for every [n], so that no step compares two closed numbers of the
 * size of the modulus.
 *)
(* Signed.subtraction_vanishing *)
#[local]
Lemma subtraction_vanishing : \forall (n : \Integer), (n \sub n) = Integer.Zero.
Proof.
  intro n.
  ipso (Integer.Law.addition.right.inverse &n).
Qed.

(* Twice a value is the value added to itself; [10] is two in binary digits. *)
(* Signed.bin_doubling *)
#[local]
Lemma bin_doubling : \forall (z : Bin.Signed), (10 \mul z = z \add z)%b.
Proof.
  intro z.
  mutatis mutandis (Bin.Signed -> \Integer), (\Nat.Fast -> \Nat) in |- *.
  let w := Bin.Signed.convert.into.integer &z in |- *.
  lemma two : Integer.Positive (Nat.append.bit false Nat.One) = (1 \add 1)%z.
  {
    quod idem est.
  }
  leibniz
    -> &two,
    -> (Integer.Law.multiplication.right.distributivity.over.addition &w 1%z 1%z),
    -> (Integer.Law.multiplication.left.identity &w)
    in |- *.
  quod idem est.
Qed.

(* A number is twice its half plus its remainder by two. *)
(* Signed.halving_reconstruction *)
#[local]
Lemma halving_reconstruction
  : \forall (u : \Nat0.Fast),
      (Nat0.Fast.halve u \add Nat0.Fast.halve u \add u \modulo 10%nat_fast = u)%nat0_fast.
Proof.
  intro u.
  mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
  let w := Nat0.Fast.convert.into.nat0 &u in |- *.
  match (Nat0.Law.division.specification &w (Nat.append.bit false Nat.One)) with
  | sum _ end.
  lemma twice
    : \forall (n : \Nat0), (n \mul Nat0.Positive (Nat.append.bit false Nat.One) = n \add n).
  {
    intro n.
    ipso (Nat0.Law.multiplication.right.doubling &n).
  }
  leibniz (&twice (&w \div Nat.append.bit false Nat.One)) in &sum.
  ipso &sum.
Qed.

(* Signed.halving_rearrangement *)
#[local]
Lemma halving_rearrangement
  : \forall (q : \Nat0) (r : \Nat0) (h : \Nat0),
      (((q \add q) \add r) \add (((h \add h) \add (h \add h)) \add 0)
        = (((q \add h) \add (q \add h)) \add r) \add (h \add h))%n0.
Proof.
  intros q r h.
  lemma paired : ((&q \add &h) \add (&q \add &h) = (&q \add &q) \add (&h \add &h)).
  {
    leibniz?
      (Nat0.Law.addition.associativity &q &h (&q \add &h)),
      (Nat0.Law.addition.left.commutativity &h &q &h),
      (Nat0.Law.addition.associativity &q &q (&h \add &h))
      in |- *.
    quod idem est.
  }
  leibniz?
    (Nat0.Law.addition.right.identity ((&h \add &h) \add (&h \add &h))),
    &paired,
    (Nat0.Law.addition.associativity (&q \add &q) (&h \add &h) &r),
    (Nat0.Law.addition.commutativity (&h \add &h) &r),
    (Nat0.Law.addition.associativity (&q \add &q) &r (&h \add &h)),
    (Nat0.Law.addition.associativity ((&q \add &q) \add &r) (&h \add &h) (&h \add &h))
    in |- *.
  quod idem est.
Qed.

(* The half of a number below [d] is not [d] or more. *)
(* Signed.kept_low_exclusion *)
#[local]
Lemma kept_low_exclusion
  : \forall (u : \Nat0.Fast) (v : \Nat0.Fast) (d : \Nat.Fast),
      v
      = (Nat0.Fast.halve u
        \add Bit.convert.into.nat0.fast 0%bit \mul Nat0.Fast.Positive d)%nat0_fast ->
      (u < Nat0.Fast.Positive d)%nat0_fast ->
      (Nat0.Fast.Positive d <= v)%nat0_fast ->
      \Falsum.
Proof.
  intros u v d e small big.
  lemma shape : &v = Nat0.Fast.halve &u.
  {
    match (Nat0.Fast.Law.addition.identity (Nat0.Fast.halve &u)) with | _ right end.
    leibniz &e in |- *.
    ipso &right.
  }
  mutatis mutandis (\Nat0.Fast -> \Nat0) in &shape, &small, &big.
  let proof bound
    : (Nat0.halve (Nat0.Fast.convert.into.nat0 &u) <= Nat0.Fast.convert.into.nat0 &u)%n0
    := Nat0.Law.division.quotient.boundedness
        (Nat0.Fast.convert.into.nat0 &u) (Nat.append.bit false Nat.One).
  leibniz (symm &shape) in &bound.
  let proof below := Closure.Reflexive.Law.left.absorption &bound &small.
  ex
    (Nat0.Law.order.strict.irreflexivity _ (Closure.Reflexive.Law.right.absorption &below &big))
    quodlibet.
Qed.

(* The half of a number with [d] added is not below [d]. *)
(* Signed.kept_high_exclusion *)
#[local]
Lemma kept_high_exclusion
  : \forall (u : \Nat0.Fast) (v : \Nat0.Fast) (d : \Nat.Fast),
      v
      = (Nat0.Fast.halve u
        \add Bit.convert.into.nat0.fast 1%bit \mul Nat0.Fast.Positive d)%nat0_fast ->
      (v < Nat0.Fast.Positive d)%nat0_fast ->
      \Falsum.
Proof.
  intros u v d e small.
  lemma shape : &v = (Nat0.Fast.halve &u \add Nat0.Fast.Positive &d).
  {
    ipso &e.
  }
  mutatis mutandis (\Nat0.Fast -> \Nat0) in &shape, &small.
  let proof wide
    := Nat0.Law.addition.right.order.extensivity
        (Nat0.halve (Nat0.Fast.convert.into.nat0 &u))
        (Nat0.Positive (Nat.Fast.convert.into.nat &d)).
  leibniz (symm &shape) in &wide.
  ex
    (Nat0.Law.order.strict.irreflexivity _ (Closure.Reflexive.Law.left.absorption &wide &small))
    quodlibet.
Qed.

(* Signed.remainder_difference *)
#[local]
Lemma remainder_difference
  : \forall (r : \Nat0.Fast),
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
Parameter Inline Bits : \Universe.

(* The number of values. *)
(* Signed.Width.modulus *)
Parameter Inline modulus : \Nat.Fast.

(* Half the number of values: the values run from its negative to one below
 * it.
 *)
(* Signed.Width.half *)
Parameter Inline half : \Nat.Fast.

(* The number of values and a half more. *)
(* Signed.Width.beyond *)
Parameter Inline beyond : \Nat.Fast.

Module bit. (* Signed.Width.bit *)

(* Signed.Width.bit.highest *)
Parameter Inline highest : Bits -> Bit.

End bit. (* Signed.Width.bit *)

Module convert. (* Signed.Width.convert *)

Module into. (* Signed.Width.convert.into *)

Module nat0. (* Signed.Width.convert.into.nat0 *)

(* Signed.Width.convert.into.nat0.fast *)
Parameter Inline fast : Bits -> \Nat0.Fast.

End nat0. (* Signed.Width.convert.into.nat0 *)

End into. (* Signed.Width.convert.into *)

Module from. (* Signed.Width.convert.from *)

Module nat0. (* Signed.Width.convert.from.nat0 *)

(* Signed.Width.convert.from.nat0.fast *)
Parameter Inline fast : \Nat0.Fast -> Bits.

End nat0. (* Signed.Width.convert.from.nat0 *)

End from. (* Signed.Width.convert.from *)

End convert. (* Signed.Width.convert *)

Module shift. (* Signed.Width.shift *)

(* Signed.Width.shift.left *)
Parameter Inline left : Bits -> \Nat0.Fast -> Bits.

(* To the right, a copy of the highest bit at each place the bits leave. *)
(* Signed.Width.shift.right *)
Parameter Inline right : Bits -> \Nat0.Fast -> Bits.

End shift. (* Signed.Width.shift *)

Module Law. (* Signed.Width.Law *)

Module half. (* Signed.Width.Law.half *)

(* Signed.Width.Law.half.exceedance *)
Parameter exceedance : (1 < Nat0.Fast.Positive half)%nat0_fast.

End half. (* Signed.Width.Law.half *)

Module modulus. (* Signed.Width.Law.modulus *)

(* Signed.Width.Law.modulus.specification *)
Parameter specification : modulus = (half \add half).

End modulus. (* Signed.Width.Law.modulus *)

Module beyond. (* Signed.Width.Law.beyond *)

(* Signed.Width.Law.beyond.specification *)
Parameter specification : beyond = (modulus \add half).

End beyond. (* Signed.Width.Law.beyond *)

Module conversion. (* Signed.Width.Law.conversion *)

(* Signed.Width.Law.conversion.boundedness *)
Parameter boundedness
  : \forall (x : Bits), (convert.into.nat0.fast x < Nat0.Fast.Positive modulus)%nat0_fast.

(* Signed.Width.Law.conversion.reduction *)
Parameter reduction
  : \forall (n : \Nat0.Fast),
      convert.into.nat0.fast (convert.from.nat0.fast n) = (n \modulo modulus).

(* Signed.Width.Law.conversion.section *)
Parameter section
  : \forall (x : Bits), convert.from.nat0.fast (convert.into.nat0.fast x) = x.

Module highest. (* Signed.Width.Law.conversion.highest *)

(* Signed.Width.Law.conversion.highest.clear *)
Parameter clear
  : \forall (x : Bits),
      bit.highest x = Bit.Zero ->
      (convert.into.nat0.fast x < Nat0.Fast.Positive half)%nat0_fast.

(* Signed.Width.Law.conversion.highest.set *)
Parameter set
  : \forall (x : Bits),
      bit.highest x = Bit.One ->
      (Nat0.Fast.Positive half <= convert.into.nat0.fast x)%nat0_fast.

End highest. (* Signed.Width.Law.conversion.highest *)

Module shifting. (* Signed.Width.Law.conversion.shifting *)

Module right. (* Signed.Width.Law.conversion.shifting.right *)

(* Signed.Width.Law.conversion.shifting.right.halving *)
Parameter halving
  : \forall (x : Bits),
      (convert.into.nat0.fast (shift.right x 1)
        = Nat0.Fast.halve (convert.into.nat0.fast x)
          \add Bit.convert.into.nat0.fast (bit.highest x) \mul Nat0.Fast.Positive half)%nat0_fast.

End right. (* Signed.Width.Law.conversion.shifting.right *)

End shifting. (* Signed.Width.Law.conversion.shifting *)

End conversion. (* Signed.Width.Law.conversion *)

End Law. (* Signed.Width.Law *)

End Width. (* Signed.Width *)

(* The signed integer of a width in two's complement: its type, its
 * operations through the number its bits are read as, and their laws, for
 * every width.
 *)
Module Model (W : Width). (* Signed.Model *)

(* Signed.Model.T *)
Inductive T : \Universe :=
  | introduction : W.Bits -> T.

(* The number of values, the arithmetic wrapping modulo it. *)
(* Signed.Model.modulus *)
(* [\Nat.Fast] *)
Definition modulus := W.modulus.

(* Half the number of values. *)
(* Signed.Model.half *)
(* [\Nat.Fast] *)
Definition half := W.half.

(* The number of values and a half more. *)
(* Signed.Model.beyond *)
(* [\Nat.Fast] *)
Definition beyond := W.beyond.

Module reinterpret. (* Signed.Model.reinterpret *)

(* The bits read as a number in base two, the most significant first, from 0
 * to one below the modulus. The arithmetic is proved through this value, and
 * [convert.into.bin.signed] takes the signed value from it.
 *)
(* Signed.Model.reinterpret.unsigned *)
(* [T -> \Nat0.Fast] *)
Definition unsigned := \fun (x : T) .
  match x with
  | Model.introduction a => W.convert.into.nat0.fast a
  end.

End reinterpret. (* Signed.Model.reinterpret *)

Module bit. (* Signed.Model.bit *)

(* The top bit, [1] for a negative value. *)
(* Signed.Model.bit.sign *)
(* [T -> Bit] *)
Definition sign := \fun (x : T) .
  match x with
  | Model.introduction a => W.bit.highest a
  end.

End bit. (* Signed.Model.bit *)

(* Signed.Model.Zero *)
(* [T] *)
Definition Zero := Model.introduction (W.convert.from.nat0.fast 0%nat0_fast).

(* Signed.Model.One *)
(* [T] *)
Definition One := Model.introduction (W.convert.from.nat0.fast 1%nat0_fast).

(* The least value, the negative of [half]: the top bit alone. *)
(* Signed.Model.Min *)
(* [T] *)
Definition Min := Model.introduction (W.convert.from.nat0.fast (Nat0.Fast.Positive half)).

(* The greatest value, one below [half]: every bit but the top one. *)
(* Signed.Model.Max *)
(* [T] *)
Definition Max :=
  Model.introduction
    (W.convert.from.nat0.fast
      (Nat0.Fast.sub.saturating (Nat0.Fast.Positive half) 1%nat0_fast)).

Module shift. (* Signed.Model.shift *)

(* Signed.Model.shift.left *)
(* [T -> \Nat0.Fast -> T] *)
Definition left := \fun (x : T) (k : \Nat0.Fast) .
  match x with
  | Model.introduction a => Model.introduction (W.shift.left a k)
  end.

(* [k] places toward the least significant end, the sign bit copied in at the
 * other.
 *)
(* Signed.Model.shift.right *)
(* [T -> \Nat0.Fast -> T] *)
Definition right := \fun (x : T) (k : \Nat0.Fast) .
  match x with
  | Model.introduction a => Model.introduction (W.shift.right a k)
  end.

End shift. (* Signed.Model.shift *)

Module append. (* Signed.Model.append *)

(* [x] with [b] written after its lowest bit, the highest bit dropped; [10]
 * is two in binary digits.
 *)
(* Signed.Model.append.bit *)
(* [Bit -> T -> T] *)
Definition bit := \fun (b : Bit) (x : T) .
  match x with
  | Model.introduction a =>
      Model.introduction
        (W.convert.from.nat0.fast
          (10 \mul W.convert.into.nat0.fast a \add Bit.convert.into.nat0.fast b)%nat0_fast)
  end.

End append. (* Signed.Model.append *)

Module add. (* Signed.Model.add *)

Module with'. (* Signed.Model.add.with' *)

(* The carry out and the sum of [carried \add x \add y] read without a sign: the
 * carry is set when the sum of the numbers is not below the modulus.
 *)
(* Signed.Model.add.with'.carry *)
(* [Bit -> T -> T -> Bit \Product T] *)
Definition carry := \fun (carried : Bit) (x : T) (y : T) .
  match x, y with
  | Model.introduction a, Model.introduction b =>
      let sum :=
        (Bit.convert.into.nat0.fast carried
          \add W.convert.into.nat0.fast a \add W.convert.into.nat0.fast b) in
      (match (sum <=> (Nat0.Fast.Positive modulus)) with
       | Comparison.Less    => 0%bit
       | Comparison.Equal   => 1%bit
       | Comparison.Greater => 1%bit
       end \product (Model.introduction (W.convert.from.nat0.fast sum)))
  end.

(* The overflow flag and the sum of [x \add y]: the flag is set when [x] and [y]
 * have the same sign and the sum the other, the true sum lying outside the
 * range.
 *)
(* Signed.Model.add.with'.overflow *)
(* [T -> T -> Bit \Product T] *)
Definition overflow := \fun (x : T) (y : T) .
  let flag :=
    (\not ((bit.sign x) \xor (bit.sign y))) \and
      ((bit.sign (\pi_2 (add.with'.carry 0 x y))) \xor (bit.sign x)) in
  (flag \product \pi_2 (add.with'.carry 0 x y)).

End with'. (* Signed.Model.add.with' *)

End add. (* Signed.Model.add *)

(* Signed.Model.add *)
(* [T -> T -> T] *)
Definition add := \fun (x : T) (y : T) .
  match x, y with
  | Model.introduction a, Model.introduction b =>
      Model.introduction
        (W.convert.from.nat0.fast
          (W.convert.into.nat0.fast a \add W.convert.into.nat0.fast b))
  end.

#[export]
Instance T_add
  : Add T T T :=
  {| Add.add := add |}.

Module sub. (* Signed.Model.sub *)

Module with'. (* Signed.Model.sub.with' *)

(* The borrow out and the difference of [x \sub y \sub borrowed] read without a
 * sign: the borrow is set when the number of [x] is below what is taken from
 * it, and the modulus is lent to [x] before the subtraction.
 *)
(* Signed.Model.sub.with'.borrow *)
(* [Bit -> T -> T -> Bit \Product T] *)
Definition borrow := \fun (borrowed : Bit) (x : T) (y : T) .
  match x, y with
  | Model.introduction a, Model.introduction b =>
      let taken :=
        (Bit.convert.into.nat0.fast borrowed \add W.convert.into.nat0.fast b) in
      (match ((W.convert.into.nat0.fast a) <=> taken) with
       | Comparison.Less    => 1%bit
       | Comparison.Equal   => 0%bit
       | Comparison.Greater => 0%bit
       end \product
        (Model.introduction
          (W.convert.from.nat0.fast
            (Nat0.Fast.sub.saturating
              (W.convert.into.nat0.fast a \add Nat0.Fast.Positive modulus) taken))))
  end.

(* The overflow flag and the difference of [x \sub y]: the flag is set when [x]
 * and [y] have different signs and the difference has the sign of [y], the
 * true difference lying outside the range.
 *)
(* Signed.Model.sub.with'.overflow *)
(* [T -> T -> Bit \Product T] *)
Definition overflow := \fun (x : T) (y : T) .
  let flag :=
    ((bit.sign x) \xor (bit.sign y)) \and
      ((bit.sign (\pi_2 (sub.with'.borrow 0 x y))) \xor (bit.sign x)) in
  (flag \product \pi_2 (sub.with'.borrow 0 x y)).

End with'. (* Signed.Model.sub.with' *)

End sub. (* Signed.Model.sub *)

(* Signed.Model.sub *)
(* [T -> T -> T] *)
Definition sub := \fun (x : T) (y : T) .
  match x, y with
  | Model.introduction a, Model.introduction b =>
      Model.introduction
        (W.convert.from.nat0.fast
          (Nat0.Fast.sub.saturating
            (W.convert.into.nat0.fast a \add Nat0.Fast.Positive modulus)
            (W.convert.into.nat0.fast b)))
  end.

#[export]
Instance T_sub
  : Sub T T T :=
  {| Sub.sub := sub |}.

(* The two's complement: [x] taken from [Zero], wrapping. *)
(* Signed.Model.negate *)
(* [T -> T] *)
Definition negate := \fun (x : T) . Zero \sub x.

#[export]
Instance T_negate
  : Negate T T :=
  {| Negate.negate := negate |}.

(* Signed.Model.mul *)
(* [T -> T -> T] *)
Definition mul := \fun (x : T) (y : T) .
  match x, y with
  | Model.introduction a, Model.introduction b =>
      Model.introduction
        (W.convert.from.nat0.fast
          (W.convert.into.nat0.fast a \mul W.convert.into.nat0.fast b))
  end.

#[export]
Instance T_mul
  : Mul T T T :=
  {| Mul.mul := mul |}.

Module convert. (* Signed.Model.convert *)

Module into. (* Signed.Model.convert.into *)

(* Signed.Model.convert.into.bits *)
(* [T -> W.Bits] *)
Definition bits := \fun (x : T) .
  match x with
  | Model.introduction a => a
  end.

Module bin. (* Signed.Model.convert.into.bin *)

(* The value in two's complement: the unsigned value, less the modulus when
 * the sign bit is set.
 *)
(* Signed.Model.convert.into.bin.signed *)
(* [T -> Bin.Signed] *)
Definition signed := \fun (x : T) .
  Bin.Signed.sub.nat0.fast
    (reinterpret.unsigned x)
    (Nat0.Fast.Positive modulus \mul Bit.convert.into.nat0.fast (bit.sign x)).

End bin. (* Signed.Model.convert.into.bin *)

(* [x] as a literal, in decimal; zero prints as [0], not [-0]. *)
(* Signed.Model.convert.into.numeral *)
(* [T -> Literal.Signed] *)
Definition numeral := \fun (x : T) .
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

End into. (* Signed.Model.convert.into *)

Module from. (* Signed.Model.convert.from *)

(* Signed.Model.convert.from.bits *)
(* [W.Bits -> T] *)
Definition bits := \fun (a : W.Bits) . Model.introduction a.

Module nat. (* Signed.Model.convert.from.nat *)

(* [p] modulo the modulus, read back in two's complement. *)
(* Signed.Model.convert.from.nat.fast *)
(* [\Nat.Fast -> T] *)
Definition fast := \fun (p : \Nat.Fast) .
  Model.introduction (W.convert.from.nat0.fast (Nat0.Fast.Positive p)).

End nat. (* Signed.Model.convert.from.nat *)

Module nat0. (* Signed.Model.convert.from.nat0 *)

(* [n] modulo the modulus. The case analysis comes first, so that the
 * conversion of a number that is a variable does not unfold into its bits.
 *)
(* Signed.Model.convert.from.nat0.fast *)
(* [\Nat0.Fast -> T] *)
Definition fast := \fun (n : \Nat0.Fast) .
  match n with
  | Nat0.Fast.Zero       => Zero
  | Nat0.Fast.Positive p => convert.from.nat.fast p
  end.

End nat0. (* Signed.Model.convert.from.nat0 *)

Module bin. (* Signed.Model.convert.from.bin *)

(* [z] modulo the modulus into the range: its positive part less its negative
 * part, wrapping.
 *)
(* Signed.Model.convert.from.bin.signed *)
(* [Bin.Signed -> T] *)
Definition signed := \fun (z : Bin.Signed) .
  (convert.from.nat0.fast (Bin.Signed.ramp z))
  \add (\negate (convert.from.nat0.fast (Bin.Signed.ramp (\negate z)))).

End bin. (* Signed.Model.convert.from.bin *)

(* A literal within the range, in decimal or hexadecimal, read in binary; any
 * wider is refused.
 *)
(* Signed.Model.convert.from.numeral *)
(* [Literal.Signed -> Option T] *)
Definition numeral := \fun (s : Literal.Signed) .
  let positive := \fun (v : \Nat0.Fast) .
    match (v <=> (Nat0.Fast.Positive half)) with
    | Comparison.Less    => Some (convert.from.nat0.fast v)
    | Comparison.Equal   => None
    | Comparison.Greater => None
    end in
  let negative := \fun (v : \Nat0.Fast) .
    match (v <=> (Nat0.Fast.Positive half)) with
    | Comparison.Less    => Some (\negate (convert.from.nat0.fast v))
    | Comparison.Equal   => Some (\negate (convert.from.nat0.fast v))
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

End from. (* Signed.Model.convert.from *)

End convert. (* Signed.Model.convert *)

(* From here to the end of the module a [T] stands where a [Bin.Signed] is
 * expected, read as its value; the conversion is printed.
 *)
#[local]
Coercion convert.into.bin.signed : T >-> Bin.Signed.
#[export]
Add Printing Coercion convert.into.bin.signed.

Module mul. (* Signed.Model.mul *)

Module with'. (* Signed.Model.mul.with' *)

(* The flag and the wrapped product: the flag is set when the product of the
 * signed values lies outside the range, below [Min] or above [Max].
 *)
(* Signed.Model.mul.with'.overflow *)
(* [T -> T -> Bit \Product T] *)
Definition overflow := \fun (x : T) (y : T) .
  (match
    ((convert.into.bin.signed x \mul convert.into.bin.signed y) <=> (convert.into.bin.signed Min))
    with
   | Comparison.Less    => 1%bit
   | Comparison.Equal   => 0%bit
   | Comparison.Greater =>
    match
      ((convert.into.bin.signed x \mul convert.into.bin.signed y) <=> (convert.into.bin.signed Max))
      with
    | Comparison.Less    => 0%bit
    | Comparison.Equal   => 0%bit
    | Comparison.Greater => 1%bit
    end
   end \product
    (x \mul y)).

End with'. (* Signed.Model.mul.with' *)

End mul. (* Signed.Model.mul *)

(* The quotient through [Bin.Signed], toward zero, [None] when [y] is zero.
 * [Bin.Signed.divide] takes a positive divisor, so the divisor's sign is
 * matched here; [Min] over -1 wraps to itself.
 *)
(* Signed.Model.divide *)
(* [T -> T -> Option T] *)
Definition divide := \fun (x : T) (y : T) .
  match convert.into.bin.signed y with
  | Bin.Signed.Negative d => Some (convert.from.bin.signed (\negate ((x : Bin.Signed) \div d)))
  | Bin.Signed.Zero       => None
  | Bin.Signed.Positive d => Some (convert.from.bin.signed ((x : Bin.Signed) \div d))
  end.

#[export]
Instance T_div
  : Div T T (Option T) :=
  {| Div.div := divide |}.

(* The remainder of [divide] through [Bin.Signed], with the sign of [x], [None]
 * when [y] is zero; it is always below [y] in size, so it fits.
 *)
(* Signed.Model.modulo *)
(* [T -> T -> Option T] *)
Definition modulo := \fun (x : T) (y : T) .
  match convert.into.bin.signed y with
  | Bin.Signed.Negative d => Some (convert.from.bin.signed ((x : Bin.Signed) \modulo d))
  | Bin.Signed.Zero       => None
  | Bin.Signed.Positive d => Some (convert.from.bin.signed ((x : Bin.Signed) \modulo d))
  end.

#[export]
Instance T_modulo
  : Modulo T T (Option T) :=
  {| Modulo.modulo := modulo |}.

(* Signed.Model.LessThan *)
(* [T -> T -> \Prop] *)
Definition LessThan := \fun (x : T) (y : T) .
  (convert.into.bin.signed x < convert.into.bin.signed y)%b.

(* Signed.Model.LessThanOrEqualTo *)
(* [T -> T -> \Prop] *)
Definition LessThanOrEqualTo := Closure.Reflexive LessThan.

(* Signed.Model.equal_to *)
(* [T -> T -> \Bool] *)
Definition equal_to := \fun (x : T) (y : T) .
  ((convert.into.bin.signed x) == (convert.into.bin.signed y)).

(* Signed.Model.less_than *)
(* [T -> T -> \Bool] *)
Definition less_than := \fun (x : T) (y : T) .
  ((convert.into.bin.signed x) \precedes (convert.into.bin.signed y)).

#[local]
Notation "x < y" := (LessThan x y) (only parsing)
  : principia_signed_scope.
#[local]
Notation "x <= y" := (LessThanOrEqualTo x y) (only parsing)
  : principia_signed_scope.
#[local]
Bind Scope principia_signed_scope with T.
#[local]
Open Scope principia_signed_scope.

(* [half] is below the modulus, twice [half]. *)
Module Law1. (* Signed.Model.Law *)

(* Signed.Model.Law.half_boundedness *)
#[local]
Lemma half_boundedness
  : (Nat0.Fast.Positive half < Nat0.Fast.Positive modulus)%nat0_fast.
Proof.
  unfold Nat0.Fast.LessThan in |- *.
  exists half.
  ipso (symm (congru Nat0.Fast.Positive, W.Law.modulus.specification)).
Qed.

(* Signed.Model.Law.half_doubling *)
#[local]
Lemma half_doubling
  : (Nat0.Fast.Positive half \add Nat0.Fast.Positive half = Nat0.Fast.Positive modulus).
Proof.
  ipso (symm (congru Nat0.Fast.Positive, W.Law.modulus.specification)).
Qed.

(* The modulus, taken once or not at all, leaves no remainder by itself. *)
(* Signed.Model.Law.modulus_vanishing *)
#[local]
Lemma modulus_vanishing
  : \forall (c : Bit),
      ((Nat0.Fast.Positive modulus \mul Bit.convert.into.nat0.fast c) \modulo modulus
      = 0)%nat0_fast.
Proof.
  intro c.
  match &c with | Zero | One end.
  - ipso
      (Modular.Law.remainder.identity 0%nat0_fast modulus (Modular.Law.divisor.positivity modulus)).
  - match (Nat0.Fast.Law.multiplication.identity (Nat0.Fast.Positive modulus)) with | _ right end.
    lemma shape
      : (Nat0.Fast.Positive modulus \mul Bit.convert.into.nat0.fast 1%bit)%nat0_fast
        = Nat0.Fast.Positive modulus.
    {
      ipso &right.
    }
    leibniz &shape in |- *.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    let u := Nat.Fast.convert.into.nat modulus in |- *.
    lemma sum : ((Nat0.Positive Nat.One \mul Nat0.Positive &u) \add Nat0.Zero = Nat0.Positive &u).
    {
      leibniz
        -> (Nat0.Law.multiplication.left.identity (Nat0.Positive &u)),
        -> (Nat0.Law.addition.right.identity (Nat0.Positive &u))
        in |- *.
      quod idem est.
    }
    match
      (Nat0.Law.division.uniqueness _ _ _ _ (&sum \conj (Nat0.Law.positive.order.positivity &u)))
      with | _ rest end.
    ipso &rest.
Qed.

(* The modulus taken once is the modulus. *)
(* Signed.Model.Law.modulus_unit *)
#[local]
Lemma modulus_unit
  : (Nat0.Fast.Positive modulus \mul Bit.convert.into.nat0.fast 1%bit)%nat0_fast
    = Nat0.Fast.Positive modulus.
Proof.
  match (Nat0.Fast.Law.multiplication.identity (Nat0.Fast.Positive modulus)) with | _ right end.
  ipso &right.
Qed.

(* Signed.Model.Law.modulus_remainder *)
#[local]
Lemma modulus_remainder : (Nat0.Fast.Positive modulus \modulo modulus = 0)%nat0_fast.
Proof.
  let proof vanished := modulus_vanishing 1%bit.
  leibniz modulus_unit in &vanished.
  ipso &vanished.
Qed.

Module reinterpretation. (* Signed.Model.Law.reinterpretation *)

(* Signed.Model.Law.reinterpretation.boundedness *)
Theorem boundedness : \forall (x : T), (reinterpret.unsigned x < modulus)%nat0_fast.
Proof.
  intros x.
  match &x with | introduction a end.
  ipso (W.Law.conversion.boundedness &a).
Qed.

(* Signed.Model.Law.reinterpretation.reduction *)
Theorem reduction
  : \forall (n : \Nat0.Fast),
      reinterpret.unsigned (convert.from.nat0.fast n) = (n \modulo modulus).
Proof.
  intros n.
  match &n with | Zero | Positive p end.
  - ipso (W.Law.conversion.reduction 0%nat0_fast).
  - ipso (W.Law.conversion.reduction (Nat0.Fast.Positive &p)).
Qed.

(* Signed.Model.Law.reinterpretation.zero *)
Theorem zero : reinterpret.unsigned Zero = 0%nat0_fast.
Proof.
  let proof read := reinterpretation.reduction 0%nat0_fast.
  leibniz
    (Modular.Law.remainder.identity 0%nat0_fast modulus (Modular.Law.divisor.positivity modulus))
    in &read.
  ipso &read.
Qed.

(* Signed.Model.Law.reinterpretation.one *)
Theorem one : reinterpret.unsigned One = 1%nat0_fast.
Proof.
  let proof read := reinterpretation.reduction 1%nat0_fast.
  leibniz
    (Modular.Law.remainder.identity 1%nat0_fast modulus
      (Nat0.Fast.Law.order.strict.transitivity W.Law.half.exceedance half_boundedness))
    in &read.
  ipso &read.
Qed.

(* Signed.Model.Law.reinterpretation.injectivity *)
Theorem injectivity
  : \forall {x : T} {y : T}, reinterpret.unsigned x = reinterpret.unsigned y -> x = y.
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
  leibniz
    -> (W.Law.conversion.section &a),
    -> (W.Law.conversion.section &b)
    in &same.
  leibniz &same in |- *.
  quod idem est.
Qed.

(* The sum of the numbers is below twice the modulus, so it is its remainder,
 * plus the modulus where the carry is set.
 *)
(* Signed.Model.Law.reinterpretation.carry *)
Theorem carry
  : \forall (carry : Bit) (x : T) (y : T),
      (Bit.convert.into.nat0.fast carry \add reinterpret.unsigned x \add reinterpret.unsigned y
        = (modulus : \Nat0.Fast) \mul Bit.convert.into.nat0.fast (\pi_1 (add.with'.carry carry x y))
          \add reinterpret.unsigned (\pi_2 (add.with'.carry carry x y))).
Proof.
  intros carry x y.
  match &x with | introduction a end.
  match &y with | introduction b end.
  let u := W.convert.into.nat0.fast &a.
  let v := W.convert.into.nat0.fast &b.
  lemma below
    : (Bit.convert.into.nat0.fast &carry \add &u \add &v
        < Nat0.Fast.Positive modulus \add Nat0.Fast.Positive modulus)%nat0_fast.
  {
    lemma unary
      : \forall (c : \Nat0) (m : \Nat0) (n : \Nat0) (k : \Nat0),
          (c \add m <= k)%n0 -> (n < k)%n0 -> (c \add m \add n < k \add k)%n0.
    {
      intros c m n k le less.
      let proof first := Nat0.Law.addition.order.strict.monotonicity (&c \add &m) &n &k &less.
      let proof second := Nat0.Law.addition.order.monotonicity &k (&c \add &m) &k &le.
      leibniz (Nat0.Law.addition.commutativity &k (&c \add &m)) in &second.
      ipso (Closure.Reflexive.Law.right.absorption &first &second).
    }
    let proof left := W.Law.conversion.boundedness &a.
    let proof right := W.Law.conversion.boundedness &b.
    lemma least
      : (Bit.convert.into.nat0.fast &carry \add &u <= Nat0.Fast.Positive modulus)%nat0_fast.
    {
      match &carry with | Zero | One end.
      - disj _, &left.
      - lemma facto
          : (1 \add W.convert.into.nat0.fast &a <= Nat0.Fast.Positive modulus)%nat0_fast.
        {
          mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &left |- *.
          let proof next := Nat0.Law.order.succession _ _ &left.
          leibniz
            (Nat0.Law.addition.commutativity
              (Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &a))
              (Nat0.Positive Nat.One))
            in &next.
          ipso &next.
        }
        ipso facto.
    }
    mutatis mutandis (\Nat0.Fast -> \Nat0) in &least, &right |- *.
    ipso (&unary _ _ _ _ &least &right).
  }
  let proof wrapped
    := Modular.Law.sum.wrapping
        (Bit.convert.into.nat0.fast &carry \add &u \add &v) modulus &below.
  leibniz
    (Nat0.Fast.Law.multiplication.commutativity
      (Nat0.Fast.Positive modulus)
      (Bit.convert.into.nat0.fast
        (\pi_1
          (add.with'.carry &carry (Model.introduction &a) (Model.introduction &b)))))
    in |- *.
  lemma read
    : \forall (n : \Nat0.Fast),
        W.convert.into.nat0.fast (W.convert.from.nat0.fast n) = (n \modulo modulus).
  {
    intro n.
    ipso (W.Law.conversion.reduction &n).
  }
  leibniz (symm (&read (Bit.convert.into.nat0.fast &carry \add &u \add &v))) in &wrapped.
  ipso &wrapped.
Qed.

(* Signed.Model.Law.reinterpretation.borrow *)
Theorem borrow
  : \forall (borrow : Bit) (x : T) (y : T),
      (reinterpret.unsigned x
        \add (modulus : \Nat0.Fast)
          \mul Bit.convert.into.nat0.fast (\pi_1 (sub.with'.borrow borrow x y))
        = reinterpret.unsigned y \add Bit.convert.into.nat0.fast borrow
          \add reinterpret.unsigned (\pi_2 (sub.with'.borrow borrow x y))).
Proof.
  intros borrow x y.
  match &x with | introduction a end.
  match &y with | introduction b end.
  let u := W.convert.into.nat0.fast &a.
  let v := W.convert.into.nat0.fast &b.
  let proof left := W.Law.conversion.boundedness &a.
  let proof right := W.Law.conversion.boundedness &b.
  lemma least
    : (Bit.convert.into.nat0.fast &borrow \add &v <= Nat0.Fast.Positive modulus)%nat0_fast.
  {
    match &borrow with | Zero | One end.
    - disj _, &right.
    - lemma facto
        : (1 \add W.convert.into.nat0.fast &b <= Nat0.Fast.Positive modulus)%nat0_fast.
      {
        mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &right |- *.
        let proof next := Nat0.Law.order.succession _ _ &right.
        leibniz
          (Nat0.Law.addition.commutativity
            (Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &b))
            (Nat0.Positive Nat.One))
          in &next.
        ipso &next.
      }
      ipso facto.
  }
  let proof wrapped
    := Modular.Law.difference.wrapping
        &u (Bit.convert.into.nat0.fast &borrow \add &v) modulus &left &least.
  leibniz
    -> (Nat0.Fast.Law.multiplication.commutativity
      (Nat0.Fast.Positive modulus)
      (Bit.convert.into.nat0.fast
        (\pi_1
          (sub.with'.borrow &borrow (Model.introduction &a) (Model.introduction &b))))),
    -> (Nat0.Fast.Law.addition.commutativity
      (reinterpret.unsigned (Model.introduction &b)) (Bit.convert.into.nat0.fast &borrow))
    in |- *.
  lemma read
    : \forall (n : \Nat0.Fast),
        W.convert.into.nat0.fast (W.convert.from.nat0.fast n) = (n \modulo modulus).
  {
    intro n.
    ipso (W.Law.conversion.reduction &n).
  }
  leibniz (symm (&read
        (Nat0.Fast.sub.saturating
          (&u \add Nat0.Fast.Positive modulus)
          (Bit.convert.into.nat0.fast &borrow \add &v)))) in &wrapped.
  ipso &wrapped.
Qed.

(* Signed.Model.Law.reinterpretation.addition *)
Theorem addition
  : \forall (x : T) (y : T),
      (reinterpret.unsigned (x \add y)
        = (reinterpret.unsigned x \add reinterpret.unsigned y) \modulo modulus)%nat0_fast.
Proof.
  intros x y.
  match &x with | introduction a end.
  match &y with | introduction b end.
  ipso
    (W.Law.conversion.reduction
      (W.convert.into.nat0.fast &a \add W.convert.into.nat0.fast &b)).
Qed.

(* Signed.Model.Law.reinterpretation.subtraction *)
Theorem subtraction
  : \forall (x : T) (y : T),
      ((reinterpret.unsigned (x \sub y) \add reinterpret.unsigned y) \modulo modulus
        = reinterpret.unsigned x).
Proof.
  intros x y.
  lemma difference : &x \sub &y = (\pi_2 (sub.with'.borrow 0 &x &y)).
  {
    match &x with | introduction a end.
    match &y with | introduction b end.
    quod idem est.
  }
  lemma witness
    : (Bit.convert.into.nat0.fast (\pi_1 (sub.with'.borrow 0 &x &y)) \mul (modulus : \Nat0.Fast)
        \add reinterpret.unsigned &x
        = reinterpret.unsigned (&x \sub &y) \add reinterpret.unsigned &y
      \Conjunction reinterpret.unsigned &x < modulus)%nat0_fast.
  {
    divide et impera.
    - leibniz
        -> &difference,
        -> (Nat0.Fast.Law.multiplication.commutativity
          (Bit.convert.into.nat0.fast (\pi_1 (sub.with'.borrow 0 &x &y)))
          modulus),
        -> (Nat0.Fast.Law.addition.commutativity
          ((modulus : \Nat0.Fast)
            \mul Bit.convert.into.nat0.fast (\pi_1 (sub.with'.borrow 0 &x &y)))%nat0_fast
          (reinterpret.unsigned &x)),
        -> (reinterpretation.borrow 0 &x &y),
        -> (Nat0.Fast.Law.addition.commutativity
          (reinterpret.unsigned &y) (Bit.convert.into.nat0.fast 0))
        in |- *.
      simpl.
      match (Nat0.Fast.Law.addition.identity (reinterpret.unsigned &y)) with | left _ end.
      leibniz
        -> &left,
        -> (Nat0.Fast.Law.addition.commutativity
          (reinterpret.unsigned &y)
          (reinterpret.unsigned (\pi_2 (sub.with'.borrow 0 &x &y))))
        in |- *.
      quod idem est.
    - ipso (reinterpretation.boundedness &x).
  }
  match &witness with | sum below end.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in &sum, &below |- *.
  match (Nat0.Law.division.uniqueness _ _ _ _ (&sum \conj &below)) with | _ facto end.
  ipso facto.
Qed.

(* Signed.Model.Law.reinterpretation.negation *)
Theorem negation
  : \forall (x : T),
      ((reinterpret.unsigned (\negate x) \add reinterpret.unsigned x) \modulo modulus
      = 0)%nat0_fast.
Proof.
  intros x.
  let proof facto := reinterpretation.subtraction Zero &x.
  leibniz reinterpretation.zero in &facto.
  ipso facto.
Qed.

(* Signed.Model.Law.reinterpretation.appending *)
Theorem appending
  : \forall (b : Bit) (x : T),
      (reinterpret.unsigned (append.bit b x)
        = (10 \mul reinterpret.unsigned x \add Bit.convert.into.nat0.fast b)
          \modulo modulus)%nat0_fast.
Proof.
  intros b x.
  match &x with | introduction a end.
  ipso
    (W.Law.conversion.reduction
      (10 \mul W.convert.into.nat0.fast &a \add Bit.convert.into.nat0.fast &b)%nat0_fast).
Qed.

(* Signed.Model.Law.reinterpretation.section *)
Theorem section : \forall (x : T), convert.from.nat0.fast (reinterpret.unsigned x) = x.
Proof.
  intros x.
  match &x with | introduction a end.
  lemma unfolded
    : \forall (n : \Nat0.Fast),
        convert.from.nat0.fast n = Model.introduction (W.convert.from.nat0.fast n).
  {
    intro n.
    match &n with | Zero | Positive p end; quod idem est.
  }
  ipso
    (trans
      (&unfolded (W.convert.into.nat0.fast &a)),
      (congru Model.introduction, (W.Law.conversion.section &a))).
Qed.

Module reduction. (* Signed.Model.Law.reinterpretation.reduction *)

(* Signed.Model.Law.reinterpretation.reduction.zero *)
Theorem zero : convert.from.nat0.fast Nat0.Fast.Zero = Zero.
Proof.
  quod idem est.
Qed.

(* Signed.Model.Law.reinterpretation.reduction.additivity *)
Theorem additivity
  : \forall (m : \Nat0.Fast) (n : \Nat0.Fast),
      convert.from.nat0.fast (m \add n) = convert.from.nat0.fast m \add convert.from.nat0.fast n.
Proof.
  intros m n.
  lemma facto
    : reinterpret.unsigned (convert.from.nat0.fast (&m \add &n))
      = reinterpret.unsigned (convert.from.nat0.fast &m \add convert.from.nat0.fast &n).
  {
    leibniz
      -> (reinterpretation.reduction (&m \add &n)),
      -> (reinterpretation.addition (convert.from.nat0.fast &m) (convert.from.nat0.fast &n)),
      -> (reinterpretation.reduction &m),
      -> (reinterpretation.reduction &n)
      in |- *.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    let u := Nat.Fast.convert.into.nat modulus in |- *.
    let m' := Nat0.Fast.convert.into.nat0 &m in |- *.
    let n' := Nat0.Fast.convert.into.nat0 &n in |- *.
    leibniz
      -> (Nat0.Law.modulo.sum.left.absorption &m' (&n' \modulo &u) &u),
      -> (Nat0.Law.modulo.sum.right.absorption &m' &n' &u)
      in |- *.
    quod idem est.
  }
  ipso (reinterpretation.injectivity &facto).
Qed.

End reduction. (* Signed.Model.Law.reinterpretation.reduction *)

(* Signed.Model.Law.reinterpretation.multiplication *)
Theorem multiplication
  : \forall (x : T) (y : T),
      (reinterpret.unsigned (x \mul y)
        = (reinterpret.unsigned x \mul reinterpret.unsigned y) \modulo modulus)%nat0_fast.
Proof.
  intros x y.
  match &x with | introduction a end.
  match &y with | introduction b end.
  ipso
    (W.Law.conversion.reduction
      (W.convert.into.nat0.fast &a \mul W.convert.into.nat0.fast &b)).
Qed.

Module sign. (* Signed.Model.Law.reinterpretation.sign *)

(* Signed.Model.Law.reinterpretation.sign.clear *)
Theorem clear
  : \forall (x : T), bit.sign x = 0%bit -> (reinterpret.unsigned x < half)%nat0_fast.
Proof.
  intros x e.
  match &x with | introduction a end.
  ipso (W.Law.conversion.highest.clear &a &e).
Qed.

(* Signed.Model.Law.reinterpretation.sign.set *)
Theorem set
  : \forall (x : T), bit.sign x = 1%bit -> (half <= reinterpret.unsigned x)%nat0_fast.
Proof.
  intros x e.
  match &x with | introduction a end.
  ipso (W.Law.conversion.highest.set &a &e).
Qed.

End sign. (* Signed.Model.Law.reinterpretation.sign *)

End reinterpretation. (* Signed.Model.Law.reinterpretation *)

End Law1. (* Signed.Model.Law *)
Import Law1.

(* The values read without a sign as the residues modulo the modulus: the
 * laws of addition, subtraction and multiplication are read through them.
 *)
Module Residue <: Modular.Width. (* Signed.Model.Residue *)

(* Signed.Model.Residue.T *)
Definition T := T.
(* Signed.Model.Residue.Zero *)
Definition Zero := Zero.
(* Signed.Model.Residue.One *)
Definition One := One.

Module convert. (* Signed.Model.Residue.convert *)

Module into. (* Signed.Model.Residue.convert.into *)

Module nat0. (* Signed.Model.Residue.convert.into.nat0 *)

(* Signed.Model.Residue.convert.into.nat0.fast *)
Definition fast := reinterpret.unsigned.

End nat0. (* Signed.Model.Residue.convert.into.nat0 *)

End into. (* Signed.Model.Residue.convert.into *)

End convert. (* Signed.Model.Residue.convert *)

(* Signed.Model.Residue.add *)
Definition add := add.
(* Signed.Model.Residue.Add_instance *)
Definition Add_instance := T_add.
(* Signed.Model.Residue.sub *)
Definition sub := sub.
(* Signed.Model.Residue.Sub_instance *)
Definition Sub_instance := T_sub.
(* Signed.Model.Residue.negate *)
Definition negate := negate.
(* Signed.Model.Residue.Negate_instance *)
Definition Negate_instance := T_negate.
(* Signed.Model.Residue.mul *)
Definition mul := mul.
(* Signed.Model.Residue.Mul_instance *)
Definition Mul_instance := T_mul.
(* Signed.Model.Residue.modulus *)
Definition modulus := modulus.

Module Law. (* Signed.Model.Residue.Law *)

Module addition. (* Signed.Model.Residue.Law.addition *)

(* Signed.Model.Residue.Law.addition.specification *)
Theorem specification : \forall (x : T) (y : T), x \add y = add x y.
Proof.
  intros x y.
  quod idem est.
Qed.

End addition. (* Signed.Model.Residue.Law.addition *)

Module subtraction. (* Signed.Model.Residue.Law.subtraction *)

(* Signed.Model.Residue.Law.subtraction.specification *)
Theorem specification : \forall (x : T) (y : T), x \sub y = sub x y.
Proof.
  intros x y.
  quod idem est.
Qed.

End subtraction. (* Signed.Model.Residue.Law.subtraction *)

Module negation. (* Signed.Model.Residue.Law.negation *)

(* Signed.Model.Residue.Law.negation.specification *)
Theorem specification : \forall (x : T), \negate x = negate x.
Proof.
  intros x.
  quod idem est.
Qed.

End negation. (* Signed.Model.Residue.Law.negation *)

Module multiplication. (* Signed.Model.Residue.Law.multiplication *)

(* Signed.Model.Residue.Law.multiplication.specification *)
Theorem specification : \forall (x : T) (y : T), x \mul y = mul x y.
Proof.
  intros x y.
  quod idem est.
Qed.

End multiplication. (* Signed.Model.Residue.Law.multiplication *)

Module conversion. (* Signed.Model.Residue.Law.conversion *)

(* Signed.Model.Residue.Law.conversion.zero *)
Theorem zero
  : convert.into.nat0.fast Zero = 0%nat0_fast.
Proof.
  ipso Model.Law1.reinterpretation.zero.
Qed.

(* Signed.Model.Residue.Law.conversion.one *)
Theorem one
  : convert.into.nat0.fast One = 1%nat0_fast.
Proof.
  ipso Model.Law1.reinterpretation.one.
Qed.

(* Signed.Model.Residue.Law.conversion.boundedness *)
Theorem boundedness
  : \forall (x : T), (convert.into.nat0.fast x < Nat0.Fast.Positive modulus)%nat0_fast.
Proof.
  ipso Model.Law1.reinterpretation.boundedness.
Qed.

(* Signed.Model.Residue.Law.conversion.injectivity *)
Theorem injectivity
  : \forall {x : T} {y : T}, convert.into.nat0.fast x = convert.into.nat0.fast y -> x = y.
Proof.
  ipso (@Model.Law1.reinterpretation.injectivity).
Qed.

(* Signed.Model.Residue.Law.conversion.addition *)
Theorem addition
  : \forall (x : T) (y : T),
      (convert.into.nat0.fast (add x y)
        = (convert.into.nat0.fast x \add convert.into.nat0.fast y) \modulo modulus).
Proof.
  ipso Model.Law1.reinterpretation.addition.
Qed.

(* Signed.Model.Residue.Law.conversion.subtraction *)
Theorem subtraction
  : \forall (x : T) (y : T),
      ((convert.into.nat0.fast (sub x y) \add convert.into.nat0.fast y) \modulo modulus
        = convert.into.nat0.fast x).
Proof.
  ipso Model.Law1.reinterpretation.subtraction.
Qed.

(* Signed.Model.Residue.Law.conversion.negation *)
Theorem negation
  : \forall (x : T),
      ((convert.into.nat0.fast (\negate x) \add convert.into.nat0.fast x) \modulo modulus
      = 0)%nat0_fast.
Proof.
  ipso Model.Law1.reinterpretation.negation.
Qed.

(* Signed.Model.Residue.Law.conversion.multiplication *)
Theorem multiplication
  : \forall (x : T) (y : T),
      (convert.into.nat0.fast (mul x y)
        = (convert.into.nat0.fast x \mul convert.into.nat0.fast y) \modulo modulus).
Proof.
  ipso Model.Law1.reinterpretation.multiplication.
Qed.

End conversion. (* Signed.Model.Residue.Law.conversion *)

End Law. (* Signed.Model.Residue.Law *)

End Residue. (* Signed.Model.Residue *)

Module Law2. (* Signed.Model.Law *)

Include Modular.Law.arithmetic Residue.

Module conversion. (* Signed.Model.Law.conversion *)

(* Laws of [Integer] stated for [Bin.Signed], which the proofs below share. *)
(* Signed.Model.Law.conversion.difference_nat0_additivity *)
#[local]
Lemma difference_nat0_additivity
  : \forall (a : \Nat0.Fast) (b : \Nat0.Fast) (c : \Nat0.Fast) (d : \Nat0.Fast),
      (Bin.Signed.sub.nat0.fast a b \add Bin.Signed.sub.nat0.fast c d
      = Bin.Signed.sub.nat0.fast (a \add c) (b \add d))%b.
Proof.
  intros m n i j.
  mutatis mutandis (Bin.Signed -> \Integer), (\Nat0.Fast -> \Nat0) in |- *.
  ipso (Integer.Law.difference.nat0.additivity _ _ _ _).
Qed.

(* Signed.Model.Law.conversion.difference_nat0_invariance *)
#[local]
Lemma difference_nat0_invariance
  : \forall (a : \Nat0.Fast) (b : \Nat0.Fast) (c : \Nat0.Fast) (d : \Nat0.Fast),
      (a \add d = c \add b) -> Bin.Signed.sub.nat0.fast a b = Bin.Signed.sub.nat0.fast c d.
Proof.
  intros m n i j equal.
  mutatis mutandis (Bin.Signed -> \Integer), (\Nat0.Fast -> \Nat0) in &equal |- *.
  ipso (Integer.Law.difference.nat0.invariance &equal).
Qed.

(* The bit pattern of [a \sub b] is that of [a] less that of [b]. *)
(* Signed.Model.Law.conversion.difference *)
Lemma difference
  : \forall (a : \Nat0.Fast) (b : \Nat0.Fast),
      convert.from.bin.signed (Bin.Signed.sub.nat0.fast a b)
      = convert.from.nat0.fast a \add (\negate convert.from.nat0.fast b).
Proof.
  intros a b.
  lemma balanced
    : (Bin.Signed.ramp (Bin.Signed.sub.nat0.fast a b) \add b
      = Bin.Signed.ramp (\negate (Bin.Signed.sub.nat0.fast a b)) \add a).
  {
    mutatis mutandis (Bin.Signed -> \Integer), (\Nat0.Fast -> \Nat0) in |- *.
    ipso (Integer.Law.difference.nat0.specification _ _).
  }
  let proof e := congru convert.from.nat0.fast, &balanced.
  leibniz
    -> (reinterpretation.reduction.additivity (Bin.Signed.ramp (Bin.Signed.sub.nat0.fast &a &b))
      &b),
    -> (reinterpretation.reduction.additivity
      (Bin.Signed.ramp (\negate (Bin.Signed.sub.nat0.fast &a &b))) &a)
    in &e.
  lemma unfolded
    : \forall (z : Bin.Signed),
        convert.from.bin.signed z
        = convert.from.nat0.fast (Bin.Signed.ramp z)
          \add (\negate convert.from.nat0.fast (Bin.Signed.ramp (\negate z))).
  {
    intro z.
    quod idem est.
  }
  leibniz (&unfolded (Bin.Signed.sub.nat0.fast &a &b)) in |- *.
  let p := convert.from.nat0.fast (Bin.Signed.ramp (Bin.Signed.sub.nat0.fast &a &b)) in &e |- *.
  let q :=
    convert.from.nat0.fast (Bin.Signed.ramp (\negate (Bin.Signed.sub.nat0.fast &a &b)))
    in &e |- *.
  lemma rewritten
    : &p = (&q \add convert.from.nat0.fast &a) \add (\negate convert.from.nat0.fast &b).
  {
    match (addition.inverse (convert.from.nat0.fast &b)) with | _ cancel end.
    match (addition.identity &p) with | _ unit end.
    leibniz?
      &e,
      (addition.associativity &p (convert.from.nat0.fast &b) (\negate convert.from.nat0.fast &b)),
      &cancel,
      &unit
      in |- *.
    quod idem est.
  }
  match (addition.inverse &q) with | _ cancel end.
  match (addition.identity (\negate convert.from.nat0.fast &b)) with | _ unit end.
  leibniz
    -> &rewritten,
    -> (addition.commutativity &q (convert.from.nat0.fast &a)),
    -> (addition.associativity (convert.from.nat0.fast &a) &q (\negate convert.from.nat0.fast &b)),
    -> (addition.commutativity &q (\negate convert.from.nat0.fast &b)),
    -> (addition.associativity (convert.from.nat0.fast &a)
      ((\negate convert.from.nat0.fast &b) \add &q) (\negate &q)),
    -> (addition.associativity (\negate convert.from.nat0.fast &b) &q (\negate &q)),
    -> &cancel,
    -> &unit
    in |- *.
  quod idem est.
Qed.

(* Signed.Model.Law.conversion.section *)
Theorem section : \forall (x : T), convert.from.bin.signed (convert.into.bin.signed x) = x.
Proof.
  intros x.
  lemma vanishing
    : convert.from.nat0.fast ((modulus : \Nat0.Fast) \mul Bit.convert.into.nat0.fast (bit.sign &x))
      = Zero.
  {
    lemma facto
      : reinterpret.unsigned
          (convert.from.nat0.fast
            ((modulus : \Nat0.Fast) \mul Bit.convert.into.nat0.fast (bit.sign &x)))
        = reinterpret.unsigned Zero.
    {
      leibniz
        -> (reinterpretation.reduction
          ((modulus : \Nat0.Fast) \mul Bit.convert.into.nat0.fast (bit.sign &x))),
        -> reinterpretation.zero
        in |- *.
      ipso (Law1.modulus_vanishing (bit.sign &x)).
    }
    ipso (reinterpretation.injectivity &facto).
  }
  lemma unsigned : \negate Zero = Zero.
  {
    match (addition.inverse Zero) with | _ right end.
    match (addition.identity (\negate Zero)) with | left _ end.
    ipso (trans (symm &left), &right).
  }
  match (addition.identity &x) with | _ right end.
  unfold convert.into.bin.signed in |- *.
  leibniz
    -> (conversion.difference
      (reinterpret.unsigned &x)
        ((modulus : \Nat0.Fast) \mul Bit.convert.into.nat0.fast (bit.sign &x))),
    -> (reinterpretation.section &x),
    -> &vanishing,
    -> &unsigned,
    -> &right
    in |- *.
  quod idem est.
Qed.

(* Signed.Model.Law.conversion.injectivity *)
Theorem injectivity
  : \forall {x : T} {y : T},
      convert.into.bin.signed x = convert.into.bin.signed y -> x = y.
Proof.
  intros x y e.
  leibniz?
    (conversion.section &x),
    (conversion.section &y),
    &e
    in |- *.
  quod idem est.
Qed.

(* Without an overflow, the sign bits of [x] and [y] sum to the carry out of
 * [x \add y] and its sign bit.
 *)
(* Signed.Model.Law.conversion.sign *)
Lemma sign
  : \forall (x : T) (y : T),
      (\pi_1 (add.with'.overflow x y)) = 0%bit ->
      (Bit.convert.into.nat0.fast (bit.sign x) \add Bit.convert.into.nat0.fast (bit.sign y)
        = Bit.convert.into.nat0.fast (\pi_1 (add.with'.carry 0 x y))
          \add Bit.convert.into.nat0.fast (bit.sign (x \add y)))%nat0_fast.
Proof.
  intros x y o.
  lemma summed : (&x \add &y) = (\pi_2 (add.with'.carry 0 &x &y)).
  {
    match &x with | introduction a end.
    match &y with | introduction b end.
    quod idem est.
  }
  lemma flag
    : (\not ((bit.sign &x) \xor (bit.sign &y))) \and
        ((bit.sign (&x \add &y)) \xor (bit.sign &x))
      = 0%bit.
  {
    leibniz &summed in |- *.
    ipso &o.
  }
  let proof a
    : (reinterpret.unsigned &x \add reinterpret.unsigned &y
        = (modulus : \Nat0.Fast) \mul Bit.convert.into.nat0.fast (\pi_1 (add.with'.carry 0 &x &y))
          \add reinterpret.unsigned (\pi_2 (add.with'.carry 0 &x &y)))%nat0_fast
    := reinterpretation.carry 0 &x &y.
  leibniz (symm &summed) in &a.
  let proof bx := reinterpretation.boundedness &x.
  let proof bz := reinterpretation.boundedness &y.
  let proof bs := reinterpretation.boundedness (&x \add &y).
  leibniz (symm Law1.half_doubling) in &bx, &bz, &bs.
  match (\pi_1 (add.with'.carry 0 &x &y)) with | Zero | One end |- ec.
  - let proof a0
      : (reinterpret.unsigned &x \add reinterpret.unsigned &y
          = reinterpret.unsigned (&x \add &y))%nat0_fast
      := &a.
    match (bit.sign &x) with | Zero | One end |- sx.
    + match (bit.sign &y) with | Zero | One end |- sy.
      * match (bit.sign (&x \add &y)) with | Zero | One end |- ss.
        -- quod idem est.
        -- ex &flag quodlibet.
      * match (bit.sign (&x \add &y)) with | Zero | One end |- ss.
        --
          let proof high := reinterpretation.sign.set &y &sy.
          let proof low := reinterpretation.sign.clear (&x \add &y) &ss.
          mutatis mutandis (\Nat0.Fast -> \Nat0) in &high, &low, &a0.
          ex (high_low_exclusion _ _ _ _ &high &low &a0) quodlibet.
        -- quod idem est.
    + match (bit.sign &y) with | Zero | One end |- sy.
      * match (bit.sign (&x \add &y)) with | Zero | One end |- ss.
        --
          let proof high := reinterpretation.sign.set &x &sx.
          let proof low := reinterpretation.sign.clear (&x \add &y) &ss.
          leibniz
            (Nat0.Fast.Law.addition.commutativity
              (reinterpret.unsigned &x) (reinterpret.unsigned &y))
            in &a0.
          mutatis mutandis (\Nat0.Fast -> \Nat0) in &high, &low, &a0.
          ex (high_low_exclusion _ _ _ _ &high &low &a0) quodlibet.
        -- quod idem est.
      * match (bit.sign (&x \add &y)) with | Zero | One end |- ss.
        -- ex &flag quodlibet.
        --
          let proof left := reinterpretation.sign.set &x &sx.
          let proof right := reinterpretation.sign.set &y &sy.
          mutatis mutandis (\Nat0.Fast -> \Nat0) in &left, &right, &bs, &a0.
          ex (high_high_exclusion _ _ _ _ &left &right &bs &a0) quodlibet.
  - leibniz?
      Law1.modulus_unit,
      Law1.half_doubling
      in &a.
    match (bit.sign &x) with | Zero | One end |- sx.
    + match (bit.sign &y) with | Zero | One end |- sy.
      * match (bit.sign (&x \add &y)) with | Zero | One end |- ss.
        --
          let proof left := reinterpretation.sign.clear &x &sx.
          let proof right := reinterpretation.sign.clear &y &sy.
          mutatis mutandis (\Nat0.Fast -> \Nat0) in &left, &right, &a.
          ex (low_low_exclusion _ _ _ _ &left &right &a) quodlibet.
        -- ex &flag quodlibet.
      * match (bit.sign (&x \add &y)) with | Zero | One end |- ss.
        -- quod idem est.
        --
          let proof low := reinterpretation.sign.clear &x &sx.
          let proof high := reinterpretation.sign.set (&x \add &y) &ss.
          mutatis mutandis (\Nat0.Fast -> \Nat0) in &low, &bz, &high, &a.
          ex (low_high_exclusion _ _ _ _ &low &bz &high &a) quodlibet.
    + match (bit.sign &y) with | Zero | One end |- sy.
      * match (bit.sign (&x \add &y)) with | Zero | One end |- ss.
        -- quod idem est.
        --
          let proof low := reinterpretation.sign.clear &y &sy.
          let proof high := reinterpretation.sign.set (&x \add &y) &ss.
          leibniz
            (Nat0.Fast.Law.addition.commutativity
              (reinterpret.unsigned &x) (reinterpret.unsigned &y))
            in &a.
          mutatis mutandis (\Nat0.Fast -> \Nat0) in &low, &bx, &high, &a.
          ex (low_high_exclusion _ _ _ _ &low &bx &high &a) quodlibet.
      * match (bit.sign (&x \add &y)) with | Zero | One end |- ss.
        -- ex &flag quodlibet.
        -- quod idem est.
Qed.

(* Signed.Model.Law.conversion.addition *)
Theorem addition
  : \forall (x : T) (y : T),
      (\pi_1 (add.with'.overflow x y)) = 0%bit ->
      convert.into.bin.signed (x \add y) = ((x : Bin.Signed) \add (y : Bin.Signed)).
Proof.
  intros x y o.
  let proof t := conversion.sign &x &y &o.
  lemma summed : (&x \add &y) = (\pi_2 (add.with'.carry 0 &x &y)).
  {
    match &x with | introduction a end.
    match &y with | introduction b end.
    quod idem est.
  }
  let proof a
    : (reinterpret.unsigned &x \add reinterpret.unsigned &y
        = (modulus : \Nat0.Fast) \mul Bit.convert.into.nat0.fast (\pi_1 (add.with'.carry 0 &x &y))
          \add reinterpret.unsigned (\pi_2 (add.with'.carry 0 &x &y)))%nat0_fast
    := reinterpretation.carry 0 &x &y.
  leibniz (symm &summed) in &a.
  lemma balance
    : (reinterpret.unsigned (&x \add &y)
        \add ((modulus : \Nat0.Fast) \mul Bit.convert.into.nat0.fast (bit.sign &x)
          \add (modulus : \Nat0.Fast) \mul Bit.convert.into.nat0.fast (bit.sign &y))
        = (reinterpret.unsigned &x \add reinterpret.unsigned &y)
          \add (modulus : \Nat0.Fast)
            \mul Bit.convert.into.nat0.fast (bit.sign (&x \add &y)))%nat0_fast.
  {
    match (Nat0.Fast.Law.multiplication.distributivity.over.addition
            modulus
            (Bit.convert.into.nat0.fast (bit.sign &x)) (Bit.convert.into.nat0.fast (bit.sign &y)))
    with | signs _ end.
    match (Nat0.Fast.Law.multiplication.distributivity.over.addition
            modulus
            (Bit.convert.into.nat0.fast (\pi_1 (add.with'.carry 0 &x &y)))
            (Bit.convert.into.nat0.fast (bit.sign (&x \add &y))))
    with | carries _ end.
    leibniz?
      &signs,
      &t,
      &carries,
      (Nat0.Fast.Law.addition.associativity
        (reinterpret.unsigned (&x \add &y))
((modulus : \Nat0.Fast)
          \mul Bit.convert.into.nat0.fast (\pi_1 (add.with'.carry 0 &x &y)))%nat0_fast
        ((modulus : \Nat0.Fast) \mul Bit.convert.into.nat0.fast (bit.sign (&x \add &y)))%nat0_fast),
      (Nat0.Fast.Law.addition.commutativity
        (reinterpret.unsigned (&x \add &y))
((modulus : \Nat0.Fast)
          \mul Bit.convert.into.nat0.fast (\pi_1 (add.with'.carry 0 &x &y)))%nat0_fast),
      &a
      in |- *.
    quod idem est.
  }
  unfold convert.into.bin.signed in |- *.
  leibniz
    (difference_nat0_additivity
      (reinterpret.unsigned &x)
        ((modulus : \Nat0.Fast) \mul Bit.convert.into.nat0.fast (bit.sign &x))
      (reinterpret.unsigned &y)
        ((modulus : \Nat0.Fast) \mul Bit.convert.into.nat0.fast (bit.sign &y)))
    in |- *.
  ipso (difference_nat0_invariance _ _ _ _ &balance).
Qed.

(* A difference from a number is twice the difference from its half with the
 * sign's share of [h] added, plus the remainder by two: [m] is twice [h].
 *)
(* Signed.Model.Law.conversion.shift_halving *)
#[local]
Lemma shift_halving
  : \forall (u : \Nat0.Fast) (s : Bit) (h : \Nat.Fast) (m : \Nat.Fast),
      (Nat0.Fast.Positive h \add Nat0.Fast.Positive h = Nat0.Fast.Positive m) ->
      Bin.Signed.sub.nat0.fast u
        (Nat0.Fast.Positive m \mul Bit.convert.into.nat0.fast s)
      = (10
          \mul Bin.Signed.sub.nat0.fast
              (Nat0.Fast.halve u \add Bit.convert.into.nat0.fast s \mul Nat0.Fast.Positive h)
              (Nat0.Fast.Positive m \mul Bit.convert.into.nat0.fast s)
          \add Bin.Signed.convert.from.nat0.fast (u \modulo 10%nat_fast)%nat0_fast)%b.
Proof.
  intros u s h m e.
  match &s with | Zero | One end.
  - let a
      := (Nat0.Fast.halve &u
        \add Bit.convert.into.nat0.fast 0%bit \mul Nat0.Fast.Positive &h)%nat0_fast
      in |- *.
    let b := (Nat0.Fast.Positive &m \mul Bit.convert.into.nat0.fast 0%bit)%nat0_fast in |- *.
    leibniz
      -> (remainder_difference (&u \modulo 10%nat_fast)%nat0_fast),
      -> (bin_doubling (Bin.Signed.sub.nat0.fast &a &b)),
      -> (difference_nat0_additivity &a &b &a &b),
      -> (difference_nat0_additivity
        (&a \add &a) (&b \add &b) (&u \modulo 10%nat_fast)%nat0_fast 0%nat0_fast)
      in |- *.
    match (Nat0.Fast.Law.addition.identity &u) with | _ whole end.
    match (Nat0.Fast.Law.addition.identity (Nat0.Fast.halve &u)) with | _ half end.
    match
      (Nat0.Fast.Law.addition.identity
        (Nat0.Fast.halve &u \add Nat0.Fast.halve &u \add &u \modulo 10%nat_fast)%nat0_fast)
      with | _ sum end.
    lemma equal
      : (&u \add 0
          = (((Nat0.Fast.halve &u \add 0) \add (Nat0.Fast.halve &u \add 0))
            \add &u \modulo 10%nat_fast)
            \add 0)%nat0_fast.
    {
      leibniz
        -> &whole,
        -> &half,
        -> &sum,
        -> (halving_reconstruction &u)
        in |- *.
      quod idem est.
    }
    ipso (difference_nat0_invariance _ _ _ _ &equal).
  - lemma unit
      : (Nat0.Fast.Positive &m \mul Bit.convert.into.nat0.fast 1%bit)%nat0_fast
        = Nat0.Fast.Positive &m.
    {
      match (Nat0.Fast.Law.multiplication.identity (Nat0.Fast.Positive &m)) with | _ right end.
      ipso &right.
    }
    leibniz &unit in |- *.
    let a
      := (Nat0.Fast.halve &u
        \add Bit.convert.into.nat0.fast 1%bit \mul Nat0.Fast.Positive &h)%nat0_fast
      in |- *.
    leibniz
      -> (remainder_difference (&u \modulo 10%nat_fast)%nat0_fast),
      -> (bin_doubling (Bin.Signed.sub.nat0.fast &a (Nat0.Fast.Positive &m))),
      -> (difference_nat0_additivity &a (Nat0.Fast.Positive &m) &a (Nat0.Fast.Positive &m)),
      -> (difference_nat0_additivity
        (&a \add &a) (Nat0.Fast.Positive &m \add Nat0.Fast.Positive &m)
        (&u \modulo 10%nat_fast)%nat0_fast 0%nat0_fast)
      in |- *.
    lemma equal
      : (&u \add ((Nat0.Fast.Positive &m \add Nat0.Fast.Positive &m) \add 0)
          = (((Nat0.Fast.halve &u \add Nat0.Fast.Positive &h)
              \add (Nat0.Fast.halve &u \add Nat0.Fast.Positive &h))
            \add &u \modulo 10%nat_fast)
            \add Nat0.Fast.Positive &m)%nat0_fast.
    {
      let proof split := halving_reconstruction &u.
      mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &split, &e |- *.
      let w := Nat0.Fast.convert.into.nat0 &u in &split |- *.
      let k := Nat0.Positive (Nat.Fast.convert.into.nat &h) in &e |- *.
      let proof moved
        := halving_rearrangement
            (Nat0.halve &w) (&w \modulo Nat.append.bit false Nat.One) &k.
      leibniz
        -> &split,
        -> &e
        in &moved.
      ipso &moved.
    }
    ipso (difference_nat0_invariance _ _ _ _ &equal).
Qed.

Module shifting. (* Signed.Model.Law.conversion.shifting *)

Module right. (* Signed.Model.Law.conversion.shifting.right *)

(* A shift to the right by one place halves the value, rounding down: the
 * remainder by two is the bit that it drops, and the sign bit copied in keeps
 * the sign. [10] is two in binary digits.
 *)
(* Signed.Model.Law.conversion.shifting.right.halving *)
Theorem halving
  : \forall (x : T),
      convert.into.bin.signed x
      = (10 \mul (shift.right x 1%nat0_fast : Bin.Signed)
          \add Bin.Signed.convert.from.nat0.fast
              (reinterpret.unsigned x \modulo 10%nat_fast)%nat0_fast)%b.
Proof.
  intro x.
  lemma number
    : reinterpret.unsigned (shift.right &x 1%nat0_fast)
      = (Nat0.Fast.halve (reinterpret.unsigned &x)
          \add Bit.convert.into.nat0.fast (bit.sign &x) \mul Nat0.Fast.Positive half).
  {
    match &x with | introduction a end.
    ipso (W.Law.conversion.shifting.right.halving &a).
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
  unfold convert.into.bin.signed in |- *.
  leibniz
    -> &kept,
    -> &number
    in |- *.
  ipso
    (conversion.shift_halving
      (reinterpret.unsigned &x) (bit.sign &x) half modulus Law1.half_doubling).
Qed.

End right. (* Signed.Model.Law.conversion.shifting.right *)

End shifting. (* Signed.Model.Law.conversion.shifting *)

Module bin. (* Signed.Model.Law.conversion.bin *)

Module signed. (* Signed.Model.Law.conversion.bin.signed *)

(* Signed.Model.Law.conversion.bin.signed.nonnegative *)
Lemma nonnegative
  : \forall (n : \Nat0.Fast),
      convert.from.bin.signed (Bin.Signed.convert.from.nat0.fast n)
      = convert.from.nat0.fast n.
Proof.
  intros n.
  lemma nothing : \negate convert.from.nat0.fast Nat0.Fast.Zero = Zero.
  {
    unfold convert.from.nat0.fast in |- *.
    match (addition.inverse Zero) with | _ right end.
    match (addition.identity (\negate Zero)) with | left _ end.
    ipso (trans (symm &left), &right).
  }
  match &n with | Zero | Positive p end.
  - match (addition.identity (convert.from.nat0.fast Nat0.Fast.Zero)) with | _ right end.
    leibniz (symm &nothing) in &right.
    ipso &right.
  - match (addition.identity (convert.from.nat0.fast (Nat0.Fast.Positive &p))) with
    | _ right end.
    leibniz (symm &nothing) in &right.
    ipso &right.
Qed.

(* Signed.Model.Law.conversion.bin.signed.negative *)
Lemma negative
  : \forall (p : \Nat.Fast),
      convert.from.bin.signed (Bin.Signed.Negative p) = \negate convert.from.nat.fast p.
Proof.
  intros p.
  lemma nothing : convert.from.nat0.fast Nat0.Fast.Zero = Zero.
  {
    quod idem est.
  }
  match (addition.identity (\negate convert.from.nat.fast &p)) with | left _ end.
  leibniz (symm &nothing) in &left.
  ipso &left.
Qed.

End signed. (* Signed.Model.Law.conversion.bin.signed *)

End bin. (* Signed.Model.Law.conversion.bin *)

Module boundedness. (* Signed.Model.Law.conversion.boundedness *)

(* Signed.Model.Law.conversion.boundedness.positive *)
Theorem positive
  : \forall (x : T) (p : \Nat.Fast),
      convert.into.bin.signed x = Bin.Signed.Positive p
      -> (p < half)%nat0_fast.
Proof.
  intros x p e.
  unfold convert.into.bin.signed in &e.
  match (bit.sign &x) with | Zero | One end |- s.
  - lemma scaled : ((modulus : \Nat0.Fast) \mul Bit.convert.into.nat0.fast 0 = 0)%nat0_fast.
    {
      quod idem est.
    }
    leibniz &scaled in &e.
    let proof small := reinterpretation.sign.clear &x &s.
    match (reinterpret.unsigned &x) with | Zero | Positive q end |- f.
    + ex &e quodlibet.
    + unfold Bin.Signed.sub.nat0.fast in &e.
      let proof g := congru Bin.Signed.ramp, &e.
      unfold Bin.Signed.ramp in &g.
      leibniz &g in &small.
      ipso &small.
  - lemma whole
      : ((modulus : \Nat0.Fast) \mul Bit.convert.into.nat0.fast 1
        = (modulus : \Nat0.Fast))%nat0_fast.
    {
      ipso Law1.modulus_unit.
    }
    leibniz &whole in &e.
    lemma sp
      : (Bin.Signed.ramp (Bin.Signed.sub.nat0.fast (reinterpret.unsigned x) modulus)
        \add (modulus : \Nat0.Fast)
        = Bin.Signed.ramp
            (\negate (Bin.Signed.sub.nat0.fast (reinterpret.unsigned x) modulus))
          \add reinterpret.unsigned x).
    {
      mutatis mutandis (Bin.Signed -> \Integer), (\Nat0.Fast -> \Nat0) in |- *.
      ipso (Integer.Law.difference.nat0.specification _ _).
    }
    leibniz &e in &sp.
    let proof sp
      : (Nat0.Fast.Positive &p \add (modulus : \Nat0.Fast)
        = 0 \add reinterpret.unsigned &x)%nat0_fast
      := &sp.
    match (Nat0.Fast.Law.addition.identity (reinterpret.unsigned &x)) with | left _ end.
    leibniz &left in &sp.
    let proof bound := reinterpretation.boundedness &x.
    leibniz (symm &sp) in &bound.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in &bound.
    ex
      (Nat0.Law.order.strict.irreflexivity _
        (Closure.Reflexive.Law.left.absorption
          (Nat0.Law.addition.right.order.extensivity _ _) &bound))
      quodlibet.
Qed.

(* Signed.Model.Law.conversion.boundedness.negative *)
Theorem negative
  : \forall (x : T) (p : \Nat.Fast),
      convert.into.bin.signed x = Bin.Signed.Negative p
      -> (p <= half)%nat0_fast.
Proof.
  intros x p e.
  unfold convert.into.bin.signed in &e.
  match (bit.sign &x) with | Zero | One end |- s.
  - lemma scaled : ((modulus : \Nat0.Fast) \mul Bit.convert.into.nat0.fast 0 = 0)%nat0_fast.
    {
      quod idem est.
    }
    leibniz &scaled in &e.
    match (reinterpret.unsigned &x) with | Zero | Positive q end |- f.
    + ex &e quodlibet.
    + ex &e quodlibet.
  - lemma whole
      : ((modulus : \Nat0.Fast) \mul Bit.convert.into.nat0.fast 1
        = (modulus : \Nat0.Fast))%nat0_fast.
    {
      ipso Law1.modulus_unit.
    }
    leibniz &whole in &e.
    let proof big := reinterpretation.sign.set &x &s.
    lemma sp
      : (Bin.Signed.ramp (Bin.Signed.sub.nat0.fast (reinterpret.unsigned x) modulus)
        \add (modulus : \Nat0.Fast)
        = Bin.Signed.ramp
            (\negate (Bin.Signed.sub.nat0.fast (reinterpret.unsigned x) modulus))
          \add reinterpret.unsigned x).
    {
      mutatis mutandis (Bin.Signed -> \Integer), (\Nat0.Fast -> \Nat0) in |- *.
      ipso (Integer.Law.difference.nat0.specification _ _).
    }
    leibniz &e in &sp.
    let proof sp
      : (0 \add (modulus : \Nat0.Fast)
        = Nat0.Fast.Positive &p \add reinterpret.unsigned &x)%nat0_fast
      := &sp.
    match (Nat0.Fast.Law.addition.identity modulus) with | left _ end.
    leibniz &left in &sp.
    match (Ordered.trichotomy (Nat0.Fast.Positive p) (Nat0.Fast.Positive half)) with
    | below | rest end.
    + unfold Nat0.Fast.LessThanOrEqualTo in |- *.
      disj _, &below.
    + match &rest with | same | above end.
      * unfold Nat0.Fast.LessThanOrEqualTo in |- *.
        disj &same, _.
      * lemma double : ((half : \Nat0.Fast) \add (half : \Nat0.Fast) = (modulus : \Nat0.Fast)).
        {
          ipso Law1.half_doubling.
        }
        lemma total
          : ((half : \Nat0.Fast) \add (half : \Nat0.Fast)
            < (p : \Nat0.Fast) \add reinterpret.unsigned &x)%nat0_fast.
        {
          lemma step
            : ((half : \Nat0.Fast) \add (half : \Nat0.Fast)
              < (half : \Nat0.Fast) \add (p : \Nat0.Fast))%nat0_fast.
          {
            mutatis mutandis (\Nat0.Fast -> \Nat0) in &above |- *.
            ipso (Nat0.Law.addition.order.strict.monotonicity _ _ _ &above).
          }
          lemma widen
            : ((half : \Nat0.Fast) \add (p : \Nat0.Fast)
              <= (p : \Nat0.Fast) \add reinterpret.unsigned &x)%nat0_fast.
          {
            leibniz (Nat0.Fast.Law.addition.commutativity (Nat0.Fast.Positive half) p) in |- *.
            mutatis mutandis (\Nat0.Fast -> \Nat0) in &big |- *.
            ipso (Nat0.Law.addition.order.monotonicity _ _ _ &big).
          }
          ipso (Closure.Reflexive.Law.right.absorption &step &widen).
        }
        leibniz?
          &double,
          &sp
          in &total.
        mutatis mutandis (\Nat0.Fast -> \Nat0) in &total.
        ex (Nat0.Law.order.strict.irreflexivity _ &total) quodlibet.
Qed.

End boundedness. (* Signed.Model.Law.conversion.boundedness *)

Module retraction. (* Signed.Model.Law.conversion.retraction *)

(* Signed.Model.Law.conversion.retraction.nonnegative *)
Theorem nonnegative
  : \forall (n : \Nat0.Fast),
      (n < half)%nat0_fast
      -> convert.into.bin.signed (convert.from.bin.signed (Bin.Signed.convert.from.nat0.fast n))
        = Bin.Signed.convert.from.nat0.fast n.
Proof.
  intros n h.
  lemma under : (half < modulus)%nat0_fast.
  {
    ipso Law1.half_boundedness.
  }
  lemma value : reinterpret.unsigned (convert.from.nat0.fast &n) = &n.
  {
    leibniz (reinterpretation.reduction &n) in |- *.
    let proof bound := Nat0.Fast.Law.order.strict.transitivity &h &under.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in &bound |- *.
    ipso (Nat0.Law.modulo.identity _ _ &bound).
  }
  lemma sign : bit.sign (convert.from.nat0.fast &n) = 0%bit.
  {
    match (bit.sign (convert.from.nat0.fast &n)) with | Zero | One end |- s.
    - quod idem est.
    - let proof big := reinterpretation.sign.set _ &s.
      leibniz &value in &big.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in &big, &h.
      ex
        (Nat0.Law.order.strict.irreflexivity _
          (Closure.Reflexive.Law.left.absorption &big &h))
        quodlibet.
  }
  leibniz (conversion.bin.signed.nonnegative &n) in |- *.
  unfold convert.into.bin.signed in |- *.
  leibniz
    -> &value,
    -> &sign
    in |- *.
  match &n with | Zero | Positive p end.
  - quod idem est.
  - quod idem est.
Qed.

(* Signed.Model.Law.conversion.retraction.negative *)
Theorem negative
  : \forall (p : \Nat.Fast),
      (p <= half)%nat0_fast
      -> convert.into.bin.signed (convert.from.bin.signed (Bin.Signed.Negative p))
        = Bin.Signed.Negative p.
Proof.
  intros p h.
  leibniz (conversion.bin.signed.negative &p) in |- *.
  lemma under : (half < modulus)%nat0_fast.
  {
    ipso Law1.half_boundedness.
  }
  lemma below : (p < modulus)%nat0_fast.
  {
    match &h with | same | smaller end.
    - leibniz &same in |- *.
      ipso &under.
    - ipso (Nat0.Fast.Law.order.strict.transitivity &smaller &under).
  }
  let proof pbelow := &below.
  match &below with | k ek end.
  lemma kbelow : (k < modulus)%nat0_fast.
  {
    unfold Nat0.Fast.LessThan in |- *.
    exists &p.
    leibniz (Nat0.Fast.Law.addition.commutativity k p) in |- *.
    ipso &ek.
  }
  lemma valuek : reinterpret.unsigned (convert.from.nat.fast &k) = k.
  {
    lemma through : convert.from.nat.fast &k = convert.from.nat0.fast k.
    {
      quod idem est.
    }
    leibniz
      -> &through,
      -> (reinterpretation.reduction k)
      in |- *.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in &kbelow |- *.
    ipso (Nat0.Law.modulo.identity _ _ &kbelow).
  }
  lemma valuep : reinterpret.unsigned (convert.from.nat.fast &p) = p.
  {
    lemma through : convert.from.nat.fast &p = convert.from.nat0.fast p.
    {
      quod idem est.
    }
    leibniz
      -> &through,
      -> (reinterpretation.reduction p)
      in |- *.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in &pbelow |- *.
    ipso (Nat0.Law.modulo.identity _ _ &pbelow).
  }
  lemma sum : convert.from.nat.fast &k \add convert.from.nat.fast &p = Zero.
  {
    lemma facto
      : reinterpret.unsigned (convert.from.nat.fast &k \add convert.from.nat.fast &p)
        = reinterpret.unsigned Zero.
    {
      leibniz
        -> (reinterpretation.addition (convert.from.nat.fast &k) (convert.from.nat.fast &p)),
        -> &valuek,
        -> &valuep,
        -> reinterpretation.zero,
        -> (Nat0.Fast.Law.addition.commutativity k p),
        -> &ek
        in |- *.
      ipso Law1.modulus_remainder.
    }
    ipso (reinterpretation.injectivity &facto).
  }
  lemma complement : \negate convert.from.nat.fast &p = convert.from.nat.fast &k.
  {
    match (addition.identity (\negate convert.from.nat.fast &p)) with | left _ end.
    match (addition.inverse (convert.from.nat.fast &p)) with | _ right end.
    match (addition.identity (convert.from.nat.fast &k)) with | _ right' end.
    leibniz?
      &left,
      &sum,
      (addition.associativity (convert.from.nat.fast &k) (convert.from.nat.fast &p)
        (\negate convert.from.nat.fast &p)),
      &right,
      &right'
      in |- *.
    quod idem est.
  }
  leibniz &complement in |- *.
  lemma double : ((half : \Nat0.Fast) \add (half : \Nat0.Fast) = (modulus : \Nat0.Fast)).
  {
    ipso Law1.half_doubling.
  }
  lemma sign : bit.sign (convert.from.nat.fast &k) = 1%bit.
  {
    match (bit.sign (convert.from.nat.fast &k)) with | Zero | One end |- s.
    - let proof small := reinterpretation.sign.clear _ &s.
      leibniz &valuek in &small.
      lemma total
        : ((p : \Nat0.Fast) \add (k : \Nat0.Fast)
          < (half : \Nat0.Fast) \add (half : \Nat0.Fast))%nat0_fast.
      {
        lemma step
          : ((p : \Nat0.Fast) \add (k : \Nat0.Fast)
            < (p : \Nat0.Fast) \add (half : \Nat0.Fast))%nat0_fast.
        {
          mutatis mutandis (\Nat0.Fast -> \Nat0) in &small |- *.
          ipso (Nat0.Law.addition.order.strict.monotonicity _ _ _ &small).
        }
        lemma widen
          : ((p : \Nat0.Fast) \add (half : \Nat0.Fast)
            <= (half : \Nat0.Fast) \add (half : \Nat0.Fast))%nat0_fast.
        {
          leibniz (Nat0.Fast.Law.addition.commutativity p (Nat0.Fast.Positive half)) in |- *.
          mutatis mutandis (\Nat0.Fast -> \Nat0) in &h |- *.
          ipso (Nat0.Law.addition.order.monotonicity _ _ _ &h).
        }
        ipso (Closure.Reflexive.Law.right.absorption &step &widen).
      }
      leibniz
        -> &ek,
        -> &double
        in &total.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in &total.
      ex (Nat0.Law.order.strict.irreflexivity _ &total) quodlibet.
    - quod idem est.
  }
  lemma whole
    : ((modulus : \Nat0.Fast) \mul Bit.convert.into.nat0.fast 1 = (modulus : \Nat0.Fast))%nat0_fast.
  {
    ipso Law1.modulus_unit.
  }
  lemma swap : ((k : \Nat0.Fast) \add (p : \Nat0.Fast) = 0 \add (modulus : \Nat0.Fast))%nat0_fast.
  {
    match (Nat0.Fast.Law.addition.identity modulus) with | left _ end.
    leibniz
      -> (Nat0.Fast.Law.addition.commutativity k p),
      -> &ek,
      -> &left
      in |- *.
    quod idem est.
  }
  unfold convert.into.bin.signed in |- *.
  leibniz
    -> &valuek,
    -> &sign,
    -> &whole,
    -> (difference_nat0_invariance _ _ _ _ &swap)
    in |- *.
  quod idem est.
Qed.

End retraction. (* Signed.Model.Law.conversion.retraction *)

Module division. (* Signed.Model.Law.conversion.division *)

(* Signed.Model.Law.conversion.division.positive *)
Theorem positive
  : \forall (x : T) (y : T) (d : \Nat.Fast),
      convert.into.bin.signed y = Bin.Signed.Positive d
      -> convert.into.bin.signed \map (x \div y) = Some ((x : Bin.Signed) \div d).
Proof.
  intros x y d e.
  lemma origin : convert.into.bin.signed (convert.from.bin.signed 0%b) = 0%b.
  {
    lemma nothing : (0 < half)%nat0_fast.
    {
      unfold Nat0.Fast.LessThan in |- *.
      exists half.
      quod idem est.
    }
    let proof r := conversion.retraction.nonnegative 0%nat0_fast &nothing.
    unfold Bin.Signed.convert.from.nat0.fast in &r.
    ipso &r.
  }
  lemma fits
    : convert.into.bin.signed (convert.from.bin.signed ((x : Bin.Signed) \div &d))
      = ((x : Bin.Signed) \div &d).
  {
    match (convert.into.bin.signed &x) with | Negative p | Zero | Positive p end |- t.
    - let proof r := conversion.boundedness.negative &x &p &t.
      lemma b : (((p : \Nat0.Fast) \div &d) <= p)%nat0_fast.
      {
        mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
        ipso (Nat0.Law.division.quotient.boundedness _ _).
      }
      lemma unfolded
        : (Bin.Signed.Negative &p \div &d)
          = \negate (Bin.Signed.convert.from.nat0.fast ((p : \Nat0.Fast) \div &d)).
      {
        quod idem est.
      }
      leibniz &unfolded in |- *.
      match (((p : \Nat0.Fast) \div &d)) with | Zero | Positive q end |- f.
      + ipso &origin.
      + lemma bounded : (q <= half)%nat0_fast.
        {
          match &r with | same | smaller end.
          - leibniz &same in &b.
            ipso &b.
          - unfold Nat0.Fast.LessThanOrEqualTo in |- *.
            ipso (_ \disj (Closure.Reflexive.Law.left.absorption &b &smaller)).
        }
        ipso (conversion.retraction.negative &q &bounded).
    - ipso &origin.
    - let proof r := conversion.boundedness.positive &x &p &t.
      lemma b : (((p : \Nat0.Fast) \div &d) <= p)%nat0_fast.
      {
        mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
        ipso (Nat0.Law.division.quotient.boundedness _ _).
      }
      ipso
        (conversion.retraction.nonnegative ((p : \Nat0.Fast) \div &d)
          (Closure.Reflexive.Law.left.absorption &b &r)).
  }
  lemma facto
    : convert.into.bin.signed \map (divide &x &y) = Some ((x : Bin.Signed) \div d).
  {
    unfold divide in |- *.
    leibniz &e in |- *.
    unfold (_ \map _), Option_functor, Option.map in |- *.
    leibniz &fits in |- *.
    quod idem est.
  }
  ipso facto.
Qed.

(* Signed.Model.Law.conversion.division.negative *)
Theorem negative
  : \forall (x : T) (y : T) (d : \Nat.Fast),
      convert.into.bin.signed y = Bin.Signed.Negative d
      -> \neg (convert.into.bin.signed x = (Bin.Signed.Negative half)
        \Conjunction d = Nat.Fast.Unity)
      -> convert.into.bin.signed \map (x \div y) = Some (\negate ((x : Bin.Signed) \div d)).
Proof.
  intros x y d e h.
  lemma origin : convert.into.bin.signed (convert.from.bin.signed 0%b) = 0%b.
  {
    lemma nothing : (0 < half)%nat0_fast.
    {
      unfold Nat0.Fast.LessThan in |- *.
      exists half.
      quod idem est.
    }
    let proof r := conversion.retraction.nonnegative 0%nat0_fast &nothing.
    unfold Bin.Signed.convert.from.nat0.fast in &r.
    ipso &r.
  }
  lemma fits
    : convert.into.bin.signed (convert.from.bin.signed (\negate ((x : Bin.Signed) \div &d)))
      = (\negate ((x : Bin.Signed) \div &d)).
  {
    match (convert.into.bin.signed &x) with | Negative p | Zero | Positive p end |- t.
    - let proof r := conversion.boundedness.negative &x &p &t.
      lemma below : (((p : \Nat0.Fast) \div &d) < half)%nat0_fast.
      {
        match &r with | same | smaller end.
        - match &d with | Unity | AppendZero d' | AppendOne d' end.
          + let proof g := congru Nat0.Fast.convert.into.nat.fast, &same.
            unfold Nat0.Fast.convert.into.nat.fast in &g.
            let proof k := Option.Law.some.injectivity &g.
            leibniz &k in &h.
            ex
              (&h
                ((refl (Bin.Signed.Negative half)) \conj
                  (refl Nat.Fast.Unity)))
              quodlibet.
          + lemma differ : \neg (Nat.Fast.convert.into.nat (&d' :: 0)%nat_fast = Nat.One).
            {
              intro k.
              lemma both
                : Nat.Fast.convert.into.nat (&d' :: 0)%nat_fast
                  = Nat.Fast.convert.into.nat Nat.Fast.Unity.
              {
                leibniz &k in |- *.
                quod idem est.
              }
              let proof j := Nat.Fast.Law.conversion.injectivity &both.
              ex &j quodlibet.
            }
            leibniz (symm &same) in |- *.
            mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
            ipso (Nat0.Law.division.quotient.strict.boundedness _ _ &differ).
          + lemma differ : \neg (Nat.Fast.convert.into.nat (&d' :: 1)%nat_fast = Nat.One).
            {
              intro k.
              lemma both
                : Nat.Fast.convert.into.nat (&d' :: 1)%nat_fast
                  = Nat.Fast.convert.into.nat Nat.Fast.Unity.
              {
                leibniz &k in |- *.
                quod idem est.
              }
              let proof j := Nat.Fast.Law.conversion.injectivity &both.
              ex &j quodlibet.
            }
            leibniz (symm &same) in |- *.
            mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
            ipso (Nat0.Law.division.quotient.strict.boundedness _ _ &differ).
        - mutatis mutandis (\Nat0.Fast -> \Nat0) in &smaller |- *.
          ipso
            (Closure.Reflexive.Law.left.absorption
              (Nat0.Law.division.quotient.boundedness _ _) &smaller).
      }
      lemma unfolded
        : (Bin.Signed.Negative &p \div &d)
          = \negate (Bin.Signed.convert.from.nat0.fast ((p : \Nat0.Fast) \div &d)).
      {
        quod idem est.
      }
      leibniz &unfolded in |- *.
      lemma involution
        : (\negate)
            (\negate (Bin.Signed.convert.from.nat0.fast ((p : \Nat0.Fast) \div &d)))
          = Bin.Signed.convert.from.nat0.fast ((p : \Nat0.Fast) \div &d).
      {
        mutatis mutandis (Bin.Signed -> \Integer), (\Nat0.Fast -> \Nat0) in |- *.
        ipso (Integer.Law.negation.involution _).
      }
      leibniz &involution in |- *.
      ipso (conversion.retraction.nonnegative ((p : \Nat0.Fast) \div &d) &below).
    - ipso &origin.
    - let proof r := conversion.boundedness.positive &x &p &t.
      lemma b : (((p : \Nat0.Fast) \div &d) <= p)%nat0_fast.
      {
        mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
        ipso (Nat0.Law.division.quotient.boundedness _ _).
      }
      lemma unfolded
        : (Bin.Signed.Positive &p \div &d)
          = Bin.Signed.convert.from.nat0.fast ((p : \Nat0.Fast) \div &d).
      {
        quod idem est.
      }
      leibniz &unfolded in |- *.
      match (((p : \Nat0.Fast) \div &d)) with | Zero | Positive q end |- f.
      + ipso &origin.
      + lemma bounded : (q <= half)%nat0_fast.
        {
          unfold Nat0.Fast.LessThanOrEqualTo in |- *.
          ipso (_ \disj (Closure.Reflexive.Law.left.absorption &b &r)).
        }
        ipso (conversion.retraction.negative &q &bounded).
  }
  lemma facto
    : convert.into.bin.signed \map (divide &x &y) = Some (\negate ((x : Bin.Signed) \div d)).
  {
    unfold divide in |- *.
    leibniz &e in |- *.
    unfold (_ \map _), Option_functor, Option.map in |- *.
    leibniz &fits in |- *.
    quod idem est.
  }
  ipso facto.
Qed.

End division. (* Signed.Model.Law.conversion.division *)

Module modulo. (* Signed.Model.Law.conversion.modulo *)

(* A remainder by a divisor no larger than [half] fits the width. *)
(* Signed.Model.Law.conversion.modulo.remainder_fitting *)
#[local]
Lemma remainder_fitting
  : \forall (x : T) (d : \Nat.Fast),
      (d <= half)%nat0_fast
      -> convert.into.bin.signed (convert.from.bin.signed ((x : Bin.Signed) \modulo d))
        = ((x : Bin.Signed) \modulo d).
Proof.
  intros x d h.
  lemma origin : convert.into.bin.signed (convert.from.bin.signed 0%b) = 0%b.
  {
    lemma nothing : (0 < half)%nat0_fast.
    {
      unfold Nat0.Fast.LessThan in |- *.
      exists half.
      quod idem est.
    }
    let proof r := conversion.retraction.nonnegative 0%nat0_fast &nothing.
    unfold Bin.Signed.convert.from.nat0.fast in &r.
    ipso &r.
  }
  lemma under : \forall (n : \Nat0.Fast), ((n \modulo &d) < half)%nat0_fast.
  {
    intros n.
    lemma smaller : ((&n \modulo &d) < Nat0.Fast.Positive &d)%nat0_fast.
    {
      mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
      ipso (Nat0.Law.division.remainder.boundedness _ _).
    }
    ipso (Closure.Reflexive.Law.right.absorption &smaller &h).
  }
  match (convert.into.bin.signed &x) with | Negative p | Zero | Positive p end |- t.
  - lemma unfolded
      : (Bin.Signed.Negative &p \modulo &d)
        = \negate (Bin.Signed.convert.from.nat0.fast ((p : \Nat0.Fast) \modulo &d)).
    {
      quod idem est.
    }
    leibniz &unfolded in |- *.
    let proof b := &under p.
    match (((p : \Nat0.Fast) \modulo &d)) with | Zero | Positive q end |- f.
    + ipso &origin.
    + lemma bounded : (q <= half)%nat0_fast.
      {
        unfold Nat0.Fast.LessThanOrEqualTo in |- *.
        disj _, &b.
      }
      ipso (conversion.retraction.negative &q &bounded).
  - ipso &origin.
  - ipso (conversion.retraction.nonnegative ((p : \Nat0.Fast) \modulo &d) (&under p)).
Qed.

(* Signed.Model.Law.conversion.modulo.positive *)
Theorem positive
  : \forall (x : T) (y : T) (d : \Nat.Fast),
      convert.into.bin.signed y = Bin.Signed.Positive d
      -> convert.into.bin.signed \map (x \modulo y) = Some ((x : Bin.Signed) \modulo d).
Proof.
  intros x y d e.
  let proof r := conversion.boundedness.positive &y &d &e.
  lemma bounded : (d <= half)%nat0_fast.
  {
    unfold Nat0.Fast.LessThanOrEqualTo in |- *.
    disj _, &r.
  }
  lemma facto
    : convert.into.bin.signed \map (modulo &x &y) = Some ((x : Bin.Signed) \modulo d).
  {
    unfold modulo in |- *.
    leibniz &e in |- *.
    unfold (_ \map _), Option_functor, Option.map in |- *.
    leibniz (remainder_fitting &x &d &bounded) in |- *.
    quod idem est.
  }
  ipso facto.
Qed.

(* Signed.Model.Law.conversion.modulo.negative *)
Theorem negative
  : \forall (x : T) (y : T) (d : \Nat.Fast),
      convert.into.bin.signed y = Bin.Signed.Negative d
      -> convert.into.bin.signed \map (x \modulo y) = Some ((x : Bin.Signed) \modulo d).
Proof.
  intros x y d e.
  lemma facto
    : convert.into.bin.signed \map (modulo &x &y) = Some ((x : Bin.Signed) \modulo d).
  {
    unfold modulo in |- *.
    leibniz &e in |- *.
    unfold (_ \map _), Option_functor, Option.map in |- *.
    leibniz (remainder_fitting &x &d (conversion.boundedness.negative &y &d &e)) in |- *.
    quod idem est.
  }
  ipso facto.
Qed.

End modulo. (* Signed.Model.Law.conversion.modulo *)

Module bits. (* Signed.Model.Law.conversion.bits *)

(* Signed.Model.Law.conversion.bits.retraction *)
Theorem retraction : \forall (a : W.Bits), convert.into.bits (convert.from.bits a) = a.
Proof.
  intros a.
  quod idem est.
Qed.

(* Signed.Model.Law.conversion.bits.section *)
Theorem section : \forall (x : T), convert.from.bits (convert.into.bits x) = x.
Proof.
  intros x.
  match &x with | introduction a end.
  quod idem est.
Qed.

End bits. (* Signed.Model.Law.conversion.bits *)

Module comparison. (* Signed.Model.Law.conversion.comparison *)

(* Signed.Model.Law.conversion.comparison.equality *)
Theorem equality
  : \forall (x : T) (y : T),
      equal_to x y = ((convert.into.bin.signed x) == (convert.into.bin.signed y)).
Proof.
  intros x y.
  quod idem est.
Qed.

(* Signed.Model.Law.conversion.comparison.strict *)
Theorem strict
  : \forall (x : T) (y : T),
      less_than x y = ((convert.into.bin.signed x) \precedes (convert.into.bin.signed y)).
Proof.
  intros x y.
  quod idem est.
Qed.

End comparison. (* Signed.Model.Law.conversion.comparison *)

Module forward. (* Signed.Model.Law.conversion.forward *)

(* Signed.Model.Law.conversion.forward.specification *)
Theorem specification
  : \forall (x : T),
      convert.into.bin.signed x
      = Bin.Signed.sub.nat0.fast (reinterpret.unsigned x)
          (Nat0.Fast.Positive modulus \mul Bit.convert.into.nat0.fast (bit.sign x)).
Proof.
  intro x.
  quod idem est.
Qed.

End forward. (* Signed.Model.Law.conversion.forward *)

Module backward. (* Signed.Model.Law.conversion.backward *)

(* Signed.Model.Law.conversion.backward.specification *)
Theorem specification
  : \forall (z : Bin.Signed),
      convert.from.bin.signed z
      = convert.from.nat0.fast (Bin.Signed.ramp z)
          \add (\negate (convert.from.nat0.fast (Bin.Signed.ramp (\negate z)))).
Proof.
  intro z.
  quod idem est.
Qed.

End backward. (* Signed.Model.Law.conversion.backward *)

End conversion. (* Signed.Model.Law.conversion *)

Module equality. (* Signed.Model.Law.equality *)

(* Signed.Model.Law.equality.reflection *)
Theorem reflection : \forall (x : T) (y : T), equal_to x y = true \Biconditional x = y.
Proof.
  intros x y.
  leibniz (conversion.comparison.equality &x &y) in |- *.
  let proof r
    := Setoid.Decidable.reflection (convert.into.bin.signed &x) (convert.into.bin.signed &y).
  divide et impera.
  - intro c.
    ipso (conversion.injectivity (modus aequans &r, &c)).
  - intro e.
    ipso (modus aequans &r, (congru convert.into.bin.signed, &e)).
Qed.

End equality. (* Signed.Model.Law.equality *)

Module order. (* Signed.Model.Law.order *)

Module strict. (* Signed.Model.Law.order.strict *)

(* Signed.Model.Law.order.strict.specification *)
Theorem specification
  : \forall (x : T) (y : T),
      LessThan x y
      \Biconditional Bin.Signed.LessThan (convert.into.bin.signed x) (convert.into.bin.signed y).
Proof.
  intros x y.
  divide et impera.
  - ut supra.
  - intro h.
    ipso &h.
Qed.

(* Signed.Model.Law.order.strict.transitivity *)
Theorem transitivity
  : \forall {x : T} {y : T} {z : T}, x < y -> y < z -> x < z.
Proof.
  intros x y z h1 h2.
  let proof g1 := modus aequans (order.strict.specification &x &y), &h1.
  let proof g2 := modus aequans (order.strict.specification &y &z), &h2.
  let proof facto := modus aequans (order.strict.specification &x &z),
    (Bin.Signed.Law.order.strict.transitivity &g1 &g2).
  ipso facto.
Qed.

(* Signed.Model.Law.order.strict.irreflexivity *)
Theorem irreflexivity : \forall (x : T), \neg (x < x).
Proof.
  intro x.
  unfold (\neg _) in |- *.
  intro h.
  let proof g := modus aequans (order.strict.specification &x &x), &h.
  ex (Bin.Signed.Law.order.strict.irreflexivity (convert.into.bin.signed &x) &g) quodlibet.
Qed.

(* Signed.Model.Law.order.strict.trichotomy *)
Theorem trichotomy : \forall (x : T) (y : T), (x < y) \Disjunction (x = y) \Disjunction (y < x).
Proof.
  intros x y.
  let proof t
    := Bin.Signed.Law.order.strict.trichotomy
      (convert.into.bin.signed &x) (convert.into.bin.signed &y).
  match &t : Disjunction with | introduction_left less | introduction_right rest end.
  - disj (modus aequans (order.strict.specification &x &y), &less), _.
  - match &rest : Disjunction with | introduction_left equal | introduction_right greater end.
    + ipso (_ \disj ((conversion.injectivity &equal) \disj _)).
    + ipso (_ \disj (_ \disj (modus aequans (order.strict.specification &y &x), &greater))).
Qed.

(* Signed.Model.Law.order.strict.reflection *)
Theorem reflection : \forall (x : T) (y : T), less_than x y = true \Biconditional x < y.
Proof.
  intros x y.
  leibniz (conversion.comparison.strict &x &y) in |- *.
  let proof r := Ordered.reflection (convert.into.bin.signed &x) (convert.into.bin.signed &y).
  divide et impera.
  - intro c.
    ipso (modus aequans (order.strict.specification &x &y), (modus aequans &r, &c)).
  - intro h.
    ipso (modus aequans &r, (modus aequans (order.strict.specification &x &y), &h)).
Qed.

End strict. (* Signed.Model.Law.order.strict *)

(* Signed.Model.Law.order.specification *)
Theorem specification : \forall (x : T) (y : T), x <= y \Biconditional x = y \Disjunction x < y.
Proof.
  intros x y.
  divide et impera.
  - ut supra.
  - intro h.
    ipso &h.
Qed.

End order. (* Signed.Model.Law.order *)

Module flag. (* Signed.Model.Law.flag *)

Module addition. (* Signed.Model.Law.flag.addition *)

(* Signed.Model.Law.flag.addition.specification *)
Theorem specification
  : \forall (x : T) (y : T),
      (\pi_1 (add.with'.overflow x y))
      = (\not ((bit.sign x) \xor (bit.sign y))) \and
          ((bit.sign (x \add y)) \xor (bit.sign x)).
Proof.
  intros x y.
  match &x with | introduction a end.
  match &y with | introduction b end.
  quod idem est.
Qed.

End addition. (* Signed.Model.Law.flag.addition *)

Module subtraction. (* Signed.Model.Law.flag.subtraction *)

(* Signed.Model.Law.flag.subtraction.specification *)
Theorem specification
  : \forall (x : T) (y : T),
      (\pi_1 (sub.with'.overflow x y))
      = ((bit.sign x) \xor (bit.sign y)) \and ((bit.sign (x \sub y)) \xor (bit.sign x)).
Proof.
  intros x y.
  match &x with | introduction a end.
  match &y with | introduction b end.
  quod idem est.
Qed.

End subtraction. (* Signed.Model.Law.flag.subtraction *)

Module multiplication. (* Signed.Model.Law.flag.multiplication *)

(* Signed.Model.Law.flag.multiplication.specification *)
Theorem specification
  : \forall (x : T) (y : T),
      mul.with'.overflow x y
      = (match
        ((convert.into.bin.signed x \mul convert.into.bin.signed y)
          <=> (convert.into.bin.signed Min))
        with
         | Comparison.Less    => 1%bit
         | Comparison.Equal   => 0%bit
         | Comparison.Greater =>
            match
              ((convert.into.bin.signed x \mul convert.into.bin.signed y)
                <=> (convert.into.bin.signed Max))
              with
            | Comparison.Less    => 0%bit
            | Comparison.Equal   => 0%bit
            | Comparison.Greater => 1%bit
            end
         end \product
        (x \mul y)).
Proof.
  intros x y.
  quod idem est.
Qed.

End multiplication. (* Signed.Model.Law.flag.multiplication *)

End flag. (* Signed.Model.Law.flag *)

Module minimum. (* Signed.Model.Law.minimum *)

(* [Min] is read without a sign as [half], and its top bit is set. *)
(* Signed.Model.Law.minimum.specification *)
Theorem specification : convert.into.bin.signed Min = Bin.Signed.Negative half.
Proof.
  lemma value : reinterpret.unsigned Min = Nat0.Fast.Positive half.
  {
    let proof read
      : W.convert.into.nat0.fast (W.convert.from.nat0.fast (Nat0.Fast.Positive half))
        = (Nat0.Fast.Positive half \modulo modulus)
      := W.Law.conversion.reduction (Nat0.Fast.Positive half).
    leibniz
      (Modular.Law.remainder.identity (Nat0.Fast.Positive half) modulus Law1.half_boundedness)
      in &read.
    ipso &read.
  }
  lemma top : bit.sign Min = 1%bit.
  {
    match (bit.sign Min) with | Zero | One end |- s.
    - let proof small := reinterpretation.sign.clear Min &s.
      leibniz &value in &small.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in &small.
      ex (Nat0.Law.order.strict.irreflexivity _ &small) quodlibet.
    - quod idem est.
  }
  unfold convert.into.bin.signed in |- *.
  leibniz
    -> &value,
    -> &top,
    -> Law1.modulus_unit
    in |- *.
  ipso
    (conversion.difference_nat0_invariance
      (Nat0.Fast.Positive half) (Nat0.Fast.Positive modulus)
      0%nat0_fast (Nat0.Fast.Positive half) Law1.half_doubling).
Qed.

(* Signed.Model.Law.minimum.negation *)
Theorem negation : \negate Min = Min.
Proof.
  lemma value : reinterpret.unsigned Min = Nat0.Fast.Positive half.
  {
    let proof read
      : W.convert.into.nat0.fast (W.convert.from.nat0.fast (Nat0.Fast.Positive half))
        = (Nat0.Fast.Positive half \modulo modulus)
      := W.Law.conversion.reduction (Nat0.Fast.Positive half).
    leibniz
      (Modular.Law.remainder.identity (Nat0.Fast.Positive half) modulus Law1.half_boundedness)
      in &read.
    ipso &read.
  }
  lemma doubled : Min \add Min = Zero.
  {
    lemma facto : reinterpret.unsigned (Min \add Min) = reinterpret.unsigned Zero.
    {
      leibniz
        -> (reinterpretation.addition Min Min),
        -> &value,
        -> Law1.half_doubling,
        -> reinterpretation.zero
        in |- *.
      ipso Law1.modulus_remainder.
    }
    ipso (reinterpretation.injectivity &facto).
  }
  match (addition.identity (\negate Min)) with | _ right end.
  match (addition.inverse Min) with | left _ end.
  match (addition.identity Min) with | unit _ end.
  leibniz?
    &right,
    &doubled,
    (addition.associativity (\negate Min) Min Min),
    &left,
    &unit
    in |- *.
  quod idem est.
Qed.

End minimum. (* Signed.Model.Law.minimum *)

Module maximum. (* Signed.Model.Law.maximum *)

(* [Max] is read without a sign as one below [half], and its top bit is
 * clear.
 *)
(* Signed.Model.Law.maximum.reading *)
#[local]
Lemma reading
  : convert.into.bin.signed Max
    = Bin.Signed.sub.nat0.fast
        (Nat0.Fast.sub.saturating (Nat0.Fast.Positive half) 1%nat0_fast) 0%nat0_fast.
Proof.
  match (Modular.Law.predecessor.specification half) with | below sum end.
  lemma value
    : reinterpret.unsigned Max
      = Nat0.Fast.sub.saturating (Nat0.Fast.Positive half) 1%nat0_fast.
  {
    let proof read
      : W.convert.into.nat0.fast
          (W.convert.from.nat0.fast
            (Nat0.Fast.sub.saturating (Nat0.Fast.Positive half) 1%nat0_fast))
        = (Nat0.Fast.sub.saturating (Nat0.Fast.Positive half) 1 \modulo modulus)%nat0_fast
      := W.Law.conversion.reduction
          (Nat0.Fast.sub.saturating (Nat0.Fast.Positive half) 1%nat0_fast).
    leibniz
      (Modular.Law.remainder.identity _ modulus
        (Nat0.Fast.Law.order.strict.transitivity &below Law1.half_boundedness))
      in &read.
    ipso &read.
  }
  lemma clear : bit.sign Max = 0%bit.
  {
    match (bit.sign Max) with | Zero | One end |- s.
    - quod idem est.
    - let proof big := reinterpretation.sign.set Max &s.
      leibniz &value in &big.
      mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &big, &below.
      ex
        (Nat0.Law.order.strict.irreflexivity _ (Closure.Reflexive.Law.right.absorption &below &big))
        quodlibet.
  }
  unfold convert.into.bin.signed in |- *.
  leibniz
    -> &value,
    -> &clear
    in |- *.
  quod idem est.
Qed.

(* Signed.Model.Law.maximum.specification *)
Theorem specification : (convert.into.bin.signed Max \add 1 = Bin.Signed.Positive half)%b.
Proof.
  match (Modular.Law.predecessor.specification half) with | below sum end.
  let proof joined
    := conversion.difference_nat0_additivity
        (Nat0.Fast.sub.saturating (Nat0.Fast.Positive half) 1%nat0_fast) 0%nat0_fast
        1%nat0_fast 0%nat0_fast.
  leibniz &sum in &joined.
  leibniz maximum.reading in |- *.
  ipso &joined.
Qed.

(* Signed.Model.Law.maximum.positivity *)
Theorem positivity : (0 < convert.into.bin.signed Max)%b.
Proof.
  match (Modular.Law.predecessor.specification half) with | below sum end.
  leibniz maximum.reading in |- *.
  match (Nat0.Fast.sub.saturating (Nat0.Fast.Positive half) 1%nat0_fast) with
  | Zero | Positive q end |- e.
  - let proof one
      : (1 < Nat0.Fast.Positive half)%nat0_fast
      := W.Law.half.exceedance.
    leibniz (symm &sum) in &one.
    mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &one.
    ex (Nat0.Law.order.strict.irreflexivity _ &one) quodlibet.
  - unfold Bin.Signed.LessThan in |- *.
    exists &q.
    quod idem est.
Qed.

End maximum. (* Signed.Model.Law.maximum *)

Module one. (* Signed.Model.Law.one *)

(* Signed.Model.Law.one.specification *)
Theorem specification : convert.into.bin.signed One = 1%b.
Proof.
  lemma clear : bit.sign One = 0%bit.
  {
    match (bit.sign One) with | Zero | One end |- s.
    - quod idem est.
    - let proof big := reinterpretation.sign.set One &s.
      let proof small := W.Law.half.exceedance.
      leibniz reinterpretation.one in &big.
      mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &big, &small.
      ex
        (Nat0.Law.order.strict.irreflexivity _ (Closure.Reflexive.Law.right.absorption &small &big))
        quodlibet.
  }
  unfold convert.into.bin.signed in |- *.
  leibniz
    -> reinterpretation.one,
    -> &clear
    in |- *.
  quod idem est.
Qed.

End one. (* Signed.Model.Law.one *)

Module modulus. (* Signed.Model.Law.modulus *)

(* Signed.Model.Law.modulus.specification *)
Theorem specification
  : (Bin.Signed.Positive modulus = Bin.Signed.Positive half \add Bin.Signed.Positive half).
Proof.
  ipso (congru Bin.Signed.Positive, W.Law.modulus.specification).
Qed.

(* Signed.Model.Law.modulus.wrapping *)
Theorem wrapping : convert.from.bin.signed (Bin.Signed.Positive modulus) = Zero.
Proof.
  lemma vanishing : convert.from.nat0.fast (Nat0.Fast.Positive modulus) = Zero.
  {
    lemma facto
      : reinterpret.unsigned (convert.from.nat0.fast (Nat0.Fast.Positive modulus))
        = reinterpret.unsigned Zero.
    {
      leibniz
        -> (reinterpretation.reduction (Nat0.Fast.Positive modulus)),
        -> reinterpretation.zero
        in |- *.
      ipso Law1.modulus_remainder.
    }
    ipso (reinterpretation.injectivity &facto).
  }
  let proof through := conversion.bin.signed.nonnegative (Nat0.Fast.Positive modulus).
  leibniz &vanishing in &through.
  ipso &through.
Qed.

End modulus. (* Signed.Model.Law.modulus *)

Module beyond. (* Signed.Model.Law.beyond *)

(* Signed.Model.Law.beyond.specification *)
Theorem specification
  : (Bin.Signed.Positive beyond = Bin.Signed.Positive modulus \add Bin.Signed.Positive half).
Proof.
  ipso (congru Bin.Signed.Positive, W.Law.beyond.specification).
Qed.

End beyond. (* Signed.Model.Law.beyond *)

(* A value is fixed by its [Bin.Signed] reading. *)
(* Signed.Model.Law.injectivity *)
Lemma injectivity
  : \forall {x : T} {y : T},
      convert.into.bin.signed x = convert.into.bin.signed y -> x = y.
Proof.
  intros x y e.
  leibniz?
    (conversion.section &x),
    (conversion.section &y),
    &e
    in |- *.
  quod idem est.
Qed.

(* The least value is at most the greatest. *)
(* Signed.Model.Law.ordered *)
Lemma ordered : (Bin.Signed.Negative half <= convert.into.bin.signed Max)%b.
Proof.
  let proof positive := maximum.positivity.
  mutatis mutandis (Bin.Signed -> \Integer) in &positive |- *.
  ipso
    (_ \disj
      (Integer.Law.order.strict.transitivity (Integer.Law.order.sign.negativity _) &positive)).
Qed.

(* [\negate (\negate x)] is [(\negate (\negate x)) \add ((\negate x) \add x)], and the first two add
 *   up to zero.
 *)
(* Signed.Model.Law.involution *)
Lemma involution : \forall (x : T), (\negate (\negate x)) = x.
Proof.
  intro x.
  match (addition.identity (\negate (\negate &x))) with | _ i end.
  leibniz (symm &i) in |- *.
  match (addition.inverse &x) with | l _ end.
  leibniz (symm &l) in |- *.
  leibniz (symm (addition.associativity (\negate (\negate &x)) (\negate &x) &x)) in |- *.
  match (addition.inverse (\negate &x)) with | cancel _ end.
  leibniz &cancel in |- *.
  match (addition.identity &x) with | z _ end.
  ipso &z.
Qed.

(* Both sides have the unsigned reading [(m \mul n) \modulo modulus]. *)
(* Signed.Model.Law.multiplicativity *)
Lemma multiplicativity
  : \forall (m : \Nat0.Fast) (n : \Nat0.Fast),
      convert.from.nat0.fast (m \mul n)
      = convert.from.nat0.fast m \mul convert.from.nat0.fast n.
Proof.
  intros m n.
  lemma facto
    : reinterpret.unsigned (convert.from.nat0.fast (m \mul n))
      = reinterpret.unsigned (convert.from.nat0.fast m \mul convert.from.nat0.fast n).
  {
    leibniz
      -> (reinterpretation.reduction (&m \mul &n)),
      -> (reinterpretation.multiplication (convert.from.nat0.fast &m) (convert.from.nat0.fast &n)),
      -> (reinterpretation.reduction &m),
      -> (reinterpretation.reduction &n)
      in |- *.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    leibniz
      -> (Nat0.Law.modulo.product.left.absorption
        (Nat0.Fast.convert.into.nat0 &m)
        (Nat0.Fast.convert.into.nat0 &n \modulo Nat.Fast.convert.into.nat modulus)
        (Nat.Fast.convert.into.nat modulus)),
      -> (Nat0.Law.modulo.product.right.absorption
        (Nat0.Fast.convert.into.nat0 &m) (Nat0.Fast.convert.into.nat0 &n)
        (Nat.Fast.convert.into.nat modulus))
      in |- *.
    quod idem est.
  }
  ipso (reinterpretation.injectivity &facto).
Qed.

Module bound. (* Signed.Model.Law.bound *)

(* The bounds of [conversion.boundedness.positive] and
 * [conversion.boundedness.negative], read in [Bin.Signed]'s order.
 *)
(* Signed.Model.Law.bound.range *)
Theorem range
  : \forall (x : T),
    (Bin.Signed.Negative half <= convert.into.bin.signed x
      \Conjunction convert.into.bin.signed x <= convert.into.bin.signed Max)%b.
Proof.
  intro x.
  match (convert.into.bin.signed &x) with | p | | p end |- e.
  - let proof b := conversion.boundedness.negative &x &p &e.
    divide et impera.
    + match &b with | same | smaller end.
      * lemma facto : half = p.
        {
          let proof facto := congru (\fun (n : \Nat0.Fast) .
            match n with
            | Nat0.Fast.Zero       => &p
            | Nat0.Fast.Positive q => q
            end), &same.
          ipso facto.
        }
        leibniz &facto in |- *.
        ipso ((refl (Bin.Signed.Negative &p)) \disj _).
      * lemma facto : (Bin.Signed.Negative half < Bin.Signed.Negative p)%b.
        {
          mutatis mutandis (Bin.Signed -> \Integer), (\Nat0.Fast -> \Nat0) in &smaller |- *.
          let proof lifted
            := modus aequans (Integer.Law.order.embedding.preservation _ _), &smaller.
          ipso (modus aequans (Integer.Law.order.negation.strict.reversal _ _), &lifted).
        }
        disj _, &facto.
    + let proof positive := maximum.positivity.
      mutatis mutandis (Bin.Signed -> \Integer) in &positive |- *.
      ipso (_ \disj
            (Integer.Law.order.strict.transitivity (Integer.Law.order.sign.negativity _)
              &positive)).
  - divide et impera.
    + mutatis mutandis (Bin.Signed -> \Integer) in |- *.
      ipso (_ \disj (Integer.Law.order.sign.negativity _)).
    + ipso (_ \disj maximum.positivity).
  - let proof b := conversion.boundedness.positive &x &p &e.
    divide et impera.
    + mutatis mutandis (Bin.Signed -> \Integer) in |- *.
      ipso (_ \disj
            (Integer.Law.order.strict.transitivity
              (Integer.Law.order.sign.negativity _) (Integer.Law.order.sign.positivity _))).
    + lemma facto : (Bin.Signed.Positive p < convert.into.bin.signed Max \add 1)%b.
      {
        leibniz maximum.specification in |- *.
        mutatis mutandis (Bin.Signed -> \Integer), (\Nat0.Fast -> \Nat0) in &b |- *.
        ipso (modus aequans (Integer.Law.order.embedding.preservation _ _), &b).
      }
      mutatis mutandis (Bin.Signed -> \Integer), (\Nat.Fast -> \Nat) in &facto |- *.
      ipso (modus aequans (Integer.Law.order.discreteness _ _), &facto).
Qed.

(* Signed.Model.Law.bound.lower *)
Theorem lower : \forall (x : T), Min <= x.
Proof.
  intro x.
  match (bound.range &x) with | low _ end.
  match &low with | same | smaller end.
  - lemma facto : convert.into.bin.signed Min = convert.into.bin.signed x.
    {
      leibniz minimum.specification in |- *.
      ipso &same.
    }
    ipso (modus aequans (order.specification Min &x), ((injectivity &facto) \disj _)).
  - lemma facto : Min < x.
    {
      leibniz (symm minimum.specification) in &smaller.
      ipso (modus aequans (order.strict.specification Min &x), &smaller).
    }
    ipso (modus aequans (order.specification Min &x), (_ \disj &facto)).
Qed.

(* Signed.Model.Law.bound.upper *)
Theorem upper : \forall (x : T), x <= Max.
Proof.
  intro x.
  match (bound.range &x) with | _ high end.
  match &high with | same | smaller end.
  - ipso (modus aequans (order.specification &x Max), ((injectivity &same) \disj _)).
  - let proof facto := modus aequans (order.specification &x Max),
      (_ \disj (modus aequans (order.strict.specification &x Max), &smaller)).
    ipso facto.
Qed.

End bound. (* Signed.Model.Law.bound *)

Module sign. (* Signed.Model.Law.sign *)

(* A clear sign bit leaves the reading the unsigned value itself. *)
(* Signed.Model.Law.sign.clear *)
Theorem clear : \forall (x : T), bit.sign x = 0%bit -> (0 <= convert.into.bin.signed x)%b.
Proof.
  intros x s.
  leibniz
    -> (conversion.forward.specification &x),
    -> &s
    in |- *.
  lemma scaled : (Nat0.Fast.Positive modulus \mul Bit.convert.into.nat0.fast 0 = 0)%nat0_fast.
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
  mutatis mutandis (Bin.Signed -> \Integer) in |- *.
  ipso (Integer.Law.order.embedding.nonnegativity _).
Qed.

(* A set sign bit takes the modulus from an unsigned value below it. *)
(* Signed.Model.Law.sign.set *)
Theorem set : \forall (x : T), bit.sign x = 1%bit -> (convert.into.bin.signed x < 0)%b.
Proof.
  intros x s.
  leibniz
    -> (conversion.forward.specification &x),
    -> &s
    in |- *.
  lemma whole
    : (Nat0.Fast.Positive modulus \mul Bit.convert.into.nat0.fast 1
      = Nat0.Fast.Positive modulus)%nat0_fast.
  {
    match (Nat0.Fast.Law.multiplication.identity (Nat0.Fast.Positive modulus)) with | _ r end.
    ipso &r.
  }
  leibniz &whole in |- *.
  lemma split
    : \forall (a : \Nat0.Fast) (b : \Nat0.Fast),
        Bin.Signed.sub.nat0.fast a b
        = (Bin.Signed.convert.from.nat0.fast a
          \add (\negate) (Bin.Signed.convert.from.nat0.fast b)).
  {
    intros a b.
    match &a with | | p end; match &b with | | q end;
      quod idem est.
  }
  leibniz (&split (reinterpret.unsigned &x) (Nat0.Fast.Positive modulus)) in |- *.
  let proof bound := reinterpretation.boundedness &x.
  mutatis mutandis (Bin.Signed -> \Integer), (\Nat0.Fast -> \Nat0) in &bound |- *.
  let proof lifted := modus aequans (Integer.Law.order.embedding.preservation _ _), &bound.
  let proof shifted
    := Integer.Law.order.subtraction.left.monotonicity
      (Integer.convert.from.nat0 (Nat0.Positive (Nat.Fast.convert.into.nat modulus))) _ _ &lifted.
  leibniz
    (subtraction_vanishing
      (Integer.convert.from.nat0 (Nat0.Positive (Nat.Fast.convert.into.nat modulus))))
    in &shifted.
  ipso &shifted.
Qed.

End sign. (* Signed.Model.Law.sign *)

Module wrapping. (* Signed.Model.Law.wrapping *)

(* [Bin.Signed.add] is the difference of the summed positive parts and the
 * summed negative parts, and [convert.from.bin.signed] carries a difference and
 * a sum over; what is left is regrouping the four parts.
 *)
(* Signed.Model.Law.wrapping.additivity *)
Theorem additivity
  : \forall (a : Bin.Signed) (b : Bin.Signed),
      convert.from.bin.signed (a \add b)
      = convert.from.bin.signed a \add convert.from.bin.signed b.
Proof.
  intros a b.
  lemma inverted : \forall (c : T) (d : T), (\negate (c \add d)) = (\negate c) \add (\negate d).
  {
    intros c d.
    lemma undone : (c \add d) \add ((\negate c) \add (\negate d)) = Zero.
    {
      leibniz?
        (addition.commutativity (\negate &c) (\negate &d)),
        (addition.associativity &c &d ((\negate &d) \add (\negate &c))),
        (addition.associativity &d (\negate &d) (\negate &c))
        in |- *.
      match (addition.inverse &d) with | _ right_d end.
      match (addition.identity (\negate &c)) with | left_c _ end.
      match (addition.inverse &c) with | _ right_c end.
      leibniz
        -> &right_d,
        -> &left_c,
        -> &right_c
        in |- *.
      quod idem est.
    }
    match (addition.identity (\negate (&c \add &d))) with | _ plus_zero end.
    leibniz
      <- &plus_zero,
      <- &undone
      in |- *.
    leibniz
      (symm
        (addition.associativity (\negate (&c \add &d)) (&c \add &d)
          ((\negate &c) \add (\negate &d))))
      in |- *.
    match (addition.inverse (&c \add &d)) with | left_inverse _ end.
    match (addition.identity ((\negate &c) \add (\negate &d))) with | left_identity _ end.
    leibniz
      -> &left_inverse,
      -> &left_identity
      in |- *.
    quod idem est.
  }
  lemma unfolded
    : (&a \add &b)
      = Bin.Signed.sub.nat0.fast
          (Bin.Signed.ramp &a \add Bin.Signed.ramp &b)
          (Bin.Signed.ramp (\negate &a) \add Bin.Signed.ramp (\negate &b)).
  {
    quod idem est.
  }
  leibniz &unfolded in |- *.
  leibniz
    -> (conversion.difference
      (Bin.Signed.ramp &a \add Bin.Signed.ramp &b)
      (Bin.Signed.ramp (\negate &a) \add Bin.Signed.ramp (\negate &b))),
    -> (reinterpretation.reduction.additivity (Bin.Signed.ramp &a) (Bin.Signed.ramp &b)),
    -> (reinterpretation.reduction.additivity (Bin.Signed.ramp (\negate &a))
      (Bin.Signed.ramp (\negate &b)))
    in |- *.
  leibniz
    (&inverted
      (convert.from.nat0.fast (Bin.Signed.ramp (\negate &a)))
      (convert.from.nat0.fast (Bin.Signed.ramp (\negate &b))))
    in |- *.
  leibniz
    -> (conversion.backward.specification &a),
    -> (conversion.backward.specification &b)
    in |- *.
  let pa := convert.from.nat0.fast (Bin.Signed.ramp &a) in |- *.
  let pb := convert.from.nat0.fast (Bin.Signed.ramp &b) in |- *.
  let na := (\negate convert.from.nat0.fast (Bin.Signed.ramp (\negate &a))) in |- *.
  let nb := (\negate convert.from.nat0.fast (Bin.Signed.ramp (\negate &b))) in |- *.
  leibniz?
    (addition.associativity &pa &pb (&na \add &nb)),
    (addition.associativity &pb &na &nb),
    (addition.commutativity &pb &na),
    (addition.associativity &na &pb &nb),
    (addition.associativity &pa &na (&pb \add &nb))
    in |- *.
  quod idem est.
Qed.

(* [convert.from.bin.signed a] plus [convert.from.bin.signed (\negate a)] is
 * [convert.from.bin.signed 0], so the second is the inverse of the first.
 *)
(* Signed.Model.Law.wrapping.negation *)
Theorem negation
  : \forall (a : Bin.Signed),
      convert.from.bin.signed (\negate a) = \negate convert.from.bin.signed a.
Proof.
  intro a.
  lemma zero : convert.from.bin.signed a \add convert.from.bin.signed (\negate a) = Zero.
  {
    match (Bin.Signed.Law.addition.inverse &a) with | _ cancel end.
    leibniz?
      (wrapping.additivity &a (\negate &a)),
      &cancel,
      (conversion.backward.specification 0%b)
      in |- *.
    lemma origin : convert.from.nat0.fast (Bin.Signed.ramp 0%b) = Zero.
    {
      ipso reinterpretation.reduction.zero.
    }
    lemma negated_origin : convert.from.nat0.fast (Bin.Signed.ramp (\negate 0%b)) = Zero.
    {
      ipso reinterpretation.reduction.zero.
    }
    leibniz
      -> &origin,
      -> &negated_origin
      in |- *.
    match (addition.inverse Zero) with | _ right_inverse end.
    ipso &right_inverse.
  }
  match (addition.identity (convert.from.bin.signed (\negate &a))) with | left_identity _ end.
  match (addition.inverse (convert.from.bin.signed &a)) with | left_inverse _ end.
  leibniz
    <- &left_identity,
    <- &left_inverse
    in |- *.
  leibniz
    -> (addition.associativity (\negate convert.from.bin.signed &a) (convert.from.bin.signed &a)
      (convert.from.bin.signed (\negate &a))),
    -> &zero
    in |- *.
  match (addition.identity (\negate convert.from.bin.signed &a)) with | _ right_identity end.
  ipso &right_identity.
Qed.

(* Signed.Model.Law.wrapping.summation *)
Theorem summation
  : \forall (x : T) (y : T),
      x \add y
      = convert.from.bin.signed (convert.into.bin.signed x \add convert.into.bin.signed y).
Proof.
  intros x y.
  leibniz
    -> (wrapping.additivity (convert.into.bin.signed &x) (convert.into.bin.signed &y)),
    -> (conversion.section &x),
    -> (conversion.section &y)
    in |- *.
  quod idem est.
Qed.

(* Signed.Model.Law.wrapping.difference *)
Theorem difference
  : \forall (x : T) (y : T),
      x \sub y
      = convert.from.bin.signed (convert.into.bin.signed x \sub convert.into.bin.signed y).
Proof.
  intros x y.
  leibniz (subtraction.specification &x &y) in |- *.
  lemma unfolded
    : (convert.into.bin.signed &x \sub convert.into.bin.signed &y)
      = (convert.into.bin.signed &x \add (\negate (convert.into.bin.signed &y))).
  {
    quod idem est.
  }
  leibniz &unfolded in |- *.
  leibniz
    -> (wrapping.additivity (convert.into.bin.signed &x) (\negate (convert.into.bin.signed &y))),
    -> (wrapping.negation (convert.into.bin.signed &y)),
    -> (conversion.section &x),
    -> (conversion.section &y)
    in |- *.
  quod idem est.
Qed.

(* By the signs of [a] and [b]: [convert.from.bin.signed] of a positive [p] is
 * [convert.from.nat0.fast p] and of a negative one its negation, [mul] takes
 * the signs out as [Bin.Signed.mul] does, and [convert.from.nat0.fast] is
 * multiplicative.
 *)
(* Signed.Model.Law.wrapping.multiplicativity *)
Theorem multiplicativity
  : \forall (a : Bin.Signed) (b : Bin.Signed),
      convert.from.bin.signed (a \mul b)
      = convert.from.bin.signed a \mul convert.from.bin.signed b.
Proof.
  intros a b.
  lemma negated : \negate Zero = Zero.
  {
    match (addition.identity (\negate Zero)) with | left_identity _ end.
    match (addition.inverse Zero) with | _ right_inverse end.
    leibniz (symm &left_identity) in |- *.
    ipso &right_inverse.
  }
  lemma positive
    : \forall (p : \Nat.Fast),
        convert.from.bin.signed (Bin.Signed.Positive p)
        = convert.from.nat0.fast (Nat0.Fast.Positive p).
  {
    intro p.
    leibniz (conversion.backward.specification (Bin.Signed.Positive &p)) in |- *.
    lemma vanishing
      : convert.from.nat0.fast (Bin.Signed.ramp (\negate (Bin.Signed.Positive &p))) = Zero.
    {
      ipso reinterpretation.reduction.zero.
    }
    leibniz
      -> &vanishing,
      -> &negated
      in |- *.
    match (addition.identity
      (convert.from.nat0.fast (Bin.Signed.ramp (Bin.Signed.Positive &p)))) with
    | _ i
    end.
    ipso &i.
  }
  lemma negative
    : \forall (p : \Nat.Fast),
        convert.from.bin.signed (Bin.Signed.Negative p)
        = \negate convert.from.nat0.fast (Nat0.Fast.Positive p).
  {
    intro p.
    leibniz (conversion.backward.specification (Bin.Signed.Negative &p)) in |- *.
    lemma vanishing : convert.from.nat0.fast (Bin.Signed.ramp (Bin.Signed.Negative &p)) = Zero.
    {
      ipso reinterpretation.reduction.zero.
    }
    leibniz &vanishing in |- *.
    match
      (addition.identity
        (\negate convert.from.nat0.fast (Bin.Signed.ramp (\negate (Bin.Signed.Negative &p)))))
      with | i _ end.
    ipso &i.
  }
  lemma zero : convert.from.bin.signed 0%b = Zero.
  {
    leibniz (conversion.backward.specification 0%b) in |- *.
    lemma vanishing : convert.from.nat0.fast (Bin.Signed.ramp 0%b) = Zero.
    {
      ipso reinterpretation.reduction.zero.
    }
    lemma vanished : convert.from.nat0.fast (Bin.Signed.ramp (\negate 0%b)) = Zero.
    {
      ipso reinterpretation.reduction.zero.
    }
    leibniz
      -> &vanishing,
      -> &vanished,
      -> &negated
      in |- *.
    match (addition.identity Zero) with | i _ end.
    ipso &i.
  }
  lemma product
    : \forall (p : \Nat.Fast) (q : \Nat.Fast),
        convert.from.nat0.fast (Nat0.Fast.Positive (p \mul q))
        = convert.from.nat0.fast (Nat0.Fast.Positive p)
          \mul convert.from.nat0.fast (Nat0.Fast.Positive q).
  {
    intros p q.
    ipso (multiplicativity (Nat0.Fast.Positive &p) (Nat0.Fast.Positive &q)).
  }
  match &a with | p | | p end.
  - match &b with | q | | q end.
    + let proof e
        : convert.from.bin.signed (Bin.Signed.Negative &p \mul Bin.Signed.Negative &q)
          = convert.from.nat0.fast (Nat0.Fast.Positive (&p \mul &q))
        := &positive (&p \mul &q).
      leibniz
        -> &e,
        -> (&negative &p),
        -> (&negative &q),
        -> (multiplication.left.negation
          (convert.from.nat0.fast (Nat0.Fast.Positive &p))
          (\negate convert.from.nat0.fast (Nat0.Fast.Positive &q))),
        -> (multiplication.right.negation
          (convert.from.nat0.fast (Nat0.Fast.Positive &p))
          (convert.from.nat0.fast (Nat0.Fast.Positive &q))),
        -> (involution
          (convert.from.nat0.fast (Nat0.Fast.Positive &p)
            \mul convert.from.nat0.fast (Nat0.Fast.Positive &q))),
        -> (&product &p &q)
        in |- *.
      quod idem est.
    + let proof e
        : convert.from.bin.signed (Bin.Signed.Negative &p \mul 0)%b = Zero
        := &zero.
      match (multiplication.annihilativity (\negate convert.from.nat0.fast (Nat0.Fast.Positive &p)))
        with | _ r end.
      leibniz
        -> &e,
        -> (&negative &p),
        -> &zero,
        -> &r
        in |- *.
      quod idem est.
    + let proof e
        : convert.from.bin.signed (Bin.Signed.Negative &p \mul Bin.Signed.Positive &q)
          = \negate convert.from.nat0.fast (Nat0.Fast.Positive (&p \mul &q))
        := &negative (&p \mul &q).
      leibniz
        -> &e,
        -> (&negative &p),
        -> (&positive &q),
        -> (multiplication.left.negation
          (convert.from.nat0.fast (Nat0.Fast.Positive &p))
          (convert.from.nat0.fast (Nat0.Fast.Positive &q))),
        -> (&product &p &q)
        in |- *.
      quod idem est.
  - let proof e
      : convert.from.bin.signed (0 \mul &b)%b = Zero
      := &zero.
    match (multiplication.annihilativity (convert.from.bin.signed &b)) with | l _ end.
    leibniz
      -> &e,
      -> &zero,
      -> &l
      in |- *.
    quod idem est.
  - match &b with | q | | q end.
    + let proof e
        : convert.from.bin.signed (Bin.Signed.Positive &p \mul Bin.Signed.Negative &q)
          = \negate convert.from.nat0.fast (Nat0.Fast.Positive (&p \mul &q))
        := &negative (&p \mul &q).
      leibniz
        -> &e,
        -> (&positive &p),
        -> (&negative &q),
        -> (multiplication.right.negation
          (convert.from.nat0.fast (Nat0.Fast.Positive &p))
          (convert.from.nat0.fast (Nat0.Fast.Positive &q))),
        -> (&product &p &q)
        in |- *.
      quod idem est.
    + let proof e
        : convert.from.bin.signed (Bin.Signed.Positive &p \mul 0)%b = Zero
        := &zero.
      match (multiplication.annihilativity (convert.from.nat0.fast (Nat0.Fast.Positive &p)))
        with | _ r end.
      leibniz
        -> &e,
        -> (&positive &p),
        -> &zero,
        -> &r
        in |- *.
      quod idem est.
    + let proof e
        : convert.from.bin.signed (Bin.Signed.Positive &p \mul Bin.Signed.Positive &q)
          = convert.from.nat0.fast (Nat0.Fast.Positive (&p \mul &q))
        := &positive (&p \mul &q).
      leibniz
        -> &e,
        -> (&positive &p),
        -> (&positive &q),
        -> (&product &p &q)
        in |- *.
      quod idem est.
Qed.

(* [conversion.retraction.nonnegative] and [conversion.retraction.negative]
 * together, their bounds read in [Bin.Signed]'s order.
 *)
(* Signed.Model.Law.wrapping.retraction *)
Theorem retraction
  : \forall (z : Bin.Signed),
      (Bin.Signed.Negative half <= z \Conjunction z <= convert.into.bin.signed Max)%b
      -> convert.into.bin.signed (convert.from.bin.signed z) = z.
Proof.
  intros z h.
  match &h with | low high end.
  match &z with | p | | p end.
  - lemma b : (Nat0.Fast.Positive p <= Nat0.Fast.Positive half)%nat0_fast.
    {
      match &low with | same | smaller end.
      + lemma facto : half = p.
        {
          let proof facto := congru (\fun (v : Bin.Signed) .
            match v with
            | Bin.Signed.Negative q => q
            | Bin.Signed.Zero       => &p
            | Bin.Signed.Positive q => q
            end), &same.
          ipso facto.
        }
        leibniz &facto in |- *.
        ipso ((refl (Nat0.Fast.Positive &p)) \disj _).
      + mutatis mutandis (Bin.Signed -> \Integer), (\Nat0.Fast -> \Nat0) in &smaller |- *.
        let proof reversed
          := modus aequans (Integer.Law.order.negation.strict.reversal _ _), &smaller.
        ipso (_ \disj
                (modus aequans
                  (Integer.Law.order.embedding.preservation
                    (Nat0.Positive (Nat.Fast.convert.into.nat &p))
                    (Nat0.Positive (Nat.Fast.convert.into.nat half))),
                  &reversed)).
    }
    ipso (conversion.retraction.negative &p &b).
  - lemma small : (0 < Nat0.Fast.Positive half)%nat0_fast.
    {
      unfold Nat0.Fast.LessThan in |- *.
      exists half.
      quod idem est.
    }
    ipso (conversion.retraction.nonnegative 0%nat0_fast &small).
  - lemma small : (Nat0.Fast.Positive p < Nat0.Fast.Positive half)%nat0_fast.
    {
      lemma lifted : (Bin.Signed.Positive p < Bin.Signed.Positive half)%b.
      {
        leibniz (symm maximum.specification) in |- *.
        mutatis mutandis (Bin.Signed -> \Integer), (\Nat.Fast -> \Nat) in &high |- *.
        ipso (modus aequans (Integer.Law.order.discreteness _ _), &high).
      }
      mutatis mutandis (Bin.Signed -> \Integer), (\Nat0.Fast -> \Nat0) in &lifted |- *.
      let proof facto := modus aequans
        (Integer.Law.order.embedding.preservation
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
(* Signed.Model.Law.wrapping.upper *)
Theorem upper
  : \forall (s : Bin.Signed),
      (convert.into.bin.signed Max < s \Conjunction s < Bin.Signed.Positive beyond)%b
      -> convert.into.bin.signed (convert.from.bin.signed s) = (s \sub Bin.Signed.Positive modulus).
Proof.
  intros s h.
  match &h with | above below end.
  lemma shifted
    : convert.from.bin.signed s = convert.from.bin.signed (s \sub Bin.Signed.Positive modulus).
  {
    lemma unfolded
      : (&s \sub Bin.Signed.Positive modulus) = (&s \add (\negate (Bin.Signed.Positive modulus))).
    {
      quod idem est.
    }
    leibniz &unfolded in |- *.
    leibniz
      -> (wrapping.additivity &s (\negate (Bin.Signed.Positive modulus))),
      -> (wrapping.negation (Bin.Signed.Positive modulus)),
      -> modulus.wrapping
      in |- *.
    lemma negated : \negate Zero = Zero.
    {
      match (addition.identity (\negate Zero)) with | left_identity _ end.
      match (addition.inverse Zero) with | _ right_inverse end.
      leibniz (symm &left_identity) in |- *.
      ipso &right_inverse.
    }
    leibniz &negated in |- *.
    match (addition.identity (convert.from.bin.signed &s)) with | _ right_identity end.
    ipso &right_identity.
  }
  (* [half \sub (half \add half)] regrouped. *)
  lemma folded
    : (Bin.Signed.Positive half \sub Bin.Signed.Positive modulus = Bin.Signed.Negative half).
  {
    leibniz modulus.specification in |- *.
    mutatis mutandis (Bin.Signed -> \Integer) in |- *.
    let h := Integer.Positive (Nat.Fast.convert.into.nat half) in |- *.
    leibniz?
      (Integer.Law.subtraction.specification &h (&h \add &h)),
      (Integer.Law.negation.additivity &h &h),
      (Integer.Law.addition.associativity &h (\negate &h) (\negate &h)),
      (Integer.Law.addition.right.inverse &h),
      (Integer.Law.addition.left.identity (\negate &h))
      in |- *.
    quod idem est.
  }
  lemma low : (Bin.Signed.Negative half <= s \sub Bin.Signed.Positive modulus)%b.
  {
    lemma least : (convert.into.bin.signed Max \add 1 <= s)%b.
    {
      mutatis mutandis (Bin.Signed -> \Integer), (\Nat.Fast -> \Nat) in &above |- *.
      ipso (modus aequans (Integer.Law.order.incrementation.specification _ _), &above).
    }
    leibniz maximum.specification in &least.
    match &least with | same | smaller end.
    + leibniz?
        &same,
        &folded
        in |- *.
      ipso ((refl (Bin.Signed.Negative half)) \disj _).
    + lemma lowered
        : (Bin.Signed.Positive half \sub Bin.Signed.Positive modulus
          < s \sub Bin.Signed.Positive modulus)%b.
      {
        mutatis mutandis (Bin.Signed -> \Integer) in &smaller |- *.
        ipso (Integer.Law.order.subtraction.left.monotonicity _ _ _ &smaller).
      }
      leibniz &folded in &lowered.
      disj _, &lowered.
  }
  (* [(modulus \add half) \sub modulus] is [half]. *)
  lemma restored
    : (Bin.Signed.Positive beyond \sub Bin.Signed.Positive modulus = Bin.Signed.Positive half).
  {
    leibniz
      -> beyond.specification,
      -> (Bin.Signed.Law.addition.commutativity (Bin.Signed.Positive modulus)
        (Bin.Signed.Positive half))
      in |- *.
    mutatis mutandis (Bin.Signed -> \Integer) in |- *.
    ipso (Integer.Law.subtraction.inversion.addition _ _).
  }
  lemma high : (s \sub Bin.Signed.Positive modulus <= convert.into.bin.signed Max)%b.
  {
    lemma lowered
      : (s \sub Bin.Signed.Positive modulus
        < Bin.Signed.Positive beyond \sub Bin.Signed.Positive modulus)%b.
    {
      mutatis mutandis (Bin.Signed -> \Integer) in &below |- *.
      ipso (Integer.Law.order.subtraction.left.monotonicity _ _ _ &below).
    }
    leibniz?
      &restored,
      maximum.specification
      in &lowered.
    mutatis mutandis (Bin.Signed -> \Integer), (\Nat.Fast -> \Nat) in &lowered |- *.
    ipso (modus aequans (Integer.Law.order.discreteness _ _), &lowered).
  }
  leibniz &shifted in |- *.
  ipso (wrapping.retraction (&s \sub Bin.Signed.Positive modulus) (&low \conj &high)).
Qed.

(* Signed.Model.Law.wrapping.lower *)
Theorem lower
  : \forall (s : Bin.Signed),
      (s < Bin.Signed.Negative half \Conjunction Bin.Signed.Negative beyond < s)%b
      -> convert.into.bin.signed (convert.from.bin.signed s) = (s \add Bin.Signed.Positive modulus).
Proof.
  intros s h.
  match &h with | below above end.
  lemma shifted
    : convert.from.bin.signed s = convert.from.bin.signed (s \add Bin.Signed.Positive modulus).
  {
    leibniz
      -> (wrapping.additivity &s (Bin.Signed.Positive modulus)),
      -> modulus.wrapping
      in |- *.
    match (addition.identity (convert.from.bin.signed &s)) with | _ right_identity end.
    ipso &right_identity.
  }
  (* [(\negate (modulus \add half)) \add modulus] regrouped. *)
  lemma folded
    : ((\negate (Bin.Signed.Positive beyond)) \add Bin.Signed.Positive modulus
      = Bin.Signed.Negative half).
  {
    leibniz beyond.specification in |- *.
    mutatis mutandis (Bin.Signed -> \Integer) in |- *.
    let m := Integer.Positive (Nat.Fast.convert.into.nat modulus) in |- *.
    let h := Integer.Positive (Nat.Fast.convert.into.nat half) in |- *.
    leibniz
      -> (Integer.Law.negation.additivity &m &h),
      -> (Integer.Law.addition.commutativity (\negate &m) (\negate &h)),
      -> (Integer.Law.addition.associativity (\negate &h) (\negate &m) &m),
      -> (Integer.Law.addition.left.inverse &m),
      -> (Integer.Law.addition.right.identity (\negate &h))
      in |- *.
    quod idem est.
  }
  lemma low : (Bin.Signed.Negative half <= s \add Bin.Signed.Positive modulus)%b.
  {
    lemma raised
      : (Bin.Signed.Positive modulus \add (\negate) (Bin.Signed.Positive beyond)
        < Bin.Signed.Positive modulus \add s)%b.
    {
      mutatis mutandis (Bin.Signed -> \Integer) in &above |- *.
      ipso (Integer.Law.addition.order.strict.monotonicity _ _ _ &above).
    }
    leibniz
      -> (Bin.Signed.Law.addition.commutativity (Bin.Signed.Positive modulus)
        (\negate (Bin.Signed.Positive beyond))),
      -> (Bin.Signed.Law.addition.commutativity (Bin.Signed.Positive modulus) &s),
      -> &folded
      in &raised.
    disj _, &raised.
  }
  (* [(\negate half) \add (half \add half)] regrouped. *)
  lemma unfolded
    : ((\negate (Bin.Signed.Positive half)) \add Bin.Signed.Positive modulus
      = Bin.Signed.Positive half).
  {
    match (Bin.Signed.Law.addition.inverse (Bin.Signed.Positive half)) with | cancel _ end.
    match (Bin.Signed.Law.addition.identity (Bin.Signed.Positive half)) with | vanishing _ end.
    leibniz?
      modulus.specification,
      (Bin.Signed.Law.addition.associativity (\negate (Bin.Signed.Positive half))
        (Bin.Signed.Positive half)
            (Bin.Signed.Positive half)),
      &cancel,
      &vanishing
      in |- *.
    quod idem est.
  }
  lemma high : (s \add Bin.Signed.Positive modulus <= convert.into.bin.signed Max)%b.
  {
    lemma raised
      : (Bin.Signed.Positive modulus \add s
        < Bin.Signed.Positive modulus \add (\negate) (Bin.Signed.Positive half))%b.
    {
      mutatis mutandis (Bin.Signed -> \Integer) in &below |- *.
      ipso (Integer.Law.addition.order.strict.monotonicity _ _ _ &below).
    }
    leibniz?
      (Bin.Signed.Law.addition.commutativity (Bin.Signed.Positive modulus) &s),
      (Bin.Signed.Law.addition.commutativity (Bin.Signed.Positive modulus)
        (\negate (Bin.Signed.Positive half))),
      &unfolded,
      maximum.specification
      in &raised.
    mutatis mutandis (Bin.Signed -> \Integer), (\Nat.Fast -> \Nat) in &raised |- *.
    ipso (modus aequans (Integer.Law.order.discreteness _ _), &raised).
  }
  leibniz &shifted in |- *.
  ipso (wrapping.retraction (&s \add Bin.Signed.Positive modulus) (&low \conj &high)).
Qed.

End wrapping. (* Signed.Model.Law.wrapping *)

Module division. (* Signed.Model.Law.division *)

Module dividend. (* Signed.Model.Law.division.dividend *)

(* Signed.Model.Law.division.dividend.reconstruction *)
Theorem reconstruction
  : \forall (x : T) (y : T) (q : T) (r : T),
      (x \div y) = Some q -> (x \modulo y) = Some r -> ((q \mul y) \add r) = x.
Proof.
  intros x y q r eq er.
  let proof s := conversion.section &y.
  match (convert.into.bin.signed &y) with | Negative d | Zero | Positive d end |- e.
  - let proof eq : divide &x &y = Some &q := &eq.
    unfold divide in &eq.
    leibniz &e in &eq.
    let proof quotient := Option.Law.some.injectivity &eq.
    let proof er
      : modulo &x &y = Some &r
      := &er.
    unfold modulo in &er.
    leibniz &e in &er.
    let proof remainder := Option.Law.some.injectivity &er.
    lemma whole
      : \forall (z : Bin.Signed) (m : \Nat.Fast),
          (((\negate (z \div m)) \mul (\negate) (Bin.Signed.Positive m)) \add (z \modulo m) = z).
    {
      intros z m.
      mutatis mutandis (Bin.Signed -> \Integer) in |- *.
      let a := Bin.Signed.convert.into.integer &z in |- *.
      let n := Nat.Fast.convert.into.nat &m in |- *.
      euclid (((\negate (&a \div &n)) \mul (\negate) (Integer.Positive &n)) \add (&a \modulo &n))
        = ((\negate ((&a \div &n) \mul (\negate) (Integer.Positive &n))) \add (&a \modulo &n))
            per Integer.Law.multiplication.left.negation
                  (&a \div &n) (\negate (Integer.Positive &n))
        = ((\negate ((\negate) ((&a \div &n) \mul Integer.Positive &n))) \add (&a \modulo &n))
            per Integer.Law.multiplication.right.negation (&a \div &n) (Integer.Positive &n)
        = (((&a \div &n) \mul Integer.Positive &n) \add (&a \modulo &n))
            per Integer.Law.negation.involution ((&a \div &n) \mul Integer.Positive &n)
        = &a
            per Integer.Law.division.dividend.reconstruction &a &n.
    }
    euclid (&q \mul &y) \add &r
      = (convert.from.bin.signed (\negate ((x : Bin.Signed) \div &d))
          \mul convert.from.bin.signed (Bin.Signed.Negative &d))
        \add convert.from.bin.signed ((x : Bin.Signed) \modulo &d)
          per &quotient, &s, &remainder
      = convert.from.bin.signed ((\negate ((x : Bin.Signed) \div &d)) \mul Bin.Signed.Negative &d)
        \add convert.from.bin.signed ((x : Bin.Signed) \modulo &d)
          per wrapping.multiplicativity (\negate ((x : Bin.Signed) \div &d))
            (Bin.Signed.Negative &d)
      = convert.from.bin.signed
          (((\negate ((x : Bin.Signed) \div &d)) \mul Bin.Signed.Negative &d)
            \add ((x : Bin.Signed) \modulo &d))
          per wrapping.additivity
                ((\negate ((x : Bin.Signed) \div &d)) \mul Bin.Signed.Negative &d)
                ((x : Bin.Signed) \modulo &d)
      = convert.from.bin.signed
          (((\negate ((x : Bin.Signed) \div &d)) \mul (\negate) (Bin.Signed.Positive &d))
            \add ((x : Bin.Signed) \modulo &d))
          per definitionem
      = convert.from.bin.signed (convert.into.bin.signed &x)
          per &whole (convert.into.bin.signed &x) &d
      = &x
          per conversion.section &x.
  - lemma nothing : (x \div y) = None.
    {
      lemma facto : divide &x &y = None.
      {
        unfold divide in |- *.
        leibniz &e in |- *.
        quod idem est.
      }
      ipso facto.
    }
    leibniz &nothing in &eq.
    ex &eq quodlibet.
  - let proof eq : divide &x &y = Some &q := &eq.
    unfold divide in &eq.
    leibniz &e in &eq.
    let proof quotient := Option.Law.some.injectivity &eq.
    let proof er
      : modulo &x &y = Some &r
      := &er.
    unfold modulo in &er.
    leibniz &e in &er.
    let proof remainder := Option.Law.some.injectivity &er.
    lemma whole
      : \forall (z : Bin.Signed) (m : \Nat.Fast),
          (((z \div m) \mul Bin.Signed.Positive m) \add (z \modulo m) = z).
    {
      intros z m.
      mutatis mutandis (Bin.Signed -> \Integer) in |- *.
      ipso (Integer.Law.division.dividend.reconstruction _ _).
    }
    euclid (&q \mul &y) \add &r
      = (convert.from.bin.signed ((x : Bin.Signed) \div &d)
        \mul convert.from.bin.signed (Bin.Signed.Positive &d))
        \add convert.from.bin.signed ((x : Bin.Signed) \modulo &d)
          per &quotient, &s, &remainder
      = convert.from.bin.signed (((x : Bin.Signed) \div &d) \mul Bin.Signed.Positive &d)
        \add convert.from.bin.signed ((x : Bin.Signed) \modulo &d)
          per wrapping.multiplicativity ((x : Bin.Signed) \div &d) (Bin.Signed.Positive &d)
      = convert.from.bin.signed
        ((((x : Bin.Signed) \div &d) \mul Bin.Signed.Positive &d)
          \add ((x : Bin.Signed) \modulo &d))
          per wrapping.additivity (((x : Bin.Signed) \div &d) \mul Bin.Signed.Positive &d)
            ((x : Bin.Signed) \modulo &d)
      = convert.from.bin.signed (convert.into.bin.signed &x)
          per &whole (convert.into.bin.signed &x) &d
      = &x
          per conversion.section &x.
Qed.

End dividend. (* Signed.Model.Law.division.dividend *)

End division. (* Signed.Model.Law.division *)

Module overflow. (* Signed.Model.Law.overflow *)

Module addition. (* Signed.Model.Law.overflow.addition *)

(* Clear flag: the sum is [convert.into.bin.signed (x \add y)], which is in
 * range. Sum in range: [x \add y] is [convert.from.bin.signed] of the
 * [Bin.Signed] sum, so its reading is that sum; a set flag would mean two
 * operands of one sign and a result of the other, which that equation rules
 * out.
 *)
(* Signed.Model.Law.overflow.addition.specification *)
Theorem specification
  : \forall (x : T) (y : T),
      (\pi_1 (add.with'.overflow x y)) = 0%bit
      \Biconditional (Bin.Signed.Negative half
        <= convert.into.bin.signed x \add convert.into.bin.signed y
          \Conjunction convert.into.bin.signed x \add convert.into.bin.signed y
            <= convert.into.bin.signed Max)%b.
Proof.
  intros x y.
  divide et impera.
  - intro f.
    leibniz (symm (conversion.addition &x &y &f)) in |- *.
    ipso (bound.range (&x \add &y)).
  - intro r.
    lemma same
      : convert.into.bin.signed (x \add y)
        = (convert.into.bin.signed x \add convert.into.bin.signed y).
    {
      leibniz (wrapping.summation &x &y) in |- *.
      ipso (wrapping.retraction (convert.into.bin.signed &x \add convert.into.bin.signed &y) &r).
    }
    match ((\pi_1 (add.with'.overflow &x &y))) with | Zero | One end |- f.
    + quod idem est.
    + leibniz (flag.addition.specification &x &y) in &f.
      let proof f
        : (\not ((bit.sign &x) \xor (bit.sign &y))) \and
          ((bit.sign (&x \add &y)) \xor (bit.sign &x))
          = 1%bit
        := &f.
      match (bit.sign &x) with | Zero | One end |- sx;
        match (bit.sign &y) with | Zero | One end |- sy;
        match (bit.sign (&x \add &y)) with | Zero | One end |- sxy.
      * ex &f quodlibet.
      * (* Two operands of sign 0 and a negative sum. *)
        let proof cx := sign.clear &x &sx.
        let proof cy := sign.clear &y &sy.
        let proof negative := sign.set (&x \add &y) &sxy.
        leibniz &same in &negative.
        mutatis mutandis (Bin.Signed -> \Integer) in &cx, &cy, &negative.
        let proof nonnegative := Integer.Law.addition.order.accumulation _ _ _ _ &cx &cy.
        ex (Integer.Law.order.strict.irreflexivity Integer.Zero
              (Closure.Reflexive.Law.left.absorption &nonnegative &negative))
          quodlibet.
      * ex &f quodlibet.
      * ex &f quodlibet.
      * ex &f quodlibet.
      * ex &f quodlibet.
      * (* Two negative operands and a sum of sign 0. *)
        let proof nx := sign.set &x &sx.
        let proof ny := sign.set &y &sy.
        let proof nonnegative := sign.clear (&x \add &y) &sxy.
        leibniz &same in &nonnegative.
        mutatis mutandis (Bin.Signed -> \Integer) in &nx, &ny, &nonnegative.
        let proof negative
          := Integer.Law.addition.order.mixed.monotonicity _ _ Integer.Zero Integer.Zero
            (Closure.Reflexive.Law.inclusion _ Integer.Zero &nx) &ny.
        ex (Integer.Law.order.strict.irreflexivity Integer.Zero
              (Closure.Reflexive.Law.left.absorption &nonnegative &negative))
          quodlibet.
      * ex &f quodlibet.
Qed.

(* A set flag puts the [Bin.Signed] sum out of range, and the sum of two
 * readings lies between twice the least and twice the greatest, so it is past
 * one end by less than the modulus and [wrapping.upper] or [wrapping.lower]
 * brings it back.
 *)
(* Signed.Model.Law.overflow.addition.wrapping *)
Theorem wrapping
  : \forall (x : T) (y : T),
      (\pi_1 (add.with'.overflow x y)) = 1%bit
      -> convert.into.bin.signed (x \add y)
        = (convert.into.bin.signed x
          \add convert.into.bin.signed y
          \sub Bin.Signed.Positive modulus)
        \Disjunction convert.into.bin.signed (x \add y)
          = (convert.into.bin.signed x
            \add convert.into.bin.signed y
            \add Bin.Signed.Positive modulus).
Proof.
  intros x y f.
  lemma outside
    : \neg ((Bin.Signed.Negative half <= convert.into.bin.signed x \add convert.into.bin.signed y
          \Conjunction convert.into.bin.signed x \add convert.into.bin.signed y
            <= convert.into.bin.signed Max)%b).
  {
    unfold (\neg _) in |- *.
    intro r.
    let proof c := modus aequans (overflow.addition.specification &x &y), &r.
    leibniz &f in &c.
    ex &c quodlibet.
  }
  match (bound.range &x) with | low_x high_x end.
  match (bound.range &y) with | low_y high_y end.
  lemma top
    : (convert.into.bin.signed x \add convert.into.bin.signed y
      <= convert.into.bin.signed Max \add convert.into.bin.signed Max)%b.
  {
    mutatis mutandis (Bin.Signed -> \Integer) in &high_x, &high_y |- *.
    ipso (Integer.Law.addition.order.accumulation _ _ _ _ &high_x &high_y).
  }
  lemma bottom
    : (Bin.Signed.Negative half \add Bin.Signed.Negative half
      <= convert.into.bin.signed x \add convert.into.bin.signed y)%b.
  {
    mutatis mutandis (Bin.Signed -> \Integer) in &low_x, &low_y |- *.
    ipso (Integer.Law.addition.order.accumulation _ _ _ _ &low_x &low_y).
  }
  leibniz (wrapping.summation &x &y) in |- *.
  (* [convert.into.bin.signed Max] is below [half], so twice it is below
   * [modulus], which is below [beyond].
   *)
  lemma max_below
    : (convert.into.bin.signed Max < convert.into.bin.signed Max \add 1)%b.
  {
    mutatis mutandis (Bin.Signed -> \Integer), (\Nat.Fast -> \Nat) in |- *.
    ipso (Integer.Law.order.incrementation.extensivity _).
  }
  leibniz maximum.specification in &max_below.
  lemma max_at_most : (convert.into.bin.signed Max <= Bin.Signed.Positive half)%b.
  {
    disj _, &max_below.
  }
  lemma modulus_below : (Bin.Signed.Positive modulus < Bin.Signed.Positive beyond)%b.
  {
    unfold Bin.Signed.LessThan in |- *.
    exists half.
    ipso beyond.specification.
  }
  lemma sum_below
    : (convert.into.bin.signed Max \add convert.into.bin.signed Max < Bin.Signed.Positive beyond)%b.
  {
    lemma doubled
      : (convert.into.bin.signed Max \add convert.into.bin.signed Max
        < Bin.Signed.Positive half \add Bin.Signed.Positive half)%b.
    {
      mutatis mutandis (Bin.Signed -> \Integer) in &max_at_most, &max_below |- *.
      ipso (Integer.Law.addition.order.mixed.monotonicity _ _ _ _ &max_at_most &max_below).
    }
    leibniz (symm modulus.specification) in &doubled.
    ipso (Bin.Signed.Law.order.strict.transitivity &doubled &modulus_below).
  }
  lemma sum_above
    : (Bin.Signed.Negative beyond < Bin.Signed.Negative half \add Bin.Signed.Negative half)%b.
  {
    let proof spec := modulus.specification.
    mutatis mutandis (Bin.Signed -> \Integer) in &spec, &modulus_below |- *.
    let proof reversed
      := modus aequans (Integer.Law.order.negation.strict.reversal _ _), &modulus_below.
    leibniz
      -> &spec,
      -> (Integer.Law.negation.additivity
        (Integer.Positive (Nat.Fast.convert.into.nat half))
        (Integer.Positive (Nat.Fast.convert.into.nat half)))
      in &reversed.
    ipso &reversed.
  }
  match
    (Ordered.trichotomy (convert.into.bin.signed Max)
      (convert.into.bin.signed &x \add convert.into.bin.signed &y))
    with | above | rest end.
  - let proof below := Closure.Reflexive.Law.left.absorption &top &sum_below.
    ipso
      ((wrapping.upper (convert.into.bin.signed &x \add convert.into.bin.signed &y)
        (&above \conj &below))
        \disj _).
  - match &rest with | same | under end.
    + lemma inside
        : (Bin.Signed.Negative half <= convert.into.bin.signed x \add convert.into.bin.signed y
          \Conjunction convert.into.bin.signed x \add convert.into.bin.signed y
            <= convert.into.bin.signed Max)%b.
      {
        leibniz (symm &same) in |- *.
        ipso (ordered \conj ((refl (convert.into.bin.signed Max)) \disj _)).
      }
      ex (&outside &inside) quodlibet.
    + match
        (Ordered.trichotomy (convert.into.bin.signed &x \add convert.into.bin.signed &y)
          (Bin.Signed.Negative half))
        with | beneath | remainder end.
      * let proof above := Closure.Reflexive.Law.right.absorption &sum_above &bottom.
        ipso
          (_ \disj
            (wrapping.lower (convert.into.bin.signed &x \add convert.into.bin.signed &y)
              (&beneath \conj &above))).
      * lemma inside
          : (Bin.Signed.Negative half <= convert.into.bin.signed x \add convert.into.bin.signed y
            \Conjunction convert.into.bin.signed x \add convert.into.bin.signed y
              <= convert.into.bin.signed Max)%b.
        {
          lemma low
            : (Bin.Signed.Negative half
              <= convert.into.bin.signed x \add convert.into.bin.signed y)%b.
          {
            match &remainder with | same | over end.
            - leibniz &same in |- *.
              ipso ((refl (Bin.Signed.Negative half)) \disj _).
            - disj _, &over.
          }
          ipso (&low \conj (_ \disj &under)).
        }
        ex (&outside &inside) quodlibet.
Qed.

(* Two clear flags make both sums exact, and [Bin.Signed]'s addition keeps the
 * order.
 *)
(* Signed.Model.Law.overflow.addition.monotonicity *)
Theorem monotonicity
  : \forall (x : T) (y : T) (z : T),
      (\pi_1 (add.with'.overflow x y)) = 0%bit
      -> (\pi_1 (add.with'.overflow x z)) = 0%bit
      -> y < z -> x \add y < x \add z.
Proof.
  intros x y z fy fz h.
  let proof g := modus aequans (order.strict.specification &y &z), &h.
  lemma s
    : (convert.into.bin.signed x \add convert.into.bin.signed y
      < convert.into.bin.signed x \add convert.into.bin.signed z)%b.
  {
    mutatis mutandis (Bin.Signed -> \Integer) in &g |- *.
    ipso (Integer.Law.addition.order.strict.monotonicity _ _ _ &g).
  }
  leibniz
    <- (conversion.addition &x &y &fy),
    <- (conversion.addition &x &z &fz)
    in &s.
  ipso (modus aequans (order.strict.specification (&x \add &y) (&x \add &z)), &s).
Qed.

End addition. (* Signed.Model.Law.overflow.addition *)

Module subtraction. (* Signed.Model.Law.overflow.subtraction *)

(* Difference in range: [x \sub y] is [convert.from.bin.signed] of the
 * [Bin.Signed] difference, so it is exact, and a set flag, which needs
 * operands of different signs and a result with the sign of [y], is ruled out
 * by the signs. Difference out of range: it is past one end by less than the
 * modulus, the result wraps to the other sign, and the operands' signs are
 * forced, which sets the flag.
 *)
(* Signed.Model.Law.overflow.subtraction.specification *)
Theorem specification
  : \forall (x : T) (y : T),
      (\pi_1 (sub.with'.overflow x y)) = 0%bit
      \Biconditional (Bin.Signed.Negative half
        <= convert.into.bin.signed x \sub convert.into.bin.signed y
          \Conjunction convert.into.bin.signed x \sub convert.into.bin.signed y
            <= convert.into.bin.signed Max)%b.
Proof.
  intros x y.
  match (bound.range &x) with | low_x high_x end.
  match (bound.range &y) with | low_y high_y end.
  lemma below_y : (\negate (convert.into.bin.signed y) <= Bin.Signed.Positive half)%b.
  {
    mutatis mutandis (Bin.Signed -> \Integer) in &low_y |- *.
    ipso (Integer.Law.order.negation.reversal _ _ &low_y).
  }
  lemma above_y
    : (\negate (convert.into.bin.signed Max)
      <= \negate (convert.into.bin.signed y))%b.
  {
    mutatis mutandis (Bin.Signed -> \Integer) in &high_y |- *.
    ipso (Integer.Law.order.negation.reversal _ _ &high_y).
  }
  (* The ends of the range against [half], [modulus] and [beyond], from
   * [convert.into.bin.signed Max < half], [modulus = half \add half] and
   * [beyond = modulus \add half].
   *)
  lemma max_below
    : (convert.into.bin.signed Max < convert.into.bin.signed Max \add 1)%b.
  {
    mutatis mutandis (Bin.Signed -> \Integer), (\Nat.Fast -> \Nat) in |- *.
    ipso (Integer.Law.order.incrementation.extensivity _).
  }
  leibniz maximum.specification in &max_below.
  lemma modulus_below : (Bin.Signed.Positive modulus < Bin.Signed.Positive beyond)%b.
  {
    unfold Bin.Signed.LessThan in |- *.
    exists half.
    ipso beyond.specification.
  }
  lemma negated_below : (Bin.Signed.Negative half < \negate (convert.into.bin.signed Max))%b.
  {
    mutatis mutandis (Bin.Signed -> \Integer) in &max_below |- *.
    ipso (modus aequans (Integer.Law.order.negation.strict.reversal _ _), &max_below).
  }
  lemma sum_below
    : (convert.into.bin.signed Max \add Bin.Signed.Positive half < Bin.Signed.Positive beyond)%b.
  {
    lemma raised
      : (Bin.Signed.Positive half \add convert.into.bin.signed Max
        < Bin.Signed.Positive half \add Bin.Signed.Positive half)%b.
    {
      mutatis mutandis (Bin.Signed -> \Integer) in &max_below |- *.
      ipso (Integer.Law.addition.order.strict.monotonicity _ _ _ &max_below).
    }
    leibniz?
      (Bin.Signed.Law.addition.commutativity (Bin.Signed.Positive half)
        (convert.into.bin.signed Max)),
      modulus.specification
      in &raised.
    ipso (Bin.Signed.Law.order.strict.transitivity &raised &modulus_below).
  }
  lemma sum_successor
    : ((convert.into.bin.signed Max \add Bin.Signed.Positive half) \add 1
      = Bin.Signed.Positive modulus)%b.
  {
    leibniz?
      (Bin.Signed.Law.addition.associativity (convert.into.bin.signed Max)
        (Bin.Signed.Positive half) 1%b),
      (Bin.Signed.Law.addition.commutativity (Bin.Signed.Positive half) 1%b),
      (Bin.Signed.Law.addition.associativity (convert.into.bin.signed Max) 1%b
        (Bin.Signed.Positive half)),
      maximum.specification,
      modulus.specification
      in |- *.
    quod idem est.
  }
  lemma halves_above
    : (\negate (Bin.Signed.Positive modulus)
      < Bin.Signed.Negative half \add (\negate) (convert.into.bin.signed Max))%b.
  {
    leibniz modulus.specification in |- *.
    mutatis mutandis (Bin.Signed -> \Integer) in &negated_below |- *.
    leibniz
      (Integer.Law.negation.additivity
        (Integer.Positive (Nat.Fast.convert.into.nat half))
        (Integer.Positive (Nat.Fast.convert.into.nat half)))
      in |- *.
    ipso (Integer.Law.addition.order.strict.monotonicity _ _ _ &negated_below).
  }
  lemma beyond_above
    : (Bin.Signed.Negative beyond
      < Bin.Signed.Negative half \add (\negate) (convert.into.bin.signed Max))%b.
  {
    lemma reversed
      : (\negate (Bin.Signed.Positive beyond)
        < \negate (Bin.Signed.Positive modulus))%b.
    {
      mutatis mutandis (Bin.Signed -> \Integer) in &modulus_below |- *.
      ipso (modus aequans (Integer.Law.order.negation.strict.reversal _ _), &modulus_below).
    }
    ipso (Bin.Signed.Law.order.strict.transitivity &reversed &halves_above).
  }
  divide et impera.
  - intro f.
    lemma top
      : (convert.into.bin.signed x \sub convert.into.bin.signed y
        <= convert.into.bin.signed Max \add Bin.Signed.Positive half)%b.
    {
      mutatis mutandis (Bin.Signed -> \Integer) in &high_x, &below_y |- *.
      ipso (Integer.Law.addition.order.accumulation _ _ _ _ &high_x &below_y).
    }
    lemma bottom
      : (Bin.Signed.Negative half \add (\negate) (convert.into.bin.signed Max)
        <= convert.into.bin.signed x \sub convert.into.bin.signed y)%b.
    {
      mutatis mutandis (Bin.Signed -> \Integer) in &low_x, &above_y |- *.
      ipso (Integer.Law.addition.order.accumulation _ _ _ _ &low_x &above_y).
    }
    match
      (Ordered.trichotomy (convert.into.bin.signed Max)
        (convert.into.bin.signed &x \sub convert.into.bin.signed &y))
      with | above | rest end.
    + (* Past the greatest: the result wraps below 0, [x] is nonnegative, [y]
       * negative.
       *)
      let proof below := Closure.Reflexive.Law.left.absorption &top &sum_below.
      lemma wrapped
        : convert.into.bin.signed (x \sub y)
          = (convert.into.bin.signed x
            \sub convert.into.bin.signed y
            \sub Bin.Signed.Positive modulus).
      {
        leibniz (wrapping.difference &x &y) in |- *.
        ipso
          (wrapping.upper (convert.into.bin.signed &x \sub convert.into.bin.signed &y)
            (&above \conj &below)).
      }
      lemma negative : (convert.into.bin.signed (x \sub y) < 0)%b.
      {
        lemma under
          : (convert.into.bin.signed x \sub convert.into.bin.signed y
            < (convert.into.bin.signed Max \add Bin.Signed.Positive half) \add 1)%b.
        {
          mutatis mutandis (Bin.Signed -> \Integer), (\Nat.Fast -> \Nat) in &top |- *.
          ipso (modus aequans (Integer.Law.order.discreteness _ _), &top).
        }
        leibniz &sum_successor in &under.
        leibniz &wrapped in |- *.
        mutatis mutandis (Bin.Signed -> \Integer) in &under |- *.
        let proof lowered
          := Integer.Law.order.subtraction.left.monotonicity
            (Integer.Positive (Nat.Fast.convert.into.nat modulus)) _ _ &under.
        leibniz
          (subtraction_vanishing (Integer.Positive (Nat.Fast.convert.into.nat modulus)))
          in &lowered.
        ipso &lowered.
      }
      match (bit.sign (&x \sub &y)) with | Zero | One end |- sr.
      * ex (Ordered.irreflexivity 0%b
              (Closure.Reflexive.Law.left.absorption
                (sign.clear (&x \sub &y) &sr) &negative))
          quodlibet.
      * match (bit.sign &x) with | Zero | One end |- sx.
        --
          match (bit.sign &y) with | Zero | One end |- sy.
          ++
            lemma small
              : (convert.into.bin.signed x \sub convert.into.bin.signed y
                <= convert.into.bin.signed Max)%b.
            {
              let proof clear := sign.clear &y &sy.
              mutatis mutandis (Bin.Signed -> \Integer) in &clear, &high_x |- *.
              lemma nonpositive
                : (\negate (Bin.Signed.convert.into.integer (convert.into.bin.signed y))
                  <= Integer.Zero)%z.
              {
                ipso (Integer.Law.order.negation.reversal _ _ &clear).
              }
              let proof sum := Integer.Law.addition.order.accumulation _ _ _ _ &high_x &nonpositive.
              leibniz
                (Integer.Law.addition.right.identity
                  (Bin.Signed.convert.into.integer (convert.into.bin.signed Max)))
                in &sum.
              ipso &sum.
            }
            ex (Ordered.irreflexivity (convert.into.bin.signed Max)
                  (Closure.Reflexive.Law.right.absorption &above &small))
              quodlibet.
          ++
            leibniz (flag.subtraction.specification &x &y) in &f.
            let proof f
              : ((bit.sign &x) \xor (bit.sign &y)) \and ((bit.sign (&x \sub &y)) \xor (bit.sign &x))
                = 0%bit
              := &f.
            leibniz
              -> &sx,
              -> &sy,
              -> &sr
              in &f.
            ex &f quodlibet.
        --
          lemma small
            : (convert.into.bin.signed x \sub convert.into.bin.signed y
              <= convert.into.bin.signed Max)%b.
          {
            let proof negative := sign.set &x &sx.
            let proof spec := maximum.specification.
            mutatis mutandis (Bin.Signed -> \Integer), (\Nat.Fast -> \Nat) in &below_y, &negative,
              &spec |- *.
            let proof shrunk
              := Integer.Law.addition.order.mixed.monotonicity _ _ _ _ &below_y &negative.
            leibniz?
              (Integer.Law.addition.commutativity
                (\negate (Bin.Signed.convert.into.integer (convert.into.bin.signed &y)))
                (Bin.Signed.convert.into.integer (convert.into.bin.signed &x))),
              (Integer.Law.addition.right.identity
                (Integer.Positive (Nat.Fast.convert.into.nat half))),
              &spec
              in &shrunk.
            ipso (modus aequans (Integer.Law.order.discreteness _ _), &shrunk).
          }
          ex (Ordered.irreflexivity (convert.into.bin.signed Max)
                (Closure.Reflexive.Law.right.absorption &above &small))
            quodlibet.
    + match &rest with | same | under end.
      * lemma inside
          : (Bin.Signed.Negative half <= convert.into.bin.signed x \sub convert.into.bin.signed y
            \Conjunction convert.into.bin.signed x \sub convert.into.bin.signed y
              <= convert.into.bin.signed Max)%b.
        {
          leibniz (symm &same) in |- *.
          ipso (ordered \conj ((refl (convert.into.bin.signed Max)) \disj _)).
        }
        ipso &inside.
      * match (Ordered.trichotomy (convert.into.bin.signed &x \sub convert.into.bin.signed &y)
                (Bin.Signed.Negative half))
          with | beneath | remainder end.
        --
          (* Below the least: the result wraps above 0, [x] is negative, [y]
           * nonnegative.
           *)
          let proof above := Closure.Reflexive.Law.right.absorption &beyond_above &bottom.
          lemma wrapped
            : convert.into.bin.signed (x \sub y)
              = (convert.into.bin.signed x
                \sub convert.into.bin.signed y
                \add Bin.Signed.Positive modulus).
          {
            leibniz (wrapping.difference &x &y) in |- *.
            ipso
              (wrapping.lower (convert.into.bin.signed &x \sub convert.into.bin.signed &y)
                (&beneath \conj &above)).
          }
          lemma nonnegative : (0 <= convert.into.bin.signed (x \sub y))%b.
          {
            let proof over := Closure.Reflexive.Law.right.absorption &halves_above &bottom.
            leibniz &wrapped in |- *.
            lemma raised
              : (Bin.Signed.Positive modulus \add (\negate) (Bin.Signed.Positive modulus)
                < Bin.Signed.Positive modulus
                  \add (convert.into.bin.signed x \sub convert.into.bin.signed y))%b.
            {
              mutatis mutandis (Bin.Signed -> \Integer) in &over |- *.
              ipso (Integer.Law.addition.order.strict.monotonicity _ _ _ &over).
            }
            match (Bin.Signed.Law.addition.inverse (Bin.Signed.Positive modulus)) with
            | _ cancel
            end.
            leibniz
              -> &cancel,
              -> (Bin.Signed.Law.addition.commutativity (Bin.Signed.Positive modulus)
                (convert.into.bin.signed &x \sub convert.into.bin.signed &y))
              in &raised.
            disj _, &raised.
          }
          match (bit.sign (&x \sub &y)) with | Zero | One end |- sr.
          ++
            match (bit.sign &x) with | Zero | One end |- sx.
            **
              lemma large
                : (\negate (convert.into.bin.signed Max)
                  <= convert.into.bin.signed x \sub convert.into.bin.signed y)%b.
              {
                let proof clear := sign.clear &x &sx.
                mutatis mutandis (Bin.Signed -> \Integer) in &clear, &above_y |- *.
                let proof grown := Integer.Law.addition.order.accumulation _ _ _ _ &clear &above_y.
                leibniz
                  (Integer.Law.addition.left.identity
                    ((\negate)
                      (Bin.Signed.convert.into.integer (convert.into.bin.signed Max))))
                  in &grown.
                ipso &grown.
              }
              ex (Ordered.irreflexivity (Bin.Signed.Negative half)
                    (Bin.Signed.Law.order.strict.transitivity &negated_below
                        (Closure.Reflexive.Law.left.absorption &large &beneath)))
                quodlibet.
            **
              match (bit.sign &y) with | Zero | One end |- sy.
              --- leibniz (flag.subtraction.specification &x &y) in &f.
                  let proof f
                    : ((bit.sign &x) \xor (bit.sign &y)) \and
                      ((bit.sign (&x \sub &y)) \xor (bit.sign &x))
                      = 0%bit
                    := &f.
                  leibniz
                    -> &sx,
                    -> &sy,
                    -> &sr
                    in &f.
                  ex &f quodlibet.
              --- lemma positive : (0 < \negate (convert.into.bin.signed y))%b.
                  {
                    let proof negative := sign.set &y &sy.
                    mutatis mutandis (Bin.Signed -> \Integer) in &negative |- *.
                    ipso
                      (modus aequans (Integer.Law.order.negation.strict.reversal _ _), &negative).
                  }
                  lemma grown
                    : (convert.into.bin.signed x \add 0
                      < convert.into.bin.signed x
                        \add (\negate) (convert.into.bin.signed y))%b.
                  {
                    mutatis mutandis (Bin.Signed -> \Integer) in &positive |- *.
                    ipso (Integer.Law.addition.order.strict.monotonicity _ _ _ &positive).
                  }
                  match (Bin.Signed.Law.addition.identity (convert.into.bin.signed &x))
                    with | _ vanishing end.
                  leibniz &vanishing in &grown.
                  lemma large
                    : (Bin.Signed.Negative half
                      < convert.into.bin.signed x \sub convert.into.bin.signed y)%b.
                  {
                    ipso (Closure.Reflexive.Law.left.absorption &low_x &grown).
                  }
                  ex (Ordered.irreflexivity (Bin.Signed.Negative half)
                        (Bin.Signed.Law.order.strict.transitivity &large &beneath))
                    quodlibet.
          ++
            ex (Ordered.irreflexivity 0%b
                (Closure.Reflexive.Law.left.absorption &nonnegative
                    (sign.set (&x \sub &y) &sr)))
              quodlibet.
        --
          lemma inside
          : (Bin.Signed.Negative half <= convert.into.bin.signed x \sub convert.into.bin.signed y
              \Conjunction convert.into.bin.signed x \sub convert.into.bin.signed y
                <= convert.into.bin.signed Max)%b.
          {
            lemma low
              : (Bin.Signed.Negative half
                <= convert.into.bin.signed x \sub convert.into.bin.signed y)%b.
            {
              match &remainder with | same | over end.
              ++
                leibniz &same in |- *.
                ipso ((refl (Bin.Signed.Negative half)) \disj _).
              ++ disj _, &over.
            }
            ipso (&low \conj (_ \disj &under)).
          }
          ipso &inside.
  - intro r.
    lemma same
      : convert.into.bin.signed (x \sub y)
        = (convert.into.bin.signed x \sub convert.into.bin.signed y).
    {
      leibniz (wrapping.difference &x &y) in |- *.
      ipso (wrapping.retraction (convert.into.bin.signed &x \sub convert.into.bin.signed &y) &r).
    }
    match ((\pi_1 (sub.with'.overflow &x &y))) with | Zero | One end |- f.
    + quod idem est.
    + leibniz (flag.subtraction.specification &x &y) in &f.
      let proof f
        : ((bit.sign &x) \xor (bit.sign &y)) \and ((bit.sign (&x \sub &y)) \xor (bit.sign &x))
          = 1%bit
        := &f.
      match (bit.sign &x) with | Zero | One end |- sx;
        match (bit.sign &y) with | Zero | One end |- sy;
        match (bit.sign (&x \sub &y)) with | Zero | One end |- sr.
      * ex &f quodlibet.
      * ex &f quodlibet.
      * ex &f quodlibet.
      * (* [x] nonnegative, [y] negative, a negative difference. *)
        let proof negative := sign.set (&x \sub &y) &sr.
        leibniz &same in &negative.
        lemma positive : (0 < \negate (convert.into.bin.signed y))%b.
        {
          let proof negative := sign.set &y &sy.
          mutatis mutandis (Bin.Signed -> \Integer) in &negative |- *.
          ipso (modus aequans (Integer.Law.order.negation.strict.reversal _ _), &negative).
        }
        lemma grown : (0 < convert.into.bin.signed x \sub convert.into.bin.signed y)%b.
        {
          let proof clear := sign.clear &x &sx.
          mutatis mutandis (Bin.Signed -> \Integer) in &clear, &positive |- *.
          ipso (Integer.Law.addition.order.mixed.monotonicity _ _ _ _ &clear &positive).
        }
        ex (Ordered.irreflexivity 0%b (Bin.Signed.Law.order.strict.transitivity &grown &negative))
          quodlibet.
      * (* [x] negative, [y] nonnegative, a nonnegative difference. *)
        let proof nonnegative := sign.clear (&x \sub &y) &sr.
        leibniz &same in &nonnegative.
        lemma negative : (convert.into.bin.signed x \sub convert.into.bin.signed y < 0)%b.
        {
          let proof clear := sign.clear &y &sy.
          let proof below := sign.set &x &sx.
          mutatis mutandis (Bin.Signed -> \Integer) in &clear, &below |- *.
          lemma nonpositive
            : (\negate (Bin.Signed.convert.into.integer (convert.into.bin.signed y))
              <= Integer.Zero)%z.
          {
            ipso (Integer.Law.order.negation.reversal _ _ &clear).
          }
          let proof shrunk
            := Integer.Law.addition.order.mixed.monotonicity _ _ _ _ &nonpositive &below.
          leibniz
            (Integer.Law.addition.commutativity
              (\negate (Bin.Signed.convert.into.integer (convert.into.bin.signed &y)))
              (Bin.Signed.convert.into.integer (convert.into.bin.signed &x)))
            in &shrunk.
          ipso &shrunk.
        }
        ex (Ordered.irreflexivity 0%b
              (Closure.Reflexive.Law.left.absorption &nonnegative &negative))
          quodlibet.
      * ex &f quodlibet.
      * ex &f quodlibet.
      * ex &f quodlibet.
Qed.

(* A clear flag puts the difference in range, where it is exact. *)
(* Signed.Model.Law.overflow.subtraction.exactness *)
Theorem exactness
  : \forall (x : T) (y : T),
      (\pi_1 (sub.with'.overflow x y)) = 0%bit
      -> convert.into.bin.signed (x \sub y)
        = (convert.into.bin.signed x \sub convert.into.bin.signed y).
Proof.
  intros x y f.
  leibniz (wrapping.difference &x &y) in |- *.
  let proof facto
    := wrapping.retraction (convert.into.bin.signed &x \sub convert.into.bin.signed &y)
      (modus aequans (overflow.subtraction.specification &x &y), &f).
  ipso facto.
Qed.

Module left. (* Signed.Model.Law.overflow.subtraction.left *)

(* Signed.Model.Law.overflow.subtraction.left.monotonicity *)
Theorem monotonicity
  : \forall (x : T) (y : T) (z : T),
      (\pi_1 (sub.with'.overflow y x)) = 0%bit
      -> (\pi_1 (sub.with'.overflow z x)) = 0%bit
      -> y < z -> y \sub x < z \sub x.
Proof.
  intros x y z fy fz h.
  let proof g := modus aequans (order.strict.specification &y &z), &h.
  lemma s
    : (convert.into.bin.signed y \sub convert.into.bin.signed x
      < convert.into.bin.signed z \sub convert.into.bin.signed x)%b.
  {
    mutatis mutandis (Bin.Signed -> \Integer) in &g |- *.
    ipso (Integer.Law.order.subtraction.left.monotonicity _ _ _ &g).
  }
  leibniz
    <- (overflow.subtraction.exactness &y &x &fy),
    <- (overflow.subtraction.exactness &z &x &fz)
    in &s.
  ipso (modus aequans (order.strict.specification (&y \sub &x) (&z \sub &x)), &s).
Qed.

End left. (* Signed.Model.Law.overflow.subtraction.left *)

Module right. (* Signed.Model.Law.overflow.subtraction.right *)

(* Signed.Model.Law.overflow.subtraction.right.antitonicity *)
Theorem antitonicity
  : \forall (x : T) (y : T) (z : T),
      (\pi_1 (sub.with'.overflow x z)) = 0%bit
      -> (\pi_1 (sub.with'.overflow x y)) = 0%bit
      -> y < z -> x \sub z < x \sub y.
Proof.
  intros x y z fz fy h.
  let proof g := modus aequans (order.strict.specification &y &z), &h.
  lemma s
    : (convert.into.bin.signed x \sub convert.into.bin.signed z
      < convert.into.bin.signed x \sub convert.into.bin.signed y)%b.
  {
    mutatis mutandis (Bin.Signed -> \Integer) in &g |- *.
    ipso (Integer.Law.order.subtraction.right.antitonicity _ _ _ &g).
  }
  leibniz
    <- (overflow.subtraction.exactness &x &z &fz),
    <- (overflow.subtraction.exactness &x &y &fy)
    in &s.
  ipso (modus aequans (order.strict.specification (&x \sub &z) (&x \sub &y)), &s).
Qed.

End right. (* Signed.Model.Law.overflow.subtraction.right *)

End subtraction. (* Signed.Model.Law.overflow.subtraction *)

Module multiplication. (* Signed.Model.Law.overflow.multiplication *)

(* The flag reads [<=>] of the product against both ends of the
 * range: below the least or above the greatest sets it, anything between
 * clears it.
 *)
(* Signed.Model.Law.overflow.multiplication.specification *)
Theorem specification
  : \forall (x : T) (y : T),
      (\pi_1 (mul.with'.overflow x y)) = 0%bit
      \Biconditional (Bin.Signed.Negative half
        <= convert.into.bin.signed x \mul convert.into.bin.signed y
          \Conjunction convert.into.bin.signed x \mul convert.into.bin.signed y
            <= convert.into.bin.signed Max)%b.
Proof.
  intros x y.
  leibniz
    -> (flag.multiplication.specification &x &y),
    -> minimum.specification
    in |- *.
  let proof low
    := Ordered.Law.comparison.specification
      (convert.into.bin.signed &x \mul convert.into.bin.signed &y) (Bin.Signed.Negative half).
  match &low with | below equal end.
  let proof above
    := Ordered.Law.comparison.strict.transposition.specification
      (convert.into.bin.signed &x \mul convert.into.bin.signed &y) (Bin.Signed.Negative half).
  let proof high
    := Ordered.Law.comparison.specification
      (convert.into.bin.signed &x \mul convert.into.bin.signed &y) (convert.into.bin.signed Max).
  match &high with | under top end.
  let proof past
    := Ordered.Law.comparison.strict.transposition.specification
      (convert.into.bin.signed &x \mul convert.into.bin.signed &y) (convert.into.bin.signed Max).
  match
    ((convert.into.bin.signed &x \mul convert.into.bin.signed &y) <=> (Bin.Signed.Negative half))
    with | Less | Equal | Greater end |- c.
  - divide et impera.
    + quod est absurdum.
    + intro r.
      match &r with | l _ end.
      let proof s := modus aequans &below, (refl Comparison.Less).
      ex (Ordered.irreflexivity (Bin.Signed.Negative half)
            (Closure.Reflexive.Law.left.absorption &l &s))
        quodlibet.
  - divide et impera.
    + intro e.
      let proof q := modus aequans &equal, (refl Comparison.Equal).
      leibniz &q in |- *.
      ipso (((refl (Bin.Signed.Negative half)) \disj _) \conj ordered).
    + intro r.
      quod idem est.
  - let proof g := modus aequans &above, (refl Comparison.Greater).
    match
      ((convert.into.bin.signed &x \mul convert.into.bin.signed &y)
        <=> (convert.into.bin.signed Max))
      with | Less | Equal | Greater end |- d.
    + divide et impera.
      * intro e.
        ipso ((_ \disj &g) \conj (_ \disj (modus aequans &under, (refl Comparison.Less)))).
      * intro r.
        quod idem est.
    + divide et impera.
      * intro e.
        ipso ((_ \disj &g) \conj ((modus aequans &top, (refl Comparison.Equal)) \disj _)).
      * intro r.
        quod idem est.
    + divide et impera.
      * quod est absurdum.
      * intro r.
        match &r with | _ h end.
        let proof m := modus aequans &past, (refl Comparison.Greater).
        ex (Ordered.irreflexivity (convert.into.bin.signed Max)
              (Closure.Reflexive.Law.right.absorption &m &h))
          quodlibet.
Qed.

(* A clear flag puts the product in range, where [convert.from.bin.signed]
 * keeps it.
 *)
(* Signed.Model.Law.overflow.multiplication.exactness *)
Theorem exactness
  : \forall (x : T) (y : T),
      (\pi_1 (mul.with'.overflow x y)) = 0%bit
      -> convert.into.bin.signed (x \mul y)
        = (convert.into.bin.signed x \mul convert.into.bin.signed y).
Proof.
  intros x y f.
  let proof r := modus aequans (overflow.multiplication.specification &x &y), &f.
  lemma lifted
    : &x \mul &y
      = convert.from.bin.signed (convert.into.bin.signed &x \mul convert.into.bin.signed &y).
  {
    leibniz
      -> (wrapping.multiplicativity (convert.into.bin.signed &x) (convert.into.bin.signed &y)),
      -> (conversion.section &x),
      -> (conversion.section &y)
      in |- *.
    quod idem est.
  }
  leibniz &lifted in |- *.
  ipso (wrapping.retraction (convert.into.bin.signed &x \mul convert.into.bin.signed &y) &r).
Qed.

(* Two clear flags make both products exact, and a positive factor keeps
 * [Bin.Signed]'s order.
 *)
(* Signed.Model.Law.overflow.multiplication.monotonicity *)
Theorem monotonicity
  : \forall (x : T) (y : T) (z : T),
      (\pi_1 (mul.with'.overflow x y)) = 0%bit
      -> (\pi_1 (mul.with'.overflow x z)) = 0%bit
      -> (0 < convert.into.bin.signed x)%b -> y < z -> x \mul y < x \mul z.
Proof.
  intros x y z fy fz hx h.
  let proof g := modus aequans (order.strict.specification &y &z), &h.
  lemma s
    : (convert.into.bin.signed x \mul convert.into.bin.signed y
      < convert.into.bin.signed x \mul convert.into.bin.signed z)%b.
  {
    mutatis mutandis (Bin.Signed -> \Integer) in &hx, &g |- *.
    ipso (Integer.Law.multiplication.left.order.strict.monotonicity _ _ _ &hx &g).
  }
  leibniz
    <- (overflow.multiplication.exactness &x &y &fy),
    <- (overflow.multiplication.exactness &x &z &fz)
    in &s.
  ipso (modus aequans (order.strict.specification (&x \mul &y) (&x \mul &z)), &s).
Qed.

End multiplication. (* Signed.Model.Law.overflow.multiplication *)

End overflow. (* Signed.Model.Law.overflow *)

Module negation. (* Signed.Model.Law.negation *)

(* [(\negate x) \add (\negate y)] undoes [x \add y], so it is the
 * inverse of [x \add y].
 *)
(* Signed.Model.Law.negation.additivity *)
Theorem additivity
  : \forall (x : T) (y : T), (\negate (x \add y)) = (\negate x) \add (\negate y).
Proof.
  intros x y.
  lemma undone : (x \add y) \add ((\negate x) \add (\negate y)) = Zero.
  {
    leibniz?
      (addition.commutativity (\negate &x) (\negate &y)),
      (addition.associativity &x &y ((\negate &y) \add (\negate &x))),
      (addition.associativity &y (\negate &y) (\negate &x))
      in |- *.
    match (addition.inverse &y) with | _ right_y end.
    match (addition.identity (\negate &x)) with | left_x _ end.
    match (addition.inverse &x) with | _ right_x end.
    leibniz
      -> &right_y,
      -> &left_x,
      -> &right_x
      in |- *.
    quod idem est.
  }
  match (addition.identity (\negate (&x \add &y))) with | _ plus_zero end.
  leibniz
    <- &plus_zero,
    <- &undone
    in |- *.
  leibniz
    (symm
      (addition.associativity (\negate (&x \add &y)) (&x \add &y) ((\negate &x) \add (\negate &y))))
    in |- *.
  match (addition.inverse (&x \add &y)) with | left_inverse _ end.
  match (addition.identity ((\negate &x) \add (\negate &y))) with | left_identity _ end.
  leibniz
    -> &left_inverse,
    -> &left_identity
    in |- *.
  quod idem est.
Qed.

(* The least value has no positive counterpart, so its negation wraps to it. *)
(* Signed.Model.Law.negation.minimum *)
Theorem minimum : \negate Min = Min.
Proof.
  ipso minimum.negation.
Qed.

(* Away from [Min], the reading lies above the least, so its negation is in
 * range.
 *)
(* Signed.Model.Law.negation.exactness *)
Theorem exactness
  : \forall (x : T),
      \neg (x = Min)
      -> convert.into.bin.signed (\negate x) = \negate (convert.into.bin.signed x).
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
  lemma lifted : \negate x = convert.from.bin.signed (\negate (convert.into.bin.signed x)).
  {
    leibniz
      -> (wrapping.negation (convert.into.bin.signed &x)),
      -> (conversion.section &x)
      in |- *.
    quod idem est.
  }
  leibniz &lifted in |- *.
  lemma negated_low : (Bin.Signed.Negative half <= \negate (convert.into.bin.signed x))%b.
  {
    lemma max_below
      : (convert.into.bin.signed Max < convert.into.bin.signed Max \add 1)%b.
    {
      mutatis mutandis (Bin.Signed -> \Integer), (\Nat.Fast -> \Nat) in |- *.
      ipso (Integer.Law.order.incrementation.extensivity _).
    }
    leibniz maximum.specification in &max_below.
    lemma negated_below : (Bin.Signed.Negative half < \negate (convert.into.bin.signed Max))%b.
    {
      mutatis mutandis (Bin.Signed -> \Integer) in &max_below |- *.
      ipso (modus aequans (Integer.Law.order.negation.strict.reversal _ _), &max_below).
    }
    lemma reversed
      : (\negate (convert.into.bin.signed Max)
        <= \negate (convert.into.bin.signed x))%b.
    {
      mutatis mutandis (Bin.Signed -> \Integer) in &high |- *.
      ipso (Integer.Law.order.negation.reversal _ _ &high).
    }
    ipso (_ \disj (Closure.Reflexive.Law.right.absorption &negated_below &reversed)).
  }
  lemma negated_high : (\negate (convert.into.bin.signed x) <= convert.into.bin.signed Max)%b.
  {
    lemma reversed : (\negate (convert.into.bin.signed x) < Bin.Signed.Positive half)%b.
    {
      mutatis mutandis (Bin.Signed -> \Integer) in &above |- *.
      ipso (modus aequans (Integer.Law.order.negation.strict.reversal _ _), &above).
    }
    leibniz (symm maximum.specification) in &reversed.
    mutatis mutandis (Bin.Signed -> \Integer), (\Nat.Fast -> \Nat) in &reversed |- *.
    ipso (modus aequans (Integer.Law.order.discreteness _ _), &reversed).
  }
  ipso
    (wrapping.retraction (\negate (convert.into.bin.signed &x)) (&negated_low \conj &negated_high)).
Qed.

(* Signed.Model.Law.negation.reversal *)
Theorem reversal
  : \forall (x : T) (y : T),
      \neg (x = Min) -> \neg (y = Min)
      -> (x < y \Biconditional \negate y < \negate x).
Proof.
  intros x y hx hy.
  divide et impera.
  - intro h.
    let proof g := modus aequans (order.strict.specification &x &y), &h.
    lemma r
      : (\negate (convert.into.bin.signed y)
        < \negate (convert.into.bin.signed x))%b.
    {
      mutatis mutandis (Bin.Signed -> \Integer) in &g |- *.
      ipso (modus aequans (Integer.Law.order.negation.strict.reversal _ _), &g).
    }
    leibniz
      <- (negation.exactness &x &hx),
      <- (negation.exactness &y &hy)
      in &r.
    ipso (modus aequans (order.strict.specification (\negate &y) (\negate &x)), &r).
  - intro h.
    let proof g := modus aequans (order.strict.specification (\negate &y) (\negate &x)), &h.
    leibniz
      -> (negation.exactness &x &hx),
      -> (negation.exactness &y &hy)
      in &g.
    lemma back : (convert.into.bin.signed x < convert.into.bin.signed y)%b.
    {
      mutatis mutandis (Bin.Signed -> \Integer) in &g |- *.
      let proof facto := modus aequans
        (Integer.Law.order.negation.strict.reversal
          (Bin.Signed.convert.into.integer (convert.into.bin.signed &x))
          (Bin.Signed.convert.into.integer (convert.into.bin.signed &y))),
        &g.
      ipso facto.
    }
    ipso (modus aequans (order.strict.specification &x &y), &back).
Qed.

End negation. (* Signed.Model.Law.negation *)

Module incrementation. (* Signed.Model.Law.incrementation *)

(* Away from [Max], the reading is below the greatest, so one more is in
 * range.
 *)
(* Signed.Model.Law.incrementation.exactness *)
Theorem exactness
  : \forall (x : T),
      \neg (x = Max)
      -> convert.into.bin.signed (x \add One) = (convert.into.bin.signed x \add 1)%b.
Proof.
  intros x h.
  match (bound.range &x) with | low high end.
  lemma below : (convert.into.bin.signed x < convert.into.bin.signed Max)%b.
  {
    match &high with | same | smaller end.
    - ex (&h (injectivity &same)) quodlibet.
    - ipso &smaller.
  }
  lemma summed : x \add One = convert.from.bin.signed (convert.into.bin.signed x \add 1)%b.
  {
    leibniz
      -> (wrapping.summation &x One),
      -> one.specification
      in |- *.
    quod idem est.
  }
  leibniz &summed in |- *.
  lemma raised_low : (Bin.Signed.Negative half <= convert.into.bin.signed x \add 1)%b.
  {
    lemma raised : (convert.into.bin.signed x < convert.into.bin.signed x \add 1)%b.
    {
      mutatis mutandis (Bin.Signed -> \Integer), (\Nat.Fast -> \Nat) in |- *.
      ipso (Integer.Law.order.incrementation.extensivity _).
    }
    ipso (_ \disj (Closure.Reflexive.Law.left.absorption &low &raised)).
  }
  lemma raised_high : (convert.into.bin.signed x \add 1 <= convert.into.bin.signed Max)%b.
  {
    mutatis mutandis (Bin.Signed -> \Integer), (\Nat.Fast -> \Nat) in &below |- *.
    ipso (modus aequans (Integer.Law.order.incrementation.specification _ _), &below).
  }
  ipso (wrapping.retraction (convert.into.bin.signed &x \add 1)%b (&raised_low \conj &raised_high)).
Qed.

(* Signed.Model.Law.incrementation.extensivity *)
Theorem extensivity : \forall (x : T), \neg (x = Max) -> x < x \add One.
Proof.
  intros x h.
  lemma g : (convert.into.bin.signed x < convert.into.bin.signed x \add 1)%b.
  {
    mutatis mutandis (Bin.Signed -> \Integer), (\Nat.Fast -> \Nat) in |- *.
    ipso (Integer.Law.order.incrementation.extensivity _).
  }
  leibniz (symm (incrementation.exactness &x &h)) in &g.
  ipso (modus aequans (order.strict.specification &x (&x \add One)), &g).
Qed.

(* [x < y] keeps [x] below [Max], so [x \add 1] is exact and at most [y]. *)
(* Signed.Model.Law.incrementation.specification *)
Theorem specification
  : \forall (x : T) (y : T), x < y -> x \add One <= y.
Proof.
  intros x y h.
  let proof g := modus aequans (order.strict.specification &x &y), &h.
  lemma below : \neg (x = Max).
  {
    unfold (\neg _) in |- *.
    intro e.
    leibniz &e in &g.
    match (bound.range &y) with | _ high end.
    ex (Ordered.irreflexivity (convert.into.bin.signed Max)
          (Closure.Reflexive.Law.right.absorption &g &high))
      quodlibet.
  }
  lemma step : (convert.into.bin.signed x \add 1 <= convert.into.bin.signed y)%b.
  {
    mutatis mutandis (Bin.Signed -> \Integer), (\Nat.Fast -> \Nat) in &g |- *.
    ipso (modus aequans (Integer.Law.order.incrementation.specification _ _), &g).
  }
  match &step with | same | smaller end.
  - lemma e : convert.into.bin.signed (x \add One) = convert.into.bin.signed y.
    {
      leibniz (incrementation.exactness &x &below) in |- *.
      ipso &same.
    }
    ipso (modus aequans (order.specification (&x \add One) &y), ((injectivity &e) \disj _)).
  - leibniz (symm (incrementation.exactness &x &below)) in &smaller.
    let proof facto := modus aequans (order.specification (&x \add One) &y),
      (_ \disj (modus aequans (order.strict.specification (&x \add One) &y), &smaller)).
    ipso facto.
Qed.

(* Signed.Model.Law.incrementation.sufficiency *)
Theorem sufficiency
  : \forall (x : T) (y : T),
      \neg (x = Max) -> x \add One <= y -> x < y.
Proof.
  intros x y h k.
  let proof first := incrementation.extensivity &x &h.
  match (modus aequans (order.specification (&x \add One) &y), &k) with | e | smaller end.
  - leibniz (symm &e) in |- *.
    ipso &first.
  - let proof g := modus aequans (order.strict.specification &x (&x \add One)), &first.
    let proof l := modus aequans (order.strict.specification (&x \add One) &y), &smaller.
    let proof facto := modus aequans (order.strict.specification &x &y),
      (Bin.Signed.Law.order.strict.transitivity &g &l).
    ipso facto.
Qed.

End incrementation. (* Signed.Model.Law.incrementation *)

Module decrementation. (* Signed.Model.Law.decrementation *)

(* Away from [Min], the reading is above the least, so one less is in range. *)
(* Signed.Model.Law.decrementation.exactness *)
Theorem exactness
  : \forall (x : T),
      \neg (x = Min)
      -> convert.into.bin.signed (x \sub One) = (convert.into.bin.signed x \sub 1)%b.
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
  lemma differenced : x \sub One = convert.from.bin.signed (convert.into.bin.signed x \sub 1)%b.
  {
    leibniz
      -> (wrapping.difference &x One),
      -> one.specification
      in |- *.
    quod idem est.
  }
  leibniz &differenced in |- *.
  lemma lowered_low : (Bin.Signed.Negative half <= convert.into.bin.signed x \sub 1)%b.
  {
    lemma least : (Bin.Signed.Negative half \add 1 <= convert.into.bin.signed x)%b.
    {
      mutatis mutandis (Bin.Signed -> \Integer), (\Nat.Fast -> \Nat) in &above |- *.
      ipso (modus aequans (Integer.Law.order.incrementation.specification _ _), &above).
    }
    lemma restored : (Bin.Signed.Negative half \add 1 \sub 1 = Bin.Signed.Negative half)%b.
    {
      mutatis mutandis (Bin.Signed -> \Integer), (\Nat.Fast -> \Nat) in |- *.
      ipso (Integer.Law.subtraction.inversion.addition _ _).
    }
    match &least with | same | smaller end.
    - leibniz?
        &same,
        &restored
        in |- *.
      ipso ((refl (Bin.Signed.Negative half)) \disj _).
    - lemma lowered
        : (Bin.Signed.Negative half \add 1 \sub 1 < convert.into.bin.signed x \sub 1)%b.
      {
        mutatis mutandis (Bin.Signed -> \Integer), (\Nat.Fast -> \Nat) in &smaller |- *.
        ipso (Integer.Law.order.subtraction.left.monotonicity _ _ _ &smaller).
      }
      leibniz &restored in &lowered.
      disj _, &lowered.
  }
  lemma lowered_high : (convert.into.bin.signed x \sub 1 <= convert.into.bin.signed Max)%b.
  {
    lemma lowered : (convert.into.bin.signed x \sub 1 < convert.into.bin.signed x)%b.
    {
      mutatis mutandis (Bin.Signed -> \Integer), (\Nat.Fast -> \Nat) in |- *.
      ipso (Integer.Law.order.decrementation.extensivity _).
    }
    ipso (_ \disj (Closure.Reflexive.Law.right.absorption &lowered &high)).
  }
  ipso
    (wrapping.retraction (convert.into.bin.signed &x \sub 1)%b (&lowered_low \conj &lowered_high)).
Qed.

(* Signed.Model.Law.decrementation.extensivity *)
Theorem extensivity : \forall (x : T), \neg (x = Min) -> x \sub One < x.
Proof.
  intros x h.
  lemma g : (convert.into.bin.signed x \sub 1 < convert.into.bin.signed x)%b.
  {
    mutatis mutandis (Bin.Signed -> \Integer), (\Nat.Fast -> \Nat) in |- *.
    ipso (Integer.Law.order.decrementation.extensivity _).
  }
  leibniz (symm (decrementation.exactness &x &h)) in &g.
  ipso (modus aequans (order.strict.specification (&x \sub One) &x), &g).
Qed.

End decrementation. (* Signed.Model.Law.decrementation *)

End Law2. (* Signed.Model.Law *)
Import Law2.

Module Law := Law1 <+ Law2. (* Signed.Model.Law *)

End Model. (* Signed.Model *)
