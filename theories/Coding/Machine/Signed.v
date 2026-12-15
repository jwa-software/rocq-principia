(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Ring.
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
From Principia Require Import Types.Typeclass.Into.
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
  let w := &z \into \Integer in |- *.
  lemma two : (Nat.append.bit false Nat.One \into \Integer) = (1 \add 1)%z.
  {
    quod idem est.
  }
  leibniz
    (symm (Integer.Law.conversion.from.nat.computation (Nat.append.bit false Nat.One)))
    in |- *.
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
  let w := &u \into \Nat0 in |- *.
  match (Nat0.Law.division.specification &w (Nat.append.bit false Nat.One)) with
  | sum _ end.
  lemma twice
    : \forall (n : \Nat0), (n \mul (Nat.append.bit false Nat.One \into \Nat0) = n \add n).
  {
    intro n.
    ipso (Nat0.Law.multiplication.right.doubling &n).
  }
  leibniz
    (symm (Nat0.Law.conversion.from.nat.computation (Nat.append.bit false Nat.One)))
    in &sum.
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
        \add (0%bit \into \Nat0.Fast) \mul (d \into \Nat0.Fast))%nat0_fast ->
      (u < (d \into \Nat0.Fast))%nat0_fast ->
      ((d \into \Nat0.Fast) <= v)%nat0_fast ->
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
    : (Nat0.halve (&u \into \Nat0) <= (&u \into \Nat0))%n0
    := Nat0.Law.division.quotient.boundedness
        (&u \into \Nat0) (Nat.append.bit false Nat.One).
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
        \add (1%bit \into \Nat0.Fast) \mul (d \into \Nat0.Fast))%nat0_fast ->
      (v < (d \into \Nat0.Fast))%nat0_fast ->
      \Falsum.
Proof.
  intros u v d e small.
  lemma shape : &v = (Nat0.Fast.halve &u \add (&d \into \Nat0.Fast)).
  {
    ipso &e.
  }
  mutatis mutandis (\Nat0.Fast -> \Nat0) in &shape, &small.
  let proof wide
    := Nat0.Law.addition.right.order.extensivity
        (Nat0.halve (&u \into \Nat0))
        (&d \into \Nat0.Fast \into \Nat0).
  leibniz (symm &shape) in &wide.
  ex
    (Nat0.Law.order.strict.irreflexivity _ (Closure.Reflexive.Law.left.absorption &wide &small))
    quodlibet.
Qed.

(* Signed.remainder_difference *)
#[local]
Lemma remainder_difference
  : \forall (r : \Nat0.Fast),
      (r \into Bin.Signed) = Bin.Signed.sub.nat0.fast r 0%nat0_fast.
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

Module represent. (* Signed.Width.represent *)

Module nat0. (* Signed.Width.represent.nat0 *)

(* Signed.Width.represent.nat0.fast *)
Parameter Inline fast : Bits -> \Nat0.Fast.

End nat0. (* Signed.Width.represent.nat0 *)

End represent. (* Signed.Width.represent *)

Module interpret. (* Signed.Width.interpret *)

Module nat0. (* Signed.Width.interpret.nat0 *)

(* Signed.Width.interpret.nat0.fast *)
Parameter Inline fast : \Nat0.Fast -> Bits.

End nat0. (* Signed.Width.interpret.nat0 *)

End interpret. (* Signed.Width.interpret *)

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
Parameter exceedance : (1 < (half \into \Nat0.Fast))%nat0_fast.

End half. (* Signed.Width.Law.half *)

Module modulus. (* Signed.Width.Law.modulus *)

(* Signed.Width.Law.modulus.specification *)
Parameter specification : modulus = (half \add half).

End modulus. (* Signed.Width.Law.modulus *)

Module beyond. (* Signed.Width.Law.beyond *)

(* Signed.Width.Law.beyond.specification *)
Parameter specification : beyond = (modulus \add half).

End beyond. (* Signed.Width.Law.beyond *)

Module representation. (* Signed.Width.Law.representation *)

(* Signed.Width.Law.representation.boundedness *)
Parameter boundedness
  : \forall (x : Bits), (represent.nat0.fast x < (modulus \into \Nat0.Fast))%nat0_fast.

(* Signed.Width.Law.representation.reduction *)
Parameter reduction
  : \forall (n : \Nat0.Fast),
      represent.nat0.fast (interpret.nat0.fast n) = (n \modulo modulus).

Module highest. (* Signed.Width.Law.representation.highest *)

(* Signed.Width.Law.representation.highest.clear *)
Parameter clear
  : \forall (x : Bits),
      bit.highest x = Bit.Zero ->
      (represent.nat0.fast x < (half \into \Nat0.Fast))%nat0_fast.

(* Signed.Width.Law.representation.highest.set *)
Parameter set
  : \forall (x : Bits),
      bit.highest x = Bit.One ->
      ((half \into \Nat0.Fast) <= represent.nat0.fast x)%nat0_fast.

End highest. (* Signed.Width.Law.representation.highest *)

Module shifting. (* Signed.Width.Law.representation.shifting *)

Module right. (* Signed.Width.Law.representation.shifting.right *)

(* Signed.Width.Law.representation.shifting.right.halving *)
Parameter halving
  : \forall (x : Bits),
      (represent.nat0.fast (shift.right x 1)
        = Nat0.Fast.halve (represent.nat0.fast x)
          \add ((bit.highest x) \into \Nat0.Fast) \mul (half \into \Nat0.Fast))%nat0_fast.

End right. (* Signed.Width.Law.representation.shifting.right *)

End shifting. (* Signed.Width.Law.representation.shifting *)

End representation. (* Signed.Width.Law.representation *)

Module interpretation. (* Signed.Width.Law.interpretation *)

(* Signed.Width.Law.interpretation.section *)
Parameter section
  : \forall (x : Bits), interpret.nat0.fast (represent.nat0.fast x) = x.

End interpretation. (* Signed.Width.Law.interpretation *)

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
 * the conversion into [Bin.Signed] takes the signed value from it.
 *)
(* Signed.Model.reinterpret.unsigned *)
(* [T -> \Nat0.Fast] *)
Definition unsigned := \fun (x : T) .
  match x with
  | Model.introduction a => W.represent.nat0.fast a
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
Definition Zero := Model.introduction (W.interpret.nat0.fast 0%nat0_fast).

(* Signed.Model.One *)
(* [T] *)
Definition One := Model.introduction (W.interpret.nat0.fast 1%nat0_fast).

(* The least value, the negative of [half]: the top bit alone. *)
(* Signed.Model.Min *)
(* [T] *)
Definition Min := Model.introduction (W.interpret.nat0.fast (half \into \Nat0.Fast)).

(* The greatest value, one below [half]: every bit but the top one. *)
(* Signed.Model.Max *)
(* [T] *)
Definition Max :=
  Model.introduction
    (W.interpret.nat0.fast
      (Nat0.Fast.sub.saturating (half \into \Nat0.Fast) 1%nat0_fast)).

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
        (W.interpret.nat0.fast
          (10 \mul W.represent.nat0.fast a \add (b \into \Nat0.Fast))%nat0_fast)
  end.

End append. (* Signed.Model.append *)

Module add. (* Signed.Model.add *)

Module avec. (* Signed.Model.add.avec *)

(* The carry out and the sum of [carried \add x \add y] read without a sign: the
 * carry is set when the sum of the numbers is not below the modulus.
 *)
(* Signed.Model.add.avec.carry *)
(* [Bit -> T -> T -> Bit \Product T] *)
Definition carry := \fun (carried : Bit) (x : T) (y : T) .
  match x, y with
  | Model.introduction a, Model.introduction b =>
      let sum :=
        ((carried \into \Nat0.Fast)
          \add W.represent.nat0.fast a \add W.represent.nat0.fast b) in
      (match (sum <=> (modulus \into \Nat0.Fast)) with
       | Comparison.Less    => 0%bit
       | Comparison.Equal   => 1%bit
       | Comparison.Greater => 1%bit
       end \product (Model.introduction (W.interpret.nat0.fast sum)))
  end.

(* The overflow flag and the sum of [x \add y]: the flag is set when [x] and [y]
 * have the same sign and the sum the other, the true sum lying outside the
 * range.
 *)
(* Signed.Model.add.avec.overflow *)
(* [T -> T -> Bit \Product T] *)
Definition overflow := \fun (x : T) (y : T) .
  let flag :=
    (\not ((bit.sign x) \xor (bit.sign y))) \and
      ((bit.sign (\pi_2 (add.avec.carry 0 x y))) \xor (bit.sign x)) in
  (flag \product \pi_2 (add.avec.carry 0 x y)).

End avec. (* Signed.Model.add.avec *)

End add. (* Signed.Model.add *)

(* Signed.Model.add *)
(* [T -> T -> T] *)
Definition add := \fun (x : T) (y : T) .
  match x, y with
  | Model.introduction a, Model.introduction b =>
      Model.introduction
        (W.interpret.nat0.fast
          (W.represent.nat0.fast a \add W.represent.nat0.fast b))
  end.

#[export]
Instance T_add
  : Add T T T :=
  {| Add.add := add |}.

Module sub. (* Signed.Model.sub *)

Module avec. (* Signed.Model.sub.avec *)

(* The borrow out and the difference of [x \sub y \sub borrowed] read without a
 * sign: the borrow is set when the number of [x] is below what is taken from
 * it, and the modulus is lent to [x] before the subtraction.
 *)
(* Signed.Model.sub.avec.borrow *)
(* [Bit -> T -> T -> Bit \Product T] *)
Definition borrow := \fun (borrowed : Bit) (x : T) (y : T) .
  match x, y with
  | Model.introduction a, Model.introduction b =>
      let taken :=
        ((borrowed \into \Nat0.Fast) \add W.represent.nat0.fast b) in
      (match ((W.represent.nat0.fast a) <=> taken) with
       | Comparison.Less    => 1%bit
       | Comparison.Equal   => 0%bit
       | Comparison.Greater => 0%bit
       end \product
        (Model.introduction
          (W.interpret.nat0.fast
            (Nat0.Fast.sub.saturating
              (W.represent.nat0.fast a \add (modulus \into \Nat0.Fast)) taken))))
  end.

(* The overflow flag and the difference of [x \sub y]: the flag is set when [x]
 * and [y] have different signs and the difference has the sign of [y], the
 * true difference lying outside the range.
 *)
(* Signed.Model.sub.avec.overflow *)
(* [T -> T -> Bit \Product T] *)
Definition overflow := \fun (x : T) (y : T) .
  let flag :=
    ((bit.sign x) \xor (bit.sign y)) \and
      ((bit.sign (\pi_2 (sub.avec.borrow 0 x y))) \xor (bit.sign x)) in
  (flag \product \pi_2 (sub.avec.borrow 0 x y)).

End avec. (* Signed.Model.sub.avec *)

End sub. (* Signed.Model.sub *)

(* Signed.Model.sub *)
(* [T -> T -> T] *)
Definition sub := \fun (x : T) (y : T) .
  match x, y with
  | Model.introduction a, Model.introduction b =>
      Model.introduction
        (W.interpret.nat0.fast
          (Nat0.Fast.sub.saturating
            (W.represent.nat0.fast a \add (modulus \into \Nat0.Fast))
            (W.represent.nat0.fast b)))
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
        (W.interpret.nat0.fast
          (W.represent.nat0.fast a \mul W.represent.nat0.fast b))
  end.

#[export]
Instance T_mul
  : Mul T T T :=
  {| Mul.mul := mul |}.

(* The value in two's complement: the unsigned value, less the modulus when
 * the sign bit is set.
 *)
#[export]
Instance T_into_bin_signed
  : T \Into Bin.Signed :=
  {| Into.into :=
      \fun (x : T) .
        Bin.Signed.sub.nat0.fast
          (reinterpret.unsigned x)
          ((modulus \into \Nat0.Fast) \mul ((bit.sign x) \into \Nat0.Fast)) |}.

Module represent. (* Signed.Model.represent *)

(* Signed.Model.represent.bits *)
(* [T -> W.Bits] *)
Definition bits := \fun (x : T) .
  match x with
  | Model.introduction a => a
  end.

(* [x] as a literal, in decimal; zero prints as [0], not [-0]. *)
(* Signed.Model.represent.numeral *)
(* [T -> Literal.Signed] *)
Definition numeral := \fun (x : T) .
  match (x \into Bin.Signed) with
  | Bin.Signed.Negative p =>
      Literal.Signed.DEC
        (Literal.DEC.Signed.Negative (Nat0.Fast.represent.dec (p \into \Nat0.Fast)))
  | Bin.Signed.Zero =>
      Literal.Signed.DEC
        (Literal.DEC.Signed.Positive
          (Literal.DEC.Unsigned.Zero Literal.DEC.Unsigned.End))
  | Bin.Signed.Positive p =>
      Literal.Signed.DEC
        (Literal.DEC.Signed.Positive (Nat0.Fast.represent.dec (p \into \Nat0.Fast)))
  end.

End represent. (* Signed.Model.represent *)

Module interpret. (* Signed.Model.interpret *)

(* Signed.Model.interpret.bits *)
(* [W.Bits -> T] *)
Definition bits := \fun (a : W.Bits) . Model.introduction a.

Module nat. (* Signed.Model.interpret.nat *)

(* [p] modulo the modulus, read back in two's complement. *)
(* Signed.Model.interpret.nat.fast *)
(* [\Nat.Fast -> T] *)
Definition fast := \fun (p : \Nat.Fast) .
  Model.introduction (W.interpret.nat0.fast (p \into \Nat0.Fast)).

End nat. (* Signed.Model.interpret.nat *)

Module nat0. (* Signed.Model.interpret.nat0 *)

(* [n] modulo the modulus. The case analysis comes first, so that the
 * conversion of a number that is a variable does not unfold into its bits.
 *)
(* Signed.Model.interpret.nat0.fast *)
(* [\Nat0.Fast -> T] *)
Definition fast := \fun (n : \Nat0.Fast) .
  match n with
  | Nat0.Fast.Zero       => Zero
  | Nat0.Fast.Positive p => interpret.nat.fast p
  end.

End nat0. (* Signed.Model.interpret.nat0 *)

Module bin. (* Signed.Model.interpret.bin *)

(* [z] modulo the modulus into the range: its positive part less its negative
 * part, wrapping.
 *)
(* Signed.Model.interpret.bin.signed *)
(* [Bin.Signed -> T] *)
Definition signed := \fun (z : Bin.Signed) .
  (interpret.nat0.fast (Bin.Signed.ramp z))
  \add (\negate (interpret.nat0.fast (Bin.Signed.ramp (\negate z)))).

End bin. (* Signed.Model.interpret.bin *)

(* A literal within the range, in decimal or hexadecimal, read in binary; any
 * wider is refused.
 *)
(* Signed.Model.interpret.numeral *)
(* [Literal.Signed -> Option T] *)
Definition numeral := \fun (s : Literal.Signed) .
  let positive := \fun (v : \Nat0.Fast) .
    match (v <=> (half \into \Nat0.Fast)) with
    | Comparison.Less    => Some (interpret.nat0.fast v)
    | Comparison.Equal   => None
    | Comparison.Greater => None
    end in
  let negative := \fun (v : \Nat0.Fast) .
    match (v <=> (half \into \Nat0.Fast)) with
    | Comparison.Less    => Some (\negate (interpret.nat0.fast v))
    | Comparison.Equal   => Some (\negate (interpret.nat0.fast v))
    | Comparison.Greater => None
    end in
  match s with
  | Literal.Signed.DEC (Literal.DEC.Signed.Positive d) =>
      positive (Nat0.Fast.interpret.dec 0%nat0_fast d)
  | Literal.Signed.DEC (Literal.DEC.Signed.Negative d) =>
      negative (Nat0.Fast.interpret.dec 0%nat0_fast d)
  | Literal.Signed.HEX (Literal.HEX.Signed.Positive h) =>
      positive (Nat0.Fast.interpret.hex 0%nat0_fast h)
  | Literal.Signed.HEX (Literal.HEX.Signed.Negative h) =>
      negative (Nat0.Fast.interpret.hex 0%nat0_fast h)
  end.

End interpret. (* Signed.Model.interpret *)

Module mul. (* Signed.Model.mul *)

Module avec. (* Signed.Model.mul.avec *)

(* The flag and the wrapped product: the flag is set when the product of the
 * signed values lies outside the range, below [Min] or above [Max].
 *)
(* Signed.Model.mul.avec.overflow *)
(* [T -> T -> Bit \Product T] *)
Definition overflow := \fun (x : T) (y : T) .
  (match
    (((x \into Bin.Signed) \mul (y \into Bin.Signed)) <=> (Min \into Bin.Signed))
    with
   | Comparison.Less    => 1%bit
   | Comparison.Equal   => 0%bit
   | Comparison.Greater =>
    match
      (((x \into Bin.Signed) \mul (y \into Bin.Signed)) <=> (Max \into Bin.Signed))
      with
    | Comparison.Less    => 0%bit
    | Comparison.Equal   => 0%bit
    | Comparison.Greater => 1%bit
    end
   end \product
    (x \mul y)).

End avec. (* Signed.Model.mul.avec *)

End mul. (* Signed.Model.mul *)

(* The quotient through [Bin.Signed], toward zero, [None] when [y] is zero.
 * [Bin.Signed.divide] takes a positive divisor, so the divisor's sign is
 * matched here; [Min] over -1 wraps to itself.
 *)
(* Signed.Model.divide *)
(* [T -> T -> Option T] *)
Definition divide := \fun (x : T) (y : T) .
  match (y \into Bin.Signed) with
  | Bin.Signed.Negative d => Some (interpret.bin.signed (\negate ((x \into Bin.Signed) \div d)))
  | Bin.Signed.Zero       => None
  | Bin.Signed.Positive d => Some (interpret.bin.signed ((x \into Bin.Signed) \div d))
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
  match (y \into Bin.Signed) with
  | Bin.Signed.Negative d => Some (interpret.bin.signed ((x \into Bin.Signed) \modulo d))
  | Bin.Signed.Zero       => None
  | Bin.Signed.Positive d => Some (interpret.bin.signed ((x \into Bin.Signed) \modulo d))
  end.

#[export]
Instance T_modulo
  : Modulo T T (Option T) :=
  {| Modulo.modulo := modulo |}.

(* Signed.Model.LessThan *)
(* [T -> T -> \Prop] *)
Definition LessThan := \fun (x : T) (y : T) .
  ((x \into Bin.Signed) < (y \into Bin.Signed))%b.

(* Signed.Model.LessThanOrEqualTo *)
(* [T -> T -> \Prop] *)
Definition LessThanOrEqualTo := Closure.Reflexive LessThan.

(* Signed.Model.equal_to *)
(* [T -> T -> \Bool] *)
Definition equal_to := \fun (x : T) (y : T) .
  ((x \into Bin.Signed) == (y \into Bin.Signed)).

(* Signed.Model.less_than *)
(* [T -> T -> \Bool] *)
Definition less_than := \fun (x : T) (y : T) .
  ((x \into Bin.Signed) \precedes (y \into Bin.Signed)).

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
  : ((half \into \Nat0.Fast) < (modulus \into \Nat0.Fast))%nat0_fast.
Proof.
  unfold Nat0.Fast.LessThan in |- *.
  exists half.
  ipso (symm (congru (\into \Nat0.Fast), W.Law.modulus.specification)).
Qed.

(* Signed.Model.Law.half_doubling *)
#[local]
Lemma half_doubling
  : ((half \into \Nat0.Fast) \add (half \into \Nat0.Fast) = (modulus \into \Nat0.Fast)).
Proof.
  ipso (symm (congru (\into \Nat0.Fast), W.Law.modulus.specification)).
Qed.

(* The modulus, taken once or not at all, leaves no remainder by itself. *)
(* Signed.Model.Law.modulus_vanishing *)
#[local]
Lemma modulus_vanishing
  : \forall (c : Bit),
      (((modulus \into \Nat0.Fast) \mul (c \into \Nat0.Fast)) \modulo modulus
      = 0)%nat0_fast.
Proof.
  intro c.
  match &c with | Zero | One end.
  - ipso
      (Modular.Law.remainder.identity 0%nat0_fast modulus (Modular.Law.divisor.positivity modulus)).
  - match (Nat0.Fast.Law.multiplication.identity (modulus \into \Nat0.Fast)) with | _ right end.
    lemma shape
      : ((modulus \into \Nat0.Fast) \mul (1%bit \into \Nat0.Fast))%nat0_fast
        = (modulus \into \Nat0.Fast).
    {
      ipso &right.
    }
    leibniz &shape in |- *.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    leibniz
      -> (Nat0.Fast.Law.conversion.from.nat.fast.computation modulus),
      -> (Nat0.Fast.Law.conversion.into.nat0.computation modulus)
      in |- *.
    let u := (modulus \into \Nat) in |- *.
    lemma sum : ((1 \mul (&u \into \Nat0)) \add 0 = (&u \into \Nat0))%n0.
    {
      leibniz
        -> (Nat0.Law.multiplication.left.identity (&u \into \Nat0)),
        -> (Nat0.Law.addition.right.identity (&u \into \Nat0))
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
  : ((modulus \into \Nat0.Fast) \mul (1%bit \into \Nat0.Fast))%nat0_fast
    = (modulus \into \Nat0.Fast).
Proof.
  match (Nat0.Fast.Law.multiplication.identity (modulus \into \Nat0.Fast)) with | _ right end.
  ipso &right.
Qed.

(* Signed.Model.Law.modulus_remainder *)
#[local]
Lemma modulus_remainder : ((modulus \into \Nat0.Fast) \modulo modulus = 0)%nat0_fast.
Proof.
  let proof vanished := modulus_vanishing 1%bit.
  leibniz modulus_unit in &vanished.
  ipso &vanished.
Qed.

Module reinterpretation. (* Signed.Model.Law.reinterpretation *)

(* Signed.Model.Law.reinterpretation.boundedness *)
Theorem boundedness : \forall (x : T), (reinterpret.unsigned x < (modulus \into \Nat0.Fast))%nat0_fast.
Proof.
  intros x.
  match &x with | introduction a end.
  ipso (W.Law.representation.boundedness &a).
Qed.

(* Signed.Model.Law.reinterpretation.reduction *)
Theorem reduction
  : \forall (n : \Nat0.Fast),
      reinterpret.unsigned (interpret.nat0.fast n) = (n \modulo modulus).
Proof.
  intros n.
  match &n with | Zero | Positive p end.
  - ipso (W.Law.representation.reduction 0%nat0_fast).
  - ipso (W.Law.representation.reduction (&p \into \Nat0.Fast)).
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
    : W.interpret.nat0.fast (W.represent.nat0.fast &a)
      = W.interpret.nat0.fast (W.represent.nat0.fast &b).
  {
    ipso (congru W.interpret.nat0.fast, &e).
  }
  leibniz
    -> (W.Law.interpretation.section &a),
    -> (W.Law.interpretation.section &b)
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
      ((carry \into \Nat0.Fast) \add reinterpret.unsigned x \add reinterpret.unsigned y
        = (modulus \into \Nat0.Fast) \mul ((\pi_1 (add.avec.carry carry x y)) \into \Nat0.Fast)
          \add reinterpret.unsigned (\pi_2 (add.avec.carry carry x y))).
Proof.
  intros carry x y.
  match &x with | introduction a end.
  match &y with | introduction b end.
  let u := W.represent.nat0.fast &a.
  let v := W.represent.nat0.fast &b.
  lemma below
    : ((&carry \into \Nat0.Fast) \add &u \add &v
        < (modulus \into \Nat0.Fast) \add (modulus \into \Nat0.Fast))%nat0_fast.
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
    let proof left := W.Law.representation.boundedness &a.
    let proof right := W.Law.representation.boundedness &b.
    lemma least
      : ((&carry \into \Nat0.Fast) \add &u <= (modulus \into \Nat0.Fast))%nat0_fast.
    {
      match &carry with | Zero | One end.
      - disj _, &left.
      - lemma facto
          : (1 \add W.represent.nat0.fast &a <= (modulus \into \Nat0.Fast))%nat0_fast.
        {
          mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &left |- *.
          let proof next := Nat0.Law.order.succession _ _ &left.
          leibniz
            (Nat0.Law.addition.commutativity
              (W.represent.nat0.fast &a \into \Nat0)
              1%n0)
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
        ((&carry \into \Nat0.Fast) \add &u \add &v) modulus &below.
  leibniz
    (Nat0.Fast.Law.multiplication.commutativity
      (modulus \into \Nat0.Fast)
      ((\pi_1
        (add.avec.carry &carry (Model.introduction &a) (Model.introduction &b)))
        \into \Nat0.Fast))
    in |- *.
  lemma read
    : \forall (n : \Nat0.Fast),
        W.represent.nat0.fast (W.interpret.nat0.fast n) = (n \modulo modulus).
  {
    intro n.
    ipso (W.Law.representation.reduction &n).
  }
  leibniz (symm (&read ((&carry \into \Nat0.Fast) \add &u \add &v))) in &wrapped.
  ipso &wrapped.
Qed.

(* Signed.Model.Law.reinterpretation.borrow *)
Theorem borrow
  : \forall (borrow : Bit) (x : T) (y : T),
      (reinterpret.unsigned x
        \add (modulus \into \Nat0.Fast)
          \mul ((\pi_1 (sub.avec.borrow borrow x y)) \into \Nat0.Fast)
        = reinterpret.unsigned y \add (borrow \into \Nat0.Fast)
          \add reinterpret.unsigned (\pi_2 (sub.avec.borrow borrow x y))).
Proof.
  intros borrow x y.
  match &x with | introduction a end.
  match &y with | introduction b end.
  let u := W.represent.nat0.fast &a.
  let v := W.represent.nat0.fast &b.
  let proof left := W.Law.representation.boundedness &a.
  let proof right := W.Law.representation.boundedness &b.
  lemma least
    : ((&borrow \into \Nat0.Fast) \add &v <= (modulus \into \Nat0.Fast))%nat0_fast.
  {
    match &borrow with | Zero | One end.
    - disj _, &right.
    - lemma facto
        : (1 \add W.represent.nat0.fast &b <= (modulus \into \Nat0.Fast))%nat0_fast.
      {
        mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &right |- *.
        let proof next := Nat0.Law.order.succession _ _ &right.
        leibniz
          (Nat0.Law.addition.commutativity
            (W.represent.nat0.fast &b \into \Nat0)
            1%n0)
          in &next.
        ipso &next.
      }
      ipso facto.
  }
  let proof wrapped
    := Modular.Law.difference.wrapping
        &u ((&borrow \into \Nat0.Fast) \add &v) modulus &left &least.
  leibniz
    -> (Nat0.Fast.Law.multiplication.commutativity
      (modulus \into \Nat0.Fast)
      ((\pi_1
        (sub.avec.borrow &borrow (Model.introduction &a) (Model.introduction &b)))
        \into \Nat0.Fast)),
    -> (Nat0.Fast.Law.addition.commutativity
      (reinterpret.unsigned (Model.introduction &b)) (&borrow \into \Nat0.Fast))
    in |- *.
  lemma read
    : \forall (n : \Nat0.Fast),
        W.represent.nat0.fast (W.interpret.nat0.fast n) = (n \modulo modulus).
  {
    intro n.
    ipso (W.Law.representation.reduction &n).
  }
  leibniz (symm (&read
        (Nat0.Fast.sub.saturating
          (&u \add (modulus \into \Nat0.Fast))
          ((&borrow \into \Nat0.Fast) \add &v)))) in &wrapped.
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
    (W.Law.representation.reduction
      (W.represent.nat0.fast &a \add W.represent.nat0.fast &b)).
Qed.

(* Signed.Model.Law.reinterpretation.subtraction *)
Theorem subtraction
  : \forall (x : T) (y : T),
      ((reinterpret.unsigned (x \sub y) \add reinterpret.unsigned y) \modulo modulus
        = reinterpret.unsigned x).
Proof.
  intros x y.
  lemma difference : &x \sub &y = (\pi_2 (sub.avec.borrow 0 &x &y)).
  {
    match &x with | introduction a end.
    match &y with | introduction b end.
    quod idem est.
  }
  lemma witness
    : (((\pi_1 (sub.avec.borrow 0 &x &y)) \into \Nat0.Fast) \mul (modulus \into \Nat0.Fast)
        \add reinterpret.unsigned &x
        = reinterpret.unsigned (&x \sub &y) \add reinterpret.unsigned &y
      \Conjunction reinterpret.unsigned &x < (modulus \into \Nat0.Fast))%nat0_fast.
  {
    divide et impera.
    - leibniz
        -> &difference,
        -> (Nat0.Fast.Law.multiplication.commutativity
          ((\pi_1 (sub.avec.borrow 0 &x &y)) \into \Nat0.Fast)
          (modulus \into \Nat0.Fast)),
        -> (Nat0.Fast.Law.addition.commutativity
          ((modulus \into \Nat0.Fast)
            \mul ((\pi_1 (sub.avec.borrow 0 &x &y)) \into \Nat0.Fast))%nat0_fast
          (reinterpret.unsigned &x)),
        -> (reinterpretation.borrow 0 &x &y),
        -> (Nat0.Fast.Law.addition.commutativity
          (reinterpret.unsigned &y) (0%bit \into \Nat0.Fast))
        in |- *.
      match (Nat0.Fast.Law.addition.identity (reinterpret.unsigned &y)) with | left _ end.
      euclid ((0%bit \into \Nat0.Fast) \add reinterpret.unsigned &y)
          \add reinterpret.unsigned (\pi_2 (sub.avec.borrow 0 &x &y))
        = (0%nat0_fast \add reinterpret.unsigned &y)
          \add reinterpret.unsigned (\pi_2 (sub.avec.borrow 0 &x &y))
            per definitionem
        = reinterpret.unsigned &y \add reinterpret.unsigned (\pi_2 (sub.avec.borrow 0 &x &y))
            per &left
        = reinterpret.unsigned (\pi_2 (sub.avec.borrow 0 &x &y)) \add reinterpret.unsigned &y
            per (Nat0.Fast.Law.addition.commutativity
              (reinterpret.unsigned &y)
              (reinterpret.unsigned (\pi_2 (sub.avec.borrow 0 &x &y)))).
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
        = (10 \mul reinterpret.unsigned x \add (b \into \Nat0.Fast))
          \modulo modulus)%nat0_fast.
Proof.
  intros b x.
  match &x with | introduction a end.
  ipso
    (W.Law.representation.reduction
      (10 \mul W.represent.nat0.fast &a \add (&b \into \Nat0.Fast))%nat0_fast).
Qed.

(* Signed.Model.Law.reinterpretation.section *)
Theorem section : \forall (x : T), interpret.nat0.fast (reinterpret.unsigned x) = x.
Proof.
  intros x.
  match &x with | introduction a end.
  lemma unfolded
    : \forall (n : \Nat0.Fast),
        interpret.nat0.fast n = Model.introduction (W.interpret.nat0.fast n).
  {
    intro n.
    match &n with | Zero | Positive p end; quod idem est.
  }
  ipso
    (trans
      (&unfolded (W.represent.nat0.fast &a)),
      (congru Model.introduction, (W.Law.interpretation.section &a))).
Qed.

Module reduction. (* Signed.Model.Law.reinterpretation.reduction *)

(* Signed.Model.Law.reinterpretation.reduction.zero *)
Theorem zero : interpret.nat0.fast 0%nat0_fast = Zero.
Proof.
  quod idem est.
Qed.

(* Signed.Model.Law.reinterpretation.reduction.additivity *)
Theorem additivity
  : \forall (m : \Nat0.Fast) (n : \Nat0.Fast),
      interpret.nat0.fast (m \add n) = interpret.nat0.fast m \add interpret.nat0.fast n.
Proof.
  intros m n.
  lemma facto
    : reinterpret.unsigned (interpret.nat0.fast (&m \add &n))
      = reinterpret.unsigned (interpret.nat0.fast &m \add interpret.nat0.fast &n).
  {
    leibniz
      -> (reinterpretation.reduction (&m \add &n)),
      -> (reinterpretation.addition (interpret.nat0.fast &m) (interpret.nat0.fast &n)),
      -> (reinterpretation.reduction &m),
      -> (reinterpretation.reduction &n)
      in |- *.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    let u := (modulus \into \Nat) in |- *.
    let m' := &m \into \Nat0 in |- *.
    let n' := &n \into \Nat0 in |- *.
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
    (W.Law.representation.reduction
      (W.represent.nat0.fast &a \mul W.represent.nat0.fast &b)).
Qed.

Module sign. (* Signed.Model.Law.reinterpretation.sign *)

(* Signed.Model.Law.reinterpretation.sign.clear *)
Theorem clear
  : \forall (x : T), bit.sign x = 0%bit -> (reinterpret.unsigned x < (half \into \Nat0.Fast))%nat0_fast.
Proof.
  intros x e.
  match &x with | introduction a end.
  ipso (W.Law.representation.highest.clear &a &e).
Qed.

(* Signed.Model.Law.reinterpretation.sign.set *)
Theorem set
  : \forall (x : T), bit.sign x = 1%bit -> ((half \into \Nat0.Fast) <= reinterpret.unsigned x)%nat0_fast.
Proof.
  intros x e.
  match &x with | introduction a end.
  ipso (W.Law.representation.highest.set &a &e).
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

Module represent. (* Signed.Model.Residue.represent *)

Module nat0. (* Signed.Model.Residue.represent.nat0 *)

(* Signed.Model.Residue.represent.nat0.fast *)
Definition fast := reinterpret.unsigned.

End nat0. (* Signed.Model.Residue.represent.nat0 *)

End represent. (* Signed.Model.Residue.represent *)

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

Module representation. (* Signed.Model.Residue.Law.representation *)

(* Signed.Model.Residue.Law.representation.zero *)
Theorem zero
  : represent.nat0.fast Zero = 0%nat0_fast.
Proof.
  ipso Model.Law1.reinterpretation.zero.
Qed.

(* Signed.Model.Residue.Law.representation.one *)
Theorem one
  : represent.nat0.fast One = 1%nat0_fast.
Proof.
  ipso Model.Law1.reinterpretation.one.
Qed.

(* Signed.Model.Residue.Law.representation.boundedness *)
Theorem boundedness
  : \forall (x : T), (represent.nat0.fast x < (modulus \into \Nat0.Fast))%nat0_fast.
Proof.
  ipso Model.Law1.reinterpretation.boundedness.
Qed.

(* Signed.Model.Residue.Law.representation.injectivity *)
Theorem injectivity
  : \forall {x : T} {y : T}, represent.nat0.fast x = represent.nat0.fast y -> x = y.
Proof.
  ipso (@Model.Law1.reinterpretation.injectivity).
Qed.

(* Signed.Model.Residue.Law.representation.addition *)
Theorem addition
  : \forall (x : T) (y : T),
      (represent.nat0.fast (add x y)
        = (represent.nat0.fast x \add represent.nat0.fast y) \modulo modulus).
Proof.
  ipso Model.Law1.reinterpretation.addition.
Qed.

(* Signed.Model.Residue.Law.representation.subtraction *)
Theorem subtraction
  : \forall (x : T) (y : T),
      ((represent.nat0.fast (sub x y) \add represent.nat0.fast y) \modulo modulus
        = represent.nat0.fast x).
Proof.
  ipso Model.Law1.reinterpretation.subtraction.
Qed.

(* Signed.Model.Residue.Law.representation.negation *)
Theorem negation
  : \forall (x : T),
      ((represent.nat0.fast (\negate x) \add represent.nat0.fast x) \modulo modulus
      = 0)%nat0_fast.
Proof.
  ipso Model.Law1.reinterpretation.negation.
Qed.

(* Signed.Model.Residue.Law.representation.multiplication *)
Theorem multiplication
  : \forall (x : T) (y : T),
      (represent.nat0.fast (mul x y)
        = (represent.nat0.fast x \mul represent.nat0.fast y) \modulo modulus).
Proof.
  ipso Model.Law1.reinterpretation.multiplication.
Qed.

End representation. (* Signed.Model.Residue.Law.representation *)

End Law. (* Signed.Model.Residue.Law *)

End Residue. (* Signed.Model.Residue *)

Module Law2. (* Signed.Model.Law *)

Include Modular.Law.arithmetic Residue.

Module representation. (* Signed.Model.Law.representation *)

Module bits. (* Signed.Model.Law.representation.bits *)

(* Signed.Model.Law.representation.bits.retraction *)
Theorem retraction : \forall (a : W.Bits), represent.bits (interpret.bits a) = a.
Proof.
  intros a.
  quod idem est.
Qed.

End bits. (* Signed.Model.Law.representation.bits *)

End representation. (* Signed.Model.Law.representation *)

Module conversion1. (* Signed.Model.Law.conversion *)

Module into. (* Signed.Model.Law.conversion.into *)

Module bin. (* Signed.Model.Law.conversion.into.bin *)

Module signed. (* Signed.Model.Law.conversion.into.bin.signed *)

(* Signed.Model.Law.conversion.into.bin.signed.specification *)
Theorem specification
  : \forall (x : T),
      (x \into Bin.Signed)
      = Bin.Signed.sub.nat0.fast
          (reinterpret.unsigned x)
          ((modulus \into \Nat0.Fast) \mul ((bit.sign x) \into \Nat0.Fast)).
Proof.
  intro x.
  quod idem est.
Qed.

End signed. (* Signed.Model.Law.conversion.into.bin.signed *)

End bin. (* Signed.Model.Law.conversion.into.bin *)

End into. (* Signed.Model.Law.conversion.into *)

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

End conversion1. (* Signed.Model.Law.conversion *)

Module interpretation1. (* Signed.Model.Law.interpretation *)

(* The bit pattern of [a \sub b] is that of [a] less that of [b]. *)
(* Signed.Model.Law.interpretation.difference *)
Lemma difference
  : \forall (a : \Nat0.Fast) (b : \Nat0.Fast),
      interpret.bin.signed (Bin.Signed.sub.nat0.fast a b)
      = interpret.nat0.fast a \add (\negate interpret.nat0.fast b).
Proof.
  intros a b.
  lemma balanced
    : (Bin.Signed.ramp (Bin.Signed.sub.nat0.fast a b) \add b
      = Bin.Signed.ramp (\negate (Bin.Signed.sub.nat0.fast a b)) \add a).
  {
    mutatis mutandis (Bin.Signed -> \Integer), (\Nat0.Fast -> \Nat0) in |- *.
    ipso (Integer.Law.difference.nat0.specification _ _).
  }
  let proof e := congru interpret.nat0.fast, &balanced.
  leibniz
    -> (reinterpretation.reduction.additivity (Bin.Signed.ramp (Bin.Signed.sub.nat0.fast &a &b))
      &b),
    -> (reinterpretation.reduction.additivity
      (Bin.Signed.ramp (\negate (Bin.Signed.sub.nat0.fast &a &b))) &a)
    in &e.
  lemma unfolded
    : \forall (z : Bin.Signed),
        interpret.bin.signed z
        = interpret.nat0.fast (Bin.Signed.ramp z)
          \add (\negate interpret.nat0.fast (Bin.Signed.ramp (\negate z))).
  {
    intro z.
    quod idem est.
  }
  leibniz (&unfolded (Bin.Signed.sub.nat0.fast &a &b)) in |- *.
  lemma rewritten
    : interpret.nat0.fast (Bin.Signed.ramp (Bin.Signed.sub.nat0.fast &a &b))
      = (interpret.nat0.fast (Bin.Signed.ramp (\negate (Bin.Signed.sub.nat0.fast &a &b)))
          \add interpret.nat0.fast &a)
        \add (\negate interpret.nat0.fast &b).
  {
    match (addition.inverse (interpret.nat0.fast &b)) with | _ cancel end.
    match
      (addition.identity
        (interpret.nat0.fast (Bin.Signed.ramp (Bin.Signed.sub.nat0.fast &a &b))))
      with | _ unit end.
    leibniz?
      &e,
      (addition.associativity
        (interpret.nat0.fast (Bin.Signed.ramp (Bin.Signed.sub.nat0.fast &a &b)))
        (interpret.nat0.fast &b) (\negate interpret.nat0.fast &b)),
      &cancel,
      &unit
      in |- *.
    quod idem est.
  }
  match
    (addition.inverse
      (interpret.nat0.fast (Bin.Signed.ramp (\negate (Bin.Signed.sub.nat0.fast &a &b)))))
    with | _ cancel end.
  match (addition.identity (\negate interpret.nat0.fast &b)) with | _ unit end.
  leibniz
    -> &rewritten,
    -> (addition.commutativity
      (interpret.nat0.fast (Bin.Signed.ramp (\negate (Bin.Signed.sub.nat0.fast &a &b))))
      (interpret.nat0.fast &a)),
    -> (addition.associativity
      (interpret.nat0.fast &a)
      (interpret.nat0.fast (Bin.Signed.ramp (\negate (Bin.Signed.sub.nat0.fast &a &b))))
      (\negate interpret.nat0.fast &b)),
    -> (addition.commutativity
      (interpret.nat0.fast (Bin.Signed.ramp (\negate (Bin.Signed.sub.nat0.fast &a &b))))
      (\negate interpret.nat0.fast &b)),
    -> (addition.associativity
      (interpret.nat0.fast &a)
      ((\negate interpret.nat0.fast &b)
        \add interpret.nat0.fast (Bin.Signed.ramp (\negate (Bin.Signed.sub.nat0.fast &a &b))))
      (\negate interpret.nat0.fast
        (Bin.Signed.ramp (\negate (Bin.Signed.sub.nat0.fast &a &b))))),
    -> (addition.associativity
      (\negate interpret.nat0.fast &b)
      (interpret.nat0.fast (Bin.Signed.ramp (\negate (Bin.Signed.sub.nat0.fast &a &b))))
      (\negate interpret.nat0.fast
        (Bin.Signed.ramp (\negate (Bin.Signed.sub.nat0.fast &a &b))))),
    -> &cancel,
    -> &unit
    in |- *.
  quod idem est.
Qed.

(* Signed.Model.Law.interpretation.section *)
Theorem section : \forall (x : T), interpret.bin.signed (x \into Bin.Signed) = x.
Proof.
  intros x.
  lemma vanishing
    : interpret.nat0.fast ((modulus \into \Nat0.Fast) \mul ((bit.sign &x) \into \Nat0.Fast))
      = Zero.
  {
    lemma facto
      : reinterpret.unsigned
          (interpret.nat0.fast
            ((modulus \into \Nat0.Fast) \mul ((bit.sign &x) \into \Nat0.Fast)))
        = reinterpret.unsigned Zero.
    {
      leibniz
        -> (reinterpretation.reduction
          ((modulus \into \Nat0.Fast) \mul ((bit.sign &x) \into \Nat0.Fast))),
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
  leibniz (conversion1.into.bin.signed.specification &x) in |- *.
  leibniz
    -> (interpretation1.difference
      (reinterpret.unsigned &x)
        ((modulus \into \Nat0.Fast) \mul ((bit.sign &x) \into \Nat0.Fast))),
    -> (reinterpretation.section &x),
    -> &vanishing,
    -> &unsigned,
    -> &right
    in |- *.
  quod idem est.
Qed.

End interpretation1. (* Signed.Model.Law.interpretation *)

Module conversion2. (* Signed.Model.Law.conversion *)

(* Signed.Model.Law.conversion.injectivity *)
Theorem injectivity
  : \forall {x : T} {y : T},
      (x \into Bin.Signed) = (y \into Bin.Signed) -> x = y.
Proof.
  intros x y e.
  leibniz?
    (interpretation1.section &x),
    (interpretation1.section &y),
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
      (\pi_1 (add.avec.overflow x y)) = 0%bit ->
      (((bit.sign x) \into \Nat0.Fast) \add ((bit.sign y) \into \Nat0.Fast)
        = ((\pi_1 (add.avec.carry 0 x y)) \into \Nat0.Fast)
          \add ((bit.sign (x \add y)) \into \Nat0.Fast))%nat0_fast.
Proof.
  intros x y o.
  lemma summed : (&x \add &y) = (\pi_2 (add.avec.carry 0 &x &y)).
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
        = (modulus \into \Nat0.Fast) \mul ((\pi_1 (add.avec.carry 0 &x &y)) \into \Nat0.Fast)
          \add reinterpret.unsigned (\pi_2 (add.avec.carry 0 &x &y)))%nat0_fast
    := reinterpretation.carry 0 &x &y.
  leibniz (symm &summed) in &a.
  let proof bx := reinterpretation.boundedness &x.
  let proof bz := reinterpretation.boundedness &y.
  let proof bs := reinterpretation.boundedness (&x \add &y).
  leibniz (symm Law1.half_doubling) in &bx, &bz, &bs.
  match (\pi_1 (add.avec.carry 0 &x &y)) with | Zero | One end |- ec.
  - match (Nat0.Fast.Law.multiplication.annihilativity (modulus \into \Nat0.Fast)) with | _ z end.
    match (Nat0.Fast.Law.addition.identity (reinterpret.unsigned (&x \add &y))) with | l _ end.
    leibniz
      -> Bit.Law.conversion.into.nat0.fast.computation.zero,
      -> &z,
      -> &l
      in &a.
    match (bit.sign &x) with | Zero | One end |- sx.
    + match (bit.sign &y) with | Zero | One end |- sy.
      * match (bit.sign (&x \add &y)) with | Zero | One end |- ss.
        -- quod idem est.
        -- ex &flag quodlibet.
      * match (bit.sign (&x \add &y)) with | Zero | One end |- ss.
        --
          let proof high := reinterpretation.sign.set &y &sy.
          let proof low := reinterpretation.sign.clear (&x \add &y) &ss.
          mutatis mutandis (\Nat0.Fast -> \Nat0) in &high, &low, &a.
          ex (high_low_exclusion _ _ _ _ &high &low &a) quodlibet.
        -- quod idem est.
    + match (bit.sign &y) with | Zero | One end |- sy.
      * match (bit.sign (&x \add &y)) with | Zero | One end |- ss.
        --
          let proof high := reinterpretation.sign.set &x &sx.
          let proof low := reinterpretation.sign.clear (&x \add &y) &ss.
          leibniz
            (Nat0.Fast.Law.addition.commutativity
              (reinterpret.unsigned &x) (reinterpret.unsigned &y))
            in &a.
          mutatis mutandis (\Nat0.Fast -> \Nat0) in &high, &low, &a.
          ex (high_low_exclusion _ _ _ _ &high &low &a) quodlibet.
        -- quod idem est.
      * match (bit.sign (&x \add &y)) with | Zero | One end |- ss.
        -- ex &flag quodlibet.
        --
          let proof left := reinterpretation.sign.set &x &sx.
          let proof right := reinterpretation.sign.set &y &sy.
          mutatis mutandis (\Nat0.Fast -> \Nat0) in &left, &right, &bs, &a.
          ex (high_high_exclusion _ _ _ _ &left &right &bs &a) quodlibet.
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
      (\pi_1 (add.avec.overflow x y)) = 0%bit ->
      ((x \add y) \into Bin.Signed) = ((x \into Bin.Signed) \add (y \into Bin.Signed)).
Proof.
  intros x y o.
  let proof t := conversion2.sign &x &y &o.
  lemma summed : (&x \add &y) = (\pi_2 (add.avec.carry 0 &x &y)).
  {
    match &x with | introduction a end.
    match &y with | introduction b end.
    quod idem est.
  }
  let proof a
    : (reinterpret.unsigned &x \add reinterpret.unsigned &y
        = (modulus \into \Nat0.Fast) \mul ((\pi_1 (add.avec.carry 0 &x &y)) \into \Nat0.Fast)
          \add reinterpret.unsigned (\pi_2 (add.avec.carry 0 &x &y)))%nat0_fast
    := reinterpretation.carry 0 &x &y.
  leibniz (symm &summed) in &a.
  lemma balance
    : (reinterpret.unsigned (&x \add &y)
        \add ((modulus \into \Nat0.Fast) \mul ((bit.sign &x) \into \Nat0.Fast)
          \add (modulus \into \Nat0.Fast) \mul ((bit.sign &y) \into \Nat0.Fast))
        = (reinterpret.unsigned &x \add reinterpret.unsigned &y)
          \add (modulus \into \Nat0.Fast)
            \mul ((bit.sign (&x \add &y)) \into \Nat0.Fast))%nat0_fast.
  {
    match (Nat0.Fast.Law.multiplication.distributivity.over.addition
            (modulus \into \Nat0.Fast)
            ((bit.sign &x) \into \Nat0.Fast) ((bit.sign &y) \into \Nat0.Fast))
    with | signs _ end.
    match (Nat0.Fast.Law.multiplication.distributivity.over.addition
            (modulus \into \Nat0.Fast)
            ((\pi_1 (add.avec.carry 0 &x &y)) \into \Nat0.Fast)
            ((bit.sign (&x \add &y)) \into \Nat0.Fast))
    with | carries _ end.
    leibniz?
      &signs,
      &t,
      &carries,
      (Nat0.Fast.Law.addition.associativity
        (reinterpret.unsigned (&x \add &y))
((modulus \into \Nat0.Fast)
          \mul ((\pi_1 (add.avec.carry 0 &x &y)) \into \Nat0.Fast))%nat0_fast
        ((modulus \into \Nat0.Fast) \mul ((bit.sign (&x \add &y)) \into \Nat0.Fast))%nat0_fast),
      (Nat0.Fast.Law.addition.commutativity
        (reinterpret.unsigned (&x \add &y))
((modulus \into \Nat0.Fast)
          \mul ((\pi_1 (add.avec.carry 0 &x &y)) \into \Nat0.Fast))%nat0_fast),
      &a
      in |- *.
    quod idem est.
  }
  leibniz
    -> (conversion1.into.bin.signed.specification (&x \add &y)),
    -> (conversion1.into.bin.signed.specification &x),
    -> (conversion1.into.bin.signed.specification &y)
    in |- *.
  leibniz
    (conversion1.difference_nat0_additivity
      (reinterpret.unsigned &x)
        ((modulus \into \Nat0.Fast) \mul ((bit.sign &x) \into \Nat0.Fast))
      (reinterpret.unsigned &y)
        ((modulus \into \Nat0.Fast) \mul ((bit.sign &y) \into \Nat0.Fast)))
    in |- *.
  ipso (conversion1.difference_nat0_invariance _ _ _ _ &balance).
Qed.

(* A difference from a number is twice the difference from its half with the
 * sign's share of [h] added, plus the remainder by two: [m] is twice [h].
 *)
(* Signed.Model.Law.conversion.shift_halving *)
#[local]
Lemma shift_halving
  : \forall (u : \Nat0.Fast) (s : Bit) (h : \Nat.Fast) (m : \Nat.Fast),
      ((h \into \Nat0.Fast) \add (h \into \Nat0.Fast) = (m \into \Nat0.Fast)) ->
      Bin.Signed.sub.nat0.fast u
        ((m \into \Nat0.Fast) \mul (s \into \Nat0.Fast))
      = (10
          \mul Bin.Signed.sub.nat0.fast
              (Nat0.Fast.halve u \add (s \into \Nat0.Fast) \mul (h \into \Nat0.Fast))
              ((m \into \Nat0.Fast) \mul (s \into \Nat0.Fast))
          \add ((u \modulo 10%nat_fast)%nat0_fast \into Bin.Signed))%b.
Proof.
  intros u s h m e.
  match &s with | Zero | One end.
  - let a
      := (Nat0.Fast.halve &u
        \add (0%bit \into \Nat0.Fast) \mul (&h \into \Nat0.Fast))%nat0_fast
      in |- *.
    let b := ((&m \into \Nat0.Fast) \mul (0%bit \into \Nat0.Fast))%nat0_fast in |- *.
    leibniz
      -> (remainder_difference (&u \modulo 10%nat_fast)%nat0_fast),
      -> (bin_doubling (Bin.Signed.sub.nat0.fast &a &b)),
      -> (conversion1.difference_nat0_additivity &a &b &a &b),
      -> (conversion1.difference_nat0_additivity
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
    ipso (conversion1.difference_nat0_invariance _ _ _ _ &equal).
  - lemma unit
      : ((&m \into \Nat0.Fast) \mul (1%bit \into \Nat0.Fast))%nat0_fast
        = (&m \into \Nat0.Fast).
    {
      match (Nat0.Fast.Law.multiplication.identity (&m \into \Nat0.Fast)) with | _ right end.
      ipso &right.
    }
    leibniz &unit in |- *.
    let a
      := (Nat0.Fast.halve &u
        \add (1%bit \into \Nat0.Fast) \mul (&h \into \Nat0.Fast))%nat0_fast
      in |- *.
    leibniz
      -> (remainder_difference (&u \modulo 10%nat_fast)%nat0_fast),
      -> (bin_doubling (Bin.Signed.sub.nat0.fast &a (&m \into \Nat0.Fast))),
      -> (conversion1.difference_nat0_additivity &a (&m \into \Nat0.Fast) &a (&m \into \Nat0.Fast)),
      -> (conversion1.difference_nat0_additivity
        (&a \add &a) ((&m \into \Nat0.Fast) \add (&m \into \Nat0.Fast))
        (&u \modulo 10%nat_fast)%nat0_fast 0%nat0_fast)
      in |- *.
    lemma equal
      : (&u \add (((&m \into \Nat0.Fast) \add (&m \into \Nat0.Fast)) \add 0)
          = (((Nat0.Fast.halve &u \add (&h \into \Nat0.Fast))
              \add (Nat0.Fast.halve &u \add (&h \into \Nat0.Fast)))
            \add &u \modulo 10%nat_fast)
            \add (&m \into \Nat0.Fast))%nat0_fast.
    {
      let proof split := halving_reconstruction &u.
      mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &split, &e |- *.
      let proof moved
        := halving_rearrangement
            (Nat0.halve (&u \into \Nat0))
            ((&u \into \Nat0) \modulo Nat.append.bit false Nat.One)
            (&h \into \Nat0.Fast \into \Nat0).
      leibniz
        -> &split,
        -> &e
        in &moved.
      ipso &moved.
    }
    ipso (conversion1.difference_nat0_invariance _ _ _ _ &equal).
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
      (x \into Bin.Signed)
      = (10 \mul (shift.right x 1%nat0_fast \into Bin.Signed)
          \add ((reinterpret.unsigned x \modulo 10%nat_fast)%nat0_fast \into Bin.Signed))%b.
Proof.
  intro x.
  lemma number
    : reinterpret.unsigned (shift.right &x 1%nat0_fast)
      = (Nat0.Fast.halve (reinterpret.unsigned &x)
          \add ((bit.sign &x) \into \Nat0.Fast) \mul (half \into \Nat0.Fast)).
  {
    match &x with | introduction a end.
    ipso (W.Law.representation.shifting.right.halving &a).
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
  leibniz
    -> (conversion1.into.bin.signed.specification &x),
    -> (conversion1.into.bin.signed.specification (shift.right &x 1%nat0_fast))
    in |- *.
  leibniz
    -> &kept,
    -> &number
    in |- *.
  ipso
    (conversion2.shift_halving
      (reinterpret.unsigned &x) (bit.sign &x) half modulus Law1.half_doubling).
Qed.

End right. (* Signed.Model.Law.conversion.shifting.right *)

End shifting. (* Signed.Model.Law.conversion.shifting *)

Module boundedness. (* Signed.Model.Law.conversion.boundedness *)

(* Signed.Model.Law.conversion.boundedness.positive *)
Theorem positive
  : \forall (x : T) (p : \Nat.Fast),
      (x \into Bin.Signed) = (p \into Bin.Signed)
      -> ((p \into \Nat0.Fast) < (half \into \Nat0.Fast))%nat0_fast.
Proof.
  intros x p e.
  leibniz (conversion1.into.bin.signed.specification &x) in &e.
  leibniz (Bin.Signed.Law.conversion.from.nat.fast.computation &p) in &e.
  match (bit.sign &x) with | Zero | One end |- s.
  - lemma scaled : ((modulus \into \Nat0.Fast) \mul (0%bit \into \Nat0.Fast) = 0)%nat0_fast.
    {
      quod idem est.
    }
    leibniz &scaled in &e.
    let proof small := reinterpretation.sign.clear &x &s.
    leibniz (Bin.Signed.Law.difference.nat0.fast.right.identity (reinterpret.unsigned &x)) in &e.
    let proof g := congru Bin.Signed.ramp, &e.
    leibniz
      -> (Bin.Signed.Law.ramp.retraction (reinterpret.unsigned &x)),
      -> (Bin.Signed.Law.ramp.positive &p)
      in &g.
    leibniz &g in &small.
    ipso &small.
  - lemma whole
      : ((modulus \into \Nat0.Fast) \mul (1%bit \into \Nat0.Fast)
        = (modulus \into \Nat0.Fast))%nat0_fast.
    {
      ipso Law1.modulus_unit.
    }
    leibniz &whole in &e.
    lemma sp
      : (Bin.Signed.ramp (Bin.Signed.sub.nat0.fast (reinterpret.unsigned x) (modulus \into \Nat0.Fast))
        \add (modulus \into \Nat0.Fast)
        = Bin.Signed.ramp
            (\negate (Bin.Signed.sub.nat0.fast (reinterpret.unsigned x) (modulus \into \Nat0.Fast)))
          \add reinterpret.unsigned x).
    {
      mutatis mutandis (Bin.Signed -> \Integer), (\Nat0.Fast -> \Nat0) in |- *.
      ipso (Integer.Law.difference.nat0.specification _ _).
    }
    leibniz &e in &sp.
    leibniz
      -> (Bin.Signed.Law.negation.positive &p),
      -> (Bin.Signed.Law.ramp.positive &p),
      -> (Bin.Signed.Law.ramp.negative &p)
      in &sp.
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
      (x \into Bin.Signed) = Bin.Signed.Negative p
      -> ((p \into \Nat0.Fast) <= (half \into \Nat0.Fast))%nat0_fast.
Proof.
  intros x p e.
  leibniz (conversion1.into.bin.signed.specification &x) in &e.
  match (bit.sign &x) with | Zero | One end |- s.
  - lemma scaled : ((modulus \into \Nat0.Fast) \mul (0%bit \into \Nat0.Fast) = 0)%nat0_fast.
    {
      quod idem est.
    }
    leibniz &scaled in &e.
    match (reinterpret.unsigned &x) with | Zero | Positive q end |- f.
    + ex &e quodlibet.
    + ex &e quodlibet.
  - lemma whole
      : ((modulus \into \Nat0.Fast) \mul (1%bit \into \Nat0.Fast)
        = (modulus \into \Nat0.Fast))%nat0_fast.
    {
      ipso Law1.modulus_unit.
    }
    leibniz &whole in &e.
    let proof big := reinterpretation.sign.set &x &s.
    lemma sp
      : (Bin.Signed.ramp (Bin.Signed.sub.nat0.fast (reinterpret.unsigned x) (modulus \into \Nat0.Fast))
        \add (modulus \into \Nat0.Fast)
        = Bin.Signed.ramp
            (\negate (Bin.Signed.sub.nat0.fast (reinterpret.unsigned x) (modulus \into \Nat0.Fast)))
          \add reinterpret.unsigned x).
    {
      mutatis mutandis (Bin.Signed -> \Integer), (\Nat0.Fast -> \Nat0) in |- *.
      ipso (Integer.Law.difference.nat0.specification _ _).
    }
    leibniz &e in &sp.
    leibniz
      -> (Bin.Signed.Law.negation.negative &p),
      -> (Bin.Signed.Law.ramp.negative &p),
      -> (Bin.Signed.Law.ramp.positive &p)
      in &sp.
    match (Nat0.Fast.Law.addition.identity (modulus \into \Nat0.Fast)) with | left _ end.
    leibniz &left in &sp.
    match (Ordered.trichotomy (p \into \Nat0.Fast) (half \into \Nat0.Fast)) with
    | below | rest end.
    + unfold Nat0.Fast.LessThanOrEqualTo in |- *.
      disj _, &below.
    + match &rest with | same | above end.
      * unfold Nat0.Fast.LessThanOrEqualTo in |- *.
        disj &same, _.
      * lemma double : ((half \into \Nat0.Fast) \add (half \into \Nat0.Fast) = (modulus \into \Nat0.Fast)).
        {
          ipso Law1.half_doubling.
        }
        lemma total
          : ((half \into \Nat0.Fast) \add (half \into \Nat0.Fast)
            < (p \into \Nat0.Fast) \add reinterpret.unsigned &x)%nat0_fast.
        {
          lemma step
            : ((half \into \Nat0.Fast) \add (half \into \Nat0.Fast)
              < (half \into \Nat0.Fast) \add (p \into \Nat0.Fast))%nat0_fast.
          {
            mutatis mutandis (\Nat0.Fast -> \Nat0) in &above |- *.
            ipso (Nat0.Law.addition.order.strict.monotonicity _ _ _ &above).
          }
          lemma widen
            : ((half \into \Nat0.Fast) \add (p \into \Nat0.Fast)
              <= (p \into \Nat0.Fast) \add reinterpret.unsigned &x)%nat0_fast.
          {
            leibniz (Nat0.Fast.Law.addition.commutativity (half \into \Nat0.Fast) (p \into \Nat0.Fast)) in |- *.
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

End conversion2. (* Signed.Model.Law.conversion *)

Module interpretation2. (* Signed.Model.Law.interpretation *)

Module bin. (* Signed.Model.Law.interpretation.bin *)

Module signed. (* Signed.Model.Law.interpretation.bin.signed *)

(* Signed.Model.Law.interpretation.bin.signed.nonnegative *)
Lemma nonnegative
  : \forall (n : \Nat0.Fast),
      interpret.bin.signed (n \into Bin.Signed)
      = interpret.nat0.fast n.
Proof.
  intros n.
  lemma nothing : \negate interpret.nat0.fast 0%nat0_fast = Zero.
  {
    unfold interpret.nat0.fast in |- *.
    match (addition.inverse Zero) with | _ right end.
    match (addition.identity (\negate Zero)) with | left _ end.
    ipso (trans (symm &left), &right).
  }
  match &n with | Zero | Positive p end.
  - match (addition.identity (interpret.nat0.fast 0%nat0_fast)) with | _ right end.
    leibniz (symm &nothing) in &right.
    ipso &right.
  - match (addition.identity (interpret.nat0.fast (&p \into \Nat0.Fast))) with
    | _ right end.
    leibniz (symm &nothing) in &right.
    ipso &right.
Qed.

(* Signed.Model.Law.interpretation.bin.signed.negative *)
Lemma negative
  : \forall (p : \Nat.Fast),
      interpret.bin.signed (Bin.Signed.Negative p) = \negate interpret.nat.fast p.
Proof.
  intros p.
  lemma nothing : interpret.nat0.fast 0%nat0_fast = Zero.
  {
    quod idem est.
  }
  match (addition.identity (\negate interpret.nat.fast &p)) with | left _ end.
  leibniz (symm &nothing) in &left.
  ipso &left.
Qed.

End signed. (* Signed.Model.Law.interpretation.bin.signed *)

End bin. (* Signed.Model.Law.interpretation.bin *)

Module retraction. (* Signed.Model.Law.interpretation.retraction *)

(* Signed.Model.Law.interpretation.retraction.nonnegative *)
Theorem nonnegative
  : \forall (n : \Nat0.Fast),
      (n < (half \into \Nat0.Fast))%nat0_fast
      -> (interpret.bin.signed (n \into Bin.Signed) \into Bin.Signed)
        = (n \into Bin.Signed).
Proof.
  intros n h.
  lemma under : ((half \into \Nat0.Fast) < (modulus \into \Nat0.Fast))%nat0_fast.
  {
    ipso Law1.half_boundedness.
  }
  lemma value : reinterpret.unsigned (interpret.nat0.fast &n) = &n.
  {
    leibniz (reinterpretation.reduction &n) in |- *.
    let proof bound := Nat0.Fast.Law.order.strict.transitivity &h &under.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in &bound |- *.
    ipso (Nat0.Law.modulo.identity _ _ &bound).
  }
  lemma sign : bit.sign (interpret.nat0.fast &n) = 0%bit.
  {
    match (bit.sign (interpret.nat0.fast &n)) with | Zero | One end |- s.
    - quod idem est.
    - let proof big := reinterpretation.sign.set _ &s.
      leibniz &value in &big.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in &big, &h.
      ex
        (Nat0.Law.order.strict.irreflexivity _
          (Closure.Reflexive.Law.left.absorption &big &h))
        quodlibet.
  }
  leibniz (interpretation2.bin.signed.nonnegative &n) in |- *.
  leibniz (conversion1.into.bin.signed.specification (interpret.nat0.fast &n)) in |- *.
  leibniz
    -> &value,
    -> &sign
    in |- *.
  match &n with | Zero | Positive p end; quod idem est.
Qed.

(* Signed.Model.Law.interpretation.retraction.negative *)
Theorem negative
  : \forall (p : \Nat.Fast),
      ((p \into \Nat0.Fast) <= (half \into \Nat0.Fast))%nat0_fast
      -> (interpret.bin.signed (Bin.Signed.Negative p) \into Bin.Signed)
        = Bin.Signed.Negative p.
Proof.
  intros p h.
  leibniz (interpretation2.bin.signed.negative &p) in |- *.
  lemma under : ((half \into \Nat0.Fast) < (modulus \into \Nat0.Fast))%nat0_fast.
  {
    ipso Law1.half_boundedness.
  }
  lemma below : ((p \into \Nat0.Fast) < (modulus \into \Nat0.Fast))%nat0_fast.
  {
    match &h with | same | smaller end.
    - leibniz &same in |- *.
      ipso &under.
    - ipso (Nat0.Fast.Law.order.strict.transitivity &smaller &under).
  }
  let proof pbelow := &below.
  match &below with | k ek end.
  leibniz (symm (Nat0.Fast.Law.conversion.from.nat.fast.computation &k)) in &ek.
  lemma kbelow : ((k \into \Nat0.Fast) < (modulus \into \Nat0.Fast))%nat0_fast.
  {
    unfold Nat0.Fast.LessThan in |- *.
    exists &p.
    leibniz (symm (Nat0.Fast.Law.conversion.from.nat.fast.computation &p)) in |- *.
    leibniz (Nat0.Fast.Law.addition.commutativity (k \into \Nat0.Fast) (p \into \Nat0.Fast)) in |- *.
    ipso &ek.
  }
  lemma valuek : reinterpret.unsigned (interpret.nat.fast &k) = (k \into \Nat0.Fast).
  {
    lemma through : interpret.nat.fast &k = interpret.nat0.fast (k \into \Nat0.Fast).
    {
      quod idem est.
    }
    leibniz
      -> &through,
      -> (reinterpretation.reduction (k \into \Nat0.Fast))
      in |- *.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in &kbelow |- *.
    ipso (Nat0.Law.modulo.identity _ _ &kbelow).
  }
  lemma valuep : reinterpret.unsigned (interpret.nat.fast &p) = (p \into \Nat0.Fast).
  {
    lemma through : interpret.nat.fast &p = interpret.nat0.fast (p \into \Nat0.Fast).
    {
      quod idem est.
    }
    leibniz
      -> &through,
      -> (reinterpretation.reduction (p \into \Nat0.Fast))
      in |- *.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in &pbelow |- *.
    ipso (Nat0.Law.modulo.identity _ _ &pbelow).
  }
  lemma sum : interpret.nat.fast &k \add interpret.nat.fast &p = Zero.
  {
    lemma facto
      : reinterpret.unsigned (interpret.nat.fast &k \add interpret.nat.fast &p)
        = reinterpret.unsigned Zero.
    {
      leibniz
        -> (reinterpretation.addition (interpret.nat.fast &k) (interpret.nat.fast &p)),
        -> &valuek,
        -> &valuep,
        -> reinterpretation.zero,
        -> (Nat0.Fast.Law.addition.commutativity (k \into \Nat0.Fast) (p \into \Nat0.Fast)),
        -> &ek
        in |- *.
      ipso Law1.modulus_remainder.
    }
    ipso (reinterpretation.injectivity &facto).
  }
  lemma complement : \negate interpret.nat.fast &p = interpret.nat.fast &k.
  {
    match (addition.identity (\negate interpret.nat.fast &p)) with | left _ end.
    match (addition.inverse (interpret.nat.fast &p)) with | _ right end.
    match (addition.identity (interpret.nat.fast &k)) with | _ right' end.
    leibniz?
      &left,
      &sum,
      (addition.associativity (interpret.nat.fast &k) (interpret.nat.fast &p)
        (\negate interpret.nat.fast &p)),
      &right,
      &right'
      in |- *.
    quod idem est.
  }
  leibniz &complement in |- *.
  lemma double : ((half \into \Nat0.Fast) \add (half \into \Nat0.Fast) = (modulus \into \Nat0.Fast)).
  {
    ipso Law1.half_doubling.
  }
  lemma sign : bit.sign (interpret.nat.fast &k) = 1%bit.
  {
    match (bit.sign (interpret.nat.fast &k)) with | Zero | One end |- s.
    - let proof small := reinterpretation.sign.clear _ &s.
      leibniz &valuek in &small.
      lemma total
        : ((p \into \Nat0.Fast) \add (k \into \Nat0.Fast)
          < (half \into \Nat0.Fast) \add (half \into \Nat0.Fast))%nat0_fast.
      {
        lemma step
          : ((p \into \Nat0.Fast) \add (k \into \Nat0.Fast)
            < (p \into \Nat0.Fast) \add (half \into \Nat0.Fast))%nat0_fast.
        {
          mutatis mutandis (\Nat0.Fast -> \Nat0) in &small |- *.
          ipso (Nat0.Law.addition.order.strict.monotonicity _ _ _ &small).
        }
        lemma widen
          : ((p \into \Nat0.Fast) \add (half \into \Nat0.Fast)
            <= (half \into \Nat0.Fast) \add (half \into \Nat0.Fast))%nat0_fast.
        {
          leibniz (Nat0.Fast.Law.addition.commutativity (p \into \Nat0.Fast) (half \into \Nat0.Fast)) in |- *.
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
    : ((modulus \into \Nat0.Fast) \mul (1%bit \into \Nat0.Fast) = (modulus \into \Nat0.Fast))%nat0_fast.
  {
    ipso Law1.modulus_unit.
  }
  lemma swap : ((k \into \Nat0.Fast) \add (p \into \Nat0.Fast) = 0 \add (modulus \into \Nat0.Fast))%nat0_fast.
  {
    match (Nat0.Fast.Law.addition.identity (modulus \into \Nat0.Fast)) with | left _ end.
    leibniz
      -> (Nat0.Fast.Law.addition.commutativity (k \into \Nat0.Fast) (p \into \Nat0.Fast)),
      -> &ek,
      -> &left
      in |- *.
    quod idem est.
  }
  leibniz (conversion1.into.bin.signed.specification (interpret.nat.fast &k)) in |- *.
  leibniz
    -> &valuek,
    -> &sign,
    -> &whole,
    -> (conversion1.difference_nat0_invariance _ _ _ _ &swap)
    in |- *.
  quod idem est.
Qed.

End retraction. (* Signed.Model.Law.interpretation.retraction *)

Module modulo. (* Signed.Model.Law.interpretation.modulo *)

(* A remainder by a divisor no larger than [half] fits the width. *)
(* Signed.Model.Law.interpretation.modulo.remainder_fitting *)
#[local]
Lemma remainder_fitting
  : \forall (x : T) (d : \Nat.Fast),
      ((d \into \Nat0.Fast) <= (half \into \Nat0.Fast))%nat0_fast
      -> (interpret.bin.signed ((x \into Bin.Signed) \modulo d) \into Bin.Signed)
        = ((x \into Bin.Signed) \modulo d).
Proof.
  intros x d h.
  lemma origin : (interpret.bin.signed 0%b \into Bin.Signed) = 0%b.
  {
    lemma nothing : (0 < (half \into \Nat0.Fast))%nat0_fast.
    {
      unfold Nat0.Fast.LessThan in |- *.
      exists half.
      quod idem est.
    }
    let proof r := interpretation2.retraction.nonnegative 0%nat0_fast &nothing.
    ipso &r.
  }
  lemma under : \forall (n : \Nat0.Fast), ((n \modulo &d) < (half \into \Nat0.Fast))%nat0_fast.
  {
    intros n.
    lemma smaller : ((&n \modulo &d) < (&d \into \Nat0.Fast))%nat0_fast.
    {
      mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
      ipso (Nat0.Law.division.remainder.boundedness _ _).
    }
    ipso (Closure.Reflexive.Law.right.absorption &smaller &h).
  }
  match (&x \into Bin.Signed) with | Negative p | Zero | Positive p end |- t.
  - lemma unfolded
      : (Bin.Signed.Negative &p \modulo &d)
        = \negate ((((p \into \Nat0.Fast) \modulo &d) \into Bin.Signed)).
    {
      quod idem est.
    }
    leibniz &unfolded in |- *.
    let proof b := &under (p \into \Nat0.Fast).
    match (((p \into \Nat0.Fast) \modulo &d)) with | Zero | Positive q end |- f.
    + ipso &origin.
    + lemma bounded : ((q \into \Nat0.Fast) <= (half \into \Nat0.Fast))%nat0_fast.
      {
        unfold Nat0.Fast.LessThanOrEqualTo in |- *.
        disj _, &b.
      }
      ipso (interpretation2.retraction.negative &q &bounded).
  - ipso &origin.
  - ipso (interpretation2.retraction.nonnegative ((p \into \Nat0.Fast) \modulo &d) (&under (p \into \Nat0.Fast))).
Qed.

End modulo. (* Signed.Model.Law.interpretation.modulo *)

Module bits. (* Signed.Model.Law.interpretation.bits *)

(* Signed.Model.Law.interpretation.bits.section *)
Theorem section : \forall (x : T), interpret.bits (represent.bits x) = x.
Proof.
  intros x.
  match &x with | introduction a end.
  quod idem est.
Qed.

End bits. (* Signed.Model.Law.interpretation.bits *)

Module backward. (* Signed.Model.Law.interpretation.backward *)

(* Signed.Model.Law.interpretation.backward.specification *)
Theorem specification
  : \forall (z : Bin.Signed),
      interpret.bin.signed z
      = interpret.nat0.fast (Bin.Signed.ramp z)
          \add (\negate (interpret.nat0.fast (Bin.Signed.ramp (\negate z)))).
Proof.
  intro z.
  quod idem est.
Qed.

End backward. (* Signed.Model.Law.interpretation.backward *)

End interpretation2. (* Signed.Model.Law.interpretation *)

Module conversion3. (* Signed.Model.Law.conversion *)

Module division. (* Signed.Model.Law.conversion.division *)

(* Signed.Model.Law.conversion.division.positive *)
Theorem positive
  : \forall (x : T) (y : T) (d : \Nat.Fast),
      (y \into Bin.Signed) = (d \into Bin.Signed)
      -> (\into Bin.Signed) \map (x \div y) = Some ((x \into Bin.Signed) \div d).
Proof.
  intros x y d e.
  leibniz (Bin.Signed.Law.conversion.from.nat.fast.computation &d) in &e.
  lemma origin : (interpret.bin.signed 0%b \into Bin.Signed) = 0%b.
  {
    lemma nothing : (0 < (half \into \Nat0.Fast))%nat0_fast.
    {
      unfold Nat0.Fast.LessThan in |- *.
      exists half.
      quod idem est.
    }
    let proof r := interpretation2.retraction.nonnegative 0%nat0_fast &nothing.
    ipso &r.
  }
  lemma fits
    : (interpret.bin.signed ((x \into Bin.Signed) \div &d) \into Bin.Signed)
      = ((x \into Bin.Signed) \div &d).
  {
    match (&x \into Bin.Signed) with | Negative p | Zero | Positive p end |- t.
    - let proof r := conversion2.boundedness.negative &x &p &t.
      lemma b : (((p \into \Nat0.Fast) \div &d) <= (p \into \Nat0.Fast))%nat0_fast.
      {
        mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
        ipso (Nat0.Law.division.quotient.boundedness _ _).
      }
      lemma unfolded
        : (Bin.Signed.Negative &p \div &d)
          = \negate ((((p \into \Nat0.Fast) \div &d) \into Bin.Signed)).
      {
        quod idem est.
      }
      leibniz &unfolded in |- *.
      match (((p \into \Nat0.Fast) \div &d)) with | Zero | Positive q end |- f.
      + ipso &origin.
      + lemma bounded : ((q \into \Nat0.Fast) <= (half \into \Nat0.Fast))%nat0_fast.
        {
          match &r with | same | smaller end.
          - leibniz &same in &b.
            ipso &b.
          - unfold Nat0.Fast.LessThanOrEqualTo in |- *.
            ipso (_ \disj (Closure.Reflexive.Law.left.absorption &b &smaller)).
        }
        ipso (interpretation2.retraction.negative &q &bounded).
    - ipso &origin.
    - let proof r := conversion2.boundedness.positive &x &p &t.
      lemma b : (((p \into \Nat0.Fast) \div &d) <= (p \into \Nat0.Fast))%nat0_fast.
      {
        mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
        ipso (Nat0.Law.division.quotient.boundedness _ _).
      }
      ipso
        (interpretation2.retraction.nonnegative ((p \into \Nat0.Fast) \div &d)
          (Closure.Reflexive.Law.left.absorption &b &r)).
  }
  lemma facto
    : (\into Bin.Signed) \map (divide &x &y) = Some ((x \into Bin.Signed) \div d).
  {
    unfold divide in |- *.
    leibniz &e in |- *.
    apply \iota-reduction to |- *.
    leibniz
      -> (Option.Law.mapping.some (\into Bin.Signed)
            (interpret.bin.signed ((x \into Bin.Signed) \div &d))),
      -> &fits
      in |- *.
    quod idem est.
  }
  ipso facto.
Qed.

(* Signed.Model.Law.conversion.division.negative *)
Theorem negative
  : \forall (x : T) (y : T) (d : \Nat.Fast),
      (y \into Bin.Signed) = Bin.Signed.Negative d
      -> \neg ((x \into Bin.Signed) = (Bin.Signed.Negative half)
        \Conjunction d = 1%nat_fast)
      -> (\into Bin.Signed) \map (x \div y) = Some (\negate ((x \into Bin.Signed) \div d)).
Proof.
  intros x y d e h.
  lemma origin : (interpret.bin.signed 0%b \into Bin.Signed) = 0%b.
  {
    lemma nothing : (0 < (half \into \Nat0.Fast))%nat0_fast.
    {
      unfold Nat0.Fast.LessThan in |- *.
      exists half.
      quod idem est.
    }
    let proof r := interpretation2.retraction.nonnegative 0%nat0_fast &nothing.
    ipso &r.
  }
  lemma fits
    : (interpret.bin.signed (\negate ((x \into Bin.Signed) \div &d)) \into Bin.Signed)
      = (\negate ((x \into Bin.Signed) \div &d)).
  {
    match (&x \into Bin.Signed) with | Negative p | Zero | Positive p end |- t.
    - let proof r := conversion2.boundedness.negative &x &p &t.
      lemma below : (((p \into \Nat0.Fast) \div &d) < (half \into \Nat0.Fast))%nat0_fast.
      {
        match &r with | same | smaller end.
        - match &d with | Unity | AppendZero d' | AppendOne d' end.
          + let proof g := congru (\into Option \Nat.Fast), &same.
            let proof k := Option.Law.some.injectivity &g.
            leibniz &k in &h.
            ex
              (&h
                ((refl (Bin.Signed.Negative half)) \conj
                  (refl Nat.Fast.Unity)))
              quodlibet.
          + lemma differ : \neg (((&d' :: 0)%nat_fast \into \Nat) = Nat.One).
            {
              intro k.
              lemma both
                : ((&d' :: 0)%nat_fast \into \Nat)
                  = (1%nat_fast \into \Nat).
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
          + lemma differ : \neg (((&d' :: 1)%nat_fast \into \Nat) = Nat.One).
            {
              intro k.
              lemma both
                : ((&d' :: 1)%nat_fast \into \Nat)
                  = (1%nat_fast \into \Nat).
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
          = \negate ((((p \into \Nat0.Fast) \div &d) \into Bin.Signed)).
      {
        quod idem est.
      }
      leibniz &unfolded in |- *.
      lemma involution
        : (\negate)
            (\negate ((((p \into \Nat0.Fast) \div &d) \into Bin.Signed)))
          = (((p \into \Nat0.Fast) \div &d) \into Bin.Signed).
      {
        mutatis mutandis (Bin.Signed -> \Integer), (\Nat0.Fast -> \Nat0) in |- *.
        ipso (Integer.Law.negation.involution _).
      }
      leibniz &involution in |- *.
      ipso (interpretation2.retraction.nonnegative ((p \into \Nat0.Fast) \div &d) &below).
    - ipso &origin.
    - let proof r := conversion2.boundedness.positive &x &p &t.
      lemma b : (((p \into \Nat0.Fast) \div &d) <= (p \into \Nat0.Fast))%nat0_fast.
      {
        mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
        ipso (Nat0.Law.division.quotient.boundedness _ _).
      }
      lemma unfolded
        : (Bin.Signed.Positive &p \div &d)
          = (((p \into \Nat0.Fast) \div &d) \into Bin.Signed).
      {
        quod idem est.
      }
      leibniz &unfolded in |- *.
      match (((p \into \Nat0.Fast) \div &d)) with | Zero | Positive q end |- f.
      + ipso &origin.
      + lemma bounded : ((q \into \Nat0.Fast) <= (half \into \Nat0.Fast))%nat0_fast.
        {
          unfold Nat0.Fast.LessThanOrEqualTo in |- *.
          ipso (_ \disj (Closure.Reflexive.Law.left.absorption &b &r)).
        }
        ipso (interpretation2.retraction.negative &q &bounded).
  }
  lemma facto
    : (\into Bin.Signed) \map (divide &x &y) = Some (\negate ((x \into Bin.Signed) \div d)).
  {
    unfold divide in |- *.
    leibniz &e in |- *.
    apply \iota-reduction to |- *.
    leibniz
      -> (Option.Law.mapping.some (\into Bin.Signed)
            (interpret.bin.signed (\negate ((x \into Bin.Signed) \div &d)))),
      -> &fits
      in |- *.
    quod idem est.
  }
  ipso facto.
Qed.

End division. (* Signed.Model.Law.conversion.division *)

Module modulo. (* Signed.Model.Law.conversion.modulo *)

(* Signed.Model.Law.conversion.modulo.positive *)
Theorem positive
  : \forall (x : T) (y : T) (d : \Nat.Fast),
      (y \into Bin.Signed) = (d \into Bin.Signed)
      -> (\into Bin.Signed) \map (x \modulo y) = Some ((x \into Bin.Signed) \modulo d).
Proof.
  intros x y d e.
  let proof r := conversion2.boundedness.positive &y &d &e.
  leibniz (Bin.Signed.Law.conversion.from.nat.fast.computation &d) in &e.
  lemma bounded : ((d \into \Nat0.Fast) <= (half \into \Nat0.Fast))%nat0_fast.
  {
    unfold Nat0.Fast.LessThanOrEqualTo in |- *.
    disj _, &r.
  }
  lemma facto
    : (\into Bin.Signed) \map (modulo &x &y) = Some ((x \into Bin.Signed) \modulo d).
  {
    unfold modulo in |- *.
    leibniz &e in |- *.
    apply \iota-reduction to |- *.
    leibniz
      -> (Option.Law.mapping.some (\into Bin.Signed)
            (interpret.bin.signed ((x \into Bin.Signed) \modulo &d))),
      -> (interpretation2.modulo.remainder_fitting &x &d &bounded)
      in |- *.
    quod idem est.
  }
  ipso facto.
Qed.

(* Signed.Model.Law.conversion.modulo.negative *)
Theorem negative
  : \forall (x : T) (y : T) (d : \Nat.Fast),
      (y \into Bin.Signed) = Bin.Signed.Negative d
      -> (\into Bin.Signed) \map (x \modulo y) = Some ((x \into Bin.Signed) \modulo d).
Proof.
  intros x y d e.
  lemma facto
    : (\into Bin.Signed) \map (modulo &x &y) = Some ((x \into Bin.Signed) \modulo d).
  {
    unfold modulo in |- *.
    leibniz &e in |- *.
    apply \iota-reduction to |- *.
    leibniz
      -> (Option.Law.mapping.some (\into Bin.Signed)
            (interpret.bin.signed ((x \into Bin.Signed) \modulo &d))),
      -> (interpretation2.modulo.remainder_fitting &x &d (conversion2.boundedness.negative &y &d &e))
      in |- *.
    quod idem est.
  }
  ipso facto.
Qed.

End modulo. (* Signed.Model.Law.conversion.modulo *)

Module comparison. (* Signed.Model.Law.conversion.comparison *)

(* Signed.Model.Law.conversion.comparison.equality *)
Theorem equality
  : \forall (x : T) (y : T),
      equal_to x y = ((x \into Bin.Signed) == (y \into Bin.Signed)).
Proof.
  intros x y.
  quod idem est.
Qed.

(* Signed.Model.Law.conversion.comparison.strict *)
Theorem strict
  : \forall (x : T) (y : T),
      less_than x y = ((x \into Bin.Signed) \precedes (y \into Bin.Signed)).
Proof.
  intros x y.
  quod idem est.
Qed.

End comparison. (* Signed.Model.Law.conversion.comparison *)

Module forward. (* Signed.Model.Law.conversion.forward *)

(* Signed.Model.Law.conversion.forward.specification *)
Theorem specification
  : \forall (x : T),
      (x \into Bin.Signed)
      = Bin.Signed.sub.nat0.fast (reinterpret.unsigned x)
          ((modulus \into \Nat0.Fast) \mul ((bit.sign x) \into \Nat0.Fast)).
Proof.
  intro x.
  quod idem est.
Qed.

End forward. (* Signed.Model.Law.conversion.forward *)

End conversion3. (* Signed.Model.Law.conversion *)

Module conversion := conversion1 <+ conversion2 <+ conversion3. (* Signed.Model.Law.conversion *)

Module interpretation := interpretation1 <+ interpretation2. (* Signed.Model.Law.interpretation *)

Module equality. (* Signed.Model.Law.equality *)

(* Signed.Model.Law.equality.reflection *)
Theorem reflection : \forall (x : T) (y : T), equal_to x y = true \Biconditional x = y.
Proof.
  intros x y.
  leibniz (conversion.comparison.equality &x &y) in |- *.
  let proof r
    := Setoid.Decidable.reflection (&x \into Bin.Signed) (&y \into Bin.Signed).
  divide et impera.
  - intro c.
    ipso (conversion.injectivity (modus aequans &r, &c)).
  - intro e.
    ipso (modus aequans &r, (congru (\into Bin.Signed), &e)).
Qed.

End equality. (* Signed.Model.Law.equality *)

Module order. (* Signed.Model.Law.order *)

Module strict. (* Signed.Model.Law.order.strict *)

(* Signed.Model.Law.order.strict.specification *)
Theorem specification
  : \forall (x : T) (y : T),
      LessThan x y
      \Biconditional Bin.Signed.LessThan (x \into Bin.Signed) (y \into Bin.Signed).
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
  intro h.
  let proof g := modus aequans (order.strict.specification &x &x), &h.
  ex (Bin.Signed.Law.order.strict.irreflexivity (&x \into Bin.Signed) &g) quodlibet.
Qed.

(* Signed.Model.Law.order.strict.trichotomy *)
Theorem trichotomy : \forall (x : T) (y : T), (x < y) \Disjunction (x = y) \Disjunction (y < x).
Proof.
  intros x y.
  let proof t
    := Bin.Signed.Law.order.strict.trichotomy
      (&x \into Bin.Signed) (&y \into Bin.Signed).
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
  let proof r := Ordered.reflection (&x \into Bin.Signed) (&y \into Bin.Signed).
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
      (\pi_1 (add.avec.overflow x y))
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
      (\pi_1 (sub.avec.overflow x y))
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
      mul.avec.overflow x y
      = (match
        (((x \into Bin.Signed) \mul (y \into Bin.Signed))
          <=> (Min \into Bin.Signed))
        with
         | Comparison.Less    => 1%bit
         | Comparison.Equal   => 0%bit
         | Comparison.Greater =>
            match
              (((x \into Bin.Signed) \mul (y \into Bin.Signed))
                <=> (Max \into Bin.Signed))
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
Theorem specification : (Min \into Bin.Signed) = Bin.Signed.Negative half.
Proof.
  lemma value : reinterpret.unsigned Min = (half \into \Nat0.Fast).
  {
    let proof read
      : W.represent.nat0.fast (W.interpret.nat0.fast (half \into \Nat0.Fast))
        = ((half \into \Nat0.Fast) \modulo modulus)
      := W.Law.representation.reduction (half \into \Nat0.Fast).
    leibniz
      (Modular.Law.remainder.identity (half \into \Nat0.Fast) modulus Law1.half_boundedness)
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
  leibniz (conversion.into.bin.signed.specification Min) in |- *.
  leibniz
    -> &value,
    -> &top,
    -> Law1.modulus_unit
    in |- *.
  ipso
    (conversion.difference_nat0_invariance
      (half \into \Nat0.Fast) (modulus \into \Nat0.Fast)
      0%nat0_fast (half \into \Nat0.Fast) Law1.half_doubling).
Qed.

(* Signed.Model.Law.minimum.negation *)
Theorem negation : \negate Min = Min.
Proof.
  lemma value : reinterpret.unsigned Min = (half \into \Nat0.Fast).
  {
    let proof read
      : W.represent.nat0.fast (W.interpret.nat0.fast (half \into \Nat0.Fast))
        = ((half \into \Nat0.Fast) \modulo modulus)
      := W.Law.representation.reduction (half \into \Nat0.Fast).
    leibniz
      (Modular.Law.remainder.identity (half \into \Nat0.Fast) modulus Law1.half_boundedness)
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
  : (Max \into Bin.Signed)
    = Bin.Signed.sub.nat0.fast
        (Nat0.Fast.sub.saturating (half \into \Nat0.Fast) 1%nat0_fast) 0%nat0_fast.
Proof.
  match (Modular.Law.predecessor.specification half) with | below sum end.
  lemma value
    : reinterpret.unsigned Max
      = Nat0.Fast.sub.saturating (half \into \Nat0.Fast) 1%nat0_fast.
  {
    let proof read
      : W.represent.nat0.fast
          (W.interpret.nat0.fast
            (Nat0.Fast.sub.saturating (half \into \Nat0.Fast) 1%nat0_fast))
        = (Nat0.Fast.sub.saturating (half \into \Nat0.Fast) 1 \modulo modulus)%nat0_fast
      := W.Law.representation.reduction
          (Nat0.Fast.sub.saturating (half \into \Nat0.Fast) 1%nat0_fast).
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
  leibniz (conversion.into.bin.signed.specification Max) in |- *.
  leibniz
    -> &value,
    -> &clear
    in |- *.
  quod idem est.
Qed.

(* Signed.Model.Law.maximum.specification *)
Theorem specification : ((Max \into Bin.Signed) \add 1 = (half \into Bin.Signed))%b.
Proof.
  match (Modular.Law.predecessor.specification half) with | below sum end.
  let proof joined
    := conversion.difference_nat0_additivity
        (Nat0.Fast.sub.saturating (half \into \Nat0.Fast) 1%nat0_fast) 0%nat0_fast
        1%nat0_fast 0%nat0_fast.
  leibniz &sum in &joined.
  leibniz maximum.reading in |- *.
  ipso &joined.
Qed.

(* Signed.Model.Law.maximum.positivity *)
Theorem positivity : (0 < (Max \into Bin.Signed))%b.
Proof.
  match (Modular.Law.predecessor.specification half) with | below sum end.
  leibniz maximum.reading in |- *.
  match (Nat0.Fast.sub.saturating (half \into \Nat0.Fast) 1%nat0_fast) with
  | Zero | Positive q end |- e.
  - let proof one
      : (1 < (half \into \Nat0.Fast))%nat0_fast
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
Theorem specification : (One \into Bin.Signed) = 1%b.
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
  leibniz (conversion.into.bin.signed.specification One) in |- *.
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
  : ((modulus \into Bin.Signed) = (half \into Bin.Signed) \add (half \into Bin.Signed)).
Proof.
  ipso (congru (\into Bin.Signed), W.Law.modulus.specification).
Qed.

(* Signed.Model.Law.modulus.wrapping *)
Theorem wrapping : interpret.bin.signed (modulus \into Bin.Signed) = Zero.
Proof.
  lemma vanishing : interpret.nat0.fast (modulus \into \Nat0.Fast) = Zero.
  {
    lemma facto
      : reinterpret.unsigned (interpret.nat0.fast (modulus \into \Nat0.Fast))
        = reinterpret.unsigned Zero.
    {
      leibniz
        -> (reinterpretation.reduction (modulus \into \Nat0.Fast)),
        -> reinterpretation.zero
        in |- *.
      ipso Law1.modulus_remainder.
    }
    ipso (reinterpretation.injectivity &facto).
  }
  let proof through := interpretation.bin.signed.nonnegative (modulus \into \Nat0.Fast).
  leibniz &vanishing in &through.
  ipso &through.
Qed.

End modulus. (* Signed.Model.Law.modulus *)

Module beyond. (* Signed.Model.Law.beyond *)

(* Signed.Model.Law.beyond.specification *)
Theorem specification
  : ((beyond \into Bin.Signed) = (modulus \into Bin.Signed) \add (half \into Bin.Signed)).
Proof.
  ipso (congru (\into Bin.Signed), W.Law.beyond.specification).
Qed.

End beyond. (* Signed.Model.Law.beyond *)

(* A value is fixed by its [Bin.Signed] reading. *)
(* Signed.Model.Law.injectivity *)
Lemma injectivity
  : \forall {x : T} {y : T},
      (x \into Bin.Signed) = (y \into Bin.Signed) -> x = y.
Proof.
  intros x y e.
  leibniz?
    (interpretation.section &x),
    (interpretation.section &y),
    &e
    in |- *.
  quod idem est.
Qed.

(* The least value is at most the greatest. *)
(* Signed.Model.Law.ordered *)
Lemma ordered : (Bin.Signed.Negative half <= (Max \into Bin.Signed))%b.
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
      interpret.nat0.fast (m \mul n)
      = interpret.nat0.fast m \mul interpret.nat0.fast n.
Proof.
  intros m n.
  lemma facto
    : reinterpret.unsigned (interpret.nat0.fast (m \mul n))
      = reinterpret.unsigned (interpret.nat0.fast m \mul interpret.nat0.fast n).
  {
    leibniz
      -> (reinterpretation.reduction (&m \mul &n)),
      -> (reinterpretation.multiplication (interpret.nat0.fast &m) (interpret.nat0.fast &n)),
      -> (reinterpretation.reduction &m),
      -> (reinterpretation.reduction &n)
      in |- *.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    leibniz
      -> (Nat0.Law.modulo.product.left.absorption
        (&m \into \Nat0)
        ((&n \into \Nat0) \modulo (modulus \into \Nat))
        (modulus \into \Nat)),
      -> (Nat0.Law.modulo.product.right.absorption
        (&m \into \Nat0) (&n \into \Nat0)
        (modulus \into \Nat))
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
    (Bin.Signed.Negative half <= (x \into Bin.Signed)
      \Conjunction (x \into Bin.Signed) <= (Max \into Bin.Signed))%b.
Proof.
  intro x.
  match (&x \into Bin.Signed) with | p | | p end |- e.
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
    + lemma facto : (Bin.Signed.Positive p < (Max \into Bin.Signed) \add 1)%b.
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
  - lemma facto : (Min \into Bin.Signed) = (x \into Bin.Signed).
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
Theorem clear : \forall (x : T), bit.sign x = 0%bit -> (0 <= (x \into Bin.Signed))%b.
Proof.
  intros x s.
  leibniz
    -> (conversion.forward.specification &x),
    -> &s
    in |- *.
  lemma scaled : ((modulus \into \Nat0.Fast) \mul (0%bit \into \Nat0.Fast) = 0)%nat0_fast.
  {
    quod idem est.
  }
  leibniz &scaled in |- *.
  lemma facto
    : Bin.Signed.sub.nat0.fast (reinterpret.unsigned x) 0%nat0_fast
      = (reinterpret.unsigned x \into Bin.Signed).
  {
    match (reinterpret.unsigned &x) with | | p end; quod idem est.
  }
  leibniz &facto in |- *.
  mutatis mutandis (Bin.Signed -> \Integer) in |- *.
  ipso (Integer.Law.order.embedding.nonnegativity _).
Qed.

(* A set sign bit takes the modulus from an unsigned value below it. *)
(* Signed.Model.Law.sign.set *)
Theorem set : \forall (x : T), bit.sign x = 1%bit -> ((x \into Bin.Signed) < 0)%b.
Proof.
  intros x s.
  leibniz
    -> (conversion.forward.specification &x),
    -> &s
    in |- *.
  lemma whole
    : ((modulus \into \Nat0.Fast) \mul (1%bit \into \Nat0.Fast)
      = (modulus \into \Nat0.Fast))%nat0_fast.
  {
    match (Nat0.Fast.Law.multiplication.identity (modulus \into \Nat0.Fast)) with | _ r end.
    ipso &r.
  }
  leibniz &whole in |- *.
  lemma split
    : \forall (a : \Nat0.Fast) (b : \Nat0.Fast),
        Bin.Signed.sub.nat0.fast a b
        = ((a \into Bin.Signed)
          \add (\negate) (b \into Bin.Signed)).
  {
    intros a b.
    match &a with | | p end; match &b with | | q end;
      quod idem est.
  }
  leibniz (&split (reinterpret.unsigned &x) (modulus \into \Nat0.Fast)) in |- *.
  let proof bound := reinterpretation.boundedness &x.
  mutatis mutandis (Bin.Signed -> \Integer), (\Nat0.Fast -> \Nat0) in &bound |- *.
  let proof lifted := modus aequans (Integer.Law.order.embedding.preservation _ _), &bound.
  let proof shifted
    := Integer.Law.order.subtraction.left.monotonicity
      (modulus \into \Nat0.Fast \into \Nat0 \into \Integer) _ _ &lifted.
  leibniz
    (subtraction_vanishing
      (modulus \into \Nat0.Fast \into \Nat0 \into \Integer))
    in &shifted.
  ipso &shifted.
Qed.

End sign. (* Signed.Model.Law.sign *)

Module wrapping. (* Signed.Model.Law.wrapping *)

(* [Bin.Signed.add] is the difference of the summed positive parts and the
 * summed negative parts, and [interpret.bin.signed] carries a difference and
 * a sum over; what is left is regrouping the four parts.
 *)
(* Signed.Model.Law.wrapping.additivity *)
Theorem additivity
  : \forall (a : Bin.Signed) (b : Bin.Signed),
      interpret.bin.signed (a \add b)
      = interpret.bin.signed a \add interpret.bin.signed b.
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
    -> (interpretation.difference
      (Bin.Signed.ramp &a \add Bin.Signed.ramp &b)
      (Bin.Signed.ramp (\negate &a) \add Bin.Signed.ramp (\negate &b))),
    -> (reinterpretation.reduction.additivity (Bin.Signed.ramp &a) (Bin.Signed.ramp &b)),
    -> (reinterpretation.reduction.additivity (Bin.Signed.ramp (\negate &a))
      (Bin.Signed.ramp (\negate &b)))
    in |- *.
  leibniz
    (&inverted
      (interpret.nat0.fast (Bin.Signed.ramp (\negate &a)))
      (interpret.nat0.fast (Bin.Signed.ramp (\negate &b))))
    in |- *.
  leibniz
    -> (interpretation.backward.specification &a),
    -> (interpretation.backward.specification &b)
    in |- *.
  let pa := interpret.nat0.fast (Bin.Signed.ramp &a) in |- *.
  let pb := interpret.nat0.fast (Bin.Signed.ramp &b) in |- *.
  let na := (\negate interpret.nat0.fast (Bin.Signed.ramp (\negate &a))) in |- *.
  let nb := (\negate interpret.nat0.fast (Bin.Signed.ramp (\negate &b))) in |- *.
  leibniz?
    (addition.associativity &pa &pb (&na \add &nb)),
    (addition.associativity &pb &na &nb),
    (addition.commutativity &pb &na),
    (addition.associativity &na &pb &nb),
    (addition.associativity &pa &na (&pb \add &nb))
    in |- *.
  quod idem est.
Qed.

(* [interpret.bin.signed a] plus [interpret.bin.signed (\negate a)] is
 * [interpret.bin.signed 0], so the second is the inverse of the first.
 *)
(* Signed.Model.Law.wrapping.negation *)
Theorem negation
  : \forall (a : Bin.Signed),
      interpret.bin.signed (\negate a) = \negate interpret.bin.signed a.
Proof.
  intro a.
  lemma zero : interpret.bin.signed a \add interpret.bin.signed (\negate a) = Zero.
  {
    match (Bin.Signed.Law.addition.inverse &a) with | _ cancel end.
    leibniz?
      (wrapping.additivity &a (\negate &a)),
      &cancel,
      (interpretation.backward.specification 0%b)
      in |- *.
    lemma origin : interpret.nat0.fast (Bin.Signed.ramp 0%b) = Zero.
    {
      ipso reinterpretation.reduction.zero.
    }
    lemma negated_origin : interpret.nat0.fast (Bin.Signed.ramp (\negate 0%b)) = Zero.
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
  match (addition.identity (interpret.bin.signed (\negate &a))) with | left_identity _ end.
  match (addition.inverse (interpret.bin.signed &a)) with | left_inverse _ end.
  leibniz
    <- &left_identity,
    <- &left_inverse
    in |- *.
  leibniz
    -> (addition.associativity (\negate interpret.bin.signed &a) (interpret.bin.signed &a)
      (interpret.bin.signed (\negate &a))),
    -> &zero
    in |- *.
  match (addition.identity (\negate interpret.bin.signed &a)) with | _ right_identity end.
  ipso &right_identity.
Qed.

(* Signed.Model.Law.wrapping.summation *)
Theorem summation
  : \forall (x : T) (y : T),
      x \add y
      = interpret.bin.signed ((x \into Bin.Signed) \add (y \into Bin.Signed)).
Proof.
  intros x y.
  leibniz
    -> (wrapping.additivity (&x \into Bin.Signed) (&y \into Bin.Signed)),
    -> (interpretation.section &x),
    -> (interpretation.section &y)
    in |- *.
  quod idem est.
Qed.

(* Signed.Model.Law.wrapping.difference *)
Theorem difference
  : \forall (x : T) (y : T),
      x \sub y
      = interpret.bin.signed ((x \into Bin.Signed) \sub (y \into Bin.Signed)).
Proof.
  intros x y.
  leibniz (subtraction.specification &x &y) in |- *.
  lemma unfolded
    : ((&x \into Bin.Signed) \sub (&y \into Bin.Signed))
      = ((&x \into Bin.Signed) \add (\negate (&y \into Bin.Signed))).
  {
    quod idem est.
  }
  leibniz &unfolded in |- *.
  leibniz
    -> (wrapping.additivity (&x \into Bin.Signed) (\negate (&y \into Bin.Signed))),
    -> (wrapping.negation (&y \into Bin.Signed)),
    -> (interpretation.section &x),
    -> (interpretation.section &y)
    in |- *.
  quod idem est.
Qed.

(* By the signs of [a] and [b]: [interpret.bin.signed] of a positive [p] is
 * [interpret.nat0.fast p] and of a negative one its negation, [mul] takes
 * the signs out as [Bin.Signed.mul] does, and [interpret.nat0.fast] is
 * multiplicative.
 *)
(* Signed.Model.Law.wrapping.multiplicativity *)
Theorem multiplicativity
  : \forall (a : Bin.Signed) (b : Bin.Signed),
      interpret.bin.signed (a \mul b)
      = interpret.bin.signed a \mul interpret.bin.signed b.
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
        interpret.bin.signed (Bin.Signed.Positive p)
        = interpret.nat0.fast (p \into \Nat0.Fast).
  {
    intro p.
    leibniz (interpretation.backward.specification (Bin.Signed.Positive &p)) in |- *.
    lemma vanishing
      : interpret.nat0.fast (Bin.Signed.ramp (\negate (Bin.Signed.Positive &p))) = Zero.
    {
      ipso reinterpretation.reduction.zero.
    }
    leibniz
      -> &vanishing,
      -> &negated
      in |- *.
    match (addition.identity
      (interpret.nat0.fast (Bin.Signed.ramp (Bin.Signed.Positive &p)))) with
    | _ i
    end.
    ipso &i.
  }
  lemma negative
    : \forall (p : \Nat.Fast),
        interpret.bin.signed (Bin.Signed.Negative p)
        = \negate interpret.nat0.fast (p \into \Nat0.Fast).
  {
    intro p.
    leibniz (interpretation.backward.specification (Bin.Signed.Negative &p)) in |- *.
    lemma vanishing : interpret.nat0.fast (Bin.Signed.ramp (Bin.Signed.Negative &p)) = Zero.
    {
      ipso reinterpretation.reduction.zero.
    }
    leibniz &vanishing in |- *.
    match
      (addition.identity
        (\negate interpret.nat0.fast (Bin.Signed.ramp (\negate (Bin.Signed.Negative &p)))))
      with | i _ end.
    ipso &i.
  }
  lemma zero : interpret.bin.signed 0%b = Zero.
  {
    leibniz (interpretation.backward.specification 0%b) in |- *.
    lemma vanishing : interpret.nat0.fast (Bin.Signed.ramp 0%b) = Zero.
    {
      ipso reinterpretation.reduction.zero.
    }
    lemma vanished : interpret.nat0.fast (Bin.Signed.ramp (\negate 0%b)) = Zero.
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
        interpret.nat0.fast ((p \mul q) \into \Nat0.Fast)
        = interpret.nat0.fast (p \into \Nat0.Fast)
          \mul interpret.nat0.fast (q \into \Nat0.Fast).
  {
    intros p q.
    ipso (multiplicativity (&p \into \Nat0.Fast) (&q \into \Nat0.Fast)).
  }
  match &a with | p | | p end.
  - match &b with | q | | q end.
    + let proof e
        : interpret.bin.signed (Bin.Signed.Negative &p \mul Bin.Signed.Negative &q)
          = interpret.nat0.fast ((&p \mul &q) \into \Nat0.Fast)
        := &positive (&p \mul &q).
      leibniz
        -> &e,
        -> (&negative &p),
        -> (&negative &q),
        -> (multiplication.left.negation
          (interpret.nat0.fast (&p \into \Nat0.Fast))
          (\negate interpret.nat0.fast (&q \into \Nat0.Fast))),
        -> (multiplication.right.negation
          (interpret.nat0.fast (&p \into \Nat0.Fast))
          (interpret.nat0.fast (&q \into \Nat0.Fast))),
        -> (involution
          (interpret.nat0.fast (&p \into \Nat0.Fast)
            \mul interpret.nat0.fast (&q \into \Nat0.Fast))),
        -> (&product &p &q)
        in |- *.
      quod idem est.
    + match (Ring.Law.annihilativity (Bin.Signed.Negative &p)) with | _ annihilated end.
      match (multiplication.annihilativity (\negate interpret.nat0.fast (&p \into \Nat0.Fast)))
        with | _ r end.
      leibniz
        -> &annihilated,
        -> (&negative &p),
        -> &zero,
        -> &r
        in |- *.
      quod idem est.
    + let proof e
        : interpret.bin.signed (Bin.Signed.Negative &p \mul Bin.Signed.Positive &q)
          = \negate interpret.nat0.fast ((&p \mul &q) \into \Nat0.Fast)
        := &negative (&p \mul &q).
      leibniz
        -> &e,
        -> (&negative &p),
        -> (&positive &q),
        -> (multiplication.left.negation
          (interpret.nat0.fast (&p \into \Nat0.Fast))
          (interpret.nat0.fast (&q \into \Nat0.Fast))),
        -> (&product &p &q)
        in |- *.
      quod idem est.
  - match (Ring.Law.annihilativity &b) with | annihilated _ end.
    match (multiplication.annihilativity (interpret.bin.signed &b)) with | l _ end.
    leibniz
      -> &annihilated,
      -> &zero,
      -> &l
      in |- *.
    quod idem est.
  - match &b with | q | | q end.
    + let proof e
        : interpret.bin.signed (Bin.Signed.Positive &p \mul Bin.Signed.Negative &q)
          = \negate interpret.nat0.fast ((&p \mul &q) \into \Nat0.Fast)
        := &negative (&p \mul &q).
      leibniz
        -> &e,
        -> (&positive &p),
        -> (&negative &q),
        -> (multiplication.right.negation
          (interpret.nat0.fast (&p \into \Nat0.Fast))
          (interpret.nat0.fast (&q \into \Nat0.Fast))),
        -> (&product &p &q)
        in |- *.
      quod idem est.
    + match (Ring.Law.annihilativity (Bin.Signed.Positive &p)) with | _ annihilated end.
      match (multiplication.annihilativity (interpret.nat0.fast (&p \into \Nat0.Fast)))
        with | _ r end.
      leibniz
        -> &annihilated,
        -> (&positive &p),
        -> &zero,
        -> &r
        in |- *.
      quod idem est.
    + let proof e
        : interpret.bin.signed (Bin.Signed.Positive &p \mul Bin.Signed.Positive &q)
          = interpret.nat0.fast ((&p \mul &q) \into \Nat0.Fast)
        := &positive (&p \mul &q).
      leibniz
        -> &e,
        -> (&positive &p),
        -> (&positive &q),
        -> (&product &p &q)
        in |- *.
      quod idem est.
Qed.

(* [interpretation.retraction.nonnegative] and [interpretation.retraction.negative]
 * together, their bounds read in [Bin.Signed]'s order.
 *)
(* Signed.Model.Law.wrapping.retraction *)
Theorem retraction
  : \forall (z : Bin.Signed),
      (Bin.Signed.Negative half <= z \Conjunction z <= (Max \into Bin.Signed))%b
      -> (interpret.bin.signed z \into Bin.Signed) = z.
Proof.
  intros z h.
  match &h with | low high end.
  match &z with | p | | p end.
  - lemma b : ((p \into \Nat0.Fast) <= (half \into \Nat0.Fast))%nat0_fast.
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
        ipso ((refl (&p \into \Nat0.Fast)) \disj _).
      + mutatis mutandis (Bin.Signed -> \Integer), (\Nat0.Fast -> \Nat0) in &smaller |- *.
        leibniz
          -> (Nat0.Fast.Law.conversion.from.nat.fast.computation &p),
          -> (Nat0.Fast.Law.conversion.from.nat.fast.computation half),
          -> (Nat0.Fast.Law.conversion.into.nat0.computation &p),
          -> (Nat0.Fast.Law.conversion.into.nat0.computation half)
          in |- *.
        let proof reversed
          := modus aequans (Integer.Law.order.negation.strict.reversal _ _), &smaller.
        euclid \negate (Integer.Negative (&p \into \Nat)) = Integer.Positive (&p \into \Nat)
          per definitionem
          |- negated_p.
        euclid \negate (Integer.Negative (half \into \Nat)) = Integer.Positive (half \into \Nat)
          per definitionem
          |- negated_half.
        leibniz
          -> &negated_p,
          -> &negated_half
          in &reversed.
        leibniz
          -> (symm (Integer.Law.conversion.from.nat.computation (&p \into \Nat))),
          -> (symm (Integer.Law.conversion.from.nat.computation (half \into \Nat)))
          in &reversed.
        leibniz
          -> (symm (Integer.Law.conversion.from.nat.factorization (&p \into \Nat))),
          -> (symm (Integer.Law.conversion.from.nat.factorization (half \into \Nat)))
          in &reversed.
        ipso (_ \disj
                (modus aequans (Integer.Law.order.embedding.preservation _ _), &reversed)).
    }
    ipso (interpretation.retraction.negative &p &b).
  - lemma small : (0 < (half \into \Nat0.Fast))%nat0_fast.
    {
      unfold Nat0.Fast.LessThan in |- *.
      exists half.
      quod idem est.
    }
    ipso (interpretation.retraction.nonnegative 0%nat0_fast &small).
  - lemma small : ((p \into \Nat0.Fast) < (half \into \Nat0.Fast))%nat0_fast.
    {
      lemma lifted : (Bin.Signed.Positive p < (half \into Bin.Signed))%b.
      {
        leibniz (symm maximum.specification) in |- *.
        mutatis mutandis (Bin.Signed -> \Integer), (\Nat.Fast -> \Nat) in &high |- *.
        ipso (modus aequans (Integer.Law.order.discreteness _ _), &high).
      }
      mutatis mutandis (Bin.Signed -> \Integer), (\Nat0.Fast -> \Nat0) in &lifted |- *.
      leibniz
        -> (Nat0.Fast.Law.conversion.from.nat.fast.computation &p),
        -> (Nat0.Fast.Law.conversion.from.nat.fast.computation half),
        -> (Nat0.Fast.Law.conversion.into.nat0.computation &p),
        -> (Nat0.Fast.Law.conversion.into.nat0.computation half)
        in |- *.
      euclid (half \into Bin.Signed \into \Integer) = Integer.Positive (half \into \Nat)
        per definitionem
        |- widened_half.
      leibniz &widened_half in &lifted.
      leibniz
        -> (symm (Integer.Law.conversion.from.nat.computation (&p \into \Nat))),
        -> (symm (Integer.Law.conversion.from.nat.computation (half \into \Nat)))
        in &lifted.
      leibniz
        -> (symm (Integer.Law.conversion.from.nat.factorization (&p \into \Nat))),
        -> (symm (Integer.Law.conversion.from.nat.factorization (half \into \Nat)))
        in &lifted.
      let proof facto := modus aequans
        (Integer.Law.order.embedding.preservation _ _),
        &lifted.
      ipso facto.
    }
    ipso (interpretation.retraction.nonnegative (&p \into \Nat0.Fast) &small).
Qed.

(* [interpret.bin.signed] of the modulus is [Zero], so shifting by the
 * modulus changes nothing that [interpret.bin.signed] gives, and moves a
 * value just past either end back into range.
 *)
(* Signed.Model.Law.wrapping.upper *)
Theorem upper
  : \forall (s : Bin.Signed),
      ((Max \into Bin.Signed) < s \Conjunction s < (beyond \into Bin.Signed))%b
      -> (interpret.bin.signed s \into Bin.Signed) = (s \sub (modulus \into Bin.Signed)).
Proof.
  intros s h.
  match &h with | above below end.
  lemma shifted
    : interpret.bin.signed s = interpret.bin.signed (s \sub (modulus \into Bin.Signed)).
  {
    lemma unfolded
      : (&s \sub (modulus \into Bin.Signed)) = (&s \add (\negate (modulus \into Bin.Signed))).
    {
      quod idem est.
    }
    leibniz &unfolded in |- *.
    leibniz
      -> (wrapping.additivity &s (\negate (modulus \into Bin.Signed))),
      -> (wrapping.negation (modulus \into Bin.Signed)),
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
    match (addition.identity (interpret.bin.signed &s)) with | _ right_identity end.
    ipso &right_identity.
  }
  (* [half \sub (half \add half)] regrouped. *)
  lemma folded
    : ((half \into Bin.Signed) \sub (modulus \into Bin.Signed) = Bin.Signed.Negative half).
  {
    leibniz modulus.specification in |- *.
    mutatis mutandis (Bin.Signed -> \Integer) in |- *.
    let h := (half \into Bin.Signed \into \Integer) in |- *.
    leibniz?
      (Integer.Law.subtraction.specification &h (&h \add &h)),
      (Integer.Law.negation.additivity &h &h),
      (Integer.Law.addition.associativity &h (\negate &h) (\negate &h)),
      (Integer.Law.addition.right.inverse &h),
      (Integer.Law.addition.left.identity (\negate &h))
      in |- *.
    quod idem est.
  }
  lemma low : (Bin.Signed.Negative half <= s \sub (modulus \into Bin.Signed))%b.
  {
    lemma least : ((Max \into Bin.Signed) \add 1 <= s)%b.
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
        : ((half \into Bin.Signed) \sub (modulus \into Bin.Signed)
          < s \sub (modulus \into Bin.Signed))%b.
      {
        mutatis mutandis (Bin.Signed -> \Integer) in &smaller |- *.
        ipso (Integer.Law.order.subtraction.left.monotonicity _ _ _ &smaller).
      }
      leibniz &folded in &lowered.
      disj _, &lowered.
  }
  (* [(modulus \add half) \sub modulus] is [half]. *)
  lemma restored
    : ((beyond \into Bin.Signed) \sub (modulus \into Bin.Signed) = (half \into Bin.Signed)).
  {
    leibniz
      -> beyond.specification,
      -> (Bin.Signed.Law.addition.commutativity (modulus \into Bin.Signed)
        (half \into Bin.Signed))
      in |- *.
    mutatis mutandis (Bin.Signed -> \Integer) in |- *.
    ipso (Integer.Law.subtraction.inversion.addition _ _).
  }
  lemma high : (s \sub (modulus \into Bin.Signed) <= (Max \into Bin.Signed))%b.
  {
    lemma lowered
      : (s \sub (modulus \into Bin.Signed)
        < (beyond \into Bin.Signed) \sub (modulus \into Bin.Signed))%b.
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
  ipso (wrapping.retraction (&s \sub (modulus \into Bin.Signed)) (&low \conj &high)).
Qed.

(* Signed.Model.Law.wrapping.lower *)
Theorem lower
  : \forall (s : Bin.Signed),
      (s < Bin.Signed.Negative half \Conjunction Bin.Signed.Negative beyond < s)%b
      -> (interpret.bin.signed s \into Bin.Signed) = (s \add (modulus \into Bin.Signed)).
Proof.
  intros s h.
  match &h with | below above end.
  lemma shifted
    : interpret.bin.signed s = interpret.bin.signed (s \add (modulus \into Bin.Signed)).
  {
    leibniz
      -> (wrapping.additivity &s (modulus \into Bin.Signed)),
      -> modulus.wrapping
      in |- *.
    match (addition.identity (interpret.bin.signed &s)) with | _ right_identity end.
    ipso &right_identity.
  }
  (* [(\negate (modulus \add half)) \add modulus] regrouped. *)
  lemma folded
    : ((\negate ((beyond \into Bin.Signed))) \add (modulus \into Bin.Signed)
      = Bin.Signed.Negative half).
  {
    leibniz beyond.specification in |- *.
    mutatis mutandis (Bin.Signed -> \Integer) in |- *.
    let m := (modulus \into Bin.Signed \into \Integer) in |- *.
    let h := (half \into Bin.Signed \into \Integer) in |- *.
    leibniz
      -> (Integer.Law.negation.additivity &m &h),
      -> (Integer.Law.addition.commutativity (\negate &m) (\negate &h)),
      -> (Integer.Law.addition.associativity (\negate &h) (\negate &m) &m),
      -> (Integer.Law.addition.left.inverse &m),
      -> (Integer.Law.addition.right.identity (\negate &h))
      in |- *.
    quod idem est.
  }
  lemma low : (Bin.Signed.Negative half <= s \add (modulus \into Bin.Signed))%b.
  {
    lemma raised
      : ((modulus \into Bin.Signed) \add (\negate) ((beyond \into Bin.Signed))
        < (modulus \into Bin.Signed) \add s)%b.
    {
      mutatis mutandis (Bin.Signed -> \Integer) in &above |- *.
      ipso (Integer.Law.addition.order.strict.monotonicity _ _ _ &above).
    }
    leibniz
      -> (Bin.Signed.Law.addition.commutativity (modulus \into Bin.Signed)
        (\negate ((beyond \into Bin.Signed)))),
      -> (Bin.Signed.Law.addition.commutativity (modulus \into Bin.Signed) &s),
      -> &folded
      in &raised.
    disj _, &raised.
  }
  (* [(\negate half) \add (half \add half)] regrouped. *)
  lemma unfolded
    : ((\negate (half \into Bin.Signed)) \add (modulus \into Bin.Signed)
      = (half \into Bin.Signed)).
  {
    match (Bin.Signed.Law.addition.inverse (half \into Bin.Signed)) with | cancel _ end.
    match (Bin.Signed.Law.addition.identity (half \into Bin.Signed)) with | vanishing _ end.
    leibniz?
      modulus.specification,
      (Bin.Signed.Law.addition.associativity (\negate (half \into Bin.Signed))
        (half \into Bin.Signed)
            (half \into Bin.Signed)),
      &cancel,
      &vanishing
      in |- *.
    quod idem est.
  }
  lemma high : (s \add (modulus \into Bin.Signed) <= (Max \into Bin.Signed))%b.
  {
    lemma raised
      : ((modulus \into Bin.Signed) \add s
        < (modulus \into Bin.Signed) \add (\negate) (half \into Bin.Signed))%b.
    {
      mutatis mutandis (Bin.Signed -> \Integer) in &below |- *.
      ipso (Integer.Law.addition.order.strict.monotonicity _ _ _ &below).
    }
    leibniz?
      (Bin.Signed.Law.addition.commutativity (modulus \into Bin.Signed) &s),
      (Bin.Signed.Law.addition.commutativity (modulus \into Bin.Signed)
        (\negate (half \into Bin.Signed))),
      &unfolded,
      maximum.specification
      in &raised.
    mutatis mutandis (Bin.Signed -> \Integer), (\Nat.Fast -> \Nat) in &raised |- *.
    ipso (modus aequans (Integer.Law.order.discreteness _ _), &raised).
  }
  leibniz &shifted in |- *.
  ipso (wrapping.retraction (&s \add (modulus \into Bin.Signed)) (&low \conj &high)).
Qed.

End wrapping. (* Signed.Model.Law.wrapping *)

Module modulo. (* Signed.Model.Law.modulo *)

(* Signed.Model.Law.modulo.specification *)
Theorem specification : \forall (x : T) (y : T), x \modulo y = modulo x y.
Proof.
  intros x y.
  quod idem est.
Qed.

Module divisor. (* Signed.Model.Law.modulo.divisor *)

(* Signed.Model.Law.modulo.divisor.negative *)
Theorem negative
  : \forall (x : T) (y : T) (d : \Nat.Fast),
      (y \into Bin.Signed) = Bin.Signed.Negative d
      -> x \modulo y = Some (interpret.bin.signed ((x \into Bin.Signed) \modulo d)).
Proof.
  intros x y d e.
  leibniz (modulo.specification &x &y) in |- *.
  unfold modulo in |- *.
  leibniz &e in |- *.
  quod idem est.
Qed.

(* Signed.Model.Law.modulo.divisor.positive *)
Theorem positive
  : \forall (x : T) (y : T) (d : \Nat.Fast),
      (y \into Bin.Signed) = Bin.Signed.Positive d
      -> x \modulo y = Some (interpret.bin.signed ((x \into Bin.Signed) \modulo d)).
Proof.
  intros x y d e.
  leibniz (modulo.specification &x &y) in |- *.
  unfold modulo in |- *.
  leibniz &e in |- *.
  quod idem est.
Qed.

End divisor. (* Signed.Model.Law.modulo.divisor *)

End modulo. (* Signed.Model.Law.modulo *)

Module division. (* Signed.Model.Law.division *)

(* Signed.Model.Law.division.specification *)
Theorem specification : \forall (x : T) (y : T), x \div y = divide x y.
Proof.
  intros x y.
  quod idem est.
Qed.

Module divisor. (* Signed.Model.Law.division.divisor *)

(* Signed.Model.Law.division.divisor.negative *)
Theorem negative
  : \forall (x : T) (y : T) (d : \Nat.Fast),
      (y \into Bin.Signed) = Bin.Signed.Negative d
      -> x \div y = Some (interpret.bin.signed (\negate ((x \into Bin.Signed) \div d))).
Proof.
  intros x y d e.
  leibniz (division.specification &x &y) in |- *.
  unfold divide in |- *.
  leibniz &e in |- *.
  quod idem est.
Qed.

(* Signed.Model.Law.division.divisor.positive *)
Theorem positive
  : \forall (x : T) (y : T) (d : \Nat.Fast),
      (y \into Bin.Signed) = Bin.Signed.Positive d
      -> x \div y = Some (interpret.bin.signed ((x \into Bin.Signed) \div d)).
Proof.
  intros x y d e.
  leibniz (division.specification &x &y) in |- *.
  unfold divide in |- *.
  leibniz &e in |- *.
  quod idem est.
Qed.

End divisor. (* Signed.Model.Law.division.divisor *)

Module dividend. (* Signed.Model.Law.division.dividend *)

(* Signed.Model.Law.division.dividend.reconstruction *)
Theorem reconstruction
  : \forall (x : T) (y : T) (q : T) (r : T),
      (x \div y) = Some q -> (x \modulo y) = Some r -> ((q \mul y) \add r) = x.
Proof.
  intros x y q r eq er.
  let proof s := interpretation.section &y.
  match (&y \into Bin.Signed) with | Negative d | Zero | Positive d end |- e.
  - leibniz (division.divisor.negative &x &y &d &e) in &eq.
    let proof quotient := Option.Law.some.injectivity &eq.
    leibniz (modulo.divisor.negative &x &y &d &e) in &er.
    let proof remainder := Option.Law.some.injectivity &er.
    lemma whole
      : \forall (z : Bin.Signed) (m : \Nat.Fast),
          (((\negate (z \div m)) \mul (\negate) (Bin.Signed.Positive m)) \add (z \modulo m) = z).
    {
      intros z m.
      mutatis mutandis (Bin.Signed -> \Integer) in |- *.
      let a := &z \into \Integer in |- *.
      let n := &m \into \Nat in |- *.
      euclid (((\negate (&a \div &n)) \mul (\negate) (&n \into \Integer)) \add (&a \modulo &n))
        = ((\negate ((&a \div &n) \mul (\negate) (&n \into \Integer))) \add (&a \modulo &n))
            per Integer.Law.multiplication.left.negation
                  (&a \div &n) (\negate (&n \into \Integer))
        = ((\negate ((\negate) ((&a \div &n) \mul (&n \into \Integer)))) \add (&a \modulo &n))
            per Integer.Law.multiplication.right.negation (&a \div &n) (&n \into \Integer)
        = (((&a \div &n) \mul (&n \into \Integer)) \add (&a \modulo &n))
            per Integer.Law.negation.involution ((&a \div &n) \mul (&n \into \Integer))
        = &a
            per Integer.Law.division.dividend.reconstruction &a &n.
    }
    euclid (&q \mul &y) \add &r
      = (interpret.bin.signed (\negate ((x \into Bin.Signed) \div &d))
          \mul interpret.bin.signed (Bin.Signed.Negative &d))
        \add interpret.bin.signed ((x \into Bin.Signed) \modulo &d)
          per &quotient, &s, &remainder
      = interpret.bin.signed ((\negate ((x \into Bin.Signed) \div &d)) \mul Bin.Signed.Negative &d)
        \add interpret.bin.signed ((x \into Bin.Signed) \modulo &d)
          per wrapping.multiplicativity (\negate ((x \into Bin.Signed) \div &d))
            (Bin.Signed.Negative &d)
      = interpret.bin.signed
          (((\negate ((x \into Bin.Signed) \div &d)) \mul Bin.Signed.Negative &d)
            \add ((x \into Bin.Signed) \modulo &d))
          per wrapping.additivity
                ((\negate ((x \into Bin.Signed) \div &d)) \mul Bin.Signed.Negative &d)
                ((x \into Bin.Signed) \modulo &d)
      = interpret.bin.signed
          (((\negate ((x \into Bin.Signed) \div &d)) \mul (\negate) (Bin.Signed.Positive &d))
            \add ((x \into Bin.Signed) \modulo &d))
          per definitionem
      = interpret.bin.signed (&x \into Bin.Signed)
          per &whole (&x \into Bin.Signed) &d
      = &x
          per interpretation.section &x.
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
  - leibniz (division.divisor.positive &x &y &d &e) in &eq.
    let proof quotient := Option.Law.some.injectivity &eq.
    leibniz (modulo.divisor.positive &x &y &d &e) in &er.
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
      = (interpret.bin.signed ((x \into Bin.Signed) \div &d)
        \mul interpret.bin.signed (Bin.Signed.Positive &d))
        \add interpret.bin.signed ((x \into Bin.Signed) \modulo &d)
          per &quotient, &s, &remainder
      = interpret.bin.signed (((x \into Bin.Signed) \div &d) \mul Bin.Signed.Positive &d)
        \add interpret.bin.signed ((x \into Bin.Signed) \modulo &d)
          per wrapping.multiplicativity ((x \into Bin.Signed) \div &d) (Bin.Signed.Positive &d)
      = interpret.bin.signed
        ((((x \into Bin.Signed) \div &d) \mul Bin.Signed.Positive &d)
          \add ((x \into Bin.Signed) \modulo &d))
          per wrapping.additivity (((x \into Bin.Signed) \div &d) \mul Bin.Signed.Positive &d)
            ((x \into Bin.Signed) \modulo &d)
      = interpret.bin.signed (&x \into Bin.Signed)
          per &whole (&x \into Bin.Signed) &d
      = &x
          per interpretation.section &x.
Qed.

End dividend. (* Signed.Model.Law.division.dividend *)

End division. (* Signed.Model.Law.division *)

Module overflow. (* Signed.Model.Law.overflow *)

Module addition. (* Signed.Model.Law.overflow.addition *)

(* Clear flag: the sum is [(x \add y) \into Bin.Signed], which is in
 * range. Sum in range: [x \add y] is [interpret.bin.signed] of the
 * [Bin.Signed] sum, so its reading is that sum; a set flag would mean two
 * operands of one sign and a result of the other, which that equation rules
 * out.
 *)
(* Signed.Model.Law.overflow.addition.specification *)
Theorem specification
  : \forall (x : T) (y : T),
      (\pi_1 (add.avec.overflow x y)) = 0%bit
      \Biconditional (Bin.Signed.Negative half
        <= (x \into Bin.Signed) \add (y \into Bin.Signed)
          \Conjunction (x \into Bin.Signed) \add (y \into Bin.Signed)
            <= (Max \into Bin.Signed))%b.
Proof.
  intros x y.
  divide et impera.
  - intro f.
    leibniz (symm (conversion.addition &x &y &f)) in |- *.
    ipso (bound.range (&x \add &y)).
  - intro r.
    lemma same
      : ((x \add y) \into Bin.Signed)
        = ((x \into Bin.Signed) \add (y \into Bin.Signed)).
    {
      leibniz (wrapping.summation &x &y) in |- *.
      ipso (wrapping.retraction ((&x \into Bin.Signed) \add (&y \into Bin.Signed)) &r).
    }
    match ((\pi_1 (add.avec.overflow &x &y))) with | Zero | One end |- f.
    + quod idem est.
    + leibniz (flag.addition.specification &x &y) in &f.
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
      (\pi_1 (add.avec.overflow x y)) = 1%bit
      -> ((x \add y) \into Bin.Signed)
        = ((x \into Bin.Signed)
          \add (y \into Bin.Signed)
          \sub (modulus \into Bin.Signed))
        \Disjunction ((x \add y) \into Bin.Signed)
          = ((x \into Bin.Signed)
            \add (y \into Bin.Signed)
            \add (modulus \into Bin.Signed)).
Proof.
  intros x y f.
  lemma outside
    : \neg ((Bin.Signed.Negative half <= (x \into Bin.Signed) \add (y \into Bin.Signed)
          \Conjunction (x \into Bin.Signed) \add (y \into Bin.Signed)
            <= (Max \into Bin.Signed))%b).
  {
    intro r.
    let proof c := modus aequans (overflow.addition.specification &x &y), &r.
    leibniz &f in &c.
    ex &c quodlibet.
  }
  match (bound.range &x) with | low_x high_x end.
  match (bound.range &y) with | low_y high_y end.
  lemma top
    : ((x \into Bin.Signed) \add (y \into Bin.Signed)
      <= (Max \into Bin.Signed) \add (Max \into Bin.Signed))%b.
  {
    mutatis mutandis (Bin.Signed -> \Integer) in &high_x, &high_y |- *.
    ipso (Integer.Law.addition.order.accumulation _ _ _ _ &high_x &high_y).
  }
  lemma bottom
    : (Bin.Signed.Negative half \add Bin.Signed.Negative half
      <= (x \into Bin.Signed) \add (y \into Bin.Signed))%b.
  {
    mutatis mutandis (Bin.Signed -> \Integer) in &low_x, &low_y |- *.
    ipso (Integer.Law.addition.order.accumulation _ _ _ _ &low_x &low_y).
  }
  leibniz (wrapping.summation &x &y) in |- *.
  (* [Max \into Bin.Signed] is below [half], so twice it is below
   * [modulus], which is below [beyond].
   *)
  lemma max_below
    : ((Max \into Bin.Signed) < (Max \into Bin.Signed) \add 1)%b.
  {
    mutatis mutandis (Bin.Signed -> \Integer), (\Nat.Fast -> \Nat) in |- *.
    ipso (Integer.Law.order.incrementation.extensivity _).
  }
  leibniz maximum.specification in &max_below.
  lemma max_at_most : ((Max \into Bin.Signed) <= (half \into Bin.Signed))%b.
  {
    disj _, &max_below.
  }
  lemma modulus_below : ((modulus \into Bin.Signed) < (beyond \into Bin.Signed))%b.
  {
    unfold Bin.Signed.LessThan in |- *.
    exists half.
    ipso beyond.specification.
  }
  lemma sum_below
    : ((Max \into Bin.Signed) \add (Max \into Bin.Signed) < (beyond \into Bin.Signed))%b.
  {
    lemma doubled
      : ((Max \into Bin.Signed) \add (Max \into Bin.Signed)
        < (half \into Bin.Signed) \add (half \into Bin.Signed))%b.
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
        (half \into Bin.Signed \into \Integer)
        (half \into Bin.Signed \into \Integer))
      in &reversed.
    ipso &reversed.
  }
  match
    (Ordered.trichotomy (Max \into Bin.Signed)
      ((&x \into Bin.Signed) \add (&y \into Bin.Signed)))
    with | above | rest end.
  - let proof below := Closure.Reflexive.Law.left.absorption &top &sum_below.
    ipso
      ((wrapping.upper ((&x \into Bin.Signed) \add (&y \into Bin.Signed))
        (&above \conj &below))
        \disj _).
  - match &rest with | same | under end.
    + lemma inside
        : (Bin.Signed.Negative half <= (x \into Bin.Signed) \add (y \into Bin.Signed)
          \Conjunction (x \into Bin.Signed) \add (y \into Bin.Signed)
            <= (Max \into Bin.Signed))%b.
      {
        leibniz (symm &same) in |- *.
        ipso (ordered \conj ((refl (Max \into Bin.Signed)) \disj _)).
      }
      ex (&outside &inside) quodlibet.
    + match
        (Ordered.trichotomy ((&x \into Bin.Signed) \add (&y \into Bin.Signed))
          (Bin.Signed.Negative half))
        with | beneath | remainder end.
      * let proof above := Closure.Reflexive.Law.right.absorption &sum_above &bottom.
        ipso
          (_ \disj
            (wrapping.lower ((&x \into Bin.Signed) \add (&y \into Bin.Signed))
              (&beneath \conj &above))).
      * lemma inside
          : (Bin.Signed.Negative half <= (x \into Bin.Signed) \add (y \into Bin.Signed)
            \Conjunction (x \into Bin.Signed) \add (y \into Bin.Signed)
              <= (Max \into Bin.Signed))%b.
        {
          lemma low
            : (Bin.Signed.Negative half
              <= (x \into Bin.Signed) \add (y \into Bin.Signed))%b.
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
      (\pi_1 (add.avec.overflow x y)) = 0%bit
      -> (\pi_1 (add.avec.overflow x z)) = 0%bit
      -> y < z -> x \add y < x \add z.
Proof.
  intros x y z fy fz h.
  let proof g := modus aequans (order.strict.specification &y &z), &h.
  lemma s
    : ((x \into Bin.Signed) \add (y \into Bin.Signed)
      < (x \into Bin.Signed) \add (z \into Bin.Signed))%b.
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

(* Difference in range: [x \sub y] is [interpret.bin.signed] of the
 * [Bin.Signed] difference, so it is exact, and a set flag, which needs
 * operands of different signs and a result with the sign of [y], is ruled out
 * by the signs. Difference out of range: it is past one end by less than the
 * modulus, the result wraps to the other sign, and the operands' signs are
 * forced, which sets the flag.
 *)
(* Signed.Model.Law.overflow.subtraction.specification *)
Theorem specification
  : \forall (x : T) (y : T),
      (\pi_1 (sub.avec.overflow x y)) = 0%bit
      \Biconditional (Bin.Signed.Negative half
        <= (x \into Bin.Signed) \sub (y \into Bin.Signed)
          \Conjunction (x \into Bin.Signed) \sub (y \into Bin.Signed)
            <= (Max \into Bin.Signed))%b.
Proof.
  intros x y.
  match (bound.range &x) with | low_x high_x end.
  match (bound.range &y) with | low_y high_y end.
  lemma below_y : (\negate (y \into Bin.Signed) <= (half \into Bin.Signed))%b.
  {
    mutatis mutandis (Bin.Signed -> \Integer) in &low_y |- *.
    ipso (Integer.Law.order.negation.reversal _ _ &low_y).
  }
  lemma above_y
    : (\negate (Max \into Bin.Signed)
      <= \negate (y \into Bin.Signed))%b.
  {
    mutatis mutandis (Bin.Signed -> \Integer) in &high_y |- *.
    ipso (Integer.Law.order.negation.reversal _ _ &high_y).
  }
  (* The ends of the range against [half], [modulus] and [beyond], from
   * [Max \into Bin.Signed < half], [modulus = half \add half] and
   * [beyond = modulus \add half].
   *)
  lemma max_below
    : ((Max \into Bin.Signed) < (Max \into Bin.Signed) \add 1)%b.
  {
    mutatis mutandis (Bin.Signed -> \Integer), (\Nat.Fast -> \Nat) in |- *.
    ipso (Integer.Law.order.incrementation.extensivity _).
  }
  leibniz maximum.specification in &max_below.
  lemma modulus_below : ((modulus \into Bin.Signed) < (beyond \into Bin.Signed))%b.
  {
    unfold Bin.Signed.LessThan in |- *.
    exists half.
    ipso beyond.specification.
  }
  lemma negated_below : (Bin.Signed.Negative half < \negate (Max \into Bin.Signed))%b.
  {
    mutatis mutandis (Bin.Signed -> \Integer) in &max_below |- *.
    ipso (modus aequans (Integer.Law.order.negation.strict.reversal _ _), &max_below).
  }
  lemma sum_below
    : ((Max \into Bin.Signed) \add (half \into Bin.Signed) < (beyond \into Bin.Signed))%b.
  {
    lemma raised
      : ((half \into Bin.Signed) \add (Max \into Bin.Signed)
        < (half \into Bin.Signed) \add (half \into Bin.Signed))%b.
    {
      mutatis mutandis (Bin.Signed -> \Integer) in &max_below |- *.
      ipso (Integer.Law.addition.order.strict.monotonicity _ _ _ &max_below).
    }
    leibniz?
      (Bin.Signed.Law.addition.commutativity (half \into Bin.Signed)
        (Max \into Bin.Signed)),
      modulus.specification
      in &raised.
    ipso (Bin.Signed.Law.order.strict.transitivity &raised &modulus_below).
  }
  lemma sum_successor
    : (((Max \into Bin.Signed) \add (half \into Bin.Signed)) \add 1
      = (modulus \into Bin.Signed))%b.
  {
    leibniz?
      (Bin.Signed.Law.addition.associativity (Max \into Bin.Signed)
        (half \into Bin.Signed) 1%b),
      (Bin.Signed.Law.addition.commutativity (half \into Bin.Signed) 1%b),
      (Bin.Signed.Law.addition.associativity (Max \into Bin.Signed) 1%b
        (half \into Bin.Signed)),
      maximum.specification,
      modulus.specification
      in |- *.
    quod idem est.
  }
  lemma halves_above
    : (\negate (modulus \into Bin.Signed)
      < Bin.Signed.Negative half \add (\negate) (Max \into Bin.Signed))%b.
  {
    leibniz modulus.specification in |- *.
    mutatis mutandis (Bin.Signed -> \Integer) in &negated_below |- *.
    leibniz
      (Integer.Law.negation.additivity
        (half \into Bin.Signed \into \Integer)
        (half \into Bin.Signed \into \Integer))
      in |- *.
    ipso (Integer.Law.addition.order.strict.monotonicity _ _ _ &negated_below).
  }
  lemma beyond_above
    : (Bin.Signed.Negative beyond
      < Bin.Signed.Negative half \add (\negate) (Max \into Bin.Signed))%b.
  {
    lemma reversed
      : (\negate ((beyond \into Bin.Signed))
        < \negate (modulus \into Bin.Signed))%b.
    {
      mutatis mutandis (Bin.Signed -> \Integer) in &modulus_below |- *.
      ipso (modus aequans (Integer.Law.order.negation.strict.reversal _ _), &modulus_below).
    }
    ipso (Bin.Signed.Law.order.strict.transitivity &reversed &halves_above).
  }
  divide et impera.
  - intro f.
    lemma top
      : ((x \into Bin.Signed) \sub (y \into Bin.Signed)
        <= (Max \into Bin.Signed) \add (half \into Bin.Signed))%b.
    {
      mutatis mutandis (Bin.Signed -> \Integer) in &high_x, &below_y |- *.
      ipso (Integer.Law.addition.order.accumulation _ _ _ _ &high_x &below_y).
    }
    lemma bottom
      : (Bin.Signed.Negative half \add (\negate) (Max \into Bin.Signed)
        <= (x \into Bin.Signed) \sub (y \into Bin.Signed))%b.
    {
      mutatis mutandis (Bin.Signed -> \Integer) in &low_x, &above_y |- *.
      ipso (Integer.Law.addition.order.accumulation _ _ _ _ &low_x &above_y).
    }
    match
      (Ordered.trichotomy (Max \into Bin.Signed)
        ((&x \into Bin.Signed) \sub (&y \into Bin.Signed)))
      with | above | rest end.
    + (* Past the greatest: the result wraps below 0, [x] is nonnegative, [y]
       * negative.
       *)
      let proof below := Closure.Reflexive.Law.left.absorption &top &sum_below.
      lemma wrapped
        : ((x \sub y) \into Bin.Signed)
          = ((x \into Bin.Signed)
            \sub (y \into Bin.Signed)
            \sub (modulus \into Bin.Signed)).
      {
        leibniz (wrapping.difference &x &y) in |- *.
        ipso
          (wrapping.upper ((&x \into Bin.Signed) \sub (&y \into Bin.Signed))
            (&above \conj &below)).
      }
      lemma negative : (((x \sub y) \into Bin.Signed) < 0)%b.
      {
        lemma under
          : ((x \into Bin.Signed) \sub (y \into Bin.Signed)
            < ((Max \into Bin.Signed) \add (half \into Bin.Signed)) \add 1)%b.
        {
          mutatis mutandis (Bin.Signed -> \Integer), (\Nat.Fast -> \Nat) in &top |- *.
          ipso (modus aequans (Integer.Law.order.discreteness _ _), &top).
        }
        leibniz &sum_successor in &under.
        leibniz &wrapped in |- *.
        mutatis mutandis (Bin.Signed -> \Integer) in &under |- *.
        let proof lowered
          := Integer.Law.order.subtraction.left.monotonicity
            (modulus \into Bin.Signed \into \Integer) _ _ &under.
        leibniz
          (subtraction_vanishing (modulus \into Bin.Signed \into \Integer))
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
              : ((x \into Bin.Signed) \sub (y \into Bin.Signed)
                <= (Max \into Bin.Signed))%b.
            {
              let proof clear := sign.clear &y &sy.
              mutatis mutandis (Bin.Signed -> \Integer) in &clear, &high_x |- *.
              lemma nonpositive
                : (\negate ((y \into Bin.Signed \into \Integer))
                  <= Integer.Zero)%z.
              {
                ipso (Integer.Law.order.negation.reversal _ _ &clear).
              }
              let proof sum := Integer.Law.addition.order.accumulation _ _ _ _ &high_x &nonpositive.
              leibniz
                (Integer.Law.addition.right.identity
                  ((Max \into Bin.Signed \into \Integer)))
                in &sum.
              ipso &sum.
            }
            ex (Ordered.irreflexivity (Max \into Bin.Signed)
                  (Closure.Reflexive.Law.right.absorption &above &small))
              quodlibet.
          ++
            leibniz (flag.subtraction.specification &x &y) in &f.
            leibniz
              -> &sx,
              -> &sy,
              -> &sr
              in &f.
            ex &f quodlibet.
        --
          lemma small
            : ((x \into Bin.Signed) \sub (y \into Bin.Signed)
              <= (Max \into Bin.Signed))%b.
          {
            let proof negative := sign.set &x &sx.
            let proof spec := maximum.specification.
            mutatis mutandis (Bin.Signed -> \Integer), (\Nat.Fast -> \Nat) in &below_y, &negative,
              &spec |- *.
            let proof shrunk
              := Integer.Law.addition.order.mixed.monotonicity _ _ _ _ &below_y &negative.
            leibniz?
              (Integer.Law.addition.commutativity
                (\negate ((&y \into Bin.Signed \into \Integer)))
                ((&x \into Bin.Signed \into \Integer))),
              (Integer.Law.addition.right.identity
                (half \into Bin.Signed \into \Integer)),
              &spec
              in &shrunk.
            ipso (modus aequans (Integer.Law.order.discreteness _ _), &shrunk).
          }
          ex (Ordered.irreflexivity (Max \into Bin.Signed)
                (Closure.Reflexive.Law.right.absorption &above &small))
            quodlibet.
    + match &rest with | same | under end.
      * lemma inside
          : (Bin.Signed.Negative half <= (x \into Bin.Signed) \sub (y \into Bin.Signed)
            \Conjunction (x \into Bin.Signed) \sub (y \into Bin.Signed)
              <= (Max \into Bin.Signed))%b.
        {
          leibniz (symm &same) in |- *.
          ipso (ordered \conj ((refl (Max \into Bin.Signed)) \disj _)).
        }
        ipso &inside.
      * match (Ordered.trichotomy ((&x \into Bin.Signed) \sub (&y \into Bin.Signed))
                (Bin.Signed.Negative half))
          with | beneath | remainder end.
        --
          (* Below the least: the result wraps above 0, [x] is negative, [y]
           * nonnegative.
           *)
          let proof above := Closure.Reflexive.Law.right.absorption &beyond_above &bottom.
          lemma wrapped
            : ((x \sub y) \into Bin.Signed)
              = ((x \into Bin.Signed)
                \sub (y \into Bin.Signed)
                \add (modulus \into Bin.Signed)).
          {
            leibniz (wrapping.difference &x &y) in |- *.
            ipso
              (wrapping.lower ((&x \into Bin.Signed) \sub (&y \into Bin.Signed))
                (&beneath \conj &above)).
          }
          lemma nonnegative : (0 <= ((x \sub y) \into Bin.Signed))%b.
          {
            let proof over := Closure.Reflexive.Law.right.absorption &halves_above &bottom.
            leibniz &wrapped in |- *.
            lemma raised
              : ((modulus \into Bin.Signed) \add (\negate) (modulus \into Bin.Signed)
                < (modulus \into Bin.Signed)
                  \add ((x \into Bin.Signed) \sub (y \into Bin.Signed)))%b.
            {
              mutatis mutandis (Bin.Signed -> \Integer) in &over |- *.
              ipso (Integer.Law.addition.order.strict.monotonicity _ _ _ &over).
            }
            match (Bin.Signed.Law.addition.inverse (modulus \into Bin.Signed)) with
            | _ cancel
            end.
            leibniz
              -> &cancel,
              -> (Bin.Signed.Law.addition.commutativity (modulus \into Bin.Signed)
                ((&x \into Bin.Signed) \sub (&y \into Bin.Signed)))
              in &raised.
            disj _, &raised.
          }
          match (bit.sign (&x \sub &y)) with | Zero | One end |- sr.
          ++
            match (bit.sign &x) with | Zero | One end |- sx.
            **
              lemma large
                : (\negate (Max \into Bin.Signed)
                  <= (x \into Bin.Signed) \sub (y \into Bin.Signed))%b.
              {
                let proof clear := sign.clear &x &sx.
                mutatis mutandis (Bin.Signed -> \Integer) in &clear, &above_y |- *.
                let proof grown := Integer.Law.addition.order.accumulation _ _ _ _ &clear &above_y.
                leibniz
                  (Integer.Law.addition.left.identity
                    ((\negate)
                      ((Max \into Bin.Signed \into \Integer))))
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
                  leibniz
                    -> &sx,
                    -> &sy,
                    -> &sr
                    in &f.
                  ex &f quodlibet.
              --- lemma positive : (0 < \negate (y \into Bin.Signed))%b.
                  {
                    let proof negative := sign.set &y &sy.
                    mutatis mutandis (Bin.Signed -> \Integer) in &negative |- *.
                    ipso
                      (modus aequans (Integer.Law.order.negation.strict.reversal _ _), &negative).
                  }
                  lemma grown
                    : ((x \into Bin.Signed) \add 0
                      < (x \into Bin.Signed)
                        \add (\negate) (y \into Bin.Signed))%b.
                  {
                    mutatis mutandis (Bin.Signed -> \Integer) in &positive |- *.
                    ipso (Integer.Law.addition.order.strict.monotonicity _ _ _ &positive).
                  }
                  match (Bin.Signed.Law.addition.identity (&x \into Bin.Signed))
                    with | _ vanishing end.
                  leibniz &vanishing in &grown.
                  lemma large
                    : (Bin.Signed.Negative half
                      < (x \into Bin.Signed) \sub (y \into Bin.Signed))%b.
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
          : (Bin.Signed.Negative half <= (x \into Bin.Signed) \sub (y \into Bin.Signed)
              \Conjunction (x \into Bin.Signed) \sub (y \into Bin.Signed)
                <= (Max \into Bin.Signed))%b.
          {
            lemma low
              : (Bin.Signed.Negative half
                <= (x \into Bin.Signed) \sub (y \into Bin.Signed))%b.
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
      : ((x \sub y) \into Bin.Signed)
        = ((x \into Bin.Signed) \sub (y \into Bin.Signed)).
    {
      leibniz (wrapping.difference &x &y) in |- *.
      ipso (wrapping.retraction ((&x \into Bin.Signed) \sub (&y \into Bin.Signed)) &r).
    }
    match ((\pi_1 (sub.avec.overflow &x &y))) with | Zero | One end |- f.
    + quod idem est.
    + leibniz (flag.subtraction.specification &x &y) in &f.
      match (bit.sign &x) with | Zero | One end |- sx;
        match (bit.sign &y) with | Zero | One end |- sy;
        match (bit.sign (&x \sub &y)) with | Zero | One end |- sr.
      * ex &f quodlibet.
      * ex &f quodlibet.
      * ex &f quodlibet.
      * (* [x] nonnegative, [y] negative, a negative difference. *)
        let proof negative := sign.set (&x \sub &y) &sr.
        leibniz &same in &negative.
        lemma positive : (0 < \negate (y \into Bin.Signed))%b.
        {
          let proof negative := sign.set &y &sy.
          mutatis mutandis (Bin.Signed -> \Integer) in &negative |- *.
          ipso (modus aequans (Integer.Law.order.negation.strict.reversal _ _), &negative).
        }
        lemma grown : (0 < (x \into Bin.Signed) \sub (y \into Bin.Signed))%b.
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
        lemma negative : ((x \into Bin.Signed) \sub (y \into Bin.Signed) < 0)%b.
        {
          let proof clear := sign.clear &y &sy.
          let proof below := sign.set &x &sx.
          mutatis mutandis (Bin.Signed -> \Integer) in &clear, &below |- *.
          lemma nonpositive
            : (\negate ((y \into Bin.Signed \into \Integer))
              <= Integer.Zero)%z.
          {
            ipso (Integer.Law.order.negation.reversal _ _ &clear).
          }
          let proof shrunk
            := Integer.Law.addition.order.mixed.monotonicity _ _ _ _ &nonpositive &below.
          leibniz
            (Integer.Law.addition.commutativity
              (\negate ((&y \into Bin.Signed \into \Integer)))
              ((&x \into Bin.Signed \into \Integer)))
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
      (\pi_1 (sub.avec.overflow x y)) = 0%bit
      -> ((x \sub y) \into Bin.Signed)
        = ((x \into Bin.Signed) \sub (y \into Bin.Signed)).
Proof.
  intros x y f.
  leibniz (wrapping.difference &x &y) in |- *.
  let proof facto
    := wrapping.retraction ((&x \into Bin.Signed) \sub (&y \into Bin.Signed))
      (modus aequans (overflow.subtraction.specification &x &y), &f).
  ipso facto.
Qed.

Module left. (* Signed.Model.Law.overflow.subtraction.left *)

(* Signed.Model.Law.overflow.subtraction.left.monotonicity *)
Theorem monotonicity
  : \forall (x : T) (y : T) (z : T),
      (\pi_1 (sub.avec.overflow y x)) = 0%bit
      -> (\pi_1 (sub.avec.overflow z x)) = 0%bit
      -> y < z -> y \sub x < z \sub x.
Proof.
  intros x y z fy fz h.
  let proof g := modus aequans (order.strict.specification &y &z), &h.
  lemma s
    : ((y \into Bin.Signed) \sub (x \into Bin.Signed)
      < (z \into Bin.Signed) \sub (x \into Bin.Signed))%b.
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
      (\pi_1 (sub.avec.overflow x z)) = 0%bit
      -> (\pi_1 (sub.avec.overflow x y)) = 0%bit
      -> y < z -> x \sub z < x \sub y.
Proof.
  intros x y z fz fy h.
  let proof g := modus aequans (order.strict.specification &y &z), &h.
  lemma s
    : ((x \into Bin.Signed) \sub (z \into Bin.Signed)
      < (x \into Bin.Signed) \sub (y \into Bin.Signed))%b.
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
      (\pi_1 (mul.avec.overflow x y)) = 0%bit
      \Biconditional (Bin.Signed.Negative half
        <= (x \into Bin.Signed) \mul (y \into Bin.Signed)
          \Conjunction (x \into Bin.Signed) \mul (y \into Bin.Signed)
            <= (Max \into Bin.Signed))%b.
Proof.
  intros x y.
  leibniz
    -> (flag.multiplication.specification &x &y),
    -> minimum.specification
    in |- *.
  let proof low
    := Ordered.Law.comparison.specification
      ((&x \into Bin.Signed) \mul (&y \into Bin.Signed)) (Bin.Signed.Negative half).
  match &low with | below equal end.
  let proof above
    := Ordered.Law.comparison.strict.transposition.specification
      ((&x \into Bin.Signed) \mul (&y \into Bin.Signed)) (Bin.Signed.Negative half).
  let proof high
    := Ordered.Law.comparison.specification
      ((&x \into Bin.Signed) \mul (&y \into Bin.Signed)) (Max \into Bin.Signed).
  match &high with | under top end.
  let proof past
    := Ordered.Law.comparison.strict.transposition.specification
      ((&x \into Bin.Signed) \mul (&y \into Bin.Signed)) (Max \into Bin.Signed).
  match
    (((&x \into Bin.Signed) \mul (&y \into Bin.Signed)) <=> (Bin.Signed.Negative half))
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
      (((&x \into Bin.Signed) \mul (&y \into Bin.Signed))
        <=> (Max \into Bin.Signed))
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
        ex (Ordered.irreflexivity (Max \into Bin.Signed)
              (Closure.Reflexive.Law.right.absorption &m &h))
          quodlibet.
Qed.

(* A clear flag puts the product in range, where [interpret.bin.signed]
 * keeps it.
 *)
(* Signed.Model.Law.overflow.multiplication.exactness *)
Theorem exactness
  : \forall (x : T) (y : T),
      (\pi_1 (mul.avec.overflow x y)) = 0%bit
      -> ((x \mul y) \into Bin.Signed)
        = ((x \into Bin.Signed) \mul (y \into Bin.Signed)).
Proof.
  intros x y f.
  let proof r := modus aequans (overflow.multiplication.specification &x &y), &f.
  lemma lifted
    : &x \mul &y
      = interpret.bin.signed ((&x \into Bin.Signed) \mul (&y \into Bin.Signed)).
  {
    leibniz
      -> (wrapping.multiplicativity (&x \into Bin.Signed) (&y \into Bin.Signed)),
      -> (interpretation.section &x),
      -> (interpretation.section &y)
      in |- *.
    quod idem est.
  }
  leibniz &lifted in |- *.
  ipso (wrapping.retraction ((&x \into Bin.Signed) \mul (&y \into Bin.Signed)) &r).
Qed.

(* Two clear flags make both products exact, and a positive factor keeps
 * [Bin.Signed]'s order.
 *)
(* Signed.Model.Law.overflow.multiplication.monotonicity *)
Theorem monotonicity
  : \forall (x : T) (y : T) (z : T),
      (\pi_1 (mul.avec.overflow x y)) = 0%bit
      -> (\pi_1 (mul.avec.overflow x z)) = 0%bit
      -> (0 < (x \into Bin.Signed))%b -> y < z -> x \mul y < x \mul z.
Proof.
  intros x y z fy fz hx h.
  let proof g := modus aequans (order.strict.specification &y &z), &h.
  lemma s
    : ((x \into Bin.Signed) \mul (y \into Bin.Signed)
      < (x \into Bin.Signed) \mul (z \into Bin.Signed))%b.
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
      -> ((\negate x) \into Bin.Signed) = \negate (x \into Bin.Signed).
Proof.
  intros x h.
  match (bound.range &x) with | low high end.
  lemma above : (Bin.Signed.Negative half < (x \into Bin.Signed))%b.
  {
    match &low with | same | larger end.
    - lemma e : (Min \into Bin.Signed) = (x \into Bin.Signed).
      {
        leibniz minimum.specification in |- *.
        ipso &same.
      }
      ex (&h (symm (injectivity &e))) quodlibet.
    - ipso &larger.
  }
  lemma lifted : \negate x = interpret.bin.signed (\negate (x \into Bin.Signed)).
  {
    leibniz
      -> (wrapping.negation (&x \into Bin.Signed)),
      -> (interpretation.section &x)
      in |- *.
    quod idem est.
  }
  leibniz &lifted in |- *.
  lemma negated_low : (Bin.Signed.Negative half <= \negate (x \into Bin.Signed))%b.
  {
    lemma max_below
      : ((Max \into Bin.Signed) < (Max \into Bin.Signed) \add 1)%b.
    {
      mutatis mutandis (Bin.Signed -> \Integer), (\Nat.Fast -> \Nat) in |- *.
      ipso (Integer.Law.order.incrementation.extensivity _).
    }
    leibniz maximum.specification in &max_below.
    lemma negated_below : (Bin.Signed.Negative half < \negate (Max \into Bin.Signed))%b.
    {
      mutatis mutandis (Bin.Signed -> \Integer) in &max_below |- *.
      ipso (modus aequans (Integer.Law.order.negation.strict.reversal _ _), &max_below).
    }
    lemma reversed
      : (\negate (Max \into Bin.Signed)
        <= \negate (x \into Bin.Signed))%b.
    {
      mutatis mutandis (Bin.Signed -> \Integer) in &high |- *.
      ipso (Integer.Law.order.negation.reversal _ _ &high).
    }
    ipso (_ \disj (Closure.Reflexive.Law.right.absorption &negated_below &reversed)).
  }
  lemma negated_high : (\negate (x \into Bin.Signed) <= (Max \into Bin.Signed))%b.
  {
    lemma reversed : (\negate (x \into Bin.Signed) < (half \into Bin.Signed))%b.
    {
      mutatis mutandis (Bin.Signed -> \Integer) in &above |- *.
      ipso (modus aequans (Integer.Law.order.negation.strict.reversal _ _), &above).
    }
    leibniz (symm maximum.specification) in &reversed.
    mutatis mutandis (Bin.Signed -> \Integer), (\Nat.Fast -> \Nat) in &reversed |- *.
    ipso (modus aequans (Integer.Law.order.discreteness _ _), &reversed).
  }
  ipso
    (wrapping.retraction (\negate (&x \into Bin.Signed)) (&negated_low \conj &negated_high)).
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
      : (\negate (y \into Bin.Signed)
        < \negate (x \into Bin.Signed))%b.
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
    lemma back : ((x \into Bin.Signed) < (y \into Bin.Signed))%b.
    {
      mutatis mutandis (Bin.Signed -> \Integer) in &g |- *.
      let proof facto := modus aequans
        (Integer.Law.order.negation.strict.reversal
          ((&x \into Bin.Signed \into \Integer))
          ((&y \into Bin.Signed \into \Integer))),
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
      -> ((x \add One) \into Bin.Signed) = ((x \into Bin.Signed) \add 1)%b.
Proof.
  intros x h.
  match (bound.range &x) with | low high end.
  lemma below : ((x \into Bin.Signed) < (Max \into Bin.Signed))%b.
  {
    match &high with | same | smaller end.
    - ex (&h (injectivity &same)) quodlibet.
    - ipso &smaller.
  }
  lemma summed : x \add One = interpret.bin.signed ((x \into Bin.Signed) \add 1)%b.
  {
    leibniz
      -> (wrapping.summation &x One),
      -> one.specification
      in |- *.
    quod idem est.
  }
  leibniz &summed in |- *.
  lemma raised_low : (Bin.Signed.Negative half <= (x \into Bin.Signed) \add 1)%b.
  {
    lemma raised : ((x \into Bin.Signed) < (x \into Bin.Signed) \add 1)%b.
    {
      mutatis mutandis (Bin.Signed -> \Integer), (\Nat.Fast -> \Nat) in |- *.
      ipso (Integer.Law.order.incrementation.extensivity _).
    }
    ipso (_ \disj (Closure.Reflexive.Law.left.absorption &low &raised)).
  }
  lemma raised_high : ((x \into Bin.Signed) \add 1 <= (Max \into Bin.Signed))%b.
  {
    mutatis mutandis (Bin.Signed -> \Integer), (\Nat.Fast -> \Nat) in &below |- *.
    ipso (modus aequans (Integer.Law.order.incrementation.specification _ _), &below).
  }
  ipso (wrapping.retraction ((&x \into Bin.Signed) \add 1)%b (&raised_low \conj &raised_high)).
Qed.

(* Signed.Model.Law.incrementation.extensivity *)
Theorem extensivity : \forall (x : T), \neg (x = Max) -> x < x \add One.
Proof.
  intros x h.
  lemma g : ((x \into Bin.Signed) < (x \into Bin.Signed) \add 1)%b.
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
    intro e.
    leibniz &e in &g.
    match (bound.range &y) with | _ high end.
    ex (Ordered.irreflexivity (Max \into Bin.Signed)
          (Closure.Reflexive.Law.right.absorption &g &high))
      quodlibet.
  }
  lemma step : ((x \into Bin.Signed) \add 1 <= (y \into Bin.Signed))%b.
  {
    mutatis mutandis (Bin.Signed -> \Integer), (\Nat.Fast -> \Nat) in &g |- *.
    ipso (modus aequans (Integer.Law.order.incrementation.specification _ _), &g).
  }
  match &step with | same | smaller end.
  - lemma e : ((x \add One) \into Bin.Signed) = (y \into Bin.Signed).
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
      -> ((x \sub One) \into Bin.Signed) = ((x \into Bin.Signed) \sub 1)%b.
Proof.
  intros x h.
  match (bound.range &x) with | low high end.
  lemma above : (Bin.Signed.Negative half < (x \into Bin.Signed))%b.
  {
    match &low with | same | larger end.
    - lemma e : (Min \into Bin.Signed) = (x \into Bin.Signed).
      {
        leibniz minimum.specification in |- *.
        ipso &same.
      }
      ex (&h (symm (injectivity &e))) quodlibet.
    - ipso &larger.
  }
  lemma differenced : x \sub One = interpret.bin.signed ((x \into Bin.Signed) \sub 1)%b.
  {
    leibniz
      -> (wrapping.difference &x One),
      -> one.specification
      in |- *.
    quod idem est.
  }
  leibniz &differenced in |- *.
  lemma lowered_low : (Bin.Signed.Negative half <= (x \into Bin.Signed) \sub 1)%b.
  {
    lemma least : (Bin.Signed.Negative half \add 1 <= (x \into Bin.Signed))%b.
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
        : (Bin.Signed.Negative half \add 1 \sub 1 < (x \into Bin.Signed) \sub 1)%b.
      {
        mutatis mutandis (Bin.Signed -> \Integer), (\Nat.Fast -> \Nat) in &smaller |- *.
        ipso (Integer.Law.order.subtraction.left.monotonicity _ _ _ &smaller).
      }
      leibniz &restored in &lowered.
      disj _, &lowered.
  }
  lemma lowered_high : ((x \into Bin.Signed) \sub 1 <= (Max \into Bin.Signed))%b.
  {
    lemma lowered : ((x \into Bin.Signed) \sub 1 < (x \into Bin.Signed))%b.
    {
      mutatis mutandis (Bin.Signed -> \Integer), (\Nat.Fast -> \Nat) in |- *.
      ipso (Integer.Law.order.decrementation.extensivity _).
    }
    ipso (_ \disj (Closure.Reflexive.Law.right.absorption &lowered &high)).
  }
  ipso
    (wrapping.retraction ((&x \into Bin.Signed) \sub 1)%b (&lowered_low \conj &lowered_high)).
Qed.

(* Signed.Model.Law.decrementation.extensivity *)
Theorem extensivity : \forall (x : T), \neg (x = Min) -> x \sub One < x.
Proof.
  intros x h.
  lemma g : ((x \into Bin.Signed) \sub 1 < (x \into Bin.Signed))%b.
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
