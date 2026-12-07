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
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Typeclass.Ordered.

Local Unset Elimination Schemes.

(* A number below [d] is its own remainder by [d]. *)
(* Unsigned.remainder_identity *)
Local Lemma remainder_identity
  : forall (n : Nat0.Fast) (d : Nat.Fast),
      (n < Nat0.Fast.Positive d)%nat0_fast -> (n %. d)%nat0_fast = n.
Proof.
  intros n d h.
  mutatis mutandis in &h |- *.
  ipso (Nat0.modulo.identity _ _ &h).
Qed.

(* Unsigned.divisor_positivity *)
Local Lemma divisor_positivity : forall (d : Nat.Fast), (0 < Nat0.Fast.Positive d)%nat0_fast.
Proof.
  intro d.
  simpl Nat0.Fast.LessThan in |- *.
  exists &d.
  quod idem est.
Qed.

(* Two to a power is above one. *)
(* Unsigned.unit_exceedance *)
Local Lemma unit_exceedance
  : forall (m : Nat.Fast) (b : Nat.Fast),
      Nat0.Fast.Positive m
      = Nat0.Fast.shift.left 1%nat0_fast (Nat0.Fast.Positive b) ->
      (1 < Nat0.Fast.Positive m)%nat0_fast.
Proof.
  intros m b s.
  lemma unary
    : forall (p : Nat) (q : Nat),
        Nat0.Positive p = Nat0.shift.left (Nat0.Positive Nat.One) (Nat0.Positive q) ->
        (Nat0.Positive Nat.One < Nat0.Positive p)%n0.
  {
    intros p q e.
    simpl Nat0.shift.left, Nat0.power in &e.
    leibniz
      (Nat0.multiplication.left.identity
        (Nat0.Positive (Nat.Successor Nat.One ^ &q)%n))
      in &e.
    leibniz &e in |- *.
    lemma next : (Nat.One < Nat.Successor Nat.One)%n.
    {
      simpl Nat.LessThan in |- *.
      exists Nat.One.
      quod idem est.
    }
    lemma wide : (Nat.One < Nat.Successor Nat.One ^ &q)%n.
    {
      ipso
        (Closure.Reflexive.right.absorption &next
          (Nat.exponentiation.order.extensivity (Nat.Successor Nat.One) &q)).
    }
    let proof facto
      := modus aequans
           (Nat0.positive.order.embedding Nat.One (Nat.Successor Nat.One ^ &q)%n), &wide.
    ipso facto.
  }
  mutatis mutandis in &s |- *.
  ipso (&unary _ _ &s).
Qed.

(* A sum below twice [d] is its remainder by [d], plus [d] when the sum is
 * not below [d].
 *)
(* Unsigned.sum_wrapping *)
Local Lemma sum_wrapping
  : forall (s : Nat0.Fast) (d : Nat.Fast),
      (s < Nat0.Fast.Positive d + Nat0.Fast.Positive d)%nat0_fast ->
      s
      = (Bit.convert.into.nat0.fast
           match Nat0.Fast.compare s (Nat0.Fast.Positive d) with
           | Comparison.Less    => 0%bit
           | Comparison.Equal   => 1%bit
           | Comparison.Greater => 1%bit
           end
         * Nat0.Fast.Positive d
         + s %. d)%nat0_fast.
Proof.
  intros s d h.
  lemma unary
    : forall (n : Nat0) (k : Nat),
        (n < Nat0.Positive k + Nat0.Positive k)%n0 ->
        ~ (n < Nat0.Positive k)%n0 ->
        (n = Nat0.Positive k + (n %. k))%n0.
  {
    intros n k below above.
    let proof least := modus aequans (Closure.Reflexive.negation &n (Nat0.Positive &k)), &above.
    let proof split := Nat0.subtraction.saturating.specification &least.
    lemma small : (Nat0.sub.saturating &n (Nat0.Positive &k) < Nat0.Positive &k)%n0.
    {
      lemma wide
        : (Nat0.Positive &k + Nat0.sub.saturating &n (Nat0.Positive &k)
            < Nat0.Positive &k + Nat0.Positive &k)%n0.
      {
        leibniz &split in |- *.
        ipso &below.
      }
      ipso (Nat0.addition.order.strict.cancellation _ _ _ &wide).
    }
    lemma sum
      : ((Nat0.Positive Nat.One * Nat0.Positive &k)
          + Nat0.sub.saturating &n (Nat0.Positive &k) = &n)%n0.
    {
      leibniz (Nat0.multiplication.left.identity (Nat0.Positive &k)) in |- *.
      ipso &split.
    }
    match (Nat0.division.uniqueness _ _ _ _ (conjoin &sum, &small)) with | _ rest end.
    leibniz &rest in |- *.
    ipso &split.
  }
  lemma wrapped
    : ~ (s < Nat0.Fast.Positive d)%nat0_fast -> (s = Nat0.Fast.Positive d + s %. d)%nat0_fast.
  {
    intro above.
    mutatis mutandis in &h, &above |- *.
    ipso (&unary _ _ &h &above).
  }
  let proof spec := Nat0.Fast.comparison.specification &s (Nat0.Fast.Positive &d).
  match &spec with | strict _ end.
  match (Nat0.Fast.compare &s (Nat0.Fast.Positive &d)) with | Less | Equal | Greater end |- c.
  - let proof less := modus aequans &strict, (refl Comparison.Less).
    leibniz (remainder_identity &s &d &less) in |- *.
    quod idem est.
  - lemma above : ~ (s < Nat0.Fast.Positive d)%nat0_fast.
    {
      simpl (~ _) in |- *.
      intro l.
      let proof e := modus aequans &strict, &l.
      ex &e quodlibet.
    }
    ipso (&wrapped &above).
  - lemma above : ~ (s < Nat0.Fast.Positive d)%nat0_fast.
    {
      simpl (~ _) in |- *.
      intro l.
      let proof e := modus aequans &strict, &l.
      ex &e quodlibet.
    }
    ipso (&wrapped &above).
Qed.

(* A difference taken with [d] lent: where [x] is below [t] the loan stays,
 * and elsewhere the remainder by [d] gives it back.
 *)
(* Unsigned.difference_wrapping *)
Local Lemma difference_wrapping
  : forall (x : Nat0.Fast) (t : Nat0.Fast) (d : Nat.Fast),
      (x < Nat0.Fast.Positive d)%nat0_fast ->
      (t <= Nat0.Fast.Positive d)%nat0_fast ->
      (x
        + Bit.convert.into.nat0.fast
            match Nat0.Fast.compare x t with
            | Comparison.Less    => 1%bit
            | Comparison.Equal   => 0%bit
            | Comparison.Greater => 0%bit
            end
          * Nat0.Fast.Positive d
        = t + Nat0.Fast.sub.saturating (x + Nat0.Fast.Positive d) t %. d)%nat0_fast.
Proof.
  intros x t d small bound.
  lemma reach
    : forall (a : Nat0) (b : Nat0) (k : Nat),
        (b <= Nat0.Positive k)%n0 -> (b <= a + Nat0.Positive k)%n0.
  {
    intros a b k le.
    ipso
      (Closure.Reflexive.transitivity _ _ _ &le
        (Nat0.addition.right.order.extensivity &a (Nat0.Positive &k))).
  }
  lemma lent
    : forall (a : Nat0) (b : Nat0) (k : Nat),
        (b <= Nat0.Positive k)%n0 ->
        (a < b)%n0 ->
        (a + Nat0.Positive k
          = b + (Nat0.sub.saturating (a + Nat0.Positive k) b %. k))%n0.
  {
    intros a b k le less.
    let proof split := Nat0.subtraction.saturating.specification (&reach &a &b &k &le).
    lemma rest : (Nat0.sub.saturating (&a + Nat0.Positive &k) &b < Nat0.Positive &k)%n0.
    {
      lemma wide
        : (&b + Nat0.sub.saturating (&a + Nat0.Positive &k) &b < &b + Nat0.Positive &k)%n0.
      {
        leibniz
          &split,
          (Nat0.addition.commutativity &a (Nat0.Positive &k)),
          (Nat0.addition.commutativity &b (Nat0.Positive &k))
          in |- *.
        ipso (Nat0.addition.order.strict.monotonicity (Nat0.Positive &k) &a &b &less).
      }
      ipso (Nat0.addition.order.strict.cancellation _ _ _ &wide).
    }
    leibniz (Nat0.modulo.identity _ _ &rest) in |- *.
    ipso &split.
  }
  lemma kept
    : forall (a : Nat0) (b : Nat0) (k : Nat),
        (a < Nat0.Positive k)%n0 ->
        (b <= Nat0.Positive k)%n0 ->
        ~ (a < b)%n0 ->
        (a = b + (Nat0.sub.saturating (a + Nat0.Positive k) b %. k))%n0.
  {
    intros a b k low le above.
    let proof least := modus aequans (Closure.Reflexive.negation &a &b), &above.
    let proof near := Nat0.subtraction.saturating.specification &least.
    let proof far := Nat0.subtraction.saturating.specification (&reach &a &b &k &le).
    lemma rest : (Nat0.sub.saturating &a &b < Nat0.Positive &k)%n0.
    {
      lemma under : (Nat0.sub.saturating &a &b <= &a)%n0.
      {
        let proof wide
          := Nat0.addition.right.order.extensivity &b (Nat0.sub.saturating &a &b).
        leibniz &near in &wide.
        ipso &wide.
      }
      ipso (Closure.Reflexive.left.absorption &under &low).
    }
    lemma whole
      : (&b + Nat0.sub.saturating (&a + Nat0.Positive &k) &b
          = &b + (Nat0.Positive &k + Nat0.sub.saturating &a &b))%n0.
    {
      leibniz
        &far,
        (Nat0.addition.commutativity (Nat0.Positive &k) (Nat0.sub.saturating &a &b)),
        <- (Nat0.addition.associativity &b (Nat0.sub.saturating &a &b) (Nat0.Positive &k)),
        &near
        in |- *.
      quod idem est.
    }
    lemma sum
      : ((Nat0.Positive Nat.One * Nat0.Positive &k) + Nat0.sub.saturating &a &b
          = Nat0.sub.saturating (&a + Nat0.Positive &k) &b)%n0.
    {
      leibniz (Nat0.multiplication.left.identity (Nat0.Positive &k)) in |- *.
      ipso (Nat0.addition.left.cancellation &whole).
    }
    match (Nat0.division.uniqueness _ _ _ _ (conjoin &sum, &rest)) with | _ remainder end.
    leibniz &remainder in |- *.
    ipso &near.
  }
  lemma returned
    : ~ (x < t)%nat0_fast ->
      (x + Bit.convert.into.nat0.fast 0%bit * Nat0.Fast.Positive d
        = t + Nat0.Fast.sub.saturating (x + Nat0.Fast.Positive d) t %. d)%nat0_fast.
  {
    intro above.
    lemma facto
      : (x = t + Nat0.Fast.sub.saturating (x + Nat0.Fast.Positive d) t %. d)%nat0_fast.
    {
      mutatis mutandis in &small, &bound, &above |- *.
      ipso (&kept _ _ _ &small &bound &above).
    }
    match (Nat0.Fast.addition.identity &x) with | _ right end.
    lemma shape
      : (x + Bit.convert.into.nat0.fast 0%bit * Nat0.Fast.Positive d = x)%nat0_fast.
    {
      ipso &right.
    }
    leibniz &shape in |- *.
    ipso facto.
  }
  let proof spec := Nat0.Fast.comparison.specification &x &t.
  match &spec with | strict _ end.
  match (Nat0.Fast.compare &x &t) with | Less | Equal | Greater end |- c.
  - let proof less := modus aequans &strict, (refl Comparison.Less).
    lemma facto
      : (x + Nat0.Fast.Positive d
          = t + Nat0.Fast.sub.saturating (x + Nat0.Fast.Positive d) t %. d)%nat0_fast.
    {
      mutatis mutandis in &bound, &less |- *.
      ipso (&lent _ _ _ &bound &less).
    }
    ipso facto.
  - lemma above : ~ (x < t)%nat0_fast.
    {
      simpl (~ _) in |- *.
      intro l.
      let proof e := modus aequans &strict, &l.
      ex &e quodlibet.
    }
    ipso (&returned &above).
  - lemma above : ~ (x < t)%nat0_fast.
    {
      simpl (~ _) in |- *.
      intro l.
      let proof e := modus aequans &strict, &l.
      ex &e quodlibet.
    }
    ipso (&returned &above).
Qed.

(* What an unsigned fixed-width integer is made from: its bits, how they are
 * read as a number and written from one, their shifts, and the laws of these.
 * Each [Parameter] is a field that every width fills, not an axiom.
 *)
Module Type Width. (* Unsigned.Width *)

(* Unsigned.Width.Bits *)
Parameter Inline Bits : Type.

(* The number of bits. *)
(* Unsigned.Width.bits *)
Parameter Inline bits : Nat.Fast.

(* The number of values, two to the power of [bits]. *)
(* Unsigned.Width.modulus *)
Parameter Inline modulus : Nat.Fast.

Module modulus. (* Unsigned.Width.modulus *)

(* Unsigned.Width.modulus.specification *)
Parameter specification
  : Nat0.Fast.Positive modulus = Nat0.Fast.shift.left 1%nat0_fast (Nat0.Fast.Positive bits).

End modulus. (* Unsigned.Width.modulus *)

Module convert. (* Unsigned.Width.convert *)

Module into. (* Unsigned.Width.convert.into *)

Module nat0. (* Unsigned.Width.convert.into.nat0 *)

(* Unsigned.Width.convert.into.nat0.fast *)
Parameter Inline fast : Bits -> Nat0.Fast.

End nat0. (* Unsigned.Width.convert.into.nat0 *)

End into. (* Unsigned.Width.convert.into *)

Module from. (* Unsigned.Width.convert.from *)

Module nat0. (* Unsigned.Width.convert.from.nat0 *)

(* Unsigned.Width.convert.from.nat0.fast *)
Parameter Inline fast : Nat0.Fast -> Bits.

End nat0. (* Unsigned.Width.convert.from.nat0 *)

End from. (* Unsigned.Width.convert.from *)

End convert. (* Unsigned.Width.convert *)

Module shift. (* Unsigned.Width.shift *)

(* Unsigned.Width.shift.left *)
Parameter Inline left : Bits -> Nat0.Fast -> Bits.
(* Unsigned.Width.shift.right *)
Parameter Inline right : Bits -> Nat0.Fast -> Bits.

End shift. (* Unsigned.Width.shift *)

Module conversion. (* Unsigned.Width.conversion *)

(* Unsigned.Width.conversion.boundedness *)
Parameter boundedness
  : forall (x : Bits), (convert.into.nat0.fast x < Nat0.Fast.Positive modulus)%nat0_fast.

(* Unsigned.Width.conversion.reduction *)
Parameter reduction
  : forall (n : Nat0.Fast),
      convert.into.nat0.fast (convert.from.nat0.fast n) = (n %. modulus)%nat0_fast.

(* Unsigned.Width.conversion.section *)
Parameter section
  : forall (x : Bits), convert.from.nat0.fast (convert.into.nat0.fast x) = x.

Module shifting. (* Unsigned.Width.conversion.shifting *)

(* Unsigned.Width.conversion.shifting.left *)
Parameter left
  : forall (x : Bits) (k : Nat0.Fast),
      (convert.into.nat0.fast (shift.left x k)
        = Nat0.Fast.shift.left (convert.into.nat0.fast x) k %. modulus)%nat0_fast.

(* Unsigned.Width.conversion.shifting.right *)
Parameter right
  : forall (x : Bits) (k : Nat0.Fast),
      convert.into.nat0.fast (shift.right x k)
      = Nat0.Fast.shift.right (convert.into.nat0.fast x) k.

End shifting. (* Unsigned.Width.conversion.shifting *)

End conversion. (* Unsigned.Width.conversion *)

End Width. (* Unsigned.Width *)

(* The unsigned integer of a width: its type, its operations through the
 * number its bits are read as, and their laws, for every width.
 *)
Module Laws (W : Width). (* Unsigned.Laws *)

(* Unsigned.Laws.T *)
Inductive T : Type :=
  | introduction : W.Bits -> T.

(* The number of values, the arithmetic wrapping modulo it. *)
(* Unsigned.Laws.modulus *)
(* [Nat.Fast] *)
Definition modulus := W.modulus.

(* Unsigned.Laws.Zero *)
(* [T] *)
Definition Zero := Laws.introduction (W.convert.from.nat0.fast 0%nat0_fast).

(* Unsigned.Laws.One *)
(* [T] *)
Definition One := Laws.introduction (W.convert.from.nat0.fast 1%nat0_fast).

(* The greatest value, one below the modulus: every bit set. *)
(* Unsigned.Laws.Max *)
(* [T] *)
Definition Max :=
  Laws.introduction
    (W.convert.from.nat0.fast
      (Nat0.Fast.sub.saturating (Nat0.Fast.Positive modulus) 1%nat0_fast)).

Module shift. (* Unsigned.Laws.shift *)

(* Unsigned.Laws.shift.left *)
(* [T -> Nat0.Fast -> T] *)
Definition left := fun (x : T) (k : Nat0.Fast) .
  match x with
  | Laws.introduction a => Laws.introduction (W.shift.left a k)
  end.

(* Unsigned.Laws.shift.right *)
(* [T -> Nat0.Fast -> T] *)
Definition right := fun (x : T) (k : Nat0.Fast) .
  match x with
  | Laws.introduction a => Laws.introduction (W.shift.right a k)
  end.

End shift. (* Unsigned.Laws.shift *)

Module append. (* Unsigned.Laws.append *)

(* [x] with [b] written after its lowest bit, the highest bit dropped; [10]
 * is two in binary digits.
 *)
(* Unsigned.Laws.append.bit *)
(* [Bit -> T -> T] *)
Definition bit := fun (b : Bit) (x : T) .
  match x with
  | Laws.introduction a =>
      Laws.introduction
        (W.convert.from.nat0.fast
          (10 * W.convert.into.nat0.fast a + Bit.convert.into.nat0.fast b)%nat0_fast)
  end.

End append. (* Unsigned.Laws.append *)

Module add. (* Unsigned.Laws.add *)

Module with'. (* Unsigned.Laws.add.with' *)

(* The carry out and the sum of [carried + x + y]: the carry is set when the
 * sum of the numbers is not below the modulus.
 *)
(* Unsigned.Laws.add.with'.carry *)
(* [Bit -> T -> T -> Product Bit T] *)
Definition carry := fun (carried : Bit) (x : T) (y : T) .
  match x, y with
  | Laws.introduction a, Laws.introduction b =>
      let sum :=
        (Bit.convert.into.nat0.fast carried
          + W.convert.into.nat0.fast a + W.convert.into.nat0.fast b)%nat0_fast in
      (match Nat0.Fast.compare sum (Nat0.Fast.Positive modulus) with
        | Comparison.Less    => 0%bit
        | Comparison.Equal   => 1%bit
        | Comparison.Greater => 1%bit
        end,
        Laws.introduction (W.convert.from.nat0.fast sum))%prod
  end.

End with'. (* Unsigned.Laws.add.with' *)

End add. (* Unsigned.Laws.add *)

(* Unsigned.Laws.add *)
(* [T -> T -> T] *)
Definition add := fun (x : T) (y : T) .
  match x, y with
  | Laws.introduction a, Laws.introduction b =>
      Laws.introduction
        (W.convert.from.nat0.fast
          (W.convert.into.nat0.fast a + W.convert.into.nat0.fast b)%nat0_fast)
  end.

Module sub. (* Unsigned.Laws.sub *)

Module with'. (* Unsigned.Laws.sub.with' *)

(* The borrow out and the difference of [x - y - borrowed]: the borrow is set
 * when the number of [x] is below what is taken from it, and the modulus is
 * lent to [x] before the subtraction.
 *)
(* Unsigned.Laws.sub.with'.borrow *)
(* [Bit -> T -> T -> Product Bit T] *)
Definition borrow := fun (borrowed : Bit) (x : T) (y : T) .
  match x, y with
  | Laws.introduction a, Laws.introduction b =>
      let taken :=
        (Bit.convert.into.nat0.fast borrowed + W.convert.into.nat0.fast b)%nat0_fast in
      (match Nat0.Fast.compare (W.convert.into.nat0.fast a) taken with
        | Comparison.Less    => 1%bit
        | Comparison.Equal   => 0%bit
        | Comparison.Greater => 0%bit
        end,
        Laws.introduction
          (W.convert.from.nat0.fast
            (Nat0.Fast.sub.saturating
              (W.convert.into.nat0.fast a + Nat0.Fast.Positive modulus)%nat0_fast taken)))%prod
  end.

End with'. (* Unsigned.Laws.sub.with' *)

End sub. (* Unsigned.Laws.sub *)

(* Unsigned.Laws.sub *)
(* [T -> T -> T] *)
Definition sub := fun (x : T) (y : T) .
  match x, y with
  | Laws.introduction a, Laws.introduction b =>
      Laws.introduction
        (W.convert.from.nat0.fast
          (Nat0.Fast.sub.saturating
            (W.convert.into.nat0.fast a + Nat0.Fast.Positive modulus)%nat0_fast
            (W.convert.into.nat0.fast b)))
  end.

(* The two's complement: [x] taken from [Zero], wrapping. *)
(* Unsigned.Laws.negate *)
(* [T -> T] *)
Definition negate := fun (x : T) . sub Zero x.

(* Unsigned.Laws.mul *)
(* [T -> T -> T] *)
Definition mul := fun (x : T) (y : T) .
  match x, y with
  | Laws.introduction a, Laws.introduction b =>
      Laws.introduction
        (W.convert.from.nat0.fast
          (W.convert.into.nat0.fast a * W.convert.into.nat0.fast b)%nat0_fast)
  end.

Module convert. (* Unsigned.Laws.convert *)

Module into. (* Unsigned.Laws.convert.into *)

(* Unsigned.Laws.convert.into.bits *)
(* [T -> W.Bits] *)
Definition bits := fun (x : T) .
  match x with
  | Laws.introduction a => a
  end.

Module nat0. (* Unsigned.Laws.convert.into.nat0 *)

(* The bits read as a number in base two, the most significant first. *)
(* Unsigned.Laws.convert.into.nat0.fast *)
(* [T -> Nat0.Fast] *)
Definition fast := fun (x : T) .
  match x with
  | Laws.introduction a => W.convert.into.nat0.fast a
  end.

End nat0. (* Unsigned.Laws.convert.into.nat0 *)

Module bin. (* Unsigned.Laws.convert.into.bin *)

(* The value as a [Bin.Signed], through [convert.into.nat0.fast]. *)
(* Unsigned.Laws.convert.into.bin.signed *)
(* [T -> Bin.Signed] *)
Definition signed := fun (x : T) . Bin.Signed.convert.from.nat0.fast (convert.into.nat0.fast x).

End bin. (* Unsigned.Laws.convert.into.bin *)

(* [x] as a literal, in decimal. *)
(* Unsigned.Laws.convert.into.numeral *)
(* [T -> Literal.Unsigned] *)
Definition numeral := fun (x : T) .
  Literal.Unsigned.DEC (Nat0.Fast.convert.into.dec (convert.into.nat0.fast x)).

End into. (* Unsigned.Laws.convert.into *)

Module from. (* Unsigned.Laws.convert.from *)

(* Unsigned.Laws.convert.from.bits *)
(* [W.Bits -> T] *)
Definition bits := fun (a : W.Bits) . Laws.introduction a.

Module nat. (* Unsigned.Laws.convert.from.nat *)

(* [p] modulo the modulus. *)
(* Unsigned.Laws.convert.from.nat.fast *)
(* [Nat.Fast -> T] *)
Definition fast := fun (p : Nat.Fast) .
  Laws.introduction (W.convert.from.nat0.fast (Nat0.Fast.Positive p)).

End nat. (* Unsigned.Laws.convert.from.nat *)

Module nat0. (* Unsigned.Laws.convert.from.nat0 *)

(* [n] modulo the modulus. The case analysis comes first, so that the
 * conversion of a number that is a variable does not unfold into its bits.
 *)
(* Unsigned.Laws.convert.from.nat0.fast *)
(* [Nat0.Fast -> T] *)
Definition fast := fun (n : Nat0.Fast) .
  match n with
  | Nat0.Fast.Zero       => Zero
  | Nat0.Fast.Positive p => convert.from.nat.fast p
  end.

End nat0. (* Unsigned.Laws.convert.from.nat0 *)

Module bin. (* Unsigned.Laws.convert.from.bin *)

(* [z] modulo the modulus, a negative [z] counted down from it. *)
(* Unsigned.Laws.convert.from.bin.signed *)
(* [Bin.Signed -> T] *)
Definition signed := fun (z : Bin.Signed) .
  match z with
  | Bin.Signed.Negative p => negate (convert.from.nat.fast p)
  | Bin.Signed.Zero       => Zero
  | Bin.Signed.Positive p => convert.from.nat.fast p
  end.

End bin. (* Unsigned.Laws.convert.from.bin *)

(* A literal below the modulus, in decimal or hexadecimal, read in binary;
 * any larger is refused.
 *)
(* Unsigned.Laws.convert.from.numeral *)
(* [Literal.Unsigned -> Option T] *)
Definition numeral := fun (u : Literal.Unsigned) .
  let value :=
    match u with
    | Literal.Unsigned.DEC d => Nat0.Fast.convert.from.dec 0%nat0_fast d
    | Literal.Unsigned.HEX h => Nat0.Fast.convert.from.hex 0%nat0_fast h
    end in
  match Nat0.Fast.compare value (Nat0.Fast.Positive modulus) with
  | Comparison.Less    => Some (convert.from.nat0.fast value)
  | Comparison.Equal   => None
  | Comparison.Greater => None
  end.

End from. (* Unsigned.Laws.convert.from *)

End convert. (* Unsigned.Laws.convert *)

(* From here to the end of the module a [T] stands where a [Nat0.Fast] is
 * expected, read as its value; the conversion is printed.
 *)
Local Coercion convert.into.nat0.fast : T >-> Nat0.Fast.
Add Printing Coercion convert.into.nat0.fast.

Module mul. (* Unsigned.Laws.mul *)

Module with'. (* Unsigned.Laws.mul.with' *)

(* The flag and the wrapped product: the flag is set when the product of the
 * values is not below the modulus, as the high half of the full product is
 * then not zero.
 *)
(* Unsigned.Laws.mul.with'.overflow *)
(* [T -> T -> Product Bit T] *)
Definition overflow := fun (x : T) (y : T) .
  (match Nat0.Fast.compare (convert.into.nat0.fast x * convert.into.nat0.fast y)%nat0_fast
          (Nat0.Fast.Positive modulus) with
    | Comparison.Less    => 0%bit
    | Comparison.Equal   => 1%bit
    | Comparison.Greater => 1%bit
    end,
    mul x y)%prod.

End with'. (* Unsigned.Laws.mul.with' *)

End mul. (* Unsigned.Laws.mul *)

(* The quotient through [Nat0.Fast], [None] when [y] is zero. It is at most
 * [x], so it always fits.
 *)
(* Unsigned.Laws.divide *)
(* [T -> T -> Option T] *)
Definition divide := fun (x : T) (y : T) .
  match convert.into.nat0.fast y with
  | Nat0.Fast.Zero       => None
  | Nat0.Fast.Positive d => Some (convert.from.nat0.fast (x /. d)%nat0_fast)
  end.

(* The remainder through [Nat0.Fast], [None] when [y] is zero. *)
(* Unsigned.Laws.modulo *)
(* [T -> T -> Option T] *)
Definition modulo := fun (x : T) (y : T) .
  match convert.into.nat0.fast y with
  | Nat0.Fast.Zero       => None
  | Nat0.Fast.Positive d => Some (convert.from.nat0.fast (x %. d)%nat0_fast)
  end.

(* Unsigned.Laws.LessThan *)
(* [T -> T -> Prop] *)
Definition LessThan := fun (x : T) (y : T) .
  (convert.into.nat0.fast x < convert.into.nat0.fast y)%nat0_fast.

(* Unsigned.Laws.LessThanOrEqualTo *)
(* [T -> T -> Prop] *)
Definition LessThanOrEqualTo := Closure.Reflexive LessThan.

(* Unsigned.Laws.compare *)
(* [T -> T -> Comparison] *)
Definition compare := fun (x : T) (y : T) .
  Nat0.Fast.compare (convert.into.nat0.fast x) (convert.into.nat0.fast y).

Local Notation "x + y" := (add x y) (only parsing)
  : principia_unsigned_scope.
Local Notation "x - y" := (sub x y) (only parsing)
  : principia_unsigned_scope.
Local Notation "- x" := (negate x)
  (at level 35, right associativity, only parsing)
  : principia_unsigned_scope.
Local Notation "x * y" := (mul x y) (only parsing)
  : principia_unsigned_scope.
Local Notation "x /. y" := (divide x y) (only parsing)
  : principia_unsigned_scope.
Local Notation "x %. y" := (modulo x y) (only parsing)
  : principia_unsigned_scope.
Local Notation "x < y" := (LessThan x y) (only parsing)
  : principia_unsigned_scope.
Local Notation "x <= y" := (LessThanOrEqualTo x y) (only parsing)
  : principia_unsigned_scope.
#[local] Bind Scope principia_unsigned_scope with T.
Local Open Scope principia_unsigned_scope.

Module conversion. (* Unsigned.Laws.conversion *)

(* Unsigned.Laws.conversion.boundedness *)
Theorem boundedness : forall (x : T), (x < modulus)%nat0_fast.
Proof.
  intros x.
  match &x with | introduction a end.
  ipso (W.conversion.boundedness &a).
Qed.

(* Unsigned.Laws.conversion.reduction *)
Theorem reduction
  : forall (n : Nat0.Fast),
      convert.into.nat0.fast (convert.from.nat0.fast n) = (n %. modulus)%nat0_fast.
Proof.
  intros n.
  match &n with | Zero | Positive p end.
  - ipso (W.conversion.reduction 0%nat0_fast).
  - ipso (W.conversion.reduction (Nat0.Fast.Positive &p)).
Qed.

(* Unsigned.Laws.conversion.zero *)
Theorem zero : convert.into.nat0.fast Zero = 0%nat0_fast.
Proof.
  let proof read := conversion.reduction 0%nat0_fast.
  leibniz (remainder_identity 0%nat0_fast modulus (divisor_positivity modulus)) in &read.
  ipso &read.
Qed.

(* Unsigned.Laws.conversion.one *)
Theorem one : convert.into.nat0.fast One = 1%nat0_fast.
Proof.
  let proof read := conversion.reduction 1%nat0_fast.
  leibniz
    (remainder_identity 1%nat0_fast modulus
      (unit_exceedance modulus W.bits W.modulus.specification))
    in &read.
  ipso &read.
Qed.

(* Unsigned.Laws.conversion.injectivity *)
Theorem injectivity
  : forall {x : T} {y : T}, convert.into.nat0.fast x = convert.into.nat0.fast y -> x = y.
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
(* Unsigned.Laws.conversion.carry *)
Theorem carry
  : forall (carry : Bit) (x : T) (y : T),
      (Bit.convert.into.nat0.fast carry + x + y
        = modulus * Bit.convert.into.nat0.fast (pi_1 (add.with'.carry carry x y))%prod
          + (pi_2 (add.with'.carry carry x y))%prod)%nat0_fast.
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
    := sum_wrapping (Bit.convert.into.nat0.fast &carry + &u + &v)%nat0_fast modulus &below.
  leibniz
    (Nat0.Fast.multiplication.commutativity
      (Nat0.Fast.Positive modulus)
      (Bit.convert.into.nat0.fast
        (pi_1
          (add.with'.carry &carry (Laws.introduction &a) (Laws.introduction &b)))%prod))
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

(* Unsigned.Laws.conversion.borrow *)
Theorem borrow
  : forall (borrow : Bit) (x : T) (y : T),
      (x + modulus * Bit.convert.into.nat0.fast (pi_1 (sub.with'.borrow borrow x y))%prod
        = y + Bit.convert.into.nat0.fast borrow
          + (pi_2 (sub.with'.borrow borrow x y))%prod)%nat0_fast.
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
    := difference_wrapping
         &u (Bit.convert.into.nat0.fast &borrow + &v)%nat0_fast modulus &left &least.
  leibniz
    (Nat0.Fast.multiplication.commutativity
      (Nat0.Fast.Positive modulus)
      (Bit.convert.into.nat0.fast
        (pi_1
          (sub.with'.borrow &borrow (Laws.introduction &a) (Laws.introduction &b)))%prod)),
    (Nat0.Fast.addition.commutativity
      (convert.into.nat0.fast (Laws.introduction &b)) (Bit.convert.into.nat0.fast &borrow))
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

(* Unsigned.Laws.conversion.addition *)
Theorem addition
  : forall (x : T) (y : T),
      (convert.into.nat0.fast (x + y)%unsigned = (x + y) %. modulus)%nat0_fast.
Proof.
  intros x y.
  match &x with | introduction a end.
  match &y with | introduction b end.
  ipso
    (W.conversion.reduction
      (W.convert.into.nat0.fast &a + W.convert.into.nat0.fast &b)%nat0_fast).
Qed.

(* Unsigned.Laws.conversion.subtraction *)
Theorem subtraction
  : forall (x : T) (y : T),
      ((sub x y + y) %. modulus = x)%nat0_fast.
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
        + convert.into.nat0.fast &x
        = convert.into.nat0.fast (sub &x &y) + convert.into.nat0.fast &y
      /\ convert.into.nat0.fast &x < modulus)%nat0_fast.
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
          (convert.into.nat0.fast &x)),
        (conversion.borrow 0 &x &y),
        (Nat0.Fast.addition.commutativity
          (convert.into.nat0.fast &y) (Bit.convert.into.nat0.fast 0))
        in |- *.
      simpl in |- *.
      leibniz
        (Nat0.Fast.addition.commutativity
          (convert.into.nat0.fast &y)
          (convert.into.nat0.fast (pi_2 (sub.with'.borrow 0 &x &y))%prod))
        in |- *.
      quod idem est.
    - ipso (conversion.boundedness &x).
  }
  match &witness with | sum below end.
  mutatis mutandis in &sum, &below |- *.
  match (Nat0.division.uniqueness _ _ _ _ (conjoin &sum, &below)) with | _ facto end.
  ipso facto.
Qed.

(* Unsigned.Laws.conversion.negation *)
Theorem negation
  : forall (x : T),
      (((- x)%unsigned + x) %. modulus = 0)%nat0_fast.
Proof.
  intros x.
  simpl negate in |- *.
  leibniz (conversion.subtraction Zero &x), conversion.zero in |- *.
  quod idem est.
Qed.

(* Unsigned.Laws.conversion.appending *)
Theorem appending
  : forall (b : Bit) (x : T),
      (convert.into.nat0.fast (append.bit b x)
        = (10 * x + Bit.convert.into.nat0.fast b) %. modulus)%nat0_fast.
Proof.
  intros b x.
  match &x with | introduction a end.
  ipso
    (W.conversion.reduction
      (10 * W.convert.into.nat0.fast &a + Bit.convert.into.nat0.fast &b)%nat0_fast).
Qed.

(* Unsigned.Laws.conversion.section *)
Theorem section : forall (x : T), convert.from.nat0.fast (convert.into.nat0.fast x) = x.
Proof.
  intros x.
  match &x with | introduction a end.
  lemma unfolded
    : forall (n : Nat0.Fast),
        convert.from.nat0.fast n = Laws.introduction (W.convert.from.nat0.fast n).
  {
    intro n.
    match &n with | Zero | Positive p end; quod idem est.
  }
  ipso
    (trans
      (&unfolded (W.convert.into.nat0.fast &a)),
      (congru Laws.introduction, (W.conversion.section &a))).
Qed.

Module shifting. (* Unsigned.Laws.conversion.shifting *)

(* Unsigned.Laws.conversion.shifting.left *)
Theorem left
  : forall (x : T) (k : Nat0.Fast),
      (convert.into.nat0.fast (shift.left x k) = Nat0.Fast.shift.left x k %. modulus)%nat0_fast.
Proof.
  intros x k.
  match &x with | introduction a end.
  ipso (W.conversion.shifting.left &a &k).
Qed.

(* Unsigned.Laws.conversion.shifting.right *)
Theorem right
  : forall (x : T) (k : Nat0.Fast),
      convert.into.nat0.fast (shift.right x k) = Nat0.Fast.shift.right x k.
Proof.
  intros x k.
  match &x with | introduction a end.
  ipso (W.conversion.shifting.right &a &k).
Qed.

End shifting. (* Unsigned.Laws.conversion.shifting *)

(* Unsigned.Laws.conversion.multiplication *)
Theorem multiplication
  : forall (x : T) (y : T),
      (convert.into.nat0.fast (x * y)%unsigned = (x * y) %. modulus)%nat0_fast.
Proof.
  intros x y.
  match &x with | introduction a end.
  match &y with | introduction b end.
  ipso
    (W.conversion.reduction
      (W.convert.into.nat0.fast &a * W.convert.into.nat0.fast &b)%nat0_fast).
Qed.

(* Unsigned.Laws.conversion.division *)
Theorem division
  : forall (x : T) (y : T) (d : Nat.Fast),
      convert.into.nat0.fast y = Nat0.Fast.Positive d
      -> Option.map convert.into.nat0.fast (x /. y)%unsigned = Some (x /. d)%nat0_fast.
Proof.
  intros x y d e.
  lemma below : ((x /. &d) < modulus)%nat0_fast.
  {
    let proof bound := conversion.boundedness &x.
    mutatis mutandis in &bound |- *.
    match (Nat0.division.quotient.boundedness
            (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &x)) (Nat.Fast.convert.into.nat &d))
    with | same | smaller end.
    - leibniz &same in |- *.
      ipso &bound.
    - ipso (Nat0.order.strict.transitivity &smaller &bound).
  }
  simpl divide in |- *.
  leibniz &e in |- *.
  simpl Option.map in |- *.
  leibniz
    (conversion.reduction (x /. &d)%nat0_fast),
    (remainder_identity (x /. &d)%nat0_fast modulus &below)
    in |- *.
  quod idem est.
Qed.

(* Unsigned.Laws.conversion.modulo *)
Theorem modulo
  : forall (x : T) (y : T) (d : Nat.Fast),
      convert.into.nat0.fast y = Nat0.Fast.Positive d
      -> Option.map convert.into.nat0.fast (x %. y)%unsigned = Some (x %. d)%nat0_fast.
Proof.
  intros x y d e.
  lemma below : ((x %. &d) < modulus)%nat0_fast.
  {
    let proof bound := conversion.boundedness &y.
    leibniz &e in &bound.
    mutatis mutandis in &bound |- *.
    match (Nat0.division.specification
            (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &x)) (Nat.Fast.convert.into.nat &d))
    with | _ smaller end.
    ipso (Nat0.order.strict.transitivity &smaller &bound).
  }
  simpl modulo in |- *.
  leibniz &e in |- *.
  simpl Option.map in |- *.
  leibniz
    (conversion.reduction (x %. &d)%nat0_fast),
    (remainder_identity (x %. &d)%nat0_fast modulus &below)
    in |- *.
  quod idem est.
Qed.

(* Unsigned.Laws.conversion.comparison *)
Theorem comparison
  : forall (x : T) (y : T),
      compare x y = Nat0.Fast.compare (convert.into.nat0.fast x) (convert.into.nat0.fast y).
Proof.
  intros x y.
  quod idem est.
Qed.

Module bin. (* Unsigned.Laws.conversion.bin *)

Module signed. (* Unsigned.Laws.conversion.bin.signed *)

(* Unsigned.Laws.conversion.bin.signed.section *)
Theorem section : forall (x : T), convert.from.bin.signed (convert.into.bin.signed x) = x.
Proof.
  intros x.
  lemma through
    : forall (n : Nat0.Fast),
        convert.from.bin.signed (Bin.Signed.convert.from.nat0.fast n) = convert.from.nat0.fast n.
  {
    intros n.
    match &n with | Zero | Positive p end.
    - quod idem est.
    - quod idem est.
  }
  simpl convert.into.bin.signed in |- *.
  leibniz (&through (convert.into.nat0.fast &x)), (conversion.section &x) in |- *.
  quod idem est.
Qed.

End signed. (* Unsigned.Laws.conversion.bin.signed *)

End bin. (* Unsigned.Laws.conversion.bin *)

Module bits. (* Unsigned.Laws.conversion.bits *)

(* Unsigned.Laws.conversion.bits.retraction *)
Theorem retraction : forall (a : W.Bits), convert.into.bits (convert.from.bits a) = a.
Proof.
  intros a.
  quod idem est.
Qed.

(* Unsigned.Laws.conversion.bits.section *)
Theorem section : forall (x : T), convert.from.bits (convert.into.bits x) = x.
Proof.
  intros x.
  match &x with | introduction a end.
  quod idem est.
Qed.

End bits. (* Unsigned.Laws.conversion.bits *)

End conversion. (* Unsigned.Laws.conversion *)

(* The values as the residues modulo the modulus: the laws of addition,
 * subtraction and multiplication are read through them.
 *)
Module Residue <: Modular.Width. (* Unsigned.Laws.Residue *)

(* Unsigned.Laws.Residue.T *)
Definition T := T.
(* Unsigned.Laws.Residue.Zero *)
Definition Zero := Zero.
(* Unsigned.Laws.Residue.One *)
Definition One := One.

Module convert. (* Unsigned.Laws.Residue.convert *)

Module into. (* Unsigned.Laws.Residue.convert.into *)

Module nat0. (* Unsigned.Laws.Residue.convert.into.nat0 *)

(* Unsigned.Laws.Residue.convert.into.nat0.fast *)
Definition fast := convert.into.nat0.fast.

End nat0. (* Unsigned.Laws.Residue.convert.into.nat0 *)

End into. (* Unsigned.Laws.Residue.convert.into *)

End convert. (* Unsigned.Laws.Residue.convert *)

(* Unsigned.Laws.Residue.add *)
Definition add := add.
(* Unsigned.Laws.Residue.sub *)
Definition sub := sub.
(* Unsigned.Laws.Residue.negate *)
Definition negate := negate.
(* Unsigned.Laws.Residue.mul *)
Definition mul := mul.
(* Unsigned.Laws.Residue.modulus *)
Definition modulus := modulus.

Module conversion. (* Unsigned.Laws.Residue.conversion *)

(* Unsigned.Laws.Residue.conversion.zero *)
Definition zero := Laws.conversion.zero.
(* Unsigned.Laws.Residue.conversion.one *)
Definition one := Laws.conversion.one.
(* Unsigned.Laws.Residue.conversion.boundedness *)
Definition boundedness := Laws.conversion.boundedness.
(* Unsigned.Laws.Residue.conversion.injectivity *)
Definition injectivity := @Laws.conversion.injectivity.
(* Unsigned.Laws.Residue.conversion.addition *)
Definition addition := Laws.conversion.addition.
(* Unsigned.Laws.Residue.conversion.subtraction *)
Definition subtraction := Laws.conversion.subtraction.
(* Unsigned.Laws.Residue.conversion.negation *)
Definition negation := Laws.conversion.negation.
(* Unsigned.Laws.Residue.conversion.multiplication *)
Definition multiplication := Laws.conversion.multiplication.

End conversion. (* Unsigned.Laws.Residue.conversion *)

End Residue. (* Unsigned.Laws.Residue *)

Include Modular.Laws Residue.

Module order. (* Unsigned.Laws.order *)

Module strict. (* Unsigned.Laws.order.strict *)

(* Unsigned.Laws.order.strict.specification *)
Theorem specification
  : forall (x : T) (y : T),
      LessThan x y <-> Nat0.Fast.LessThan (convert.into.nat0.fast x) (convert.into.nat0.fast y).
Proof.
  intros x y.
  divide et impera.
  - intro h.
    ipso &h.
  - intro h.
    ipso &h.
Qed.

(* Unsigned.Laws.order.strict.transitivity *)
Theorem transitivity
  : forall {x : T} {y : T} {z : T}, x < y -> y < z -> x < z.
Proof.
  intros x y z h1 h2.
  let proof g1 := modus aequans (order.strict.specification &x &y), &h1.
  let proof g2 := modus aequans (order.strict.specification &y &z), &h2.
  let proof facto := modus aequans (order.strict.specification &x &z),
    (Nat0.Fast.order.strict.transitivity &g1 &g2).
  ipso facto.
Qed.

End strict. (* Unsigned.Laws.order.strict *)

(* Unsigned.Laws.order.specification *)
Theorem specification : forall (x : T) (y : T), x <= y <-> x = y \/ x < y.
Proof.
  intros x y.
  divide et impera.
  - intro h.
    ipso &h.
  - intro h.
    ipso &h.
Qed.

End order. (* Unsigned.Laws.order *)

Module flag. (* Unsigned.Laws.flag *)

Module addition. (* Unsigned.Laws.flag.addition *)

(* Unsigned.Laws.flag.addition.specification *)
Theorem specification
  : forall (x : T) (y : T),
      (convert.into.nat0.fast x + convert.into.nat0.fast y
        = Nat0.Fast.Positive modulus
          * Bit.convert.into.nat0.fast (pi_1 (add.with'.carry 0 x y))%prod
          + convert.into.nat0.fast (add x y))%nat0_fast.
Proof.
  intros x y.
  let proof carried := conversion.carry 0 &x &y.
  match &x with | introduction a end.
  match &y with | introduction b end.
  ipso &carried.
Qed.

End addition. (* Unsigned.Laws.flag.addition *)

Module subtraction. (* Unsigned.Laws.flag.subtraction *)

(* Unsigned.Laws.flag.subtraction.specification *)
Theorem specification
  : forall (x : T) (y : T),
      (convert.into.nat0.fast x
        + Nat0.Fast.Positive modulus
            * Bit.convert.into.nat0.fast (pi_1 (sub.with'.borrow 0 x y))%prod
        = convert.into.nat0.fast y + convert.into.nat0.fast (sub x y))%nat0_fast.
Proof.
  intros x y.
  lemma difference : sub &x &y = (pi_2 (sub.with'.borrow 0 &x &y))%prod.
  {
    match &x with | introduction a end.
    match &y with | introduction b end.
    quod idem est.
  }
  let proof b
    : (convert.into.nat0.fast &x
        + Nat0.Fast.Positive modulus
            * Bit.convert.into.nat0.fast (pi_1 (sub.with'.borrow 0 &x &y))%prod
      = (convert.into.nat0.fast &y + 0)
        + convert.into.nat0.fast (pi_2 (sub.with'.borrow 0 &x &y))%prod)%nat0_fast
    := conversion.borrow 0 &x &y.
  match (Nat0.Fast.addition.identity (convert.into.nat0.fast &y)) with | _ r end.
  leibniz &r in &b.
  leibniz &difference in |- *.
  ipso &b.
Qed.

End subtraction. (* Unsigned.Laws.flag.subtraction *)

Module multiplication. (* Unsigned.Laws.flag.multiplication *)

(* Unsigned.Laws.flag.multiplication.specification *)
Theorem specification
  : forall (x : T) (y : T),
      mul.with'.overflow x y
      = (match Nat0.Fast.compare (convert.into.nat0.fast x * convert.into.nat0.fast y)%nat0_fast
                (Nat0.Fast.Positive modulus) with
        | Comparison.Less    => 0%bit
        | Comparison.Equal   => 1%bit
        | Comparison.Greater => 1%bit
        end,
        mul x y)%prod.
Proof.
  intros x y.
  quod idem est.
Qed.

End multiplication. (* Unsigned.Laws.flag.multiplication *)

End flag. (* Unsigned.Laws.flag *)

Module maximum. (* Unsigned.Laws.maximum *)

(* [Max] is one below the modulus. *)
(* Unsigned.Laws.maximum.specification *)
Theorem specification : (convert.into.nat0.fast Max + 1 = Nat0.Fast.Positive modulus)%nat0_fast.
Proof.
  lemma unary
    : forall (k : Nat),
        (Nat0.sub.saturating (Nat0.Positive k) (Nat0.Positive Nat.One) < Nat0.Positive k
         /\ Nat0.sub.saturating (Nat0.Positive k) (Nat0.Positive Nat.One)
            + Nat0.Positive Nat.One
            = Nat0.Positive k)%n0.
  {
    intro k.
    let proof least
      : (Nat0.Positive Nat.One <= Nat0.Positive &k)%n0
      := Nat0.order.succession Nat0.Zero (Nat0.Positive &k) (Nat0.positive.order.positivity &k).
    let proof split := Nat0.subtraction.saturating.specification &least.
    leibniz
      (Nat0.addition.commutativity
        (Nat0.Positive Nat.One)
        (Nat0.sub.saturating (Nat0.Positive &k) (Nat0.Positive Nat.One)))
      in &split.
    divide et impera.
    - let proof next
        := modus aequans
             (Nat0.order.discreteness
               (Nat0.sub.saturating (Nat0.Positive &k) (Nat0.Positive Nat.One))
               (Nat0.sub.saturating (Nat0.Positive &k) (Nat0.Positive Nat.One))),
             (Closure.Reflexive.reflexivity
               (Nat0.sub.saturating (Nat0.Positive &k) (Nat0.Positive Nat.One))).
      leibniz &split in &next.
      ipso &next.
    - ipso &split.
  }
  lemma fast
    : (Nat0.Fast.sub.saturating (Nat0.Fast.Positive modulus) 1 < Nat0.Fast.Positive modulus
       /\ Nat0.Fast.sub.saturating (Nat0.Fast.Positive modulus) 1 + 1
          = Nat0.Fast.Positive modulus)%nat0_fast.
  {
    divide et impera.
    - mutatis mutandis in |- *.
      match (&unary (Nat.Fast.convert.into.nat modulus)) with | below _ end.
      ipso &below.
    - mutatis mutandis in |- *.
      match (&unary (Nat.Fast.convert.into.nat modulus)) with | _ sum end.
      ipso &sum.
  }
  match &fast with | below sum end.
  let proof read
    : W.convert.into.nat0.fast
        (W.convert.from.nat0.fast
          (Nat0.Fast.sub.saturating (Nat0.Fast.Positive modulus) 1%nat0_fast))
      = (Nat0.Fast.sub.saturating (Nat0.Fast.Positive modulus) 1 %. modulus)%nat0_fast
    := W.conversion.reduction
         (Nat0.Fast.sub.saturating (Nat0.Fast.Positive modulus) 1%nat0_fast).
  leibniz (remainder_identity _ modulus &below) in &read.
  lemma value
    : convert.into.nat0.fast Max
      = Nat0.Fast.sub.saturating (Nat0.Fast.Positive modulus) 1%nat0_fast.
  {
    ipso &read.
  }
  leibniz &value in |- *.
  ipso &sum.
Qed.

End maximum. (* Unsigned.Laws.maximum *)

(* The value keeps the order. *)
(* Unsigned.Laws.preservation *)
Lemma preservation
  : forall (x : T) (y : T),
      LessThanOrEqualTo x y
      -> Nat0.Fast.LessThanOrEqualTo (convert.into.nat0.fast x) (convert.into.nat0.fast y).
Proof.
  intros x y h.
  match (modus aequans (order.specification &x &y), &h) with | e | smaller end.
  - leibniz &e in |- *.
    ipso (disjoin (refl (convert.into.nat0.fast &y)), _).
  - ipso (disjoin _, (modus aequans (order.strict.specification &x &y), &smaller)).
Qed.

(* The order of the values is the order of the type. *)
(* Unsigned.Laws.reflection *)
Lemma reflection
  : forall (x : T) (y : T),
      Nat0.Fast.LessThanOrEqualTo (convert.into.nat0.fast x) (convert.into.nat0.fast y)
      -> LessThanOrEqualTo x y.
Proof.
  intros x y h.
  match &h with | e | smaller end.
  - let proof facto := modus aequans (order.specification &x &y),
      (disjoin (conversion.injectivity &e), _).
    ipso facto.
  - let proof facto := modus aequans (order.specification &x &y),
      (disjoin _, (modus aequans (order.strict.specification &x &y), &smaller)).
    ipso facto.
Qed.

Module bound. (* Unsigned.Laws.bound *)

(* A value above [Max] would be at least [Max + 1], the modulus. *)
(* Unsigned.Laws.bound.range *)
Theorem range
  : forall (x : T), (convert.into.nat0.fast x <= convert.into.nat0.fast Max)%nat0_fast.
Proof.
  intro x.
  lemma above : ~ (convert.into.nat0.fast Max < convert.into.nat0.fast x)%nat0_fast.
  {
    simpl (~ _) in |- *.
    intro g.
    let proof spec := maximum.specification.
    let proof bound := conversion.boundedness &x.
    mutatis mutandis in &g, &spec, &bound.
    let proof s :=
      Nat0.order.succession
        (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast Max))
        (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &x)) &g.
    leibniz &spec in &s.
    ex (Nat0.order.strict.irreflexivity (Nat0.Positive (Nat.Fast.convert.into.nat modulus))
          (Closure.Reflexive.left.absorption &s &bound))
      quodlibet.
  }
  let proof facto := modus aequans
    (Closure.Reflexive.negation
      (convert.into.nat0.fast Max) (convert.into.nat0.fast &x)),
    &above.
  ipso facto.
Qed.

(* Unsigned.Laws.bound.lower *)
Theorem lower : forall (x : T), Zero <= x.
Proof.
  intro x.
  lemma low : (convert.into.nat0.fast Zero <= convert.into.nat0.fast x)%nat0_fast.
  {
    leibniz conversion.zero in |- *.
    match (convert.into.nat0.fast &x) with | | p end.
    - ipso (disjoin (refl 0%nat0_fast), _).
    - lemma facto : (0 < Nat0.Fast.Positive p)%nat0_fast.
      {
        simpl Nat0.Fast.LessThan in |- *.
        exists &p.
        quod idem est.
      }
      ipso (disjoin _, &facto).
  }
  ipso (reflection Zero &x &low).
Qed.

(* Unsigned.Laws.bound.upper *)
Theorem upper : forall (x : T), x <= Max.
Proof.
  intro x.
  ipso (reflection &x Max (bound.range &x)).
Qed.

End bound. (* Unsigned.Laws.bound *)

Module overflow. (* Unsigned.Laws.overflow *)

Module addition. (* Unsigned.Laws.overflow.addition *)

(* A clear carry leaves the sum as it is, below the modulus; a set one takes
 * the modulus away, so the sum was at least the modulus.
 *)
(* Unsigned.Laws.overflow.addition.specification *)
Theorem specification
  : forall (x : T) (y : T),
      (pi_1 (add.with'.carry 0 x y))%prod = 0%bit
      <-> (convert.into.nat0.fast x + convert.into.nat0.fast y
          < Nat0.Fast.Positive modulus)%nat0_fast.
Proof.
  intros x y.
  let proof s := flag.addition.specification &x &y.
  match ((pi_1 (add.with'.carry 0 &x &y))%prod) with | Zero | One end |- f.
  - let proof t
      : (convert.into.nat0.fast x + convert.into.nat0.fast y = convert.into.nat0.fast (x + y))%nat0_fast
      := &s.
    divide et impera.
    + intro e.
      leibniz &t in |- *.
      ipso (conversion.boundedness (&x + &y)).
    + intro h.
      quod idem est.
  - let proof t
      : (convert.into.nat0.fast x + convert.into.nat0.fast y
        = Nat0.Fast.Positive modulus * Nat0.Fast.Positive Nat.Fast.Unity
          + convert.into.nat0.fast (x + y))%nat0_fast
      := &s.
    match (Nat0.Fast.multiplication.identity (Nat0.Fast.Positive modulus)) with | _ r end.
    leibniz &r in &t.
    divide et impera.
    + intro e.
      ex &e quodlibet.
    + intro h.
      mutatis mutandis in &t, &h.
      let proof at_least :=
        Nat0.addition.right.order.extensivity
          (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast (&x + &y)))
          (Nat0.Positive (Nat.Fast.convert.into.nat modulus)).
      leibniz
        (Nat0.addition.commutativity
          (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast (&x + &y)))
          (Nat0.Positive (Nat.Fast.convert.into.nat modulus))),
        <- &t
        in &at_least.
      ex (Nat0.order.strict.irreflexivity (Nat0.Positive (Nat.Fast.convert.into.nat modulus))
            (Closure.Reflexive.left.absorption &at_least &h))
        quodlibet.
Qed.

(* Unsigned.Laws.overflow.addition.exactness *)
Theorem exactness
  : forall (x : T) (y : T),
      (pi_1 (add.with'.carry 0 x y))%prod = 0%bit
      -> (convert.into.nat0.fast (x + y) = convert.into.nat0.fast x + convert.into.nat0.fast y)%nat0_fast.
Proof.
  intros x y f.
  let proof s := flag.addition.specification &x &y.
  leibniz &f in &s.
  let proof t
    : (convert.into.nat0.fast x + convert.into.nat0.fast y = convert.into.nat0.fast (x + y))%nat0_fast
    := &s.
  ipso &t.
Qed.

(* Two clear carries make both sums exact, and [Nat0.Fast]'s addition keeps
 * the order.
 *)
(* Unsigned.Laws.overflow.addition.monotonicity *)
Theorem monotonicity
  : forall (x : T) (y : T) (z : T),
      (pi_1 (add.with'.carry 0 x y))%prod = 0%bit
      -> (pi_1 (add.with'.carry 0 x z))%prod = 0%bit
      -> y < z -> x + y < x + z.
Proof.
  intros x y z fy fz h.
  let proof g := modus aequans (order.strict.specification &y &z), &h.
  lemma s
    : (convert.into.nat0.fast x + convert.into.nat0.fast y
      < convert.into.nat0.fast x + convert.into.nat0.fast z)%nat0_fast.
  {
    mutatis mutandis in &g |- *.
    let proof facto := Nat0.addition.order.strict.monotonicity
      (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &x))
      (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &y))
      (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &z)) &g.
    ipso facto.
  }
  leibniz <- (overflow.addition.exactness &x &y &fy), <- (overflow.addition.exactness &x &z &fz)
    in &s.
  ipso (modus aequans (order.strict.specification (&x + &y) (&x + &z)), &s).
Qed.

End addition. (* Unsigned.Laws.overflow.addition *)

Module subtraction. (* Unsigned.Laws.overflow.subtraction *)

(* A clear borrow leaves [x] as [y] plus the difference, so [y <= x]; a set
 * one adds the modulus to [x], which [y] and a difference below the modulus
 * cannot reach when [y <= x].
 *)
(* Unsigned.Laws.overflow.subtraction.specification *)
Theorem specification
  : forall (x : T) (y : T),
      (pi_1 (sub.with'.borrow 0 x y))%prod = 0%bit <-> y <= x.
Proof.
  intros x y.
  let proof s := flag.subtraction.specification &x &y.
  match ((pi_1 (sub.with'.borrow 0 &x &y))%prod) with | Zero | One end |- f.
  - let proof t
      : (convert.into.nat0.fast x + 0 = convert.into.nat0.fast y + convert.into.nat0.fast (x - y))%nat0_fast
      := &s.
    match (Nat0.Fast.addition.identity (convert.into.nat0.fast &x)) with | _ r end.
    leibniz &r in &t.
    divide et impera.
    + intro e.
      lemma g : (convert.into.nat0.fast y <= convert.into.nat0.fast x)%nat0_fast.
      {
        leibniz &t in |- *.
        mutatis mutandis in |- *.
        leibniz
          (Nat0.addition.commutativity
            (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &y))
            (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast (&x - &y))))
          in |- *.
        let proof facto := Nat0.addition.right.order.extensivity
          (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast (&x - &y)))
          (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &y)).
        ipso facto.
      }
      ipso (reflection &y &x &g).
    + intro h.
      quod idem est.
  - let proof t
      : (convert.into.nat0.fast x + Nat0.Fast.Positive modulus * Nat0.Fast.Positive Nat.Fast.Unity
        = convert.into.nat0.fast y + convert.into.nat0.fast (x - y))%nat0_fast
      := &s.
    match (Nat0.Fast.multiplication.identity (Nat0.Fast.Positive modulus)) with | _ r end.
    leibniz &r in &t.
    divide et impera.
    + intro e.
      ex &e quodlibet.
    + intro h.
      let proof le := preservation &y &x &h.
      let proof lt := conversion.boundedness (&x - &y).
      mutatis mutandis in &t, &le, &lt.
      let a := Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &x) in *.
      let b := Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &y) in *.
      let c := Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast (&x - &y)) in *.
      let m := Nat0.Positive (Nat.Fast.convert.into.nat modulus) in *.
      lemma g : (&b + &c < &a + &m)%n0.
      {
        let proof first := Nat0.addition.order.strict.monotonicity &b &c &m &lt.
        let proof second := Nat0.addition.order.monotonicity &m &b &a &le.
        leibniz (Nat0.addition.commutativity &m &b), (Nat0.addition.commutativity &m &a)
          in &second.
        ipso (Closure.Reflexive.right.absorption &first &second).
      }
      leibniz <- &t in &g.
      ex (Nat0.order.strict.irreflexivity (&a + &m)%n0 &g) quodlibet.
Qed.

(* Unsigned.Laws.overflow.subtraction.exactness *)
Theorem exactness
  : forall (x : T) (y : T),
      (pi_1 (sub.with'.borrow 0 x y))%prod = 0%bit
      -> (convert.into.nat0.fast y + convert.into.nat0.fast (x - y) = convert.into.nat0.fast x)%nat0_fast.
Proof.
  intros x y f.
  let proof s := flag.subtraction.specification &x &y.
  leibniz &f in &s.
  let proof t
    : (convert.into.nat0.fast x + 0 = convert.into.nat0.fast y + convert.into.nat0.fast (x - y))%nat0_fast
    := &s.
  match (Nat0.Fast.addition.identity (convert.into.nat0.fast &x)) with | _ r end.
  leibniz &r in &t.
  ipso &t.
Qed.

End subtraction. (* Unsigned.Laws.overflow.subtraction *)

Module multiplication. (* Unsigned.Laws.overflow.multiplication *)

(* The flag is clear exactly when [Nat0.Fast.compare] puts the product of the
 * values below the modulus.
 *)
(* Unsigned.Laws.overflow.multiplication.specification *)
Theorem specification
  : forall (x : T) (y : T),
      (pi_1 (mul.with'.overflow x y))%prod = 0%bit
      <-> (convert.into.nat0.fast x * convert.into.nat0.fast y
          < Nat0.Fast.Positive modulus)%nat0_fast.
Proof.
  intros x y.
  leibniz (flag.multiplication.specification &x &y) in |- *.
  let proof s :=
    Nat0.Fast.comparison.specification
      (convert.into.nat0.fast &x * convert.into.nat0.fast &y)%nat0_fast
      (Nat0.Fast.Positive modulus).
  match &s with | strict _ end.
  match (Nat0.Fast.compare (convert.into.nat0.fast &x * convert.into.nat0.fast &y)%nat0_fast
          (Nat0.Fast.Positive modulus))
    with | Less | Equal | Greater end |- c.
  - divide et impera.
    + intro e.
      ipso (modus aequans &strict, (refl Comparison.Less)).
    + intro h.
      quod idem est.
  - divide et impera.
    + intro e.
      ex &e quodlibet.
    + intro h.
      let proof l := modus aequans &strict, &h.
      ex &l quodlibet.
  - divide et impera.
    + intro e.
      ex &e quodlibet.
    + intro h.
      let proof l := modus aequans &strict, &h.
      ex &l quodlibet.
Qed.

(* A clear flag puts the product below the modulus, where the remainder leaves
 * it as it is.
 *)
(* Unsigned.Laws.overflow.multiplication.exactness *)
Theorem exactness
  : forall (x : T) (y : T),
      (pi_1 (mul.with'.overflow x y))%prod = 0%bit
      -> (convert.into.nat0.fast (x * y)
          = convert.into.nat0.fast x * convert.into.nat0.fast y)%nat0_fast.
Proof.
  intros x y f.
  let proof h := modus aequans (overflow.multiplication.specification &x &y), &f.
  leibniz (conversion.multiplication &x &y) in |- *.
  mutatis mutandis in &h |- *.
  let proof facto := Nat0.modulo.identity
    (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &x)
      * Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &y))%n0
    (Nat.Fast.convert.into.nat modulus) &h.
  ipso facto.
Qed.

(* Two clear flags make both products exact, and a positive factor keeps the
 * order of [Nat0.Fast].
 *)
(* Unsigned.Laws.overflow.multiplication.monotonicity *)
Theorem monotonicity
  : forall (x : T) (y : T) (z : T),
      (pi_1 (mul.with'.overflow x y))%prod = 0%bit
      -> (pi_1 (mul.with'.overflow x z))%prod = 0%bit
      -> Zero < x -> y < z -> x * y < x * z.
Proof.
  intros x y z fy fz hx h.
  let proof g := modus aequans (order.strict.specification &y &z), &h.
  let proof k := modus aequans (order.strict.specification Zero &x), &hx.
  leibniz conversion.zero in &k.
  lemma s
    : (convert.into.nat0.fast x * convert.into.nat0.fast y
      < convert.into.nat0.fast x * convert.into.nat0.fast z)%nat0_fast.
  {
    mutatis mutandis in &k, &g |- *.
    match (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &x)) with | | p end.
    - ex (Nat0.order.strict.irreflexivity 0%n0 &k) quodlibet.
    - let proof facto := Nat0.multiplication.left.order.strict.monotonicity &p
        (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &y))
        (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &z)) &g.
      ipso facto.
  }
  leibniz
    <- (overflow.multiplication.exactness &x &y &fy),
    <- (overflow.multiplication.exactness &x &z &fz)
    in &s.
  ipso (modus aequans (order.strict.specification (&x * &y) (&x * &z)), &s).
Qed.

End multiplication. (* Unsigned.Laws.overflow.multiplication *)

End overflow. (* Unsigned.Laws.overflow *)

Module incrementation. (* Unsigned.Laws.incrementation *)

(* Away from [Max], the value is below the greatest, so one more is below
 * the modulus and the carry is clear.
 *)
(* Unsigned.Laws.incrementation.exactness *)
Theorem exactness
  : forall (x : T),
      ~ (x = Max) -> (convert.into.nat0.fast (x + One) = convert.into.nat0.fast x + 1)%nat0_fast.
Proof.
  intros x h.
  match (bound.range &x) with | same | smaller end.
  - ex (&h (conversion.injectivity &same)) quodlibet.
  - lemma below
      : (convert.into.nat0.fast x + convert.into.nat0.fast One
        < Nat0.Fast.Positive modulus)%nat0_fast.
    {
      leibniz conversion.one, <- maximum.specification in |- *.
      mutatis mutandis in &smaller |- *.
      leibniz
        (Nat0.addition.commutativity (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &x))
          (Nat0.Positive Nat.One)),
        (Nat0.addition.commutativity (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast Max))
          (Nat0.Positive Nat.One))
        in |- *.
      let proof facto := Nat0.addition.order.strict.monotonicity (Nat0.Positive Nat.One)
        (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &x))
        (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast Max)) &smaller.
      ipso facto.
    }
    let proof clear := modus aequans (overflow.addition.specification &x One), &below.
    let proof e := overflow.addition.exactness &x One &clear.
    leibniz conversion.one in &e.
    ipso &e.
Qed.

(* Unsigned.Laws.incrementation.extensivity *)
Theorem extensivity : forall (x : T), ~ (x = Max) -> x < x + One.
Proof.
  intros x h.
  lemma g : (convert.into.nat0.fast x < convert.into.nat0.fast x + 1)%nat0_fast.
  {
    simpl Nat0.Fast.LessThan in |- *.
    exists Nat.Fast.Unity.
    quod idem est.
  }
  leibniz <- (incrementation.exactness &x &h) in &g.
  ipso (modus aequans (order.strict.specification &x (&x + One)), &g).
Qed.

(* [x < y] keeps [x] below [Max], so [x + 1] is exact and at most [y]. *)
(* Unsigned.Laws.incrementation.specification *)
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
    let proof r := Closure.Reflexive.right.absorption &g (bound.range &y).
    mutatis mutandis in &r.
    ex (Nat0.order.strict.irreflexivity
          (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast Max)) &r)
      quodlibet.
  }
  lemma s : (convert.into.nat0.fast x + 1 <= convert.into.nat0.fast y)%nat0_fast.
  {
    mutatis mutandis in &g |- *.
    let proof facto := Nat0.order.succession
      (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &x))
      (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &y)) &g.
    ipso facto.
  }
  lemma raised : (convert.into.nat0.fast (x + One) <= convert.into.nat0.fast y)%nat0_fast.
  {
    leibniz (incrementation.exactness &x &below) in |- *.
    ipso &s.
  }
  ipso (reflection (&x + One) &y &raised).
Qed.

(* Unsigned.Laws.incrementation.sufficiency *)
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
      (Nat0.Fast.order.strict.transitivity &g &l).
    ipso facto.
Qed.

End incrementation. (* Unsigned.Laws.incrementation *)

Module decrementation. (* Unsigned.Laws.decrementation *)

(* Away from [Zero], the value is at least one, so the borrow is clear and
 * one less, plus one, gives the value back.
 *)
(* Unsigned.Laws.decrementation.exactness *)
Theorem exactness
  : forall (x : T),
      ~ (x = Zero)
      -> (convert.into.nat0.fast (x - One) + 1 = convert.into.nat0.fast x)%nat0_fast.
Proof.
  intros x h.
  let proof low := preservation Zero &x (bound.lower &x).
  lemma above : (0 < convert.into.nat0.fast x)%nat0_fast.
  {
    match &low with | same | larger end.
    - ex (&h (symm (conversion.injectivity &same))) quodlibet.
    - leibniz conversion.zero in &larger.
      ipso &larger.
  }
  lemma at_least : (convert.into.nat0.fast One <= convert.into.nat0.fast x)%nat0_fast.
  {
    leibniz conversion.one in |- *.
    mutatis mutandis in &above |- *.
    let proof facto :=
      Nat0.order.succession 0%n0 (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &x))
        &above.
    ipso facto.
  }
  let proof clear :=
    modus aequans (overflow.subtraction.specification &x One), (reflection One &x &at_least).
  let proof e := overflow.subtraction.exactness &x One &clear.
  leibniz
    conversion.one,
    (Nat0.Fast.addition.commutativity 1%nat0_fast (convert.into.nat0.fast (&x - One)))
    in &e.
  ipso &e.
Qed.

(* Unsigned.Laws.decrementation.extensivity *)
Theorem extensivity : forall (x : T), ~ (x = Zero) -> x - One < x.
Proof.
  intros x h.
  lemma g
    : (convert.into.nat0.fast (x - One) < convert.into.nat0.fast (x - One) + 1)%nat0_fast.
  {
    simpl Nat0.Fast.LessThan in |- *.
    exists Nat.Fast.Unity.
    quod idem est.
  }
  leibniz (decrementation.exactness &x &h) in &g.
  ipso (modus aequans (order.strict.specification (&x - One) &x), &g).
Qed.

End decrementation. (* Unsigned.Laws.decrementation *)

Module comparison. (* Unsigned.Laws.comparison *)

(* Unsigned.Laws.comparison.specification *)
Theorem specification
  : forall (x : T) (y : T),
      (compare x y = Comparison.Less <-> x < y) /\ (compare x y = Comparison.Equal <-> x = y).
Proof.
  intros x y.
  leibniz (conversion.comparison &x &y) in |- *.
  let proof s :=
    Nat0.Fast.comparison.specification (convert.into.nat0.fast &x) (convert.into.nat0.fast &y).
  match &s with | strict equality end.
  divide et impera.
  - divide et impera.
    + intro c.
      ipso (modus aequans (order.strict.specification &x &y), (modus aequans &strict, &c)).
    + intro h.
      ipso (modus aequans &strict, (modus aequans (order.strict.specification &x &y), &h)).
  - divide et impera.
    + intro c.
      ipso (conversion.injectivity (modus aequans &equality, &c)).
    + intro e.
      ipso (modus aequans &equality, (congru convert.into.nat0.fast, &e)).
Qed.

(* Unsigned.Laws.comparison.antisymmetry *)
Theorem antisymmetry
  : forall (x : T) (y : T), compare x y = Comparison.transpose (compare y x).
Proof.
  intros x y.
  leibniz (conversion.comparison &x &y), (conversion.comparison &y &x) in |- *.
  ipso (Nat0.Fast.comparison.antisymmetry (convert.into.nat0.fast &x) (convert.into.nat0.fast &y)).
Qed.

End comparison. (* Unsigned.Laws.comparison *)

End Laws. (* Unsigned.Laws *)
