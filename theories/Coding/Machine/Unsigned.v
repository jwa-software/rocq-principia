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
From Principia Require Import Types.Number.Nat.Fast.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Number.Nat0.Fast.
From Principia Require Import Types.Typeclass.Ordered.

Local Unset Elimination Schemes.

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
Module Theory (W : Width). (* Unsigned.Theory *)

(* Unsigned.Theory.T *)
Inductive T : Type :=
  | introduction : W.Bits -> T.

(* The number of values, the arithmetic wrapping modulo it. *)
(* Unsigned.Theory.modulus *)
(* [Nat.Fast] *)
Definition modulus := W.modulus.

(* Unsigned.Theory.Zero *)
(* [T] *)
Definition Zero := Theory.introduction (W.convert.from.nat0.fast 0%nat0_fast).

(* Unsigned.Theory.One *)
(* [T] *)
Definition One := Theory.introduction (W.convert.from.nat0.fast 1%nat0_fast).

(* The greatest value, one below the modulus: every bit set. *)
(* Unsigned.Theory.Max *)
(* [T] *)
Definition Max :=
  Theory.introduction
    (W.convert.from.nat0.fast
      (Nat0.Fast.sub.saturating (Nat0.Fast.Positive modulus) 1%nat0_fast)).

Module shift. (* Unsigned.Theory.shift *)

(* Unsigned.Theory.shift.left *)
(* [T -> Nat0.Fast -> T] *)
Definition left := fun (x : T) (k : Nat0.Fast) .
  match x with
  | Theory.introduction a => Theory.introduction (W.shift.left a k)
  end.

(* Unsigned.Theory.shift.right *)
(* [T -> Nat0.Fast -> T] *)
Definition right := fun (x : T) (k : Nat0.Fast) .
  match x with
  | Theory.introduction a => Theory.introduction (W.shift.right a k)
  end.

End shift. (* Unsigned.Theory.shift *)

Module append. (* Unsigned.Theory.append *)

(* [x] with [b] written after its lowest bit, the highest bit dropped; [10]
 * is two in binary digits.
 *)
(* Unsigned.Theory.append.bit *)
(* [Bit -> T -> T] *)
Definition bit := fun (b : Bit) (x : T) .
  match x with
  | Theory.introduction a =>
      Theory.introduction
        (W.convert.from.nat0.fast
          (10 * W.convert.into.nat0.fast a + Bit.convert.into.nat0.fast b)%nat0_fast)
  end.

End append. (* Unsigned.Theory.append *)

Module add. (* Unsigned.Theory.add *)

Module with'. (* Unsigned.Theory.add.with' *)

(* The carry out and the sum of [carried + x + y]: the carry is set when the
 * sum of the numbers is not below the modulus.
 *)
(* Unsigned.Theory.add.with'.carry *)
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

End with'. (* Unsigned.Theory.add.with' *)

End add. (* Unsigned.Theory.add *)

(* Unsigned.Theory.add *)
(* [T -> T -> T] *)
Definition add := fun (x : T) (y : T) .
  match x, y with
  | Theory.introduction a, Theory.introduction b =>
      Theory.introduction
        (W.convert.from.nat0.fast
          (W.convert.into.nat0.fast a + W.convert.into.nat0.fast b)%nat0_fast)
  end.

Module sub. (* Unsigned.Theory.sub *)

Module with'. (* Unsigned.Theory.sub.with' *)

(* The borrow out and the difference of [x - y - borrowed]: the borrow is set
 * when the number of [x] is below what is taken from it, and the modulus is
 * lent to [x] before the subtraction.
 *)
(* Unsigned.Theory.sub.with'.borrow *)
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

End with'. (* Unsigned.Theory.sub.with' *)

End sub. (* Unsigned.Theory.sub *)

(* Unsigned.Theory.sub *)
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
(* Unsigned.Theory.negate *)
(* [T -> T] *)
Definition negate := fun (x : T) . sub Zero x.

(* Unsigned.Theory.mul *)
(* [T -> T -> T] *)
Definition mul := fun (x : T) (y : T) .
  match x, y with
  | Theory.introduction a, Theory.introduction b =>
      Theory.introduction
        (W.convert.from.nat0.fast
          (W.convert.into.nat0.fast a * W.convert.into.nat0.fast b)%nat0_fast)
  end.

Module convert. (* Unsigned.Theory.convert *)

Module into. (* Unsigned.Theory.convert.into *)

(* Unsigned.Theory.convert.into.bits *)
(* [T -> W.Bits] *)
Definition bits := fun (x : T) .
  match x with
  | Theory.introduction a => a
  end.

Module nat0. (* Unsigned.Theory.convert.into.nat0 *)

(* The bits read as a number in base two, the most significant first. *)
(* Unsigned.Theory.convert.into.nat0.fast *)
(* [T -> Nat0.Fast] *)
Definition fast := fun (x : T) .
  match x with
  | Theory.introduction a => W.convert.into.nat0.fast a
  end.

End nat0. (* Unsigned.Theory.convert.into.nat0 *)

Module bin. (* Unsigned.Theory.convert.into.bin *)

(* The value as a [Bin.Signed], through [convert.into.nat0.fast]. *)
(* Unsigned.Theory.convert.into.bin.signed *)
(* [T -> Bin.Signed] *)
Definition signed := fun (x : T) . Bin.Signed.convert.from.nat0.fast (convert.into.nat0.fast x).

End bin. (* Unsigned.Theory.convert.into.bin *)

(* [x] as a literal, in decimal. *)
(* Unsigned.Theory.convert.into.numeral *)
(* [T -> Literal.Unsigned] *)
Definition numeral := fun (x : T) .
  Literal.Unsigned.DEC (Nat0.Fast.convert.into.dec (convert.into.nat0.fast x)).

End into. (* Unsigned.Theory.convert.into *)

Module from. (* Unsigned.Theory.convert.from *)

(* Unsigned.Theory.convert.from.bits *)
(* [W.Bits -> T] *)
Definition bits := fun (a : W.Bits) . Theory.introduction a.

Module nat. (* Unsigned.Theory.convert.from.nat *)

(* [p] modulo the modulus. *)
(* Unsigned.Theory.convert.from.nat.fast *)
(* [Nat.Fast -> T] *)
Definition fast := fun (p : Nat.Fast) .
  Theory.introduction (W.convert.from.nat0.fast (Nat0.Fast.Positive p)).

End nat. (* Unsigned.Theory.convert.from.nat *)

Module nat0. (* Unsigned.Theory.convert.from.nat0 *)

(* [n] modulo the modulus. The case analysis comes first, so that the
 * conversion of a number that is a variable does not unfold into its bits.
 *)
(* Unsigned.Theory.convert.from.nat0.fast *)
(* [Nat0.Fast -> T] *)
Definition fast := fun (n : Nat0.Fast) .
  match n with
  | Nat0.Fast.Zero       => Zero
  | Nat0.Fast.Positive p => convert.from.nat.fast p
  end.

End nat0. (* Unsigned.Theory.convert.from.nat0 *)

Module bin. (* Unsigned.Theory.convert.from.bin *)

(* [z] modulo the modulus, a negative [z] counted down from it. *)
(* Unsigned.Theory.convert.from.bin.signed *)
(* [Bin.Signed -> T] *)
Definition signed := fun (z : Bin.Signed) .
  match z with
  | Bin.Signed.Negative p => negate (convert.from.nat.fast p)
  | Bin.Signed.Zero       => Zero
  | Bin.Signed.Positive p => convert.from.nat.fast p
  end.

End bin. (* Unsigned.Theory.convert.from.bin *)

(* A literal below the modulus, in decimal or hexadecimal, read in binary;
 * any larger is refused.
 *)
(* Unsigned.Theory.convert.from.numeral *)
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

End from. (* Unsigned.Theory.convert.from *)

End convert. (* Unsigned.Theory.convert *)

(* From here to the end of the module a [T] stands where a [Nat0.Fast] is
 * expected, read as its value; the conversion is printed.
 *)
Local Coercion convert.into.nat0.fast : T >-> Nat0.Fast.
Add Printing Coercion convert.into.nat0.fast.

Module mul. (* Unsigned.Theory.mul *)

Module with'. (* Unsigned.Theory.mul.with' *)

(* The flag and the wrapped product: the flag is set when the product of the
 * values is not below the modulus, as the high half of the full product is
 * then not zero.
 *)
(* Unsigned.Theory.mul.with'.overflow *)
(* [T -> T -> Product Bit T] *)
Definition overflow := fun (x : T) (y : T) .
  (match Nat0.Fast.compare (convert.into.nat0.fast x * convert.into.nat0.fast y)%nat0_fast
          (Nat0.Fast.Positive modulus) with
    | Comparison.Less    => 0%bit
    | Comparison.Equal   => 1%bit
    | Comparison.Greater => 1%bit
    end,
    mul x y)%prod.

End with'. (* Unsigned.Theory.mul.with' *)

End mul. (* Unsigned.Theory.mul *)

(* The quotient through [Nat0.Fast], [None] when [y] is zero. It is at most
 * [x], so it always fits.
 *)
(* Unsigned.Theory.divide *)
(* [T -> T -> Option T] *)
Definition divide := fun (x : T) (y : T) .
  match convert.into.nat0.fast y with
  | Nat0.Fast.Zero       => None
  | Nat0.Fast.Positive d => Some (convert.from.nat0.fast (x /. d)%nat0_fast)
  end.

(* The remainder through [Nat0.Fast], [None] when [y] is zero. *)
(* Unsigned.Theory.modulo *)
(* [T -> T -> Option T] *)
Definition modulo := fun (x : T) (y : T) .
  match convert.into.nat0.fast y with
  | Nat0.Fast.Zero       => None
  | Nat0.Fast.Positive d => Some (convert.from.nat0.fast (x %. d)%nat0_fast)
  end.

(* Unsigned.Theory.LessThan *)
(* [T -> T -> Prop] *)
Definition LessThan := fun (x : T) (y : T) .
  (convert.into.nat0.fast x < convert.into.nat0.fast y)%nat0_fast.

(* Unsigned.Theory.LessThanOrEqualTo *)
(* [T -> T -> Prop] *)
Definition LessThanOrEqualTo := Closure.Reflexive LessThan.

(* Unsigned.Theory.compare *)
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

Module conversion. (* Unsigned.Theory.conversion *)

(* Unsigned.Theory.conversion.boundedness *)
Theorem boundedness : forall (x : T), (x < modulus)%nat0_fast.
Proof.
  intros x.
  match &x with | introduction a end.
  ipso (W.conversion.boundedness &a).
Qed.

(* Unsigned.Theory.conversion.reduction *)
Theorem reduction
  : forall (n : Nat0.Fast),
      convert.into.nat0.fast (convert.from.nat0.fast n) = (n %. modulus)%nat0_fast.
Proof.
  intros n.
  match &n with | Zero | Positive p end.
  - ipso (W.conversion.reduction 0%nat0_fast).
  - ipso (W.conversion.reduction (Nat0.Fast.Positive &p)).
Qed.

(* Unsigned.Theory.conversion.zero *)
Theorem zero : convert.into.nat0.fast Zero = 0%nat0_fast.
Proof.
  let proof read := conversion.reduction 0%nat0_fast.
  leibniz
    (Modular.remainder.identity 0%nat0_fast modulus (Modular.divisor.positivity modulus))
    in &read.
  ipso &read.
Qed.

(* Unsigned.Theory.conversion.one *)
Theorem one : convert.into.nat0.fast One = 1%nat0_fast.
Proof.
  let proof read := conversion.reduction 1%nat0_fast.
  leibniz
    (Modular.remainder.identity 1%nat0_fast modulus
      (unit_exceedance modulus W.bits W.modulus.specification))
    in &read.
  ipso &read.
Qed.

(* Unsigned.Theory.conversion.injectivity *)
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
(* Unsigned.Theory.conversion.carry *)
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
    := Modular.sum.wrapping (Bit.convert.into.nat0.fast &carry + &u + &v)%nat0_fast modulus &below.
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

(* Unsigned.Theory.conversion.borrow *)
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
    := Modular.difference.wrapping
         &u (Bit.convert.into.nat0.fast &borrow + &v)%nat0_fast modulus &left &least.
  leibniz
    (Nat0.Fast.multiplication.commutativity
      (Nat0.Fast.Positive modulus)
      (Bit.convert.into.nat0.fast
        (pi_1
          (sub.with'.borrow &borrow (Theory.introduction &a) (Theory.introduction &b)))%prod)),
    (Nat0.Fast.addition.commutativity
      (convert.into.nat0.fast (Theory.introduction &b)) (Bit.convert.into.nat0.fast &borrow))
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

(* Unsigned.Theory.conversion.addition *)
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

(* Unsigned.Theory.conversion.subtraction *)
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

(* Unsigned.Theory.conversion.negation *)
Theorem negation
  : forall (x : T),
      (((- x)%unsigned + x) %. modulus = 0)%nat0_fast.
Proof.
  intros x.
  simpl negate in |- *.
  leibniz (conversion.subtraction Zero &x), conversion.zero in |- *.
  quod idem est.
Qed.

(* Unsigned.Theory.conversion.appending *)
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

(* Unsigned.Theory.conversion.section *)
Theorem section : forall (x : T), convert.from.nat0.fast (convert.into.nat0.fast x) = x.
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

Module shifting. (* Unsigned.Theory.conversion.shifting *)

(* Unsigned.Theory.conversion.shifting.left *)
Theorem left
  : forall (x : T) (k : Nat0.Fast),
      (convert.into.nat0.fast (shift.left x k) = Nat0.Fast.shift.left x k %. modulus)%nat0_fast.
Proof.
  intros x k.
  match &x with | introduction a end.
  ipso (W.conversion.shifting.left &a &k).
Qed.

(* Unsigned.Theory.conversion.shifting.right *)
Theorem right
  : forall (x : T) (k : Nat0.Fast),
      convert.into.nat0.fast (shift.right x k) = Nat0.Fast.shift.right x k.
Proof.
  intros x k.
  match &x with | introduction a end.
  ipso (W.conversion.shifting.right &a &k).
Qed.

End shifting. (* Unsigned.Theory.conversion.shifting *)

(* Unsigned.Theory.conversion.multiplication *)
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

(* Unsigned.Theory.conversion.division *)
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
    (Modular.remainder.identity (x /. &d)%nat0_fast modulus &below)
    in |- *.
  quod idem est.
Qed.

(* Unsigned.Theory.conversion.modulo *)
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
    (Modular.remainder.identity (x %. &d)%nat0_fast modulus &below)
    in |- *.
  quod idem est.
Qed.

(* Unsigned.Theory.conversion.comparison *)
Theorem comparison
  : forall (x : T) (y : T),
      compare x y = Nat0.Fast.compare (convert.into.nat0.fast x) (convert.into.nat0.fast y).
Proof.
  intros x y.
  quod idem est.
Qed.

Module bin. (* Unsigned.Theory.conversion.bin *)

Module signed. (* Unsigned.Theory.conversion.bin.signed *)

(* Unsigned.Theory.conversion.bin.signed.section *)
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

End signed. (* Unsigned.Theory.conversion.bin.signed *)

End bin. (* Unsigned.Theory.conversion.bin *)

Module bits. (* Unsigned.Theory.conversion.bits *)

(* Unsigned.Theory.conversion.bits.retraction *)
Theorem retraction : forall (a : W.Bits), convert.into.bits (convert.from.bits a) = a.
Proof.
  intros a.
  quod idem est.
Qed.

(* Unsigned.Theory.conversion.bits.section *)
Theorem section : forall (x : T), convert.from.bits (convert.into.bits x) = x.
Proof.
  intros x.
  match &x with | introduction a end.
  quod idem est.
Qed.

End bits. (* Unsigned.Theory.conversion.bits *)

End conversion. (* Unsigned.Theory.conversion *)

(* The values as the residues modulo the modulus: the laws of addition,
 * subtraction and multiplication are read through them.
 *)
Module Residue <: Modular.Width. (* Unsigned.Theory.Residue *)

(* Unsigned.Theory.Residue.T *)
Definition T := T.
(* Unsigned.Theory.Residue.Zero *)
Definition Zero := Zero.
(* Unsigned.Theory.Residue.One *)
Definition One := One.

Module convert. (* Unsigned.Theory.Residue.convert *)

Module into. (* Unsigned.Theory.Residue.convert.into *)

Module nat0. (* Unsigned.Theory.Residue.convert.into.nat0 *)

(* Unsigned.Theory.Residue.convert.into.nat0.fast *)
Definition fast := convert.into.nat0.fast.

End nat0. (* Unsigned.Theory.Residue.convert.into.nat0 *)

End into. (* Unsigned.Theory.Residue.convert.into *)

End convert. (* Unsigned.Theory.Residue.convert *)

(* Unsigned.Theory.Residue.add *)
Definition add := add.
(* Unsigned.Theory.Residue.sub *)
Definition sub := sub.
(* Unsigned.Theory.Residue.negate *)
Definition negate := negate.
(* Unsigned.Theory.Residue.mul *)
Definition mul := mul.
(* Unsigned.Theory.Residue.modulus *)
Definition modulus := modulus.

Module conversion. (* Unsigned.Theory.Residue.conversion *)

(* Unsigned.Theory.Residue.conversion.zero *)
Definition zero := Theory.conversion.zero.
(* Unsigned.Theory.Residue.conversion.one *)
Definition one := Theory.conversion.one.
(* Unsigned.Theory.Residue.conversion.boundedness *)
Definition boundedness := Theory.conversion.boundedness.
(* Unsigned.Theory.Residue.conversion.injectivity *)
Definition injectivity := @Theory.conversion.injectivity.
(* Unsigned.Theory.Residue.conversion.addition *)
Definition addition := Theory.conversion.addition.
(* Unsigned.Theory.Residue.conversion.subtraction *)
Definition subtraction := Theory.conversion.subtraction.
(* Unsigned.Theory.Residue.conversion.negation *)
Definition negation := Theory.conversion.negation.
(* Unsigned.Theory.Residue.conversion.multiplication *)
Definition multiplication := Theory.conversion.multiplication.

End conversion. (* Unsigned.Theory.Residue.conversion *)

End Residue. (* Unsigned.Theory.Residue *)

Include Modular.Theory Residue.

Module order. (* Unsigned.Theory.order *)

Module strict. (* Unsigned.Theory.order.strict *)

(* Unsigned.Theory.order.strict.specification *)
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

(* Unsigned.Theory.order.strict.transitivity *)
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

End strict. (* Unsigned.Theory.order.strict *)

(* Unsigned.Theory.order.specification *)
Theorem specification : forall (x : T) (y : T), x <= y <-> x = y \/ x < y.
Proof.
  intros x y.
  divide et impera.
  - intro h.
    ipso &h.
  - intro h.
    ipso &h.
Qed.

End order. (* Unsigned.Theory.order *)

Module flag. (* Unsigned.Theory.flag *)

Module addition. (* Unsigned.Theory.flag.addition *)

(* Unsigned.Theory.flag.addition.specification *)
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

End addition. (* Unsigned.Theory.flag.addition *)

Module subtraction. (* Unsigned.Theory.flag.subtraction *)

(* Unsigned.Theory.flag.subtraction.specification *)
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

End subtraction. (* Unsigned.Theory.flag.subtraction *)

Module multiplication. (* Unsigned.Theory.flag.multiplication *)

(* Unsigned.Theory.flag.multiplication.specification *)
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

End multiplication. (* Unsigned.Theory.flag.multiplication *)

End flag. (* Unsigned.Theory.flag *)

Module maximum. (* Unsigned.Theory.maximum *)

(* [Max] is one below the modulus. *)
(* Unsigned.Theory.maximum.specification *)
Theorem specification : (convert.into.nat0.fast Max + 1 = Nat0.Fast.Positive modulus)%nat0_fast.
Proof.
  match (Modular.predecessor.specification modulus) with | below sum end.
  let proof read
    : W.convert.into.nat0.fast
        (W.convert.from.nat0.fast
          (Nat0.Fast.sub.saturating (Nat0.Fast.Positive modulus) 1%nat0_fast))
      = (Nat0.Fast.sub.saturating (Nat0.Fast.Positive modulus) 1 %. modulus)%nat0_fast
    := W.conversion.reduction
         (Nat0.Fast.sub.saturating (Nat0.Fast.Positive modulus) 1%nat0_fast).
  leibniz (Modular.remainder.identity _ modulus &below) in &read.
  lemma value
    : convert.into.nat0.fast Max
      = Nat0.Fast.sub.saturating (Nat0.Fast.Positive modulus) 1%nat0_fast.
  {
    ipso &read.
  }
  leibniz &value in |- *.
  ipso &sum.
Qed.

End maximum. (* Unsigned.Theory.maximum *)

(* The value keeps the order. *)
(* Unsigned.Theory.preservation *)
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
(* Unsigned.Theory.reflection *)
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

Module bound. (* Unsigned.Theory.bound *)

(* A value above [Max] would be at least [Max + 1], the modulus. *)
(* Unsigned.Theory.bound.range *)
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

(* Unsigned.Theory.bound.lower *)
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

(* Unsigned.Theory.bound.upper *)
Theorem upper : forall (x : T), x <= Max.
Proof.
  intro x.
  ipso (reflection &x Max (bound.range &x)).
Qed.

End bound. (* Unsigned.Theory.bound *)

Module overflow. (* Unsigned.Theory.overflow *)

Module addition. (* Unsigned.Theory.overflow.addition *)

(* A clear carry leaves the sum as it is, below the modulus; a set one takes
 * the modulus away, so the sum was at least the modulus.
 *)
(* Unsigned.Theory.overflow.addition.specification *)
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

(* Unsigned.Theory.overflow.addition.exactness *)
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
(* Unsigned.Theory.overflow.addition.monotonicity *)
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

End addition. (* Unsigned.Theory.overflow.addition *)

Module subtraction. (* Unsigned.Theory.overflow.subtraction *)

(* A clear borrow leaves [x] as [y] plus the difference, so [y <= x]; a set
 * one adds the modulus to [x], which [y] and a difference below the modulus
 * cannot reach when [y <= x].
 *)
(* Unsigned.Theory.overflow.subtraction.specification *)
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

(* Unsigned.Theory.overflow.subtraction.exactness *)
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

End subtraction. (* Unsigned.Theory.overflow.subtraction *)

Module multiplication. (* Unsigned.Theory.overflow.multiplication *)

(* The flag is clear exactly when [Nat0.Fast.compare] puts the product of the
 * values below the modulus.
 *)
(* Unsigned.Theory.overflow.multiplication.specification *)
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
(* Unsigned.Theory.overflow.multiplication.exactness *)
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
(* Unsigned.Theory.overflow.multiplication.monotonicity *)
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

End multiplication. (* Unsigned.Theory.overflow.multiplication *)

End overflow. (* Unsigned.Theory.overflow *)

Module incrementation. (* Unsigned.Theory.incrementation *)

(* Away from [Max], the value is below the greatest, so one more is below
 * the modulus and the carry is clear.
 *)
(* Unsigned.Theory.incrementation.exactness *)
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

(* Unsigned.Theory.incrementation.extensivity *)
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
(* Unsigned.Theory.incrementation.specification *)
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

(* Unsigned.Theory.incrementation.sufficiency *)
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

End incrementation. (* Unsigned.Theory.incrementation *)

Module decrementation. (* Unsigned.Theory.decrementation *)

(* Away from [Zero], the value is at least one, so the borrow is clear and
 * one less, plus one, gives the value back.
 *)
(* Unsigned.Theory.decrementation.exactness *)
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

(* Unsigned.Theory.decrementation.extensivity *)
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

End decrementation. (* Unsigned.Theory.decrementation *)

Module comparison. (* Unsigned.Theory.comparison *)

(* Unsigned.Theory.comparison.specification *)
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

(* Unsigned.Theory.comparison.antisymmetry *)
Theorem antisymmetry
  : forall (x : T) (y : T), compare x y = Comparison.transpose (compare y x).
Proof.
  intros x y.
  leibniz (conversion.comparison &x &y), (conversion.comparison &y &x) in |- *.
  ipso (Nat0.Fast.comparison.antisymmetry (convert.into.nat0.fast &x) (convert.into.nat0.fast &y)).
Qed.

End comparison. (* Unsigned.Theory.comparison *)

Module division. (* Unsigned.Theory.division *)

Module dividend. (* Unsigned.Theory.division.dividend *)

(* Unsigned.Theory.division.dividend.reconstruction *)
Theorem reconstruction
  : forall (x : T) (y : T) (q : T) (r : T),
      (x /. y)%unsigned = Some q -> (x %. y)%unsigned = Some r -> ((q * y) + r)%unsigned = x.
Proof.
  intros x y q r eq er.
  match (convert.into.nat0.fast &y) with | Zero | Positive d end |- e.
  - lemma nothing : (x /. y)%unsigned = None.
    {
      simpl divide in |- *.
      leibniz &e in |- *.
      quod idem est.
    }
    leibniz &nothing in &eq.
    ex &eq quodlibet.
  - let proof dq := conversion.division &x &y &d &e.
    leibniz &eq in &dq.
    simpl Option.map in &dq.
    let proof quotient := Option.some.injectivity &dq.
    let proof dr := conversion.modulo &x &y &d &e.
    leibniz &er in &dr.
    simpl Option.map in &dr.
    let proof remainder := Option.some.injectivity &dr.
    lemma absorbed
      : forall (a : Nat0.Fast) (b : Nat0.Fast) (m : Nat.Fast),
          (((a %. m) + b) %. m = (a + b) %. m)%nat0_fast.
    {
      intros a b m.
      mutatis mutandis in |- *.
      ipso (Nat0.modulo.sum.left.absorption _ _ _).
    }
    lemma whole
      : forall (n : Nat0.Fast) (m : Nat.Fast),
          (((n /. m) * Nat0.Fast.Positive m) + (n %. m) = n)%nat0_fast.
    {
      intros n m.
      mutatis mutandis in |- *.
      ipso (Nat0.division.dividend.reconstruction _ _).
    }
    lemma facto : convert.into.nat0.fast ((q * y) + r)%unsigned = convert.into.nat0.fast x.
    {
      euclid convert.into.nat0.fast ((&q * &y) + &r)%unsigned
        = ((convert.into.nat0.fast (&q * &y)%unsigned + convert.into.nat0.fast &r) %. modulus)%nat0_fast
            per conversion.addition (&q * &y)%unsigned &r
        = ((((convert.into.nat0.fast &q * convert.into.nat0.fast &y) %. modulus)
              + convert.into.nat0.fast &r)
            %. modulus)%nat0_fast
            per conversion.multiplication &q &y
        = (((convert.into.nat0.fast &q * convert.into.nat0.fast &y) + convert.into.nat0.fast &r)
            %. modulus)%nat0_fast
            per &absorbed
                  (convert.into.nat0.fast &q * convert.into.nat0.fast &y)%nat0_fast
                  (convert.into.nat0.fast &r) modulus
        = ((((x /. &d) * Nat0.Fast.Positive &d) + (x %. &d)) %. modulus)%nat0_fast
            per &quotient, &e, &remainder
        = (convert.into.nat0.fast &x %. modulus)%nat0_fast
            per &whole (convert.into.nat0.fast &x) &d
        = convert.into.nat0.fast &x
            per Modular.remainder.identity (convert.into.nat0.fast &x) modulus
                  (conversion.boundedness &x).
    }
    ipso (conversion.injectivity facto).
Qed.

End dividend. (* Unsigned.Theory.division.dividend *)

End division. (* Unsigned.Theory.division *)

End Theory. (* Unsigned.Theory *)
