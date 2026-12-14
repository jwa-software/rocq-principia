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
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat.Fast.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Number.Nat0.Fast.
From Principia Require Import Types.Typeclass.Add.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Div.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Into.
From Principia Require Import Types.Typeclass.Modulo.
From Principia Require Import Types.Typeclass.Mul.
From Principia Require Import Types.Typeclass.Negate.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Pow.
From Principia Require Import Types.Typeclass.Sub.

#[local]
Unset Elimination Schemes.

(* Two to a power is above one. *)
(* Unsigned.unit_exceedance *)
#[local]
Lemma unit_exceedance
  : \forall (m : \Nat.Fast) (b : \Nat.Fast),
      (m \into \Nat0.Fast)
      = Nat0.Fast.shift.left 1%nat0_fast (b \into \Nat0.Fast) ->
      (1 < (m \into \Nat0.Fast))%nat0_fast.
Proof.
  intros m b s.
  lemma unary
    : \forall (p : \Nat) (q : \Nat),
        (p \into \Nat0) = Nat0.shift.left 1%n0 (q \into \Nat0) ->
        (1 < (p \into \Nat0))%n0.
  {
    intros p q e.
    let proof e
      : (&p \into \Nat0)
        = 1%n0 \mul ((Nat.Successor Nat.One \pow &q) \into \Nat0)
      := &e.
    leibniz
      (Nat0.Law.multiplication.left.identity
        ((Nat.Successor Nat.One \pow &q) \into \Nat0))
      in &e.
    leibniz &e in |- *.
    lemma next : (Nat.One < Nat.Successor Nat.One)%n.
    {
      unfold Nat.LessThan in |- *.
      exists Nat.One.
      quod idem est.
    }
    lemma wide : (Nat.One < Nat.Successor Nat.One \pow &q)%n.
    {
      ipso
        (Closure.Reflexive.Law.right.absorption &next
          (Nat.Law.exponentiation.order.extensivity (Nat.Successor Nat.One) &q)).
    }
    let proof facto
      := modus aequans
          (Nat0.Law.positive.order.embedding Nat.One (Nat.Successor Nat.One \pow &q)), &wide.
    ipso facto.
  }
  mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &s |- *.
  ipso (&unary _ _ &s).
Qed.

(* What an unsigned fixed-width integer is made from: its bits, how they are
 * read as a number and written from one, their shifts, and the laws of these.
 * Each [Parameter] is a field that every width fills, not an axiom.
 *)
Module Type Width. (* Unsigned.Width *)

(* Unsigned.Width.Bits *)
Parameter Inline Bits : \Universe.

(* The number of bits. *)
(* Unsigned.Width.bits *)
Parameter Inline bits : \Nat.Fast.

(* The number of values, two to the power of [bits]. *)
(* Unsigned.Width.Law.modulus *)
Parameter Inline modulus : \Nat.Fast.

Module convert. (* Unsigned.Width.convert *)

Module into. (* Unsigned.Width.convert.into *)

Module nat0. (* Unsigned.Width.convert.into.nat0 *)

(* Unsigned.Width.convert.into.nat0.fast *)
Parameter Inline fast : Bits -> \Nat0.Fast.

End nat0. (* Unsigned.Width.convert.into.nat0 *)

End into. (* Unsigned.Width.convert.into *)

Module from. (* Unsigned.Width.convert.from *)

Module nat0. (* Unsigned.Width.convert.from.nat0 *)

(* Unsigned.Width.convert.from.nat0.fast *)
Parameter Inline fast : \Nat0.Fast -> Bits.

End nat0. (* Unsigned.Width.convert.from.nat0 *)

End from. (* Unsigned.Width.convert.from *)

End convert. (* Unsigned.Width.convert *)

Module shift. (* Unsigned.Width.shift *)

(* Unsigned.Width.shift.left *)
Parameter Inline left : Bits -> \Nat0.Fast -> Bits.
(* Unsigned.Width.shift.right *)
Parameter Inline right : Bits -> \Nat0.Fast -> Bits.

End shift. (* Unsigned.Width.shift *)

Module Law. (* Unsigned.Width.Law *)

Module modulus. (* Unsigned.Width.Law.modulus *)

(* Unsigned.Width.Law.modulus.specification *)
Parameter specification
  : (modulus \into \Nat0.Fast) = Nat0.Fast.shift.left 1%nat0_fast (bits \into \Nat0.Fast).

End modulus. (* Unsigned.Width.Law.modulus *)

Module conversion. (* Unsigned.Width.Law.conversion *)

(* Unsigned.Width.Law.conversion.boundedness *)
Parameter boundedness
  : \forall (x : Bits), (convert.into.nat0.fast x < (modulus \into \Nat0.Fast))%nat0_fast.

(* Unsigned.Width.Law.conversion.reduction *)
Parameter reduction
  : \forall (n : \Nat0.Fast),
      convert.into.nat0.fast (convert.from.nat0.fast n) = (n \modulo modulus).

(* Unsigned.Width.Law.conversion.section *)
Parameter section
  : \forall (x : Bits), convert.from.nat0.fast (convert.into.nat0.fast x) = x.

Module shifting. (* Unsigned.Width.Law.conversion.shifting *)

(* Unsigned.Width.Law.conversion.shifting.left *)
Parameter left
  : \forall (x : Bits) (k : \Nat0.Fast),
      (convert.into.nat0.fast (shift.left x k)
        = Nat0.Fast.shift.left (convert.into.nat0.fast x) k \modulo modulus).

(* Unsigned.Width.Law.conversion.shifting.right *)
Parameter right
  : \forall (x : Bits) (k : \Nat0.Fast),
      convert.into.nat0.fast (shift.right x k)
      = Nat0.Fast.shift.right (convert.into.nat0.fast x) k.

End shifting. (* Unsigned.Width.Law.conversion.shifting *)

End conversion. (* Unsigned.Width.Law.conversion *)

End Law. (* Unsigned.Width.Law *)

End Width. (* Unsigned.Width *)

(* The unsigned integer of a width: its type, its operations through the
 * number its bits are read as, and their laws, for every width.
 *)
Module Model (W : Width). (* Unsigned.Model *)

(* Unsigned.Model.T *)
Inductive T : \Universe :=
  | introduction : W.Bits -> T.

(* The number of values, the arithmetic wrapping modulo it. *)
(* Unsigned.Model.modulus *)
(* [\Nat.Fast] *)
Definition modulus := W.modulus.

(* Unsigned.Model.Zero *)
(* [T] *)
Definition Zero := Model.introduction (W.convert.from.nat0.fast 0%nat0_fast).

(* Unsigned.Model.One *)
(* [T] *)
Definition One := Model.introduction (W.convert.from.nat0.fast 1%nat0_fast).

(* The greatest value, one below the modulus: every bit set. *)
(* Unsigned.Model.Max *)
(* [T] *)
Definition Max :=
  Model.introduction
    (W.convert.from.nat0.fast
      (Nat0.Fast.sub.saturating (modulus \into \Nat0.Fast) 1%nat0_fast)).

Module shift. (* Unsigned.Model.shift *)

(* Unsigned.Model.shift.left *)
(* [T -> \Nat0.Fast -> T] *)
Definition left := \fun (x : T) (k : \Nat0.Fast) .
  match x with
  | Model.introduction a => Model.introduction (W.shift.left a k)
  end.

(* Unsigned.Model.shift.right *)
(* [T -> \Nat0.Fast -> T] *)
Definition right := \fun (x : T) (k : \Nat0.Fast) .
  match x with
  | Model.introduction a => Model.introduction (W.shift.right a k)
  end.

End shift. (* Unsigned.Model.shift *)

Module append. (* Unsigned.Model.append *)

(* [x] with [b] written after its lowest bit, the highest bit dropped; [10]
 * is two in binary digits.
 *)
(* Unsigned.Model.append.bit *)
(* [Bit -> T -> T] *)
Definition bit := \fun (b : Bit) (x : T) .
  match x with
  | Model.introduction a =>
      Model.introduction
        (W.convert.from.nat0.fast
          (10 \mul W.convert.into.nat0.fast a \add (b \into \Nat0.Fast))%nat0_fast)
  end.

End append. (* Unsigned.Model.append *)

Module add. (* Unsigned.Model.add *)

Module avec. (* Unsigned.Model.add.avec *)

(* The carry out and the sum of [carried \add x \add y]: the carry is set when the
 * sum of the numbers is not below the modulus.
 *)
(* Unsigned.Model.add.avec.carry *)
(* [Bit -> T -> T -> Bit \Product T] *)
Definition carry := \fun (carried : Bit) (x : T) (y : T) .
  match x, y with
  | Model.introduction a, Model.introduction b =>
      let sum :=
        ((carried \into \Nat0.Fast)
          \add W.convert.into.nat0.fast a \add W.convert.into.nat0.fast b) in
      (match (sum <=> (modulus \into \Nat0.Fast)) with
       | Comparison.Less    => 0%bit
       | Comparison.Equal   => 1%bit
       | Comparison.Greater => 1%bit
       end \product
        (Model.introduction (W.convert.from.nat0.fast sum)))
  end.

End avec. (* Unsigned.Model.add.avec *)

End add. (* Unsigned.Model.add *)

(* Unsigned.Model.add *)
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

Module sub. (* Unsigned.Model.sub *)

Module avec. (* Unsigned.Model.sub.avec *)

(* The borrow out and the difference of [x \sub y \sub borrowed]: the borrow is set
 * when the number of [x] is below what is taken from it, and the modulus is
 * lent to [x] before the subtraction.
 *)
(* Unsigned.Model.sub.avec.borrow *)
(* [Bit -> T -> T -> Bit \Product T] *)
Definition borrow := \fun (borrowed : Bit) (x : T) (y : T) .
  match x, y with
  | Model.introduction a, Model.introduction b =>
      let taken :=
        ((borrowed \into \Nat0.Fast) \add W.convert.into.nat0.fast b) in
      (match ((W.convert.into.nat0.fast a) <=> taken) with
       | Comparison.Less    => 1%bit
       | Comparison.Equal   => 0%bit
       | Comparison.Greater => 0%bit
       end \product
        (Model.introduction
          (W.convert.from.nat0.fast
            (Nat0.Fast.sub.saturating
              (W.convert.into.nat0.fast a \add (modulus \into \Nat0.Fast)) taken))))
  end.

End avec. (* Unsigned.Model.sub.avec *)

End sub. (* Unsigned.Model.sub *)

(* Unsigned.Model.sub *)
(* [T -> T -> T] *)
Definition sub := \fun (x : T) (y : T) .
  match x, y with
  | Model.introduction a, Model.introduction b =>
      Model.introduction
        (W.convert.from.nat0.fast
          (Nat0.Fast.sub.saturating
            (W.convert.into.nat0.fast a \add (modulus \into \Nat0.Fast))
            (W.convert.into.nat0.fast b)))
  end.

#[export]
Instance T_sub
  : Sub T T T :=
  {| Sub.sub := sub |}.

(* The two's complement: [x] taken from [Zero], wrapping. *)
(* Unsigned.Model.negate *)
(* [T -> T] *)
Definition negate := \fun (x : T) . Zero \sub x.

#[export]
Instance T_negate
  : Negate T T :=
  {| Negate.negate := negate |}.

(* Unsigned.Model.mul *)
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

(* The bits read as a number in base two, the most significant first. *)
#[export]
Instance T_into_nat0_fast
  : T \Into \Nat0.Fast :=
  {| Into.into :=
      \fun (x : T) .
        match x with
        | Model.introduction a => W.convert.into.nat0.fast a
        end |}.

(* The value as a [Bin.Signed], through its [Nat0.Fast]. *)
#[export]
Instance T_into_bin_signed
  : T \Into Bin.Signed :=
  {| Into.into :=
      \fun (x : T) .
        (x \into \Nat0.Fast) \into Bin.Signed |}.

#[export]
Instance T_into_bits
  : T \Into W.Bits :=
  {| Into.into :=
      \fun (x : T) .
        match x with
        | Model.introduction a => a
        end |}.

#[export]
Instance Bits_into_t
  : W.Bits \Into T :=
  {| Into.into :=
      \fun (a : W.Bits) .
        Model.introduction a |}.

Module convert. (* Unsigned.Model.convert *)

Module into. (* Unsigned.Model.convert.into *)

(* [x] as a literal, in decimal. *)
(* Unsigned.Model.convert.into.numeral *)
(* [T -> Literal.Unsigned] *)
Definition numeral := \fun (x : T) .
  Literal.Unsigned.DEC (Nat0.Fast.convert.into.dec (x \into \Nat0.Fast)).

End into. (* Unsigned.Model.convert.into *)

Module from. (* Unsigned.Model.convert.from *)

Module nat. (* Unsigned.Model.convert.from.nat *)

(* [p] modulo the modulus. *)
(* Unsigned.Model.convert.from.nat.fast *)
(* [\Nat.Fast -> T] *)
Definition fast := \fun (p : \Nat.Fast) .
  Model.introduction (W.convert.from.nat0.fast (p \into \Nat0.Fast)).

End nat. (* Unsigned.Model.convert.from.nat *)

Module nat0. (* Unsigned.Model.convert.from.nat0 *)

(* [n] modulo the modulus. The case analysis comes first, so that the
 * conversion of a number that is a variable does not unfold into its bits.
 *)
(* Unsigned.Model.convert.from.nat0.fast *)
(* [\Nat0.Fast -> T] *)
Definition fast := \fun (n : \Nat0.Fast) .
  match n with
  | Nat0.Fast.Zero       => Zero
  | Nat0.Fast.Positive p => convert.from.nat.fast p
  end.

End nat0. (* Unsigned.Model.convert.from.nat0 *)

Module bin. (* Unsigned.Model.convert.from.bin *)

(* [z] modulo the modulus, a negative [z] counted down from it. *)
(* Unsigned.Model.convert.from.bin.signed *)
(* [Bin.Signed -> T] *)
Definition signed := \fun (z : Bin.Signed) .
  match z with
  | Bin.Signed.Negative p => \negate (convert.from.nat.fast p)
  | Bin.Signed.Zero       => Zero
  | Bin.Signed.Positive p => convert.from.nat.fast p
  end.

End bin. (* Unsigned.Model.convert.from.bin *)

(* A literal below the modulus, in decimal or hexadecimal, read in binary;
 * any larger is refused.
 *)
(* Unsigned.Model.convert.from.numeral *)
(* [Literal.Unsigned -> Option T] *)
Definition numeral := \fun (u : Literal.Unsigned) .
  let value :=
    match u with
    | Literal.Unsigned.DEC d => Nat0.Fast.convert.from.dec 0%nat0_fast d
    | Literal.Unsigned.HEX h => Nat0.Fast.convert.from.hex 0%nat0_fast h
    end in
  match (value <=> (modulus \into \Nat0.Fast)) with
  | Comparison.Less    => Some (convert.from.nat0.fast value)
  | Comparison.Equal   => None
  | Comparison.Greater => None
  end.

End from. (* Unsigned.Model.convert.from *)

End convert. (* Unsigned.Model.convert *)

Module mul. (* Unsigned.Model.mul *)

Module avec. (* Unsigned.Model.mul.avec *)

(* The flag and the wrapped product: the flag is set when the product of the
 * values is not below the modulus, as the high half of the full product is
 * then not zero.
 *)
(* Unsigned.Model.mul.avec.overflow *)
(* [T -> T -> Bit \Product T] *)
Definition overflow := \fun (x : T) (y : T) .
  (match (((x \into \Nat0.Fast) \mul (y \into \Nat0.Fast)) <=>
          (modulus \into \Nat0.Fast)) with
   | Comparison.Less    => 0%bit
   | Comparison.Equal   => 1%bit
   | Comparison.Greater => 1%bit
   end \product
    (x \mul y)).

End avec. (* Unsigned.Model.mul.avec *)

End mul. (* Unsigned.Model.mul *)

(* The quotient through [Nat0.Fast], [None] when [y] is zero. It is at most
 * [x], so it always fits.
 *)
(* Unsigned.Model.divide *)
(* [T -> T -> Option T] *)
Definition divide := \fun (x : T) (y : T) .
  match (y \into \Nat0.Fast) with
  | Nat0.Fast.Zero       => None
  | Nat0.Fast.Positive d => Some (convert.from.nat0.fast ((x \into \Nat0.Fast) \div d))
  end.

#[export]
Instance T_div
  : Div T T (Option T) :=
  {| Div.div := divide |}.

(* The remainder through [Nat0.Fast], [None] when [y] is zero. *)
(* Unsigned.Model.modulo *)
(* [T -> T -> Option T] *)
Definition modulo := \fun (x : T) (y : T) .
  match (y \into \Nat0.Fast) with
  | Nat0.Fast.Zero       => None
  | Nat0.Fast.Positive d => Some (convert.from.nat0.fast ((x \into \Nat0.Fast) \modulo d))
  end.

#[export]
Instance T_modulo
  : Modulo T T (Option T) :=
  {| Modulo.modulo := modulo |}.

(* Unsigned.Model.LessThan *)
(* [T -> T -> \Prop] *)
Definition LessThan := \fun (x : T) (y : T) .
  ((x \into \Nat0.Fast) < (y \into \Nat0.Fast))%nat0_fast.

(* Unsigned.Model.LessThanOrEqualTo *)
(* [T -> T -> \Prop] *)
Definition LessThanOrEqualTo := Closure.Reflexive LessThan.

(* Unsigned.Model.equal_to *)
(* [T -> T -> \Bool] *)
Definition equal_to := \fun (x : T) (y : T) .
  ((x \into \Nat0.Fast) == (y \into \Nat0.Fast)).

(* Unsigned.Model.less_than *)
(* [T -> T -> \Bool] *)
Definition less_than := \fun (x : T) (y : T) .
  ((x \into \Nat0.Fast) \precedes (y \into \Nat0.Fast)).

#[local]
Notation "x < y" := (LessThan x y) (only parsing)
  : principia_unsigned_scope.
#[local]
Notation "x <= y" := (LessThanOrEqualTo x y) (only parsing)
  : principia_unsigned_scope.
#[local]
Bind Scope principia_unsigned_scope with T.
#[local]
Open Scope principia_unsigned_scope.

Module Law1. (* Unsigned.Model.Law *)

Module conversion. (* Unsigned.Model.Law.conversion *)

(* Unsigned.Model.Law.conversion.boundedness *)
Theorem boundedness
  : \forall (x : T), ((x \into \Nat0.Fast) < (modulus \into \Nat0.Fast))%nat0_fast.
Proof.
  intros x.
  match &x with | introduction a end.
  ipso (W.Law.conversion.boundedness &a).
Qed.

(* Unsigned.Model.Law.conversion.reduction *)
Theorem reduction
  : \forall (n : \Nat0.Fast),
      (convert.from.nat0.fast n \into \Nat0.Fast) = (n \modulo modulus).
Proof.
  intros n.
  match &n with | Zero | Positive p end.
  - ipso (W.Law.conversion.reduction 0%nat0_fast).
  - ipso (W.Law.conversion.reduction (&p \into \Nat0.Fast)).
Qed.

(* Unsigned.Model.Law.conversion.zero *)
Theorem zero : (Zero \into \Nat0.Fast) = 0%nat0_fast.
Proof.
  let proof read := conversion.reduction 0%nat0_fast.
  leibniz
    (Modular.Law.remainder.identity 0%nat0_fast modulus (Modular.Law.divisor.positivity modulus))
    in &read.
  ipso &read.
Qed.

(* Unsigned.Model.Law.conversion.one *)
Theorem one : (One \into \Nat0.Fast) = 1%nat0_fast.
Proof.
  let proof read := conversion.reduction 1%nat0_fast.
  leibniz
    (Modular.Law.remainder.identity 1%nat0_fast modulus
      (unit_exceedance modulus W.bits W.Law.modulus.specification))
    in &read.
  ipso &read.
Qed.

(* Unsigned.Model.Law.conversion.injectivity *)
Theorem injectivity
  : \forall {x : T} {y : T}, (x \into \Nat0.Fast) = (y \into \Nat0.Fast) -> x = y.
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
(* Unsigned.Model.Law.conversion.carry *)
Theorem carry
  : \forall (carry : Bit) (x : T) (y : T),
      ((carry \into \Nat0.Fast) \add (x \into \Nat0.Fast) \add (y \into \Nat0.Fast)
        = (modulus \into \Nat0.Fast) \mul (\pi_1 (add.avec.carry carry x y) \into \Nat0.Fast)
          \add (\pi_2 (add.avec.carry carry x y) \into \Nat0.Fast)).
Proof.
  intros carry x y.
  match &x with | introduction a end.
  match &y with | introduction b end.
  let u := W.convert.into.nat0.fast &a.
  let v := W.convert.into.nat0.fast &b.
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
    let proof left := W.Law.conversion.boundedness &a.
    let proof right := W.Law.conversion.boundedness &b.
    lemma least
      : ((&carry \into \Nat0.Fast) \add &u <= (modulus \into \Nat0.Fast))%nat0_fast.
    {
      match &carry with | Zero | One end.
      - disj _, &left.
      - lemma facto
          : (1 \add W.convert.into.nat0.fast &a <= (modulus \into \Nat0.Fast))%nat0_fast.
        {
          mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &left |- *.
          let proof next := Nat0.Law.order.succession _ _ &left.
          leibniz
            (Nat0.Law.addition.commutativity
              (W.convert.into.nat0.fast &a \into \Nat0)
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
    := Modular.Law.sum.wrapping ((&carry \into \Nat0.Fast) \add &u \add &v) modulus &below.
  leibniz
    (Nat0.Fast.Law.multiplication.commutativity
      (modulus \into \Nat0.Fast)
      ((\pi_1
          (add.avec.carry &carry (Model.introduction &a) (Model.introduction &b)))
        \into \Nat0.Fast))
    in |- *.
  lemma read
    : \forall (n : \Nat0.Fast),
        W.convert.into.nat0.fast (W.convert.from.nat0.fast n) = (n \modulo modulus).
  {
    intro n.
    ipso (W.Law.conversion.reduction &n).
  }
  leibniz (symm (&read ((&carry \into \Nat0.Fast) \add &u \add &v))) in &wrapped.
  ipso &wrapped.
Qed.

(* Unsigned.Model.Law.conversion.borrow *)
Theorem borrow
  : \forall (borrow : Bit) (x : T) (y : T),
      ((x \into \Nat0.Fast) \add (modulus \into \Nat0.Fast)
        \mul (\pi_1 (sub.avec.borrow borrow x y) \into \Nat0.Fast)
        = (y \into \Nat0.Fast) \add (borrow \into \Nat0.Fast)
          \add (\pi_2 (sub.avec.borrow borrow x y) \into \Nat0.Fast)).
Proof.
  intros borrow x y.
  match &x with | introduction a end.
  match &y with | introduction b end.
  let u := W.convert.into.nat0.fast &a.
  let v := W.convert.into.nat0.fast &b.
  let proof left := W.Law.conversion.boundedness &a.
  let proof right := W.Law.conversion.boundedness &b.
  lemma least
    : ((&borrow \into \Nat0.Fast) \add &v <= (modulus \into \Nat0.Fast))%nat0_fast.
  {
    match &borrow with | Zero | One end.
    - disj _, &right.
    - lemma facto
        : (1 \add W.convert.into.nat0.fast &b <= (modulus \into \Nat0.Fast))%nat0_fast.
      {
        mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &right |- *.
        let proof next := Nat0.Law.order.succession _ _ &right.
        leibniz
          (Nat0.Law.addition.commutativity
            (W.convert.into.nat0.fast &b \into \Nat0)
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
      (Model.introduction &b \into \Nat0.Fast) (&borrow \into \Nat0.Fast))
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
          (&u \add (modulus \into \Nat0.Fast))
          ((&borrow \into \Nat0.Fast) \add &v)))) in &wrapped.
  ipso &wrapped.
Qed.

(* Unsigned.Model.Law.conversion.addition *)
Theorem addition
  : \forall (x : T) (y : T),
      (((x \add y) \into \Nat0.Fast)
        = ((x \into \Nat0.Fast) \add (y \into \Nat0.Fast)) \modulo modulus)%nat0_fast.
Proof.
  intros x y.
  match &x with | introduction a end.
  match &y with | introduction b end.
  ipso
    (W.Law.conversion.reduction
      (W.convert.into.nat0.fast &a \add W.convert.into.nat0.fast &b)).
Qed.

(* Unsigned.Model.Law.conversion.subtraction *)
Theorem subtraction
  : \forall (x : T) (y : T),
      ((((x \sub y : T) \into \Nat0.Fast) \add (y \into \Nat0.Fast)) \modulo modulus
        = (x \into \Nat0.Fast)).
Proof.
  intros x y.
  lemma difference : &x \sub &y = (\pi_2 (sub.avec.borrow 0 &x &y)).
  {
    match &x with | introduction a end.
    match &y with | introduction b end.
    quod idem est.
  }
  lemma witness
    : ((\pi_1 (sub.avec.borrow 0 &x &y) \into \Nat0.Fast) \mul (modulus \into \Nat0.Fast)
        \add (&x \into \Nat0.Fast)
        = ((&x \sub &y : T) \into \Nat0.Fast) \add (&y \into \Nat0.Fast)
      \Conjunction (&x \into \Nat0.Fast) < (modulus \into \Nat0.Fast))%nat0_fast.
  {
    divide et impera.
    - let proof borrowed
        : ((&x \into \Nat0.Fast)
            \add (modulus \into \Nat0.Fast)
                \mul (\pi_1 (sub.avec.borrow 0 &x &y) \into \Nat0.Fast)
          = ((&y \into \Nat0.Fast) \add 0)
            \add (\pi_2 (sub.avec.borrow 0 &x &y) \into \Nat0.Fast))%nat0_fast
        := conversion.borrow 0 &x &y.
      leibniz
        -> &difference,
        -> (Nat0.Fast.Law.multiplication.commutativity
          (\pi_1 (sub.avec.borrow 0 &x &y) \into \Nat0.Fast)
          (modulus \into \Nat0.Fast)),
        -> (Nat0.Fast.Law.addition.commutativity
          ((modulus \into \Nat0.Fast)
            \mul (\pi_1 (sub.avec.borrow 0 &x &y) \into \Nat0.Fast))%nat0_fast
          (&x \into \Nat0.Fast)),
        -> &borrowed,
        -> (Nat0.Fast.Law.addition.commutativity
          (&y \into \Nat0.Fast) 0%nat0_fast)
        in |- *.
      match (Nat0.Fast.Law.addition.identity (&y \into \Nat0.Fast)) with | left _ end.
      leibniz
        -> &left,
        -> (Nat0.Fast.Law.addition.commutativity
          (&y \into \Nat0.Fast)
          (\pi_2 (sub.avec.borrow 0 &x &y) \into \Nat0.Fast))
        in |- *.
      quod idem est.
    - ipso (conversion.boundedness &x).
  }
  match &witness with | sum below end.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in &sum, &below |- *.
  match (Nat0.Law.division.uniqueness _ _ _ _ (&sum \conj &below)) with | _ facto end.
  ipso facto.
Qed.

(* Unsigned.Model.Law.conversion.negation *)
Theorem negation
  : \forall (x : T),
      ((((\negate x : T) \into \Nat0.Fast) \add (x \into \Nat0.Fast)) \modulo modulus
        = 0)%nat0_fast.
Proof.
  intros x.
  let proof facto := conversion.subtraction Zero &x.
  leibniz conversion.zero in &facto.
  ipso facto.
Qed.

(* Unsigned.Model.Law.conversion.appending *)
Theorem appending
  : \forall (b : Bit) (x : T),
      ((append.bit b x \into \Nat0.Fast)
        = (10 \mul (x \into \Nat0.Fast) \add (b \into \Nat0.Fast)) \modulo modulus)%nat0_fast.
Proof.
  intros b x.
  match &x with | introduction a end.
  ipso
    (W.Law.conversion.reduction
      (10 \mul W.convert.into.nat0.fast &a \add (&b \into \Nat0.Fast))%nat0_fast).
Qed.

(* Unsigned.Model.Law.conversion.section *)
Theorem section : \forall (x : T), convert.from.nat0.fast (x \into \Nat0.Fast) = x.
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

Module shifting. (* Unsigned.Model.Law.conversion.shifting *)

(* Unsigned.Model.Law.conversion.shifting.left *)
Theorem left
  : \forall (x : T) (k : \Nat0.Fast),
      ((shift.left x k \into \Nat0.Fast)
        = Nat0.Fast.shift.left (x \into \Nat0.Fast) k \modulo modulus).
Proof.
  intros x k.
  match &x with | introduction a end.
  ipso (W.Law.conversion.shifting.left &a &k).
Qed.

(* Unsigned.Model.Law.conversion.shifting.right *)
Theorem right
  : \forall (x : T) (k : \Nat0.Fast),
      (shift.right x k \into \Nat0.Fast) = Nat0.Fast.shift.right (x \into \Nat0.Fast) k.
Proof.
  intros x k.
  match &x with | introduction a end.
  ipso (W.Law.conversion.shifting.right &a &k).
Qed.

End shifting. (* Unsigned.Model.Law.conversion.shifting *)

(* Unsigned.Model.Law.conversion.multiplication *)
Theorem multiplication
  : \forall (x : T) (y : T),
      (((x \mul y) \into \Nat0.Fast)
        = ((x \into \Nat0.Fast) \mul (y \into \Nat0.Fast)) \modulo modulus)%nat0_fast.
Proof.
  intros x y.
  match &x with | introduction a end.
  match &y with | introduction b end.
  ipso
    (W.Law.conversion.reduction
      (W.convert.into.nat0.fast &a \mul W.convert.into.nat0.fast &b)).
Qed.

(* Unsigned.Model.Law.conversion.division *)
Theorem division
  : \forall (x : T) (y : T) (d : \Nat.Fast),
      (y \into \Nat0.Fast) = (d \into \Nat0.Fast)
      -> (\into \Nat0.Fast) \map (x \div y) = Some ((x \into \Nat0.Fast) \div d).
Proof.
  intros x y d e.
  lemma below : (((x \into \Nat0.Fast) \div &d) < (modulus \into \Nat0.Fast))%nat0_fast.
  {
    let proof bound := conversion.boundedness &x.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in &bound |- *.
    match (Nat0.Law.division.quotient.boundedness
            ((&x \into \Nat0.Fast) \into \Nat0)
              (&d \into \Nat))
    with | same | smaller end.
    - leibniz &same in |- *.
      ipso &bound.
    - ipso (Nat0.Law.order.strict.transitivity &smaller &bound).
  }
  lemma facto
    : (\into \Nat0.Fast) \map (divide &x &y) = Some ((x \into \Nat0.Fast) \div &d).
  {
    unfold divide in |- *.
    leibniz (Nat0.Fast.Law.conversion.from.nat.fast.computation &d) in &e.
    leibniz &e in |- *.
    unfold (_ \map _), Option.Option_functor, Option.map in |- *.
    leibniz
      -> (conversion.reduction ((x \into \Nat0.Fast) \div &d)),
      -> (Modular.Law.remainder.identity ((x \into \Nat0.Fast) \div &d) modulus &below)
      in |- *.
    quod idem est.
  }
  ipso facto.
Qed.

(* Unsigned.Model.Law.conversion.modulo *)
Theorem modulo
  : \forall (x : T) (y : T) (d : \Nat.Fast),
      (y \into \Nat0.Fast) = (d \into \Nat0.Fast)
      -> (\into \Nat0.Fast) \map (x \modulo y) = Some ((x \into \Nat0.Fast) \modulo d).
Proof.
  intros x y d e.
  lemma below : (((x \into \Nat0.Fast) \modulo &d) < (modulus \into \Nat0.Fast))%nat0_fast.
  {
    let proof bound := conversion.boundedness &y.
    leibniz &e in &bound.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in &bound |- *.
    match (Nat0.Law.division.specification
            ((&x \into \Nat0.Fast) \into \Nat0)
              (&d \into \Nat))
    with | _ smaller end.
    ipso (Nat0.Law.order.strict.transitivity &smaller &bound).
  }
  lemma facto
    : (\into \Nat0.Fast) \map (modulo &x &y) = Some ((x \into \Nat0.Fast) \modulo &d).
  {
    unfold modulo in |- *.
    leibniz (Nat0.Fast.Law.conversion.from.nat.fast.computation &d) in &e.
    leibniz &e in |- *.
    unfold (_ \map _), Option.Option_functor, Option.map in |- *.
    leibniz
      -> (conversion.reduction ((x \into \Nat0.Fast) \modulo &d)),
      -> (Modular.Law.remainder.identity ((x \into \Nat0.Fast) \modulo &d) modulus &below)
      in |- *.
    quod idem est.
  }
  ipso facto.
Qed.

Module comparison. (* Unsigned.Model.Law.conversion.comparison *)

(* Unsigned.Model.Law.conversion.comparison.equality *)
Theorem equality
  : \forall (x : T) (y : T),
      equal_to x y = ((x \into \Nat0.Fast) == (y \into \Nat0.Fast)).
Proof.
  intros x y.
  quod idem est.
Qed.

(* Unsigned.Model.Law.conversion.comparison.strict *)
Theorem strict
  : \forall (x : T) (y : T),
      less_than x y = ((x \into \Nat0.Fast) \precedes (y \into \Nat0.Fast)).
Proof.
  intros x y.
  quod idem est.
Qed.

End comparison. (* Unsigned.Model.Law.conversion.comparison *)

Module bin. (* Unsigned.Model.Law.conversion.bin *)

Module signed. (* Unsigned.Model.Law.conversion.bin.signed *)

(* Unsigned.Model.Law.conversion.bin.signed.section *)
Theorem section : \forall (x : T), convert.from.bin.signed (x \into Bin.Signed) = x.
Proof.
  intros x.
  lemma through
    : \forall (n : \Nat0.Fast),
        convert.from.bin.signed (n \into Bin.Signed) = convert.from.nat0.fast n.
  {
    intros n.
    match &n with | Zero | Positive p end; quod idem est.
  }
  euclid convert.from.bin.signed (&x \into Bin.Signed)
    = convert.from.bin.signed ((&x \into \Nat0.Fast) \into Bin.Signed)
        per definitionem
    = convert.from.nat0.fast (&x \into \Nat0.Fast)
        per &through (&x \into \Nat0.Fast)
    = &x
        per conversion.section &x.
Qed.

End signed. (* Unsigned.Model.Law.conversion.bin.signed *)

End bin. (* Unsigned.Model.Law.conversion.bin *)

Module bits. (* Unsigned.Model.Law.conversion.bits *)

(* Unsigned.Model.Law.conversion.bits.retraction *)
Theorem retraction : \forall (a : W.Bits), ((a \into T) \into W.Bits) = a.
Proof.
  intros a.
  quod idem est.
Qed.

(* Unsigned.Model.Law.conversion.bits.section *)
Theorem section : \forall (x : T), ((x \into W.Bits) \into T) = x.
Proof.
  intros x.
  match &x with | introduction a end.
  quod idem est.
Qed.

End bits. (* Unsigned.Model.Law.conversion.bits *)

End conversion. (* Unsigned.Model.Law.conversion *)

End Law1. (* Unsigned.Model.Law *)
Import Law1.

(* The values as the residues modulo the modulus: the laws of addition,
 * subtraction and multiplication are read through them.
 *)
Module Residue <: Modular.Width. (* Unsigned.Model.Residue *)

(* Unsigned.Model.Residue.T *)
Definition T := T.
(* Unsigned.Model.Residue.Zero *)
Definition Zero := Zero.
(* Unsigned.Model.Residue.One *)
Definition One := One.

Module convert. (* Unsigned.Model.Residue.convert *)

Module into. (* Unsigned.Model.Residue.convert.into *)

Module nat0. (* Unsigned.Model.Residue.convert.into.nat0 *)

(* Unsigned.Model.Residue.convert.into.nat0.fast *)
Definition fast := \fun (x : Model.T) . x \into \Nat0.Fast.

End nat0. (* Unsigned.Model.Residue.convert.into.nat0 *)

End into. (* Unsigned.Model.Residue.convert.into *)

End convert. (* Unsigned.Model.Residue.convert *)

(* Unsigned.Model.Residue.add *)
Definition add := add.
(* Unsigned.Model.Residue.Add_instance *)
Definition Add_instance := T_add.
(* Unsigned.Model.Residue.sub *)
Definition sub := sub.
(* Unsigned.Model.Residue.Sub_instance *)
Definition Sub_instance := T_sub.
(* Unsigned.Model.Residue.negate *)
Definition negate := negate.
(* Unsigned.Model.Residue.Negate_instance *)
Definition Negate_instance := T_negate.
(* Unsigned.Model.Residue.mul *)
Definition mul := mul.
(* Unsigned.Model.Residue.Mul_instance *)
Definition Mul_instance := T_mul.
(* Unsigned.Model.Residue.modulus *)
Definition modulus := modulus.

Module Law. (* Unsigned.Model.Residue.Law *)

Module addition. (* Unsigned.Model.Residue.Law.addition *)

(* Unsigned.Model.Residue.Law.addition.specification *)
Theorem specification : \forall (x : T) (y : T), x \add y = add x y.
Proof.
  intros x y.
  quod idem est.
Qed.

End addition. (* Unsigned.Model.Residue.Law.addition *)

Module subtraction. (* Unsigned.Model.Residue.Law.subtraction *)

(* Unsigned.Model.Residue.Law.subtraction.specification *)
Theorem specification : \forall (x : T) (y : T), x \sub y = sub x y.
Proof.
  intros x y.
  quod idem est.
Qed.

End subtraction. (* Unsigned.Model.Residue.Law.subtraction *)

Module negation. (* Unsigned.Model.Residue.Law.negation *)

(* Unsigned.Model.Residue.Law.negation.specification *)
Theorem specification : \forall (x : T), \negate x = negate x.
Proof.
  intros x.
  quod idem est.
Qed.

End negation. (* Unsigned.Model.Residue.Law.negation *)

Module multiplication. (* Unsigned.Model.Residue.Law.multiplication *)

(* Unsigned.Model.Residue.Law.multiplication.specification *)
Theorem specification : \forall (x : T) (y : T), x \mul y = mul x y.
Proof.
  intros x y.
  quod idem est.
Qed.

End multiplication. (* Unsigned.Model.Residue.Law.multiplication *)

Module conversion. (* Unsigned.Model.Residue.Law.conversion *)

(* Unsigned.Model.Residue.Law.conversion.zero *)
Theorem zero
  : convert.into.nat0.fast Zero = 0%nat0_fast.
Proof.
  ipso Model.Law1.conversion.zero.
Qed.

(* Unsigned.Model.Residue.Law.conversion.one *)
Theorem one
  : convert.into.nat0.fast One = 1%nat0_fast.
Proof.
  ipso Model.Law1.conversion.one.
Qed.

(* Unsigned.Model.Residue.Law.conversion.boundedness *)
Theorem boundedness
  : \forall (x : T), (convert.into.nat0.fast x < (modulus \into \Nat0.Fast))%nat0_fast.
Proof.
  ipso Model.Law1.conversion.boundedness.
Qed.

(* Unsigned.Model.Residue.Law.conversion.injectivity *)
Theorem injectivity
  : \forall {x : T} {y : T}, convert.into.nat0.fast x = convert.into.nat0.fast y -> x = y.
Proof.
  ipso (@Model.Law1.conversion.injectivity).
Qed.

(* Unsigned.Model.Residue.Law.conversion.addition *)
Theorem addition
  : \forall (x : T) (y : T),
      (convert.into.nat0.fast (add x y)
        = (convert.into.nat0.fast x \add convert.into.nat0.fast y) \modulo modulus).
Proof.
  ipso Model.Law1.conversion.addition.
Qed.

(* Unsigned.Model.Residue.Law.conversion.subtraction *)
Theorem subtraction
  : \forall (x : T) (y : T),
      ((convert.into.nat0.fast (sub x y) \add convert.into.nat0.fast y) \modulo modulus
        = convert.into.nat0.fast x).
Proof.
  ipso Model.Law1.conversion.subtraction.
Qed.

(* Unsigned.Model.Residue.Law.conversion.negation *)
Theorem negation
  : \forall (x : T),
      ((convert.into.nat0.fast (\negate x) \add convert.into.nat0.fast x) \modulo modulus
        = 0)%nat0_fast.
Proof.
  ipso Model.Law1.conversion.negation.
Qed.

(* Unsigned.Model.Residue.Law.conversion.multiplication *)
Theorem multiplication
  : \forall (x : T) (y : T),
      (convert.into.nat0.fast (mul x y)
        = (convert.into.nat0.fast x \mul convert.into.nat0.fast y) \modulo modulus).
Proof.
  ipso Model.Law1.conversion.multiplication.
Qed.

End conversion. (* Unsigned.Model.Residue.Law.conversion *)

End Law. (* Unsigned.Model.Residue.Law *)

End Residue. (* Unsigned.Model.Residue *)

Module Law2. (* Unsigned.Model.Law *)

Include Modular.Law.arithmetic Residue.

Module equality. (* Unsigned.Model.Law.equality *)

(* Unsigned.Model.Law.equality.reflection *)
Theorem reflection : \forall (x : T) (y : T), equal_to x y = true \Biconditional x = y.
Proof.
  intros x y.
  leibniz (conversion.comparison.equality &x &y) in |- *.
  let proof r :=
    Setoid.Decidable.reflection (&x \into \Nat0.Fast) (&y \into \Nat0.Fast).
  divide et impera.
  - intro c.
    ipso (conversion.injectivity (modus aequans &r, &c)).
  - intro e.
    ipso (modus aequans &r, (congru (\into \Nat0.Fast), &e)).
Qed.

End equality. (* Unsigned.Model.Law.equality *)

Module order. (* Unsigned.Model.Law.order *)

Module strict. (* Unsigned.Model.Law.order.strict *)

(* Unsigned.Model.Law.order.strict.specification *)
Theorem specification
  : \forall (x : T) (y : T),
      LessThan x y
        \Biconditional Nat0.Fast.LessThan (x \into \Nat0.Fast) (y \into \Nat0.Fast).
Proof.
  intros x y.
  divide et impera.
  - ut supra.
  - intro h.
    ipso &h.
Qed.

(* Unsigned.Model.Law.order.strict.transitivity *)
Theorem transitivity
  : \forall {x : T} {y : T} {z : T}, x < y -> y < z -> x < z.
Proof.
  intros x y z h1 h2.
  let proof g1 := modus aequans (order.strict.specification &x &y), &h1.
  let proof g2 := modus aequans (order.strict.specification &y &z), &h2.
  let proof facto := modus aequans (order.strict.specification &x &z),
    (Nat0.Fast.Law.order.strict.transitivity &g1 &g2).
  ipso facto.
Qed.

(* Unsigned.Model.Law.order.strict.irreflexivity *)
Theorem irreflexivity : \forall (x : T), \neg (x < x).
Proof.
  intro x.
  intro h.
  let proof g := modus aequans (order.strict.specification &x &x), &h.
  ex (Nat0.Fast.Law.order.strict.irreflexivity (&x \into \Nat0.Fast) &g) quodlibet.
Qed.

(* Unsigned.Model.Law.order.strict.trichotomy *)
Theorem trichotomy : \forall (x : T) (y : T), (x < y) \Disjunction (x = y) \Disjunction (y < x).
Proof.
  intros x y.
  let proof t
    := Nat0.Fast.Law.order.strict.trichotomy
      (&x \into \Nat0.Fast) (&y \into \Nat0.Fast).
  match &t : Disjunction with | introduction_left less | introduction_right rest end.
  - disj (modus aequans (order.strict.specification &x &y), &less), _.
  - match &rest : Disjunction with | introduction_left equal | introduction_right greater end.
    + ipso (_ \disj ((conversion.injectivity &equal) \disj _)).
    + ipso (_ \disj (_ \disj (modus aequans (order.strict.specification &y &x), &greater))).
Qed.

(* Unsigned.Model.Law.order.strict.reflection *)
Theorem reflection : \forall (x : T) (y : T), less_than x y = true \Biconditional x < y.
Proof.
  intros x y.
  leibniz (conversion.comparison.strict &x &y) in |- *.
  let proof r := Ordered.reflection (&x \into \Nat0.Fast) (&y \into \Nat0.Fast).
  divide et impera.
  - intro c.
    ipso (modus aequans (order.strict.specification &x &y), (modus aequans &r, &c)).
  - intro h.
    ipso (modus aequans &r, (modus aequans (order.strict.specification &x &y), &h)).
Qed.

End strict. (* Unsigned.Model.Law.order.strict *)

(* Unsigned.Model.Law.order.specification *)
Theorem specification : \forall (x : T) (y : T), x <= y \Biconditional x = y \Disjunction x < y.
Proof.
  intros x y.
  divide et impera.
  - ut supra.
  - intro h.
    ipso &h.
Qed.

End order. (* Unsigned.Model.Law.order *)

Module flag. (* Unsigned.Model.Law.flag *)

Module addition. (* Unsigned.Model.Law.flag.addition *)

(* Unsigned.Model.Law.flag.addition.specification *)
Theorem specification
  : \forall (x : T) (y : T),
      ((x \into \Nat0.Fast) \add (y \into \Nat0.Fast)
        = (modulus \into \Nat0.Fast)
          \mul (\pi_1 (add.avec.carry 0 x y) \into \Nat0.Fast)
          \add ((x \add y) \into \Nat0.Fast))%nat0_fast.
Proof.
  intros x y.
  let proof carried := conversion.carry 0 &x &y.
  match &x with | introduction a end.
  match &y with | introduction b end.
  ipso &carried.
Qed.

End addition. (* Unsigned.Model.Law.flag.addition *)

Module subtraction. (* Unsigned.Model.Law.flag.subtraction *)

(* Unsigned.Model.Law.flag.subtraction.specification *)
Theorem specification
  : \forall (x : T) (y : T),
      ((x \into \Nat0.Fast)
        \add (modulus \into \Nat0.Fast)
            \mul (\pi_1 (sub.avec.borrow 0 x y) \into \Nat0.Fast)
        = (y \into \Nat0.Fast) \add ((x \sub y) \into \Nat0.Fast))%nat0_fast.
Proof.
  intros x y.
  lemma difference : &x \sub &y = (\pi_2 (sub.avec.borrow 0 &x &y)).
  {
    match &x with | introduction a end.
    match &y with | introduction b end.
    quod idem est.
  }
  let proof b
    : ((&x \into \Nat0.Fast)
        \add (modulus \into \Nat0.Fast)
            \mul (\pi_1 (sub.avec.borrow 0 &x &y) \into \Nat0.Fast)
      = ((&y \into \Nat0.Fast) \add 0)
        \add (\pi_2 (sub.avec.borrow 0 &x &y) \into \Nat0.Fast))%nat0_fast
    := conversion.borrow 0 &x &y.
  match (Nat0.Fast.Law.addition.identity (&y \into \Nat0.Fast)) with | _ r end.
  leibniz &r in &b.
  leibniz &difference in |- *.
  ipso &b.
Qed.

End subtraction. (* Unsigned.Model.Law.flag.subtraction *)

Module multiplication. (* Unsigned.Model.Law.flag.multiplication *)

(* Unsigned.Model.Law.flag.multiplication.specification *)
Theorem specification
  : \forall (x : T) (y : T),
      mul.avec.overflow x y
      = (match (((x \into \Nat0.Fast) \mul (y \into \Nat0.Fast)) <=>
                (modulus \into \Nat0.Fast)) with
         | Comparison.Less    => 0%bit
         | Comparison.Equal   => 1%bit
         | Comparison.Greater => 1%bit
         end \product
        (x \mul y)).
Proof.
  intros x y.
  quod idem est.
Qed.

End multiplication. (* Unsigned.Model.Law.flag.multiplication *)

End flag. (* Unsigned.Model.Law.flag *)

Module maximum. (* Unsigned.Model.Law.maximum *)

(* [Max] is one below the modulus. *)
(* Unsigned.Model.Law.maximum.specification *)
Theorem specification : ((Max \into \Nat0.Fast) \add 1 = (modulus \into \Nat0.Fast))%nat0_fast.
Proof.
  match (Modular.Law.predecessor.specification modulus) with | below sum end.
  let proof read
    : W.convert.into.nat0.fast
        (W.convert.from.nat0.fast
          (Nat0.Fast.sub.saturating (modulus \into \Nat0.Fast) 1%nat0_fast))
      = (Nat0.Fast.sub.saturating (modulus \into \Nat0.Fast) 1 \modulo modulus)%nat0_fast
    := W.Law.conversion.reduction
        (Nat0.Fast.sub.saturating (modulus \into \Nat0.Fast) 1%nat0_fast).
  leibniz (Modular.Law.remainder.identity _ modulus &below) in &read.
  lemma value
    : (Max \into \Nat0.Fast)
      = Nat0.Fast.sub.saturating (modulus \into \Nat0.Fast) 1%nat0_fast.
  {
    ipso &read.
  }
  leibniz &value in |- *.
  ipso &sum.
Qed.

End maximum. (* Unsigned.Model.Law.maximum *)

(* The value keeps the order. *)
(* Unsigned.Model.Law.preservation *)
Lemma preservation
  : \forall (x : T) (y : T),
      LessThanOrEqualTo x y
      -> Nat0.Fast.LessThanOrEqualTo (x \into \Nat0.Fast) (y \into \Nat0.Fast).
Proof.
  intros x y h.
  match (modus aequans (order.specification &x &y), &h) with | e | smaller end.
  - leibniz &e in |- *.
    ipso ((refl (&y \into \Nat0.Fast)) \disj _).
  - ipso (_ \disj (modus aequans (order.strict.specification &x &y), &smaller)).
Qed.

(* The order of the values is the order of the type. *)
(* Unsigned.Model.Law.reflection *)
Lemma reflection
  : \forall (x : T) (y : T),
      Nat0.Fast.LessThanOrEqualTo (x \into \Nat0.Fast) (y \into \Nat0.Fast)
      -> LessThanOrEqualTo x y.
Proof.
  intros x y h.
  match &h with | e | smaller end.
  - let proof facto := modus aequans (order.specification &x &y),
      ((conversion.injectivity &e) \disj _).
    ipso facto.
  - let proof facto := modus aequans (order.specification &x &y),
      (_ \disj (modus aequans (order.strict.specification &x &y), &smaller)).
    ipso facto.
Qed.

Module bound. (* Unsigned.Model.Law.bound *)

(* A value above [Max] would be at least [Max \add 1], the modulus. *)
(* Unsigned.Model.Law.bound.range *)
Theorem range
  : \forall (x : T), ((x \into \Nat0.Fast) <= (Max \into \Nat0.Fast))%nat0_fast.
Proof.
  intro x.
  lemma above : \neg ((Max \into \Nat0.Fast) < (x \into \Nat0.Fast))%nat0_fast.
  {
    intro g.
    let proof spec := maximum.specification.
    let proof bound := conversion.boundedness &x.
    mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &g, &spec, &bound.
    let proof s
      := Nat0.Law.order.succession
        ((Max \into \Nat0.Fast) \into \Nat0)
        ((&x \into \Nat0.Fast) \into \Nat0) &g.
    leibniz &spec in &s.
    ex (Nat0.Law.order.strict.irreflexivity (modulus \into \Nat0.Fast \into \Nat0)
          (Closure.Reflexive.Law.left.absorption &s &bound))
      quodlibet.
  }
  let proof facto := modus aequans
    (Closure.Reflexive.Law.negation
      (Max \into \Nat0.Fast) (&x \into \Nat0.Fast)),
    &above.
  ipso facto.
Qed.

(* Unsigned.Model.Law.bound.lower *)
Theorem lower : \forall (x : T), Zero <= x.
Proof.
  intro x.
  lemma low : (0 <= (x \into \Nat0.Fast))%nat0_fast.
  {
    match (&x \into \Nat0.Fast) with | | p end.
    - ipso ((refl 0%nat0_fast) \disj _).
    - lemma facto : (0 < Nat0.Fast.Positive p)%nat0_fast.
      {
        unfold Nat0.Fast.LessThan in |- *.
        exists &p.
        quod idem est.
      }
      disj _, &facto.
  }
  leibniz (symm conversion.zero) in &low.
  ipso (reflection Zero &x &low).
Qed.

(* Unsigned.Model.Law.bound.upper *)
Theorem upper : \forall (x : T), x <= Max.
Proof.
  intro x.
  ipso (reflection &x Max (bound.range &x)).
Qed.

End bound. (* Unsigned.Model.Law.bound *)

Module overflow. (* Unsigned.Model.Law.overflow *)

Module addition. (* Unsigned.Model.Law.overflow.addition *)

(* A clear carry leaves the sum as it is, below the modulus; a set one takes
 * the modulus away, so the sum was at least the modulus.
 *)
(* Unsigned.Model.Law.overflow.addition.specification *)
Theorem specification
  : \forall (x : T) (y : T),
      (\pi_1 (add.avec.carry 0 x y)) = 0%bit
      \Biconditional ((x \into \Nat0.Fast) \add (y \into \Nat0.Fast)
          < (modulus \into \Nat0.Fast))%nat0_fast.
Proof.
  intros x y.
  let proof s := flag.addition.specification &x &y.
  match ((\pi_1 (add.avec.carry 0 &x &y))) with | Zero | One end |- f.
  - let proof t := &s.
    match (Nat0.Fast.Law.multiplication.annihilativity (modulus \into \Nat0.Fast)) with | _ z end.
    match (Nat0.Fast.Law.addition.identity ((&x \add &y) \into \Nat0.Fast)) with | l _ end.
    leibniz
      -> Bit.Law.conversion.into.nat0.fast.computation.zero,
      -> &z,
      -> &l
      in &t.
    divide et impera.
    + intro e.
      leibniz &t in |- *.
      ipso (conversion.boundedness (&x \add &y)).
    + intro h.
      quod idem est.
  - let proof t := &s.
    leibniz Bit.Law.conversion.into.nat0.fast.computation.one in &t.
    match (Nat0.Fast.Law.multiplication.identity (modulus \into \Nat0.Fast)) with | _ r end.
    leibniz &r in &t.
    divide et impera.
    + quod est absurdum.
    + intro h.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in &t, &h.
      let proof at_least
        := Nat0.Law.addition.right.order.extensivity
          (((&x \add &y) \into \Nat0.Fast) \into \Nat0)
          ((modulus \into \Nat0.Fast) \into \Nat0).
      leibniz?
        (Nat0.Law.addition.commutativity
          (((&x \add &y) \into \Nat0.Fast) \into \Nat0)
          ((modulus \into \Nat0.Fast) \into \Nat0)),
        &t
        in &at_least.
      ex (Nat0.Law.order.strict.irreflexivity ((modulus \into \Nat0.Fast) \into \Nat0)
            (Closure.Reflexive.Law.left.absorption &at_least &h))
        quodlibet.
Qed.

(* Unsigned.Model.Law.overflow.addition.exactness *)
Theorem exactness
  : \forall (x : T) (y : T),
      (\pi_1 (add.avec.carry 0 x y)) = 0%bit
      ->
        (((x \add y) \into \Nat0.Fast)
          = (x \into \Nat0.Fast) \add (y \into \Nat0.Fast)).
Proof.
  intros x y f.
  let proof s := flag.addition.specification &x &y.
  leibniz &f in &s.
  match (Nat0.Fast.Law.multiplication.annihilativity (modulus \into \Nat0.Fast)) with | _ z end.
  match (Nat0.Fast.Law.addition.identity ((&x \add &y) \into \Nat0.Fast)) with | l _ end.
  leibniz
    -> Bit.Law.conversion.into.nat0.fast.computation.zero,
    -> &z,
    -> &l
    in &s.
  ipso &s.
Qed.

(* Two clear carries make both sums exact, and [Nat0.Fast]'s addition keeps
 * the order.
 *)
(* Unsigned.Model.Law.overflow.addition.monotonicity *)
Theorem monotonicity
  : \forall (x : T) (y : T) (z : T),
      (\pi_1 (add.avec.carry 0 x y)) = 0%bit
      -> (\pi_1 (add.avec.carry 0 x z)) = 0%bit
      -> y < z -> x \add y < x \add z.
Proof.
  intros x y z fy fz h.
  let proof g := modus aequans (order.strict.specification &y &z), &h.
  lemma s
    : ((x \into \Nat0.Fast) \add (y \into \Nat0.Fast)
      < (x \into \Nat0.Fast) \add (z \into \Nat0.Fast))%nat0_fast.
  {
    mutatis mutandis (\Nat0.Fast -> \Nat0) in &g |- *.
    let proof facto := Nat0.Law.addition.order.strict.monotonicity
      ((&x \into \Nat0.Fast) \into \Nat0)
      ((&y \into \Nat0.Fast) \into \Nat0)
      ((&z \into \Nat0.Fast) \into \Nat0) &g.
    ipso facto.
  }
  leibniz
    <- (overflow.addition.exactness &x &y &fy),
    <- (overflow.addition.exactness &x &z &fz)
    in &s.
  ipso (modus aequans (order.strict.specification (&x \add &y) (&x \add &z)), &s).
Qed.

End addition. (* Unsigned.Model.Law.overflow.addition *)

Module subtraction. (* Unsigned.Model.Law.overflow.subtraction *)

(* A clear borrow leaves [x] as [y] plus the difference, so [y <= x]; a set
 * one adds the modulus to [x], which [y] and a difference below the modulus
 * cannot reach when [y <= x].
 *)
(* Unsigned.Model.Law.overflow.subtraction.specification *)
Theorem specification
  : \forall (x : T) (y : T),
      (\pi_1 (sub.avec.borrow 0 x y)) = 0%bit \Biconditional y <= x.
Proof.
  intros x y.
  let proof s := flag.subtraction.specification &x &y.
  match ((\pi_1 (sub.avec.borrow 0 &x &y))) with | Zero | One end |- f.
  - let proof t := &s.
    match (Nat0.Fast.Law.multiplication.annihilativity (modulus \into \Nat0.Fast)) with | _ z end.
    leibniz
      -> Bit.Law.conversion.into.nat0.fast.computation.zero,
      -> &z
      in &t.
    match (Nat0.Fast.Law.addition.identity (&x \into \Nat0.Fast)) with | _ r end.
    leibniz &r in &t.
    divide et impera.
    + intro e.
      lemma g : ((y \into \Nat0.Fast) <= (x \into \Nat0.Fast))%nat0_fast.
      {
        leibniz &t in |- *.
        mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
        leibniz
          (Nat0.Law.addition.commutativity
            ((&y \into \Nat0.Fast) \into \Nat0)
            (((&x \sub &y) \into \Nat0.Fast) \into \Nat0))
          in |- *.
        let proof facto := Nat0.Law.addition.right.order.extensivity
          (((&x \sub &y) \into \Nat0.Fast) \into \Nat0)
          ((&y \into \Nat0.Fast) \into \Nat0).
        ipso facto.
      }
      ipso (reflection &y &x &g).
    + intro h.
      quod idem est.
  - let proof t := &s.
    leibniz Bit.Law.conversion.into.nat0.fast.computation.one in &t.
    match (Nat0.Fast.Law.multiplication.identity (modulus \into \Nat0.Fast)) with | _ r end.
    leibniz &r in &t.
    divide et impera.
    + quod est absurdum.
    + intro h.
      let proof le := preservation &y &x &h.
      let proof lt := conversion.boundedness (&x \sub &y).
      mutatis mutandis (\Nat0.Fast -> \Nat0) in &t, &le, &lt.
      lemma g
        : ((&y \into \Nat0.Fast \into \Nat0) \add ((&x \sub &y) \into \Nat0.Fast \into \Nat0)
          < (&x \into \Nat0.Fast \into \Nat0) \add (modulus \into \Nat0.Fast \into \Nat0))%n0.
      {
        let proof first
          := Nat0.Law.addition.order.strict.monotonicity
            (&y \into \Nat0.Fast \into \Nat0) ((&x \sub &y) \into \Nat0.Fast \into \Nat0)
            (modulus \into \Nat0.Fast \into \Nat0) &lt.
        let proof second
          := Nat0.Law.addition.order.monotonicity
            (modulus \into \Nat0.Fast \into \Nat0) (&y \into \Nat0.Fast \into \Nat0)
            (&x \into \Nat0.Fast \into \Nat0) &le.
        leibniz
          -> (Nat0.Law.addition.commutativity
                (modulus \into \Nat0.Fast \into \Nat0) (&y \into \Nat0.Fast \into \Nat0)),
          -> (Nat0.Law.addition.commutativity
                (modulus \into \Nat0.Fast \into \Nat0) (&x \into \Nat0.Fast \into \Nat0))
          in &second.
        ipso (Closure.Reflexive.Law.right.absorption &first &second).
      }
      leibniz (symm &t) in &g.
      ex (Nat0.Law.order.strict.irreflexivity
            ((&x \into \Nat0.Fast \into \Nat0) \add (modulus \into \Nat0.Fast \into \Nat0)) &g)
        quodlibet.
Qed.

(* Unsigned.Model.Law.overflow.subtraction.exactness *)
Theorem exactness
  : \forall (x : T) (y : T),
      (\pi_1 (sub.avec.borrow 0 x y)) = 0%bit
      ->
        ((y \into \Nat0.Fast) \add ((x \sub y) \into \Nat0.Fast)
          = (x \into \Nat0.Fast)).
Proof.
  intros x y f.
  let proof s := flag.subtraction.specification &x &y.
  leibniz &f in &s.
  match (Nat0.Fast.Law.multiplication.annihilativity (modulus \into \Nat0.Fast)) with | _ z end.
  match (Nat0.Fast.Law.addition.identity (&x \into \Nat0.Fast)) with | _ r end.
  leibniz
    -> Bit.Law.conversion.into.nat0.fast.computation.zero,
    -> &z,
    -> &r
    in &s.
  ipso &s.
Qed.

End subtraction. (* Unsigned.Model.Law.overflow.subtraction *)

Module multiplication. (* Unsigned.Model.Law.overflow.multiplication *)

(* The flag is clear exactly when [<=>] puts the product of the
 * values below the modulus.
 *)
(* Unsigned.Model.Law.overflow.multiplication.specification *)
Theorem specification
  : \forall (x : T) (y : T),
      (\pi_1 (mul.avec.overflow x y)) = 0%bit
      \Biconditional ((x \into \Nat0.Fast) \mul (y \into \Nat0.Fast)
          < (modulus \into \Nat0.Fast))%nat0_fast.
Proof.
  intros x y.
  leibniz (flag.multiplication.specification &x &y) in |- *.
  let proof s
    := Ordered.Law.comparison.specification
      ((&x \into \Nat0.Fast) \mul (&y \into \Nat0.Fast))
      (modulus \into \Nat0.Fast).
  match &s with | strict _ end.
  match (((&x \into \Nat0.Fast) \mul (&y \into \Nat0.Fast)) <=>
          (modulus \into \Nat0.Fast))
    with | Less | Equal | Greater end |- c.
  - divide et impera.
    + intro e.
      ipso (modus aequans &strict, (refl Comparison.Less)).
    + intro h.
      quod idem est.
  - divide et impera.
    + quod est absurdum.
    + intro h.
      let proof l := modus aequans &strict, &h.
      ex &l quodlibet.
  - divide et impera.
    + quod est absurdum.
    + intro h.
      let proof l := modus aequans &strict, &h.
      ex &l quodlibet.
Qed.

(* A clear flag puts the product below the modulus, where the remainder leaves
 * it as it is.
 *)
(* Unsigned.Model.Law.overflow.multiplication.exactness *)
Theorem exactness
  : \forall (x : T) (y : T),
      (\pi_1 (mul.avec.overflow x y)) = 0%bit
      -> (((x \mul y) \into \Nat0.Fast)
          = (x \into \Nat0.Fast) \mul (y \into \Nat0.Fast)).
Proof.
  intros x y f.
  let proof h := modus aequans (overflow.multiplication.specification &x &y), &f.
  leibniz (conversion.multiplication &x &y) in |- *.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in &h |- *.
  let proof facto := Nat0.Law.modulo.identity
    (((&x \into \Nat0.Fast) \into \Nat0)
      \mul ((&y \into \Nat0.Fast) \into \Nat0))
    (modulus \into \Nat) &h.
  ipso facto.
Qed.

(* Two clear flags make both products exact, and a positive factor keeps the
 * order of [Nat0.Fast].
 *)
(* Unsigned.Model.Law.overflow.multiplication.monotonicity *)
Theorem monotonicity
  : \forall (x : T) (y : T) (z : T),
      (\pi_1 (mul.avec.overflow x y)) = 0%bit
      -> (\pi_1 (mul.avec.overflow x z)) = 0%bit
      -> Zero < x -> y < z -> x \mul y < x \mul z.
Proof.
  intros x y z fy fz hx h.
  let proof g := modus aequans (order.strict.specification &y &z), &h.
  let proof k := modus aequans (order.strict.specification Zero &x), &hx.
  leibniz conversion.zero in &k.
  lemma s
    : ((x \into \Nat0.Fast) \mul (y \into \Nat0.Fast)
      < (x \into \Nat0.Fast) \mul (z \into \Nat0.Fast))%nat0_fast.
  {
    mutatis mutandis (\Nat0.Fast -> \Nat0) in &k, &g |- *.
    match ((&x \into \Nat0.Fast) \into \Nat0) with | | p end.
    - ex (Nat0.Law.order.strict.irreflexivity 0%n0 &k) quodlibet.
    - let proof facto := Nat0.Law.multiplication.left.order.strict.monotonicity &p
        ((&y \into \Nat0.Fast) \into \Nat0)
        ((&z \into \Nat0.Fast) \into \Nat0) &g.
      ipso facto.
  }
  leibniz
    <- (overflow.multiplication.exactness &x &y &fy),
    <- (overflow.multiplication.exactness &x &z &fz)
    in &s.
  ipso (modus aequans (order.strict.specification (&x \mul &y) (&x \mul &z)), &s).
Qed.

End multiplication. (* Unsigned.Model.Law.overflow.multiplication *)

End overflow. (* Unsigned.Model.Law.overflow *)

Module incrementation. (* Unsigned.Model.Law.incrementation *)

(* Away from [Max], the value is below the greatest, so one more is below
 * the modulus and the carry is clear.
 *)
(* Unsigned.Model.Law.incrementation.exactness *)
Theorem exactness
  : \forall (x : T),
      \neg (x = Max)
        -> (((x \add One) \into \Nat0.Fast) = (x \into \Nat0.Fast) \add 1)%nat0_fast.
Proof.
  intros x h.
  match (bound.range &x) with | same | smaller end.
  - ex (&h (conversion.injectivity &same)) quodlibet.
  - lemma below
      : ((x \into \Nat0.Fast) \add (One \into \Nat0.Fast)
        < (modulus \into \Nat0.Fast))%nat0_fast.
    {
      leibniz?
        conversion.one,
        maximum.specification
        in |- *.
      mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &smaller |- *.
      leibniz
        ->
          (Nat0.Law.addition.commutativity ((&x \into \Nat0.Fast) \into \Nat0)
          1%n0),
        ->
          (Nat0.Law.addition.commutativity
            ((Max \into \Nat0.Fast) \into \Nat0)
          1%n0)
        in |- *.
      let proof facto := Nat0.Law.addition.order.strict.monotonicity 1%n0
        ((&x \into \Nat0.Fast) \into \Nat0)
        ((Max \into \Nat0.Fast) \into \Nat0) &smaller.
      ipso facto.
    }
    let proof clear := modus aequans (overflow.addition.specification &x One), &below.
    let proof e := overflow.addition.exactness &x One &clear.
    leibniz conversion.one in &e.
    ipso &e.
Qed.

(* Unsigned.Model.Law.incrementation.extensivity *)
Theorem extensivity : \forall (x : T), \neg (x = Max) -> x < x \add One.
Proof.
  intros x h.
  lemma g : ((x \into \Nat0.Fast) < (x \into \Nat0.Fast) \add 1)%nat0_fast.
  {
    unfold Nat0.Fast.LessThan in |- *.
    exists Nat.Fast.Unity.
    quod idem est.
  }
  leibniz (symm (incrementation.exactness &x &h)) in &g.
  ipso (modus aequans (order.strict.specification &x (&x \add One)), &g).
Qed.

(* [x < y] keeps [x] below [Max], so [x \add 1] is exact and at most [y]. *)
(* Unsigned.Model.Law.incrementation.specification *)
Theorem specification
  : \forall (x : T) (y : T), x < y -> x \add One <= y.
Proof.
  intros x y h.
  let proof g := modus aequans (order.strict.specification &x &y), &h.
  lemma below : \neg (x = Max).
  {
    intro e.
    leibniz &e in &g.
    let proof r := Closure.Reflexive.Law.right.absorption &g (bound.range &y).
    mutatis mutandis (\Nat0.Fast -> \Nat0) in &r.
    ex (Nat0.Law.order.strict.irreflexivity
          ((Max \into \Nat0.Fast) \into \Nat0) &r)
      quodlibet.
  }
  lemma s : ((x \into \Nat0.Fast) \add 1 <= (y \into \Nat0.Fast))%nat0_fast.
  {
    mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &g |- *.
    let proof facto := Nat0.Law.order.succession
      ((&x \into \Nat0.Fast) \into \Nat0)
      ((&y \into \Nat0.Fast) \into \Nat0) &g.
    ipso facto.
  }
  lemma raised : (((x \add One) \into \Nat0.Fast) <= (y \into \Nat0.Fast))%nat0_fast.
  {
    leibniz (incrementation.exactness &x &below) in |- *.
    ipso &s.
  }
  ipso (reflection (&x \add One) &y &raised).
Qed.

(* Unsigned.Model.Law.incrementation.sufficiency *)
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
      (Nat0.Fast.Law.order.strict.transitivity &g &l).
    ipso facto.
Qed.

End incrementation. (* Unsigned.Model.Law.incrementation *)

Module decrementation. (* Unsigned.Model.Law.decrementation *)

(* Away from [Zero], the value is at least one, so the borrow is clear and
 * one less, plus one, gives the value back.
 *)
(* Unsigned.Model.Law.decrementation.exactness *)
Theorem exactness
  : \forall (x : T),
      \neg (x = Zero)
      -> (((x \sub One) \into \Nat0.Fast) \add 1 = (x \into \Nat0.Fast))%nat0_fast.
Proof.
  intros x h.
  let proof low := preservation Zero &x (bound.lower &x).
  lemma above : (0 < (x \into \Nat0.Fast))%nat0_fast.
  {
    match &low with | same | larger end.
    - ex (&h (symm (conversion.injectivity &same))) quodlibet.
    - leibniz conversion.zero in &larger.
      ipso &larger.
  }
  lemma at_least : (1 <= (x \into \Nat0.Fast))%nat0_fast.
  {
    mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &above |- *.
    let proof facto
      := Nat0.Law.order.succession 0%n0 ((&x \into \Nat0.Fast) \into \Nat0)
        &above.
    ipso facto.
  }
  leibniz (symm conversion.one) in &at_least.
  let proof clear
    := modus aequans (overflow.subtraction.specification &x One), (reflection One &x &at_least).
  let proof e := overflow.subtraction.exactness &x One &clear.
  leibniz
    -> conversion.one,
    -> (Nat0.Fast.Law.addition.commutativity 1%nat0_fast ((&x \sub One) \into \Nat0.Fast))
    in &e.
  ipso &e.
Qed.

(* Unsigned.Model.Law.decrementation.extensivity *)
Theorem extensivity : \forall (x : T), \neg (x = Zero) -> x \sub One < x.
Proof.
  intros x h.
  lemma g
    : (((x \sub One) \into \Nat0.Fast) < ((x \sub One) \into \Nat0.Fast) \add 1)%nat0_fast.
  {
    unfold Nat0.Fast.LessThan in |- *.
    exists Nat.Fast.Unity.
    quod idem est.
  }
  leibniz (decrementation.exactness &x &h) in &g.
  ipso (modus aequans (order.strict.specification (&x \sub One) &x), &g).
Qed.

End decrementation. (* Unsigned.Model.Law.decrementation *)

Module division. (* Unsigned.Model.Law.division *)

Module dividend. (* Unsigned.Model.Law.division.dividend *)

(* Unsigned.Model.Law.division.dividend.reconstruction *)
Theorem reconstruction
  : \forall (x : T) (y : T) (q : T) (r : T),
      (x \div y) = Some q -> (x \modulo y) = Some r -> ((q \mul y) \add r) = x.
Proof.
  intros x y q r eq er.
  match (&y \into \Nat0.Fast) with | Zero | Positive d end |- e.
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
  - leibniz (symm (Nat0.Fast.Law.conversion.from.nat.fast.computation &d)) in &e.
    let proof dq := conversion.division &x &y &d &e.
    leibniz &eq in &dq.
    leibniz (Option.Law.mapping.some (\into \Nat0.Fast) &q) in &dq.
    let proof quotient := Option.Law.some.injectivity &dq.
    let proof dr := conversion.modulo &x &y &d &e.
    leibniz &er in &dr.
    leibniz (Option.Law.mapping.some (\into \Nat0.Fast) &r) in &dr.
    let proof remainder := Option.Law.some.injectivity &dr.
    lemma absorbed
      : \forall (a : \Nat0.Fast) (b : \Nat0.Fast) (m : \Nat.Fast),
          (((a \modulo m) \add b) \modulo m = (a \add b) \modulo m).
    {
      intros a b m.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
      ipso (Nat0.Law.modulo.sum.left.absorption _ _ _).
    }
    lemma whole
      : \forall (n : \Nat0.Fast) (m : \Nat.Fast),
          (((n \div m) \mul (m \into \Nat0.Fast)) \add (n \modulo m) = n).
    {
      intros n m.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
      ipso (Nat0.Law.division.dividend.reconstruction _ _).
    }
    lemma facto : (((q \mul y) \add r) \into \Nat0.Fast) = (x \into \Nat0.Fast).
    {
      euclid (((&q \mul &y) \add &r) \into \Nat0.Fast)
        =
          ((((&q \mul &y) \into \Nat0.Fast) \add (&r \into \Nat0.Fast)) \modulo
            modulus)%nat0_fast
            per conversion.addition (&q \mul &y) &r
        = (((((&q \into \Nat0.Fast) \mul (&y \into \Nat0.Fast)) \modulo modulus)
              \add (&r \into \Nat0.Fast))
            \modulo modulus)
            per conversion.multiplication &q &y
        =
          ((((&q \into \Nat0.Fast) \mul (&y \into \Nat0.Fast))
            \add (&r \into \Nat0.Fast))
            \modulo modulus)
            per &absorbed
                  ((&q \into \Nat0.Fast) \mul (&y \into \Nat0.Fast))
                  (&r \into \Nat0.Fast) modulus
        =
          (((((&x \into \Nat0.Fast) \div &d) \mul (&d \into \Nat0.Fast))
            \add ((&x \into \Nat0.Fast) \modulo &d))
            \modulo modulus)
            per &quotient, &e, &remainder
        = ((&x \into \Nat0.Fast) \modulo modulus)
            per &whole (&x \into \Nat0.Fast) &d
        = (&x \into \Nat0.Fast)
            per Modular.Law.remainder.identity (&x \into \Nat0.Fast) modulus
                  (conversion.boundedness &x).
    }
    ipso (conversion.injectivity facto).
Qed.

End dividend. (* Unsigned.Model.Law.division.dividend *)

End division. (* Unsigned.Model.Law.division *)

End Law2. (* Unsigned.Model.Law *)
Import Law2.

Module Law := Law1 <+ Law2. (* Unsigned.Model.Law *)

End Model. (* Unsigned.Model *)
