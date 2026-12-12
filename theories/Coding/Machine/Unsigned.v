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
      Nat0.Fast.Positive m
      = Nat0.Fast.shift.left 1%nat0_fast (Nat0.Fast.Positive b) ->
      (1 < Nat0.Fast.Positive m)%nat0_fast.
Proof.
  intros m b s.
  lemma unary
    : \forall (p : \Nat) (q : \Nat),
        Nat0.Positive p = Nat0.shift.left (Nat0.Positive Nat.One) (Nat0.Positive q) ->
        (Nat0.Positive Nat.One < Nat0.Positive p)%n0.
  {
    intros p q e.
    let proof e
      : Nat0.Positive &p
        = Nat0.Positive Nat.One \mul Nat0.Positive (Nat.Successor Nat.One \pow &q)
      := &e.
    leibniz
      (Nat0.Law.multiplication.left.identity
        (Nat0.Positive (Nat.Successor Nat.One \pow &q)))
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
  : Nat0.Fast.Positive modulus = Nat0.Fast.shift.left 1%nat0_fast (Nat0.Fast.Positive bits).

End modulus. (* Unsigned.Width.Law.modulus *)

Module conversion. (* Unsigned.Width.Law.conversion *)

(* Unsigned.Width.Law.conversion.boundedness *)
Parameter boundedness
  : \forall (x : Bits), (convert.into.nat0.fast x < Nat0.Fast.Positive modulus)%nat0_fast.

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
      (Nat0.Fast.sub.saturating (Nat0.Fast.Positive modulus) 1%nat0_fast)).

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
          (10 \mul W.convert.into.nat0.fast a \add Bit.convert.into.nat0.fast b)%nat0_fast)
  end.

End append. (* Unsigned.Model.append *)

Module add. (* Unsigned.Model.add *)

Module with'. (* Unsigned.Model.add.with' *)

(* The carry out and the sum of [carried \add x \add y]: the carry is set when the
 * sum of the numbers is not below the modulus.
 *)
(* Unsigned.Model.add.with'.carry *)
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
       end \product
        (Model.introduction (W.convert.from.nat0.fast sum)))
  end.

End with'. (* Unsigned.Model.add.with' *)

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

Module with'. (* Unsigned.Model.sub.with' *)

(* The borrow out and the difference of [x \sub y \sub borrowed]: the borrow is set
 * when the number of [x] is below what is taken from it, and the modulus is
 * lent to [x] before the subtraction.
 *)
(* Unsigned.Model.sub.with'.borrow *)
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

End with'. (* Unsigned.Model.sub.with' *)

End sub. (* Unsigned.Model.sub *)

(* Unsigned.Model.sub *)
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

Module convert. (* Unsigned.Model.convert *)

Module into. (* Unsigned.Model.convert.into *)

(* Unsigned.Model.convert.into.bits *)
(* [T -> W.Bits] *)
Definition bits := \fun (x : T) .
  match x with
  | Model.introduction a => a
  end.

Module nat0. (* Unsigned.Model.convert.into.nat0 *)

(* The bits read as a number in base two, the most significant first. *)
(* Unsigned.Model.convert.into.nat0.fast *)
(* [T -> \Nat0.Fast] *)
Definition fast := \fun (x : T) .
  match x with
  | Model.introduction a => W.convert.into.nat0.fast a
  end.

End nat0. (* Unsigned.Model.convert.into.nat0 *)

Module bin. (* Unsigned.Model.convert.into.bin *)

(* The value as a [Bin.Signed], through [convert.into.nat0.fast]. *)
(* Unsigned.Model.convert.into.bin.signed *)
(* [T -> Bin.Signed] *)
Definition signed := \fun (x : T) . Bin.Signed.convert.from.nat0.fast (convert.into.nat0.fast x).

End bin. (* Unsigned.Model.convert.into.bin *)

(* [x] as a literal, in decimal. *)
(* Unsigned.Model.convert.into.numeral *)
(* [T -> Literal.Unsigned] *)
Definition numeral := \fun (x : T) .
  Literal.Unsigned.DEC (Nat0.Fast.convert.into.dec (convert.into.nat0.fast x)).

End into. (* Unsigned.Model.convert.into *)

Module from. (* Unsigned.Model.convert.from *)

(* Unsigned.Model.convert.from.bits *)
(* [W.Bits -> T] *)
Definition bits := \fun (a : W.Bits) . Model.introduction a.

Module nat. (* Unsigned.Model.convert.from.nat *)

(* [p] modulo the modulus. *)
(* Unsigned.Model.convert.from.nat.fast *)
(* [\Nat.Fast -> T] *)
Definition fast := \fun (p : \Nat.Fast) .
  Model.introduction (W.convert.from.nat0.fast (Nat0.Fast.Positive p)).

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
  match (value <=> (Nat0.Fast.Positive modulus)) with
  | Comparison.Less    => Some (convert.from.nat0.fast value)
  | Comparison.Equal   => None
  | Comparison.Greater => None
  end.

End from. (* Unsigned.Model.convert.from *)

End convert. (* Unsigned.Model.convert *)

(* From here to the end of the module a [T] stands where a [Nat0.Fast] is
 * expected, read as its value; the conversion is printed.
 *)
#[local]
Coercion convert.into.nat0.fast : T >-> Nat0.Fast.
#[export]
Add Printing Coercion convert.into.nat0.fast.

Module mul. (* Unsigned.Model.mul *)

Module with'. (* Unsigned.Model.mul.with' *)

(* The flag and the wrapped product: the flag is set when the product of the
 * values is not below the modulus, as the high half of the full product is
 * then not zero.
 *)
(* Unsigned.Model.mul.with'.overflow *)
(* [T -> T -> Bit \Product T] *)
Definition overflow := \fun (x : T) (y : T) .
  (match ((convert.into.nat0.fast x \mul convert.into.nat0.fast y) <=>
          (Nat0.Fast.Positive modulus)) with
   | Comparison.Less    => 0%bit
   | Comparison.Equal   => 1%bit
   | Comparison.Greater => 1%bit
   end \product
    (x \mul y)).

End with'. (* Unsigned.Model.mul.with' *)

End mul. (* Unsigned.Model.mul *)

(* The quotient through [Nat0.Fast], [None] when [y] is zero. It is at most
 * [x], so it always fits.
 *)
(* Unsigned.Model.divide *)
(* [T -> T -> Option T] *)
Definition divide := \fun (x : T) (y : T) .
  match convert.into.nat0.fast y with
  | Nat0.Fast.Zero       => None
  | Nat0.Fast.Positive d => Some (convert.from.nat0.fast ((x : \Nat0.Fast) \div d))
  end.

#[export]
Instance T_div
  : Div T T (Option T) :=
  {| Div.div := divide |}.

(* The remainder through [Nat0.Fast], [None] when [y] is zero. *)
(* Unsigned.Model.modulo *)
(* [T -> T -> Option T] *)
Definition modulo := \fun (x : T) (y : T) .
  match convert.into.nat0.fast y with
  | Nat0.Fast.Zero       => None
  | Nat0.Fast.Positive d => Some (convert.from.nat0.fast ((x : \Nat0.Fast) \modulo d))
  end.

#[export]
Instance T_modulo
  : Modulo T T (Option T) :=
  {| Modulo.modulo := modulo |}.

(* Unsigned.Model.LessThan *)
(* [T -> T -> \Prop] *)
Definition LessThan := \fun (x : T) (y : T) .
  (convert.into.nat0.fast x < convert.into.nat0.fast y)%nat0_fast.

(* Unsigned.Model.LessThanOrEqualTo *)
(* [T -> T -> \Prop] *)
Definition LessThanOrEqualTo := Closure.Reflexive LessThan.

(* Unsigned.Model.equal_to *)
(* [T -> T -> \Bool] *)
Definition equal_to := \fun (x : T) (y : T) .
  ((convert.into.nat0.fast x) == (convert.into.nat0.fast y)).

(* Unsigned.Model.less_than *)
(* [T -> T -> \Bool] *)
Definition less_than := \fun (x : T) (y : T) .
  ((convert.into.nat0.fast x) \precedes (convert.into.nat0.fast y)).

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
Theorem boundedness : \forall (x : T), (x < modulus)%nat0_fast.
Proof.
  intros x.
  match &x with | introduction a end.
  ipso (W.Law.conversion.boundedness &a).
Qed.

(* Unsigned.Model.Law.conversion.reduction *)
Theorem reduction
  : \forall (n : \Nat0.Fast),
      convert.into.nat0.fast (convert.from.nat0.fast n) = (n \modulo modulus).
Proof.
  intros n.
  match &n with | Zero | Positive p end.
  - ipso (W.Law.conversion.reduction 0%nat0_fast).
  - ipso (W.Law.conversion.reduction (Nat0.Fast.Positive &p)).
Qed.

(* Unsigned.Model.Law.conversion.zero *)
Theorem zero : convert.into.nat0.fast Zero = 0%nat0_fast.
Proof.
  let proof read := conversion.reduction 0%nat0_fast.
  leibniz
    (Modular.Law.remainder.identity 0%nat0_fast modulus (Modular.Law.divisor.positivity modulus))
    in &read.
  ipso &read.
Qed.

(* Unsigned.Model.Law.conversion.one *)
Theorem one : convert.into.nat0.fast One = 1%nat0_fast.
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
  : \forall {x : T} {y : T}, convert.into.nat0.fast x = convert.into.nat0.fast y -> x = y.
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
      (Bit.convert.into.nat0.fast carry \add (x : \Nat0.Fast) \add (y : \Nat0.Fast)
        = (modulus : \Nat0.Fast) \mul Bit.convert.into.nat0.fast (\pi_1 (add.with'.carry carry x y))
          \add (\pi_2 (add.with'.carry carry x y) : \Nat0.Fast)).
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
    := Modular.Law.sum.wrapping (Bit.convert.into.nat0.fast &carry \add &u \add &v) modulus &below.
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

(* Unsigned.Model.Law.conversion.borrow *)
Theorem borrow
  : \forall (borrow : Bit) (x : T) (y : T),
      ((x : \Nat0.Fast) \add (modulus : \Nat0.Fast)
        \mul Bit.convert.into.nat0.fast (\pi_1 (sub.with'.borrow borrow x y))
        = (y : \Nat0.Fast) \add Bit.convert.into.nat0.fast borrow
          \add (\pi_2 (sub.with'.borrow borrow x y) : \Nat0.Fast)).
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
      (convert.into.nat0.fast (Model.introduction &b)) (Bit.convert.into.nat0.fast &borrow))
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

(* Unsigned.Model.Law.conversion.addition *)
Theorem addition
  : \forall (x : T) (y : T),
      (convert.into.nat0.fast (x \add y)
        = ((x : \Nat0.Fast) \add (y : \Nat0.Fast)) \modulo modulus)%nat0_fast.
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
      ((((x \sub y : T) : \Nat0.Fast) \add (y : \Nat0.Fast)) \modulo modulus = (x : \Nat0.Fast)).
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
        \add convert.into.nat0.fast &x
        = convert.into.nat0.fast (&x \sub &y) \add convert.into.nat0.fast &y
      \Conjunction convert.into.nat0.fast &x < modulus)%nat0_fast.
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
          (convert.into.nat0.fast &x)),
        -> (conversion.borrow 0 &x &y),
        -> (Nat0.Fast.Law.addition.commutativity
          (convert.into.nat0.fast &y) (Bit.convert.into.nat0.fast 0))
        in |- *.
      simpl.
      match (Nat0.Fast.Law.addition.identity (convert.into.nat0.fast &y)) with | left _ end.
      leibniz
        -> &left,
        -> (Nat0.Fast.Law.addition.commutativity
          (convert.into.nat0.fast &y)
          (convert.into.nat0.fast (\pi_2 (sub.with'.borrow 0 &x &y))))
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
      (((((\negate x) : T) : \Nat0.Fast) \add (x : \Nat0.Fast)) \modulo modulus = 0)%nat0_fast.
Proof.
  intros x.
  let proof facto := conversion.subtraction Zero &x.
  leibniz conversion.zero in &facto.
  ipso facto.
Qed.

(* Unsigned.Model.Law.conversion.appending *)
Theorem appending
  : \forall (b : Bit) (x : T),
      (convert.into.nat0.fast (append.bit b x)
        = (10 \mul (x : \Nat0.Fast) \add Bit.convert.into.nat0.fast b) \modulo modulus)%nat0_fast.
Proof.
  intros b x.
  match &x with | introduction a end.
  ipso
    (W.Law.conversion.reduction
      (10 \mul W.convert.into.nat0.fast &a \add Bit.convert.into.nat0.fast &b)%nat0_fast).
Qed.

(* Unsigned.Model.Law.conversion.section *)
Theorem section : \forall (x : T), convert.from.nat0.fast (convert.into.nat0.fast x) = x.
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
      (convert.into.nat0.fast (shift.left x k) = Nat0.Fast.shift.left x k \modulo modulus).
Proof.
  intros x k.
  match &x with | introduction a end.
  ipso (W.Law.conversion.shifting.left &a &k).
Qed.

(* Unsigned.Model.Law.conversion.shifting.right *)
Theorem right
  : \forall (x : T) (k : \Nat0.Fast),
      convert.into.nat0.fast (shift.right x k) = Nat0.Fast.shift.right x k.
Proof.
  intros x k.
  match &x with | introduction a end.
  ipso (W.Law.conversion.shifting.right &a &k).
Qed.

End shifting. (* Unsigned.Model.Law.conversion.shifting *)

(* Unsigned.Model.Law.conversion.multiplication *)
Theorem multiplication
  : \forall (x : T) (y : T),
      (convert.into.nat0.fast (x \mul y)
        = ((x : \Nat0.Fast) \mul (y : \Nat0.Fast)) \modulo modulus)%nat0_fast.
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
      convert.into.nat0.fast y = Nat0.Fast.Positive d
      -> convert.into.nat0.fast \map (x \div y) = Some ((x : \Nat0.Fast) \div d).
Proof.
  intros x y d e.
  lemma below : (((x : \Nat0.Fast) \div &d) < modulus)%nat0_fast.
  {
    let proof bound := conversion.boundedness &x.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in &bound |- *.
    match (Nat0.Law.division.quotient.boundedness
            (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &x))
              (Nat.Fast.convert.into.nat &d))
    with | same | smaller end.
    - leibniz &same in |- *.
      ipso &bound.
    - ipso (Nat0.Law.order.strict.transitivity &smaller &bound).
  }
  lemma facto
    : convert.into.nat0.fast \map (divide &x &y) = Some ((x : \Nat0.Fast) \div &d).
  {
    unfold divide in |- *.
    leibniz &e in |- *.
    unfold (_ \map _), Option_functor, Option.map in |- *.
    leibniz
      -> (conversion.reduction ((x : \Nat0.Fast) \div &d)),
      -> (Modular.Law.remainder.identity ((x : \Nat0.Fast) \div &d) modulus &below)
      in |- *.
    quod idem est.
  }
  ipso facto.
Qed.

(* Unsigned.Model.Law.conversion.modulo *)
Theorem modulo
  : \forall (x : T) (y : T) (d : \Nat.Fast),
      convert.into.nat0.fast y = Nat0.Fast.Positive d
      -> convert.into.nat0.fast \map (x \modulo y) = Some ((x : \Nat0.Fast) \modulo d).
Proof.
  intros x y d e.
  lemma below : (((x : \Nat0.Fast) \modulo &d) < modulus)%nat0_fast.
  {
    let proof bound := conversion.boundedness &y.
    leibniz &e in &bound.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in &bound |- *.
    match (Nat0.Law.division.specification
            (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &x))
              (Nat.Fast.convert.into.nat &d))
    with | _ smaller end.
    ipso (Nat0.Law.order.strict.transitivity &smaller &bound).
  }
  lemma facto
    : convert.into.nat0.fast \map (modulo &x &y) = Some ((x : \Nat0.Fast) \modulo &d).
  {
    unfold modulo in |- *.
    leibniz &e in |- *.
    unfold (_ \map _), Option_functor, Option.map in |- *.
    leibniz
      -> (conversion.reduction ((x : \Nat0.Fast) \modulo &d)),
      -> (Modular.Law.remainder.identity ((x : \Nat0.Fast) \modulo &d) modulus &below)
      in |- *.
    quod idem est.
  }
  ipso facto.
Qed.

Module comparison. (* Unsigned.Model.Law.conversion.comparison *)

(* Unsigned.Model.Law.conversion.comparison.equality *)
Theorem equality
  : \forall (x : T) (y : T),
      equal_to x y = ((convert.into.nat0.fast x) == (convert.into.nat0.fast y)).
Proof.
  intros x y.
  quod idem est.
Qed.

(* Unsigned.Model.Law.conversion.comparison.strict *)
Theorem strict
  : \forall (x : T) (y : T),
      less_than x y = ((convert.into.nat0.fast x) \precedes (convert.into.nat0.fast y)).
Proof.
  intros x y.
  quod idem est.
Qed.

End comparison. (* Unsigned.Model.Law.conversion.comparison *)

Module bin. (* Unsigned.Model.Law.conversion.bin *)

Module signed. (* Unsigned.Model.Law.conversion.bin.signed *)

(* Unsigned.Model.Law.conversion.bin.signed.section *)
Theorem section : \forall (x : T), convert.from.bin.signed (convert.into.bin.signed x) = x.
Proof.
  intros x.
  lemma through
    : \forall (n : \Nat0.Fast),
        convert.from.bin.signed (Bin.Signed.convert.from.nat0.fast n) = convert.from.nat0.fast n.
  {
    intros n.
    match &n with | Zero | Positive p end.
    - quod idem est.
    - quod idem est.
  }
  unfold convert.into.bin.signed in |- *.
  leibniz
    -> (&through (convert.into.nat0.fast &x)),
    -> (conversion.section &x)
    in |- *.
  quod idem est.
Qed.

End signed. (* Unsigned.Model.Law.conversion.bin.signed *)

End bin. (* Unsigned.Model.Law.conversion.bin *)

Module bits. (* Unsigned.Model.Law.conversion.bits *)

(* Unsigned.Model.Law.conversion.bits.retraction *)
Theorem retraction : \forall (a : W.Bits), convert.into.bits (convert.from.bits a) = a.
Proof.
  intros a.
  quod idem est.
Qed.

(* Unsigned.Model.Law.conversion.bits.section *)
Theorem section : \forall (x : T), convert.from.bits (convert.into.bits x) = x.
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
Definition fast := convert.into.nat0.fast.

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
  : \forall (x : T), (convert.into.nat0.fast x < Nat0.Fast.Positive modulus)%nat0_fast.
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
    Setoid.Decidable.reflection (convert.into.nat0.fast &x) (convert.into.nat0.fast &y).
  divide et impera.
  - intro c.
    ipso (conversion.injectivity (modus aequans &r, &c)).
  - intro e.
    ipso (modus aequans &r, (congru convert.into.nat0.fast, &e)).
Qed.

End equality. (* Unsigned.Model.Law.equality *)

Module order. (* Unsigned.Model.Law.order *)

Module strict. (* Unsigned.Model.Law.order.strict *)

(* Unsigned.Model.Law.order.strict.specification *)
Theorem specification
  : \forall (x : T) (y : T),
      LessThan x y
        \Biconditional Nat0.Fast.LessThan (convert.into.nat0.fast x) (convert.into.nat0.fast y).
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
  unfold (\neg _) in |- *.
  intro h.
  let proof g := modus aequans (order.strict.specification &x &x), &h.
  ex (Nat0.Fast.Law.order.strict.irreflexivity (convert.into.nat0.fast &x) &g) quodlibet.
Qed.

(* Unsigned.Model.Law.order.strict.trichotomy *)
Theorem trichotomy : \forall (x : T) (y : T), (x < y) \Disjunction (x = y) \Disjunction (y < x).
Proof.
  intros x y.
  let proof t
    := Nat0.Fast.Law.order.strict.trichotomy
      (convert.into.nat0.fast &x) (convert.into.nat0.fast &y).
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
  let proof r := Ordered.reflection (convert.into.nat0.fast &x) (convert.into.nat0.fast &y).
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
      (convert.into.nat0.fast x \add convert.into.nat0.fast y
        = Nat0.Fast.Positive modulus
          \mul Bit.convert.into.nat0.fast (\pi_1 (add.with'.carry 0 x y))
          \add convert.into.nat0.fast (x \add y))%nat0_fast.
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
      (convert.into.nat0.fast x
        \add Nat0.Fast.Positive modulus
            \mul Bit.convert.into.nat0.fast (\pi_1 (sub.with'.borrow 0 x y))
        = convert.into.nat0.fast y \add convert.into.nat0.fast (x \sub y))%nat0_fast.
Proof.
  intros x y.
  lemma difference : &x \sub &y = (\pi_2 (sub.with'.borrow 0 &x &y)).
  {
    match &x with | introduction a end.
    match &y with | introduction b end.
    quod idem est.
  }
  let proof b
    : (convert.into.nat0.fast &x
        \add Nat0.Fast.Positive modulus
            \mul Bit.convert.into.nat0.fast (\pi_1 (sub.with'.borrow 0 &x &y))
      = (convert.into.nat0.fast &y \add 0)
        \add convert.into.nat0.fast (\pi_2 (sub.with'.borrow 0 &x &y)))%nat0_fast
    := conversion.borrow 0 &x &y.
  match (Nat0.Fast.Law.addition.identity (convert.into.nat0.fast &y)) with | _ r end.
  leibniz &r in &b.
  leibniz &difference in |- *.
  ipso &b.
Qed.

End subtraction. (* Unsigned.Model.Law.flag.subtraction *)

Module multiplication. (* Unsigned.Model.Law.flag.multiplication *)

(* Unsigned.Model.Law.flag.multiplication.specification *)
Theorem specification
  : \forall (x : T) (y : T),
      mul.with'.overflow x y
      = (match ((convert.into.nat0.fast x \mul convert.into.nat0.fast y) <=>
                (Nat0.Fast.Positive modulus)) with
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
Theorem specification : (convert.into.nat0.fast Max \add 1 = Nat0.Fast.Positive modulus)%nat0_fast.
Proof.
  match (Modular.Law.predecessor.specification modulus) with | below sum end.
  let proof read
    : W.convert.into.nat0.fast
        (W.convert.from.nat0.fast
          (Nat0.Fast.sub.saturating (Nat0.Fast.Positive modulus) 1%nat0_fast))
      = (Nat0.Fast.sub.saturating (Nat0.Fast.Positive modulus) 1 \modulo modulus)%nat0_fast
    := W.Law.conversion.reduction
        (Nat0.Fast.sub.saturating (Nat0.Fast.Positive modulus) 1%nat0_fast).
  leibniz (Modular.Law.remainder.identity _ modulus &below) in &read.
  lemma value
    : convert.into.nat0.fast Max
      = Nat0.Fast.sub.saturating (Nat0.Fast.Positive modulus) 1%nat0_fast.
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
      -> Nat0.Fast.LessThanOrEqualTo (convert.into.nat0.fast x) (convert.into.nat0.fast y).
Proof.
  intros x y h.
  match (modus aequans (order.specification &x &y), &h) with | e | smaller end.
  - leibniz &e in |- *.
    ipso ((refl (convert.into.nat0.fast &y)) \disj _).
  - ipso (_ \disj (modus aequans (order.strict.specification &x &y), &smaller)).
Qed.

(* The order of the values is the order of the type. *)
(* Unsigned.Model.Law.reflection *)
Lemma reflection
  : \forall (x : T) (y : T),
      Nat0.Fast.LessThanOrEqualTo (convert.into.nat0.fast x) (convert.into.nat0.fast y)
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
  : \forall (x : T), (convert.into.nat0.fast x <= convert.into.nat0.fast Max)%nat0_fast.
Proof.
  intro x.
  lemma above : \neg (convert.into.nat0.fast Max < convert.into.nat0.fast x)%nat0_fast.
  {
    unfold (\neg _) in |- *.
    intro g.
    let proof spec := maximum.specification.
    let proof bound := conversion.boundedness &x.
    mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &g, &spec, &bound.
    let proof s
      := Nat0.Law.order.succession
        (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast Max))
        (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &x)) &g.
    leibniz &spec in &s.
    ex (Nat0.Law.order.strict.irreflexivity (Nat0.Positive (Nat.Fast.convert.into.nat modulus))
          (Closure.Reflexive.Law.left.absorption &s &bound))
      quodlibet.
  }
  let proof facto := modus aequans
    (Closure.Reflexive.Law.negation
      (convert.into.nat0.fast Max) (convert.into.nat0.fast &x)),
    &above.
  ipso facto.
Qed.

(* Unsigned.Model.Law.bound.lower *)
Theorem lower : \forall (x : T), Zero <= x.
Proof.
  intro x.
  lemma low : (convert.into.nat0.fast Zero <= convert.into.nat0.fast x)%nat0_fast.
  {
    leibniz conversion.zero in |- *.
    match (convert.into.nat0.fast &x) with | | p end.
    - ipso ((refl 0%nat0_fast) \disj _).
    - lemma facto : (0 < Nat0.Fast.Positive p)%nat0_fast.
      {
        unfold Nat0.Fast.LessThan in |- *.
        exists &p.
        quod idem est.
      }
      disj _, &facto.
  }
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
      (\pi_1 (add.with'.carry 0 x y)) = 0%bit
      \Biconditional (convert.into.nat0.fast x \add convert.into.nat0.fast y
          < Nat0.Fast.Positive modulus)%nat0_fast.
Proof.
  intros x y.
  let proof s := flag.addition.specification &x &y.
  match ((\pi_1 (add.with'.carry 0 &x &y))) with | Zero | One end |- f.
  - let proof t
      : (convert.into.nat0.fast x \add convert.into.nat0.fast y = convert.into.nat0.fast (x \add y))
      := &s.
    divide et impera.
    + intro e.
      leibniz &t in |- *.
      ipso (conversion.boundedness (&x \add &y)).
    + intro h.
      quod idem est.
  - let proof t
      : (convert.into.nat0.fast x \add convert.into.nat0.fast y
        = Nat0.Fast.Positive modulus \mul Nat0.Fast.Positive Nat.Fast.Unity
          \add convert.into.nat0.fast (x \add y))
      := &s.
    match (Nat0.Fast.Law.multiplication.identity (Nat0.Fast.Positive modulus)) with | _ r end.
    leibniz &r in &t.
    divide et impera.
    + quod est absurdum.
    + intro h.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in &t, &h.
      let proof at_least
        := Nat0.Law.addition.right.order.extensivity
          (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast (&x \add &y)))
          (Nat0.Positive (Nat.Fast.convert.into.nat modulus)).
      leibniz?
        (Nat0.Law.addition.commutativity
          (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast (&x \add &y)))
          (Nat0.Positive (Nat.Fast.convert.into.nat modulus))),
        &t
        in &at_least.
      ex (Nat0.Law.order.strict.irreflexivity (Nat0.Positive (Nat.Fast.convert.into.nat modulus))
            (Closure.Reflexive.Law.left.absorption &at_least &h))
        quodlibet.
Qed.

(* Unsigned.Model.Law.overflow.addition.exactness *)
Theorem exactness
  : \forall (x : T) (y : T),
      (\pi_1 (add.with'.carry 0 x y)) = 0%bit
      ->
        (convert.into.nat0.fast (x \add y)
          = convert.into.nat0.fast x \add convert.into.nat0.fast y).
Proof.
  intros x y f.
  let proof s := flag.addition.specification &x &y.
  leibniz &f in &s.
  let proof t
    : (convert.into.nat0.fast x \add convert.into.nat0.fast y = convert.into.nat0.fast (x \add y))
    := &s.
  ipso &t.
Qed.

(* Two clear carries make both sums exact, and [Nat0.Fast]'s addition keeps
 * the order.
 *)
(* Unsigned.Model.Law.overflow.addition.monotonicity *)
Theorem monotonicity
  : \forall (x : T) (y : T) (z : T),
      (\pi_1 (add.with'.carry 0 x y)) = 0%bit
      -> (\pi_1 (add.with'.carry 0 x z)) = 0%bit
      -> y < z -> x \add y < x \add z.
Proof.
  intros x y z fy fz h.
  let proof g := modus aequans (order.strict.specification &y &z), &h.
  lemma s
    : (convert.into.nat0.fast x \add convert.into.nat0.fast y
      < convert.into.nat0.fast x \add convert.into.nat0.fast z)%nat0_fast.
  {
    mutatis mutandis (\Nat0.Fast -> \Nat0) in &g |- *.
    let proof facto := Nat0.Law.addition.order.strict.monotonicity
      (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &x))
      (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &y))
      (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &z)) &g.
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
      (\pi_1 (sub.with'.borrow 0 x y)) = 0%bit \Biconditional y <= x.
Proof.
  intros x y.
  let proof s := flag.subtraction.specification &x &y.
  match ((\pi_1 (sub.with'.borrow 0 &x &y))) with | Zero | One end |- f.
  - let proof t
      : (convert.into.nat0.fast x \add 0
          = convert.into.nat0.fast y \add convert.into.nat0.fast (x \sub y))%nat0_fast
      := &s.
    match (Nat0.Fast.Law.addition.identity (convert.into.nat0.fast &x)) with | _ r end.
    leibniz &r in &t.
    divide et impera.
    + intro e.
      lemma g : (convert.into.nat0.fast y <= convert.into.nat0.fast x)%nat0_fast.
      {
        leibniz &t in |- *.
        mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
        leibniz
          (Nat0.Law.addition.commutativity
            (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &y))
            (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast (&x \sub &y))))
          in |- *.
        let proof facto := Nat0.Law.addition.right.order.extensivity
          (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast (&x \sub &y)))
          (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &y)).
        ipso facto.
      }
      ipso (reflection &y &x &g).
    + intro h.
      quod idem est.
  - let proof t
      : (convert.into.nat0.fast x \add Nat0.Fast.Positive modulus
          \mul Nat0.Fast.Positive Nat.Fast.Unity
        = convert.into.nat0.fast y \add convert.into.nat0.fast (x \sub y))
      := &s.
    match (Nat0.Fast.Law.multiplication.identity (Nat0.Fast.Positive modulus)) with | _ r end.
    leibniz &r in &t.
    divide et impera.
    + quod est absurdum.
    + intro h.
      let proof le := preservation &y &x &h.
      let proof lt := conversion.boundedness (&x \sub &y).
      mutatis mutandis (\Nat0.Fast -> \Nat0) in &t, &le, &lt.
      let a := Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &x) in *.
      let b := Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &y) in *.
      let c := Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast (&x \sub &y)) in *.
      let m := Nat0.Positive (Nat.Fast.convert.into.nat modulus) in *.
      lemma g : (&b \add &c < &a \add &m)%n0.
      {
        let proof first := Nat0.Law.addition.order.strict.monotonicity &b &c &m &lt.
        let proof second := Nat0.Law.addition.order.monotonicity &m &b &a &le.
        leibniz
          -> (Nat0.Law.addition.commutativity &m &b),
          -> (Nat0.Law.addition.commutativity &m &a)
          in &second.
        ipso (Closure.Reflexive.Law.right.absorption &first &second).
      }
      leibniz (symm &t) in &g.
      ex (Nat0.Law.order.strict.irreflexivity (&a \add &m) &g) quodlibet.
Qed.

(* Unsigned.Model.Law.overflow.subtraction.exactness *)
Theorem exactness
  : \forall (x : T) (y : T),
      (\pi_1 (sub.with'.borrow 0 x y)) = 0%bit
      ->
        (convert.into.nat0.fast y \add convert.into.nat0.fast (x \sub y)
          = convert.into.nat0.fast x).
Proof.
  intros x y f.
  let proof s := flag.subtraction.specification &x &y.
  leibniz &f in &s.
  let proof t
    : (convert.into.nat0.fast x \add 0
        = convert.into.nat0.fast y \add convert.into.nat0.fast (x \sub y))%nat0_fast
    := &s.
  match (Nat0.Fast.Law.addition.identity (convert.into.nat0.fast &x)) with | _ r end.
  leibniz &r in &t.
  ipso &t.
Qed.

End subtraction. (* Unsigned.Model.Law.overflow.subtraction *)

Module multiplication. (* Unsigned.Model.Law.overflow.multiplication *)

(* The flag is clear exactly when [<=>] puts the product of the
 * values below the modulus.
 *)
(* Unsigned.Model.Law.overflow.multiplication.specification *)
Theorem specification
  : \forall (x : T) (y : T),
      (\pi_1 (mul.with'.overflow x y)) = 0%bit
      \Biconditional (convert.into.nat0.fast x \mul convert.into.nat0.fast y
          < Nat0.Fast.Positive modulus)%nat0_fast.
Proof.
  intros x y.
  leibniz (flag.multiplication.specification &x &y) in |- *.
  let proof s
    := Ordered.Law.comparison.specification
      (convert.into.nat0.fast &x \mul convert.into.nat0.fast &y)
      (Nat0.Fast.Positive modulus).
  match &s with | strict _ end.
  match ((convert.into.nat0.fast &x \mul convert.into.nat0.fast &y) <=>
          (Nat0.Fast.Positive modulus))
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
      (\pi_1 (mul.with'.overflow x y)) = 0%bit
      -> (convert.into.nat0.fast (x \mul y)
          = convert.into.nat0.fast x \mul convert.into.nat0.fast y).
Proof.
  intros x y f.
  let proof h := modus aequans (overflow.multiplication.specification &x &y), &f.
  leibniz (conversion.multiplication &x &y) in |- *.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in &h |- *.
  let proof facto := Nat0.Law.modulo.identity
    (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &x)
      \mul Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &y))
    (Nat.Fast.convert.into.nat modulus) &h.
  ipso facto.
Qed.

(* Two clear flags make both products exact, and a positive factor keeps the
 * order of [Nat0.Fast].
 *)
(* Unsigned.Model.Law.overflow.multiplication.monotonicity *)
Theorem monotonicity
  : \forall (x : T) (y : T) (z : T),
      (\pi_1 (mul.with'.overflow x y)) = 0%bit
      -> (\pi_1 (mul.with'.overflow x z)) = 0%bit
      -> Zero < x -> y < z -> x \mul y < x \mul z.
Proof.
  intros x y z fy fz hx h.
  let proof g := modus aequans (order.strict.specification &y &z), &h.
  let proof k := modus aequans (order.strict.specification Zero &x), &hx.
  leibniz conversion.zero in &k.
  lemma s
    : (convert.into.nat0.fast x \mul convert.into.nat0.fast y
      < convert.into.nat0.fast x \mul convert.into.nat0.fast z)%nat0_fast.
  {
    mutatis mutandis (\Nat0.Fast -> \Nat0) in &k, &g |- *.
    match (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &x)) with | | p end.
    - ex (Nat0.Law.order.strict.irreflexivity 0%n0 &k) quodlibet.
    - let proof facto := Nat0.Law.multiplication.left.order.strict.monotonicity &p
        (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &y))
        (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &z)) &g.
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
        -> (convert.into.nat0.fast (x \add One) = convert.into.nat0.fast x \add 1)%nat0_fast.
Proof.
  intros x h.
  match (bound.range &x) with | same | smaller end.
  - ex (&h (conversion.injectivity &same)) quodlibet.
  - lemma below
      : (convert.into.nat0.fast x \add convert.into.nat0.fast One
        < Nat0.Fast.Positive modulus)%nat0_fast.
    {
      leibniz?
        conversion.one,
        maximum.specification
        in |- *.
      mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &smaller |- *.
      leibniz
        ->
          (Nat0.Law.addition.commutativity (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &x))
          (Nat0.Positive Nat.One)),
        ->
          (Nat0.Law.addition.commutativity
            (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast Max))
          (Nat0.Positive Nat.One))
        in |- *.
      let proof facto := Nat0.Law.addition.order.strict.monotonicity (Nat0.Positive Nat.One)
        (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &x))
        (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast Max)) &smaller.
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
  lemma g : (convert.into.nat0.fast x < convert.into.nat0.fast x \add 1)%nat0_fast.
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
    unfold (\neg _) in |- *.
    intro e.
    leibniz &e in &g.
    let proof r := Closure.Reflexive.Law.right.absorption &g (bound.range &y).
    mutatis mutandis (\Nat0.Fast -> \Nat0) in &r.
    ex (Nat0.Law.order.strict.irreflexivity
          (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast Max)) &r)
      quodlibet.
  }
  lemma s : (convert.into.nat0.fast x \add 1 <= convert.into.nat0.fast y)%nat0_fast.
  {
    mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &g |- *.
    let proof facto := Nat0.Law.order.succession
      (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &x))
      (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &y)) &g.
    ipso facto.
  }
  lemma raised : (convert.into.nat0.fast (x \add One) <= convert.into.nat0.fast y)%nat0_fast.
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
      -> (convert.into.nat0.fast (x \sub One) \add 1 = convert.into.nat0.fast x)%nat0_fast.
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
    mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &above |- *.
    let proof facto
      := Nat0.Law.order.succession 0%n0 (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &x))
        &above.
    ipso facto.
  }
  let proof clear
    := modus aequans (overflow.subtraction.specification &x One), (reflection One &x &at_least).
  let proof e := overflow.subtraction.exactness &x One &clear.
  leibniz
    -> conversion.one,
    -> (Nat0.Fast.Law.addition.commutativity 1%nat0_fast (convert.into.nat0.fast (&x \sub One)))
    in &e.
  ipso &e.
Qed.

(* Unsigned.Model.Law.decrementation.extensivity *)
Theorem extensivity : \forall (x : T), \neg (x = Zero) -> x \sub One < x.
Proof.
  intros x h.
  lemma g
    : (convert.into.nat0.fast (x \sub One) < convert.into.nat0.fast (x \sub One) \add 1)%nat0_fast.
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
  match (convert.into.nat0.fast &y) with | Zero | Positive d end |- e.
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
  - let proof dq := conversion.division &x &y &d &e.
    leibniz &eq in &dq.
    unfold (_ \map _), Option_functor, Option.map in &dq.
    let proof quotient := Option.Law.some.injectivity &dq.
    let proof dr := conversion.modulo &x &y &d &e.
    leibniz &er in &dr.
    unfold (_ \map _), Option_functor, Option.map in &dr.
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
          (((n \div m) \mul Nat0.Fast.Positive m) \add (n \modulo m) = n).
    {
      intros n m.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
      ipso (Nat0.Law.division.dividend.reconstruction _ _).
    }
    lemma facto : convert.into.nat0.fast ((q \mul y) \add r) = convert.into.nat0.fast x.
    {
      euclid convert.into.nat0.fast ((&q \mul &y) \add &r)
        =
          ((convert.into.nat0.fast (&q \mul &y) \add convert.into.nat0.fast &r) \modulo
            modulus)%nat0_fast
            per conversion.addition (&q \mul &y) &r
        = ((((convert.into.nat0.fast &q \mul convert.into.nat0.fast &y) \modulo modulus)
              \add convert.into.nat0.fast &r)
            \modulo modulus)
            per conversion.multiplication &q &y
        =
          (((convert.into.nat0.fast &q \mul convert.into.nat0.fast &y)
            \add convert.into.nat0.fast &r)
            \modulo modulus)
            per &absorbed
                  (convert.into.nat0.fast &q \mul convert.into.nat0.fast &y)
                  (convert.into.nat0.fast &r) modulus
        =
          (((((x : \Nat0.Fast) \div &d) \mul Nat0.Fast.Positive &d)
            \add ((x : \Nat0.Fast) \modulo &d))
            \modulo modulus)
            per &quotient, &e, &remainder
        = (convert.into.nat0.fast &x \modulo modulus)
            per &whole (convert.into.nat0.fast &x) &d
        = convert.into.nat0.fast &x
            per Modular.Law.remainder.identity (convert.into.nat0.fast &x) modulus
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
