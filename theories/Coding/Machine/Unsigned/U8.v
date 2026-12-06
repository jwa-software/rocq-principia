(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Commutative.
From Principia Require Import Algebra.Group.
From Principia Require Import Algebra.Monoid.
From Principia Require Import Algebra.Ring.
From Principia Require Import Algebra.Semi.Group.
From Principia Require Import Coding.Machine.Bit.
From Principia Require Import Coding.Machine.Byte.
From Principia Require Import Coding.Machine.Modular.
From Principia Require Import Coding.Machine.Unsigned.
From Principia Require Import Core.All.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Literal.Literal.
From Principia Require Import Types.Number.Binary.Bin.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Ordered.

Import Nat.Fast.Bits.

Local Unset Elimination Schemes.

(* An unsigned integer of eight bits: a [Byte] read as a number from 0 to
 * 255 (2^8 - 1), its arithmetic wrapping modulo 256 (2^8). In this file
 * [100000000] is 2^8, written in binary digits.
 *)

Module U8. (* U8 *)

(* U8.T *)
Inductive T : Type :=
  | introduction : Byte -> T.

Abbreviation U8 := T.

(* The number of values, 256 (2^8), the arithmetic wrapping modulo it. *)
(* U8.modulus *)
(* [Nat.Fast] *)
Definition modulus := 100000000%nat_fast.

(* U8.Zero *)
(* [U8] *)
Definition Zero := U8.introduction Byte.Zero.

(* U8.One *)
(* [U8] *)
Definition One :=
  U8.introduction
    (Byte.introduction
      0 0 0 0 0 0 0 1).

(* The greatest value, 255: every bit set. *)
(* U8.Max *)
(* [U8] *)
Definition Max :=
  U8.introduction
    (Byte.introduction
      1 1 1 1 1 1 1 1).

Module shift. (* U8.shift *)

(* U8.shift.left *)
(* [U8 -> Nat0.Fast -> U8] *)
Definition left := fun (x : U8) (k : Nat0.Fast) .
  match x with
  | U8.introduction b => U8.introduction (Byte.shift.left b k)
  end.

(* U8.shift.right *)
(* [U8 -> Nat0.Fast -> U8] *)
Definition right := fun (x : U8) (k : Nat0.Fast) .
  match x with
  | U8.introduction b => U8.introduction (Byte.shift.right b k)
  end.

End shift. (* U8.shift *)

Module append. (* U8.append *)

(* [x] with [b] written after its lowest bit, the highest bit dropped. *)
(* U8.append.bit *)
(* [Bit -> U8 -> U8] *)
Definition bit := fun (b : Bit) (x : U8) .
  match x with
  | U8.introduction (Byte.introduction _ x6 x5 x4 x3 x2 x1 x0) =>
      U8.introduction (Byte.introduction x6 x5 x4 x3 x2 x1 x0 b)
  end.

End append. (* U8.append *)

Module add. (* U8.add *)

Module with'. (* U8.add.with' *)

(* The carry out and the sum of [carried + x + y], the carry rippling up from
 * the least significant place.
 *)
(* U8.add.with'.carry *)
(* [Bit -> U8 -> U8 -> Product Bit U8] *)
Definition carry := fun (carried : Bit) (x : U8) (y : U8) .
  match x with
  | U8.introduction (Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0) =>
      match y with
      | U8.introduction (Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0) =>
          let r0 := Bit.add.with'.carry carried x0 y0 in
          let r1 := Bit.add.with'.carry (pi_1 r0) x1 y1 in
          let r2 := Bit.add.with'.carry (pi_1 r1) x2 y2 in
          let r3 := Bit.add.with'.carry (pi_1 r2) x3 y3 in
          let r4 := Bit.add.with'.carry (pi_1 r3) x4 y4 in
          let r5 := Bit.add.with'.carry (pi_1 r4) x5 y5 in
          let r6 := Bit.add.with'.carry (pi_1 r5) x6 y6 in
          let r7 := Bit.add.with'.carry (pi_1 r6) x7 y7 in
          (pi_1 r7,
            U8.introduction
              (Byte.introduction
                (pi_2 r7) (pi_2 r6) (pi_2 r5) (pi_2 r4)
                (pi_2 r3) (pi_2 r2) (pi_2 r1) (pi_2 r0)))
      end
  end%prod.

End with'. (* U8.add.with' *)

End add. (* U8.add *)

(* U8.add *)
(* [U8 -> U8 -> U8] *)
Definition add := fun (x : U8) (y : U8) . (pi_2 (add.with'.carry 0 x y))%prod.

Notation "x + y" := (add x y) (only parsing)
  : principia_u8_scope.

Module sub. (* U8.sub *)

Module with'. (* U8.sub.with' *)

(* The borrow out and the difference of [x - y - borrowed], the borrow
 * rippling up as the carry does in [add.with'.carry].
 *)
(* U8.sub.with'.borrow *)
(* [Bit -> U8 -> U8 -> Product Bit U8] *)
Definition borrow := fun (borrowed : Bit) (x : U8) (y : U8) .
  match x with
  | U8.introduction (Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0) =>
      match y with
      | U8.introduction (Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0) =>
          let r0 := Bit.sub.with'.borrow borrowed x0 y0 in
          let r1 := Bit.sub.with'.borrow (pi_1 r0) x1 y1 in
          let r2 := Bit.sub.with'.borrow (pi_1 r1) x2 y2 in
          let r3 := Bit.sub.with'.borrow (pi_1 r2) x3 y3 in
          let r4 := Bit.sub.with'.borrow (pi_1 r3) x4 y4 in
          let r5 := Bit.sub.with'.borrow (pi_1 r4) x5 y5 in
          let r6 := Bit.sub.with'.borrow (pi_1 r5) x6 y6 in
          let r7 := Bit.sub.with'.borrow (pi_1 r6) x7 y7 in
          (pi_1 r7,
            U8.introduction
              (Byte.introduction
                (pi_2 r7) (pi_2 r6) (pi_2 r5) (pi_2 r4)
                (pi_2 r3) (pi_2 r2) (pi_2 r1) (pi_2 r0)))
      end
  end%prod.

End with'. (* U8.sub.with' *)

End sub. (* U8.sub *)

(* U8.sub *)
(* [U8 -> U8 -> U8] *)
Definition sub := fun (x : U8) (y : U8) . (pi_2 (sub.with'.borrow 0 x y))%prod.

Notation "x - y" := (sub x y) (only parsing)
  : principia_u8_scope.

(* The two's complement: [x] taken from [Zero], wrapping. *)
(* U8.negate *)
(* [U8 -> U8] *)
Definition negate := fun (x : U8) . sub Zero x.

Notation "- x" := (negate x)
  (at level 35, right associativity, only parsing)
  : principia_u8_scope.

(* [y]'s bits from the most significant, each step doubling the product so
 * far and adding [x] for a 1, all modulo 256.
 *)
(* U8.mul *)
(* [U8 -> U8 -> U8] *)
Definition mul := fun (x : U8) (y : U8) .
  let step := fun (p : U8) (b : Bit) .
    add (shift.left p 1%nat0_fast)
      match b with
      | 0%bit => Zero
      | 1%bit => x
      end in
  match y with
  | U8.introduction (Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0) =>
      step (step (step (step (step (step (step (step Zero y7) y6) y5) y4) y3) y2) y1) y0
  end.

Notation "x * y" := (mul x y) (only parsing)
  : principia_u8_scope.

Module convert. (* U8.convert *)

Module into. (* U8.convert.into *)

(* U8.convert.into.byte *)
(* [U8 -> Byte] *)
Definition byte := fun (x : U8) .
  match x with
  | U8.introduction b => b
  end.

Module nat0. (* U8.convert.into.nat0 *)

(* The bits read as a number in base two, the most significant first; [10]
 * is two in binary digits.
 *)
(* U8.convert.into.nat0.fast *)
(* [U8 -> Nat0.Fast] *)
Definition fast := fun (x : U8) .
  match x with
  | U8.introduction (Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0) =>
      (10 * (10 * (10 * (10 * (10 * (10 * (10 * Bit.convert.into.nat0.fast x7
        + Bit.convert.into.nat0.fast x6) + Bit.convert.into.nat0.fast x5) + Bit.convert.into.nat0.fast x4)
        + Bit.convert.into.nat0.fast x3) + Bit.convert.into.nat0.fast x2) + Bit.convert.into.nat0.fast x1)
        + Bit.convert.into.nat0.fast x0)%nat0_fast
  end.

End nat0. (* U8.convert.into.nat0 *)

Module bin. (* U8.convert.into.bin *)

(* The value as a [Bin.Signed], through [convert.into.nat0.fast]. *)
(* U8.convert.into.bin.signed *)
(* [U8 -> Bin.Signed] *)
Definition signed := fun (x : U8) . Bin.Signed.convert.from.nat0.fast (convert.into.nat0.fast x).

End bin. (* U8.convert.into.bin *)

(* [x] as a literal, in decimal. *)
(* U8.convert.into.numeral *)
(* [U8 -> Literal.Unsigned] *)
Definition numeral := fun (x : U8) .
  Literal.Unsigned.DEC (Nat0.Fast.convert.into.dec (convert.into.nat0.fast x)).

End into. (* U8.convert.into *)

Module from. (* U8.convert.from *)

(* U8.convert.from.byte *)
(* [Byte -> U8] *)
Definition byte := fun (b : Byte) . U8.introduction b.

Module nat. (* U8.convert.from.nat *)

(* [p] modulo 256, its bits appended from the most significant. *)
(* U8.convert.from.nat.fast *)
(* [Nat.Fast -> U8] *)
Fixpoint fast (p : Nat.Fast) : U8 :=
  match p with
  | Nat.Fast.Unity   => One
  | (p' :: 0)%nat_fast => append.bit 0 (fast p')
  | (p' :: 1)%nat_fast => append.bit 1 (fast p')
  end.

End nat. (* U8.convert.from.nat *)

Module nat0. (* U8.convert.from.nat0 *)

(* U8.convert.from.nat0.fast *)
(* [Nat0.Fast -> U8] *)
Definition fast := fun (n : Nat0.Fast) .
  match n with
  | Nat0.Fast.Zero       => Zero
  | Nat0.Fast.Positive p => convert.from.nat.fast p
  end.

End nat0. (* U8.convert.from.nat0 *)

Module bin. (* U8.convert.from.bin *)

(* [z] modulo 256 (2^8), a negative [z] counted down from 256. *)
(* U8.convert.from.bin.signed *)
(* [Bin.Signed -> U8] *)
Definition signed := fun (z : Bin.Signed) .
  match z with
  | Bin.Signed.Negative p => negate (convert.from.nat.fast p)
  | Bin.Signed.Zero       => Zero
  | Bin.Signed.Positive p => convert.from.nat.fast p
  end.

End bin. (* U8.convert.from.bin *)

(* A literal of 0 to 255, in decimal or hexadecimal, read in binary; any
 * larger is refused.
 *)
(* U8.convert.from.numeral *)
(* [Literal.Unsigned -> Option U8] *)
Definition numeral := fun (u : Literal.Unsigned) .
  let value :=
    match u with
    | Literal.Unsigned.DEC d     => Nat0.Fast.convert.from.dec 0%nat0_fast d
    | Literal.Unsigned.HEX h => Nat0.Fast.convert.from.hex 0%nat0_fast h
    end in
  match Nat0.Fast.compare value modulus with
  | Comparison.Less    => Some (convert.from.nat0.fast value)
  | Comparison.Equal   => None
  | Comparison.Greater => None
  end.

End from. (* U8.convert.from *)

End convert. (* U8.convert *)

(* From here to the end of the module a [U8] stands where a [Nat0.Fast] is
 * expected, read as its value; the conversion is printed.
 *)
Local Coercion convert.into.nat0.fast : T >-> Nat0.Fast.
Add Printing Coercion convert.into.nat0.fast.

Module mul. (* U8.mul *)

Module with'. (* U8.mul.with' *)

(* The flag and the wrapped product: the flag is set when the product of the
 * values is not below the modulus, as the high half of the full product is
 * then not zero.
 *)
(* U8.mul.with'.overflow *)
(* [U8 -> U8 -> Product Bit U8] *)
Definition overflow := fun (x : U8) (y : U8) .
  (match Nat0.Fast.compare (convert.into.nat0.fast x * convert.into.nat0.fast y)%nat0_fast
          (Nat0.Fast.Positive modulus) with
    | Comparison.Less    => 0%bit
    | Comparison.Equal   => 1%bit
    | Comparison.Greater => 1%bit
    end,
    mul x y)%prod.

End with'. (* U8.mul.with' *)

End mul. (* U8.mul *)

(* The quotient through [Nat0.Fast], [None] when [y] is zero. It is at most
 * [x], so it always fits.
 *)
(* U8.divide *)
(* [U8 -> U8 -> Option U8] *)
Definition divide := fun (x : U8) (y : U8) .
  match convert.into.nat0.fast y with
  | Nat0.Fast.Zero       => None
  | Nat0.Fast.Positive d => Some (convert.from.nat0.fast (x /. d)%nat0_fast)
  end.

Notation "x /. y" := (divide x y) (only parsing)
  : principia_u8_scope.

(* The remainder through [Nat0.Fast], [None] when [y] is zero. *)
(* U8.modulo *)
(* [U8 -> U8 -> Option U8] *)
Definition modulo := fun (x : U8) (y : U8) .
  match convert.into.nat0.fast y with
  | Nat0.Fast.Zero       => None
  | Nat0.Fast.Positive d => Some (convert.from.nat0.fast (x %. d)%nat0_fast)
  end.

Notation "x %. y" := (modulo x y) (only parsing)
  : principia_u8_scope.

(* U8.LessThan *)
(* [U8 -> U8 -> Prop] *)
Definition LessThan := fun (x : U8) (y : U8) .
  (convert.into.nat0.fast x < convert.into.nat0.fast y)%nat0_fast.

Notation "x < y" := (LessThan x y) (only parsing)
  : principia_u8_scope.

(* U8.LessThanOrEqualTo *)
(* [U8 -> U8 -> Prop] *)
Definition LessThanOrEqualTo := Closure.Reflexive LessThan.

Notation "x <= y" := (LessThanOrEqualTo x y) (only parsing)
  : principia_u8_scope.

Notation "x > y" := (LessThan y x) (only parsing)
  : principia_u8_scope.
Notation "x >= y" := (LessThanOrEqualTo y x) (only parsing)
  : principia_u8_scope.

Notation "'(<)'" := LessThan (only parsing)
  : principia_u8_scope.
Notation "'(<=)'" := LessThanOrEqualTo (only parsing)
  : principia_u8_scope.

(* U8.compare *)
(* [U8 -> U8 -> Comparison] *)
Definition compare := fun (x : U8) (y : U8) .
  Nat0.Fast.compare (convert.into.nat0.fast x) (convert.into.nat0.fast y).

(* [U8 -> U8 -> Bool] *)
Abbreviation equal_to := (Ordered.equal_to compare).

(* [U8 -> U8 -> Bool] *)
Abbreviation less_than_or_equal_to := (Ordered.less_than_or_equal_to compare).

(* [U8 -> U8 -> Bool] *)
Abbreviation less_than := (Ordered.less_than compare).

(* [U8 -> U8 -> Bool] *)
Abbreviation greater_than_or_equal_to := (Ordered.greater_than_or_equal_to compare).

(* [U8 -> U8 -> Bool] *)
Abbreviation greater_than := (Ordered.greater_than compare).

(* [U8 -> U8 -> U8] *)
Abbreviation min := (Ordered.min compare).

(* [U8 -> U8 -> U8] *)
Abbreviation max := (Ordered.max compare).

Local Open Scope principia_u8_scope.

Module conversion. (* U8.conversion *)

(* U8.conversion.zero *)
Theorem zero : convert.into.nat0.fast Zero = 0%nat0_fast.
Proof.
  quod idem est.
Qed.

(* U8.conversion.one *)
Theorem one : convert.into.nat0.fast One = 1%nat0_fast.
Proof.
  quod idem est.
Qed.

(* U8.conversion.boundedness *)
Theorem boundedness : forall (x : U8), (x < modulus)%nat0_fast.
Proof.
  intros x.
  match &x with | introduction xb end.
  match &xb with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  simpl convert.into.nat0.fast in |- *.
  ipso
    (Bit.conversion.binary.boundedness.propagation _ _ _
      (Bit.conversion.binary.boundedness.propagation _ _ _
        (Bit.conversion.binary.boundedness.propagation _ _ _
          (Bit.conversion.binary.boundedness.propagation _ _ _
            (Bit.conversion.binary.boundedness.propagation _ _ _
              (Bit.conversion.binary.boundedness.propagation _ _ _
                (Bit.conversion.binary.boundedness.propagation _ _ _
                  (Bit.conversion.binary.boundedness &x7)))))))).
Qed.

(* U8.conversion.injectivity *)
Theorem injectivity
  : forall {x : U8} {y : U8}, convert.into.nat0.fast x = convert.into.nat0.fast y -> x = y.
Proof.
  intros x y e.
  match &x with | introduction xb end.
  match &xb with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction yb end.
  match &yb with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  simpl convert.into.nat0.fast in &e.
  match (Bit.conversion.binary.halving.injectivity &e) with | e1 b0 end.
  match (Bit.conversion.binary.halving.injectivity &e1) with | e2 b1 end.
  match (Bit.conversion.binary.halving.injectivity &e2) with | e3 b2 end.
  match (Bit.conversion.binary.halving.injectivity &e3) with | e4 b3 end.
  match (Bit.conversion.binary.halving.injectivity &e4) with | e5 b4 end.
  match (Bit.conversion.binary.halving.injectivity &e5) with | e6 b5 end.
  match (Bit.conversion.binary.halving.injectivity &e6) with | e7 b6 end.
  leibniz
    &b0, &b1, &b2, &b3, &b4, &b5, &b6, (Bit.conversion.binary.injectivity &e7)
    in |- *.
  quod idem est.
Qed.

(* The numbers are added place by place from the most significant, each
 * place one [Bit.conversion.binary.carry.propagation] around the places
 * above it.
 *)
(* U8.conversion.carry *)
Theorem carry
  : forall (carry : Bit) (x : U8) (y : U8),
      (Bit.convert.into.nat0.fast carry + x + y
        = modulus * Bit.convert.into.nat0.fast (pi_1 (add.with'.carry carry x y))%prod
          + (pi_2 (add.with'.carry carry x y))%prod)%nat0_fast.
Proof.
  intros carry x y.
  match &x with | introduction xb end.
  match &xb with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction yb end.
  match &yb with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  simpl convert.into.nat0.fast, add.with'.carry in |- *.
  ipso
    (Bit.conversion.binary.carry.propagation _ _ _ _ _ _ _ _
      (Bit.conversion.binary.carry.propagation _ _ _ _ _ _ _ _
        (Bit.conversion.binary.carry.propagation _ _ _ _ _ _ _ _
          (Bit.conversion.binary.carry.propagation _ _ _ _ _ _ _ _
            (Bit.conversion.binary.carry.propagation _ _ _ _ _ _ _ _
              (Bit.conversion.binary.carry.propagation _ _ _ _ _ _ _ _
                (Bit.conversion.binary.carry.propagation _ _ _ _ _ _ _ _
                  (Bit.conversion.binary.carry _ &x7 &y7)))))))).
Qed.

(* U8.conversion.borrow *)
Theorem borrow
  : forall (borrow : Bit) (x : U8) (y : U8),
      (x + modulus * Bit.convert.into.nat0.fast (pi_1 (sub.with'.borrow borrow x y))%prod
        = y + Bit.convert.into.nat0.fast borrow
          + (pi_2 (sub.with'.borrow borrow x y))%prod)%nat0_fast.
Proof.
  intros borrow x y.
  match &x with | introduction xb end.
  match &xb with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction yb end.
  match &yb with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  simpl convert.into.nat0.fast, sub.with'.borrow in |- *.
  ipso
    (Bit.conversion.binary.borrow.propagation _ _ _ _ _ _ _ _
      (Bit.conversion.binary.borrow.propagation _ _ _ _ _ _ _ _
        (Bit.conversion.binary.borrow.propagation _ _ _ _ _ _ _ _
          (Bit.conversion.binary.borrow.propagation _ _ _ _ _ _ _ _
            (Bit.conversion.binary.borrow.propagation _ _ _ _ _ _ _ _
              (Bit.conversion.binary.borrow.propagation _ _ _ _ _ _ _ _
                (Bit.conversion.binary.borrow.propagation _ _ _ _ _ _ _ _
                  (Bit.conversion.binary.borrow _ &x7 &y7)))))))).
Qed.

(* U8.conversion.addition *)
Theorem addition
  : forall (x : U8) (y : U8),
      (convert.into.nat0.fast (x + y)%u8 = (x + y) %. modulus)%nat0_fast.
Proof.
  intros x y.
  lemma witness
    : (Bit.convert.into.nat0.fast (pi_1 (add.with'.carry 0 &x &y))%prod * modulus
        + convert.into.nat0.fast (&x + &y)%u8
        = convert.into.nat0.fast &x + convert.into.nat0.fast &y
      /\ convert.into.nat0.fast (&x + &y)%u8 < modulus)%nat0_fast.
  {
    divide et impera.
    - simpl add in |- *.
      leibniz
        (Nat0.Fast.multiplication.commutativity
          (Bit.convert.into.nat0.fast (pi_1 (add.with'.carry 0 &x &y))%prod)
          modulus),
        <- (conversion.carry 0 &x &y)
        in |- *.
      quod idem est.
    - ipso (conversion.boundedness (&x + &y)).
  }
  match &witness with | sum below end.
  mutatis mutandis in &sum, &below |- *.
  match (Nat0.division.uniqueness _ _ _ _ (conjoin &sum, &below)) with | _ facto end.
  ipso &facto.
Qed.

(* U8.conversion.subtraction *)
Theorem subtraction
  : forall (x : U8) (y : U8),
      ((sub x y + y) %. modulus = x)%nat0_fast.
Proof.
  intros x y.
  lemma witness
    : (Bit.convert.into.nat0.fast (pi_1 (sub.with'.borrow 0 &x &y))%prod * modulus
        + convert.into.nat0.fast &x
        = convert.into.nat0.fast (sub &x &y) + convert.into.nat0.fast &y
      /\ convert.into.nat0.fast &x < modulus)%nat0_fast.
  {
    divide et impera.
    - simpl sub in |- *.
      leibniz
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

(* U8.conversion.negation *)
Theorem negation
  : forall (x : U8),
      (((- x)%u8 + x) %. modulus = 0)%nat0_fast.
Proof.
  intros x.
  simpl negate in |- *.
  leibniz (conversion.subtraction Zero &x), conversion.zero in |- *.
  quod idem est.
Qed.

(* The bits of [x] and then [b] read from the most significant: [b] goes in
 * below and the highest bit falls out, one
 * [Bit.conversion.binary.appending.propagation] per place.
 *)
(* U8.conversion.appending *)
Theorem appending
  : forall (b : Bit) (x : U8),
      (convert.into.nat0.fast (append.bit b x)
        = (10 * x + Bit.convert.into.nat0.fast b) %. modulus)%nat0_fast.
Proof.
  intros b x.
  match &x with | introduction xb end.
  match &xb with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  lemma witness
    : (Bit.convert.into.nat0.fast &x7 * modulus
        + convert.into.nat0.fast
            (append.bit &b
              (U8.introduction (Byte.introduction &x7 &x6 &x5 &x4 &x3 &x2 &x1 &x0)))
        = 10
            * convert.into.nat0.fast
                (U8.introduction (Byte.introduction &x7 &x6 &x5 &x4 &x3 &x2 &x1 &x0))
          + Bit.convert.into.nat0.fast &b
      /\ convert.into.nat0.fast
          (append.bit &b
            (U8.introduction (Byte.introduction &x7 &x6 &x5 &x4 &x3 &x2 &x1 &x0)))
        < modulus)%nat0_fast.
  {
    divide et impera.
    - lemma top
        : (Bit.convert.into.nat0.fast &x7 = Bit.convert.into.nat0.fast &x7 * 1 + 0)%nat0_fast.
      {
        match (Nat0.Fast.addition.identity (Bit.convert.into.nat0.fast &x7 * 1)%nat0_fast)
        with | _ sum end.
        match (Nat0.Fast.multiplication.identity (Bit.convert.into.nat0.fast &x7))
        with | _ product end.
        leibniz &sum, &product in |- *.
        quod idem est.
      }
      simpl convert.into.nat0.fast, append.bit in |- *.
      ipso
        (symm
          (Bit.conversion.binary.appending.propagation _ _ _ _ &b
            (Bit.conversion.binary.appending.propagation _ _ _ _ &x0
              (Bit.conversion.binary.appending.propagation _ _ _ _ &x1
                (Bit.conversion.binary.appending.propagation _ _ _ _ &x2
                  (Bit.conversion.binary.appending.propagation _ _ _ _ &x3
                    (Bit.conversion.binary.appending.propagation _ _ _ _ &x4
                      (Bit.conversion.binary.appending.propagation _ _ _ _ &x5
                        (Bit.conversion.binary.appending.propagation _ _ _ _ &x6
                          &top))))))))).
    - ipso
        (conversion.boundedness
          (append.bit &b
            (U8.introduction (Byte.introduction &x7 &x6 &x5 &x4 &x3 &x2 &x1 &x0)))).
  }
  match &witness with | sum below end.
  mutatis mutandis in &sum, &below |- *.
  match (Nat0.division.uniqueness _ _ _ _ (conjoin &sum, &below)) with | _ facto end.
  ipso &facto.
Qed.

(* U8.conversion.reduction *)
Theorem reduction
  : forall (n : Nat0.Fast),
      convert.into.nat0.fast (convert.from.nat0.fast n) = (n %. modulus)%nat0_fast.
Proof.
  intros n.
  match &n with | Zero | Positive p end.
  - quod idem est.
  - simpl convert.from.nat0.fast in |- *.
    lemma absorption
      : forall (a : Nat0.Fast) (b : Nat0.Fast),
          (((10 * (a %. modulus)) + b) %. modulus = ((10 * a) + b) %. modulus)%nat0_fast.
    {
      intros a b.
      mutatis mutandis in |- *.
      let t := Nat0.Positive (Nat.append.bit Bool.false 1) in |- *.
      let u := Nat.Fast.convert.into.nat modulus in |- *.
      let a' := Nat0.Fast.convert.into.nat0 &a in |- *.
      let b' := Nat0.Fast.convert.into.nat0 &b in |- *.
      leibniz
        <- (Nat0.modulo.sum.left.absorption (&t * (&a' %. &u))%n0 &b' &u),
        (Nat0.modulo.product.right.absorption &t &a' &u),
        (Nat0.modulo.sum.left.absorption (&t * &a')%n0 &b' &u)
        in |- *.
      quod idem est.
    }
    match p with | Unity | AppendZero (p' by IH) | AppendOne (p' by IH) end per Nat.Fast.induction.
    + quod idem est.
    + lemma unfolding
        : convert.from.nat.fast (&p' :: 0)%nat_fast = append.bit 0 (convert.from.nat.fast &p').
      {
        quod idem est.
      }
      leibniz
        &unfolding,
        (conversion.appending 0 (convert.from.nat.fast &p')),
        &IH,
        (&absorption (Nat0.Fast.Positive &p') (Bit.convert.into.nat0.fast 0))
        in |- *.
      quod idem est.
    + lemma unfolding
        : convert.from.nat.fast (&p' :: 1)%nat_fast = append.bit 1 (convert.from.nat.fast &p').
      {
        quod idem est.
      }
      leibniz
        &unfolding,
        (conversion.appending 1 (convert.from.nat.fast &p')),
        &IH,
        (&absorption (Nat0.Fast.Positive &p') (Bit.convert.into.nat0.fast 1))
        in |- *.
      quod idem est.
Qed.

(* U8.conversion.section *)
Theorem section : forall (x : U8), convert.from.nat0.fast (convert.into.nat0.fast x) = x.
Proof.
  intros x.
  lemma facto
    : convert.into.nat0.fast (convert.from.nat0.fast (convert.into.nat0.fast &x)) = convert.into.nat0.fast &x.
  {
    leibniz (conversion.reduction (convert.into.nat0.fast &x)) in |- *.
    let proof bound := conversion.boundedness &x.
    mutatis mutandis in &bound |- *.
    ipso (Nat0.modulo.identity _ _ &bound).
  }
  ipso (conversion.injectivity &facto).
Qed.

Module shifting. (* U8.conversion.shifting *)

Module left. (* U8.conversion.shifting.left *)

(* U8.conversion.shifting.left.doubling *)
Lemma doubling
  : forall (x : U8),
      (convert.into.nat0.fast (shift.left x 1%nat0_fast) = (10 * x) %. modulus)%nat0_fast.
Proof.
  intros x.
  lemma appended : shift.left &x 1%nat0_fast = append.bit 0 &x.
  {
    match &x with | introduction xb end.
    match &xb with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
    quod idem est.
  }
  match (Nat0.Fast.addition.identity (10 * convert.into.nat0.fast &x)%nat0_fast)
  with | _ sum end.
  leibniz &appended, (conversion.appending 0 &x) in |- *.
  simpl Bit.convert.into.nat0.fast in |- *.
  leibniz &sum in |- *.
  quod idem est.
Qed.

End left. (* U8.conversion.shifting.left *)

(* U8.conversion.shifting.left *)
Theorem left
  : forall (x : U8) (k : Nat0.Fast),
      (convert.into.nat0.fast (shift.left x k) = Nat0.Fast.shift.left x k %. modulus)%nat0_fast.
Proof.
  lemma additivity
    : forall (v : Nat0.Fast) (i : Nat.Fast) (j : Nat.Fast),
        Nat0.Fast.shift.left v (Nat0.Fast.Positive (i + j)%nat_fast)
        = Nat0.Fast.shift.left
            (Nat0.Fast.shift.left v (Nat0.Fast.Positive i)) (Nat0.Fast.Positive j).
  {
    intros v i j.
    mutatis mutandis in |- *.
    ipso
      (Nat0.shifting.left.additivity
        (Nat0.Fast.convert.into.nat0 &v)
        (Nat0.Positive (Nat.Fast.convert.into.nat &i))
        (Nat0.Positive (Nat.Fast.convert.into.nat &j))).
  }
  lemma absorbed
    : forall (y : Nat0.Fast) (j : Nat0.Fast),
        (Nat0.Fast.shift.left (y %. modulus) j %. modulus
          = Nat0.Fast.shift.left y j %. modulus)%nat0_fast.
  {
    intros y j.
    mutatis mutandis in |- *.
    let u := Nat.Fast.convert.into.nat modulus in |- *.
    leibniz
      (Nat0.shifting.left.multiplication
        (Nat0.Fast.convert.into.nat0 &y %. &u)%n0 (Nat0.Fast.convert.into.nat0 &j)),
      (Nat0.modulo.product.left.absorption
        (Nat0.Fast.convert.into.nat0 &y)
        (Nat0.shift.left (Nat0.Positive Nat.One) (Nat0.Fast.convert.into.nat0 &j)) &u),
      <- (Nat0.shifting.left.multiplication
           (Nat0.Fast.convert.into.nat0 &y) (Nat0.Fast.convert.into.nat0 &j))
      in |- *.
    quod idem est.
  }
  lemma once
    : forall (b : Byte),
        (convert.into.nat0.fast (U8.introduction (Byte.shift.left.nat.fast b Nat.Fast.Unity))
          = Nat0.Fast.shift.left (U8.introduction b) 1 %. modulus)%nat0_fast.
  {
    intros b.
    lemma unfolding
      : U8.introduction (Byte.shift.left.nat.fast &b Nat.Fast.Unity)
        = shift.left (U8.introduction &b) 1%nat0_fast.
    {
      quod idem est.
    }
    lemma doubled : forall (v : Nat0.Fast), (Nat0.Fast.shift.left v 1 = 10 * v)%nat0_fast.
    {
      intros v.
      match &v with | Zero | Positive p end; quod idem est.
    }
    leibniz
      &unfolding,
      (conversion.shifting.left.doubling (U8.introduction &b)),
      (&doubled (convert.into.nat0.fast (U8.introduction &b)))
      in |- *.
    quod idem est.
  }
  lemma placed
    : forall (n : Nat.Fast) (b : Byte),
        (convert.into.nat0.fast (U8.introduction (Byte.shift.left.nat.fast b n))
          = Nat0.Fast.shift.left (U8.introduction b) (Nat0.Fast.Positive n) %. modulus)%nat0_fast.
  {
    intro n.
    match n with | Unity | AppendZero (n' by IH) | AppendOne (n' by IH) end per Nat.Fast.induction.
    - ipso &once.
    - intros b.
      lemma unfolding
        : Byte.shift.left.nat.fast &b (&n' :: 0)%nat_fast
          = Byte.shift.left.nat.fast (Byte.shift.left.nat.fast &b &n') &n'.
      {
        quod idem est.
      }
      lemma doubled
        : forall (v : Nat0.Fast),
            Nat0.Fast.shift.left v (Nat0.Fast.Positive (&n' :: 0)%nat_fast)
            = Nat0.Fast.shift.left
                (Nat0.Fast.shift.left v (Nat0.Fast.Positive &n')) (Nat0.Fast.Positive &n').
      {
        intros v.
        quod idem est.
      }
      leibniz
        &unfolding,
        (&IH (Byte.shift.left.nat.fast &b &n')),
        (&IH &b),
        (&absorbed
          (Nat0.Fast.shift.left
            (convert.into.nat0.fast (U8.introduction &b)) (Nat0.Fast.Positive &n'))
          (Nat0.Fast.Positive &n')),
        (&doubled (convert.into.nat0.fast (U8.introduction &b)))
        in |- *.
      quod idem est.
    - intros b.
      lemma unfolding
        : Byte.shift.left.nat.fast &b (&n' :: 1)%nat_fast
          = Byte.shift.left.nat.fast
              (Byte.shift.left.nat.fast (Byte.shift.left.nat.fast &b &n') &n') Nat.Fast.Unity.
      {
        quod idem est.
      }
      lemma tripled
        : forall (v : Nat0.Fast),
            Nat0.Fast.shift.left v (Nat0.Fast.Positive (&n' :: 1)%nat_fast)
            = Nat0.Fast.shift.left
                (Nat0.Fast.shift.left
                  (Nat0.Fast.shift.left v (Nat0.Fast.Positive &n')) (Nat0.Fast.Positive &n'))
                1%nat0_fast.
      {
        intros v.
        quod idem est.
      }
      leibniz
        &unfolding,
        (&once (Byte.shift.left.nat.fast (Byte.shift.left.nat.fast &b &n') &n')),
        (&IH (Byte.shift.left.nat.fast &b &n')),
        (&IH &b),
        (&absorbed
          (Nat0.Fast.shift.left
            (convert.into.nat0.fast (U8.introduction &b)) (Nat0.Fast.Positive &n'))
          (Nat0.Fast.Positive &n')),
        (&absorbed
          (Nat0.Fast.shift.left
            (Nat0.Fast.shift.left
              (convert.into.nat0.fast (U8.introduction &b)) (Nat0.Fast.Positive &n'))
            (Nat0.Fast.Positive &n'))
          1%nat0_fast),
        (&tripled (convert.into.nat0.fast (U8.introduction &b)))
        in |- *.
      quod idem est.
  }
  lemma emptied
    : forall (b : Byte),
        convert.into.nat0.fast (U8.introduction (Byte.shift.left.nat.fast b 1000%nat_fast))
        = 0%nat0_fast.
  {
    intros b.
    match &b with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
    quod idem est.
  }
  lemma vanishing : forall (j : Nat0.Fast), (Nat0.Fast.shift.left 0 j %. modulus = 0)%nat0_fast.
  {
    intros j.
    lemma zero : (Nat0.Fast.shift.left 0 &j = 0)%nat0_fast.
    {
      mutatis mutandis in |- *.
      quod idem est.
    }
    leibniz &zero in |- *.
    quod idem est.
  }
  intros x k.
  match &x with | introduction b end.
  match &k with | Zero | Positive n end.
  - lemma unchanged : shift.left (U8.introduction &b) 0%nat0_fast = U8.introduction &b.
    {
      quod idem est.
    }
    leibniz &unchanged in |- *.
    simpl Nat0.Fast.shift.left in |- *.
    let proof bound := conversion.boundedness (U8.introduction &b).
    mutatis mutandis in &bound |- *.
    ipso (symm (Nat0.modulo.identity _ _ &bound)).
  - match (Nat.Fast.compare &n 1000%nat_fast) with | | | end |- c.
    + lemma reduced
        : shift.left (U8.introduction &b) (Nat0.Fast.Positive &n)
          = U8.introduction (Byte.shift.left.nat.fast &b &n).
      {
        simpl in |- *.
        leibniz &c in |- *.
        quod idem est.
      }
      leibniz &reduced in |- *.
      ipso (&placed &n &b).
    + lemma cleared : shift.left (U8.introduction &b) (Nat0.Fast.Positive &n) = Zero.
      {
        simpl in |- *.
        leibniz &c in |- *.
        quod idem est.
      }
      match (Nat.Fast.comparison.specification &n 1000%nat_fast) with | _ equality end.
      modus aequans &equality, &c |- e.
      leibniz &cleared, conversion.zero, &e, <- (&placed 1000%nat_fast &b), (&emptied &b) in |- *.
      quod idem est.
    + lemma cleared : shift.left (U8.introduction &b) (Nat0.Fast.Positive &n) = Zero.
      {
        simpl in |- *.
        leibniz &c in |- *.
        quod idem est.
      }
      modus aequans (Ordered.comparison.strict.transposition.specification &n 1000%nat_fast), &c
        |- below.
      simpl Nat.Fast.LessThan in &below.
      match &below with | j e end.
      leibniz
        &cleared,
        conversion.zero,
        <- &e,
        (&additivity (convert.into.nat0.fast (U8.introduction &b)) 1000%nat_fast &j),
        <- (&absorbed
              (Nat0.Fast.shift.left
                (convert.into.nat0.fast (U8.introduction &b)) (Nat0.Fast.Positive 1000%nat_fast))
              (Nat0.Fast.Positive &j)),
        <- (&placed 1000%nat_fast &b),
        (&emptied &b),
        (&vanishing (Nat0.Fast.Positive &j))
        in |- *.
      quod idem est.
Qed.

Module right. (* U8.conversion.shifting.right *)

(* U8.conversion.shifting.right.halving *)
Lemma halving
  : forall (x : U8),
      convert.into.nat0.fast (shift.right x 1%nat0_fast) = Nat0.Fast.halve x.
Proof.
  intros x.
  match &x with | introduction xb end.
  match &xb with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  ipso
    (symm
      (Bit.conversion.binary.halving
        (convert.into.nat0.fast
          (shift.right
            (U8.introduction (Byte.introduction &x7 &x6 &x5 &x4 &x3 &x2 &x1 &x0))
            1%nat0_fast))
        &x0)).
Qed.

End right. (* U8.conversion.shifting.right *)

(* U8.conversion.shifting.right *)
Theorem right
  : forall (x : U8) (k : Nat0.Fast),
      convert.into.nat0.fast (shift.right x k) = Nat0.Fast.shift.right x k.
Proof.
  lemma additivity
    : forall (v : Nat0.Fast) (i : Nat.Fast) (j : Nat.Fast),
        Nat0.Fast.shift.right v (Nat0.Fast.Positive (i + j)%nat_fast)
        = Nat0.Fast.shift.right
            (Nat0.Fast.shift.right v (Nat0.Fast.Positive i)) (Nat0.Fast.Positive j).
  {
    intros v i j.
    mutatis mutandis in |- *.
    ipso
      (Nat0.shifting.right.additivity
        (Nat0.Fast.convert.into.nat0 &v)
        (Nat0.Positive (Nat.Fast.convert.into.nat &i))
        (Nat0.Positive (Nat.Fast.convert.into.nat &j))).
  }
  lemma once
    : forall (b : Byte),
        convert.into.nat0.fast (U8.introduction (Byte.shift.right.nat.fast b Nat.Fast.Unity))
        = Nat0.Fast.shift.right (U8.introduction b) 1%nat0_fast.
  {
    intros b.
    lemma unfolding
      : U8.introduction (Byte.shift.right.nat.fast &b Nat.Fast.Unity)
        = shift.right (U8.introduction &b) 1%nat0_fast.
    {
      quod idem est.
    }
    lemma halved
      : forall (v : Nat0.Fast), Nat0.Fast.shift.right v 1%nat0_fast = Nat0.Fast.halve v.
    {
      intros v.
      quod idem est.
    }
    leibniz
      &unfolding,
      (conversion.shifting.right.halving (U8.introduction &b)),
      (&halved (convert.into.nat0.fast (U8.introduction &b)))
      in |- *.
    quod idem est.
  }
  lemma placed
    : forall (n : Nat.Fast) (b : Byte),
        convert.into.nat0.fast (U8.introduction (Byte.shift.right.nat.fast b n))
        = Nat0.Fast.shift.right (U8.introduction b) (Nat0.Fast.Positive n).
  {
    intro n.
    match n with | Unity | AppendZero (n' by IH) | AppendOne (n' by IH) end per Nat.Fast.induction.
    - ipso &once.
    - intros b.
      lemma unfolding
        : Byte.shift.right.nat.fast &b (&n' :: 0)%nat_fast
          = Byte.shift.right.nat.fast (Byte.shift.right.nat.fast &b &n') &n'.
      {
        quod idem est.
      }
      lemma doubled
        : forall (v : Nat0.Fast),
            Nat0.Fast.shift.right v (Nat0.Fast.Positive (&n' :: 0)%nat_fast)
            = Nat0.Fast.shift.right
                (Nat0.Fast.shift.right v (Nat0.Fast.Positive &n')) (Nat0.Fast.Positive &n').
      {
        intros v.
        quod idem est.
      }
      leibniz
        &unfolding,
        (&IH (Byte.shift.right.nat.fast &b &n')),
        (&IH &b),
        (&doubled (convert.into.nat0.fast (U8.introduction &b)))
        in |- *.
      quod idem est.
    - intros b.
      lemma unfolding
        : Byte.shift.right.nat.fast &b (&n' :: 1)%nat_fast
          = Byte.shift.right.nat.fast
              (Byte.shift.right.nat.fast (Byte.shift.right.nat.fast &b Nat.Fast.Unity) &n') &n'.
      {
        quod idem est.
      }
      lemma tripled
        : forall (v : Nat0.Fast),
            Nat0.Fast.shift.right v (Nat0.Fast.Positive (&n' :: 1)%nat_fast)
            = Nat0.Fast.shift.right
                (Nat0.Fast.shift.right
                  (Nat0.Fast.shift.right v 1%nat0_fast) (Nat0.Fast.Positive &n'))
                (Nat0.Fast.Positive &n').
      {
        intros v.
        quod idem est.
      }
      leibniz
        &unfolding,
        (&IH (Byte.shift.right.nat.fast (Byte.shift.right.nat.fast &b Nat.Fast.Unity) &n')),
        (&IH (Byte.shift.right.nat.fast &b Nat.Fast.Unity)),
        (&once &b),
        (&tripled (convert.into.nat0.fast (U8.introduction &b)))
        in |- *.
      quod idem est.
  }
  lemma emptied
    : forall (b : Byte),
        convert.into.nat0.fast (U8.introduction (Byte.shift.right.nat.fast b 1000%nat_fast))
        = 0%nat0_fast.
  {
    intros b.
    match &b with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
    quod idem est.
  }
  lemma vanishing
    : forall (j : Nat.Fast), Nat0.Fast.shift.right 0%nat0_fast (Nat0.Fast.Positive j) = 0%nat0_fast.
  {
    intro j.
    match j with | Unity | AppendZero (j' by IH) | AppendOne (j' by IH) end per Nat.Fast.induction.
    - quod idem est.
    - lemma doubled
        : Nat0.Fast.shift.right 0%nat0_fast (Nat0.Fast.Positive (&j' :: 0)%nat_fast)
          = Nat0.Fast.shift.right
              (Nat0.Fast.shift.right 0%nat0_fast (Nat0.Fast.Positive &j')) (Nat0.Fast.Positive &j').
      {
        quod idem est.
      }
      leibniz &doubled, &IH in |- *.
      ipso &IH.
    - lemma tripled
        : Nat0.Fast.shift.right 0%nat0_fast (Nat0.Fast.Positive (&j' :: 1)%nat_fast)
          = Nat0.Fast.shift.right
              (Nat0.Fast.shift.right 0%nat0_fast (Nat0.Fast.Positive &j')) (Nat0.Fast.Positive &j').
      {
        quod idem est.
      }
      leibniz &tripled, &IH in |- *.
      ipso &IH.
  }
  intros x k.
  match &x with | introduction b end.
  match &k with | Zero | Positive n end.
  - lemma unchanged : shift.right (U8.introduction &b) 0%nat0_fast = U8.introduction &b.
    {
      quod idem est.
    }
    leibniz &unchanged in |- *.
    quod idem est.
  - match (Nat.Fast.compare &n 1000%nat_fast) with | | | end |- c.
    + lemma reduced
        : shift.right (U8.introduction &b) (Nat0.Fast.Positive &n)
          = U8.introduction (Byte.shift.right.nat.fast &b &n).
      {
        simpl in |- *.
        leibniz &c in |- *.
        quod idem est.
      }
      leibniz &reduced in |- *.
      ipso (&placed &n &b).
    + lemma cleared : shift.right (U8.introduction &b) (Nat0.Fast.Positive &n) = Zero.
      {
        simpl in |- *.
        leibniz &c in |- *.
        quod idem est.
      }
      match (Nat.Fast.comparison.specification &n 1000%nat_fast) with | _ equality end.
      modus aequans &equality, &c |- e.
      leibniz &cleared, conversion.zero, &e, <- (&placed 1000%nat_fast &b), (&emptied &b) in |- *.
      quod idem est.
    + lemma cleared : shift.right (U8.introduction &b) (Nat0.Fast.Positive &n) = Zero.
      {
        simpl in |- *.
        leibniz &c in |- *.
        quod idem est.
      }
      modus aequans (Ordered.comparison.strict.transposition.specification &n 1000%nat_fast), &c
        |- below.
      simpl Nat.Fast.LessThan in &below.
      match &below with | j e end.
      leibniz
        &cleared,
        conversion.zero,
        <- &e,
        (&additivity (convert.into.nat0.fast (U8.introduction &b)) 1000%nat_fast &j),
        <- (&placed 1000%nat_fast &b),
        (&emptied &b),
        (&vanishing &j)
        in |- *.
      quod idem est.
Qed.

End shifting. (* U8.conversion.shifting *)

Module multiplication. (* U8.conversion.multiplication *)

(* One step of [mul]: the product so far doubled, plus [x] for a 1. *)
(* U8.conversion.multiplication.step *)
Lemma step
  : forall (x : U8) (p : U8) (h : Nat0.Fast) (b : Bit),
      (convert.into.nat0.fast p = (x * h) %. modulus)%nat0_fast ->
      convert.into.nat0.fast
        (add (shift.left p 1%nat0_fast)
          match b with
          | 0%bit => Zero
          | 1%bit => x
          end)
      = ((x * (10 * h + Bit.convert.into.nat0.fast b)) %. modulus)%nat0_fast.
Proof.
  intros x p h b e.
  lemma doubled
    : ((10 * convert.into.nat0.fast &p) %. modulus
        = (10 * (convert.into.nat0.fast &x * &h)) %. modulus)%nat0_fast.
  {
    leibniz &e in |- *.
    mutatis mutandis in |- *.
    ipso (Nat0.modulo.product.right.absorption _ _ _).
  }
  lemma regrouped
    : (convert.into.nat0.fast &x * (10 * &h) = 10 * (convert.into.nat0.fast &x * &h))%nat0_fast.
  {
    leibniz
      <- (Nat0.Fast.multiplication.associativity (convert.into.nat0.fast &x) 10%nat0_fast &h),
      (Nat0.Fast.multiplication.commutativity (convert.into.nat0.fast &x) 10%nat0_fast),
      (Nat0.Fast.multiplication.associativity 10%nat0_fast (convert.into.nat0.fast &x) &h)
      in |- *.
    quod idem est.
  }
  lemma absorbed
    : forall (a : Nat0.Fast) (c : Nat0.Fast),
        (((a %. modulus) + c) %. modulus = (a + c) %. modulus)%nat0_fast.
  {
    intros a c.
    mutatis mutandis in |- *.
    ipso (Nat0.modulo.sum.left.absorption _ _ _).
  }
  match &b with | Zero | One end.
  - lemma facto
      : convert.into.nat0.fast (add (shift.left &p 1%nat0_fast) Zero)
        = ((convert.into.nat0.fast &x * (10 * &h + Bit.convert.into.nat0.fast 0))
            %. modulus)%nat0_fast.
    {
      match (Nat0.Fast.addition.identity (10 * convert.into.nat0.fast &p)%nat0_fast)
      with | _ right end.
      match (Nat0.Fast.addition.identity (10 * &h)%nat0_fast) with | _ right' end.
      leibniz
        (conversion.addition (shift.left &p 1%nat0_fast) Zero),
        (conversion.shifting.left.doubling &p),
        conversion.zero,
        (&absorbed (10 * convert.into.nat0.fast &p)%nat0_fast 0%nat0_fast),
        &right,
        &doubled
        in |- *.
      simpl Bit.convert.into.nat0.fast in |- *.
      leibniz &right', &regrouped in |- *.
      quod idem est.
    }
    ipso facto.
  - lemma facto
      : convert.into.nat0.fast (add (shift.left &p 1%nat0_fast) &x)
        = ((convert.into.nat0.fast &x * (10 * &h + Bit.convert.into.nat0.fast 1))
            %. modulus)%nat0_fast.
    {
      match (Nat0.Fast.multiplication.identity (convert.into.nat0.fast &x)) with | _ right end.
      match (Nat0.Fast.multiplication.distributivity.over.addition
              (convert.into.nat0.fast &x) (10 * &h)%nat0_fast 1%nat0_fast)
      with | spread _ end.
      leibniz
        (conversion.addition (shift.left &p 1%nat0_fast) &x),
        (conversion.shifting.left.doubling &p),
        &doubled,
        (&absorbed (10 * (convert.into.nat0.fast &x * &h))%nat0_fast (convert.into.nat0.fast &x))
        in |- *.
      simpl Bit.convert.into.nat0.fast in |- *.
      leibniz &spread, &right, &regrouped in |- *.
      quod idem est.
    }
    ipso facto.
Qed.

End multiplication. (* U8.conversion.multiplication *)

(* U8.conversion.multiplication *)
Theorem multiplication
  : forall (x : U8) (y : U8),
      (convert.into.nat0.fast (x * y)%u8 = (x * y) %. modulus)%nat0_fast.
Proof.
  intros x y.
  lemma base
    : (convert.into.nat0.fast Zero
        = (convert.into.nat0.fast &x * 0) %. modulus)%nat0_fast.
  {
    match (Nat0.Fast.multiplication.annihilation (convert.into.nat0.fast &x)) with | _ right end.
    leibniz &right, conversion.zero in |- *.
    quod idem est.
  }
  match &y with | introduction yb end.
  match &yb with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  simpl mul in |- *.
  ipso
    (conversion.multiplication.step _ _ _ _
      (conversion.multiplication.step _ _ _ _
        (conversion.multiplication.step _ _ _ _
          (conversion.multiplication.step _ _ _ _
            (conversion.multiplication.step _ _ _ _
              (conversion.multiplication.step _ _ _ _
                (conversion.multiplication.step _ _ _ _
                  (conversion.multiplication.step _ _ _ _ &base)))))))).
Qed.

(* U8.conversion.division *)
Theorem division
  : forall (x : U8) (y : U8) (d : Nat.Fast),
      convert.into.nat0.fast y = Nat0.Fast.Positive d
      -> Option.map convert.into.nat0.fast (x /. y)%u8 = Some (x /. d)%nat0_fast.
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
  lemma unchanged : (((x /. &d) %. modulus) = (x /. &d))%nat0_fast.
  {
    mutatis mutandis in &below |- *.
    ipso (Nat0.modulo.identity _ _ &below).
  }
  simpl divide in |- *.
  leibniz &e in |- *.
  simpl Option.map in |- *.
  leibniz (conversion.reduction (x /. &d)%nat0_fast), &unchanged in |- *.
  quod idem est.
Qed.

(* U8.conversion.modulo *)
Theorem modulo
  : forall (x : U8) (y : U8) (d : Nat.Fast),
      convert.into.nat0.fast y = Nat0.Fast.Positive d
      -> Option.map convert.into.nat0.fast (x %. y)%u8 = Some (x %. d)%nat0_fast.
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
  lemma unchanged : (((x %. &d) %. modulus) = (x %. &d))%nat0_fast.
  {
    mutatis mutandis in &below |- *.
    ipso (Nat0.modulo.identity _ _ &below).
  }
  simpl modulo in |- *.
  leibniz &e in |- *.
  simpl Option.map in |- *.
  leibniz (conversion.reduction (x %. &d)%nat0_fast), &unchanged in |- *.
  quod idem est.
Qed.

Module bin. (* U8.conversion.bin *)

Module signed. (* U8.conversion.bin.signed *)

(* U8.conversion.bin.signed.section *)
Theorem section : forall (x : U8), convert.from.bin.signed (convert.into.bin.signed x) = x.
Proof.
  intros x.
  lemma through
    : forall (n : Nat0.Fast), convert.from.bin.signed (Bin.Signed.convert.from.nat0.fast n) = convert.from.nat0.fast n.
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

End signed. (* U8.conversion.bin.signed *)

End bin. (* U8.conversion.bin *)

Module byte. (* U8.conversion.byte *)

(* U8.conversion.byte.retraction *)
Theorem retraction : forall (b : Byte), convert.into.byte (convert.from.byte b) = b.
Proof.
  intros b.
  quod idem est.
Qed.

(* U8.conversion.byte.section *)
Theorem section : forall (x : U8), convert.from.byte (convert.into.byte x) = x.
Proof.
  intros x.
  match &x with | introduction b end.
  quod idem est.
Qed.

End byte. (* U8.conversion.byte *)

End conversion. (* U8.conversion *)

(* [U8] as a [Modular.Width]: its values are the residues modulo 256, and
 * the laws of addition, subtraction and multiplication are read through them.
 *)
Module Residue <: Modular.Width. (* U8.Residue *)

(* U8.Residue.T *)
Definition T := T.
(* U8.Residue.Zero *)
Definition Zero := Zero.
(* U8.Residue.One *)
Definition One := One.

Module convert. (* U8.Residue.convert *)

Module into. (* U8.Residue.convert.into *)

Module nat0. (* U8.Residue.convert.into.nat0 *)

(* U8.Residue.convert.into.nat0.fast *)
Definition fast := convert.into.nat0.fast.

End nat0. (* U8.Residue.convert.into.nat0 *)

End into. (* U8.Residue.convert.into *)

End convert. (* U8.Residue.convert *)

(* U8.Residue.add *)
Definition add := add.
(* U8.Residue.sub *)
Definition sub := sub.
(* U8.Residue.negate *)
Definition negate := negate.
(* U8.Residue.mul *)
Definition mul := mul.
(* U8.Residue.modulus *)
Definition modulus := modulus.

Module conversion. (* U8.Residue.conversion *)

(* U8.Residue.conversion.zero *)
Definition zero := U8.conversion.zero.
(* U8.Residue.conversion.one *)
Definition one := U8.conversion.one.
(* U8.Residue.conversion.boundedness *)
Definition boundedness := U8.conversion.boundedness.
(* U8.Residue.conversion.injectivity *)
Definition injectivity := @U8.conversion.injectivity.
(* U8.Residue.conversion.addition *)
Definition addition := U8.conversion.addition.
(* U8.Residue.conversion.subtraction *)
Definition subtraction := U8.conversion.subtraction.
(* U8.Residue.conversion.negation *)
Definition negation := U8.conversion.negation.
(* U8.Residue.conversion.multiplication *)
Definition multiplication := U8.conversion.multiplication.

End conversion. (* U8.Residue.conversion *)

End Residue. (* U8.Residue *)

Include Modular.Laws Residue.

(* [U8] as an [Unsigned.Width]: its operations, the laws above, and its
 * modulus, 256. The facts about fixed values are closed computations,
 * checked by the kernel.
 *)
Module Width <: Unsigned.Width. (* U8.Width *)

(* U8.Width.T *)
Definition T := T.
(* U8.Width.Zero *)
Definition Zero := Zero.
(* U8.Width.One *)
Definition One := One.
(* U8.Width.Max *)
Definition Max := Max.

Module convert. (* U8.Width.convert *)

Module into. (* U8.Width.convert.into *)

Module nat0. (* U8.Width.convert.into.nat0 *)

(* U8.Width.convert.into.nat0.fast *)
Definition fast := convert.into.nat0.fast.

End nat0. (* U8.Width.convert.into.nat0 *)

End into. (* U8.Width.convert.into *)

End convert. (* U8.Width.convert *)

(* U8.Width.add *)
Definition add := add.
(* U8.Width.sub *)
Definition sub := sub.
(* U8.Width.LessThan *)
Definition LessThan := LessThan.
(* U8.Width.LessThanOrEqualTo *)
Definition LessThanOrEqualTo := LessThanOrEqualTo.

Module add. (* U8.Width.add *)

Module with'. (* U8.Width.add.with' *)

(* U8.Width.add.with'.carry *)
Definition carry := add.with'.carry.

End with'. (* U8.Width.add.with' *)

End add. (* U8.Width.add *)

Module sub. (* U8.Width.sub *)

Module with'. (* U8.Width.sub.with' *)

(* U8.Width.sub.with'.borrow *)
Definition borrow := sub.with'.borrow.

End with'. (* U8.Width.sub.with' *)

End sub. (* U8.Width.sub *)

(* U8.Width.compare *)
Definition compare := compare.
(* U8.Width.mul *)
Definition mul := mul.

Module mul. (* U8.Width.mul *)

Module with'. (* U8.Width.mul.with' *)

(* U8.Width.mul.with'.overflow *)
Definition overflow := mul.with'.overflow.

End with'. (* U8.Width.mul.with' *)

End mul. (* U8.Width.mul *)

(* U8.Width.modulus *)
Definition modulus := modulus.

Module order. (* U8.Width.order *)

Module strict. (* U8.Width.order.strict *)

(* U8.Width.order.strict.specification *)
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

End strict. (* U8.Width.order.strict *)

(* U8.Width.order.specification *)
Theorem specification : forall (x : T) (y : T), x <= y <-> x = y \/ x < y.
Proof.
  intros x y.
  divide et impera.
  - intro h.
    ipso &h.
  - intro h.
    ipso &h.
Qed.

End order. (* U8.Width.order *)

Module conversion. (* U8.Width.conversion *)

(* U8.Width.conversion.zero *)
Definition zero := U8.conversion.zero.
(* U8.Width.conversion.one *)
Definition one := U8.conversion.one.
(* U8.Width.conversion.boundedness *)
Definition boundedness := U8.conversion.boundedness.
(* U8.Width.conversion.injectivity *)
Definition injectivity := @U8.conversion.injectivity.

(* U8.Width.conversion.comparison *)
Theorem comparison
  : forall (x : T) (y : T),
      compare x y = Nat0.Fast.compare (convert.into.nat0.fast x) (convert.into.nat0.fast y).
Proof.
  intros x y.
  quod idem est.
Qed.

(* U8.Width.conversion.multiplication *)
Definition multiplication := U8.conversion.multiplication.

End conversion. (* U8.Width.conversion *)

Module flag. (* U8.Width.flag *)

Module addition. (* U8.Width.flag.addition *)

(* U8.Width.flag.addition.specification *)
Theorem specification
  : forall (x : T) (y : T),
      (convert.into.nat0.fast x + convert.into.nat0.fast y
        = Nat0.Fast.Positive modulus
          * Bit.convert.into.nat0.fast (pi_1 (add.with'.carry 0 x y))%prod
          + convert.into.nat0.fast (add x y))%nat0_fast.
Proof.
  intros x y.
  ipso (U8.conversion.carry 0 &x &y).
Qed.

End addition. (* U8.Width.flag.addition *)

Module subtraction. (* U8.Width.flag.subtraction *)

(* U8.Width.flag.subtraction.specification *)
Theorem specification
  : forall (x : T) (y : T),
      (convert.into.nat0.fast x
        + Nat0.Fast.Positive modulus
            * Bit.convert.into.nat0.fast (pi_1 (sub.with'.borrow 0 x y))%prod
        = convert.into.nat0.fast y + convert.into.nat0.fast (sub x y))%nat0_fast.
Proof.
  intros x y.
  let proof b
    : (convert.into.nat0.fast &x
        + Nat0.Fast.Positive modulus
            * Bit.convert.into.nat0.fast (pi_1 (sub.with'.borrow 0 &x &y))%prod
      = (convert.into.nat0.fast &y + 0) + convert.into.nat0.fast (sub &x &y))%nat0_fast
    := U8.conversion.borrow 0 &x &y.
  match (Nat0.Fast.addition.identity (convert.into.nat0.fast &y)) with | _ r end.
  leibniz &r in &b.
  ipso &b.
Qed.

End subtraction. (* U8.Width.flag.subtraction *)

Module multiplication. (* U8.Width.flag.multiplication *)

(* U8.Width.flag.multiplication.specification *)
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

End multiplication. (* U8.Width.flag.multiplication *)

End flag. (* U8.Width.flag *)

Module maximum. (* U8.Width.maximum *)

(* U8.Width.maximum.specification *)
Theorem specification : (convert.into.nat0.fast Max + 1 = Nat0.Fast.Positive modulus)%nat0_fast.
Proof.
  quod idem est.
Qed.

End maximum. (* U8.Width.maximum *)

End Width. (* U8.Width *)

Include Unsigned.Laws Width.

Instance U8_ordered
  : Ordered compare (<) :=
  {| Ordered.transitivity := @order.strict.transitivity
   ; Ordered.specification := comparison.specification
   ; Ordered.antisymmetry := comparison.antisymmetry |}.

End U8. (* U8 *)

Abbreviation U8 := U8.T.

Export (notations) U8.

(* A number of the type is written in decimal or hexadecimal under its
 * scope, [200%u8] or [0xFF%u8], and a closed one prints in decimal.
 *)
Number Notation U8.T U8.convert.from.numeral U8.convert.into.numeral
  : principia_u8_scope.

Bind Scope principia_u8_scope with U8.T.

(* A [U8] stands wherever a [Nat0.Fast] is expected, read as its value; the
 * conversion is printed where it happened.
 *)
Coercion U8.convert.into.nat0.fast : U8 >-> Nat0.Fast.
Add Printing Coercion U8.convert.into.nat0.fast.

Existing Instance U8.U8_ordered.

Instance U8_add_monoid
  : Monoid U8.add U8.Zero :=
  {| Monoid.semigroup :=
      {| Semi.Group.associativity := U8.addition.associativity |}
   ; Monoid.identity := U8.addition.identity |}.

Instance U8_mul_monoid
  : Monoid U8.mul U8.One :=
  {| Monoid.semigroup :=
      {| Semi.Group.associativity := U8.multiplication.associativity |}
   ; Monoid.identity := U8.multiplication.identity |}.

Instance U8_add_commutative
  : Commutative U8.add :=
  {| Commutative.commutativity := U8.addition.commutativity |}.

Instance U8_mul_commutative
  : Commutative U8.mul :=
  {| Commutative.commutativity := U8.multiplication.commutativity |}.

Instance U8_add_group
  : Group U8.add U8.Zero U8.negate :=
  {| Group.monoid := U8_add_monoid
   ; Group.inverse := U8.addition.inverse |}.

Instance U8_add_abelian_group
  : Group.Abelian U8.add U8.Zero U8.negate :=
  {| Group.Abelian.group := U8_add_group
   ; Group.Abelian.commutative := U8_add_commutative |}.

Instance U8_ring
  : Ring U8.add U8.Zero U8.negate U8.mul U8.One :=
  {| Ring.abelian_group := U8_add_abelian_group
   ; Ring.monoid := U8_mul_monoid
   ; Ring.distributivity := U8.multiplication.distributivity.over.addition |}.
