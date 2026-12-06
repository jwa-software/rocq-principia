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
From Principia Require Import Coding.Machine.Word.W16.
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

(* An unsigned integer of sixteen bits: two [Byte]s read as a number from 0 to
 * 65535 (2^16 - 1), its arithmetic wrapping modulo 65536 (2^16). In this file
 * [10000000000000000] is 2^16, written in binary digits.
 *)

Module U16. (* U16 *)

(* U16.T *)
Inductive T : Type :=
  | introduction : Byte -> Byte -> T.

Abbreviation U16 := T.

(* The number of values, 65536 (2^16), the arithmetic wrapping modulo it. *)
(* U16.modulus *)
(* [Nat.Fast] *)
Definition modulus := 10000000000000000%nat_fast.

(* U16.Zero *)
(* [U16] *)
Definition Zero := U16.introduction Byte.Zero Byte.Zero.

(* U16.One *)
(* [U16] *)
Definition One :=
  U16.introduction
    Byte.Zero
    (Byte.introduction
      0 0 0 0 0 0 0 1).

(* The greatest value, 65535: every bit set. *)
(* U16.Max *)
(* [U16] *)
Definition Max :=
  U16.introduction
    (Byte.introduction
      1 1 1 1 1 1 1 1)
    (Byte.introduction
      1 1 1 1 1 1 1 1).

Module shift. (* U16.shift *)

Module left. (* U16.shift.left *)

Module nat. (* U16.shift.left.nat *)

(* [k] places toward the most significant end, a 0 coming in at the other,
 * read off the bits of [k]: [k :: 0] shifts by [k] twice, [k :: 1] twice and
 * then one place.
 *)
(* U16.shift.left.nat.fast *)
(* [U16 -> Nat.Fast -> U16] *)
Fixpoint fast (x : U16) (k : Nat.Fast) : U16 :=
  let place := fun (y : U16) .
    match y with
    | U16.introduction (Byte.introduction _ y14 y13 y12 y11 y10 y9 y8)
        (Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0) =>
        U16.introduction (Byte.introduction y14 y13 y12 y11 y10 y9 y8 y7)
          (Byte.introduction y6 y5 y4 y3 y2 y1 y0 0)
    end in
  match k with
  | Nat.Fast.Unity     => place x
  | (k' :: 0)%nat_fast => fast (fast x k') k'
  | (k' :: 1)%nat_fast => place (fast (fast x k') k')
  end.

End nat. (* U16.shift.left.nat *)

End left. (* U16.shift.left *)

(* From sixteen places on, [10000] in binary digits, every bit has left, so
 * the result is [Zero] without a step.
 *)
(* U16.shift.left *)
(* [U16 -> Nat0.Fast -> U16] *)
Definition left := fun (x : U16) (k : Nat0.Fast) .
  match k with
  | Nat0.Fast.Zero       => x
  | Nat0.Fast.Positive n =>
      match Nat.Fast.compare n 10000%nat_fast with
      | Comparison.Less => left.nat.fast x n
      | _               => Zero
      end
  end.

Module right. (* U16.shift.right *)

Module nat. (* U16.shift.right.nat *)

(* [k] places toward the least significant end, a 0 coming in at the other,
 * read off the bits of [k]; [k :: 1] takes its one place first.
 *)
(* U16.shift.right.nat.fast *)
(* [U16 -> Nat.Fast -> U16] *)
Fixpoint fast (x : U16) (k : Nat.Fast) : U16 :=
  let place := fun (y : U16) .
    match y with
    | U16.introduction (Byte.introduction y15 y14 y13 y12 y11 y10 y9 y8)
        (Byte.introduction y7 y6 y5 y4 y3 y2 y1 _) =>
        U16.introduction (Byte.introduction 0 y15 y14 y13 y12 y11 y10 y9)
          (Byte.introduction y8 y7 y6 y5 y4 y3 y2 y1)
    end in
  match k with
  | Nat.Fast.Unity     => place x
  | (k' :: 0)%nat_fast => fast (fast x k') k'
  | (k' :: 1)%nat_fast => fast (fast (place x) k') k'
  end.

End nat. (* U16.shift.right.nat *)

End right. (* U16.shift.right *)

(* As [shift.left], [Zero] from sixteen places on. *)
(* U16.shift.right *)
(* [U16 -> Nat0.Fast -> U16] *)
Definition right := fun (x : U16) (k : Nat0.Fast) .
  match k with
  | Nat0.Fast.Zero       => x
  | Nat0.Fast.Positive n =>
      match Nat.Fast.compare n 10000%nat_fast with
      | Comparison.Less => right.nat.fast x n
      | _               => Zero
      end
  end.

End shift. (* U16.shift *)

Module append. (* U16.append *)

(* [x] with [b] written after its lowest bit, the highest bit dropped. *)
(* U16.append.bit *)
(* [Bit -> U16 -> U16] *)
Definition bit := fun (b : Bit) (x : U16) .
  match x with
  | U16.introduction (Byte.introduction _ x14 x13 x12 x11 x10 x9 x8)
      (Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0) =>
      U16.introduction (Byte.introduction x14 x13 x12 x11 x10 x9 x8 x7)
        (Byte.introduction x6 x5 x4 x3 x2 x1 x0 b)
  end.

End append. (* U16.append *)

Module add. (* U16.add *)

Module with'. (* U16.add.with' *)

(* The carry out and the sum of [carried + x + y], the carry rippling up from
 * the least significant place.
 *)
(* U16.add.with'.carry *)
(* [Bit -> U16 -> U16 -> Product Bit U16] *)
Definition carry := fun (carried : Bit) (x : U16) (y : U16) .
  match x with
  | U16.introduction (Byte.introduction x15 x14 x13 x12 x11 x10 x9 x8)
      (Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0) =>
      match y with
      | U16.introduction (Byte.introduction y15 y14 y13 y12 y11 y10 y9 y8)
          (Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0) =>
          let r0 := Bit.add.with'.carry carried x0 y0 in
          let r1 := Bit.add.with'.carry (pi_1 r0) x1 y1 in
          let r2 := Bit.add.with'.carry (pi_1 r1) x2 y2 in
          let r3 := Bit.add.with'.carry (pi_1 r2) x3 y3 in
          let r4 := Bit.add.with'.carry (pi_1 r3) x4 y4 in
          let r5 := Bit.add.with'.carry (pi_1 r4) x5 y5 in
          let r6 := Bit.add.with'.carry (pi_1 r5) x6 y6 in
          let r7 := Bit.add.with'.carry (pi_1 r6) x7 y7 in
          let r8 := Bit.add.with'.carry (pi_1 r7) x8 y8 in
          let r9 := Bit.add.with'.carry (pi_1 r8) x9 y9 in
          let r10 := Bit.add.with'.carry (pi_1 r9) x10 y10 in
          let r11 := Bit.add.with'.carry (pi_1 r10) x11 y11 in
          let r12 := Bit.add.with'.carry (pi_1 r11) x12 y12 in
          let r13 := Bit.add.with'.carry (pi_1 r12) x13 y13 in
          let r14 := Bit.add.with'.carry (pi_1 r13) x14 y14 in
          let r15 := Bit.add.with'.carry (pi_1 r14) x15 y15 in
          (pi_1 r15,
            U16.introduction
              (Byte.introduction
                (pi_2 r15) (pi_2 r14) (pi_2 r13) (pi_2 r12)
                (pi_2 r11) (pi_2 r10) (pi_2 r9) (pi_2 r8))
              (Byte.introduction
                (pi_2 r7) (pi_2 r6) (pi_2 r5) (pi_2 r4)
                (pi_2 r3) (pi_2 r2) (pi_2 r1) (pi_2 r0)))
      end
  end%prod.

End with'. (* U16.add.with' *)

End add. (* U16.add *)

(* U16.add *)
(* [U16 -> U16 -> U16] *)
Definition add := fun (x : U16) (y : U16) . (pi_2 (add.with'.carry 0 x y))%prod.

Notation "x + y" := (add x y) (only parsing)
  : principia_u16_scope.

Module sub. (* U16.sub *)

Module with'. (* U16.sub.with' *)

(* The borrow out and the difference of [x - y - borrowed], the borrow
 * rippling up as the carry does in [add.with'.carry].
 *)
(* U16.sub.with'.borrow *)
(* [Bit -> U16 -> U16 -> Product Bit U16] *)
Definition borrow := fun (borrowed : Bit) (x : U16) (y : U16) .
  match x with
  | U16.introduction (Byte.introduction x15 x14 x13 x12 x11 x10 x9 x8)
      (Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0) =>
      match y with
      | U16.introduction (Byte.introduction y15 y14 y13 y12 y11 y10 y9 y8)
          (Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0) =>
          let r0 := Bit.sub.with'.borrow borrowed x0 y0 in
          let r1 := Bit.sub.with'.borrow (pi_1 r0) x1 y1 in
          let r2 := Bit.sub.with'.borrow (pi_1 r1) x2 y2 in
          let r3 := Bit.sub.with'.borrow (pi_1 r2) x3 y3 in
          let r4 := Bit.sub.with'.borrow (pi_1 r3) x4 y4 in
          let r5 := Bit.sub.with'.borrow (pi_1 r4) x5 y5 in
          let r6 := Bit.sub.with'.borrow (pi_1 r5) x6 y6 in
          let r7 := Bit.sub.with'.borrow (pi_1 r6) x7 y7 in
          let r8 := Bit.sub.with'.borrow (pi_1 r7) x8 y8 in
          let r9 := Bit.sub.with'.borrow (pi_1 r8) x9 y9 in
          let r10 := Bit.sub.with'.borrow (pi_1 r9) x10 y10 in
          let r11 := Bit.sub.with'.borrow (pi_1 r10) x11 y11 in
          let r12 := Bit.sub.with'.borrow (pi_1 r11) x12 y12 in
          let r13 := Bit.sub.with'.borrow (pi_1 r12) x13 y13 in
          let r14 := Bit.sub.with'.borrow (pi_1 r13) x14 y14 in
          let r15 := Bit.sub.with'.borrow (pi_1 r14) x15 y15 in
          (pi_1 r15,
            U16.introduction
              (Byte.introduction
                (pi_2 r15) (pi_2 r14) (pi_2 r13) (pi_2 r12)
                (pi_2 r11) (pi_2 r10) (pi_2 r9) (pi_2 r8))
              (Byte.introduction
                (pi_2 r7) (pi_2 r6) (pi_2 r5) (pi_2 r4)
                (pi_2 r3) (pi_2 r2) (pi_2 r1) (pi_2 r0)))
      end
  end%prod.

End with'. (* U16.sub.with' *)

End sub. (* U16.sub *)

(* U16.sub *)
(* [U16 -> U16 -> U16] *)
Definition sub := fun (x : U16) (y : U16) . (pi_2 (sub.with'.borrow 0 x y))%prod.

Notation "x - y" := (sub x y) (only parsing)
  : principia_u16_scope.

(* The two's complement: [x] taken from [Zero], wrapping. *)
(* U16.negate *)
(* [U16 -> U16] *)
Definition negate := fun (x : U16) . sub Zero x.

Notation "- x" := (negate x)
  (at level 35, right associativity, only parsing)
  : principia_u16_scope.

(* [y]'s bits from the most significant, each step doubling the product so
 * far and adding [x] for a 1, all modulo 65536.
 *)
(* U16.mul *)
(* [U16 -> U16 -> U16] *)
Definition mul := fun (x : U16) (y : U16) .
  let step := fun (p : U16) (b : Bit) .
    add (shift.left p 1%nat0_fast)
      match b with
      | 0%bit => Zero
      | 1%bit => x
      end in
  match y with
  | U16.introduction (Byte.introduction y15 y14 y13 y12 y11 y10 y9 y8)
      (Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0) =>
      step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step
        Zero y15) y14) y13) y12) y11) y10) y9) y8) y7) y6) y5) y4) y3) y2) y1) y0
  end.

Notation "x * y" := (mul x y) (only parsing)
  : principia_u16_scope.

Module convert. (* U16.convert *)

Module into. (* U16.convert.into *)

Module word. (* U16.convert.into.word *)

(* The bits of [x] as a [Word.W16], the same two bytes. *)
(* U16.convert.into.word.w16 *)
(* [U16 -> Word.W16] *)
Definition w16 := fun (x : U16) .
  match x with
  | U16.introduction b1 b0 => Word.W16.introduction b1 b0
  end.

End word. (* U16.convert.into.word *)

Module nat0. (* U16.convert.into.nat0 *)

(* The bits read as a number in base two, the most significant first; [10]
 * is two in binary digits.
 *)
(* U16.convert.into.nat0.fast *)
(* [U16 -> Nat0.Fast] *)
Definition fast := fun (x : U16) .
  match x with
  | U16.introduction (Byte.introduction x15 x14 x13 x12 x11 x10 x9 x8)
      (Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0) =>
      (10 * (10 * (10 * (10 * (10 * (10 * (10 * (10 * (10 * (10 * (10 * (10 * (10 * (10 * (
        10 * Bit.convert.into.nat0.fast x15 + Bit.convert.into.nat0.fast x14) + Bit.convert.into.nat0.fast x13)
        + Bit.convert.into.nat0.fast x12) + Bit.convert.into.nat0.fast x11) + Bit.convert.into.nat0.fast x10)
        + Bit.convert.into.nat0.fast x9) + Bit.convert.into.nat0.fast x8) + Bit.convert.into.nat0.fast x7)
        + Bit.convert.into.nat0.fast x6) + Bit.convert.into.nat0.fast x5) + Bit.convert.into.nat0.fast x4)
        + Bit.convert.into.nat0.fast x3) + Bit.convert.into.nat0.fast x2) + Bit.convert.into.nat0.fast x1)
        + Bit.convert.into.nat0.fast x0)%nat0_fast
  end.

End nat0. (* U16.convert.into.nat0 *)

Module bin. (* U16.convert.into.bin *)

(* The value as a [Bin.Signed], through [convert.into.nat0.fast]. *)
(* U16.convert.into.bin.signed *)
(* [U16 -> Bin.Signed] *)
Definition signed := fun (x : U16) . Bin.Signed.convert.from.nat0.fast (convert.into.nat0.fast x).

End bin. (* U16.convert.into.bin *)

(* [x] as a literal, in decimal. *)
(* U16.convert.into.numeral *)
(* [U16 -> Literal.Unsigned] *)
Definition numeral := fun (x : U16) .
  Literal.Unsigned.DEC (Nat0.Fast.convert.into.dec (convert.into.nat0.fast x)).

End into. (* U16.convert.into *)

Module from. (* U16.convert.from *)

Module word. (* U16.convert.from.word *)

(* The bits of [w] read as a number. *)
(* U16.convert.from.word.w16 *)
(* [Word.W16 -> U16] *)
Definition w16 := fun (w : Word.W16) .
  U16.introduction (Word.W16.byte.one w) (Word.W16.byte.zero w).

End word. (* U16.convert.from.word *)

Module nat. (* U16.convert.from.nat *)

(* [p] modulo 65536, its bits appended from the most significant. *)
(* U16.convert.from.nat.fast *)
(* [Nat.Fast -> U16] *)
Fixpoint fast (p : Nat.Fast) : U16 :=
  match p with
  | Nat.Fast.Unity   => One
  | (p' :: 0)%nat_fast => append.bit 0 (fast p')
  | (p' :: 1)%nat_fast => append.bit 1 (fast p')
  end.

End nat. (* U16.convert.from.nat *)

Module nat0. (* U16.convert.from.nat0 *)

(* U16.convert.from.nat0.fast *)
(* [Nat0.Fast -> U16] *)
Definition fast := fun (n : Nat0.Fast) .
  match n with
  | Nat0.Fast.Zero       => Zero
  | Nat0.Fast.Positive p => convert.from.nat.fast p
  end.

End nat0. (* U16.convert.from.nat0 *)

Module bin. (* U16.convert.from.bin *)

(* [z] modulo 65536 (2^16), a negative [z] counted down from 65536. *)
(* U16.convert.from.bin.signed *)
(* [Bin.Signed -> U16] *)
Definition signed := fun (z : Bin.Signed) .
  match z with
  | Bin.Signed.Negative p => negate (convert.from.nat.fast p)
  | Bin.Signed.Zero       => Zero
  | Bin.Signed.Positive p => convert.from.nat.fast p
  end.

End bin. (* U16.convert.from.bin *)

(* A literal of 0 to 65535, in decimal or hexadecimal, read in binary; any
 * larger is refused.
 *)
(* U16.convert.from.numeral *)
(* [Literal.Unsigned -> Option U16] *)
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

End from. (* U16.convert.from *)

End convert. (* U16.convert *)

(* From here to the end of the module a [U16] stands where a [Nat0.Fast] is
 * expected, read as its value; the conversion is printed.
 *)
Local Coercion convert.into.nat0.fast : T >-> Nat0.Fast.
Add Printing Coercion convert.into.nat0.fast.

Module mul. (* U16.mul *)

Module with'. (* U16.mul.with' *)

(* The flag and the wrapped product: the flag is set when the product of the
 * values is not below the modulus, as the high half of the full product is
 * then not zero.
 *)
(* U16.mul.with'.overflow *)
(* [U16 -> U16 -> Product Bit U16] *)
Definition overflow := fun (x : U16) (y : U16) .
  (match Nat0.Fast.compare (convert.into.nat0.fast x * convert.into.nat0.fast y)%nat0_fast
          (Nat0.Fast.Positive modulus) with
    | Comparison.Less    => 0%bit
    | Comparison.Equal   => 1%bit
    | Comparison.Greater => 1%bit
    end,
    mul x y)%prod.

End with'. (* U16.mul.with' *)

End mul. (* U16.mul *)

(* The quotient through [Nat0.Fast], [None] when [y] is zero. It is at most
 * [x], so it always fits.
 *)
(* U16.divide *)
(* [U16 -> U16 -> Option U16] *)
Definition divide := fun (x : U16) (y : U16) .
  match convert.into.nat0.fast y with
  | Nat0.Fast.Zero       => None
  | Nat0.Fast.Positive d => Some (convert.from.nat0.fast (x /. d)%nat0_fast)
  end.

Notation "x /. y" := (divide x y) (only parsing)
  : principia_u16_scope.

(* The remainder through [Nat0.Fast], [None] when [y] is zero. *)
(* U16.modulo *)
(* [U16 -> U16 -> Option U16] *)
Definition modulo := fun (x : U16) (y : U16) .
  match convert.into.nat0.fast y with
  | Nat0.Fast.Zero       => None
  | Nat0.Fast.Positive d => Some (convert.from.nat0.fast (x %. d)%nat0_fast)
  end.

Notation "x %. y" := (modulo x y) (only parsing)
  : principia_u16_scope.

(* U16.LessThan *)
(* [U16 -> U16 -> Prop] *)
Definition LessThan := fun (x : U16) (y : U16) .
  (convert.into.nat0.fast x < convert.into.nat0.fast y)%nat0_fast.

Notation "x < y" := (LessThan x y) (only parsing)
  : principia_u16_scope.

(* U16.LessThanOrEqualTo *)
(* [U16 -> U16 -> Prop] *)
Definition LessThanOrEqualTo := Closure.Reflexive LessThan.

Notation "x <= y" := (LessThanOrEqualTo x y) (only parsing)
  : principia_u16_scope.

Notation "x > y" := (LessThan y x) (only parsing)
  : principia_u16_scope.
Notation "x >= y" := (LessThanOrEqualTo y x) (only parsing)
  : principia_u16_scope.

Notation "'(<)'" := LessThan (only parsing)
  : principia_u16_scope.
Notation "'(<=)'" := LessThanOrEqualTo (only parsing)
  : principia_u16_scope.

(* U16.compare *)
(* [U16 -> U16 -> Comparison] *)
Definition compare := fun (x : U16) (y : U16) .
  Nat0.Fast.compare (convert.into.nat0.fast x) (convert.into.nat0.fast y).

(* [U16 -> U16 -> Bool] *)
Abbreviation equal_to := (Ordered.equal_to compare).

(* [U16 -> U16 -> Bool] *)
Abbreviation less_than_or_equal_to := (Ordered.less_than_or_equal_to compare).

(* [U16 -> U16 -> Bool] *)
Abbreviation less_than := (Ordered.less_than compare).

(* [U16 -> U16 -> Bool] *)
Abbreviation greater_than_or_equal_to := (Ordered.greater_than_or_equal_to compare).

(* [U16 -> U16 -> Bool] *)
Abbreviation greater_than := (Ordered.greater_than compare).

(* [U16 -> U16 -> U16] *)
Abbreviation min := (Ordered.min compare).

(* [U16 -> U16 -> U16] *)
Abbreviation max := (Ordered.max compare).

Local Open Scope principia_u16_scope.

Module conversion. (* U16.conversion *)

(* U16.conversion.zero *)
Theorem zero : convert.into.nat0.fast Zero = 0%nat0_fast.
Proof.
  quod idem est.
Qed.

(* U16.conversion.one *)
Theorem one : convert.into.nat0.fast One = 1%nat0_fast.
Proof.
  quod idem est.
Qed.

(* U16.conversion.boundedness *)
Theorem boundedness : forall (x : U16), (x < modulus)%nat0_fast.
Proof.
  intros x.
  match &x with | introduction xb1 xb0 end.
  match &xb1 with | introduction x15 x14 x13 x12 x11 x10 x9 x8 end.
  match &xb0 with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  simpl convert.into.nat0.fast in |- *.
  ipso
    (Bit.conversion.binary.boundedness.propagation _ _ _
    (Bit.conversion.binary.boundedness.propagation _ _ _
    (Bit.conversion.binary.boundedness.propagation _ _ _
    (Bit.conversion.binary.boundedness.propagation _ _ _
    (Bit.conversion.binary.boundedness.propagation _ _ _
    (Bit.conversion.binary.boundedness.propagation _ _ _
    (Bit.conversion.binary.boundedness.propagation _ _ _
    (Bit.conversion.binary.boundedness.propagation _ _ _
    (Bit.conversion.binary.boundedness.propagation _ _ _
    (Bit.conversion.binary.boundedness.propagation _ _ _
    (Bit.conversion.binary.boundedness.propagation _ _ _
    (Bit.conversion.binary.boundedness.propagation _ _ _
    (Bit.conversion.binary.boundedness.propagation _ _ _
    (Bit.conversion.binary.boundedness.propagation _ _ _
    (Bit.conversion.binary.boundedness.propagation _ _ _
    (Bit.conversion.binary.boundedness &x15)))))))))))))))).
Qed.

(* U16.conversion.injectivity *)
Theorem injectivity
  : forall {x : U16} {y : U16}, convert.into.nat0.fast x = convert.into.nat0.fast y -> x = y.
Proof.
  intros x y e.
  match &x with | introduction xb1 xb0 end.
  match &xb1 with | introduction x15 x14 x13 x12 x11 x10 x9 x8 end.
  match &xb0 with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction yb1 yb0 end.
  match &yb1 with | introduction y15 y14 y13 y12 y11 y10 y9 y8 end.
  match &yb0 with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  simpl convert.into.nat0.fast in &e.
  match (Bit.conversion.binary.halving.injectivity &e) with | e1 b0 end.
  match (Bit.conversion.binary.halving.injectivity &e1) with | e2 b1 end.
  match (Bit.conversion.binary.halving.injectivity &e2) with | e3 b2 end.
  match (Bit.conversion.binary.halving.injectivity &e3) with | e4 b3 end.
  match (Bit.conversion.binary.halving.injectivity &e4) with | e5 b4 end.
  match (Bit.conversion.binary.halving.injectivity &e5) with | e6 b5 end.
  match (Bit.conversion.binary.halving.injectivity &e6) with | e7 b6 end.
  match (Bit.conversion.binary.halving.injectivity &e7) with | e8 b7 end.
  match (Bit.conversion.binary.halving.injectivity &e8) with | e9 b8 end.
  match (Bit.conversion.binary.halving.injectivity &e9) with | e10 b9 end.
  match (Bit.conversion.binary.halving.injectivity &e10) with | e11 b10 end.
  match (Bit.conversion.binary.halving.injectivity &e11) with | e12 b11 end.
  match (Bit.conversion.binary.halving.injectivity &e12) with | e13 b12 end.
  match (Bit.conversion.binary.halving.injectivity &e13) with | e14 b13 end.
  match (Bit.conversion.binary.halving.injectivity &e14) with | e15 b14 end.
  leibniz
    &b0, &b1, &b2, &b3, &b4, &b5, &b6, &b7, &b8, &b9, &b10, &b11, &b12, &b13, &b14,
    (Bit.conversion.binary.injectivity &e15)
    in |- *.
  quod idem est.
Qed.

(* The numbers are added place by place from the most significant, each
 * place one [Bit.conversion.binary.carry.propagation] around the places
 * above it.
 *)
(* U16.conversion.carry *)
Theorem carry
  : forall (carry : Bit) (x : U16) (y : U16),
      (Bit.convert.into.nat0.fast carry + x + y
        = modulus * Bit.convert.into.nat0.fast (pi_1 (add.with'.carry carry x y))%prod
          + (pi_2 (add.with'.carry carry x y))%prod)%nat0_fast.
Proof.
  intros carry x y.
  match &x with | introduction xb1 xb0 end.
  match &xb1 with | introduction x15 x14 x13 x12 x11 x10 x9 x8 end.
  match &xb0 with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction yb1 yb0 end.
  match &yb1 with | introduction y15 y14 y13 y12 y11 y10 y9 y8 end.
  match &yb0 with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  simpl convert.into.nat0.fast, add.with'.carry in |- *.
  ipso
    (Bit.conversion.binary.carry.propagation _ _ _ _ _ _ _ _
    (Bit.conversion.binary.carry.propagation _ _ _ _ _ _ _ _
    (Bit.conversion.binary.carry.propagation _ _ _ _ _ _ _ _
    (Bit.conversion.binary.carry.propagation _ _ _ _ _ _ _ _
    (Bit.conversion.binary.carry.propagation _ _ _ _ _ _ _ _
    (Bit.conversion.binary.carry.propagation _ _ _ _ _ _ _ _
    (Bit.conversion.binary.carry.propagation _ _ _ _ _ _ _ _
    (Bit.conversion.binary.carry.propagation _ _ _ _ _ _ _ _
    (Bit.conversion.binary.carry.propagation _ _ _ _ _ _ _ _
    (Bit.conversion.binary.carry.propagation _ _ _ _ _ _ _ _
    (Bit.conversion.binary.carry.propagation _ _ _ _ _ _ _ _
    (Bit.conversion.binary.carry.propagation _ _ _ _ _ _ _ _
    (Bit.conversion.binary.carry.propagation _ _ _ _ _ _ _ _
    (Bit.conversion.binary.carry.propagation _ _ _ _ _ _ _ _
    (Bit.conversion.binary.carry.propagation _ _ _ _ _ _ _ _
    (Bit.conversion.binary.carry _ &x15 &y15)))))))))))))))).
Qed.

(* U16.conversion.borrow *)
Theorem borrow
  : forall (borrow : Bit) (x : U16) (y : U16),
      (x + modulus * Bit.convert.into.nat0.fast (pi_1 (sub.with'.borrow borrow x y))%prod
        = y + Bit.convert.into.nat0.fast borrow
          + (pi_2 (sub.with'.borrow borrow x y))%prod)%nat0_fast.
Proof.
  intros borrow x y.
  match &x with | introduction xb1 xb0 end.
  match &xb1 with | introduction x15 x14 x13 x12 x11 x10 x9 x8 end.
  match &xb0 with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction yb1 yb0 end.
  match &yb1 with | introduction y15 y14 y13 y12 y11 y10 y9 y8 end.
  match &yb0 with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  simpl convert.into.nat0.fast, sub.with'.borrow in |- *.
  ipso
    (Bit.conversion.binary.borrow.propagation _ _ _ _ _ _ _ _
    (Bit.conversion.binary.borrow.propagation _ _ _ _ _ _ _ _
    (Bit.conversion.binary.borrow.propagation _ _ _ _ _ _ _ _
    (Bit.conversion.binary.borrow.propagation _ _ _ _ _ _ _ _
    (Bit.conversion.binary.borrow.propagation _ _ _ _ _ _ _ _
    (Bit.conversion.binary.borrow.propagation _ _ _ _ _ _ _ _
    (Bit.conversion.binary.borrow.propagation _ _ _ _ _ _ _ _
    (Bit.conversion.binary.borrow.propagation _ _ _ _ _ _ _ _
    (Bit.conversion.binary.borrow.propagation _ _ _ _ _ _ _ _
    (Bit.conversion.binary.borrow.propagation _ _ _ _ _ _ _ _
    (Bit.conversion.binary.borrow.propagation _ _ _ _ _ _ _ _
    (Bit.conversion.binary.borrow.propagation _ _ _ _ _ _ _ _
    (Bit.conversion.binary.borrow.propagation _ _ _ _ _ _ _ _
    (Bit.conversion.binary.borrow.propagation _ _ _ _ _ _ _ _
    (Bit.conversion.binary.borrow.propagation _ _ _ _ _ _ _ _
    (Bit.conversion.binary.borrow _ &x15 &y15)))))))))))))))).
Qed.

(* U16.conversion.addition *)
Theorem addition
  : forall (x : U16) (y : U16),
      (convert.into.nat0.fast (x + y)%u16 = (x + y) %. modulus)%nat0_fast.
Proof.
  intros x y.
  lemma witness
    : (Bit.convert.into.nat0.fast (pi_1 (add.with'.carry 0 &x &y))%prod * modulus
        + convert.into.nat0.fast (&x + &y)%u16
        = convert.into.nat0.fast &x + convert.into.nat0.fast &y
      /\ convert.into.nat0.fast (&x + &y)%u16 < modulus)%nat0_fast.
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

(* U16.conversion.subtraction *)
Theorem subtraction
  : forall (x : U16) (y : U16),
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

(* U16.conversion.negation *)
Theorem negation
  : forall (x : U16),
      (((- x)%u16 + x) %. modulus = 0)%nat0_fast.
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
(* U16.conversion.appending *)
Theorem appending
  : forall (b : Bit) (x : U16),
      (convert.into.nat0.fast (append.bit b x)
        = (10 * x + Bit.convert.into.nat0.fast b) %. modulus)%nat0_fast.
Proof.
  intros b x.
  match &x with | introduction xb1 xb0 end.
  match &xb1 with | introduction x15 x14 x13 x12 x11 x10 x9 x8 end.
  match &xb0 with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  lemma witness
    : (Bit.convert.into.nat0.fast &x15 * modulus
        + convert.into.nat0.fast
            (append.bit &b
              (U16.introduction (Byte.introduction &x15 &x14 &x13 &x12 &x11 &x10 &x9 &x8)
                (Byte.introduction &x7 &x6 &x5 &x4 &x3 &x2 &x1 &x0)))
        = 10
            * convert.into.nat0.fast
                (U16.introduction (Byte.introduction &x15 &x14 &x13 &x12 &x11 &x10 &x9 &x8)
                  (Byte.introduction &x7 &x6 &x5 &x4 &x3 &x2 &x1 &x0))
          + Bit.convert.into.nat0.fast &b
      /\ convert.into.nat0.fast
          (append.bit &b
            (U16.introduction (Byte.introduction &x15 &x14 &x13 &x12 &x11 &x10 &x9 &x8)
              (Byte.introduction &x7 &x6 &x5 &x4 &x3 &x2 &x1 &x0)))
        < modulus)%nat0_fast.
  {
    divide et impera.
    - lemma top
        : (Bit.convert.into.nat0.fast &x15 = Bit.convert.into.nat0.fast &x15 * 1 + 0)%nat0_fast.
      {
        match (Nat0.Fast.addition.identity (Bit.convert.into.nat0.fast &x15 * 1)%nat0_fast)
        with | _ sum end.
        match (Nat0.Fast.multiplication.identity (Bit.convert.into.nat0.fast &x15))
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
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x7
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x8
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x9
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x10
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x11
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x12
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x13
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x14
          &top))))))))))))))))).
    - ipso
        (conversion.boundedness
          (append.bit &b
            (U16.introduction (Byte.introduction &x15 &x14 &x13 &x12 &x11 &x10 &x9 &x8)
              (Byte.introduction &x7 &x6 &x5 &x4 &x3 &x2 &x1 &x0)))).
  }
  match &witness with | sum below end.
  mutatis mutandis in &sum, &below |- *.
  match (Nat0.division.uniqueness _ _ _ _ (conjoin &sum, &below)) with | _ facto end.
  ipso &facto.
Qed.

(* U16.conversion.reduction *)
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

(* U16.conversion.section *)
Theorem section : forall (x : U16), convert.from.nat0.fast (convert.into.nat0.fast x) = x.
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

Module shifting. (* U16.conversion.shifting *)

Module left. (* U16.conversion.shifting.left *)

(* U16.conversion.shifting.left.doubling *)
Lemma doubling
  : forall (x : U16),
      (convert.into.nat0.fast (shift.left x 1%nat0_fast) = (10 * x) %. modulus)%nat0_fast.
Proof.
  intros x.
  lemma appended : shift.left &x 1%nat0_fast = append.bit 0 &x.
  {
    match &x with | introduction xb1 xb0 end.
    match &xb1 with | introduction x15 x14 x13 x12 x11 x10 x9 x8 end.
    match &xb0 with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
    quod idem est.
  }
  match (Nat0.Fast.addition.identity (10 * convert.into.nat0.fast &x)%nat0_fast)
  with | _ sum end.
  leibniz &appended, (conversion.appending 0 &x) in |- *.
  simpl Bit.convert.into.nat0.fast in |- *.
  leibniz &sum in |- *.
  quod idem est.
Qed.

End left. (* U16.conversion.shifting.left *)

(* U16.conversion.shifting.left *)
Theorem left
  : forall (x : U16) (k : Nat0.Fast),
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
    : forall (y : U16),
        (convert.into.nat0.fast (shift.left.nat.fast y Nat.Fast.Unity)
          = Nat0.Fast.shift.left y 1 %. modulus)%nat0_fast.
  {
    intros y.
    lemma unfolding : shift.left.nat.fast &y Nat.Fast.Unity = shift.left &y 1%nat0_fast.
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
      (conversion.shifting.left.doubling &y),
      (&doubled (convert.into.nat0.fast &y))
      in |- *.
    quod idem est.
  }
  lemma placed
    : forall (n : Nat.Fast) (y : U16),
        (convert.into.nat0.fast (shift.left.nat.fast y n)
          = Nat0.Fast.shift.left y (Nat0.Fast.Positive n) %. modulus)%nat0_fast.
  {
    intro n.
    match n with | Unity | AppendZero (n' by IH) | AppendOne (n' by IH) end per Nat.Fast.induction.
    - ipso &once.
    - intros y.
      lemma unfolding
        : shift.left.nat.fast &y (&n' :: 0)%nat_fast
          = shift.left.nat.fast (shift.left.nat.fast &y &n') &n'.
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
        (&IH (shift.left.nat.fast &y &n')),
        (&IH &y),
        (&absorbed
          (Nat0.Fast.shift.left (convert.into.nat0.fast &y) (Nat0.Fast.Positive &n'))
          (Nat0.Fast.Positive &n')),
        (&doubled (convert.into.nat0.fast &y))
        in |- *.
      quod idem est.
    - intros y.
      lemma unfolding
        : shift.left.nat.fast &y (&n' :: 1)%nat_fast
          = shift.left.nat.fast
              (shift.left.nat.fast (shift.left.nat.fast &y &n') &n') Nat.Fast.Unity.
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
        (&once (shift.left.nat.fast (shift.left.nat.fast &y &n') &n')),
        (&IH (shift.left.nat.fast &y &n')),
        (&IH &y),
        (&absorbed
          (Nat0.Fast.shift.left (convert.into.nat0.fast &y) (Nat0.Fast.Positive &n'))
          (Nat0.Fast.Positive &n')),
        (&absorbed
          (Nat0.Fast.shift.left
            (Nat0.Fast.shift.left (convert.into.nat0.fast &y) (Nat0.Fast.Positive &n'))
            (Nat0.Fast.Positive &n'))
          1%nat0_fast),
        (&tripled (convert.into.nat0.fast &y))
        in |- *.
      quod idem est.
  }
  lemma emptied
    : forall (y : U16),
        convert.into.nat0.fast (shift.left.nat.fast y 10000%nat_fast) = 0%nat0_fast.
  {
    intros y.
    match &y with | introduction yb1 yb0 end.
    match &yb1 with | introduction y15 y14 y13 y12 y11 y10 y9 y8 end.
    match &yb0 with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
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
  match &k with | Zero | Positive n end.
  - lemma unchanged : shift.left &x 0%nat0_fast = &x.
    {
      quod idem est.
    }
    leibniz &unchanged in |- *.
    simpl Nat0.Fast.shift.left in |- *.
    let proof bound := conversion.boundedness &x.
    mutatis mutandis in &bound |- *.
    ipso (symm (Nat0.modulo.identity _ _ &bound)).
  - match (Nat.Fast.compare &n 10000%nat_fast) with | | | end |- c.
    + lemma reduced : shift.left &x (Nat0.Fast.Positive &n) = shift.left.nat.fast &x &n.
      {
        simpl in |- *.
        leibniz &c in |- *.
        quod idem est.
      }
      leibniz &reduced in |- *.
      ipso (&placed &n &x).
    + lemma cleared : shift.left &x (Nat0.Fast.Positive &n) = Zero.
      {
        simpl in |- *.
        leibniz &c in |- *.
        quod idem est.
      }
      match (Nat.Fast.comparison.specification &n 10000%nat_fast) with | _ equality end.
      modus aequans &equality, &c |- e.
      leibniz &cleared, conversion.zero, &e, <- (&placed 10000%nat_fast &x), (&emptied &x) in |- *.
      quod idem est.
    + lemma cleared : shift.left &x (Nat0.Fast.Positive &n) = Zero.
      {
        simpl in |- *.
        leibniz &c in |- *.
        quod idem est.
      }
      modus aequans (Ordered.comparison.strict.transposition.specification &n 10000%nat_fast), &c
        |- below.
      simpl Nat.Fast.LessThan in &below.
      match &below with | j e end.
      leibniz
        &cleared,
        conversion.zero,
        <- &e,
        (&additivity (convert.into.nat0.fast &x) 10000%nat_fast &j),
        <- (&absorbed
              (Nat0.Fast.shift.left (convert.into.nat0.fast &x) (Nat0.Fast.Positive 10000%nat_fast))
              (Nat0.Fast.Positive &j)),
        <- (&placed 10000%nat_fast &x),
        (&emptied &x),
        (&vanishing (Nat0.Fast.Positive &j))
        in |- *.
      quod idem est.
Qed.

Module right. (* U16.conversion.shifting.right *)

(* U16.conversion.shifting.right.halving *)
Lemma halving
  : forall (x : U16),
      convert.into.nat0.fast (shift.right x 1%nat0_fast) = Nat0.Fast.halve x.
Proof.
  intros x.
  match &x with | introduction xb1 xb0 end.
  match &xb1 with | introduction x15 x14 x13 x12 x11 x10 x9 x8 end.
  match &xb0 with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  ipso
    (symm
      (Bit.conversion.binary.halving
        (convert.into.nat0.fast
          (shift.right
            (U16.introduction (Byte.introduction &x15 &x14 &x13 &x12 &x11 &x10 &x9 &x8)
              (Byte.introduction &x7 &x6 &x5 &x4 &x3 &x2 &x1 &x0))
            1%nat0_fast))
        &x0)).
Qed.

End right. (* U16.conversion.shifting.right *)

(* U16.conversion.shifting.right *)
Theorem right
  : forall (x : U16) (k : Nat0.Fast),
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
    : forall (y : U16),
        convert.into.nat0.fast (shift.right.nat.fast y Nat.Fast.Unity)
        = Nat0.Fast.shift.right y 1%nat0_fast.
  {
    intros y.
    lemma unfolding : shift.right.nat.fast &y Nat.Fast.Unity = shift.right &y 1%nat0_fast.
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
      (conversion.shifting.right.halving &y),
      (&halved (convert.into.nat0.fast &y))
      in |- *.
    quod idem est.
  }
  lemma placed
    : forall (n : Nat.Fast) (y : U16),
        convert.into.nat0.fast (shift.right.nat.fast y n)
        = Nat0.Fast.shift.right y (Nat0.Fast.Positive n).
  {
    intro n.
    match n with | Unity | AppendZero (n' by IH) | AppendOne (n' by IH) end per Nat.Fast.induction.
    - ipso &once.
    - intros y.
      lemma unfolding
        : shift.right.nat.fast &y (&n' :: 0)%nat_fast
          = shift.right.nat.fast (shift.right.nat.fast &y &n') &n'.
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
        (&IH (shift.right.nat.fast &y &n')),
        (&IH &y),
        (&doubled (convert.into.nat0.fast &y))
        in |- *.
      quod idem est.
    - intros y.
      lemma unfolding
        : shift.right.nat.fast &y (&n' :: 1)%nat_fast
          = shift.right.nat.fast
              (shift.right.nat.fast (shift.right.nat.fast &y Nat.Fast.Unity) &n') &n'.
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
        (&IH (shift.right.nat.fast (shift.right.nat.fast &y Nat.Fast.Unity) &n')),
        (&IH (shift.right.nat.fast &y Nat.Fast.Unity)),
        (&once &y),
        (&tripled (convert.into.nat0.fast &y))
        in |- *.
      quod idem est.
  }
  lemma emptied
    : forall (y : U16),
        convert.into.nat0.fast (shift.right.nat.fast y 10000%nat_fast) = 0%nat0_fast.
  {
    intros y.
    match &y with | introduction yb1 yb0 end.
    match &yb1 with | introduction y15 y14 y13 y12 y11 y10 y9 y8 end.
    match &yb0 with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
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
  match &k with | Zero | Positive n end.
  - lemma unchanged : shift.right &x 0%nat0_fast = &x.
    {
      quod idem est.
    }
    leibniz &unchanged in |- *.
    quod idem est.
  - match (Nat.Fast.compare &n 10000%nat_fast) with | | | end |- c.
    + lemma reduced : shift.right &x (Nat0.Fast.Positive &n) = shift.right.nat.fast &x &n.
      {
        simpl in |- *.
        leibniz &c in |- *.
        quod idem est.
      }
      leibniz &reduced in |- *.
      ipso (&placed &n &x).
    + lemma cleared : shift.right &x (Nat0.Fast.Positive &n) = Zero.
      {
        simpl in |- *.
        leibniz &c in |- *.
        quod idem est.
      }
      match (Nat.Fast.comparison.specification &n 10000%nat_fast) with | _ equality end.
      modus aequans &equality, &c |- e.
      leibniz &cleared, conversion.zero, &e, <- (&placed 10000%nat_fast &x), (&emptied &x) in |- *.
      quod idem est.
    + lemma cleared : shift.right &x (Nat0.Fast.Positive &n) = Zero.
      {
        simpl in |- *.
        leibniz &c in |- *.
        quod idem est.
      }
      modus aequans (Ordered.comparison.strict.transposition.specification &n 10000%nat_fast), &c
        |- below.
      simpl Nat.Fast.LessThan in &below.
      match &below with | j e end.
      leibniz
        &cleared,
        conversion.zero,
        <- &e,
        (&additivity (convert.into.nat0.fast &x) 10000%nat_fast &j),
        <- (&placed 10000%nat_fast &x),
        (&emptied &x),
        (&vanishing &j)
        in |- *.
      quod idem est.
Qed.

End shifting. (* U16.conversion.shifting *)

Module multiplication. (* U16.conversion.multiplication *)

(* One step of [mul]: the product so far doubled, plus [x] for a 1. *)
(* U16.conversion.multiplication.step *)
Lemma step
  : forall (x : U16) (p : U16) (h : Nat0.Fast) (b : Bit),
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

End multiplication. (* U16.conversion.multiplication *)

(* U16.conversion.multiplication *)
Theorem multiplication
  : forall (x : U16) (y : U16),
      (convert.into.nat0.fast (x * y)%u16 = (x * y) %. modulus)%nat0_fast.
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
  match &y with | introduction yb1 yb0 end.
  match &yb1 with | introduction y15 y14 y13 y12 y11 y10 y9 y8 end.
  match &yb0 with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  simpl mul in |- *.
  ipso
    (conversion.multiplication.step _ _ _ _
    (conversion.multiplication.step _ _ _ _
    (conversion.multiplication.step _ _ _ _
    (conversion.multiplication.step _ _ _ _
    (conversion.multiplication.step _ _ _ _
    (conversion.multiplication.step _ _ _ _
    (conversion.multiplication.step _ _ _ _
    (conversion.multiplication.step _ _ _ _
    (conversion.multiplication.step _ _ _ _
    (conversion.multiplication.step _ _ _ _
    (conversion.multiplication.step _ _ _ _
    (conversion.multiplication.step _ _ _ _
    (conversion.multiplication.step _ _ _ _
    (conversion.multiplication.step _ _ _ _
    (conversion.multiplication.step _ _ _ _
    (conversion.multiplication.step _ _ _ _ &base)))))))))))))))).
Qed.

(* U16.conversion.division *)
Theorem division
  : forall (x : U16) (y : U16) (d : Nat.Fast),
      convert.into.nat0.fast y = Nat0.Fast.Positive d
      -> Option.map convert.into.nat0.fast (x /. y)%u16 = Some (x /. d)%nat0_fast.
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

(* U16.conversion.modulo *)
Theorem modulo
  : forall (x : U16) (y : U16) (d : Nat.Fast),
      convert.into.nat0.fast y = Nat0.Fast.Positive d
      -> Option.map convert.into.nat0.fast (x %. y)%u16 = Some (x %. d)%nat0_fast.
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

Module bin. (* U16.conversion.bin *)

Module signed. (* U16.conversion.bin.signed *)

(* U16.conversion.bin.signed.section *)
Theorem section : forall (x : U16), convert.from.bin.signed (convert.into.bin.signed x) = x.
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

End signed. (* U16.conversion.bin.signed *)

End bin. (* U16.conversion.bin *)

Module word. (* U16.conversion.word *)

Module w16. (* U16.conversion.word.w16 *)

(* U16.conversion.word.w16.retraction *)
Theorem retraction : forall (w : Word.W16), convert.into.word.w16 (convert.from.word.w16 w) = w.
Proof.
  intros w.
  match &w with | introduction b1 b0 end.
  quod idem est.
Qed.

(* U16.conversion.word.w16.section *)
Theorem section : forall (x : U16), convert.from.word.w16 (convert.into.word.w16 x) = x.
Proof.
  intros x.
  match &x with | introduction b1 b0 end.
  quod idem est.
Qed.

End w16. (* U16.conversion.word.w16 *)

End word. (* U16.conversion.word *)

End conversion. (* U16.conversion *)

(* [U16] as a [Modular.Width]: its values are the residues modulo 65536,
 * and the laws of addition, subtraction and multiplication are read through
 * them.
 *)
Module Residue <: Modular.Width. (* U16.Residue *)

(* U16.Residue.T *)
Definition T := T.
(* U16.Residue.Zero *)
Definition Zero := Zero.
(* U16.Residue.One *)
Definition One := One.

Module convert. (* U16.Residue.convert *)

Module into. (* U16.Residue.convert.into *)

Module nat0. (* U16.Residue.convert.into.nat0 *)

(* U16.Residue.convert.into.nat0.fast *)
Definition fast := convert.into.nat0.fast.

End nat0. (* U16.Residue.convert.into.nat0 *)

End into. (* U16.Residue.convert.into *)

End convert. (* U16.Residue.convert *)

(* U16.Residue.add *)
Definition add := add.
(* U16.Residue.sub *)
Definition sub := sub.
(* U16.Residue.negate *)
Definition negate := negate.
(* U16.Residue.mul *)
Definition mul := mul.
(* U16.Residue.modulus *)
Definition modulus := modulus.

Module conversion. (* U16.Residue.conversion *)

(* U16.Residue.conversion.zero *)
Definition zero := U16.conversion.zero.
(* U16.Residue.conversion.one *)
Definition one := U16.conversion.one.
(* U16.Residue.conversion.boundedness *)
Definition boundedness := U16.conversion.boundedness.
(* U16.Residue.conversion.injectivity *)
Definition injectivity := @U16.conversion.injectivity.
(* U16.Residue.conversion.addition *)
Definition addition := U16.conversion.addition.
(* U16.Residue.conversion.subtraction *)
Definition subtraction := U16.conversion.subtraction.
(* U16.Residue.conversion.negation *)
Definition negation := U16.conversion.negation.
(* U16.Residue.conversion.multiplication *)
Definition multiplication := U16.conversion.multiplication.

End conversion. (* U16.Residue.conversion *)

End Residue. (* U16.Residue *)

Include Modular.Laws Residue.

(* [U16] as an [Unsigned.Width]: its operations, the laws above, and its
 * modulus, 65536. The facts about fixed values are closed computations,
 * checked by the kernel.
 *)
Module Width <: Unsigned.Width. (* U16.Width *)

(* U16.Width.T *)
Definition T := T.
(* U16.Width.Zero *)
Definition Zero := Zero.
(* U16.Width.One *)
Definition One := One.
(* U16.Width.Max *)
Definition Max := Max.

Module convert. (* U16.Width.convert *)

Module into. (* U16.Width.convert.into *)

Module nat0. (* U16.Width.convert.into.nat0 *)

(* U16.Width.convert.into.nat0.fast *)
Definition fast := convert.into.nat0.fast.

End nat0. (* U16.Width.convert.into.nat0 *)

End into. (* U16.Width.convert.into *)

End convert. (* U16.Width.convert *)

(* U16.Width.add *)
Definition add := add.
(* U16.Width.sub *)
Definition sub := sub.
(* U16.Width.LessThan *)
Definition LessThan := LessThan.
(* U16.Width.LessThanOrEqualTo *)
Definition LessThanOrEqualTo := LessThanOrEqualTo.

Module add. (* U16.Width.add *)

Module with'. (* U16.Width.add.with' *)

(* U16.Width.add.with'.carry *)
Definition carry := add.with'.carry.

End with'. (* U16.Width.add.with' *)

End add. (* U16.Width.add *)

Module sub. (* U16.Width.sub *)

Module with'. (* U16.Width.sub.with' *)

(* U16.Width.sub.with'.borrow *)
Definition borrow := sub.with'.borrow.

End with'. (* U16.Width.sub.with' *)

End sub. (* U16.Width.sub *)

(* U16.Width.compare *)
Definition compare := compare.
(* U16.Width.mul *)
Definition mul := mul.

Module mul. (* U16.Width.mul *)

Module with'. (* U16.Width.mul.with' *)

(* U16.Width.mul.with'.overflow *)
Definition overflow := mul.with'.overflow.

End with'. (* U16.Width.mul.with' *)

End mul. (* U16.Width.mul *)

(* U16.Width.modulus *)
Definition modulus := modulus.

Module order. (* U16.Width.order *)

Module strict. (* U16.Width.order.strict *)

(* U16.Width.order.strict.specification *)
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

End strict. (* U16.Width.order.strict *)

(* U16.Width.order.specification *)
Theorem specification : forall (x : T) (y : T), x <= y <-> x = y \/ x < y.
Proof.
  intros x y.
  divide et impera.
  - intro h.
    ipso &h.
  - intro h.
    ipso &h.
Qed.

End order. (* U16.Width.order *)

Module conversion. (* U16.Width.conversion *)

(* U16.Width.conversion.zero *)
Definition zero := U16.conversion.zero.
(* U16.Width.conversion.one *)
Definition one := U16.conversion.one.
(* U16.Width.conversion.boundedness *)
Definition boundedness := U16.conversion.boundedness.
(* U16.Width.conversion.injectivity *)
Definition injectivity := @U16.conversion.injectivity.

(* U16.Width.conversion.comparison *)
Theorem comparison
  : forall (x : T) (y : T),
      compare x y = Nat0.Fast.compare (convert.into.nat0.fast x) (convert.into.nat0.fast y).
Proof.
  intros x y.
  quod idem est.
Qed.

(* U16.Width.conversion.multiplication *)
Definition multiplication := U16.conversion.multiplication.

End conversion. (* U16.Width.conversion *)

Module flag. (* U16.Width.flag *)

Module addition. (* U16.Width.flag.addition *)

(* U16.Width.flag.addition.specification *)
Theorem specification
  : forall (x : T) (y : T),
      (convert.into.nat0.fast x + convert.into.nat0.fast y
        = Nat0.Fast.Positive modulus
          * Bit.convert.into.nat0.fast (pi_1 (add.with'.carry 0 x y))%prod
          + convert.into.nat0.fast (add x y))%nat0_fast.
Proof.
  intros x y.
  ipso (U16.conversion.carry 0 &x &y).
Qed.

End addition. (* U16.Width.flag.addition *)

Module subtraction. (* U16.Width.flag.subtraction *)

(* U16.Width.flag.subtraction.specification *)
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
    := U16.conversion.borrow 0 &x &y.
  match (Nat0.Fast.addition.identity (convert.into.nat0.fast &y)) with | _ r end.
  leibniz &r in &b.
  ipso &b.
Qed.

End subtraction. (* U16.Width.flag.subtraction *)

Module multiplication. (* U16.Width.flag.multiplication *)

(* U16.Width.flag.multiplication.specification *)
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

End multiplication. (* U16.Width.flag.multiplication *)

End flag. (* U16.Width.flag *)

Module maximum. (* U16.Width.maximum *)

(* U16.Width.maximum.specification *)
Theorem specification : (convert.into.nat0.fast Max + 1 = Nat0.Fast.Positive modulus)%nat0_fast.
Proof.
  quod idem est.
Qed.

End maximum. (* U16.Width.maximum *)

End Width. (* U16.Width *)

Include Unsigned.Laws Width.

Instance U16_ordered
  : Ordered compare (<) :=
  {| Ordered.transitivity := @order.strict.transitivity
   ; Ordered.specification := comparison.specification
   ; Ordered.antisymmetry := comparison.antisymmetry |}.

End U16. (* U16 *)

Abbreviation U16 := U16.T.

Export (notations) U16.

(* A number of the type is written in decimal or hexadecimal under its
 * scope, [200%u16] or [0xFF%u16], and a closed one prints in decimal.
 *)
Number Notation U16.T U16.convert.from.numeral U16.convert.into.numeral
  : principia_u16_scope.

Bind Scope principia_u16_scope with U16.T.

(* A [U16] stands wherever a [Nat0.Fast] is expected, read as its value; the
 * conversion is printed where it happened.
 *)
Coercion U16.convert.into.nat0.fast : U16 >-> Nat0.Fast.
Add Printing Coercion U16.convert.into.nat0.fast.

Existing Instance U16.U16_ordered.

Instance U16_add_monoid
  : Monoid U16.add U16.Zero :=
  {| Monoid.semigroup :=
      {| Semi.Group.associativity := U16.addition.associativity |}
   ; Monoid.identity := U16.addition.identity |}.

Instance U16_mul_monoid
  : Monoid U16.mul U16.One :=
  {| Monoid.semigroup :=
      {| Semi.Group.associativity := U16.multiplication.associativity |}
   ; Monoid.identity := U16.multiplication.identity |}.

Instance U16_add_commutative
  : Commutative U16.add :=
  {| Commutative.commutativity := U16.addition.commutativity |}.

Instance U16_mul_commutative
  : Commutative U16.mul :=
  {| Commutative.commutativity := U16.multiplication.commutativity |}.

Instance U16_add_group
  : Group U16.add U16.Zero U16.negate :=
  {| Group.monoid := U16_add_monoid
   ; Group.inverse := U16.addition.inverse |}.

Instance U16_add_abelian_group
  : Group.Abelian U16.add U16.Zero U16.negate :=
  {| Group.Abelian.group := U16_add_group
   ; Group.Abelian.commutative := U16_add_commutative |}.

Instance U16_ring
  : Ring U16.add U16.Zero U16.negate U16.mul U16.One :=
  {| Ring.abelian_group := U16_add_abelian_group
   ; Ring.monoid := U16_mul_monoid
   ; Ring.distributivity := U16.multiplication.distributivity.over.addition |}.
