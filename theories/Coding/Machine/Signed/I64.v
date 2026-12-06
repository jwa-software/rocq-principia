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
From Principia Require Import Coding.Machine.Signed.
From Principia Require Import Coding.Machine.Word.W64.
From Principia Require Import Core.All.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Literal.Literal.
From Principia Require Import Types.Number.Binary.Bin.
From Principia Require Import Types.Number.Integer.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Ordered.

Import Nat.Fast.Bits.

Local Unset Elimination Schemes.

(* A signed integer of sixty-four bits: eight [Byte]s read in two's complement,
 * from -9223372036854775808 (-2^63) to 9223372036854775807 (2^63 - 1), its
 * arithmetic wrapping modulo 18446744073709551616 (2^64). In this file
 * [10000000000000000000000000000000000000000000000000000000000000000] is 2^64,
 * [1000000000000000000000000000000000000000000000000000000000000000] is 2^63
 * and [111111111111111111111111111111111111111111111111111111111111111] is
 * 2^63 - 1, written in binary digits.
 *)

Module I64. (* I64 *)

(* I64.T *)
Inductive T : Type :=
  | introduction : Byte -> Byte -> Byte -> Byte -> Byte -> Byte -> Byte -> Byte -> T.

Abbreviation I64 := T.

(* The number of values, 18446744073709551616 (2^64), the arithmetic wrapping
 * modulo it.
 *)
(* I64.modulus *)
(* [Nat.Fast] *)
Definition modulus := 10000000000000000000000000000000000000000000000000000000000000000%nat_fast.

Module reinterpret. (* I64.reinterpret *)

(* The bits read as a number in base two, the most significant first, from 0
 * to 18446744073709551615. The arithmetic is proved through this value, and
 * [convert.into.bin.signed] takes the signed value from it. [10] is two in
 * binary digits.
 *)
(* I64.reinterpret.unsigned *)
(* [I64 -> Nat0.Fast] *)
Definition unsigned := fun (x : I64) .
  match x with
  | I64.introduction (Byte.introduction x63 x62 x61 x60 x59 x58 x57 x56)
      (Byte.introduction x55 x54 x53 x52 x51 x50 x49 x48)
      (Byte.introduction x47 x46 x45 x44 x43 x42 x41 x40)
      (Byte.introduction x39 x38 x37 x36 x35 x34 x33 x32)
      (Byte.introduction x31 x30 x29 x28 x27 x26 x25 x24)
      (Byte.introduction x23 x22 x21 x20 x19 x18 x17 x16)
      (Byte.introduction x15 x14 x13 x12 x11 x10 x9 x8)
      (Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0) =>
      (10 * (10 * (10 * (10 * (10 * (10 * (10 * (10 * (10 * (10 * (10 * (10 * (10 * (10 * (10 * (
        10 * (10 * (10 * (10 * (10 * (10 * (10 * (10 * (10 * (10 * (10 * (10 * (10 * (10 * (10 * (
        10 * (10 * (10 * (10 * (10 * (10 * (10 * (10 * (10 * (10 * (10 * (10 * (10 * (10 * (10 * (
        10 * (10 * (10 * (10 * (10 * (10 * (10 * (10 * (10 * (10 * (10 * (10 * (10 * (10 * (10 * (
        10 * (10 * (10 * Bit.convert.into.nat0.fast x63 + Bit.convert.into.nat0.fast x62)
        + Bit.convert.into.nat0.fast x61) + Bit.convert.into.nat0.fast x60) + Bit.convert.into.nat0.fast x59)
        + Bit.convert.into.nat0.fast x58) + Bit.convert.into.nat0.fast x57) + Bit.convert.into.nat0.fast x56)
        + Bit.convert.into.nat0.fast x55) + Bit.convert.into.nat0.fast x54) + Bit.convert.into.nat0.fast x53)
        + Bit.convert.into.nat0.fast x52) + Bit.convert.into.nat0.fast x51) + Bit.convert.into.nat0.fast x50)
        + Bit.convert.into.nat0.fast x49) + Bit.convert.into.nat0.fast x48) + Bit.convert.into.nat0.fast x47)
        + Bit.convert.into.nat0.fast x46) + Bit.convert.into.nat0.fast x45) + Bit.convert.into.nat0.fast x44)
        + Bit.convert.into.nat0.fast x43) + Bit.convert.into.nat0.fast x42) + Bit.convert.into.nat0.fast x41)
        + Bit.convert.into.nat0.fast x40) + Bit.convert.into.nat0.fast x39) + Bit.convert.into.nat0.fast x38)
        + Bit.convert.into.nat0.fast x37) + Bit.convert.into.nat0.fast x36) + Bit.convert.into.nat0.fast x35)
        + Bit.convert.into.nat0.fast x34) + Bit.convert.into.nat0.fast x33) + Bit.convert.into.nat0.fast x32)
        + Bit.convert.into.nat0.fast x31) + Bit.convert.into.nat0.fast x30) + Bit.convert.into.nat0.fast x29)
        + Bit.convert.into.nat0.fast x28) + Bit.convert.into.nat0.fast x27) + Bit.convert.into.nat0.fast x26)
        + Bit.convert.into.nat0.fast x25) + Bit.convert.into.nat0.fast x24) + Bit.convert.into.nat0.fast x23)
        + Bit.convert.into.nat0.fast x22) + Bit.convert.into.nat0.fast x21) + Bit.convert.into.nat0.fast x20)
        + Bit.convert.into.nat0.fast x19) + Bit.convert.into.nat0.fast x18) + Bit.convert.into.nat0.fast x17)
        + Bit.convert.into.nat0.fast x16) + Bit.convert.into.nat0.fast x15) + Bit.convert.into.nat0.fast x14)
        + Bit.convert.into.nat0.fast x13) + Bit.convert.into.nat0.fast x12) + Bit.convert.into.nat0.fast x11)
        + Bit.convert.into.nat0.fast x10) + Bit.convert.into.nat0.fast x9) + Bit.convert.into.nat0.fast x8)
        + Bit.convert.into.nat0.fast x7) + Bit.convert.into.nat0.fast x6) + Bit.convert.into.nat0.fast x5)
        + Bit.convert.into.nat0.fast x4) + Bit.convert.into.nat0.fast x3) + Bit.convert.into.nat0.fast x2)
        + Bit.convert.into.nat0.fast x1) + Bit.convert.into.nat0.fast x0)%nat0_fast
  end.

End reinterpret. (* I64.reinterpret *)

Module bit. (* I64.bit *)

(* The top bit, [1] for a negative value. *)
(* I64.bit.sign *)
(* [I64 -> Bit] *)
Definition sign := fun (x : I64) .
  match x with
  | I64.introduction (Byte.introduction x63 _ _ _ _ _ _ _) _ _ _ _ _ _ _ => x63
  end.

End bit. (* I64.bit *)

(* I64.Zero *)
(* [I64] *)
Definition Zero := I64.introduction Byte.Zero Byte.Zero Byte.Zero Byte.Zero Byte.Zero Byte.Zero
  Byte.Zero Byte.Zero.

(* I64.One *)
(* [I64] *)
Definition One :=
  I64.introduction
    Byte.Zero
    Byte.Zero
    Byte.Zero
    Byte.Zero
    Byte.Zero
    Byte.Zero
    Byte.Zero
    (Byte.introduction
      0 0 0 0 0 0 0 1).

(* The least value, -9223372036854775808: only the sign bit set. *)
(* I64.Min *)
(* [I64] *)
Definition Min :=
  I64.introduction
    (Byte.introduction
      1 0 0 0 0 0 0 0)
    Byte.Zero
    Byte.Zero
    Byte.Zero
    Byte.Zero
    Byte.Zero
    Byte.Zero
    Byte.Zero.

(* The greatest value, 9223372036854775807: every bit but the sign bit set. *)
(* I64.Max *)
(* [I64] *)
Definition Max :=
  I64.introduction
    (Byte.introduction
      0 1 1 1 1 1 1 1)
    (Byte.introduction
      1 1 1 1 1 1 1 1)
    (Byte.introduction
      1 1 1 1 1 1 1 1)
    (Byte.introduction
      1 1 1 1 1 1 1 1)
    (Byte.introduction
      1 1 1 1 1 1 1 1)
    (Byte.introduction
      1 1 1 1 1 1 1 1)
    (Byte.introduction
      1 1 1 1 1 1 1 1)
    (Byte.introduction
      1 1 1 1 1 1 1 1).

Module shift. (* I64.shift *)

Module left. (* I64.shift.left *)

Module nat. (* I64.shift.left.nat *)

(* [k] places toward the most significant end, a 0 coming in at the other,
 * read off the bits of [k]: [k :: 0] shifts by [k] twice, [k :: 1] twice and
 * then one place.
 *)
(* I64.shift.left.nat.fast *)
(* [I64 -> Nat.Fast -> I64] *)
Fixpoint fast (x : I64) (k : Nat.Fast) : I64 :=
  let place := fun (y : I64) .
    match y with
    | I64.introduction (Byte.introduction _ y62 y61 y60 y59 y58 y57 y56)
        (Byte.introduction y55 y54 y53 y52 y51 y50 y49 y48)
        (Byte.introduction y47 y46 y45 y44 y43 y42 y41 y40)
        (Byte.introduction y39 y38 y37 y36 y35 y34 y33 y32)
        (Byte.introduction y31 y30 y29 y28 y27 y26 y25 y24)
        (Byte.introduction y23 y22 y21 y20 y19 y18 y17 y16)
        (Byte.introduction y15 y14 y13 y12 y11 y10 y9 y8)
        (Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0) =>
        I64.introduction (Byte.introduction y62 y61 y60 y59 y58 y57 y56 y55)
          (Byte.introduction y54 y53 y52 y51 y50 y49 y48 y47)
          (Byte.introduction y46 y45 y44 y43 y42 y41 y40 y39)
          (Byte.introduction y38 y37 y36 y35 y34 y33 y32 y31)
          (Byte.introduction y30 y29 y28 y27 y26 y25 y24 y23)
          (Byte.introduction y22 y21 y20 y19 y18 y17 y16 y15)
          (Byte.introduction y14 y13 y12 y11 y10 y9 y8 y7)
          (Byte.introduction y6 y5 y4 y3 y2 y1 y0 0)
    end in
  match k with
  | Nat.Fast.Unity     => place x
  | (k' :: 0)%nat_fast => fast (fast x k') k'
  | (k' :: 1)%nat_fast => place (fast (fast x k') k')
  end.

End nat. (* I64.shift.left.nat *)

End left. (* I64.shift.left *)

(* From sixty-four places on, [1000000] in binary digits, every bit has left,
 * so the result is [Zero] without a step.
 *)
(* I64.shift.left *)
(* [I64 -> Nat0.Fast -> I64] *)
Definition left := fun (x : I64) (k : Nat0.Fast) .
  match k with
  | Nat0.Fast.Zero       => x
  | Nat0.Fast.Positive n =>
      match Nat.Fast.compare n 1000000%nat_fast with
      | Comparison.Less => left.nat.fast x n
      | _               => Zero
      end
  end.

Module right. (* I64.shift.right *)

Module nat. (* I64.shift.right.nat *)

(* [k] places toward the least significant end, the sign bit copied in at
 * the other, read off the bits of [k]: [k :: 0] shifts by [k] twice, [k :: 1]
 * one place first and then [k] twice.
 *)
(* I64.shift.right.nat.fast *)
(* [I64 -> Nat.Fast -> I64] *)
Fixpoint fast (x : I64) (k : Nat.Fast) : I64 :=
  let place := fun (y : I64) .
    match y with
    | I64.introduction (Byte.introduction y63 y62 y61 y60 y59 y58 y57 y56)
        (Byte.introduction y55 y54 y53 y52 y51 y50 y49 y48)
        (Byte.introduction y47 y46 y45 y44 y43 y42 y41 y40)
        (Byte.introduction y39 y38 y37 y36 y35 y34 y33 y32)
        (Byte.introduction y31 y30 y29 y28 y27 y26 y25 y24)
        (Byte.introduction y23 y22 y21 y20 y19 y18 y17 y16)
        (Byte.introduction y15 y14 y13 y12 y11 y10 y9 y8)
        (Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0) =>
        I64.introduction (Byte.introduction y63 y63 y62 y61 y60 y59 y58 y57)
          (Byte.introduction y56 y55 y54 y53 y52 y51 y50 y49)
          (Byte.introduction y48 y47 y46 y45 y44 y43 y42 y41)
          (Byte.introduction y40 y39 y38 y37 y36 y35 y34 y33)
          (Byte.introduction y32 y31 y30 y29 y28 y27 y26 y25)
          (Byte.introduction y24 y23 y22 y21 y20 y19 y18 y17)
          (Byte.introduction y16 y15 y14 y13 y12 y11 y10 y9)
          (Byte.introduction y8 y7 y6 y5 y4 y3 y2 y1)
    end in
  match k with
  | Nat.Fast.Unity     => place x
  | (k' :: 0)%nat_fast => fast (fast x k') k'
  | (k' :: 1)%nat_fast => fast (fast (place x) k') k'
  end.

End nat. (* I64.shift.right.nat *)

End right. (* I64.shift.right *)

(* From sixty-three places on, [111111] in binary digits, every bit is a copy
 * of the sign bit, so a larger [k] shifts by sixty-three.
 *)
(* I64.shift.right *)
(* [I64 -> Nat0.Fast -> I64] *)
Definition right := fun (x : I64) (k : Nat0.Fast) .
  match k with
  | Nat0.Fast.Zero       => x
  | Nat0.Fast.Positive n =>
      match Nat.Fast.compare n 111111%nat_fast with
      | Comparison.Greater => right.nat.fast x 111111%nat_fast
      | _                  => right.nat.fast x n
      end
  end.

End shift. (* I64.shift *)

Module append. (* I64.append *)

(* [x] with [b] written after its lowest bit, the highest bit dropped. *)
(* I64.append.bit *)
(* [Bit -> I64 -> I64] *)
Definition bit := fun (b : Bit) (x : I64) .
  match x with
  | I64.introduction (Byte.introduction _ x62 x61 x60 x59 x58 x57 x56)
      (Byte.introduction x55 x54 x53 x52 x51 x50 x49 x48)
      (Byte.introduction x47 x46 x45 x44 x43 x42 x41 x40)
      (Byte.introduction x39 x38 x37 x36 x35 x34 x33 x32)
      (Byte.introduction x31 x30 x29 x28 x27 x26 x25 x24)
      (Byte.introduction x23 x22 x21 x20 x19 x18 x17 x16)
      (Byte.introduction x15 x14 x13 x12 x11 x10 x9 x8)
      (Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0) =>
      I64.introduction (Byte.introduction x62 x61 x60 x59 x58 x57 x56 x55)
        (Byte.introduction x54 x53 x52 x51 x50 x49 x48 x47)
        (Byte.introduction x46 x45 x44 x43 x42 x41 x40 x39)
        (Byte.introduction x38 x37 x36 x35 x34 x33 x32 x31)
        (Byte.introduction x30 x29 x28 x27 x26 x25 x24 x23)
        (Byte.introduction x22 x21 x20 x19 x18 x17 x16 x15)
        (Byte.introduction x14 x13 x12 x11 x10 x9 x8 x7)
        (Byte.introduction x6 x5 x4 x3 x2 x1 x0 b)
  end.

End append. (* I64.append *)

Module add. (* I64.add *)

Module with'. (* I64.add.with' *)

(* The carry out and the sum of [carried + x + y], the carry rippling up from
 * the least significant place.
 *)
(* I64.add.with'.carry *)
(* [Bit -> I64 -> I64 -> Product Bit I64] *)
Definition carry := fun (carried : Bit) (x : I64) (y : I64) .
  match x with
  | I64.introduction (Byte.introduction x63 x62 x61 x60 x59 x58 x57 x56)
      (Byte.introduction x55 x54 x53 x52 x51 x50 x49 x48)
      (Byte.introduction x47 x46 x45 x44 x43 x42 x41 x40)
      (Byte.introduction x39 x38 x37 x36 x35 x34 x33 x32)
      (Byte.introduction x31 x30 x29 x28 x27 x26 x25 x24)
      (Byte.introduction x23 x22 x21 x20 x19 x18 x17 x16)
      (Byte.introduction x15 x14 x13 x12 x11 x10 x9 x8)
      (Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0) =>
      match y with
      | I64.introduction (Byte.introduction y63 y62 y61 y60 y59 y58 y57 y56)
          (Byte.introduction y55 y54 y53 y52 y51 y50 y49 y48)
          (Byte.introduction y47 y46 y45 y44 y43 y42 y41 y40)
          (Byte.introduction y39 y38 y37 y36 y35 y34 y33 y32)
          (Byte.introduction y31 y30 y29 y28 y27 y26 y25 y24)
          (Byte.introduction y23 y22 y21 y20 y19 y18 y17 y16)
          (Byte.introduction y15 y14 y13 y12 y11 y10 y9 y8)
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
          let r16 := Bit.add.with'.carry (pi_1 r15) x16 y16 in
          let r17 := Bit.add.with'.carry (pi_1 r16) x17 y17 in
          let r18 := Bit.add.with'.carry (pi_1 r17) x18 y18 in
          let r19 := Bit.add.with'.carry (pi_1 r18) x19 y19 in
          let r20 := Bit.add.with'.carry (pi_1 r19) x20 y20 in
          let r21 := Bit.add.with'.carry (pi_1 r20) x21 y21 in
          let r22 := Bit.add.with'.carry (pi_1 r21) x22 y22 in
          let r23 := Bit.add.with'.carry (pi_1 r22) x23 y23 in
          let r24 := Bit.add.with'.carry (pi_1 r23) x24 y24 in
          let r25 := Bit.add.with'.carry (pi_1 r24) x25 y25 in
          let r26 := Bit.add.with'.carry (pi_1 r25) x26 y26 in
          let r27 := Bit.add.with'.carry (pi_1 r26) x27 y27 in
          let r28 := Bit.add.with'.carry (pi_1 r27) x28 y28 in
          let r29 := Bit.add.with'.carry (pi_1 r28) x29 y29 in
          let r30 := Bit.add.with'.carry (pi_1 r29) x30 y30 in
          let r31 := Bit.add.with'.carry (pi_1 r30) x31 y31 in
          let r32 := Bit.add.with'.carry (pi_1 r31) x32 y32 in
          let r33 := Bit.add.with'.carry (pi_1 r32) x33 y33 in
          let r34 := Bit.add.with'.carry (pi_1 r33) x34 y34 in
          let r35 := Bit.add.with'.carry (pi_1 r34) x35 y35 in
          let r36 := Bit.add.with'.carry (pi_1 r35) x36 y36 in
          let r37 := Bit.add.with'.carry (pi_1 r36) x37 y37 in
          let r38 := Bit.add.with'.carry (pi_1 r37) x38 y38 in
          let r39 := Bit.add.with'.carry (pi_1 r38) x39 y39 in
          let r40 := Bit.add.with'.carry (pi_1 r39) x40 y40 in
          let r41 := Bit.add.with'.carry (pi_1 r40) x41 y41 in
          let r42 := Bit.add.with'.carry (pi_1 r41) x42 y42 in
          let r43 := Bit.add.with'.carry (pi_1 r42) x43 y43 in
          let r44 := Bit.add.with'.carry (pi_1 r43) x44 y44 in
          let r45 := Bit.add.with'.carry (pi_1 r44) x45 y45 in
          let r46 := Bit.add.with'.carry (pi_1 r45) x46 y46 in
          let r47 := Bit.add.with'.carry (pi_1 r46) x47 y47 in
          let r48 := Bit.add.with'.carry (pi_1 r47) x48 y48 in
          let r49 := Bit.add.with'.carry (pi_1 r48) x49 y49 in
          let r50 := Bit.add.with'.carry (pi_1 r49) x50 y50 in
          let r51 := Bit.add.with'.carry (pi_1 r50) x51 y51 in
          let r52 := Bit.add.with'.carry (pi_1 r51) x52 y52 in
          let r53 := Bit.add.with'.carry (pi_1 r52) x53 y53 in
          let r54 := Bit.add.with'.carry (pi_1 r53) x54 y54 in
          let r55 := Bit.add.with'.carry (pi_1 r54) x55 y55 in
          let r56 := Bit.add.with'.carry (pi_1 r55) x56 y56 in
          let r57 := Bit.add.with'.carry (pi_1 r56) x57 y57 in
          let r58 := Bit.add.with'.carry (pi_1 r57) x58 y58 in
          let r59 := Bit.add.with'.carry (pi_1 r58) x59 y59 in
          let r60 := Bit.add.with'.carry (pi_1 r59) x60 y60 in
          let r61 := Bit.add.with'.carry (pi_1 r60) x61 y61 in
          let r62 := Bit.add.with'.carry (pi_1 r61) x62 y62 in
          let r63 := Bit.add.with'.carry (pi_1 r62) x63 y63 in
          (pi_1 r63,
            I64.introduction
              (Byte.introduction
                (pi_2 r63) (pi_2 r62) (pi_2 r61) (pi_2 r60)
                (pi_2 r59) (pi_2 r58) (pi_2 r57) (pi_2 r56))
              (Byte.introduction
                (pi_2 r55) (pi_2 r54) (pi_2 r53) (pi_2 r52)
                (pi_2 r51) (pi_2 r50) (pi_2 r49) (pi_2 r48))
              (Byte.introduction
                (pi_2 r47) (pi_2 r46) (pi_2 r45) (pi_2 r44)
                (pi_2 r43) (pi_2 r42) (pi_2 r41) (pi_2 r40))
              (Byte.introduction
                (pi_2 r39) (pi_2 r38) (pi_2 r37) (pi_2 r36)
                (pi_2 r35) (pi_2 r34) (pi_2 r33) (pi_2 r32))
              (Byte.introduction
                (pi_2 r31) (pi_2 r30) (pi_2 r29) (pi_2 r28)
                (pi_2 r27) (pi_2 r26) (pi_2 r25) (pi_2 r24))
              (Byte.introduction
                (pi_2 r23) (pi_2 r22) (pi_2 r21) (pi_2 r20)
                (pi_2 r19) (pi_2 r18) (pi_2 r17) (pi_2 r16))
              (Byte.introduction
                (pi_2 r15) (pi_2 r14) (pi_2 r13) (pi_2 r12)
                (pi_2 r11) (pi_2 r10) (pi_2 r9) (pi_2 r8))
              (Byte.introduction
                (pi_2 r7) (pi_2 r6) (pi_2 r5) (pi_2 r4)
                (pi_2 r3) (pi_2 r2) (pi_2 r1) (pi_2 r0)))
      end
  end%prod.

(* The overflow flag and the sum of [x + y]: the flag is set when [x] and [y]
 * have the same sign and the sum the other, the true sum lying past
 * -9223372036854775808 or 9223372036854775807.
 *)
(* I64.add.with'.overflow *)
(* [I64 -> I64 -> Product Bit I64] *)
Definition overflow := fun (x : I64) (y : I64) .
  let flag :=
    Bit.and
      (Bit.flip (Bit.xor (bit.sign x) (bit.sign y)))
      (Bit.xor (bit.sign (pi_2 (add.with'.carry 0 x y))%prod) (bit.sign x)) in
  (flag, pi_2 (add.with'.carry 0 x y))%prod.

End with'. (* I64.add.with' *)

End add. (* I64.add *)

(* I64.add *)
(* [I64 -> I64 -> I64] *)
Definition add := fun (x : I64) (y : I64) . (pi_2 (add.with'.carry 0 x y))%prod.

Notation "x + y" := (add x y) (only parsing)
  : principia_i64_scope.

Module sub. (* I64.sub *)

Module with'. (* I64.sub.with' *)

(* The borrow out and the difference of [x - y - borrowed], the borrow
 * rippling up as the carry does in [add.with'.carry].
 *)
(* I64.sub.with'.borrow *)
(* [Bit -> I64 -> I64 -> Product Bit I64] *)
Definition borrow := fun (borrowed : Bit) (x : I64) (y : I64) .
  match x with
  | I64.introduction (Byte.introduction x63 x62 x61 x60 x59 x58 x57 x56)
      (Byte.introduction x55 x54 x53 x52 x51 x50 x49 x48)
      (Byte.introduction x47 x46 x45 x44 x43 x42 x41 x40)
      (Byte.introduction x39 x38 x37 x36 x35 x34 x33 x32)
      (Byte.introduction x31 x30 x29 x28 x27 x26 x25 x24)
      (Byte.introduction x23 x22 x21 x20 x19 x18 x17 x16)
      (Byte.introduction x15 x14 x13 x12 x11 x10 x9 x8)
      (Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0) =>
      match y with
      | I64.introduction (Byte.introduction y63 y62 y61 y60 y59 y58 y57 y56)
          (Byte.introduction y55 y54 y53 y52 y51 y50 y49 y48)
          (Byte.introduction y47 y46 y45 y44 y43 y42 y41 y40)
          (Byte.introduction y39 y38 y37 y36 y35 y34 y33 y32)
          (Byte.introduction y31 y30 y29 y28 y27 y26 y25 y24)
          (Byte.introduction y23 y22 y21 y20 y19 y18 y17 y16)
          (Byte.introduction y15 y14 y13 y12 y11 y10 y9 y8)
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
          let r16 := Bit.sub.with'.borrow (pi_1 r15) x16 y16 in
          let r17 := Bit.sub.with'.borrow (pi_1 r16) x17 y17 in
          let r18 := Bit.sub.with'.borrow (pi_1 r17) x18 y18 in
          let r19 := Bit.sub.with'.borrow (pi_1 r18) x19 y19 in
          let r20 := Bit.sub.with'.borrow (pi_1 r19) x20 y20 in
          let r21 := Bit.sub.with'.borrow (pi_1 r20) x21 y21 in
          let r22 := Bit.sub.with'.borrow (pi_1 r21) x22 y22 in
          let r23 := Bit.sub.with'.borrow (pi_1 r22) x23 y23 in
          let r24 := Bit.sub.with'.borrow (pi_1 r23) x24 y24 in
          let r25 := Bit.sub.with'.borrow (pi_1 r24) x25 y25 in
          let r26 := Bit.sub.with'.borrow (pi_1 r25) x26 y26 in
          let r27 := Bit.sub.with'.borrow (pi_1 r26) x27 y27 in
          let r28 := Bit.sub.with'.borrow (pi_1 r27) x28 y28 in
          let r29 := Bit.sub.with'.borrow (pi_1 r28) x29 y29 in
          let r30 := Bit.sub.with'.borrow (pi_1 r29) x30 y30 in
          let r31 := Bit.sub.with'.borrow (pi_1 r30) x31 y31 in
          let r32 := Bit.sub.with'.borrow (pi_1 r31) x32 y32 in
          let r33 := Bit.sub.with'.borrow (pi_1 r32) x33 y33 in
          let r34 := Bit.sub.with'.borrow (pi_1 r33) x34 y34 in
          let r35 := Bit.sub.with'.borrow (pi_1 r34) x35 y35 in
          let r36 := Bit.sub.with'.borrow (pi_1 r35) x36 y36 in
          let r37 := Bit.sub.with'.borrow (pi_1 r36) x37 y37 in
          let r38 := Bit.sub.with'.borrow (pi_1 r37) x38 y38 in
          let r39 := Bit.sub.with'.borrow (pi_1 r38) x39 y39 in
          let r40 := Bit.sub.with'.borrow (pi_1 r39) x40 y40 in
          let r41 := Bit.sub.with'.borrow (pi_1 r40) x41 y41 in
          let r42 := Bit.sub.with'.borrow (pi_1 r41) x42 y42 in
          let r43 := Bit.sub.with'.borrow (pi_1 r42) x43 y43 in
          let r44 := Bit.sub.with'.borrow (pi_1 r43) x44 y44 in
          let r45 := Bit.sub.with'.borrow (pi_1 r44) x45 y45 in
          let r46 := Bit.sub.with'.borrow (pi_1 r45) x46 y46 in
          let r47 := Bit.sub.with'.borrow (pi_1 r46) x47 y47 in
          let r48 := Bit.sub.with'.borrow (pi_1 r47) x48 y48 in
          let r49 := Bit.sub.with'.borrow (pi_1 r48) x49 y49 in
          let r50 := Bit.sub.with'.borrow (pi_1 r49) x50 y50 in
          let r51 := Bit.sub.with'.borrow (pi_1 r50) x51 y51 in
          let r52 := Bit.sub.with'.borrow (pi_1 r51) x52 y52 in
          let r53 := Bit.sub.with'.borrow (pi_1 r52) x53 y53 in
          let r54 := Bit.sub.with'.borrow (pi_1 r53) x54 y54 in
          let r55 := Bit.sub.with'.borrow (pi_1 r54) x55 y55 in
          let r56 := Bit.sub.with'.borrow (pi_1 r55) x56 y56 in
          let r57 := Bit.sub.with'.borrow (pi_1 r56) x57 y57 in
          let r58 := Bit.sub.with'.borrow (pi_1 r57) x58 y58 in
          let r59 := Bit.sub.with'.borrow (pi_1 r58) x59 y59 in
          let r60 := Bit.sub.with'.borrow (pi_1 r59) x60 y60 in
          let r61 := Bit.sub.with'.borrow (pi_1 r60) x61 y61 in
          let r62 := Bit.sub.with'.borrow (pi_1 r61) x62 y62 in
          let r63 := Bit.sub.with'.borrow (pi_1 r62) x63 y63 in
          (pi_1 r63,
            I64.introduction
              (Byte.introduction
                (pi_2 r63) (pi_2 r62) (pi_2 r61) (pi_2 r60)
                (pi_2 r59) (pi_2 r58) (pi_2 r57) (pi_2 r56))
              (Byte.introduction
                (pi_2 r55) (pi_2 r54) (pi_2 r53) (pi_2 r52)
                (pi_2 r51) (pi_2 r50) (pi_2 r49) (pi_2 r48))
              (Byte.introduction
                (pi_2 r47) (pi_2 r46) (pi_2 r45) (pi_2 r44)
                (pi_2 r43) (pi_2 r42) (pi_2 r41) (pi_2 r40))
              (Byte.introduction
                (pi_2 r39) (pi_2 r38) (pi_2 r37) (pi_2 r36)
                (pi_2 r35) (pi_2 r34) (pi_2 r33) (pi_2 r32))
              (Byte.introduction
                (pi_2 r31) (pi_2 r30) (pi_2 r29) (pi_2 r28)
                (pi_2 r27) (pi_2 r26) (pi_2 r25) (pi_2 r24))
              (Byte.introduction
                (pi_2 r23) (pi_2 r22) (pi_2 r21) (pi_2 r20)
                (pi_2 r19) (pi_2 r18) (pi_2 r17) (pi_2 r16))
              (Byte.introduction
                (pi_2 r15) (pi_2 r14) (pi_2 r13) (pi_2 r12)
                (pi_2 r11) (pi_2 r10) (pi_2 r9) (pi_2 r8))
              (Byte.introduction
                (pi_2 r7) (pi_2 r6) (pi_2 r5) (pi_2 r4)
                (pi_2 r3) (pi_2 r2) (pi_2 r1) (pi_2 r0)))
      end
  end%prod.

(* The overflow flag and the difference of [x - y]: the flag is set when [x]
 * and [y] have different signs and the difference has the sign of [y], the
 * true difference lying past -9223372036854775808 or 9223372036854775807.
 *)
(* I64.sub.with'.overflow *)
(* [I64 -> I64 -> Product Bit I64] *)
Definition overflow := fun (x : I64) (y : I64) .
  let flag :=
    Bit.and
      (Bit.xor (bit.sign x) (bit.sign y))
      (Bit.xor (bit.sign (pi_2 (sub.with'.borrow 0 x y))%prod) (bit.sign x)) in
  (flag, pi_2 (sub.with'.borrow 0 x y))%prod.

End with'. (* I64.sub.with' *)

End sub. (* I64.sub *)

(* I64.sub *)
(* [I64 -> I64 -> I64] *)
Definition sub := fun (x : I64) (y : I64) . (pi_2 (sub.with'.borrow 0 x y))%prod.

Notation "x - y" := (sub x y) (only parsing)
  : principia_i64_scope.

(* [x] taken from [Zero], wrapping. *)
(* I64.negate *)
(* [I64 -> I64] *)
Definition negate := fun (x : I64) . sub Zero x.

(* Also what makes the minus of a negative literal parse: [Literal.Signed]
 * lets [convert.from.numeral] receive a sign but puts none in the grammar.
 *)
Notation "- x" := (negate x)
  (at level 35, right associativity, only parsing)
  : principia_i64_scope.

(* [y]'s bits from the most significant, each step doubling the product so
 * far and adding [x] for a 1, all modulo 18446744073709551616.
 *)
(* I64.mul *)
(* [I64 -> I64 -> I64] *)
Definition mul := fun (x : I64) (y : I64) .
  let step := fun (p : I64) (b : Bit) .
    add (shift.left p 1%nat0_fast)
      match b with
      | 0%bit => Zero
      | 1%bit => x
      end in
  match y with
  | I64.introduction (Byte.introduction y63 y62 y61 y60 y59 y58 y57 y56)
      (Byte.introduction y55 y54 y53 y52 y51 y50 y49 y48)
      (Byte.introduction y47 y46 y45 y44 y43 y42 y41 y40)
      (Byte.introduction y39 y38 y37 y36 y35 y34 y33 y32)
      (Byte.introduction y31 y30 y29 y28 y27 y26 y25 y24)
      (Byte.introduction y23 y22 y21 y20 y19 y18 y17 y16)
      (Byte.introduction y15 y14 y13 y12 y11 y10 y9 y8)
      (Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0) =>
      step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step
        (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step
        (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step
        (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step
        (step (step (step Zero y63) y62) y61) y60) y59) y58) y57) y56) y55) y54) y53) y52) y51) y50)
        y49) y48) y47) y46) y45) y44) y43) y42) y41) y40) y39) y38) y37) y36) y35) y34) y33) y32)
        y31) y30) y29) y28) y27) y26) y25) y24) y23) y22) y21) y20) y19) y18) y17) y16) y15) y14)
        y13) y12) y11) y10) y9) y8) y7) y6) y5) y4) y3) y2) y1) y0
  end.

Notation "x * y" := (mul x y) (only parsing)
  : principia_i64_scope.

Module convert. (* I64.convert *)

Module into. (* I64.convert.into *)

Module word. (* I64.convert.into.word *)

(* The bits of [x] as a [Word.W64], the same eight bytes. *)
(* I64.convert.into.word.w64 *)
(* [I64 -> Word.W64] *)
Definition w64 := fun (x : I64) .
  match x with
  | I64.introduction b7 b6 b5 b4 b3 b2 b1 b0 => Word.W64.introduction b7 b6 b5 b4 b3 b2 b1 b0
  end.

End word. (* I64.convert.into.word *)

Module bin. (* I64.convert.into.bin *)

(* The value in two's complement: the unsigned value, less 18446744073709551616
 * when the sign bit is set.
 *)
(* I64.convert.into.bin.signed *)
(* [I64 -> Bin.Signed] *)
Definition signed := fun (x : I64) .
  Bin.Signed.sub.nat0.fast
    (reinterpret.unsigned x) (modulus * Bit.convert.into.nat0.fast (bit.sign x))%nat0_fast.

End bin. (* I64.convert.into.bin *)

(* [x] as a literal, in decimal; zero prints as [0], not [-0]. *)
(* I64.convert.into.numeral *)
(* [I64 -> Literal.Signed] *)
Definition numeral := fun (x : I64) .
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

End into. (* I64.convert.into *)

Module from. (* I64.convert.from *)

Module word. (* I64.convert.from.word *)

(* The bits of [w] read as a number. *)
(* I64.convert.from.word.w64 *)
(* [Word.W64 -> I64] *)
Definition w64 := fun (w : Word.W64) .
  match w with
  | Word.W64.introduction b7 b6 b5 b4 b3 b2 b1 b0 => I64.introduction b7 b6 b5 b4 b3 b2 b1 b0
  end.

End word. (* I64.convert.from.word *)

Module nat. (* I64.convert.from.nat *)

(* The bit pattern of [p] modulo 18446744073709551616, its bits appended from
 * the most significant.
 *)
(* I64.convert.from.nat.fast *)
(* [Nat.Fast -> I64] *)
Fixpoint fast (p : Nat.Fast) : I64 :=
  match p with
  | Nat.Fast.Unity   => One
  | (p' :: 0)%nat_fast => append.bit 0 (fast p')
  | (p' :: 1)%nat_fast => append.bit 1 (fast p')
  end.

End nat. (* I64.convert.from.nat *)

Module nat0. (* I64.convert.from.nat0 *)

(* I64.convert.from.nat0.fast *)
(* [Nat0.Fast -> I64] *)
Definition fast := fun (n : Nat0.Fast) .
  match n with
  | Nat0.Fast.Zero       => Zero
  | Nat0.Fast.Positive p => convert.from.nat.fast p
  end.

End nat0. (* I64.convert.from.nat0 *)

Module bin. (* I64.convert.from.bin *)

(* [z] modulo 18446744073709551616 into the range -9223372036854775808 to
 * 9223372036854775807: its positive part less its negative part, wrapping.
 *)
(* I64.convert.from.bin.signed *)
(* [Bin.Signed -> I64] *)
Definition signed := fun (z : Bin.Signed) .
  add (convert.from.nat0.fast (Bin.Signed.ramp z)) (negate (convert.from.nat0.fast (Bin.Signed.ramp (Bin.Signed.negate z)))).

End bin. (* I64.convert.from.bin *)

(* A literal of -9223372036854775808 to 9223372036854775807, in decimal or
 * hexadecimal, read in binary; any wider is refused.
 *)
(* I64.convert.from.numeral *)
(* [Literal.Signed -> Option I64] *)
Definition numeral := fun (s : Literal.Signed) .
  let positive := fun (v : Nat0.Fast) .
    match Nat0.Fast.compare v
      111111111111111111111111111111111111111111111111111111111111111%nat0_fast with
    | Comparison.Less    => Some (convert.from.nat0.fast v)
    | Comparison.Equal   => Some (convert.from.nat0.fast v)
    | Comparison.Greater => None
    end in
  let negative := fun (v : Nat0.Fast) .
    match Nat0.Fast.compare v
      1000000000000000000000000000000000000000000000000000000000000000%nat0_fast with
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

End from. (* I64.convert.from *)

End convert. (* I64.convert *)

(* From here to the end of the module an [I64] stands where a [Bin.Signed] is
 * expected, read as its value; the conversion is printed.
 *)
Local Coercion convert.into.bin.signed : T >-> Bin.Signed.
Add Printing Coercion convert.into.bin.signed.

Module mul. (* I64.mul *)

Module with'. (* I64.mul.with' *)

(* The flag and the wrapped product: the flag is set when the product of the
 * signed values lies outside the range, below [Min] or above [Max].
 *)
(* I64.mul.with'.overflow *)
(* [I64 -> I64 -> Product Bit I64] *)
Definition overflow := fun (x : I64) (y : I64) .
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

End with'. (* I64.mul.with' *)

End mul. (* I64.mul *)

(* The quotient through [Bin.Signed], toward zero, [None] when [y] is zero.
 * [Bin.Signed.divide] takes a positive divisor, so the divisor's sign is
 * matched here; -9223372036854775808 (-2^63) over -1 wraps to itself.
 *)
(* I64.divide *)
(* [I64 -> I64 -> Option I64] *)
Definition divide := fun (x : I64) (y : I64) .
  match convert.into.bin.signed y with
  | Bin.Signed.Negative d => Some (convert.from.bin.signed (Bin.Signed.negate (x /. d)%b))
  | Bin.Signed.Zero       => None
  | Bin.Signed.Positive d => Some (convert.from.bin.signed (x /. d)%b)
  end.

Notation "x /. y" := (divide x y) (only parsing)
  : principia_i64_scope.

(* I64.LessThan *)
(* [I64 -> I64 -> Prop] *)
Definition LessThan := fun (x : I64) (y : I64) . (convert.into.bin.signed x < convert.into.bin.signed y)%b.

Notation "x < y" := (LessThan x y) (only parsing)
  : principia_i64_scope.

(* I64.LessThanOrEqualTo *)
(* [I64 -> I64 -> Prop] *)
Definition LessThanOrEqualTo := Closure.Reflexive LessThan.

Notation "x <= y" := (LessThanOrEqualTo x y) (only parsing)
  : principia_i64_scope.

Notation "x > y" := (LessThan y x) (only parsing)
  : principia_i64_scope.
Notation "x >= y" := (LessThanOrEqualTo y x) (only parsing)
  : principia_i64_scope.

Notation "'(<)'" := LessThan (only parsing)
  : principia_i64_scope.
Notation "'(<=)'" := LessThanOrEqualTo (only parsing)
  : principia_i64_scope.

(* I64.compare *)
(* [I64 -> I64 -> Comparison] *)
Definition compare := fun (x : I64) (y : I64) . Bin.Signed.compare (convert.into.bin.signed x) (convert.into.bin.signed y).

(* [I64 -> I64 -> Bool] *)
Abbreviation equal_to := (Ordered.equal_to compare).

(* [I64 -> I64 -> Bool] *)
Abbreviation less_than_or_equal_to := (Ordered.less_than_or_equal_to compare).

(* [I64 -> I64 -> Bool] *)
Abbreviation less_than := (Ordered.less_than compare).

(* [I64 -> I64 -> Bool] *)
Abbreviation greater_than_or_equal_to := (Ordered.greater_than_or_equal_to compare).

(* [I64 -> I64 -> Bool] *)
Abbreviation greater_than := (Ordered.greater_than compare).

(* [I64 -> I64 -> I64] *)
Abbreviation min := (Ordered.min compare).

(* [I64 -> I64 -> I64] *)
Abbreviation max := (Ordered.max compare).

Local Open Scope principia_i64_scope.

Module reinterpretation. (* I64.reinterpretation *)

(* I64.reinterpretation.zero *)
Theorem zero : reinterpret.unsigned Zero = 0%nat0_fast.
Proof.
  quod idem est.
Qed.

(* I64.reinterpretation.one *)
Theorem one : reinterpret.unsigned One = 1%nat0_fast.
Proof.
  quod idem est.
Qed.

(* I64.reinterpretation.boundedness *)
Theorem boundedness : forall (x : I64), (reinterpret.unsigned x < modulus)%nat0_fast.
Proof.
  intros x.
  match &x with | introduction xb7 xb6 xb5 xb4 xb3 xb2 xb1 xb0 end.
  match &xb7 with | introduction x63 x62 x61 x60 x59 x58 x57 x56 end.
  match &xb6 with | introduction x55 x54 x53 x52 x51 x50 x49 x48 end.
  match &xb5 with | introduction x47 x46 x45 x44 x43 x42 x41 x40 end.
  match &xb4 with | introduction x39 x38 x37 x36 x35 x34 x33 x32 end.
  match &xb3 with | introduction x31 x30 x29 x28 x27 x26 x25 x24 end.
  match &xb2 with | introduction x23 x22 x21 x20 x19 x18 x17 x16 end.
  match &xb1 with | introduction x15 x14 x13 x12 x11 x10 x9 x8 end.
  match &xb0 with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  simpl reinterpret.unsigned in |- *.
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
    (Bit.conversion.binary.boundedness.propagation _ _ _
    (Bit.conversion.binary.boundedness.propagation _ _ _
    (Bit.conversion.binary.boundedness.propagation _ _ _
    (Bit.conversion.binary.boundedness &x63)
    ))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).
Qed.

(* I64.reinterpretation.injectivity *)
Theorem injectivity
  : forall {x : I64} {y : I64}, reinterpret.unsigned x = reinterpret.unsigned y -> x = y.
Proof.
  intros x y e.
  match &x with | introduction xb7 xb6 xb5 xb4 xb3 xb2 xb1 xb0 end.
  match &xb7 with | introduction x63 x62 x61 x60 x59 x58 x57 x56 end.
  match &xb6 with | introduction x55 x54 x53 x52 x51 x50 x49 x48 end.
  match &xb5 with | introduction x47 x46 x45 x44 x43 x42 x41 x40 end.
  match &xb4 with | introduction x39 x38 x37 x36 x35 x34 x33 x32 end.
  match &xb3 with | introduction x31 x30 x29 x28 x27 x26 x25 x24 end.
  match &xb2 with | introduction x23 x22 x21 x20 x19 x18 x17 x16 end.
  match &xb1 with | introduction x15 x14 x13 x12 x11 x10 x9 x8 end.
  match &xb0 with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction yb7 yb6 yb5 yb4 yb3 yb2 yb1 yb0 end.
  match &yb7 with | introduction y63 y62 y61 y60 y59 y58 y57 y56 end.
  match &yb6 with | introduction y55 y54 y53 y52 y51 y50 y49 y48 end.
  match &yb5 with | introduction y47 y46 y45 y44 y43 y42 y41 y40 end.
  match &yb4 with | introduction y39 y38 y37 y36 y35 y34 y33 y32 end.
  match &yb3 with | introduction y31 y30 y29 y28 y27 y26 y25 y24 end.
  match &yb2 with | introduction y23 y22 y21 y20 y19 y18 y17 y16 end.
  match &yb1 with | introduction y15 y14 y13 y12 y11 y10 y9 y8 end.
  match &yb0 with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  simpl reinterpret.unsigned in &e.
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
  match (Bit.conversion.binary.halving.injectivity &e15) with | e16 b15 end.
  match (Bit.conversion.binary.halving.injectivity &e16) with | e17 b16 end.
  match (Bit.conversion.binary.halving.injectivity &e17) with | e18 b17 end.
  match (Bit.conversion.binary.halving.injectivity &e18) with | e19 b18 end.
  match (Bit.conversion.binary.halving.injectivity &e19) with | e20 b19 end.
  match (Bit.conversion.binary.halving.injectivity &e20) with | e21 b20 end.
  match (Bit.conversion.binary.halving.injectivity &e21) with | e22 b21 end.
  match (Bit.conversion.binary.halving.injectivity &e22) with | e23 b22 end.
  match (Bit.conversion.binary.halving.injectivity &e23) with | e24 b23 end.
  match (Bit.conversion.binary.halving.injectivity &e24) with | e25 b24 end.
  match (Bit.conversion.binary.halving.injectivity &e25) with | e26 b25 end.
  match (Bit.conversion.binary.halving.injectivity &e26) with | e27 b26 end.
  match (Bit.conversion.binary.halving.injectivity &e27) with | e28 b27 end.
  match (Bit.conversion.binary.halving.injectivity &e28) with | e29 b28 end.
  match (Bit.conversion.binary.halving.injectivity &e29) with | e30 b29 end.
  match (Bit.conversion.binary.halving.injectivity &e30) with | e31 b30 end.
  match (Bit.conversion.binary.halving.injectivity &e31) with | e32 b31 end.
  match (Bit.conversion.binary.halving.injectivity &e32) with | e33 b32 end.
  match (Bit.conversion.binary.halving.injectivity &e33) with | e34 b33 end.
  match (Bit.conversion.binary.halving.injectivity &e34) with | e35 b34 end.
  match (Bit.conversion.binary.halving.injectivity &e35) with | e36 b35 end.
  match (Bit.conversion.binary.halving.injectivity &e36) with | e37 b36 end.
  match (Bit.conversion.binary.halving.injectivity &e37) with | e38 b37 end.
  match (Bit.conversion.binary.halving.injectivity &e38) with | e39 b38 end.
  match (Bit.conversion.binary.halving.injectivity &e39) with | e40 b39 end.
  match (Bit.conversion.binary.halving.injectivity &e40) with | e41 b40 end.
  match (Bit.conversion.binary.halving.injectivity &e41) with | e42 b41 end.
  match (Bit.conversion.binary.halving.injectivity &e42) with | e43 b42 end.
  match (Bit.conversion.binary.halving.injectivity &e43) with | e44 b43 end.
  match (Bit.conversion.binary.halving.injectivity &e44) with | e45 b44 end.
  match (Bit.conversion.binary.halving.injectivity &e45) with | e46 b45 end.
  match (Bit.conversion.binary.halving.injectivity &e46) with | e47 b46 end.
  match (Bit.conversion.binary.halving.injectivity &e47) with | e48 b47 end.
  match (Bit.conversion.binary.halving.injectivity &e48) with | e49 b48 end.
  match (Bit.conversion.binary.halving.injectivity &e49) with | e50 b49 end.
  match (Bit.conversion.binary.halving.injectivity &e50) with | e51 b50 end.
  match (Bit.conversion.binary.halving.injectivity &e51) with | e52 b51 end.
  match (Bit.conversion.binary.halving.injectivity &e52) with | e53 b52 end.
  match (Bit.conversion.binary.halving.injectivity &e53) with | e54 b53 end.
  match (Bit.conversion.binary.halving.injectivity &e54) with | e55 b54 end.
  match (Bit.conversion.binary.halving.injectivity &e55) with | e56 b55 end.
  match (Bit.conversion.binary.halving.injectivity &e56) with | e57 b56 end.
  match (Bit.conversion.binary.halving.injectivity &e57) with | e58 b57 end.
  match (Bit.conversion.binary.halving.injectivity &e58) with | e59 b58 end.
  match (Bit.conversion.binary.halving.injectivity &e59) with | e60 b59 end.
  match (Bit.conversion.binary.halving.injectivity &e60) with | e61 b60 end.
  match (Bit.conversion.binary.halving.injectivity &e61) with | e62 b61 end.
  match (Bit.conversion.binary.halving.injectivity &e62) with | e63 b62 end.
  leibniz
    &b0, &b1, &b2, &b3, &b4, &b5, &b6, &b7, &b8, &b9, &b10, &b11, &b12, &b13, &b14, &b15, &b16,
    &b17, &b18, &b19, &b20, &b21, &b22, &b23, &b24, &b25, &b26, &b27, &b28, &b29, &b30, &b31, &b32,
    &b33, &b34, &b35, &b36, &b37, &b38, &b39, &b40, &b41, &b42, &b43, &b44, &b45, &b46, &b47, &b48,
    &b49, &b50, &b51, &b52, &b53, &b54, &b55, &b56, &b57, &b58, &b59, &b60, &b61, &b62,
    (Bit.conversion.binary.injectivity &e63)
    in |- *.
  quod idem est.
Qed.

(* The numbers are added place by place from the most significant, each
 * place one [Bit.conversion.binary.carry.propagation] around the places
 * above it.
 *)
(* I64.reinterpretation.carry *)
Theorem carry
  : forall (carry : Bit) (x : I64) (y : I64),
      (Bit.convert.into.nat0.fast carry + reinterpret.unsigned x + reinterpret.unsigned y
        = modulus * Bit.convert.into.nat0.fast (pi_1 (add.with'.carry carry x y))%prod
          + reinterpret.unsigned (pi_2 (add.with'.carry carry x y))%prod)%nat0_fast.
Proof.
  intros carry x y.
  match &x with | introduction xb7 xb6 xb5 xb4 xb3 xb2 xb1 xb0 end.
  match &xb7 with | introduction x63 x62 x61 x60 x59 x58 x57 x56 end.
  match &xb6 with | introduction x55 x54 x53 x52 x51 x50 x49 x48 end.
  match &xb5 with | introduction x47 x46 x45 x44 x43 x42 x41 x40 end.
  match &xb4 with | introduction x39 x38 x37 x36 x35 x34 x33 x32 end.
  match &xb3 with | introduction x31 x30 x29 x28 x27 x26 x25 x24 end.
  match &xb2 with | introduction x23 x22 x21 x20 x19 x18 x17 x16 end.
  match &xb1 with | introduction x15 x14 x13 x12 x11 x10 x9 x8 end.
  match &xb0 with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction yb7 yb6 yb5 yb4 yb3 yb2 yb1 yb0 end.
  match &yb7 with | introduction y63 y62 y61 y60 y59 y58 y57 y56 end.
  match &yb6 with | introduction y55 y54 y53 y52 y51 y50 y49 y48 end.
  match &yb5 with | introduction y47 y46 y45 y44 y43 y42 y41 y40 end.
  match &yb4 with | introduction y39 y38 y37 y36 y35 y34 y33 y32 end.
  match &yb3 with | introduction y31 y30 y29 y28 y27 y26 y25 y24 end.
  match &yb2 with | introduction y23 y22 y21 y20 y19 y18 y17 y16 end.
  match &yb1 with | introduction y15 y14 y13 y12 y11 y10 y9 y8 end.
  match &yb0 with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  simpl reinterpret.unsigned, add.with'.carry in |- *.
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
    (Bit.conversion.binary.carry.propagation _ _ _ _ _ _ _ _
    (Bit.conversion.binary.carry.propagation _ _ _ _ _ _ _ _
    (Bit.conversion.binary.carry.propagation _ _ _ _ _ _ _ _
    (Bit.conversion.binary.carry _ &x63 &y63)
    ))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).
Qed.

(* I64.reinterpretation.borrow *)
Theorem borrow
  : forall (borrow : Bit) (x : I64) (y : I64),
      (reinterpret.unsigned x
        + modulus * Bit.convert.into.nat0.fast (pi_1 (sub.with'.borrow borrow x y))%prod
        = reinterpret.unsigned y + Bit.convert.into.nat0.fast borrow
          + reinterpret.unsigned (pi_2 (sub.with'.borrow borrow x y))%prod)%nat0_fast.
Proof.
  intros borrow x y.
  match &x with | introduction xb7 xb6 xb5 xb4 xb3 xb2 xb1 xb0 end.
  match &xb7 with | introduction x63 x62 x61 x60 x59 x58 x57 x56 end.
  match &xb6 with | introduction x55 x54 x53 x52 x51 x50 x49 x48 end.
  match &xb5 with | introduction x47 x46 x45 x44 x43 x42 x41 x40 end.
  match &xb4 with | introduction x39 x38 x37 x36 x35 x34 x33 x32 end.
  match &xb3 with | introduction x31 x30 x29 x28 x27 x26 x25 x24 end.
  match &xb2 with | introduction x23 x22 x21 x20 x19 x18 x17 x16 end.
  match &xb1 with | introduction x15 x14 x13 x12 x11 x10 x9 x8 end.
  match &xb0 with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction yb7 yb6 yb5 yb4 yb3 yb2 yb1 yb0 end.
  match &yb7 with | introduction y63 y62 y61 y60 y59 y58 y57 y56 end.
  match &yb6 with | introduction y55 y54 y53 y52 y51 y50 y49 y48 end.
  match &yb5 with | introduction y47 y46 y45 y44 y43 y42 y41 y40 end.
  match &yb4 with | introduction y39 y38 y37 y36 y35 y34 y33 y32 end.
  match &yb3 with | introduction y31 y30 y29 y28 y27 y26 y25 y24 end.
  match &yb2 with | introduction y23 y22 y21 y20 y19 y18 y17 y16 end.
  match &yb1 with | introduction y15 y14 y13 y12 y11 y10 y9 y8 end.
  match &yb0 with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  simpl reinterpret.unsigned, sub.with'.borrow in |- *.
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
    (Bit.conversion.binary.borrow.propagation _ _ _ _ _ _ _ _
    (Bit.conversion.binary.borrow.propagation _ _ _ _ _ _ _ _
    (Bit.conversion.binary.borrow.propagation _ _ _ _ _ _ _ _
    (Bit.conversion.binary.borrow _ &x63 &y63)
    ))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).
Qed.

(* I64.reinterpretation.addition *)
Theorem addition
  : forall (x : I64) (y : I64),
      (reinterpret.unsigned (x + y)%i64
        = (reinterpret.unsigned x + reinterpret.unsigned y) %. modulus)%nat0_fast.
Proof.
  intros x y.
  lemma witness
    : (Bit.convert.into.nat0.fast (pi_1 (add.with'.carry 0 &x &y))%prod * modulus
        + reinterpret.unsigned (&x + &y)%i64
        = reinterpret.unsigned &x + reinterpret.unsigned &y
      /\ reinterpret.unsigned (&x + &y)%i64 < modulus)%nat0_fast.
  {
    divide et impera.
    - simpl add in |- *.
      leibniz
        (Nat0.Fast.multiplication.commutativity
          (Bit.convert.into.nat0.fast (pi_1 (add.with'.carry 0 &x &y))%prod)
          modulus),
        <- (reinterpretation.carry 0 &x &y)
        in |- *.
      quod idem est.
    - ipso (reinterpretation.boundedness (&x + &y)).
  }
  match &witness with | sum below end.
  mutatis mutandis in &sum, &below |- *.
  match (Nat0.division.uniqueness _ _ _ _ (conjoin &sum, &below)) with | _ facto end.
  ipso &facto.
Qed.

(* I64.reinterpretation.subtraction *)
Theorem subtraction
  : forall (x : I64) (y : I64),
      ((reinterpret.unsigned (sub x y) + reinterpret.unsigned y) %. modulus
        = reinterpret.unsigned x)%nat0_fast.
Proof.
  intros x y.
  lemma witness
    : (Bit.convert.into.nat0.fast (pi_1 (sub.with'.borrow 0 &x &y))%prod * modulus
        + reinterpret.unsigned &x
        = reinterpret.unsigned (sub &x &y) + reinterpret.unsigned &y
      /\ reinterpret.unsigned &x < modulus)%nat0_fast.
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

(* I64.reinterpretation.negation *)
Theorem negation
  : forall (x : I64),
      ((reinterpret.unsigned (- x)%i64 + reinterpret.unsigned x) %. modulus
        = 0)%nat0_fast.
Proof.
  intros x.
  simpl negate in |- *.
  leibniz (reinterpretation.subtraction Zero &x), reinterpretation.zero in |- *.
  quod idem est.
Qed.

(* The bits of [x] and then [b] read from the most significant: [b] goes in
 * below and the highest bit falls out, one
 * [Bit.conversion.binary.appending.propagation] per place.
 *)
(* I64.reinterpretation.appending *)
Theorem appending
  : forall (b : Bit) (x : I64),
      (reinterpret.unsigned (append.bit b x)
        = (10 * reinterpret.unsigned x + Bit.convert.into.nat0.fast b) %. modulus)%nat0_fast.
Proof.
  intros b x.
  match &x with | introduction xb7 xb6 xb5 xb4 xb3 xb2 xb1 xb0 end.
  match &xb7 with | introduction x63 x62 x61 x60 x59 x58 x57 x56 end.
  match &xb6 with | introduction x55 x54 x53 x52 x51 x50 x49 x48 end.
  match &xb5 with | introduction x47 x46 x45 x44 x43 x42 x41 x40 end.
  match &xb4 with | introduction x39 x38 x37 x36 x35 x34 x33 x32 end.
  match &xb3 with | introduction x31 x30 x29 x28 x27 x26 x25 x24 end.
  match &xb2 with | introduction x23 x22 x21 x20 x19 x18 x17 x16 end.
  match &xb1 with | introduction x15 x14 x13 x12 x11 x10 x9 x8 end.
  match &xb0 with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  lemma witness
    : (Bit.convert.into.nat0.fast &x63 * modulus
        + reinterpret.unsigned
            (append.bit &b
              (I64.introduction (Byte.introduction &x63 &x62 &x61 &x60 &x59 &x58 &x57 &x56)
                (Byte.introduction &x55 &x54 &x53 &x52 &x51 &x50 &x49 &x48)
                (Byte.introduction &x47 &x46 &x45 &x44 &x43 &x42 &x41 &x40)
                (Byte.introduction &x39 &x38 &x37 &x36 &x35 &x34 &x33 &x32)
                (Byte.introduction &x31 &x30 &x29 &x28 &x27 &x26 &x25 &x24)
                (Byte.introduction &x23 &x22 &x21 &x20 &x19 &x18 &x17 &x16)
                (Byte.introduction &x15 &x14 &x13 &x12 &x11 &x10 &x9 &x8)
                (Byte.introduction &x7 &x6 &x5 &x4 &x3 &x2 &x1 &x0)))
        = 10
            * reinterpret.unsigned
                (I64.introduction (Byte.introduction &x63 &x62 &x61 &x60 &x59 &x58 &x57 &x56)
                  (Byte.introduction &x55 &x54 &x53 &x52 &x51 &x50 &x49 &x48)
                  (Byte.introduction &x47 &x46 &x45 &x44 &x43 &x42 &x41 &x40)
                  (Byte.introduction &x39 &x38 &x37 &x36 &x35 &x34 &x33 &x32)
                  (Byte.introduction &x31 &x30 &x29 &x28 &x27 &x26 &x25 &x24)
                  (Byte.introduction &x23 &x22 &x21 &x20 &x19 &x18 &x17 &x16)
                  (Byte.introduction &x15 &x14 &x13 &x12 &x11 &x10 &x9 &x8)
                  (Byte.introduction &x7 &x6 &x5 &x4 &x3 &x2 &x1 &x0))
          + Bit.convert.into.nat0.fast &b
      /\ reinterpret.unsigned
          (append.bit &b
            (I64.introduction (Byte.introduction &x63 &x62 &x61 &x60 &x59 &x58 &x57 &x56)
              (Byte.introduction &x55 &x54 &x53 &x52 &x51 &x50 &x49 &x48)
              (Byte.introduction &x47 &x46 &x45 &x44 &x43 &x42 &x41 &x40)
              (Byte.introduction &x39 &x38 &x37 &x36 &x35 &x34 &x33 &x32)
              (Byte.introduction &x31 &x30 &x29 &x28 &x27 &x26 &x25 &x24)
              (Byte.introduction &x23 &x22 &x21 &x20 &x19 &x18 &x17 &x16)
              (Byte.introduction &x15 &x14 &x13 &x12 &x11 &x10 &x9 &x8)
              (Byte.introduction &x7 &x6 &x5 &x4 &x3 &x2 &x1 &x0)))
        < modulus)%nat0_fast.
  {
    divide et impera.
    - lemma top
        : (Bit.convert.into.nat0.fast &x63 = Bit.convert.into.nat0.fast &x63 * 1 + 0)%nat0_fast.
      {
        match (Nat0.Fast.addition.identity (Bit.convert.into.nat0.fast &x63 * 1)%nat0_fast)
        with | _ sum end.
        match (Nat0.Fast.multiplication.identity (Bit.convert.into.nat0.fast &x63))
        with | _ product end.
        leibniz &sum, &product in |- *.
        quod idem est.
      }
      simpl reinterpret.unsigned, append.bit in |- *.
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
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x15
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x16
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x17
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x18
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x19
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x20
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x21
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x22
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x23
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x24
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x25
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x26
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x27
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x28
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x29
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x30
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x31
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x32
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x33
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x34
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x35
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x36
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x37
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x38
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x39
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x40
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x41
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x42
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x43
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x44
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x45
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x46
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x47
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x48
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x49
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x50
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x51
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x52
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x53
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x54
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x55
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x56
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x57
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x58
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x59
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x60
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x61
          (Bit.conversion.binary.appending.propagation _ _ _ _ &x62
          &top))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).
    - ipso
        (reinterpretation.boundedness
          (append.bit &b
            (I64.introduction (Byte.introduction &x63 &x62 &x61 &x60 &x59 &x58 &x57 &x56)
              (Byte.introduction &x55 &x54 &x53 &x52 &x51 &x50 &x49 &x48)
              (Byte.introduction &x47 &x46 &x45 &x44 &x43 &x42 &x41 &x40)
              (Byte.introduction &x39 &x38 &x37 &x36 &x35 &x34 &x33 &x32)
              (Byte.introduction &x31 &x30 &x29 &x28 &x27 &x26 &x25 &x24)
              (Byte.introduction &x23 &x22 &x21 &x20 &x19 &x18 &x17 &x16)
              (Byte.introduction &x15 &x14 &x13 &x12 &x11 &x10 &x9 &x8)
              (Byte.introduction &x7 &x6 &x5 &x4 &x3 &x2 &x1 &x0)))).
  }
  match &witness with | sum below end.
  mutatis mutandis in &sum, &below |- *.
  match (Nat0.division.uniqueness _ _ _ _ (conjoin &sum, &below)) with | _ facto end.
  ipso &facto.
Qed.

(* I64.reinterpretation.reduction *)
Theorem reduction
  : forall (n : Nat0.Fast),
      reinterpret.unsigned (convert.from.nat0.fast n) = (n %. modulus)%nat0_fast.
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
        (reinterpretation.appending 0 (convert.from.nat.fast &p')),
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
        (reinterpretation.appending 1 (convert.from.nat.fast &p')),
        &IH,
        (&absorption (Nat0.Fast.Positive &p') (Bit.convert.into.nat0.fast 1))
        in |- *.
      quod idem est.
Qed.

Module reduction. (* I64.reinterpretation.reduction *)

(* I64.reinterpretation.reduction.additivity *)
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

End reduction. (* I64.reinterpretation.reduction *)

(* I64.reinterpretation.section *)
Theorem section : forall (x : I64), convert.from.nat0.fast (reinterpret.unsigned x) = x.
Proof.
  intros x.
  lemma facto
    : reinterpret.unsigned (convert.from.nat0.fast (reinterpret.unsigned &x)) = reinterpret.unsigned &x.
  {
    leibniz (reinterpretation.reduction (reinterpret.unsigned &x)) in |- *.
    let proof bound := reinterpretation.boundedness &x.
    mutatis mutandis in &bound |- *.
    ipso (Nat0.modulo.identity _ _ &bound).
  }
  ipso (reinterpretation.injectivity &facto).
Qed.

Module shifting. (* I64.reinterpretation.shifting *)

Module left. (* I64.reinterpretation.shifting.left *)

(* I64.reinterpretation.shifting.left.doubling *)
Lemma doubling
  : forall (x : I64),
      (reinterpret.unsigned (shift.left x 1%nat0_fast)
        = (10 * reinterpret.unsigned x) %. modulus)%nat0_fast.
Proof.
  intros x.
  lemma appended : shift.left &x 1%nat0_fast = append.bit 0 &x.
  {
    match &x with | introduction xb7 xb6 xb5 xb4 xb3 xb2 xb1 xb0 end.
    match &xb7 with | introduction x63 x62 x61 x60 x59 x58 x57 x56 end.
    match &xb6 with | introduction x55 x54 x53 x52 x51 x50 x49 x48 end.
    match &xb5 with | introduction x47 x46 x45 x44 x43 x42 x41 x40 end.
    match &xb4 with | introduction x39 x38 x37 x36 x35 x34 x33 x32 end.
    match &xb3 with | introduction x31 x30 x29 x28 x27 x26 x25 x24 end.
    match &xb2 with | introduction x23 x22 x21 x20 x19 x18 x17 x16 end.
    match &xb1 with | introduction x15 x14 x13 x12 x11 x10 x9 x8 end.
    match &xb0 with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
    quod idem est.
  }
  match (Nat0.Fast.addition.identity (10 * reinterpret.unsigned &x)%nat0_fast)
  with | _ sum end.
  leibniz &appended, (reinterpretation.appending 0 &x) in |- *.
  simpl Bit.convert.into.nat0.fast in |- *.
  leibniz &sum in |- *.
  quod idem est.
Qed.

End left. (* I64.reinterpretation.shifting.left *)

End shifting. (* I64.reinterpretation.shifting *)

Module multiplication. (* I64.reinterpretation.multiplication *)

(* One step of [mul]: the product so far doubled, plus [x] for a 1. *)
(* I64.reinterpretation.multiplication.step *)
Lemma step
  : forall (x : I64) (p : I64) (h : Nat0.Fast) (b : Bit),
      (reinterpret.unsigned p = (reinterpret.unsigned x * h) %. modulus)%nat0_fast ->
      reinterpret.unsigned
        (add (shift.left p 1%nat0_fast)
          match b with
          | 0%bit => Zero
          | 1%bit => x
          end)
      = ((reinterpret.unsigned x * (10 * h + Bit.convert.into.nat0.fast b))
          %. modulus)%nat0_fast.
Proof.
  intros x p h b e.
  lemma doubled
    : ((10 * reinterpret.unsigned &p) %. modulus
        = (10 * (reinterpret.unsigned &x * &h)) %. modulus)%nat0_fast.
  {
    leibniz &e in |- *.
    mutatis mutandis in |- *.
    ipso (Nat0.modulo.product.right.absorption _ _ _).
  }
  lemma regrouped
    : (reinterpret.unsigned &x * (10 * &h) = 10 * (reinterpret.unsigned &x * &h))%nat0_fast.
  {
    leibniz
      <- (Nat0.Fast.multiplication.associativity (reinterpret.unsigned &x) 10%nat0_fast &h),
      (Nat0.Fast.multiplication.commutativity (reinterpret.unsigned &x) 10%nat0_fast),
      (Nat0.Fast.multiplication.associativity 10%nat0_fast (reinterpret.unsigned &x) &h)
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
      : reinterpret.unsigned (add (shift.left &p 1%nat0_fast) Zero)
        = ((reinterpret.unsigned &x * (10 * &h + Bit.convert.into.nat0.fast 0))
            %. modulus)%nat0_fast.
    {
      match (Nat0.Fast.addition.identity (10 * reinterpret.unsigned &p)%nat0_fast)
      with | _ right end.
      match (Nat0.Fast.addition.identity (10 * &h)%nat0_fast) with | _ right' end.
      leibniz
        (reinterpretation.addition (shift.left &p 1%nat0_fast) Zero),
        (reinterpretation.shifting.left.doubling &p),
        reinterpretation.zero,
        (&absorbed (10 * reinterpret.unsigned &p)%nat0_fast 0%nat0_fast),
        &right,
        &doubled
        in |- *.
      simpl Bit.convert.into.nat0.fast in |- *.
      leibniz &right', &regrouped in |- *.
      quod idem est.
    }
    ipso facto.
  - lemma facto
      : reinterpret.unsigned (add (shift.left &p 1%nat0_fast) &x)
        = ((reinterpret.unsigned &x * (10 * &h + Bit.convert.into.nat0.fast 1))
            %. modulus)%nat0_fast.
    {
      match (Nat0.Fast.multiplication.identity (reinterpret.unsigned &x)) with | _ right end.
      match (Nat0.Fast.multiplication.distributivity.over.addition
              (reinterpret.unsigned &x) (10 * &h)%nat0_fast 1%nat0_fast)
      with | spread _ end.
      leibniz
        (reinterpretation.addition (shift.left &p 1%nat0_fast) &x),
        (reinterpretation.shifting.left.doubling &p),
        &doubled,
        (&absorbed (10 * (reinterpret.unsigned &x * &h))%nat0_fast (reinterpret.unsigned &x))
        in |- *.
      simpl Bit.convert.into.nat0.fast in |- *.
      leibniz &spread, &right, &regrouped in |- *.
      quod idem est.
    }
    ipso facto.
Qed.

End multiplication. (* I64.reinterpretation.multiplication *)

(* I64.reinterpretation.multiplication *)
Theorem multiplication
  : forall (x : I64) (y : I64),
      (reinterpret.unsigned (x * y)%i64
        = (reinterpret.unsigned x * reinterpret.unsigned y) %. modulus)%nat0_fast.
Proof.
  intros x y.
  lemma base
    : (reinterpret.unsigned Zero
        = (reinterpret.unsigned &x * 0) %. modulus)%nat0_fast.
  {
    match (Nat0.Fast.multiplication.annihilation (reinterpret.unsigned &x)) with | _ right end.
    leibniz &right, reinterpretation.zero in |- *.
    quod idem est.
  }
  match &y with | introduction yb7 yb6 yb5 yb4 yb3 yb2 yb1 yb0 end.
  match &yb7 with | introduction y63 y62 y61 y60 y59 y58 y57 y56 end.
  match &yb6 with | introduction y55 y54 y53 y52 y51 y50 y49 y48 end.
  match &yb5 with | introduction y47 y46 y45 y44 y43 y42 y41 y40 end.
  match &yb4 with | introduction y39 y38 y37 y36 y35 y34 y33 y32 end.
  match &yb3 with | introduction y31 y30 y29 y28 y27 y26 y25 y24 end.
  match &yb2 with | introduction y23 y22 y21 y20 y19 y18 y17 y16 end.
  match &yb1 with | introduction y15 y14 y13 y12 y11 y10 y9 y8 end.
  match &yb0 with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  simpl mul in |- *.
  ipso
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _
    (reinterpretation.multiplication.step _ _ _ _ &base
    )))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).
Qed.

Module sign. (* I64.reinterpretation.sign *)

(* I64.reinterpretation.sign.clear *)
Theorem clear
  : forall (x : I64),
      bit.sign x = 0%bit
      -> (reinterpret.unsigned x
          < 1000000000000000000000000000000000000000000000000000000000000000)%nat0_fast.
Proof.
  intros x e.
  match &x with | introduction xb7 xb6 xb5 xb4 xb3 xb2 xb1 xb0 end.
  match &xb7 with | introduction x63 x62 x61 x60 x59 x58 x57 x56 end.
  match &xb6 with | introduction x55 x54 x53 x52 x51 x50 x49 x48 end.
  match &xb5 with | introduction x47 x46 x45 x44 x43 x42 x41 x40 end.
  match &xb4 with | introduction x39 x38 x37 x36 x35 x34 x33 x32 end.
  match &xb3 with | introduction x31 x30 x29 x28 x27 x26 x25 x24 end.
  match &xb2 with | introduction x23 x22 x21 x20 x19 x18 x17 x16 end.
  match &xb1 with | introduction x15 x14 x13 x12 x11 x10 x9 x8 end.
  match &xb0 with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  simpl bit.sign in &e.
  simpl reinterpret.unsigned in |- *.
  leibniz &e in |- *.
  lemma base : (Bit.convert.into.nat0.fast 0 < 1)%nat0_fast.
  {
    simpl Nat0.Fast.LessThan in |- *.
    exists Nat.Fast.Unity.
    quod idem est.
  }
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
    (Bit.conversion.binary.boundedness.propagation _ _ _
    (Bit.conversion.binary.boundedness.propagation _ _ _
    (Bit.conversion.binary.boundedness.propagation _ _ _
    &base
    ))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).
Qed.

(* I64.reinterpretation.sign.set *)
Theorem set
  : forall (x : I64),
      bit.sign x = 1%bit
      -> (1000000000000000000000000000000000000000000000000000000000000000
          <= reinterpret.unsigned x)%nat0_fast.
Proof.
  intros x e.
  match &x with | introduction xb7 xb6 xb5 xb4 xb3 xb2 xb1 xb0 end.
  match &xb7 with | introduction x63 x62 x61 x60 x59 x58 x57 x56 end.
  match &xb6 with | introduction x55 x54 x53 x52 x51 x50 x49 x48 end.
  match &xb5 with | introduction x47 x46 x45 x44 x43 x42 x41 x40 end.
  match &xb4 with | introduction x39 x38 x37 x36 x35 x34 x33 x32 end.
  match &xb3 with | introduction x31 x30 x29 x28 x27 x26 x25 x24 end.
  match &xb2 with | introduction x23 x22 x21 x20 x19 x18 x17 x16 end.
  match &xb1 with | introduction x15 x14 x13 x12 x11 x10 x9 x8 end.
  match &xb0 with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  simpl bit.sign in &e.
  simpl reinterpret.unsigned in |- *.
  leibniz &e in |- *.
  lemma base : (1 <= Bit.convert.into.nat0.fast 1)%nat0_fast.
  {
    simpl Nat0.Fast.LessThanOrEqualTo, Bit.convert.into.nat0.fast in |- *.
    ipso (disjoin (refl 1%nat0_fast), _).
  }
  ipso
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    (Bit.conversion.binary.boundedness.lower.propagation _ _ _
    &base
    ))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).
Qed.

End sign. (* I64.reinterpretation.sign *)

End reinterpretation. (* I64.reinterpretation *)

(* [I64] as a [Modular.Width]: its unsigned values are the residues modulo
 * 18446744073709551616, and the laws of addition, subtraction and
 * multiplication are read through them.
 *)
Module Residue <: Modular.Width. (* I64.Residue *)

(* I64.Residue.T *)
Definition T := T.
(* I64.Residue.Zero *)
Definition Zero := Zero.
(* I64.Residue.One *)
Definition One := One.

Module convert. (* I64.Residue.convert *)

Module into. (* I64.Residue.convert.into *)

Module nat0. (* I64.Residue.convert.into.nat0 *)

(* I64.Residue.convert.into.nat0.fast *)
Definition fast := reinterpret.unsigned.

End nat0. (* I64.Residue.convert.into.nat0 *)

End into. (* I64.Residue.convert.into *)

End convert. (* I64.Residue.convert *)

(* I64.Residue.add *)
Definition add := add.
(* I64.Residue.sub *)
Definition sub := sub.
(* I64.Residue.negate *)
Definition negate := negate.
(* I64.Residue.mul *)
Definition mul := mul.
(* I64.Residue.modulus *)
Definition modulus := modulus.

Module conversion. (* I64.Residue.conversion *)

(* I64.Residue.conversion.zero *)
Definition zero := I64.reinterpretation.zero.
(* I64.Residue.conversion.one *)
Definition one := I64.reinterpretation.one.
(* I64.Residue.conversion.boundedness *)
Definition boundedness := I64.reinterpretation.boundedness.
(* I64.Residue.conversion.injectivity *)
Definition injectivity := @I64.reinterpretation.injectivity.
(* I64.Residue.conversion.addition *)
Definition addition := I64.reinterpretation.addition.
(* I64.Residue.conversion.subtraction *)
Definition subtraction := I64.reinterpretation.subtraction.
(* I64.Residue.conversion.negation *)
Definition negation := I64.reinterpretation.negation.
(* I64.Residue.conversion.multiplication *)
Definition multiplication := I64.reinterpretation.multiplication.

End conversion. (* I64.Residue.conversion *)

End Residue. (* I64.Residue *)

Include Modular.Laws Residue.

Module conversion. (* I64.conversion *)

(* The bit pattern of [a - b] is that of [a] less that of [b]. *)
(* I64.conversion.difference *)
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

(* I64.conversion.section *)
Theorem section : forall (x : I64), convert.from.bin.signed (convert.into.bin.signed x) = x.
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
      match (bit.sign &x) with | Zero | One end.
      - simpl Bit.convert.into.nat0.fast, Nat0.Fast.modulo, Nat0.Fast.div, Product.second
          in |- *.
        quod idem est.
      - simpl Bit.convert.into.nat0.fast, Nat0.Fast.modulo, Nat0.Fast.div, Product.second
          in |- *.
        quod idem est.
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

(* I64.conversion.injectivity *)
Theorem injectivity : forall {x : I64} {y : I64}, convert.into.bin.signed x = convert.into.bin.signed y -> x = y.
Proof.
  intros x y e.
  leibniz <- (conversion.section &x), <- (conversion.section &y), &e in |- *.
  quod idem est.
Qed.

(* Without an overflow, the sign bits of [x] and [y] sum to the carry out of
 * [x + y] and its sign bit.
 *)
(* I64.conversion.sign *)
Lemma sign
  : forall (x : I64) (y : I64),
      (pi_1 (add.with'.overflow x y))%prod = 0%bit ->
      (Bit.convert.into.nat0.fast (bit.sign x) + Bit.convert.into.nat0.fast (bit.sign y)
        = Bit.convert.into.nat0.fast (pi_1 (add.with'.carry 0 x y))%prod
          + Bit.convert.into.nat0.fast (bit.sign (x + y)%i64))%nat0_fast.
Proof.
  intros x y o.
  match &x with | introduction xb7 xb6 xb5 xb4 xb3 xb2 xb1 xb0 end.
  match &xb7 with | introduction x63 x62 x61 x60 x59 x58 x57 x56 end.
  match &xb6 with | introduction x55 x54 x53 x52 x51 x50 x49 x48 end.
  match &xb5 with | introduction x47 x46 x45 x44 x43 x42 x41 x40 end.
  match &xb4 with | introduction x39 x38 x37 x36 x35 x34 x33 x32 end.
  match &xb3 with | introduction x31 x30 x29 x28 x27 x26 x25 x24 end.
  match &xb2 with | introduction x23 x22 x21 x20 x19 x18 x17 x16 end.
  match &xb1 with | introduction x15 x14 x13 x12 x11 x10 x9 x8 end.
  match &xb0 with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction yb7 yb6 yb5 yb4 yb3 yb2 yb1 yb0 end.
  match &yb7 with | introduction y63 y62 y61 y60 y59 y58 y57 y56 end.
  match &yb6 with | introduction y55 y54 y53 y52 y51 y50 y49 y48 end.
  match &yb5 with | introduction y47 y46 y45 y44 y43 y42 y41 y40 end.
  match &yb4 with | introduction y39 y38 y37 y36 y35 y34 y33 y32 end.
  match &yb3 with | introduction y31 y30 y29 y28 y27 y26 y25 y24 end.
  match &yb2 with | introduction y23 y22 y21 y20 y19 y18 y17 y16 end.
  match &yb1 with | introduction y15 y14 y13 y12 y11 y10 y9 y8 end.
  match &yb0 with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  simpl in &o |- *.
  ipso (Bit.conversion.binary.carry.conservation _ &x63 &y63 &o).
Qed.

(* I64.conversion.addition *)
Theorem addition
  : forall (x : I64) (y : I64),
      (pi_1 (add.with'.overflow x y))%prod = 0%bit ->
      convert.into.bin.signed (x + y) = (x + y)%b.
Proof.
  intros x y o.
  let proof t := conversion.sign &x &y &o.
  let proof a
    : (reinterpret.unsigned &x + reinterpret.unsigned &y
        = modulus * Bit.convert.into.nat0.fast (pi_1 (add.with'.carry 0 &x &y))%prod
          + reinterpret.unsigned (&x + &y)%i64)%nat0_fast
    := reinterpretation.carry 0 &x &y.
  lemma balance
    : (reinterpret.unsigned (&x + &y)%i64
        + (modulus * Bit.convert.into.nat0.fast (bit.sign &x)
          + modulus * Bit.convert.into.nat0.fast (bit.sign &y))
        = (reinterpret.unsigned &x + reinterpret.unsigned &y)
          + modulus * Bit.convert.into.nat0.fast (bit.sign (&x + &y)%i64))%nat0_fast.
  {
    match (Nat0.Fast.multiplication.distributivity.over.addition
            modulus
            (Bit.convert.into.nat0.fast (bit.sign &x)) (Bit.convert.into.nat0.fast (bit.sign &y)))
    with | signs _ end.
    match (Nat0.Fast.multiplication.distributivity.over.addition
            modulus
            (Bit.convert.into.nat0.fast (pi_1 (add.with'.carry 0 &x &y))%prod)
            (Bit.convert.into.nat0.fast (bit.sign (&x + &y)%i64)))
    with | carries _ end.
    leibniz
      <- &signs,
      &t,
      &carries,
      <- (Nat0.Fast.addition.associativity
        (reinterpret.unsigned (&x + &y)%i64)
        (modulus
          * Bit.convert.into.nat0.fast (pi_1 (add.with'.carry 0 &x &y))%prod)%nat0_fast
        (modulus * Bit.convert.into.nat0.fast (bit.sign (&x + &y)%i64))%nat0_fast),
      (Nat0.Fast.addition.commutativity
        (reinterpret.unsigned (&x + &y)%i64)
        (modulus
          * Bit.convert.into.nat0.fast (pi_1 (add.with'.carry 0 &x &y))%prod)%nat0_fast),
      &a
      in |- *.
    quod idem est.
  }
  lemma additivity
    : forall (a : Nat0.Fast) (b : Nat0.Fast) (c : Nat0.Fast) (d : Nat0.Fast),
        (Bin.Signed.sub.nat0.fast a b + Bin.Signed.sub.nat0.fast c d
        = Bin.Signed.sub.nat0.fast (a + c)%nat0_fast (b + d)%nat0_fast)%b.
  {
    intros m n i j.
    mutatis mutandis in |- *.
    ipso (Integer.difference.nat0.additivity _ _ _ _).
  }
  lemma invariance
    : forall (a : Nat0.Fast) (b : Nat0.Fast) (c : Nat0.Fast) (d : Nat0.Fast),
        (a + d = c + b)%nat0_fast -> Bin.Signed.sub.nat0.fast a b = Bin.Signed.sub.nat0.fast c d.
  {
    intros m n i j equal.
    mutatis mutandis in &equal |- *.
    ipso (Integer.difference.nat0.invariance &equal).
  }
  simpl convert.into.bin.signed in |- *.
  leibniz
    (&additivity
      (reinterpret.unsigned &x) (modulus * Bit.convert.into.nat0.fast (bit.sign &x))%nat0_fast
      (reinterpret.unsigned &y) (modulus * Bit.convert.into.nat0.fast (bit.sign &y))%nat0_fast)
    in |- *.
  ipso (&invariance _ _ _ _ &balance).
Qed.

Module shifting. (* I64.conversion.shifting *)

Module right. (* I64.conversion.shifting.right *)

(* A shift to the right by one place halves the value, rounding down: the
 * lowest bit is what it drops, and the sign bit copied in keeps the sign.
 *)
(* I64.conversion.shifting.right.halving *)
Theorem halving
  : forall (x63 : Bit) (x62 : Bit) (x61 : Bit) (x60 : Bit)
      (x59 : Bit) (x58 : Bit) (x57 : Bit) (x56 : Bit)
      (x55 : Bit) (x54 : Bit) (x53 : Bit) (x52 : Bit)
      (x51 : Bit) (x50 : Bit) (x49 : Bit) (x48 : Bit)
      (x47 : Bit) (x46 : Bit) (x45 : Bit) (x44 : Bit)
      (x43 : Bit) (x42 : Bit) (x41 : Bit) (x40 : Bit)
      (x39 : Bit) (x38 : Bit) (x37 : Bit) (x36 : Bit)
      (x35 : Bit) (x34 : Bit) (x33 : Bit) (x32 : Bit)
      (x31 : Bit) (x30 : Bit) (x29 : Bit) (x28 : Bit)
      (x27 : Bit) (x26 : Bit) (x25 : Bit) (x24 : Bit)
      (x23 : Bit) (x22 : Bit) (x21 : Bit) (x20 : Bit)
      (x19 : Bit) (x18 : Bit) (x17 : Bit) (x16 : Bit)
      (x15 : Bit) (x14 : Bit) (x13 : Bit) (x12 : Bit)
      (x11 : Bit) (x10 : Bit) (x9 : Bit) (x8 : Bit)
      (x7 : Bit) (x6 : Bit) (x5 : Bit) (x4 : Bit)
      (x3 : Bit) (x2 : Bit) (x1 : Bit) (x0 : Bit),
      convert.into.bin.signed (I64.introduction (Byte.introduction x63 x62 x61 x60 x59 x58 x57 x56)
                (Byte.introduction x55 x54 x53 x52 x51 x50 x49 x48)
                (Byte.introduction x47 x46 x45 x44 x43 x42 x41 x40)
                (Byte.introduction x39 x38 x37 x36 x35 x34 x33 x32)
                (Byte.introduction x31 x30 x29 x28 x27 x26 x25 x24)
                (Byte.introduction x23 x22 x21 x20 x19 x18 x17 x16)
                (Byte.introduction x15 x14 x13 x12 x11 x10 x9 x8)
                (Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0))
      = (10
          * shift.right
            (I64.introduction (Byte.introduction x63 x62 x61 x60 x59 x58 x57 x56)
              (Byte.introduction x55 x54 x53 x52 x51 x50 x49 x48)
              (Byte.introduction x47 x46 x45 x44 x43 x42 x41 x40)
              (Byte.introduction x39 x38 x37 x36 x35 x34 x33 x32)
              (Byte.introduction x31 x30 x29 x28 x27 x26 x25 x24)
              (Byte.introduction x23 x22 x21 x20 x19 x18 x17 x16)
              (Byte.introduction x15 x14 x13 x12 x11 x10 x9 x8)
              (Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0)) 1%nat0_fast
          + Bit.convert.into.nat0.fast x0)%b.
Proof.
  intros x63 x62 x61 x60 x59 x58 x57 x56 x55 x54 x53 x52 x51 x50 x49 x48 x47 x46 x45 x44 x43 x42 x41
    x40 x39 x38 x37 x36 x35 x34 x33 x32 x31 x30 x29 x28 x27 x26 x25 x24 x23 x22 x21 x20 x19 x18 x17
    x16 x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1 x0.
  lemma shifted
    : shift.right
        (I64.introduction (Byte.introduction &x63 &x62 &x61 &x60 &x59 &x58 &x57 &x56)
          (Byte.introduction &x55 &x54 &x53 &x52 &x51 &x50 &x49 &x48)
          (Byte.introduction &x47 &x46 &x45 &x44 &x43 &x42 &x41 &x40)
          (Byte.introduction &x39 &x38 &x37 &x36 &x35 &x34 &x33 &x32)
          (Byte.introduction &x31 &x30 &x29 &x28 &x27 &x26 &x25 &x24)
          (Byte.introduction &x23 &x22 &x21 &x20 &x19 &x18 &x17 &x16)
          (Byte.introduction &x15 &x14 &x13 &x12 &x11 &x10 &x9 &x8)
          (Byte.introduction &x7 &x6 &x5 &x4 &x3 &x2 &x1 &x0)) 1%nat0_fast
      = I64.introduction (Byte.introduction &x63 &x63 &x62 &x61 &x60 &x59 &x58 &x57)
        (Byte.introduction &x56 &x55 &x54 &x53 &x52 &x51 &x50 &x49)
        (Byte.introduction &x48 &x47 &x46 &x45 &x44 &x43 &x42 &x41)
        (Byte.introduction &x40 &x39 &x38 &x37 &x36 &x35 &x34 &x33)
        (Byte.introduction &x32 &x31 &x30 &x29 &x28 &x27 &x26 &x25)
        (Byte.introduction &x24 &x23 &x22 &x21 &x20 &x19 &x18 &x17)
        (Byte.introduction &x16 &x15 &x14 &x13 &x12 &x11 &x10 &x9)
        (Byte.introduction &x8 &x7 &x6 &x5 &x4 &x3 &x2 &x1).
  {
    quod idem est.
  }
  lemma split
    : (10 * reinterpret.unsigned
              (I64.introduction (Byte.introduction &x63 &x63 &x62 &x61 &x60 &x59 &x58 &x57)
                (Byte.introduction &x56 &x55 &x54 &x53 &x52 &x51 &x50 &x49)
                (Byte.introduction &x48 &x47 &x46 &x45 &x44 &x43 &x42 &x41)
                (Byte.introduction &x40 &x39 &x38 &x37 &x36 &x35 &x34 &x33)
                (Byte.introduction &x32 &x31 &x30 &x29 &x28 &x27 &x26 &x25)
                (Byte.introduction &x24 &x23 &x22 &x21 &x20 &x19 &x18 &x17)
                (Byte.introduction &x16 &x15 &x14 &x13 &x12 &x11 &x10 &x9)
                (Byte.introduction &x8 &x7 &x6 &x5 &x4 &x3 &x2 &x1))
        + Bit.convert.into.nat0.fast &x0
        = Bit.convert.into.nat0.fast &x63 * modulus
          + reinterpret.unsigned
              (I64.introduction
                (Byte.introduction &x63 &x62 &x61 &x60 &x59 &x58 &x57 &x56)
                  (Byte.introduction &x55 &x54 &x53 &x52 &x51 &x50 &x49 &x48)
                  (Byte.introduction &x47 &x46 &x45 &x44 &x43 &x42 &x41 &x40)
                  (Byte.introduction &x39 &x38 &x37 &x36 &x35 &x34 &x33 &x32)
                  (Byte.introduction &x31 &x30 &x29 &x28 &x27 &x26 &x25 &x24)
                  (Byte.introduction &x23 &x22 &x21 &x20 &x19 &x18 &x17 &x16)
                  (Byte.introduction &x15 &x14 &x13 &x12 &x11 &x10 &x9 &x8)
                  (Byte.introduction &x7 &x6 &x5 &x4 &x3 &x2 &x1 &x0)))%nat0_fast.
  {
    lemma top
      : (Bit.convert.into.nat0.fast &x63 = Bit.convert.into.nat0.fast &x63 * 1 + 0)%nat0_fast.
    {
      match (Nat0.Fast.addition.identity (Bit.convert.into.nat0.fast &x63 * 1)%nat0_fast)
      with | _ sum end.
      match (Nat0.Fast.multiplication.identity (Bit.convert.into.nat0.fast &x63))
      with | _ product end.
      leibniz &sum, &product in |- *.
      quod idem est.
    }
    simpl reinterpret.unsigned in |- *.
    ipso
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
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x15
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x16
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x17
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x18
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x19
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x20
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x21
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x22
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x23
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x24
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x25
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x26
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x27
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x28
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x29
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x30
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x31
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x32
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x33
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x34
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x35
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x36
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x37
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x38
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x39
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x40
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x41
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x42
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x43
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x44
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x45
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x46
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x47
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x48
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x49
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x50
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x51
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x52
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x53
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x54
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x55
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x56
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x57
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x58
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x59
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x60
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x61
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x62
      (Bit.conversion.binary.appending.propagation _ _ _ _ &x63
      &top)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).
  }
  lemma twice : forall (z : Bin.Signed), (10 * z = z + z)%b.
  {
    intros z.
    lemma ten : (10 = 1 + 1)%b.
    {
      quod idem est.
    }
    match (Bin.Signed.multiplication.distributivity.over.addition &z 1%b 1%b) with | _ spread end.
    match (Bin.Signed.multiplication.identity &z) with | unit _ end.
    leibniz &ten, &spread, &unit in |- *.
    quod idem est.
  }
  lemma doubled
    : forall (n : Nat0.Fast), (n + n = 10 * n)%nat0_fast.
  {
    intros n.
    lemma ten : (10 = 1 + 1)%nat0_fast.
    {
      quod idem est.
    }
    match (Nat0.Fast.multiplication.distributivity.over.addition &n 1%nat0_fast
            1%nat0_fast)
    with | _ spread end.
    match (Nat0.Fast.multiplication.identity &n) with | unit _ end.
    leibniz &ten, &spread, &unit in |- *.
    quod idem est.
  }
  lemma embedding
    : forall (n : Nat0.Fast),
        Bin.Signed.convert.from.nat0.fast n = Bin.Signed.sub.nat0.fast n 0%nat0_fast.
  {
    intros n.
    match &n with | Zero | Positive p end; quod idem est.
  }
  lemma balance
    : (reinterpret.unsigned
        (I64.introduction (Byte.introduction &x63 &x62 &x61 &x60 &x59 &x58 &x57 &x56)
          (Byte.introduction &x55 &x54 &x53 &x52 &x51 &x50 &x49 &x48)
          (Byte.introduction &x47 &x46 &x45 &x44 &x43 &x42 &x41 &x40)
          (Byte.introduction &x39 &x38 &x37 &x36 &x35 &x34 &x33 &x32)
          (Byte.introduction &x31 &x30 &x29 &x28 &x27 &x26 &x25 &x24)
          (Byte.introduction &x23 &x22 &x21 &x20 &x19 &x18 &x17 &x16)
          (Byte.introduction &x15 &x14 &x13 &x12 &x11 &x10 &x9 &x8)
          (Byte.introduction &x7 &x6 &x5 &x4 &x3 &x2 &x1 &x0))
        + (modulus * Bit.convert.into.nat0.fast &x63 + modulus * Bit.convert.into.nat0.fast &x63 + 0)
        = (reinterpret.unsigned
            (I64.introduction (Byte.introduction &x63 &x63 &x62 &x61 &x60 &x59 &x58 &x57)
              (Byte.introduction &x56 &x55 &x54 &x53 &x52 &x51 &x50 &x49)
              (Byte.introduction &x48 &x47 &x46 &x45 &x44 &x43 &x42 &x41)
              (Byte.introduction &x40 &x39 &x38 &x37 &x36 &x35 &x34 &x33)
              (Byte.introduction &x32 &x31 &x30 &x29 &x28 &x27 &x26 &x25)
              (Byte.introduction &x24 &x23 &x22 &x21 &x20 &x19 &x18 &x17)
              (Byte.introduction &x16 &x15 &x14 &x13 &x12 &x11 &x10 &x9)
              (Byte.introduction &x8 &x7 &x6 &x5 &x4 &x3 &x2 &x1))
          + reinterpret.unsigned
              (I64.introduction (Byte.introduction &x63 &x63 &x62 &x61 &x60 &x59 &x58 &x57)
                (Byte.introduction &x56 &x55 &x54 &x53 &x52 &x51 &x50 &x49)
                (Byte.introduction &x48 &x47 &x46 &x45 &x44 &x43 &x42 &x41)
                (Byte.introduction &x40 &x39 &x38 &x37 &x36 &x35 &x34 &x33)
                (Byte.introduction &x32 &x31 &x30 &x29 &x28 &x27 &x26 &x25)
                (Byte.introduction &x24 &x23 &x22 &x21 &x20 &x19 &x18 &x17)
                (Byte.introduction &x16 &x15 &x14 &x13 &x12 &x11 &x10 &x9)
                (Byte.introduction &x8 &x7 &x6 &x5 &x4 &x3 &x2 &x1))
          + Bit.convert.into.nat0.fast &x0)
          + modulus * Bit.convert.into.nat0.fast &x63)%nat0_fast.
  {
    match (Nat0.Fast.addition.identity
            (modulus * Bit.convert.into.nat0.fast &x63
              + modulus * Bit.convert.into.nat0.fast &x63)%nat0_fast)
    with | _ unit end.
    leibniz
      &unit,
      (&doubled
        (reinterpret.unsigned
          (I64.introduction (Byte.introduction &x63 &x63 &x62 &x61 &x60 &x59 &x58 &x57)
            (Byte.introduction &x56 &x55 &x54 &x53 &x52 &x51 &x50 &x49)
            (Byte.introduction &x48 &x47 &x46 &x45 &x44 &x43 &x42 &x41)
            (Byte.introduction &x40 &x39 &x38 &x37 &x36 &x35 &x34 &x33)
            (Byte.introduction &x32 &x31 &x30 &x29 &x28 &x27 &x26 &x25)
            (Byte.introduction &x24 &x23 &x22 &x21 &x20 &x19 &x18 &x17)
            (Byte.introduction &x16 &x15 &x14 &x13 &x12 &x11 &x10 &x9)
            (Byte.introduction &x8 &x7 &x6 &x5 &x4 &x3 &x2 &x1)))),
      &split,
      (Nat0.Fast.multiplication.commutativity
        (Bit.convert.into.nat0.fast &x63) modulus),
      (Nat0.Fast.addition.commutativity
        (modulus * Bit.convert.into.nat0.fast &x63)%nat0_fast
        (reinterpret.unsigned
          (I64.introduction (Byte.introduction &x63 &x62 &x61 &x60 &x59 &x58 &x57 &x56)
            (Byte.introduction &x55 &x54 &x53 &x52 &x51 &x50 &x49 &x48)
            (Byte.introduction &x47 &x46 &x45 &x44 &x43 &x42 &x41 &x40)
            (Byte.introduction &x39 &x38 &x37 &x36 &x35 &x34 &x33 &x32)
            (Byte.introduction &x31 &x30 &x29 &x28 &x27 &x26 &x25 &x24)
            (Byte.introduction &x23 &x22 &x21 &x20 &x19 &x18 &x17 &x16)
            (Byte.introduction &x15 &x14 &x13 &x12 &x11 &x10 &x9 &x8)
            (Byte.introduction &x7 &x6 &x5 &x4 &x3 &x2 &x1 &x0)))),
      (Nat0.Fast.addition.associativity
        (reinterpret.unsigned
          (I64.introduction (Byte.introduction &x63 &x62 &x61 &x60 &x59 &x58 &x57 &x56)
            (Byte.introduction &x55 &x54 &x53 &x52 &x51 &x50 &x49 &x48)
            (Byte.introduction &x47 &x46 &x45 &x44 &x43 &x42 &x41 &x40)
            (Byte.introduction &x39 &x38 &x37 &x36 &x35 &x34 &x33 &x32)
            (Byte.introduction &x31 &x30 &x29 &x28 &x27 &x26 &x25 &x24)
            (Byte.introduction &x23 &x22 &x21 &x20 &x19 &x18 &x17 &x16)
            (Byte.introduction &x15 &x14 &x13 &x12 &x11 &x10 &x9 &x8)
            (Byte.introduction &x7 &x6 &x5 &x4 &x3 &x2 &x1 &x0)))
        (modulus * Bit.convert.into.nat0.fast &x63)%nat0_fast
        (modulus * Bit.convert.into.nat0.fast &x63)%nat0_fast)
      in |- *.
    quod idem est.
  }
  lemma additivity
    : forall (a : Nat0.Fast) (b : Nat0.Fast) (c : Nat0.Fast) (d : Nat0.Fast),
        (Bin.Signed.sub.nat0.fast a b + Bin.Signed.sub.nat0.fast c d
        = Bin.Signed.sub.nat0.fast (a + c)%nat0_fast (b + d)%nat0_fast)%b.
  {
    intros m n i j.
    mutatis mutandis in |- *.
    ipso (Integer.difference.nat0.additivity _ _ _ _).
  }
  lemma invariance
    : forall (a : Nat0.Fast) (b : Nat0.Fast) (c : Nat0.Fast) (d : Nat0.Fast),
        (a + d = c + b)%nat0_fast -> Bin.Signed.sub.nat0.fast a b = Bin.Signed.sub.nat0.fast c d.
  {
    intros m n i j equal.
    mutatis mutandis in &equal |- *.
    ipso (Integer.difference.nat0.invariance &equal).
  }
  leibniz &shifted in |- *.
  simpl convert.into.bin.signed, bit.sign in |- *.
  leibniz
    (&twice
      (Bin.Signed.sub.nat0.fast
        (reinterpret.unsigned
          (I64.introduction (Byte.introduction &x63 &x63 &x62 &x61 &x60 &x59 &x58 &x57)
            (Byte.introduction &x56 &x55 &x54 &x53 &x52 &x51 &x50 &x49)
            (Byte.introduction &x48 &x47 &x46 &x45 &x44 &x43 &x42 &x41)
            (Byte.introduction &x40 &x39 &x38 &x37 &x36 &x35 &x34 &x33)
            (Byte.introduction &x32 &x31 &x30 &x29 &x28 &x27 &x26 &x25)
            (Byte.introduction &x24 &x23 &x22 &x21 &x20 &x19 &x18 &x17)
            (Byte.introduction &x16 &x15 &x14 &x13 &x12 &x11 &x10 &x9)
            (Byte.introduction &x8 &x7 &x6 &x5 &x4 &x3 &x2 &x1)))
        (modulus * Bit.convert.into.nat0.fast &x63)%nat0_fast)),
    (&additivity
      (reinterpret.unsigned
        (I64.introduction (Byte.introduction &x63 &x63 &x62 &x61 &x60 &x59 &x58 &x57)
          (Byte.introduction &x56 &x55 &x54 &x53 &x52 &x51 &x50 &x49)
          (Byte.introduction &x48 &x47 &x46 &x45 &x44 &x43 &x42 &x41)
          (Byte.introduction &x40 &x39 &x38 &x37 &x36 &x35 &x34 &x33)
          (Byte.introduction &x32 &x31 &x30 &x29 &x28 &x27 &x26 &x25)
          (Byte.introduction &x24 &x23 &x22 &x21 &x20 &x19 &x18 &x17)
          (Byte.introduction &x16 &x15 &x14 &x13 &x12 &x11 &x10 &x9)
          (Byte.introduction &x8 &x7 &x6 &x5 &x4 &x3 &x2 &x1)))
      (modulus * Bit.convert.into.nat0.fast &x63)%nat0_fast
      (reinterpret.unsigned
        (I64.introduction (Byte.introduction &x63 &x63 &x62 &x61 &x60 &x59 &x58 &x57)
          (Byte.introduction &x56 &x55 &x54 &x53 &x52 &x51 &x50 &x49)
          (Byte.introduction &x48 &x47 &x46 &x45 &x44 &x43 &x42 &x41)
          (Byte.introduction &x40 &x39 &x38 &x37 &x36 &x35 &x34 &x33)
          (Byte.introduction &x32 &x31 &x30 &x29 &x28 &x27 &x26 &x25)
          (Byte.introduction &x24 &x23 &x22 &x21 &x20 &x19 &x18 &x17)
          (Byte.introduction &x16 &x15 &x14 &x13 &x12 &x11 &x10 &x9)
          (Byte.introduction &x8 &x7 &x6 &x5 &x4 &x3 &x2 &x1)))
      (modulus * Bit.convert.into.nat0.fast &x63)%nat0_fast),
    (&embedding (Bit.convert.into.nat0.fast &x0)),
    (&additivity
      (reinterpret.unsigned
        (I64.introduction (Byte.introduction &x63 &x63 &x62 &x61 &x60 &x59 &x58 &x57)
          (Byte.introduction &x56 &x55 &x54 &x53 &x52 &x51 &x50 &x49)
          (Byte.introduction &x48 &x47 &x46 &x45 &x44 &x43 &x42 &x41)
          (Byte.introduction &x40 &x39 &x38 &x37 &x36 &x35 &x34 &x33)
          (Byte.introduction &x32 &x31 &x30 &x29 &x28 &x27 &x26 &x25)
          (Byte.introduction &x24 &x23 &x22 &x21 &x20 &x19 &x18 &x17)
          (Byte.introduction &x16 &x15 &x14 &x13 &x12 &x11 &x10 &x9)
          (Byte.introduction &x8 &x7 &x6 &x5 &x4 &x3 &x2 &x1))
        + reinterpret.unsigned
            (I64.introduction
              (Byte.introduction &x63 &x63 &x62 &x61 &x60 &x59 &x58 &x57)
                (Byte.introduction &x56 &x55 &x54 &x53 &x52 &x51 &x50 &x49)
                (Byte.introduction &x48 &x47 &x46 &x45 &x44 &x43 &x42 &x41)
                (Byte.introduction &x40 &x39 &x38 &x37 &x36 &x35 &x34 &x33)
                (Byte.introduction &x32 &x31 &x30 &x29 &x28 &x27 &x26 &x25)
                (Byte.introduction &x24 &x23 &x22 &x21 &x20 &x19 &x18 &x17)
                (Byte.introduction &x16 &x15 &x14 &x13 &x12 &x11 &x10 &x9)
                (Byte.introduction &x8 &x7 &x6 &x5 &x4 &x3 &x2 &x1)))%nat0_fast
      (modulus * Bit.convert.into.nat0.fast &x63
        + modulus * Bit.convert.into.nat0.fast &x63)%nat0_fast
      (Bit.convert.into.nat0.fast &x0) 0%nat0_fast)
    in |- *.
  ipso (&invariance _ _ _ _ &balance).
Qed.

End right. (* I64.conversion.shifting.right *)

End shifting. (* I64.conversion.shifting *)

Module bin. (* I64.conversion.bin *)

Module signed. (* I64.conversion.bin.signed *)

(* I64.conversion.bin.signed.nonnegative *)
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

(* I64.conversion.bin.signed.negative *)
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

End signed. (* I64.conversion.bin.signed *)

End bin. (* I64.conversion.bin *)

Module boundedness. (* I64.conversion.boundedness *)

(* I64.conversion.boundedness.positive *)
Theorem positive
  : forall (x : I64) (p : Nat.Fast),
      convert.into.bin.signed x = Bin.Signed.Positive p
      -> (p < 1000000000000000000000000000000000000000000000000000000000000000)%nat0_fast.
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
      quod idem est.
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

(* I64.conversion.boundedness.negative *)
Theorem negative
  : forall (x : I64) (p : Nat.Fast),
      convert.into.bin.signed x = Bin.Signed.Negative p
      -> (p <= 1000000000000000000000000000000000000000000000000000000000000000)%nat0_fast.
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
      quod idem est.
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
    match
      (Ordered.order.strict.trichotomy
        (Nat0.Fast.Positive p)
        1000000000000000000000000000000000000000000000000000000000000000%nat0_fast)
    with
    | below | rest end.
    + simpl Nat0.Fast.LessThanOrEqualTo in |- *.
      ipso (disjoin _, &below).
    + match &rest with | same | above end.
      * simpl Nat0.Fast.LessThanOrEqualTo in |- *.
        ipso (disjoin &same, _).
      * lemma double
          : (1000000000000000000000000000000000000000000000000000000000000000
              + 1000000000000000000000000000000000000000000000000000000000000000
              = modulus)%nat0_fast.
        {
          quod idem est.
        }
        lemma total
          : (1000000000000000000000000000000000000000000000000000000000000000
              + 1000000000000000000000000000000000000000000000000000000000000000
              < p + reinterpret.unsigned &x)%nat0_fast.
        {
          lemma step
            : (1000000000000000000000000000000000000000000000000000000000000000
                + 1000000000000000000000000000000000000000000000000000000000000000
                < 1000000000000000000000000000000000000000000000000000000000000000 + p)%nat0_fast.
          {
            mutatis mutandis in &above |- *.
            ipso (Nat0.addition.order.strict.monotonicity _ _ _ &above).
          }
          lemma widen
            : (1000000000000000000000000000000000000000000000000000000000000000 + p
                <= p + reinterpret.unsigned &x)%nat0_fast.
          {
            leibniz
              (Nat0.Fast.addition.commutativity
                1000000000000000000000000000000000000000000000000000000000000000%nat0_fast p)
              in |- *.
            mutatis mutandis in &big |- *.
            ipso (Nat0.addition.order.monotonicity _ _ _ &big).
          }
          ipso (Closure.Reflexive.right.absorption &step &widen).
        }
        leibniz &double, <- &sp in &total.
        mutatis mutandis in &total.
        ex (Nat0.order.strict.irreflexivity _ &total) quodlibet.
Qed.

End boundedness. (* I64.conversion.boundedness *)

Module retraction. (* I64.conversion.retraction *)

(* I64.conversion.retraction.nonnegative *)
Theorem nonnegative
  : forall (n : Nat0.Fast),
      (n < 1000000000000000000000000000000000000000000000000000000000000000)%nat0_fast
      -> convert.into.bin.signed (convert.from.bin.signed (Bin.Signed.convert.from.nat0.fast n)) = Bin.Signed.convert.from.nat0.fast n.
Proof.
  intros n h.
  lemma half
    : (1000000000000000000000000000000000000000000000000000000000000000
        < modulus)%nat0_fast.
  {
    simpl Nat0.Fast.LessThan in |- *.
    exists 1000000000000000000000000000000000000000000000000000000000000000%nat_fast.
    quod idem est.
  }
  lemma value : reinterpret.unsigned (convert.from.nat0.fast &n) = &n.
  {
    leibniz (reinterpretation.reduction &n) in |- *.
    let proof bound := Nat0.Fast.order.strict.transitivity &h &half.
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

(* I64.conversion.retraction.negative *)
Theorem negative
  : forall (p : Nat.Fast),
      (p <= 1000000000000000000000000000000000000000000000000000000000000000)%nat0_fast
      -> convert.into.bin.signed (convert.from.bin.signed (Bin.Signed.Negative p)) = Bin.Signed.Negative p.
Proof.
  intros p h.
  leibniz (conversion.bin.signed.negative &p) in |- *.
  lemma half
    : (1000000000000000000000000000000000000000000000000000000000000000
        < modulus)%nat0_fast.
  {
    simpl Nat0.Fast.LessThan in |- *.
    exists 1000000000000000000000000000000000000000000000000000000000000000%nat_fast.
    quod idem est.
  }
  lemma below : (p < modulus)%nat0_fast.
  {
    match &h with | same | smaller end.
    - leibniz &same in |- *.
      ipso &half.
    - ipso (Nat0.Fast.order.strict.transitivity &smaller &half).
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
      quod idem est.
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
  lemma double
    : (1000000000000000000000000000000000000000000000000000000000000000
        + 1000000000000000000000000000000000000000000000000000000000000000
        = modulus)%nat0_fast.
  {
    quod idem est.
  }
  lemma sign : bit.sign (convert.from.nat.fast &k) = 1%bit.
  {
    match (bit.sign (convert.from.nat.fast &k)) with | Zero | One end |- s.
    - let proof small := reinterpretation.sign.clear _ &s.
      leibniz &valuek in &small.
      lemma total
        : (p + k
            < 1000000000000000000000000000000000000000000000000000000000000000
              + 1000000000000000000000000000000000000000000000000000000000000000)%nat0_fast.
      {
        lemma step
          : (p + k
              < p + 1000000000000000000000000000000000000000000000000000000000000000)%nat0_fast.
        {
          mutatis mutandis in &small |- *.
          ipso (Nat0.addition.order.strict.monotonicity _ _ _ &small).
        }
        lemma widen
          : (p + 1000000000000000000000000000000000000000000000000000000000000000
              <= 1000000000000000000000000000000000000000000000000000000000000000
                + 1000000000000000000000000000000000000000000000000000000000000000)%nat0_fast.
        {
          leibniz
            (Nat0.Fast.addition.commutativity
              p 1000000000000000000000000000000000000000000000000000000000000000%nat0_fast)
            in |- *.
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
    quod idem est.
  }
  lemma swap : (k + p = 0 + modulus)%nat0_fast.
  {
    match (Nat0.Fast.addition.identity modulus) with | left _ end.
    leibniz (Nat0.Fast.addition.commutativity k p), &ek, &left in |- *.
    quod idem est.
  }
  lemma invariance
    : forall (a : Nat0.Fast) (b : Nat0.Fast) (c : Nat0.Fast) (d : Nat0.Fast),
        (a + d = c + b)%nat0_fast -> Bin.Signed.sub.nat0.fast a b = Bin.Signed.sub.nat0.fast c d.
  {
    intros m n i j equal.
    mutatis mutandis in &equal |- *.
    ipso (Integer.difference.nat0.invariance &equal).
  }
  simpl convert.into.bin.signed in |- *.
  leibniz &valuek, &sign, &whole, (&invariance _ _ _ _ &swap) in |- *.
  quod idem est.
Qed.

End retraction. (* I64.conversion.retraction *)

Module division. (* I64.conversion.division *)

(* I64.conversion.division.positive *)
Theorem positive
  : forall (x : I64) (y : I64) (d : Nat.Fast),
      convert.into.bin.signed y = Bin.Signed.Positive d -> Option.map convert.into.bin.signed (x /. y)%i64 = Some (x /. d)%b.
Proof.
  intros x y d e.
  lemma origin : convert.into.bin.signed (convert.from.bin.signed 0%b) = 0%b.
  {
    lemma nothing
      : (0 < 1000000000000000000000000000000000000000000000000000000000000000)%nat0_fast.
    {
      simpl Nat0.Fast.LessThan in |- *.
      exists 1000000000000000000000000000000000000000000000000000000000000000%nat_fast.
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
        lemma bounded
          : (q <= 1000000000000000000000000000000000000000000000000000000000000000)%nat0_fast.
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

(* I64.conversion.division.negative *)
Theorem negative
  : forall (x : I64) (y : I64) (d : Nat.Fast),
      convert.into.bin.signed y = Bin.Signed.Negative d
      -> ~ (convert.into.bin.signed x = (-1000000000000000000000000000000000000000000000000000000000000000)%b
            /\ d = Nat.Fast.Unity)
      -> Option.map convert.into.bin.signed (x /. y)%i64 = Some (Bin.Signed.negate (x /. d)%b).
Proof.
  intros x y d e h.
  lemma origin : convert.into.bin.signed (convert.from.bin.signed 0%b) = 0%b.
  {
    lemma nothing
      : (0 < 1000000000000000000000000000000000000000000000000000000000000000)%nat0_fast.
    {
      simpl Nat0.Fast.LessThan in |- *.
      exists 1000000000000000000000000000000000000000000000000000000000000000%nat_fast.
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
      lemma below
        : ((p /. &d)
            < 1000000000000000000000000000000000000000000000000000000000000000)%nat0_fast.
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
                  (refl
                    (-1000000000000000000000000000000000000000000000000000000000000000)%b),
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
        lemma bounded
          : (q <= 1000000000000000000000000000000000000000000000000000000000000000)%nat0_fast.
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

End division. (* I64.conversion.division *)

Module word. (* I64.conversion.word *)

Module w64. (* I64.conversion.word.w64 *)

(* I64.conversion.word.w64.retraction *)
Theorem retraction : forall (w : Word.W64), convert.into.word.w64 (convert.from.word.w64 w) = w.
Proof.
  intros w.
  match &w with | introduction b7 b6 b5 b4 b3 b2 b1 b0 end.
  quod idem est.
Qed.

(* I64.conversion.word.w64.section *)
Theorem section : forall (x : I64), convert.from.word.w64 (convert.into.word.w64 x) = x.
Proof.
  intros x.
  match &x with | introduction b7 b6 b5 b4 b3 b2 b1 b0 end.
  quod idem est.
Qed.

End w64. (* I64.conversion.word.w64 *)

End word. (* I64.conversion.word *)

End conversion. (* I64.conversion *)

(* [I64] as a [Signed.Width]: its operations, the laws above, and its
 * constants, 2^63, 2^64 and 3 * 2^63. The facts about fixed values are closed
 * computations, checked by the kernel.
 *)
Module Width <: Signed.Width. (* I64.Width *)

(* I64.Width.T *)
Definition T := T.
(* I64.Width.Zero *)
Definition Zero := Zero.
(* I64.Width.One *)
Definition One := One.
(* I64.Width.Min *)
Definition Min := Min.
(* I64.Width.Max *)
Definition Max := Max.

Module convert. (* I64.Width.convert *)

Module into. (* I64.Width.convert.into *)

Module bin. (* I64.Width.convert.into.bin *)

(* I64.Width.convert.into.bin.signed *)
Definition signed := convert.into.bin.signed.

End bin. (* I64.Width.convert.into.bin *)

End into. (* I64.Width.convert.into *)

Module from. (* I64.Width.convert.from *)

Module bin. (* I64.Width.convert.from.bin *)

(* I64.Width.convert.from.bin.signed *)
Definition signed := convert.from.bin.signed.

End bin. (* I64.Width.convert.from.bin *)

Module nat0. (* I64.Width.convert.from.nat0 *)

(* I64.Width.convert.from.nat0.fast *)
Definition fast := convert.from.nat0.fast.

End nat0. (* I64.Width.convert.from.nat0 *)

End from. (* I64.Width.convert.from *)

End convert. (* I64.Width.convert *)

Module reinterpret. (* I64.Width.reinterpret *)

(* I64.Width.reinterpret.unsigned *)
Definition unsigned := reinterpret.unsigned.

End reinterpret. (* I64.Width.reinterpret *)

Module bit. (* I64.Width.bit *)

(* I64.Width.bit.sign *)
Definition sign := bit.sign.

End bit. (* I64.Width.bit *)

(* I64.Width.add *)
Definition add := add.
(* I64.Width.sub *)
Definition sub := sub.
(* I64.Width.negate *)
Definition negate := negate.
(* I64.Width.LessThan *)
Definition LessThan := LessThan.
(* I64.Width.LessThanOrEqualTo *)
Definition LessThanOrEqualTo := LessThanOrEqualTo.

Module add. (* I64.Width.add *)

Module with'. (* I64.Width.add.with' *)

(* I64.Width.add.with'.overflow *)
Definition overflow := add.with'.overflow.

End with'. (* I64.Width.add.with' *)

End add. (* I64.Width.add *)

Module sub. (* I64.Width.sub *)

Module with'. (* I64.Width.sub.with' *)

(* I64.Width.sub.with'.overflow *)
Definition overflow := sub.with'.overflow.

End with'. (* I64.Width.sub.with' *)

End sub. (* I64.Width.sub *)

(* I64.Width.compare *)
Definition compare := compare.
(* I64.Width.mul *)
Definition mul := mul.

Module mul. (* I64.Width.mul *)

Module with'. (* I64.Width.mul.with' *)

(* I64.Width.mul.with'.overflow *)
Definition overflow := mul.with'.overflow.

End with'. (* I64.Width.mul.with' *)

End mul. (* I64.Width.mul *)

(* I64.Width.half *)
Definition half :=
  1000000000000000000000000000000000000000000000000000000000000000%nat_fast.
(* I64.Width.modulus *)
Definition modulus := modulus.
(* I64.Width.beyond *)
Definition beyond :=
  11000000000000000000000000000000000000000000000000000000000000000%nat_fast.

Module order. (* I64.Width.order *)

Module strict. (* I64.Width.order.strict *)

(* I64.Width.order.strict.specification *)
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

End strict. (* I64.Width.order.strict *)

(* I64.Width.order.specification *)
Theorem specification : forall (x : T) (y : T), x <= y <-> x = y \/ x < y.
Proof.
  intros x y.
  divide et impera.
  - intro h.
    ipso &h.
  - intro h.
    ipso &h.
Qed.

End order. (* I64.Width.order *)

Module conversion. (* I64.Width.conversion *)

(* I64.Width.conversion.section *)
Definition section := I64.conversion.section.

(* I64.Width.conversion.comparison *)
Theorem comparison
  : forall (x : T) (y : T), compare x y = Bin.Signed.compare (convert.into.bin.signed x) (convert.into.bin.signed y).
Proof.
  intros x y.
  quod idem est.
Qed.

(* I64.Width.conversion.addition *)
Definition addition := I64.conversion.addition.
(* I64.Width.conversion.difference *)
Definition difference := I64.conversion.difference.

Module forward. (* I64.Width.conversion.forward *)

(* I64.Width.conversion.forward.specification *)
Theorem specification
  : forall (x : T),
      convert.into.bin.signed x
      = Bin.Signed.sub.nat0.fast (reinterpret.unsigned x)
          (Nat0.Fast.Positive modulus * Bit.convert.into.nat0.fast (bit.sign x))%nat0_fast.
Proof.
  intro x.
  quod idem est.
Qed.

End forward. (* I64.Width.conversion.forward *)

Module backward. (* I64.Width.conversion.backward *)

(* I64.Width.conversion.backward.specification *)
Theorem specification
  : forall (z : Bin.Signed),
      convert.from.bin.signed z
      = add (convert.from.nat0.fast (Bin.Signed.ramp z))
          (negate (convert.from.nat0.fast (Bin.Signed.ramp (Bin.Signed.negate z)))).
Proof.
  intro z.
  quod idem est.
Qed.

End backward. (* I64.Width.conversion.backward *)

Module boundedness. (* I64.Width.conversion.boundedness *)

(* I64.Width.conversion.boundedness.positive *)
Definition positive := I64.conversion.boundedness.positive.
(* I64.Width.conversion.boundedness.negative *)
Definition negative := I64.conversion.boundedness.negative.

End boundedness. (* I64.Width.conversion.boundedness *)

Module retraction. (* I64.Width.conversion.retraction *)

(* I64.Width.conversion.retraction.nonnegative *)
Definition nonnegative := I64.conversion.retraction.nonnegative.
(* I64.Width.conversion.retraction.negative *)
Definition negative := I64.conversion.retraction.negative.

End retraction. (* I64.Width.conversion.retraction *)

End conversion. (* I64.Width.conversion *)

Module reinterpretation. (* I64.Width.reinterpretation *)

(* I64.Width.reinterpretation.boundedness *)
Definition boundedness := I64.reinterpretation.boundedness.
(* I64.Width.reinterpretation.injectivity *)
Definition injectivity := @I64.reinterpretation.injectivity.
(* I64.Width.reinterpretation.multiplication *)
Definition multiplication := I64.reinterpretation.multiplication.
(* I64.Width.reinterpretation.reduction *)
Definition reduction := I64.reinterpretation.reduction.

Module reduction. (* I64.Width.reinterpretation.reduction *)

(* I64.Width.reinterpretation.reduction.additivity *)
Definition additivity := I64.reinterpretation.reduction.additivity.

(* I64.Width.reinterpretation.reduction.zero *)
Theorem zero : convert.from.nat0.fast Nat0.Fast.Zero = Zero.
Proof.
  quod idem est.
Qed.

End reduction. (* I64.Width.reinterpretation.reduction *)

End reinterpretation. (* I64.Width.reinterpretation *)

Module addition. (* I64.Width.addition *)

(* I64.Width.addition.associativity *)
Definition associativity := I64.addition.associativity.
(* I64.Width.addition.commutativity *)
Definition commutativity := I64.addition.commutativity.
(* I64.Width.addition.identity *)
Definition identity := I64.addition.identity.
(* I64.Width.addition.inverse *)
Definition inverse := I64.addition.inverse.

End addition. (* I64.Width.addition *)

Module multiplication. (* I64.Width.multiplication *)

(* I64.Width.multiplication.annihilation *)
Definition annihilation := I64.multiplication.annihilation.

Module left. (* I64.Width.multiplication.left *)

(* I64.Width.multiplication.left.negation *)
Definition negation := I64.multiplication.left.negation.

End left. (* I64.Width.multiplication.left *)

Module right. (* I64.Width.multiplication.right *)

(* I64.Width.multiplication.right.negation *)
Definition negation := I64.multiplication.right.negation.

End right. (* I64.Width.multiplication.right *)

End multiplication. (* I64.Width.multiplication *)

Module subtraction. (* I64.Width.subtraction *)

(* I64.Width.subtraction.specification *)
Definition specification := I64.subtraction.specification.

End subtraction. (* I64.Width.subtraction *)

Module flag. (* I64.Width.flag *)

Module addition. (* I64.Width.flag.addition *)

(* I64.Width.flag.addition.specification *)
Theorem specification
  : forall (x : T) (y : T),
      (pi_1 (add.with'.overflow x y))%prod
      = Bit.and (Bit.flip (Bit.xor (bit.sign x) (bit.sign y)))
          (Bit.xor (bit.sign (add x y)) (bit.sign x)).
Proof.
  intros x y.
  quod idem est.
Qed.

End addition. (* I64.Width.flag.addition *)

Module subtraction. (* I64.Width.flag.subtraction *)

(* I64.Width.flag.subtraction.specification *)
Theorem specification
  : forall (x : T) (y : T),
      (pi_1 (sub.with'.overflow x y))%prod
      = Bit.and (Bit.xor (bit.sign x) (bit.sign y)) (Bit.xor (bit.sign (sub x y)) (bit.sign x)).
Proof.
  intros x y.
  quod idem est.
Qed.

End subtraction. (* I64.Width.flag.subtraction *)

Module multiplication. (* I64.Width.flag.multiplication *)

(* I64.Width.flag.multiplication.specification *)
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

End multiplication. (* I64.Width.flag.multiplication *)

End flag. (* I64.Width.flag *)

Module minimum. (* I64.Width.minimum *)

(* I64.Width.minimum.specification *)
Theorem specification : convert.into.bin.signed Min = Bin.Signed.Negative half.
Proof.
  quod idem est.
Qed.

(* I64.Width.minimum.negation *)
Theorem negation : negate Min = Min.
Proof.
  quod idem est.
Qed.

End minimum. (* I64.Width.minimum *)

Module maximum. (* I64.Width.maximum *)

(* I64.Width.maximum.specification *)
Theorem specification : (convert.into.bin.signed Max + 1 = Bin.Signed.Positive half)%b.
Proof.
  quod idem est.
Qed.

(* I64.Width.maximum.positivity *)
Theorem positivity : (0 < convert.into.bin.signed Max)%b.
Proof.
  simpl Bin.Signed.LessThan in |- *.
  exists 111111111111111111111111111111111111111111111111111111111111111%nat_fast.
  quod idem est.
Qed.

End maximum. (* I64.Width.maximum *)

Module one. (* I64.Width.one *)

(* I64.Width.one.specification *)
Theorem specification : convert.into.bin.signed One = 1%b.
Proof.
  quod idem est.
Qed.

End one. (* I64.Width.one *)

Module modulus. (* I64.Width.modulus *)

(* I64.Width.modulus.specification *)
Theorem specification : (Bin.Signed.Positive modulus = Bin.Signed.Positive half + Bin.Signed.Positive half)%b.
Proof.
  quod idem est.
Qed.

(* I64.Width.modulus.wrapping *)
Theorem wrapping : convert.from.bin.signed (Bin.Signed.Positive modulus) = Zero.
Proof.
  quod idem est.
Qed.

End modulus. (* I64.Width.modulus *)

Module beyond. (* I64.Width.beyond *)

(* I64.Width.beyond.specification *)
Theorem specification : (Bin.Signed.Positive beyond = Bin.Signed.Positive modulus + Bin.Signed.Positive half)%b.
Proof.
  quod idem est.
Qed.

End beyond. (* I64.Width.beyond *)

End Width. (* I64.Width *)

Include Signed.Laws Width.

Instance I64_ordered
  : Ordered compare (<) :=
  {| Ordered.transitivity := @order.strict.transitivity
   ; Ordered.specification := comparison.specification
   ; Ordered.antisymmetry := comparison.antisymmetry |}.

End I64. (* I64 *)

Abbreviation I64 := I64.T.

Export (notations) I64.

(* A number of the type is written in decimal or hexadecimal under its
 * scope, [100%i64], [(-100)%i64] or [0x7F%i64], and a closed one prints
 * in decimal.
 *)
Number Notation I64.T I64.convert.from.numeral I64.convert.into.numeral
  : principia_i64_scope.

Bind Scope principia_i64_scope with I64.T.

(* An [I64] stands wherever a [Bin.Signed] is expected, read as its value in
 * two's complement; the conversion is printed where it happened.
 *)
Coercion I64.convert.into.bin.signed : I64 >-> Bin.Signed.
Add Printing Coercion I64.convert.into.bin.signed.

Existing Instance I64.I64_ordered.

Instance I64_add_monoid
  : Monoid I64.add I64.Zero :=
  {| Monoid.semigroup :=
      {| Semi.Group.associativity := I64.addition.associativity |}
   ; Monoid.identity := I64.addition.identity |}.

Instance I64_mul_monoid
  : Monoid I64.mul I64.One :=
  {| Monoid.semigroup :=
      {| Semi.Group.associativity := I64.multiplication.associativity |}
   ; Monoid.identity := I64.multiplication.identity |}.

Instance I64_add_commutative
  : Commutative I64.add :=
  {| Commutative.commutativity := I64.addition.commutativity |}.

Instance I64_mul_commutative
  : Commutative I64.mul :=
  {| Commutative.commutativity := I64.multiplication.commutativity |}.

Instance I64_add_group
  : Group I64.add I64.Zero I64.negate :=
  {| Group.monoid := I64_add_monoid
   ; Group.inverse := I64.addition.inverse |}.

Instance I64_add_abelian_group
  : Group.Abelian I64.add I64.Zero I64.negate :=
  {| Group.Abelian.group := I64_add_group
   ; Group.Abelian.commutative := I64_add_commutative |}.

Instance I64_ring
  : Ring I64.add I64.Zero I64.negate I64.mul I64.One :=
  {| Ring.abelian_group := I64_add_abelian_group
   ; Ring.monoid := I64_mul_monoid
   ; Ring.distributivity := I64.multiplication.distributivity.over.addition |}.
