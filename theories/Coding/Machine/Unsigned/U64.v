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
From Principia Require Import Coding.Machine.Word.W64.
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

(* An unsigned integer of sixty-four bits: eight [Byte]s read as a number from 0
 * to 18446744073709551615 (2^64 - 1), its arithmetic wrapping modulo
 * 18446744073709551616 (2^64). In this file
 * [10000000000000000000000000000000000000000000000000000000000000000] is 2^64,
 * written in binary digits.
 *)

Module U64. (* U64 *)

(* U64.T *)
Inductive T : Type :=
  | introduction : Byte -> Byte -> Byte -> Byte -> Byte -> Byte -> Byte -> Byte -> T.

Abbreviation U64 := T.

(* The number of values, 18446744073709551616 (2^64), the arithmetic wrapping
 * modulo it.
 *)
(* U64.modulus *)
(* [Nat.Fast] *)
Definition modulus := 10000000000000000000000000000000000000000000000000000000000000000%nat_fast.

(* U64.Zero *)
(* [U64] *)
Definition Zero := U64.introduction Byte.Zero Byte.Zero Byte.Zero Byte.Zero Byte.Zero Byte.Zero
  Byte.Zero Byte.Zero.

(* U64.One *)
(* [U64] *)
Definition One :=
  U64.introduction
    Byte.Zero
    Byte.Zero
    Byte.Zero
    Byte.Zero
    Byte.Zero
    Byte.Zero
    Byte.Zero
    (Byte.introduction
      0 0 0 0 0 0 0 1).

(* The greatest value, 18446744073709551615: every bit set. *)
(* U64.Max *)
(* [U64] *)
Definition Max :=
  U64.introduction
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
      1 1 1 1 1 1 1 1)
    (Byte.introduction
      1 1 1 1 1 1 1 1).

Module shift. (* U64.shift *)

Module left. (* U64.shift.left *)

Module nat. (* U64.shift.left.nat *)

(* [k] places toward the most significant end, a 0 coming in at the other,
 * read off the bits of [k]: [k :: 0] shifts by [k] twice, [k :: 1] twice and
 * then one place.
 *)
(* U64.shift.left.nat.fast *)
(* [U64 -> Nat.Fast -> U64] *)
Fixpoint fast (x : U64) (k : Nat.Fast) : U64 :=
  let place := fun (y : U64) .
    match y with
    | U64.introduction (Byte.introduction _ y62 y61 y60 y59 y58 y57 y56)
        (Byte.introduction y55 y54 y53 y52 y51 y50 y49 y48)
        (Byte.introduction y47 y46 y45 y44 y43 y42 y41 y40)
        (Byte.introduction y39 y38 y37 y36 y35 y34 y33 y32)
        (Byte.introduction y31 y30 y29 y28 y27 y26 y25 y24)
        (Byte.introduction y23 y22 y21 y20 y19 y18 y17 y16)
        (Byte.introduction y15 y14 y13 y12 y11 y10 y9 y8)
        (Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0) =>
        U64.introduction (Byte.introduction y62 y61 y60 y59 y58 y57 y56 y55)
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

End nat. (* U64.shift.left.nat *)

End left. (* U64.shift.left *)

(* From sixty-four places on, [1000000] in binary digits, every bit has left,
 * so the result is [Zero] without a step.
 *)
(* U64.shift.left *)
(* [U64 -> Nat0.Fast -> U64] *)
Definition left := fun (x : U64) (k : Nat0.Fast) .
  match k with
  | Nat0.Fast.Zero       => x
  | Nat0.Fast.Positive n =>
      match Nat.Fast.compare n 1000000%nat_fast with
      | Comparison.Less => left.nat.fast x n
      | _               => Zero
      end
  end.

Module right. (* U64.shift.right *)

Module nat. (* U64.shift.right.nat *)

(* [k] places toward the least significant end, a 0 coming in at the other,
 * read off the bits of [k]; [k :: 1] takes its one place first.
 *)
(* U64.shift.right.nat.fast *)
(* [U64 -> Nat.Fast -> U64] *)
Fixpoint fast (x : U64) (k : Nat.Fast) : U64 :=
  let place := fun (y : U64) .
    match y with
    | U64.introduction (Byte.introduction y63 y62 y61 y60 y59 y58 y57 y56)
        (Byte.introduction y55 y54 y53 y52 y51 y50 y49 y48)
        (Byte.introduction y47 y46 y45 y44 y43 y42 y41 y40)
        (Byte.introduction y39 y38 y37 y36 y35 y34 y33 y32)
        (Byte.introduction y31 y30 y29 y28 y27 y26 y25 y24)
        (Byte.introduction y23 y22 y21 y20 y19 y18 y17 y16)
        (Byte.introduction y15 y14 y13 y12 y11 y10 y9 y8)
        (Byte.introduction y7 y6 y5 y4 y3 y2 y1 _) =>
        U64.introduction (Byte.introduction 0 y63 y62 y61 y60 y59 y58 y57)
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

End nat. (* U64.shift.right.nat *)

End right. (* U64.shift.right *)

(* As [shift.left], [Zero] from sixty-four places on. *)
(* U64.shift.right *)
(* [U64 -> Nat0.Fast -> U64] *)
Definition right := fun (x : U64) (k : Nat0.Fast) .
  match k with
  | Nat0.Fast.Zero       => x
  | Nat0.Fast.Positive n =>
      match Nat.Fast.compare n 1000000%nat_fast with
      | Comparison.Less => right.nat.fast x n
      | _               => Zero
      end
  end.

End shift. (* U64.shift *)

Module append. (* U64.append *)

(* [x] with [b] written after its lowest bit, the highest bit dropped. *)
(* U64.append.bit *)
(* [Bit -> U64 -> U64] *)
Definition bit := fun (b : Bit) (x : U64) .
  match x with
  | U64.introduction (Byte.introduction _ x62 x61 x60 x59 x58 x57 x56)
      (Byte.introduction x55 x54 x53 x52 x51 x50 x49 x48)
      (Byte.introduction x47 x46 x45 x44 x43 x42 x41 x40)
      (Byte.introduction x39 x38 x37 x36 x35 x34 x33 x32)
      (Byte.introduction x31 x30 x29 x28 x27 x26 x25 x24)
      (Byte.introduction x23 x22 x21 x20 x19 x18 x17 x16)
      (Byte.introduction x15 x14 x13 x12 x11 x10 x9 x8)
      (Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0) =>
      U64.introduction (Byte.introduction x62 x61 x60 x59 x58 x57 x56 x55)
        (Byte.introduction x54 x53 x52 x51 x50 x49 x48 x47)
        (Byte.introduction x46 x45 x44 x43 x42 x41 x40 x39)
        (Byte.introduction x38 x37 x36 x35 x34 x33 x32 x31)
        (Byte.introduction x30 x29 x28 x27 x26 x25 x24 x23)
        (Byte.introduction x22 x21 x20 x19 x18 x17 x16 x15)
        (Byte.introduction x14 x13 x12 x11 x10 x9 x8 x7)
        (Byte.introduction x6 x5 x4 x3 x2 x1 x0 b)
  end.

End append. (* U64.append *)

Module add. (* U64.add *)

Module with'. (* U64.add.with' *)

(* The carry out and the sum of [carried + x + y], the carry rippling up from
 * the least significant place.
 *)
(* U64.add.with'.carry *)
(* [Bit -> U64 -> U64 -> Product Bit U64] *)
Definition carry := fun (carried : Bit) (x : U64) (y : U64) .
  match x with
  | U64.introduction (Byte.introduction x63 x62 x61 x60 x59 x58 x57 x56)
      (Byte.introduction x55 x54 x53 x52 x51 x50 x49 x48)
      (Byte.introduction x47 x46 x45 x44 x43 x42 x41 x40)
      (Byte.introduction x39 x38 x37 x36 x35 x34 x33 x32)
      (Byte.introduction x31 x30 x29 x28 x27 x26 x25 x24)
      (Byte.introduction x23 x22 x21 x20 x19 x18 x17 x16)
      (Byte.introduction x15 x14 x13 x12 x11 x10 x9 x8)
      (Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0) =>
      match y with
      | U64.introduction (Byte.introduction y63 y62 y61 y60 y59 y58 y57 y56)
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
            U64.introduction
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

End with'. (* U64.add.with' *)

End add. (* U64.add *)

(* U64.add *)
(* [U64 -> U64 -> U64] *)
Definition add := fun (x : U64) (y : U64) . (pi_2 (add.with'.carry 0 x y))%prod.

Notation "x + y" := (add x y) (only parsing)
  : principia_u64_scope.

Module sub. (* U64.sub *)

Module with'. (* U64.sub.with' *)

(* The borrow out and the difference of [x - y - borrowed], the borrow
 * rippling up as the carry does in [add.with'.carry].
 *)
(* U64.sub.with'.borrow *)
(* [Bit -> U64 -> U64 -> Product Bit U64] *)
Definition borrow := fun (borrowed : Bit) (x : U64) (y : U64) .
  match x with
  | U64.introduction (Byte.introduction x63 x62 x61 x60 x59 x58 x57 x56)
      (Byte.introduction x55 x54 x53 x52 x51 x50 x49 x48)
      (Byte.introduction x47 x46 x45 x44 x43 x42 x41 x40)
      (Byte.introduction x39 x38 x37 x36 x35 x34 x33 x32)
      (Byte.introduction x31 x30 x29 x28 x27 x26 x25 x24)
      (Byte.introduction x23 x22 x21 x20 x19 x18 x17 x16)
      (Byte.introduction x15 x14 x13 x12 x11 x10 x9 x8)
      (Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0) =>
      match y with
      | U64.introduction (Byte.introduction y63 y62 y61 y60 y59 y58 y57 y56)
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
            U64.introduction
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

End with'. (* U64.sub.with' *)

End sub. (* U64.sub *)

(* U64.sub *)
(* [U64 -> U64 -> U64] *)
Definition sub := fun (x : U64) (y : U64) . (pi_2 (sub.with'.borrow 0 x y))%prod.

Notation "x - y" := (sub x y) (only parsing)
  : principia_u64_scope.

(* The two's complement: [x] taken from [Zero], wrapping. *)
(* U64.negate *)
(* [U64 -> U64] *)
Definition negate := fun (x : U64) . sub Zero x.

Notation "- x" := (negate x)
  (at level 35, right associativity, only parsing)
  : principia_u64_scope.

(* [y]'s bits from the most significant, each step doubling the product so
 * far and adding [x] for a 1, all modulo 18446744073709551616.
 *)
(* U64.mul *)
(* [U64 -> U64 -> U64] *)
Definition mul := fun (x : U64) (y : U64) .
  let step := fun (p : U64) (b : Bit) .
    add (shift.left p 1%nat0_fast)
      match b with
      | 0%bit => Zero
      | 1%bit => x
      end in
  match y with
  | U64.introduction (Byte.introduction y63 y62 y61 y60 y59 y58 y57 y56)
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
  : principia_u64_scope.

Module convert. (* U64.convert *)

Module into. (* U64.convert.into *)

Module word. (* U64.convert.into.word *)

(* The bits of [x] as a [Word.W64], the same eight bytes. *)
(* U64.convert.into.word.w64 *)
(* [U64 -> Word.W64] *)
Definition w64 := fun (x : U64) .
  match x with
  | U64.introduction b7 b6 b5 b4 b3 b2 b1 b0 => Word.W64.introduction b7 b6 b5 b4 b3 b2 b1 b0
  end.

End word. (* U64.convert.into.word *)

Module nat0. (* U64.convert.into.nat0 *)

(* The bits read as a number in base two, the most significant first; [10]
 * is two in binary digits.
 *)
(* U64.convert.into.nat0.fast *)
(* [U64 -> Nat0.Fast] *)
Definition fast := fun (x : U64) .
  match x with
  | U64.introduction (Byte.introduction x63 x62 x61 x60 x59 x58 x57 x56)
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

End nat0. (* U64.convert.into.nat0 *)

Module bin. (* U64.convert.into.bin *)

(* The value as a [Bin.Signed], through [convert.into.nat0.fast]. *)
(* U64.convert.into.bin.signed *)
(* [U64 -> Bin.Signed] *)
Definition signed := fun (x : U64) . Bin.Signed.convert.from.nat0.fast (convert.into.nat0.fast x).

End bin. (* U64.convert.into.bin *)

(* [x] as a literal, in decimal. *)
(* U64.convert.into.numeral *)
(* [U64 -> Literal.Unsigned] *)
Definition numeral := fun (x : U64) .
  Literal.Unsigned.DEC (Nat0.Fast.convert.into.dec (convert.into.nat0.fast x)).

End into. (* U64.convert.into *)

Module from. (* U64.convert.from *)

Module word. (* U64.convert.from.word *)

(* The bits of [w] read as a number. *)
(* U64.convert.from.word.w64 *)
(* [Word.W64 -> U64] *)
Definition w64 := fun (w : Word.W64) .
  match w with
  | Word.W64.introduction b7 b6 b5 b4 b3 b2 b1 b0 => U64.introduction b7 b6 b5 b4 b3 b2 b1 b0
  end.

End word. (* U64.convert.from.word *)

Module nat. (* U64.convert.from.nat *)

(* [p] modulo 18446744073709551616, its bits appended from the most significant. *)
(* U64.convert.from.nat.fast *)
(* [Nat.Fast -> U64] *)
Fixpoint fast (p : Nat.Fast) : U64 :=
  match p with
  | Nat.Fast.Unity   => One
  | (p' :: 0)%nat_fast => append.bit 0 (fast p')
  | (p' :: 1)%nat_fast => append.bit 1 (fast p')
  end.

End nat. (* U64.convert.from.nat *)

Module nat0. (* U64.convert.from.nat0 *)

(* U64.convert.from.nat0.fast *)
(* [Nat0.Fast -> U64] *)
Definition fast := fun (n : Nat0.Fast) .
  match n with
  | Nat0.Fast.Zero       => Zero
  | Nat0.Fast.Positive p => convert.from.nat.fast p
  end.

End nat0. (* U64.convert.from.nat0 *)

Module bin. (* U64.convert.from.bin *)

(* [z] modulo 18446744073709551616 (2^64), a negative [z] counted down from
 * 18446744073709551616.
 *)
(* U64.convert.from.bin.signed *)
(* [Bin.Signed -> U64] *)
Definition signed := fun (z : Bin.Signed) .
  match z with
  | Bin.Signed.Negative p => negate (convert.from.nat.fast p)
  | Bin.Signed.Zero       => Zero
  | Bin.Signed.Positive p => convert.from.nat.fast p
  end.

End bin. (* U64.convert.from.bin *)

(* A literal of 0 to 18446744073709551615, in decimal or hexadecimal, read in
 * binary; any larger is refused.
 *)
(* U64.convert.from.numeral *)
(* [Literal.Unsigned -> Option U64] *)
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

End from. (* U64.convert.from *)

End convert. (* U64.convert *)

(* From here to the end of the module a [U64] stands where a [Nat0.Fast] is
 * expected, read as its value; the conversion is printed.
 *)
Local Coercion convert.into.nat0.fast : T >-> Nat0.Fast.
Add Printing Coercion convert.into.nat0.fast.

Module mul. (* U64.mul *)

Module with'. (* U64.mul.with' *)

(* The flag and the wrapped product: the flag is set when the product of the
 * values is not below the modulus, as the high half of the full product is
 * then not zero.
 *)
(* U64.mul.with'.overflow *)
(* [U64 -> U64 -> Product Bit U64] *)
Definition overflow := fun (x : U64) (y : U64) .
  (match Nat0.Fast.compare (convert.into.nat0.fast x * convert.into.nat0.fast y)%nat0_fast
          (Nat0.Fast.Positive modulus) with
    | Comparison.Less    => 0%bit
    | Comparison.Equal   => 1%bit
    | Comparison.Greater => 1%bit
    end,
    mul x y)%prod.

End with'. (* U64.mul.with' *)

End mul. (* U64.mul *)

(* The quotient through [Nat0.Fast], [None] when [y] is zero. It is at most
 * [x], so it always fits.
 *)
(* U64.divide *)
(* [U64 -> U64 -> Option U64] *)
Definition divide := fun (x : U64) (y : U64) .
  match convert.into.nat0.fast y with
  | Nat0.Fast.Zero       => None
  | Nat0.Fast.Positive d => Some (convert.from.nat0.fast (x /. d)%nat0_fast)
  end.

Notation "x /. y" := (divide x y) (only parsing)
  : principia_u64_scope.

(* The remainder through [Nat0.Fast], [None] when [y] is zero. *)
(* U64.modulo *)
(* [U64 -> U64 -> Option U64] *)
Definition modulo := fun (x : U64) (y : U64) .
  match convert.into.nat0.fast y with
  | Nat0.Fast.Zero       => None
  | Nat0.Fast.Positive d => Some (convert.from.nat0.fast (x %. d)%nat0_fast)
  end.

Notation "x %. y" := (modulo x y) (only parsing)
  : principia_u64_scope.

(* U64.LessThan *)
(* [U64 -> U64 -> Prop] *)
Definition LessThan := fun (x : U64) (y : U64) .
  (convert.into.nat0.fast x < convert.into.nat0.fast y)%nat0_fast.

Notation "x < y" := (LessThan x y) (only parsing)
  : principia_u64_scope.

(* U64.LessThanOrEqualTo *)
(* [U64 -> U64 -> Prop] *)
Definition LessThanOrEqualTo := Closure.Reflexive LessThan.

Notation "x <= y" := (LessThanOrEqualTo x y) (only parsing)
  : principia_u64_scope.

Notation "x > y" := (LessThan y x) (only parsing)
  : principia_u64_scope.
Notation "x >= y" := (LessThanOrEqualTo y x) (only parsing)
  : principia_u64_scope.

Notation "'(<)'" := LessThan (only parsing)
  : principia_u64_scope.
Notation "'(<=)'" := LessThanOrEqualTo (only parsing)
  : principia_u64_scope.

(* U64.compare *)
(* [U64 -> U64 -> Comparison] *)
Definition compare := fun (x : U64) (y : U64) .
  Nat0.Fast.compare (convert.into.nat0.fast x) (convert.into.nat0.fast y).

(* [U64 -> U64 -> Bool] *)
Abbreviation equal_to := (Ordered.equal_to compare).

(* [U64 -> U64 -> Bool] *)
Abbreviation less_than_or_equal_to := (Ordered.less_than_or_equal_to compare).

(* [U64 -> U64 -> Bool] *)
Abbreviation less_than := (Ordered.less_than compare).

(* [U64 -> U64 -> Bool] *)
Abbreviation greater_than_or_equal_to := (Ordered.greater_than_or_equal_to compare).

(* [U64 -> U64 -> Bool] *)
Abbreviation greater_than := (Ordered.greater_than compare).

(* [U64 -> U64 -> U64] *)
Abbreviation min := (Ordered.min compare).

(* [U64 -> U64 -> U64] *)
Abbreviation max := (Ordered.max compare).

Local Open Scope principia_u64_scope.

Module conversion. (* U64.conversion *)

(* U64.conversion.zero *)
Theorem zero : convert.into.nat0.fast Zero = 0%nat0_fast.
Proof.
  quod idem est.
Qed.

(* U64.conversion.one *)
Theorem one : convert.into.nat0.fast One = 1%nat0_fast.
Proof.
  quod idem est.
Qed.

(* U64.conversion.boundedness *)
Theorem boundedness : forall (x : U64), (x < modulus)%nat0_fast.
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

(* U64.conversion.injectivity *)
Theorem injectivity
  : forall {x : U64} {y : U64}, convert.into.nat0.fast x = convert.into.nat0.fast y -> x = y.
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
(* U64.conversion.carry *)
Theorem carry
  : forall (carry : Bit) (x : U64) (y : U64),
      (Bit.convert.into.nat0.fast carry + x + y
        = modulus * Bit.convert.into.nat0.fast (pi_1 (add.with'.carry carry x y))%prod
          + (pi_2 (add.with'.carry carry x y))%prod)%nat0_fast.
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

(* U64.conversion.borrow *)
Theorem borrow
  : forall (borrow : Bit) (x : U64) (y : U64),
      (x + modulus * Bit.convert.into.nat0.fast (pi_1 (sub.with'.borrow borrow x y))%prod
        = y + Bit.convert.into.nat0.fast borrow
          + (pi_2 (sub.with'.borrow borrow x y))%prod)%nat0_fast.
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

(* U64.conversion.addition *)
Theorem addition
  : forall (x : U64) (y : U64),
      (convert.into.nat0.fast (x + y)%u64 = (x + y) %. modulus)%nat0_fast.
Proof.
  intros x y.
  lemma witness
    : (Bit.convert.into.nat0.fast (pi_1 (add.with'.carry 0 &x &y))%prod * modulus
        + convert.into.nat0.fast (&x + &y)%u64
        = convert.into.nat0.fast &x + convert.into.nat0.fast &y
      /\ convert.into.nat0.fast (&x + &y)%u64 < modulus)%nat0_fast.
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

(* U64.conversion.subtraction *)
Theorem subtraction
  : forall (x : U64) (y : U64),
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

(* U64.conversion.negation *)
Theorem negation
  : forall (x : U64),
      (((- x)%u64 + x) %. modulus = 0)%nat0_fast.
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
(* U64.conversion.appending *)
Theorem appending
  : forall (b : Bit) (x : U64),
      (convert.into.nat0.fast (append.bit b x)
        = (10 * x + Bit.convert.into.nat0.fast b) %. modulus)%nat0_fast.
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
        + convert.into.nat0.fast
            (append.bit &b
              (U64.introduction (Byte.introduction &x63 &x62 &x61 &x60 &x59 &x58 &x57 &x56)
                (Byte.introduction &x55 &x54 &x53 &x52 &x51 &x50 &x49 &x48)
                (Byte.introduction &x47 &x46 &x45 &x44 &x43 &x42 &x41 &x40)
                (Byte.introduction &x39 &x38 &x37 &x36 &x35 &x34 &x33 &x32)
                (Byte.introduction &x31 &x30 &x29 &x28 &x27 &x26 &x25 &x24)
                (Byte.introduction &x23 &x22 &x21 &x20 &x19 &x18 &x17 &x16)
                (Byte.introduction &x15 &x14 &x13 &x12 &x11 &x10 &x9 &x8)
                (Byte.introduction &x7 &x6 &x5 &x4 &x3 &x2 &x1 &x0)))
        = 10
            * convert.into.nat0.fast
                (U64.introduction
                  (Byte.introduction &x63 &x62 &x61 &x60 &x59 &x58 &x57 &x56)
                  (Byte.introduction &x55 &x54 &x53 &x52 &x51 &x50 &x49 &x48)
                  (Byte.introduction &x47 &x46 &x45 &x44 &x43 &x42 &x41 &x40)
                  (Byte.introduction &x39 &x38 &x37 &x36 &x35 &x34 &x33 &x32)
                  (Byte.introduction &x31 &x30 &x29 &x28 &x27 &x26 &x25 &x24)
                  (Byte.introduction &x23 &x22 &x21 &x20 &x19 &x18 &x17 &x16)
                  (Byte.introduction &x15 &x14 &x13 &x12 &x11 &x10 &x9 &x8)
                  (Byte.introduction &x7 &x6 &x5 &x4 &x3 &x2 &x1 &x0))
          + Bit.convert.into.nat0.fast &b
      /\ convert.into.nat0.fast
          (append.bit &b
            (U64.introduction (Byte.introduction &x63 &x62 &x61 &x60 &x59 &x58 &x57 &x56)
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
        (conversion.boundedness
          (append.bit &b
            (U64.introduction (Byte.introduction &x63 &x62 &x61 &x60 &x59 &x58 &x57 &x56)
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

(* U64.conversion.reduction *)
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

(* U64.conversion.section *)
Theorem section : forall (x : U64), convert.from.nat0.fast (convert.into.nat0.fast x) = x.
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

Module shifting. (* U64.conversion.shifting *)

Module left. (* U64.conversion.shifting.left *)

(* U64.conversion.shifting.left.doubling *)
Lemma doubling
  : forall (x : U64),
      (convert.into.nat0.fast (shift.left x 1%nat0_fast) = (10 * x) %. modulus)%nat0_fast.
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
  match (Nat0.Fast.addition.identity (10 * convert.into.nat0.fast &x)%nat0_fast)
  with | _ sum end.
  leibniz &appended, (conversion.appending 0 &x) in |- *.
  simpl Bit.convert.into.nat0.fast in |- *.
  leibniz &sum in |- *.
  quod idem est.
Qed.

End left. (* U64.conversion.shifting.left *)

(* U64.conversion.shifting.left *)
Theorem left
  : forall (x : U64) (k : Nat0.Fast),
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
    : forall (y : U64),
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
    : forall (n : Nat.Fast) (y : U64),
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
    : forall (y : U64),
        convert.into.nat0.fast (shift.left.nat.fast y 1000000%nat_fast) = 0%nat0_fast.
  {
    intros y.
    match &y with | introduction yb7 yb6 yb5 yb4 yb3 yb2 yb1 yb0 end.
    match &yb7 with | introduction y63 y62 y61 y60 y59 y58 y57 y56 end.
    match &yb6 with | introduction y55 y54 y53 y52 y51 y50 y49 y48 end.
    match &yb5 with | introduction y47 y46 y45 y44 y43 y42 y41 y40 end.
    match &yb4 with | introduction y39 y38 y37 y36 y35 y34 y33 y32 end.
    match &yb3 with | introduction y31 y30 y29 y28 y27 y26 y25 y24 end.
    match &yb2 with | introduction y23 y22 y21 y20 y19 y18 y17 y16 end.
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
  - match (Nat.Fast.compare &n 1000000%nat_fast) with | | | end |- c.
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
      match (Nat.Fast.comparison.specification &n 1000000%nat_fast) with | _ equality end.
      modus aequans &equality, &c |- e.
      leibniz
        &cleared, conversion.zero, &e, <- (&placed 1000000%nat_fast &x), (&emptied &x)
        in |- *.
      quod idem est.
    + lemma cleared : shift.left &x (Nat0.Fast.Positive &n) = Zero.
      {
        simpl in |- *.
        leibniz &c in |- *.
        quod idem est.
      }
      modus aequans (Ordered.comparison.strict.transposition.specification &n 1000000%nat_fast), &c
        |- below.
      simpl Nat.Fast.LessThan in &below.
      match &below with | j e end.
      leibniz
        &cleared,
        conversion.zero,
        <- &e,
        (&additivity (convert.into.nat0.fast &x) 1000000%nat_fast &j),
        <- (&absorbed
              (Nat0.Fast.shift.left
                (convert.into.nat0.fast &x) (Nat0.Fast.Positive 1000000%nat_fast))
              (Nat0.Fast.Positive &j)),
        <- (&placed 1000000%nat_fast &x),
        (&emptied &x),
        (&vanishing (Nat0.Fast.Positive &j))
        in |- *.
      quod idem est.
Qed.

Module right. (* U64.conversion.shifting.right *)

(* U64.conversion.shifting.right.halving *)
Lemma halving
  : forall (x : U64),
      convert.into.nat0.fast (shift.right x 1%nat0_fast) = Nat0.Fast.halve x.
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
  ipso
    (symm
      (Bit.conversion.binary.halving
        (convert.into.nat0.fast
          (shift.right
            (U64.introduction (Byte.introduction &x63 &x62 &x61 &x60 &x59 &x58 &x57 &x56)
              (Byte.introduction &x55 &x54 &x53 &x52 &x51 &x50 &x49 &x48)
              (Byte.introduction &x47 &x46 &x45 &x44 &x43 &x42 &x41 &x40)
              (Byte.introduction &x39 &x38 &x37 &x36 &x35 &x34 &x33 &x32)
              (Byte.introduction &x31 &x30 &x29 &x28 &x27 &x26 &x25 &x24)
              (Byte.introduction &x23 &x22 &x21 &x20 &x19 &x18 &x17 &x16)
              (Byte.introduction &x15 &x14 &x13 &x12 &x11 &x10 &x9 &x8)
              (Byte.introduction &x7 &x6 &x5 &x4 &x3 &x2 &x1 &x0))
            1%nat0_fast))
        &x0)).
Qed.

End right. (* U64.conversion.shifting.right *)

(* U64.conversion.shifting.right *)
Theorem right
  : forall (x : U64) (k : Nat0.Fast),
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
    : forall (y : U64),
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
    : forall (n : Nat.Fast) (y : U64),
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
    : forall (y : U64),
        convert.into.nat0.fast (shift.right.nat.fast y 1000000%nat_fast) = 0%nat0_fast.
  {
    intros y.
    match &y with | introduction yb7 yb6 yb5 yb4 yb3 yb2 yb1 yb0 end.
    match &yb7 with | introduction y63 y62 y61 y60 y59 y58 y57 y56 end.
    match &yb6 with | introduction y55 y54 y53 y52 y51 y50 y49 y48 end.
    match &yb5 with | introduction y47 y46 y45 y44 y43 y42 y41 y40 end.
    match &yb4 with | introduction y39 y38 y37 y36 y35 y34 y33 y32 end.
    match &yb3 with | introduction y31 y30 y29 y28 y27 y26 y25 y24 end.
    match &yb2 with | introduction y23 y22 y21 y20 y19 y18 y17 y16 end.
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
  - match (Nat.Fast.compare &n 1000000%nat_fast) with | | | end |- c.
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
      match (Nat.Fast.comparison.specification &n 1000000%nat_fast) with | _ equality end.
      modus aequans &equality, &c |- e.
      leibniz
        &cleared, conversion.zero, &e, <- (&placed 1000000%nat_fast &x), (&emptied &x)
        in |- *.
      quod idem est.
    + lemma cleared : shift.right &x (Nat0.Fast.Positive &n) = Zero.
      {
        simpl in |- *.
        leibniz &c in |- *.
        quod idem est.
      }
      modus aequans (Ordered.comparison.strict.transposition.specification &n 1000000%nat_fast), &c
        |- below.
      simpl Nat.Fast.LessThan in &below.
      match &below with | j e end.
      leibniz
        &cleared,
        conversion.zero,
        <- &e,
        (&additivity (convert.into.nat0.fast &x) 1000000%nat_fast &j),
        <- (&placed 1000000%nat_fast &x),
        (&emptied &x),
        (&vanishing &j)
        in |- *.
      quod idem est.
Qed.

End shifting. (* U64.conversion.shifting *)

Module multiplication. (* U64.conversion.multiplication *)

(* One step of [mul]: the product so far doubled, plus [x] for a 1. *)
(* U64.conversion.multiplication.step *)
Lemma step
  : forall (x : U64) (p : U64) (h : Nat0.Fast) (b : Bit),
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

End multiplication. (* U64.conversion.multiplication *)

(* U64.conversion.multiplication *)
Theorem multiplication
  : forall (x : U64) (y : U64),
      (convert.into.nat0.fast (x * y)%u64 = (x * y) %. modulus)%nat0_fast.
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
    (conversion.multiplication.step _ _ _ _
    (conversion.multiplication.step _ _ _ _
    (conversion.multiplication.step _ _ _ _
    (conversion.multiplication.step _ _ _ _ &base
    )))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).
Qed.

(* U64.conversion.division *)
Theorem division
  : forall (x : U64) (y : U64) (d : Nat.Fast),
      convert.into.nat0.fast y = Nat0.Fast.Positive d
      -> Option.map convert.into.nat0.fast (x /. y)%u64 = Some (x /. d)%nat0_fast.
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

(* U64.conversion.modulo *)
Theorem modulo
  : forall (x : U64) (y : U64) (d : Nat.Fast),
      convert.into.nat0.fast y = Nat0.Fast.Positive d
      -> Option.map convert.into.nat0.fast (x %. y)%u64 = Some (x %. d)%nat0_fast.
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

Module bin. (* U64.conversion.bin *)

Module signed. (* U64.conversion.bin.signed *)

(* U64.conversion.bin.signed.section *)
Theorem section : forall (x : U64), convert.from.bin.signed (convert.into.bin.signed x) = x.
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

End signed. (* U64.conversion.bin.signed *)

End bin. (* U64.conversion.bin *)

Module word. (* U64.conversion.word *)

Module w64. (* U64.conversion.word.w64 *)

(* U64.conversion.word.w64.retraction *)
Theorem retraction : forall (w : Word.W64), convert.into.word.w64 (convert.from.word.w64 w) = w.
Proof.
  intros w.
  match &w with | introduction b7 b6 b5 b4 b3 b2 b1 b0 end.
  quod idem est.
Qed.

(* U64.conversion.word.w64.section *)
Theorem section : forall (x : U64), convert.from.word.w64 (convert.into.word.w64 x) = x.
Proof.
  intros x.
  match &x with | introduction b7 b6 b5 b4 b3 b2 b1 b0 end.
  quod idem est.
Qed.

End w64. (* U64.conversion.word.w64 *)

End word. (* U64.conversion.word *)

End conversion. (* U64.conversion *)

(* [U64] as a [Modular.Width]: its values are the residues modulo
 * 18446744073709551616, and the laws of addition, subtraction and
 * multiplication are read through them.
 *)
Module Residue <: Modular.Width. (* U64.Residue *)

(* U64.Residue.T *)
Definition T := T.
(* U64.Residue.Zero *)
Definition Zero := Zero.
(* U64.Residue.One *)
Definition One := One.

Module convert. (* U64.Residue.convert *)

Module into. (* U64.Residue.convert.into *)

Module nat0. (* U64.Residue.convert.into.nat0 *)

(* U64.Residue.convert.into.nat0.fast *)
Definition fast := convert.into.nat0.fast.

End nat0. (* U64.Residue.convert.into.nat0 *)

End into. (* U64.Residue.convert.into *)

End convert. (* U64.Residue.convert *)

(* U64.Residue.add *)
Definition add := add.
(* U64.Residue.sub *)
Definition sub := sub.
(* U64.Residue.negate *)
Definition negate := negate.
(* U64.Residue.mul *)
Definition mul := mul.
(* U64.Residue.modulus *)
Definition modulus := modulus.

Module conversion. (* U64.Residue.conversion *)

(* U64.Residue.conversion.zero *)
Definition zero := U64.conversion.zero.
(* U64.Residue.conversion.one *)
Definition one := U64.conversion.one.
(* U64.Residue.conversion.boundedness *)
Definition boundedness := U64.conversion.boundedness.
(* U64.Residue.conversion.injectivity *)
Definition injectivity := @U64.conversion.injectivity.
(* U64.Residue.conversion.addition *)
Definition addition := U64.conversion.addition.
(* U64.Residue.conversion.subtraction *)
Definition subtraction := U64.conversion.subtraction.
(* U64.Residue.conversion.negation *)
Definition negation := U64.conversion.negation.
(* U64.Residue.conversion.multiplication *)
Definition multiplication := U64.conversion.multiplication.

End conversion. (* U64.Residue.conversion *)

End Residue. (* U64.Residue *)

Include Modular.Laws Residue.

(* [U64] as an [Unsigned.Width]: its operations, the laws above, and its
 * modulus, 18446744073709551616. The facts about fixed values are closed
 * computations, checked by the kernel.
 *)
Module Width <: Unsigned.Width. (* U64.Width *)

(* U64.Width.T *)
Definition T := T.
(* U64.Width.Zero *)
Definition Zero := Zero.
(* U64.Width.One *)
Definition One := One.
(* U64.Width.Max *)
Definition Max := Max.

Module convert. (* U64.Width.convert *)

Module into. (* U64.Width.convert.into *)

Module nat0. (* U64.Width.convert.into.nat0 *)

(* U64.Width.convert.into.nat0.fast *)
Definition fast := convert.into.nat0.fast.

End nat0. (* U64.Width.convert.into.nat0 *)

End into. (* U64.Width.convert.into *)

End convert. (* U64.Width.convert *)

(* U64.Width.add *)
Definition add := add.
(* U64.Width.sub *)
Definition sub := sub.
(* U64.Width.LessThan *)
Definition LessThan := LessThan.
(* U64.Width.LessThanOrEqualTo *)
Definition LessThanOrEqualTo := LessThanOrEqualTo.

Module add. (* U64.Width.add *)

Module with'. (* U64.Width.add.with' *)

(* U64.Width.add.with'.carry *)
Definition carry := add.with'.carry.

End with'. (* U64.Width.add.with' *)

End add. (* U64.Width.add *)

Module sub. (* U64.Width.sub *)

Module with'. (* U64.Width.sub.with' *)

(* U64.Width.sub.with'.borrow *)
Definition borrow := sub.with'.borrow.

End with'. (* U64.Width.sub.with' *)

End sub. (* U64.Width.sub *)

(* U64.Width.compare *)
Definition compare := compare.
(* U64.Width.mul *)
Definition mul := mul.

Module mul. (* U64.Width.mul *)

Module with'. (* U64.Width.mul.with' *)

(* U64.Width.mul.with'.overflow *)
Definition overflow := mul.with'.overflow.

End with'. (* U64.Width.mul.with' *)

End mul. (* U64.Width.mul *)

(* U64.Width.modulus *)
Definition modulus := modulus.

Module order. (* U64.Width.order *)

Module strict. (* U64.Width.order.strict *)

(* U64.Width.order.strict.specification *)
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

End strict. (* U64.Width.order.strict *)

(* U64.Width.order.specification *)
Theorem specification : forall (x : T) (y : T), x <= y <-> x = y \/ x < y.
Proof.
  intros x y.
  divide et impera.
  - intro h.
    ipso &h.
  - intro h.
    ipso &h.
Qed.

End order. (* U64.Width.order *)

Module conversion. (* U64.Width.conversion *)

(* U64.Width.conversion.zero *)
Definition zero := U64.conversion.zero.
(* U64.Width.conversion.one *)
Definition one := U64.conversion.one.
(* U64.Width.conversion.boundedness *)
Definition boundedness := U64.conversion.boundedness.
(* U64.Width.conversion.injectivity *)
Definition injectivity := @U64.conversion.injectivity.

(* U64.Width.conversion.comparison *)
Theorem comparison
  : forall (x : T) (y : T),
      compare x y = Nat0.Fast.compare (convert.into.nat0.fast x) (convert.into.nat0.fast y).
Proof.
  intros x y.
  quod idem est.
Qed.

(* U64.Width.conversion.multiplication *)
Definition multiplication := U64.conversion.multiplication.

End conversion. (* U64.Width.conversion *)

Module flag. (* U64.Width.flag *)

Module addition. (* U64.Width.flag.addition *)

(* U64.Width.flag.addition.specification *)
Theorem specification
  : forall (x : T) (y : T),
      (convert.into.nat0.fast x + convert.into.nat0.fast y
        = Nat0.Fast.Positive modulus
          * Bit.convert.into.nat0.fast (pi_1 (add.with'.carry 0 x y))%prod
          + convert.into.nat0.fast (add x y))%nat0_fast.
Proof.
  intros x y.
  ipso (U64.conversion.carry 0 &x &y).
Qed.

End addition. (* U64.Width.flag.addition *)

Module subtraction. (* U64.Width.flag.subtraction *)

(* U64.Width.flag.subtraction.specification *)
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
    := U64.conversion.borrow 0 &x &y.
  match (Nat0.Fast.addition.identity (convert.into.nat0.fast &y)) with | _ r end.
  leibniz &r in &b.
  ipso &b.
Qed.

End subtraction. (* U64.Width.flag.subtraction *)

Module multiplication. (* U64.Width.flag.multiplication *)

(* U64.Width.flag.multiplication.specification *)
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

End multiplication. (* U64.Width.flag.multiplication *)

End flag. (* U64.Width.flag *)

Module maximum. (* U64.Width.maximum *)

(* U64.Width.maximum.specification *)
Theorem specification : (convert.into.nat0.fast Max + 1 = Nat0.Fast.Positive modulus)%nat0_fast.
Proof.
  quod idem est.
Qed.

End maximum. (* U64.Width.maximum *)

End Width. (* U64.Width *)

Include Unsigned.Laws Width.

Instance U64_ordered
  : Ordered compare (<) :=
  {| Ordered.transitivity := @order.strict.transitivity
   ; Ordered.specification := comparison.specification
   ; Ordered.antisymmetry := comparison.antisymmetry |}.

End U64. (* U64 *)

Abbreviation U64 := U64.T.

Export (notations) U64.

(* A number of the type is written in decimal or hexadecimal under its
 * scope, [200%u64] or [0xFF%u64], and a closed one prints in decimal.
 *)
Number Notation U64.T U64.convert.from.numeral U64.convert.into.numeral
  : principia_u64_scope.

Bind Scope principia_u64_scope with U64.T.

(* A [U64] stands wherever a [Nat0.Fast] is expected, read as its value; the
 * conversion is printed where it happened.
 *)
Coercion U64.convert.into.nat0.fast : U64 >-> Nat0.Fast.
Add Printing Coercion U64.convert.into.nat0.fast.

Existing Instance U64.U64_ordered.

Instance U64_add_monoid
  : Monoid U64.add U64.Zero :=
  {| Monoid.semigroup :=
      {| Semi.Group.associativity := U64.addition.associativity |}
   ; Monoid.identity := U64.addition.identity |}.

Instance U64_mul_monoid
  : Monoid U64.mul U64.One :=
  {| Monoid.semigroup :=
      {| Semi.Group.associativity := U64.multiplication.associativity |}
   ; Monoid.identity := U64.multiplication.identity |}.

Instance U64_add_commutative
  : Commutative U64.add :=
  {| Commutative.commutativity := U64.addition.commutativity |}.

Instance U64_mul_commutative
  : Commutative U64.mul :=
  {| Commutative.commutativity := U64.multiplication.commutativity |}.

Instance U64_add_group
  : Group U64.add U64.Zero U64.negate :=
  {| Group.monoid := U64_add_monoid
   ; Group.inverse := U64.addition.inverse |}.

Instance U64_add_abelian_group
  : Group.Abelian U64.add U64.Zero U64.negate :=
  {| Group.Abelian.group := U64_add_group
   ; Group.Abelian.commutative := U64_add_commutative |}.

Instance U64_ring
  : Ring U64.add U64.Zero U64.negate U64.mul U64.One :=
  {| Ring.abelian_group := U64_add_abelian_group
   ; Ring.monoid := U64_mul_monoid
   ; Ring.distributivity := U64.multiplication.distributivity.over.addition |}.
