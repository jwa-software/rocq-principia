(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Coding.Machine.Bit.
From Principia Require Import Coding.Machine.Byte.
From Principia Require Import Coding.Machine.Endian.
From Principia Require Import Coding.Machine.Word.
From Principia Require Import Core.All.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Literal.Literal.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Typeclass.Comparable.

Local Unset Elimination Schemes.

Module Word. (* Word *)

Module W64. (* Word.W64 *)

(* Sixty-four bits as eight bytes, the most significant first. A double word
 * has no byte order of its own; an order comes in only where it is laid out
 * as bytes, by [convert.into.bytes].
 *)
(* Word.W64.T *)
Inductive T : Type :=
  | introduction : Byte -> Byte -> Byte -> Byte -> Byte -> Byte -> Byte -> Byte -> T.

Abbreviation W64 := T.

Module byte. (* Word.W64.byte *)

(* The most significant byte; [byte.six] to [byte.zero] follow down in
 * significance.
 *)
(* Word.W64.byte.seven *)
(* [W64 -> Byte] *)
Definition seven := fun (x : W64) .
  match x with
  | Word.W64.introduction b7 _ _ _ _ _ _ _ => b7
  end.

(* Word.W64.byte.six *)
(* [W64 -> Byte] *)
Definition six := fun (x : W64) .
  match x with
  | Word.W64.introduction _ b6 _ _ _ _ _ _ => b6
  end.

(* Word.W64.byte.five *)
(* [W64 -> Byte] *)
Definition five := fun (x : W64) .
  match x with
  | Word.W64.introduction _ _ b5 _ _ _ _ _ => b5
  end.

(* Word.W64.byte.four *)
(* [W64 -> Byte] *)
Definition four := fun (x : W64) .
  match x with
  | Word.W64.introduction _ _ _ b4 _ _ _ _ => b4
  end.

(* Word.W64.byte.three *)
(* [W64 -> Byte] *)
Definition three := fun (x : W64) .
  match x with
  | Word.W64.introduction _ _ _ _ b3 _ _ _ => b3
  end.

(* Word.W64.byte.two *)
(* [W64 -> Byte] *)
Definition two := fun (x : W64) .
  match x with
  | Word.W64.introduction _ _ _ _ _ b2 _ _ => b2
  end.

(* Word.W64.byte.one *)
(* [W64 -> Byte] *)
Definition one := fun (x : W64) .
  match x with
  | Word.W64.introduction _ _ _ _ _ _ b1 _ => b1
  end.

(* Word.W64.byte.zero *)
(* [W64 -> Byte] *)
Definition zero := fun (x : W64) .
  match x with
  | Word.W64.introduction _ _ _ _ _ _ _ b0 => b0
  end.

End byte. (* Word.W64.byte *)

Module bit. (* Word.W64.bit *)

(* The most significant bit. *)
(* Word.W64.bit.highest *)
(* [W64 -> Bit] *)
Definition highest := fun (x : W64) .
  match x with
  | Word.W64.introduction x7 _ _ _ _ _ _ _ => Byte.bit.highest x7
  end.

End bit. (* Word.W64.bit *)

(* Word.W64.Zero *)
(* [W64] *)
Definition Zero :=
  Word.W64.introduction
    Byte.Zero Byte.Zero Byte.Zero Byte.Zero Byte.Zero Byte.Zero Byte.Zero Byte.Zero.

(* The number of values, 18446744073709551616 (2^64), written in binary
 * digits.
 *)
(* Word.W64.modulus *)
(* [Nat.Fast] *)
Definition modulus :=
  10000000000000000000000000000000000000000000000000000000000000000%nat_fast.

(* Word.W64.flip *)
(* [W64 -> W64] *)
Definition flip := fun (x : W64) .
  Word.W64.introduction
    (Byte.flip (byte.seven x)) (Byte.flip (byte.six x)) (Byte.flip (byte.five x)) (Byte.flip (byte.four x))
    (Byte.flip (byte.three x)) (Byte.flip (byte.two x)) (Byte.flip (byte.one x)) (Byte.flip (byte.zero x)).

Notation "~. x" := (flip x) (only parsing)
  : principia_w64_scope.

(* Byte by byte. *)
(* Word.W64.and *)
(* [W64 -> W64 -> W64] *)
Definition and := fun (x : W64) (y : W64) .
  Word.W64.introduction
    (Byte.and (byte.seven x) (byte.seven y)) (Byte.and (byte.six x) (byte.six y))
    (Byte.and (byte.five x) (byte.five y)) (Byte.and (byte.four x) (byte.four y))
    (Byte.and (byte.three x) (byte.three y)) (Byte.and (byte.two x) (byte.two y))
    (Byte.and (byte.one x) (byte.one y)) (Byte.and (byte.zero x) (byte.zero y)).

Notation "x &. y" := (and x y) (only parsing)
  : principia_w64_scope.

(* Word.W64.or *)
(* [W64 -> W64 -> W64] *)
Definition or := fun (x : W64) (y : W64) .
  Word.W64.introduction
    (Byte.or (byte.seven x) (byte.seven y)) (Byte.or (byte.six x) (byte.six y))
    (Byte.or (byte.five x) (byte.five y)) (Byte.or (byte.four x) (byte.four y))
    (Byte.or (byte.three x) (byte.three y)) (Byte.or (byte.two x) (byte.two y))
    (Byte.or (byte.one x) (byte.one y)) (Byte.or (byte.zero x) (byte.zero y)).

Notation "x |. y" := (or x y) (only parsing)
  : principia_w64_scope.

(* Word.W64.xor *)
(* [W64 -> W64 -> W64] *)
Definition xor := fun (x : W64) (y : W64) .
  Word.W64.introduction
    (Byte.xor (byte.seven x) (byte.seven y)) (Byte.xor (byte.six x) (byte.six y))
    (Byte.xor (byte.five x) (byte.five y)) (Byte.xor (byte.four x) (byte.four y))
    (Byte.xor (byte.three x) (byte.three y)) (Byte.xor (byte.two x) (byte.two y))
    (Byte.xor (byte.one x) (byte.one y)) (Byte.xor (byte.zero x) (byte.zero y)).

Notation "x ^. y" := (xor x y) (only parsing)
  : principia_w64_scope.

Module rotate. (* Word.W64.rotate *)

Module left. (* Word.W64.rotate.left *)

Module nat. (* Word.W64.rotate.left.nat *)

(* [k] places toward the most significant end, each bit leaving there coming
 * back at the other, read off the bits of [k]: [k :: 0] rotates by [k]
 * twice, [k :: 1] twice and then one place. The bit leaving each byte at its
 * top enters the next byte up at its bottom. One place takes its argument
 * apart once, by one pattern: through [byte.seven] to [byte.zero] it would
 * do so eight times, and [simpl] would copy the previous step into each.
 *)
(* Word.W64.rotate.left.nat.fast *)
(* [W64 -> Nat.Fast -> W64] *)
Fixpoint fast (x : W64) (k : Nat.Fast) : W64 :=
  let place := fun (y : W64) .
    match y with
    | Word.W64.introduction
        (Byte.introduction y63 y62 y61 y60 y59 y58 y57 y56)
        (Byte.introduction y55 y54 y53 y52 y51 y50 y49 y48)
        (Byte.introduction y47 y46 y45 y44 y43 y42 y41 y40)
        (Byte.introduction y39 y38 y37 y36 y35 y34 y33 y32)
        (Byte.introduction y31 y30 y29 y28 y27 y26 y25 y24)
        (Byte.introduction y23 y22 y21 y20 y19 y18 y17 y16)
        (Byte.introduction y15 y14 y13 y12 y11 y10 y9 y8)
        (Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0) =>
        Word.W64.introduction
          (Byte.introduction y62 y61 y60 y59 y58 y57 y56 y55)
          (Byte.introduction y54 y53 y52 y51 y50 y49 y48 y47)
          (Byte.introduction y46 y45 y44 y43 y42 y41 y40 y39)
          (Byte.introduction y38 y37 y36 y35 y34 y33 y32 y31)
          (Byte.introduction y30 y29 y28 y27 y26 y25 y24 y23)
          (Byte.introduction y22 y21 y20 y19 y18 y17 y16 y15)
          (Byte.introduction y14 y13 y12 y11 y10 y9 y8 y7)
          (Byte.introduction y6 y5 y4 y3 y2 y1 y0 y63)
    end in
  match k with
  | Nat.Fast.Unity         => place x
  | Nat.Fast.AppendZero k' => fast (fast x k') k'
  | Nat.Fast.AppendOne k'  => place (fast (fast x k') k')
  end.

End nat. (* Word.W64.rotate.left.nat *)

End left. (* Word.W64.rotate.left *)

Module right. (* Word.W64.rotate.right *)

Module nat. (* Word.W64.rotate.right.nat *)

(* [k] places toward the least significant end, each bit leaving there
 * coming back at the other; [k :: 1] takes its one place first, the reverse
 * of [rotate.left.nat.fast], so that each undoes the other.
 *)
(* Word.W64.rotate.right.nat.fast *)
(* [W64 -> Nat.Fast -> W64] *)
Fixpoint fast (x : W64) (k : Nat.Fast) : W64 :=
  let place := fun (y : W64) .
    match y with
    | Word.W64.introduction
        (Byte.introduction y63 y62 y61 y60 y59 y58 y57 y56)
        (Byte.introduction y55 y54 y53 y52 y51 y50 y49 y48)
        (Byte.introduction y47 y46 y45 y44 y43 y42 y41 y40)
        (Byte.introduction y39 y38 y37 y36 y35 y34 y33 y32)
        (Byte.introduction y31 y30 y29 y28 y27 y26 y25 y24)
        (Byte.introduction y23 y22 y21 y20 y19 y18 y17 y16)
        (Byte.introduction y15 y14 y13 y12 y11 y10 y9 y8)
        (Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0) =>
        Word.W64.introduction
          (Byte.introduction y0 y63 y62 y61 y60 y59 y58 y57)
          (Byte.introduction y56 y55 y54 y53 y52 y51 y50 y49)
          (Byte.introduction y48 y47 y46 y45 y44 y43 y42 y41)
          (Byte.introduction y40 y39 y38 y37 y36 y35 y34 y33)
          (Byte.introduction y32 y31 y30 y29 y28 y27 y26 y25)
          (Byte.introduction y24 y23 y22 y21 y20 y19 y18 y17)
          (Byte.introduction y16 y15 y14 y13 y12 y11 y10 y9)
          (Byte.introduction y8 y7 y6 y5 y4 y3 y2 y1)
    end in
  match k with
  | Nat.Fast.Unity         => place x
  | Nat.Fast.AppendZero k' => fast (fast x k') k'
  | Nat.Fast.AppendOne k'  => fast (fast (place x) k') k'
  end.

End nat. (* Word.W64.rotate.right.nat *)

End right. (* Word.W64.rotate.right *)

(* A rotation by sixty-four places gives the word back, so [k] is taken
 * modulo sixty-four, [1000000] in binary digits, first.
 *)
(* Word.W64.rotate.left *)
(* [W64 -> Nat0.Fast -> W64] *)
Definition left := fun (x : W64) (k : Nat0.Fast) .
  match (k %. 1000000%nat_fast)%nat0_fast with
  | Nat0.Fast.Zero       => x
  | Nat0.Fast.Positive n => left.nat.fast x n
  end.

(* As [rotate.left], [k] taken modulo sixty-four first. *)
(* Word.W64.rotate.right *)
(* [W64 -> Nat0.Fast -> W64] *)
Definition right := fun (x : W64) (k : Nat0.Fast) .
  match (k %. 1000000%nat_fast)%nat0_fast with
  | Nat0.Fast.Zero       => x
  | Nat0.Fast.Positive n => right.nat.fast x n
  end.

End rotate. (* Word.W64.rotate *)

(* One place toward the most significant end, a [0] coming in at the other. *)
(* Word.W64.double *)
(* [W64 -> W64] *)
Definition double := fun (x : W64) .
  match x with
  | Word.W64.introduction
      (Byte.introduction y63 y62 y61 y60 y59 y58 y57 y56)
      (Byte.introduction y55 y54 y53 y52 y51 y50 y49 y48)
      (Byte.introduction y47 y46 y45 y44 y43 y42 y41 y40)
      (Byte.introduction y39 y38 y37 y36 y35 y34 y33 y32)
      (Byte.introduction y31 y30 y29 y28 y27 y26 y25 y24)
      (Byte.introduction y23 y22 y21 y20 y19 y18 y17 y16)
      (Byte.introduction y15 y14 y13 y12 y11 y10 y9 y8)
      (Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0) =>
      Word.W64.introduction
        (Byte.introduction y62 y61 y60 y59 y58 y57 y56 y55)
        (Byte.introduction y54 y53 y52 y51 y50 y49 y48 y47)
        (Byte.introduction y46 y45 y44 y43 y42 y41 y40 y39)
        (Byte.introduction y38 y37 y36 y35 y34 y33 y32 y31)
        (Byte.introduction y30 y29 y28 y27 y26 y25 y24 y23)
        (Byte.introduction y22 y21 y20 y19 y18 y17 y16 y15)
        (Byte.introduction y14 y13 y12 y11 y10 y9 y8 y7)
        (Byte.introduction y6 y5 y4 y3 y2 y1 y0 0)
  end.

(* One place toward the least significant end, a [0] coming in at the other. *)
(* Word.W64.halve *)
(* [W64 -> W64] *)
Definition halve := fun (x : W64) .
  match x with
  | Word.W64.introduction
      (Byte.introduction y63 y62 y61 y60 y59 y58 y57 y56)
      (Byte.introduction y55 y54 y53 y52 y51 y50 y49 y48)
      (Byte.introduction y47 y46 y45 y44 y43 y42 y41 y40)
      (Byte.introduction y39 y38 y37 y36 y35 y34 y33 y32)
      (Byte.introduction y31 y30 y29 y28 y27 y26 y25 y24)
      (Byte.introduction y23 y22 y21 y20 y19 y18 y17 y16)
      (Byte.introduction y15 y14 y13 y12 y11 y10 y9 y8)
      (Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0) =>
      Word.W64.introduction
        (Byte.introduction 0 y63 y62 y61 y60 y59 y58 y57)
        (Byte.introduction y56 y55 y54 y53 y52 y51 y50 y49)
        (Byte.introduction y48 y47 y46 y45 y44 y43 y42 y41)
        (Byte.introduction y40 y39 y38 y37 y36 y35 y34 y33)
        (Byte.introduction y32 y31 y30 y29 y28 y27 y26 y25)
        (Byte.introduction y24 y23 y22 y21 y20 y19 y18 y17)
        (Byte.introduction y16 y15 y14 y13 y12 y11 y10 y9)
        (Byte.introduction y8 y7 y6 y5 y4 y3 y2 y1)
  end.

Module halve. (* Word.W64.halve *)

(* One place toward the least significant end, the most significant bit kept
 * where it is.
 *)
(* Word.W64.halve.signed *)
(* [W64 -> W64] *)
Definition signed := fun (x : W64) .
  match x with
  | Word.W64.introduction
      (Byte.introduction y63 y62 y61 y60 y59 y58 y57 y56)
      (Byte.introduction y55 y54 y53 y52 y51 y50 y49 y48)
      (Byte.introduction y47 y46 y45 y44 y43 y42 y41 y40)
      (Byte.introduction y39 y38 y37 y36 y35 y34 y33 y32)
      (Byte.introduction y31 y30 y29 y28 y27 y26 y25 y24)
      (Byte.introduction y23 y22 y21 y20 y19 y18 y17 y16)
      (Byte.introduction y15 y14 y13 y12 y11 y10 y9 y8)
      (Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0) =>
      Word.W64.introduction
        (Byte.introduction y63 y63 y62 y61 y60 y59 y58 y57)
        (Byte.introduction y56 y55 y54 y53 y52 y51 y50 y49)
        (Byte.introduction y48 y47 y46 y45 y44 y43 y42 y41)
        (Byte.introduction y40 y39 y38 y37 y36 y35 y34 y33)
        (Byte.introduction y32 y31 y30 y29 y28 y27 y26 y25)
        (Byte.introduction y24 y23 y22 y21 y20 y19 y18 y17)
        (Byte.introduction y16 y15 y14 y13 y12 y11 y10 y9)
        (Byte.introduction y8 y7 y6 y5 y4 y3 y2 y1)
  end.

End halve. (* Word.W64.halve *)

Module append. (* Word.W64.append *)

(* [x] with the four bits of a hexadecimal digit shifted in at the least
 * significant end, or [None] when that would push a 1 out at the other, so
 * that a literal past sixteen significant digits is refused.
 *)
(* Word.W64.append.digit *)
(* [Option W64 -> Bit -> Bit -> Bit -> Bit -> Option W64] *)
Definition digit := fun (x : Option W64) (d3 : Bit) (d2 : Bit) (d1 : Bit) (d0 : Bit) .
  match x with
  | Some
      (Word.W64.introduction
        (Byte.introduction 0 0 0 0 x59 x58 x57 x56)
        (Byte.introduction x55 x54 x53 x52 x51 x50 x49 x48)
        (Byte.introduction x47 x46 x45 x44 x43 x42 x41 x40)
        (Byte.introduction x39 x38 x37 x36 x35 x34 x33 x32)
        (Byte.introduction x31 x30 x29 x28 x27 x26 x25 x24)
        (Byte.introduction x23 x22 x21 x20 x19 x18 x17 x16)
        (Byte.introduction x15 x14 x13 x12 x11 x10 x9 x8)
        (Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0)) =>
      Some
        (Word.W64.introduction
          (Byte.introduction x59 x58 x57 x56 x55 x54 x53 x52)
          (Byte.introduction x51 x50 x49 x48 x47 x46 x45 x44)
          (Byte.introduction x43 x42 x41 x40 x39 x38 x37 x36)
          (Byte.introduction x35 x34 x33 x32 x31 x30 x29 x28)
          (Byte.introduction x27 x26 x25 x24 x23 x22 x21 x20)
          (Byte.introduction x19 x18 x17 x16 x15 x14 x13 x12)
          (Byte.introduction x11 x10 x9 x8 x7 x6 x5 x4)
          (Byte.introduction x3 x2 x1 x0 d3 d2 d1 d0))
  | _ => None
  end.

End append. (* Word.W64.append *)

Module convert. (* Word.W64.convert *)

Module into. (* Word.W64.convert.into *)

Module nat0. (* Word.W64.convert.into.nat0 *)

(* The bits read as a number in base two, the most significant first, from 0
 * to 18446744073709551615.
 *)
(* Word.W64.convert.into.nat0.fast *)
(* [W64 -> Nat0.Fast] *)
Definition fast := fun (x : W64) .
  match x with
  | Word.W64.introduction x7 x6 x5 x4 x3 x2 x1 x0 =>
      Byte.append.nat0.fast (Byte.append.nat0.fast (Byte.append.nat0.fast
        (Byte.append.nat0.fast (Byte.append.nat0.fast (Byte.append.nat0.fast
          (Byte.append.nat0.fast (Byte.append.nat0.fast Nat0.Fast.Zero x7) x6) x5) x4)
        x3) x2) x1) x0
  end.

End nat0. (* Word.W64.convert.into.nat0 *)

(* The eight bytes as the order [e] lays them out: the least significant
 * first when it is little-endian, the most significant first when it is big.
 *)
(* Word.W64.convert.into.bytes *)
(* [Endian -> W64 -> List Byte] *)
Definition bytes := fun (e : Endian) (x : W64) .
  match e, x with
  | Endian.Little, Word.W64.introduction b7 b6 b5 b4 b3 b2 b1 b0 =>
      List.Cons b0 (List.Cons b1 (List.Cons b2 (List.Cons b3
        (List.Cons b4 (List.Cons b5 (List.Cons b6 (List.Cons b7 List.Nil)))))))
  | Endian.Big,    Word.W64.introduction b7 b6 b5 b4 b3 b2 b1 b0 =>
      List.Cons b7 (List.Cons b6 (List.Cons b5 (List.Cons b4
        (List.Cons b3 (List.Cons b2 (List.Cons b1 (List.Cons b0 List.Nil)))))))
  end.

(* [x] as a literal of sixteen hexadecimal digits, the most significant
 * byte's first.
 *)
(* Word.W64.convert.into.numeral *)
(* [W64 -> Literal.Unsigned] *)
Definition numeral := fun (x : W64) .
  match x with
  | Word.W64.introduction
      (Byte.introduction x63 x62 x61 x60 x59 x58 x57 x56)
      (Byte.introduction x55 x54 x53 x52 x51 x50 x49 x48)
      (Byte.introduction x47 x46 x45 x44 x43 x42 x41 x40)
      (Byte.introduction x39 x38 x37 x36 x35 x34 x33 x32)
      (Byte.introduction x31 x30 x29 x28 x27 x26 x25 x24)
      (Byte.introduction x23 x22 x21 x20 x19 x18 x17 x16)
      (Byte.introduction x15 x14 x13 x12 x11 x10 x9 x8)
      (Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0) =>
      Literal.Unsigned.HEX
        (Byte.digit.hex x63 x62 x61 x60
        (Byte.digit.hex x59 x58 x57 x56
        (Byte.digit.hex x55 x54 x53 x52
        (Byte.digit.hex x51 x50 x49 x48
        (Byte.digit.hex x47 x46 x45 x44
        (Byte.digit.hex x43 x42 x41 x40
        (Byte.digit.hex x39 x38 x37 x36
        (Byte.digit.hex x35 x34 x33 x32
        (Byte.digit.hex x31 x30 x29 x28
        (Byte.digit.hex x27 x26 x25 x24
        (Byte.digit.hex x23 x22 x21 x20
        (Byte.digit.hex x19 x18 x17 x16
        (Byte.digit.hex x15 x14 x13 x12
        (Byte.digit.hex x11 x10 x9 x8
        (Byte.digit.hex x7 x6 x5 x4
        (Byte.digit.hex x3 x2 x1 x0
          Literal.HEX.Unsigned.End))))))))))))))))
  end.

End into. (* Word.W64.convert.into *)

Module from. (* Word.W64.convert.from *)

Module nat0. (* Word.W64.convert.from.nat0 *)

(* The lowest sixty-four bits of [n]. *)
(* Word.W64.convert.from.nat0.fast *)
(* [Nat0.Fast -> W64] *)
Definition fast := fun (n : Nat0.Fast) .
  (let s0 := Byte.split.nat0.fast n in
   let s1 := Byte.split.nat0.fast (pi_2 s0) in
   let s2 := Byte.split.nat0.fast (pi_2 s1) in
   let s3 := Byte.split.nat0.fast (pi_2 s2) in
   let s4 := Byte.split.nat0.fast (pi_2 s3) in
   let s5 := Byte.split.nat0.fast (pi_2 s4) in
   let s6 := Byte.split.nat0.fast (pi_2 s5) in
   let s7 := Byte.split.nat0.fast (pi_2 s6) in
   Word.W64.introduction
     (pi_1 s7) (pi_1 s6) (pi_1 s5) (pi_1 s4) (pi_1 s3) (pi_1 s2) (pi_1 s1) (pi_1 s0))%prod.

End nat0. (* Word.W64.convert.from.nat0 *)

(* The double word the bytes of [l] spell in the order [e], or [None] for a
 * list of any length but eight.
 *)
(* Word.W64.convert.from.bytes *)
(* [Endian -> List Byte -> Option W64] *)
Definition bytes := fun (e : Endian) (l : List Byte) .
  match e, l with
  | Endian.Little,
      List.Cons b0 (List.Cons b1 (List.Cons b2 (List.Cons b3
        (List.Cons b4 (List.Cons b5 (List.Cons b6 (List.Cons b7 List.Nil))))))) =>
      Some (Word.W64.introduction b7 b6 b5 b4 b3 b2 b1 b0)
  | Endian.Big,
      List.Cons b7 (List.Cons b6 (List.Cons b5 (List.Cons b4
        (List.Cons b3 (List.Cons b2 (List.Cons b1 (List.Cons b0 List.Nil))))))) =>
      Some (Word.W64.introduction b7 b6 b5 b4 b3 b2 b1 b0)
  | _, _ =>
      None
  end.

(* [x] with the hexadecimal digits [h] appended, most significant first. *)
(* Word.W64.convert.from.hex *)
(* [Option W64 -> Literal.HEX.Unsigned -> Option W64] *)
Fixpoint hex (x : Option W64) (h : Literal.HEX.Unsigned) : Option W64 :=
  match h with
  | Literal.HEX.Unsigned.End         =>
      x
  | Literal.HEX.Unsigned.Zero h'     =>
      hex (append.digit x 0 0 0 0) h'
  | Literal.HEX.Unsigned.One h'      =>
      hex (append.digit x 0 0 0 1) h'
  | Literal.HEX.Unsigned.Two h'      =>
      hex (append.digit x 0 0 1 0) h'
  | Literal.HEX.Unsigned.Three h'    =>
      hex (append.digit x 0 0 1 1) h'
  | Literal.HEX.Unsigned.Four h'     =>
      hex (append.digit x 0 1 0 0) h'
  | Literal.HEX.Unsigned.Five h'     =>
      hex (append.digit x 0 1 0 1) h'
  | Literal.HEX.Unsigned.Six h'      =>
      hex (append.digit x 0 1 1 0) h'
  | Literal.HEX.Unsigned.Seven h'    =>
      hex (append.digit x 0 1 1 1) h'
  | Literal.HEX.Unsigned.Eight h'    =>
      hex (append.digit x 1 0 0 0) h'
  | Literal.HEX.Unsigned.Nine h'     =>
      hex (append.digit x 1 0 0 1) h'
  | Literal.HEX.Unsigned.Ten h'      =>
      hex (append.digit x 1 0 1 0) h'
  | Literal.HEX.Unsigned.Eleven h'   =>
      hex (append.digit x 1 0 1 1) h'
  | Literal.HEX.Unsigned.Twelve h'   =>
      hex (append.digit x 1 1 0 0) h'
  | Literal.HEX.Unsigned.Thirteen h' =>
      hex (append.digit x 1 1 0 1) h'
  | Literal.HEX.Unsigned.Fourteen h' =>
      hex (append.digit x 1 1 1 0) h'
  | Literal.HEX.Unsigned.Fifteen h'  =>
      hex (append.digit x 1 1 1 1) h'
  end.

(* A literal in hexadecimal, read as the bits it spells; a decimal one is
 * refused, since a double word is bits and not a number.
 *)
(* Word.W64.convert.from.numeral *)
(* [Literal.Unsigned -> Option W64] *)
Definition numeral := fun (u : Literal.Unsigned) .
  match u with
  | Literal.Unsigned.DEC _     => None
  | Literal.Unsigned.HEX h => convert.from.hex (Some Zero) h
  end.

End from. (* Word.W64.convert.from *)

End convert. (* Word.W64.convert *)

(* The same bytes in the same places. *)
(* Word.W64.equal_to *)
(* [W64 -> W64 -> Bool] *)
Definition equal_to := fun (x : W64) (y : W64) .
  List.equal_to Byte.equal_to (convert.into.bytes Endian.Big x) (convert.into.bytes Endian.Big y).

Local Open Scope principia_w64_scope.

Module rotation. (* Word.W64.rotation *)

Module left. (* Word.W64.rotation.left *)

(* Word.W64.rotation.left.period *)
Theorem period : forall (x : W64), rotate.left x 1000000%nat0_fast = x.
Proof.
  intros x.
  quod idem est.
Qed.

(* Word.W64.rotation.left.inverse *)
Theorem inverse
  : forall (x : W64) (k : Nat0.Fast), rotate.right (rotate.left x k) k = x.
Proof.
  lemma placed
    : forall (y : W64),
        rotate.right.nat.fast (rotate.left.nat.fast y Nat.Fast.Unity) Nat.Fast.Unity = y.
  {
    intros y.
    match &y with | introduction b7 b6 b5 b4 b3 b2 b1 b0 end.
    match &b7 with | introduction x63 x62 x61 x60 x59 x58 x57 x56 end.
    match &b6 with | introduction x55 x54 x53 x52 x51 x50 x49 x48 end.
    match &b5 with | introduction x47 x46 x45 x44 x43 x42 x41 x40 end.
    match &b4 with | introduction x39 x38 x37 x36 x35 x34 x33 x32 end.
    match &b3 with | introduction x31 x30 x29 x28 x27 x26 x25 x24 end.
    match &b2 with | introduction x23 x22 x21 x20 x19 x18 x17 x16 end.
    match &b1 with | introduction x15 x14 x13 x12 x11 x10 x9 x8 end.
    match &b0 with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
    quod idem est.
  }
  lemma undone
    : forall (n : Nat.Fast) (y : W64), rotate.right.nat.fast (rotate.left.nat.fast y n) n = y.
  {
    intro n.
    match n with | Unity | AppendZero (n' by IH) | AppendOne (n' by IH) end per Nat.Fast.induction.
    - ipso &placed.
    - intros y.
      simpl in |- *.
      leibniz (&IH (rotate.left.nat.fast &y &n')), (&IH &y) in |- *.
      quod idem est.
    - intros y.
      lemma unfolding
        : rotate.right.nat.fast
            (rotate.left.nat.fast &y (Nat.Fast.AppendOne &n')) (Nat.Fast.AppendOne &n')
          = rotate.right.nat.fast
              (rotate.right.nat.fast
                (rotate.right.nat.fast
                  (rotate.left.nat.fast
                    (rotate.left.nat.fast (rotate.left.nat.fast &y &n') &n')
                    Nat.Fast.Unity)
                  Nat.Fast.Unity)
                &n')
              &n'.
      {
        quod idem est.
      }
      leibniz
        &unfolding,
        (&placed (rotate.left.nat.fast (rotate.left.nat.fast &y &n') &n')),
        (&IH (rotate.left.nat.fast &y &n')),
        (&IH &y)
        in |- *.
      quod idem est.
  }
  intros x k.
  simpl rotate.left, rotate.right in |- *.
  match ((&k %. 1000000%nat_fast)%nat0_fast) with | Zero | Positive n end.
  - quod idem est.
  - ipso (&undone &n &x).
Qed.

End left. (* Word.W64.rotation.left *)

Module right. (* Word.W64.rotation.right *)

(* Word.W64.rotation.right.period *)
Theorem period : forall (x : W64), rotate.right x 1000000%nat0_fast = x.
Proof.
  intros x.
  quod idem est.
Qed.

(* Word.W64.rotation.right.inverse *)
Theorem inverse
  : forall (x : W64) (k : Nat0.Fast), rotate.left (rotate.right x k) k = x.
Proof.
  lemma placed
    : forall (y : W64),
        rotate.left.nat.fast (rotate.right.nat.fast y Nat.Fast.Unity) Nat.Fast.Unity = y.
  {
    intros y.
    match &y with | introduction b7 b6 b5 b4 b3 b2 b1 b0 end.
    match &b7 with | introduction x63 x62 x61 x60 x59 x58 x57 x56 end.
    match &b6 with | introduction x55 x54 x53 x52 x51 x50 x49 x48 end.
    match &b5 with | introduction x47 x46 x45 x44 x43 x42 x41 x40 end.
    match &b4 with | introduction x39 x38 x37 x36 x35 x34 x33 x32 end.
    match &b3 with | introduction x31 x30 x29 x28 x27 x26 x25 x24 end.
    match &b2 with | introduction x23 x22 x21 x20 x19 x18 x17 x16 end.
    match &b1 with | introduction x15 x14 x13 x12 x11 x10 x9 x8 end.
    match &b0 with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
    quod idem est.
  }
  lemma undone
    : forall (n : Nat.Fast) (y : W64), rotate.left.nat.fast (rotate.right.nat.fast y n) n = y.
  {
    intro n.
    match n with | Unity | AppendZero (n' by IH) | AppendOne (n' by IH) end per Nat.Fast.induction.
    - ipso &placed.
    - intros y.
      simpl in |- *.
      leibniz (&IH (rotate.right.nat.fast &y &n')), (&IH &y) in |- *.
      quod idem est.
    - intros y.
      lemma unfolding
        : rotate.left.nat.fast
            (rotate.right.nat.fast &y (Nat.Fast.AppendOne &n')) (Nat.Fast.AppendOne &n')
          = rotate.left.nat.fast
              (rotate.left.nat.fast
                (rotate.left.nat.fast
                  (rotate.right.nat.fast
                    (rotate.right.nat.fast (rotate.right.nat.fast &y Nat.Fast.Unity) &n')
                    &n')
                  &n')
                &n')
              Nat.Fast.Unity.
      {
        quod idem est.
      }
      leibniz
        &unfolding,
        (&IH (rotate.right.nat.fast (rotate.right.nat.fast &y Nat.Fast.Unity) &n')),
        (&IH (rotate.right.nat.fast &y Nat.Fast.Unity)),
        (&placed &y)
        in |- *.
      quod idem est.
  }
  intros x k.
  simpl rotate.left, rotate.right in |- *.
  match ((&k %. 1000000%nat_fast)%nat0_fast) with | Zero | Positive n end.
  - quod idem est.
  - ipso (&undone &n &x).
Qed.

End right. (* Word.W64.rotation.right *)

End rotation. (* Word.W64.rotation *)

(* [W64] as a [Word.Width]: its operations, each tied to the bytes by
 * computation, and its rotation laws above. [Word.Laws] gives the laws of
 * the operations from these.
 *)
Module Width <: Word.Width. (* Word.W64.Width *)

(* Word.W64.Width.T *)
Definition T := T.
(* Word.W64.Width.bits *)
Definition bits := 1000000%nat_fast.
(* Word.W64.Width.modulus *)
Definition modulus := modulus.

Module modulus. (* Word.W64.Width.modulus *)

(* Word.W64.Width.modulus.specification *)
Theorem specification
  : Nat0.Fast.Positive modulus = Nat0.Fast.shift.left 1%nat0_fast (Nat0.Fast.Positive bits).
Proof.
  quod idem est.
Qed.

End modulus. (* Word.W64.Width.modulus *)

(* Word.W64.Width.Zero *)
Definition Zero := Zero.
(* Word.W64.Width.flip *)
Definition flip := flip.
(* Word.W64.Width.and *)
Definition and := and.
(* Word.W64.Width.or *)
Definition or := or.
(* Word.W64.Width.xor *)
Definition xor := xor.

Module bit. (* Word.W64.Width.bit *)

(* Word.W64.Width.bit.highest *)
Definition highest := bit.highest.

End bit. (* Word.W64.Width.bit *)

Module rotate. (* Word.W64.Width.rotate *)

(* Word.W64.Width.rotate.left *)
Definition left := rotate.left.
(* Word.W64.Width.rotate.right *)
Definition right := rotate.right.

End rotate. (* Word.W64.Width.rotate *)

(* Word.W64.Width.double *)
Definition double := double.
(* Word.W64.Width.halve *)
Definition halve := halve.

Module halve. (* Word.W64.Width.halve *)

(* Word.W64.Width.halve.signed *)
Definition signed := halve.signed.

End halve. (* Word.W64.Width.halve *)

Module convert. (* Word.W64.Width.convert *)

Module into. (* Word.W64.Width.convert.into *)

(* Word.W64.Width.convert.into.bytes *)
Definition bytes := convert.into.bytes.

Module nat0. (* Word.W64.Width.convert.into.nat0 *)

(* Word.W64.Width.convert.into.nat0.fast *)
Definition fast := convert.into.nat0.fast.

End nat0. (* Word.W64.Width.convert.into.nat0 *)

End into. (* Word.W64.Width.convert.into *)

Module from. (* Word.W64.Width.convert.from *)

(* Word.W64.Width.convert.from.bytes *)
Definition bytes := convert.from.bytes.

Module nat0. (* Word.W64.Width.convert.from.nat0 *)

(* Word.W64.Width.convert.from.nat0.fast *)
Definition fast := convert.from.nat0.fast.

End nat0. (* Word.W64.Width.convert.from.nat0 *)

End from. (* Word.W64.Width.convert.from *)

End convert. (* Word.W64.Width.convert *)

(* Word.W64.Width.equal_to *)
Definition equal_to := equal_to.

Module conversion. (* Word.W64.Width.conversion *)

Module bytes. (* Word.W64.Width.conversion.bytes *)

(* Word.W64.Width.conversion.bytes.section *)
Theorem section
  : forall (e : Endian) (x : T), convert.from.bytes e (convert.into.bytes e x) = Some x.
Proof.
  intros e x.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &e with | Little | Big end; quod idem est.
Qed.

(* Word.W64.Width.conversion.bytes.zero *)
Theorem zero
  : forall (e : Endian) (x : T),
      convert.into.bytes e Zero = List.map (fun (b : Byte) . Byte.Zero) (convert.into.bytes e x).
Proof.
  intros e x.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &e with | Little | Big end; quod idem est.
Qed.

(* Word.W64.Width.conversion.bytes.flipping *)
Theorem flipping
  : forall (e : Endian) (x : T),
      convert.into.bytes e (flip x) = List.map Byte.flip (convert.into.bytes e x).
Proof.
  intros e x.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &e with | Little | Big end; quod idem est.
Qed.

(* Word.W64.Width.conversion.bytes.conjunction *)
Theorem conjunction
  : forall (e : Endian) (x : T) (y : T),
      convert.into.bytes e (and x y)
      = List.zip.with' Byte.and (convert.into.bytes e x) (convert.into.bytes e y).
Proof.
  intros e x y.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  match &e with | Little | Big end; quod idem est.
Qed.

(* Word.W64.Width.conversion.bytes.disjunction *)
Theorem disjunction
  : forall (e : Endian) (x : T) (y : T),
      convert.into.bytes e (or x y)
      = List.zip.with' Byte.or (convert.into.bytes e x) (convert.into.bytes e y).
Proof.
  intros e x y.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  match &e with | Little | Big end; quod idem est.
Qed.

(* Word.W64.Width.conversion.bytes.sejunction *)
Theorem sejunction
  : forall (e : Endian) (x : T) (y : T),
      convert.into.bytes e (xor x y)
      = List.zip.with' Byte.xor (convert.into.bytes e x) (convert.into.bytes e y).
Proof.
  intros e x y.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  match &e with | Little | Big end; quod idem est.
Qed.

(* Word.W64.Width.conversion.bytes.equality *)
Theorem equality
  : forall (x : T) (y : T),
      equal_to x y
      = List.equal_to Byte.equal_to
          (convert.into.bytes Endian.Big x) (convert.into.bytes Endian.Big y).
Proof.
  intros x y.
  quod idem est.
Qed.

End bytes. (* Word.W64.Width.conversion.bytes *)

Module nat0. (* Word.W64.Width.conversion.nat0 *)

Module fast. (* Word.W64.Width.conversion.nat0.fast *)

(* Word.W64.Width.conversion.nat0.fast.boundedness *)
Theorem boundedness
  : forall (x : T), (convert.into.nat0.fast x < Nat0.Fast.Positive modulus)%nat0_fast.
Proof.
  intro x.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  lemma unity : (0 < 1)%nat0_fast.
  {
    simpl Nat0.Fast.LessThan in |- *.
    exists Nat.Fast.Unity.
    quod idem est.
  }
  ipso
    (Byte.conversion.nat0.fast.boundedness.propagation _ _ &x0
      (Byte.conversion.nat0.fast.boundedness.propagation _ _ &x1
        (Byte.conversion.nat0.fast.boundedness.propagation _ _ &x2
          (Byte.conversion.nat0.fast.boundedness.propagation _ _ &x3
            (Byte.conversion.nat0.fast.boundedness.propagation _ _ &x4
              (Byte.conversion.nat0.fast.boundedness.propagation _ _ &x5
                (Byte.conversion.nat0.fast.boundedness.propagation _ _ &x6
                  (Byte.conversion.nat0.fast.boundedness.propagation _ _ &x7 &unity)))))))).
Qed.

(* Word.W64.Width.conversion.nat0.fast.reduction *)
Theorem reduction
  : forall (n : Nat0.Fast),
      convert.into.nat0.fast (convert.from.nat0.fast n) = (n %. modulus)%nat0_fast.
Proof.
  intro n.
  lemma step
    : forall (m : Nat0.Fast) (k : Nat.Fast) (t : Nat0.Fast),
        t = ((pi_2 (Byte.split.nat0.fast m))%prod %. k)%nat0_fast ->
        Byte.append.nat0.fast t (pi_1 (Byte.split.nat0.fast m))%prod
        = (m %. (k * Byte.modulus)%nat_fast)%nat0_fast.
  {
    intros m k t e.
    leibniz &e in |- *.
    ipso (Byte.conversion.nat0.fast.reduction.propagation &m &k).
  }
  let r0 := (pi_2 (Byte.split.nat0.fast &n))%prod.
  let r1 := (pi_2 (Byte.split.nat0.fast &r0))%prod.
  let r2 := (pi_2 (Byte.split.nat0.fast &r1))%prod.
  let r3 := (pi_2 (Byte.split.nat0.fast &r2))%prod.
  let r4 := (pi_2 (Byte.split.nat0.fast &r3))%prod.
  let r5 := (pi_2 (Byte.split.nat0.fast &r4))%prod.
  let r6 := (pi_2 (Byte.split.nat0.fast &r5))%prod.
  let k1 := Byte.modulus.
  let k2 := (&k1 * Byte.modulus)%nat_fast.
  let k3 := (&k2 * Byte.modulus)%nat_fast.
  let k4 := (&k3 * Byte.modulus)%nat_fast.
  let k5 := (&k4 * Byte.modulus)%nat_fast.
  let k6 := (&k5 * Byte.modulus)%nat_fast.
  let k7 := (&k6 * Byte.modulus)%nat_fast.
  ipso
    (&step &n &k7 _
      (&step &r0 &k6 _
        (&step &r1 &k5 _
          (&step &r2 &k4 _
            (&step &r3 &k3 _
              (&step &r4 &k2 _
                (&step &r5 &k1 _ (Byte.conversion.nat0.fast.reduction &r6)))))))).
Qed.

(* Word.W64.Width.conversion.nat0.fast.section *)
Theorem section
  : forall (x : T), convert.from.nat0.fast (convert.into.nat0.fast x) = x.
Proof.
  intro x.
  lemma injective
    : forall (u : T) (v : T), convert.into.nat0.fast u = convert.into.nat0.fast v -> u = v.
  {
    intros u v e.
    match &u with | introduction u7 u6 u5 u4 u3 u2 u1 u0 end.
    match &v with | introduction v7 v6 v5 v4 v3 v2 v1 v0 end.
    simpl convert.into.nat0.fast, Word.W64.convert.into.nat0.fast in &e.
    match (Byte.conversion.nat0.fast.appending.injectivity _ _ _ _&e) with | e1 q0 end.
    match (Byte.conversion.nat0.fast.appending.injectivity _ _ _ _&e1) with | e2 q1 end.
    match (Byte.conversion.nat0.fast.appending.injectivity _ _ _ _&e2) with | e3 q2 end.
    match (Byte.conversion.nat0.fast.appending.injectivity _ _ _ _&e3) with | e4 q3 end.
    match (Byte.conversion.nat0.fast.appending.injectivity _ _ _ _&e4) with | e5 q4 end.
    match (Byte.conversion.nat0.fast.appending.injectivity _ _ _ _&e5) with | e6 q5 end.
    match (Byte.conversion.nat0.fast.appending.injectivity _ _ _ _&e6) with | e7 q6 end.
    match (Byte.conversion.nat0.fast.appending.injectivity _ _ _ _&e7) with | _ q7 end.
    leibniz &q0, &q1, &q2, &q3, &q4, &q5, &q6, &q7 in |- *.
    quod idem est.
  }
  lemma small
    : forall (m : Nat0.Fast), (m < Nat0.Fast.Positive modulus -> m %. modulus = m)%nat0_fast.
  {
    intros m h.
    mutatis mutandis in &h |- *.
    ipso (Nat0.modulo.identity _ _ &h).
  }
  lemma fixed
    : convert.into.nat0.fast (convert.from.nat0.fast (convert.into.nat0.fast &x))
      = convert.into.nat0.fast &x.
  {
    leibniz
      (reduction (convert.into.nat0.fast &x)),
      (&small (convert.into.nat0.fast &x) (boundedness &x))
      in |- *.
    quod idem est.
  }
  ipso (&injective _ _ &fixed).
Qed.

(* Word.W64.Width.conversion.nat0.fast.zero *)
Theorem zero : convert.into.nat0.fast Zero = 0%nat0_fast.
Proof.
  quod idem est.
Qed.

(* Word.W64.Width.conversion.nat0.fast.doubling *)
Theorem doubling
  : forall (x : T),
      (convert.into.nat0.fast (double x) = (10 * convert.into.nat0.fast x) %. modulus)%nat0_fast.
Proof.
  intro x.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  lemma same
    : double (Word.W64.introduction &x7 &x6 &x5 &x4 &x3 &x2 &x1 &x0)
      = Word.W64.introduction
          (Byte.append.bit (Byte.bit.highest &x6) &x7)
          (Byte.append.bit (Byte.bit.highest &x5) &x6)
          (Byte.append.bit (Byte.bit.highest &x4) &x5)
          (Byte.append.bit (Byte.bit.highest &x3) &x4)
          (Byte.append.bit (Byte.bit.highest &x2) &x3)
          (Byte.append.bit (Byte.bit.highest &x1) &x2)
          (Byte.append.bit (Byte.bit.highest &x0) &x1)
          (Byte.append.bit Bit.Zero &x0).
  {
    match &x7 with | a7 a6 a5 a4 a3 a2 a1 a0 end.
    match &x6 with | b7 b6 b5 b4 b3 b2 b1 b0 end.
    match &x5 with | c7 c6 c5 c4 c3 c2 c1 c0 end.
    match &x4 with | d7 d6 d5 d4 d3 d2 d1 d0 end.
    match &x3 with | e7 e6 e5 e4 e3 e2 e1 e0 end.
    match &x2 with | f7 f6 f5 f4 f3 f2 f1 f0 end.
    match &x1 with | g7 g6 g5 g4 g3 g2 g1 g0 end.
    match &x0 with | h7 h6 h5 h4 h3 h2 h1 h0 end.
    quod idem est.
  }
  lemma twice
    : forall (n : Nat0.Fast), (10 * n)%nat0_fast = Nat0.Fast.append.bit Bool.false n.
  {
    intro n.
    match &n with | | p end; quod idem est.
  }
  lemma unit : forall (n : Nat0.Fast), Nat0.Fast.Zero = (n %. Nat.Fast.Unity)%nat0_fast.
  {
    intro n.
    mutatis mutandis in |- *.
    let w := Nat0.Fast.convert.into.nat0 &n in |- *.
    lemma sum : ((&w * Nat0.Positive Nat.One) + Nat0.Zero = &w)%n0.
    {
      leibniz
        (Nat0.addition.right.identity (&w * Nat0.Positive Nat.One)%n0),
        (Nat0.multiplication.right.identity &w)
        in |- *.
      quod idem est.
    }
    match
      (Nat0.division.uniqueness &w Nat.One &w Nat0.Zero
        (conjoin &sum, (Nat0.positive.order.positivity Nat.One)))
      with | _ rest end.
    ipso &rest.
  }
  leibniz
    &same,
    (&twice
      (convert.into.nat0.fast (Word.W64.introduction &x7 &x6 &x5 &x4 &x3 &x2 &x1 &x0)))
    in |- *.
  let k0 := Nat.Fast.Unity.
  let k1 := (&k0 * Byte.modulus)%nat_fast.
  let k2 := (&k1 * Byte.modulus)%nat_fast.
  let k3 := (&k2 * Byte.modulus)%nat_fast.
  let k4 := (&k3 * Byte.modulus)%nat_fast.
  let k5 := (&k4 * Byte.modulus)%nat_fast.
  let k6 := (&k5 * Byte.modulus)%nat_fast.
  let k7 := (&k6 * Byte.modulus)%nat_fast.
  let a1 := Byte.append.nat0.fast Nat0.Fast.Zero &x7.
  let a2 := Byte.append.nat0.fast &a1 &x6.
  let a3 := Byte.append.nat0.fast &a2 &x5.
  let a4 := Byte.append.nat0.fast &a3 &x4.
  let a5 := Byte.append.nat0.fast &a4 &x3.
  let a6 := Byte.append.nat0.fast &a5 &x2.
  let a7 := Byte.append.nat0.fast &a6 &x1.
  let proof s7
    := Byte.conversion.nat0.fast.doubling.propagation
         Nat0.Fast.Zero &x7 (Byte.bit.highest &x6) _ &k0
         (&unit
           (Nat0.Fast.append.bit (Bit.convert.into.bool (Byte.bit.highest &x7)) Nat0.Fast.Zero)).
  let proof s6
    := Byte.conversion.nat0.fast.doubling.propagation &a1 &x6 (Byte.bit.highest &x5) _ &k1 &s7.
  let proof s5
    := Byte.conversion.nat0.fast.doubling.propagation &a2 &x5 (Byte.bit.highest &x4) _ &k2 &s6.
  let proof s4
    := Byte.conversion.nat0.fast.doubling.propagation &a3 &x4 (Byte.bit.highest &x3) _ &k3 &s5.
  let proof s3
    := Byte.conversion.nat0.fast.doubling.propagation &a4 &x3 (Byte.bit.highest &x2) _ &k4 &s4.
  let proof s2
    := Byte.conversion.nat0.fast.doubling.propagation &a5 &x2 (Byte.bit.highest &x1) _ &k5 &s3.
  let proof s1
    := Byte.conversion.nat0.fast.doubling.propagation &a6 &x1 (Byte.bit.highest &x0) _ &k6 &s2.
  ipso (Byte.conversion.nat0.fast.doubling.propagation &a7 &x0 Bit.Zero _ &k7 &s1).
Qed.

(* Word.W64.Width.conversion.nat0.fast.halving *)
Theorem halving
  : forall (x : T),
      convert.into.nat0.fast (halve x) = Nat0.Fast.halve (convert.into.nat0.fast x).
Proof.
  intro x.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  lemma same
    : halve (Word.W64.introduction &x7 &x6 &x5 &x4 &x3 &x2 &x1 &x0)
      = Word.W64.introduction
          (Byte.prepend.bit Bit.Zero &x7)
          (Byte.prepend.bit (Byte.bit.lowest &x7) &x6)
          (Byte.prepend.bit (Byte.bit.lowest &x6) &x5)
          (Byte.prepend.bit (Byte.bit.lowest &x5) &x4)
          (Byte.prepend.bit (Byte.bit.lowest &x4) &x3)
          (Byte.prepend.bit (Byte.bit.lowest &x3) &x2)
          (Byte.prepend.bit (Byte.bit.lowest &x2) &x1)
          (Byte.prepend.bit (Byte.bit.lowest &x1) &x0).
  {
    match &x7 with | a7 a6 a5 a4 a3 a2 a1 a0 end.
    match &x6 with | b7 b6 b5 b4 b3 b2 b1 b0 end.
    match &x5 with | c7 c6 c5 c4 c3 c2 c1 c0 end.
    match &x4 with | d7 d6 d5 d4 d3 d2 d1 d0 end.
    match &x3 with | e7 e6 e5 e4 e3 e2 e1 e0 end.
    match &x2 with | f7 f6 f5 f4 f3 f2 f1 f0 end.
    match &x1 with | g7 g6 g5 g4 g3 g2 g1 g0 end.
    match &x0 with | h7 h6 h5 h4 h3 h2 h1 h0 end.
    quod idem est.
  }
  leibniz &same in |- *.
  let a1 := Byte.append.nat0.fast Nat0.Fast.Zero &x7.
  let a2 := Byte.append.nat0.fast &a1 &x6.
  let a3 := Byte.append.nat0.fast &a2 &x5.
  let a4 := Byte.append.nat0.fast &a3 &x4.
  let a5 := Byte.append.nat0.fast &a4 &x3.
  let a6 := Byte.append.nat0.fast &a5 &x2.
  let proof s6
    := Byte.conversion.nat0.fast.halving.propagation Nat0.Fast.Zero &x7 &x6 _
         (symm (Byte.conversion.nat0.fast.appending.halving Nat0.Fast.Zero &x7)).
  let proof s5 := Byte.conversion.nat0.fast.halving.propagation &a1 &x6 &x5 _ &s6.
  let proof s4 := Byte.conversion.nat0.fast.halving.propagation &a2 &x5 &x4 _ &s5.
  let proof s3 := Byte.conversion.nat0.fast.halving.propagation &a3 &x4 &x3 _ &s4.
  let proof s2 := Byte.conversion.nat0.fast.halving.propagation &a4 &x3 &x2 _ &s3.
  let proof s1 := Byte.conversion.nat0.fast.halving.propagation &a5 &x2 &x1 _ &s2.
  ipso (Byte.conversion.nat0.fast.halving.propagation &a6 &x1 &x0 _ &s1).
Qed.

Module highest. (* Word.W64.Width.conversion.nat0.fast.highest *)

(* Word.W64.Width.conversion.nat0.fast.highest.clear *)
Theorem clear
  : forall (x : T),
      bit.highest x = Bit.Zero ->
      (convert.into.nat0.fast x < Nat0.Fast.halve (Nat0.Fast.Positive modulus))%nat0_fast.
Proof.
  intros x h.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  let proof s7 := Byte.conversion.nat0.fast.highest.clear &x7 &h.
  let proof s6 := Byte.conversion.nat0.fast.boundedness.propagation _ _ &x6 &s7.
  let proof s5 := Byte.conversion.nat0.fast.boundedness.propagation _ _ &x5 &s6.
  let proof s4 := Byte.conversion.nat0.fast.boundedness.propagation _ _ &x4 &s5.
  let proof s3 := Byte.conversion.nat0.fast.boundedness.propagation _ _ &x3 &s4.
  let proof s2 := Byte.conversion.nat0.fast.boundedness.propagation _ _ &x2 &s3.
  let proof s1 := Byte.conversion.nat0.fast.boundedness.propagation _ _ &x1 &s2.
  ipso (Byte.conversion.nat0.fast.boundedness.propagation _ _ &x0 &s1).
Qed.

(* Word.W64.Width.conversion.nat0.fast.highest.set *)
Theorem set
  : forall (x : T),
      bit.highest x = Bit.One ->
      (Nat0.Fast.halve (Nat0.Fast.Positive modulus) <= convert.into.nat0.fast x)%nat0_fast.
Proof.
  intros x h.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  let proof s7 := Byte.conversion.nat0.fast.highest.set &x7 &h.
  let proof s6 := Byte.conversion.nat0.fast.boundedness.lower.propagation _ _ &x6 &s7.
  let proof s5 := Byte.conversion.nat0.fast.boundedness.lower.propagation _ _ &x5 &s6.
  let proof s4 := Byte.conversion.nat0.fast.boundedness.lower.propagation _ _ &x4 &s5.
  let proof s3 := Byte.conversion.nat0.fast.boundedness.lower.propagation _ _ &x3 &s4.
  let proof s2 := Byte.conversion.nat0.fast.boundedness.lower.propagation _ _ &x2 &s3.
  let proof s1 := Byte.conversion.nat0.fast.boundedness.lower.propagation _ _ &x1 &s2.
  ipso (Byte.conversion.nat0.fast.boundedness.lower.propagation _ _ &x0 &s1).
Qed.

End highest. (* Word.W64.Width.conversion.nat0.fast.highest *)

Module halving. (* Word.W64.Width.conversion.nat0.fast.halving *)

(* Word.W64.Width.conversion.nat0.fast.halving.signed *)
Theorem signed
  : forall (x : T),
      (convert.into.nat0.fast (halve.signed x)
        = Nat0.Fast.halve (convert.into.nat0.fast x)
          + Bit.convert.into.nat0.fast (bit.highest x)
            * Nat0.Fast.halve (Nat0.Fast.Positive modulus))%nat0_fast.
Proof.
  intro x.
  leibniz <- (halving &x) in |- *.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  let y6 := Byte.prepend.bit (Byte.bit.lowest &x7) &x6.
  let y5 := Byte.prepend.bit (Byte.bit.lowest &x6) &x5.
  let y4 := Byte.prepend.bit (Byte.bit.lowest &x5) &x4.
  let y3 := Byte.prepend.bit (Byte.bit.lowest &x4) &x3.
  let y2 := Byte.prepend.bit (Byte.bit.lowest &x3) &x2.
  let y1 := Byte.prepend.bit (Byte.bit.lowest &x2) &x1.
  let y0 := Byte.prepend.bit (Byte.bit.lowest &x1) &x0.
  lemma same
    : halve.signed (Word.W64.introduction &x7 &x6 &x5 &x4 &x3 &x2 &x1 &x0)
      = Word.W64.introduction
          (Byte.prepend.bit (Byte.bit.highest &x7) &x7) &y6 &y5 &y4 &y3 &y2 &y1 &y0.
  {
    match &x7 with | a7 a6 a5 a4 a3 a2 a1 a0 end.
    match &x6 with | b7 b6 b5 b4 b3 b2 b1 b0 end.
    match &x5 with | c7 c6 c5 c4 c3 c2 c1 c0 end.
    match &x4 with | d7 d6 d5 d4 d3 d2 d1 d0 end.
    match &x3 with | e7 e6 e5 e4 e3 e2 e1 e0 end.
    match &x2 with | f7 f6 f5 f4 f3 f2 f1 f0 end.
    match &x1 with | g7 g6 g5 g4 g3 g2 g1 g0 end.
    match &x0 with | h7 h6 h5 h4 h3 h2 h1 h0 end.
    quod idem est.
  }
  lemma halved
    : halve (Word.W64.introduction &x7 &x6 &x5 &x4 &x3 &x2 &x1 &x0)
      = Word.W64.introduction
          (Byte.prepend.bit Bit.Zero &x7) &y6 &y5 &y4 &y3 &y2 &y1 &y0.
  {
    match &x7 with | a7 a6 a5 a4 a3 a2 a1 a0 end.
    match &x6 with | b7 b6 b5 b4 b3 b2 b1 b0 end.
    match &x5 with | c7 c6 c5 c4 c3 c2 c1 c0 end.
    match &x4 with | d7 d6 d5 d4 d3 d2 d1 d0 end.
    match &x3 with | e7 e6 e5 e4 e3 e2 e1 e0 end.
    match &x2 with | f7 f6 f5 f4 f3 f2 f1 f0 end.
    match &x1 with | g7 g6 g5 g4 g3 g2 g1 g0 end.
    match &x0 with | h7 h6 h5 h4 h3 h2 h1 h0 end.
    quod idem est.
  }
  leibniz &same, &halved in |- *.
  let proof s7 := Byte.conversion.nat0.fast.prepending (Byte.bit.highest &x7) &x7.
  let proof s6 := Byte.conversion.nat0.fast.appending.additivity.propagation _ _ &y6 _ &s7.
  let proof s5 := Byte.conversion.nat0.fast.appending.additivity.propagation _ _ &y5 _ &s6.
  let proof s4 := Byte.conversion.nat0.fast.appending.additivity.propagation _ _ &y4 _ &s5.
  let proof s3 := Byte.conversion.nat0.fast.appending.additivity.propagation _ _ &y3 _ &s4.
  let proof s2 := Byte.conversion.nat0.fast.appending.additivity.propagation _ _ &y2 _ &s3.
  let proof s1 := Byte.conversion.nat0.fast.appending.additivity.propagation _ _ &y1 _ &s2.
  let proof s0 := Byte.conversion.nat0.fast.appending.additivity.propagation _ _ &y0 _ &s1.
  match &x7 with | a7 a6 a5 a4 a3 a2 a1 a0 end.
  match &a7 with | | end; ipso &s0.
Qed.

End halving. (* Word.W64.Width.conversion.nat0.fast.halving *)

End fast. (* Word.W64.Width.conversion.nat0.fast *)

End nat0. (* Word.W64.Width.conversion.nat0 *)

End conversion. (* Word.W64.Width.conversion *)

Module rotation. (* Word.W64.Width.rotation *)

Module left. (* Word.W64.Width.rotation.left *)

(* Word.W64.Width.rotation.left.period *)
Definition period := Word.W64.rotation.left.period.
(* Word.W64.Width.rotation.left.inverse *)
Definition inverse := Word.W64.rotation.left.inverse.

End left. (* Word.W64.Width.rotation.left *)

Module right. (* Word.W64.Width.rotation.right *)

(* Word.W64.Width.rotation.right.period *)
Definition period := Word.W64.rotation.right.period.
(* Word.W64.Width.rotation.right.inverse *)
Definition inverse := Word.W64.rotation.right.inverse.

End right. (* Word.W64.Width.rotation.right *)

End rotation. (* Word.W64.Width.rotation *)

End Width. (* Word.W64.Width *)

Include Word.Laws Width.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Word.W64.equality.reflection) :: known ().

Instance W64_comparable
  : Comparable T :=
  {| Comparable.equal_to := equal_to
   ; Comparable.reflection := equality.reflection |}.

End W64. (* Word.W64 *)

Abbreviation W64 := W64.T.

End Word. (* Word *)

Existing Instance Word.W64.W64_comparable.

Export (notations) Word.W64.

(* A double word is written in hexadecimal, most significant digit first,
 * and prints back the same way, in sixteen digits: [0x0123456789ABCDEF%w64]
 * has the most significant byte [0x01] and the least significant [0xEF].
 *)
Number Notation Word.W64.T Word.W64.convert.from.numeral Word.W64.convert.into.numeral
  : principia_w64_scope.

Bind Scope principia_w64_scope with Word.W64.T.
