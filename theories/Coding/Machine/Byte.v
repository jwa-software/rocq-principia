(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Commutative.
From Principia Require Import Algebra.Group.
From Principia Require Import Algebra.Idempotent.
From Principia Require Import Algebra.Monoid.
From Principia Require Import Algebra.Ring.
From Principia Require Import Algebra.Semi.Group.
From Principia Require Import Coding.Machine.Bit.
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
From Principia Require Import Types.Typeclass.Ordered.

Local Unset Elimination Schemes.

Module Byte. (* Byte *)

(* Eight bits, the most significant first, as a binary number is written. *)
(* Byte.T *)
Inductive T : Type :=
  | introduction : Bit -> Bit -> Bit -> Bit -> Bit -> Bit -> Bit -> Bit -> T.

Abbreviation Byte := T.

(* Byte.Zero *)
(* [Byte] *)
Definition Zero :=
  Byte.introduction
    0 0 0 0 0 0 0 0.

(* The number of values, 256 (2^8), written in binary digits. *)
(* Byte.modulus *)
(* [Nat.Fast] *)
Definition modulus := 100000000%nat_fast.

(* Bit by bit, the most significant first. *)
(* Byte.equal_to *)
(* [Byte -> Byte -> Bool] *)
Definition equal_to := fun (x : Byte) (y : Byte) .
  match x, y with
  | Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0, Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0 =>
      (Bit.equal_to x7 y7 && (Bit.equal_to x6 y6 && (Bit.equal_to x5 y5
        && (Bit.equal_to x4 y4 && (Bit.equal_to x3 y3 && (Bit.equal_to x2 y2
        && (Bit.equal_to x1 y1 && Bit.equal_to x0 y0)))))))%bool
  end.

(* Byte.flip *)
(* [Byte -> Byte] *)
Definition flip := fun (x : Byte) .
  match x with
  | Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0 =>
      Byte.introduction
        (Bit.flip x7) (Bit.flip x6) (Bit.flip x5) (Bit.flip x4)
        (Bit.flip x3) (Bit.flip x2) (Bit.flip x1) (Bit.flip x0)
  end.

Notation "~. x" := (flip x) (only parsing)
  : principia_byte_scope.

(* Byte.and *)
(* [Byte -> Byte -> Byte] *)
Definition and := fun (x : Byte) (y : Byte) .
  match x with
  | Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0 =>
      match y with
      | Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0 =>
          Byte.introduction
            (Bit.and x7 y7) (Bit.and x6 y6) (Bit.and x5 y5) (Bit.and x4 y4)
            (Bit.and x3 y3) (Bit.and x2 y2) (Bit.and x1 y1) (Bit.and x0 y0)
      end
  end.

Notation "x &. y" := (and x y) (only parsing)
  : principia_byte_scope.

(* Byte.or *)
(* [Byte -> Byte -> Byte] *)
Definition or := fun (x : Byte) (y : Byte) .
  match x with
  | Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0 =>
      match y with
      | Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0 =>
          Byte.introduction
            (Bit.or x7 y7) (Bit.or x6 y6) (Bit.or x5 y5) (Bit.or x4 y4)
            (Bit.or x3 y3) (Bit.or x2 y2) (Bit.or x1 y1) (Bit.or x0 y0)
      end
  end.

Notation "x |. y" := (or x y) (only parsing)
  : principia_byte_scope.

(* Byte.xor *)
(* [Byte -> Byte -> Byte] *)
Definition xor := fun (x : Byte) (y : Byte) .
  match x with
  | Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0 =>
      match y with
      | Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0 =>
          Byte.introduction
            (Bit.xor x7 y7) (Bit.xor x6 y6) (Bit.xor x5 y5) (Bit.xor x4 y4)
            (Bit.xor x3 y3) (Bit.xor x2 y2) (Bit.xor x1 y1) (Bit.xor x0 y0)
      end
  end.

Notation "x ^. y" := (xor x y) (only parsing)
  : principia_byte_scope.

Module rotate. (* Byte.rotate *)

Module left. (* Byte.rotate.left *)

Module nat. (* Byte.rotate.left.nat *)

(* [k] places toward the most significant end, each bit leaving there coming
 * back at the other, read off the bits of [k]: [k :: 0] rotates by [k]
 * twice, [k :: 1] twice and then one place.
 *)
(* Byte.rotate.left.nat.fast *)
(* [Byte -> Nat.Fast -> Byte] *)
Fixpoint fast (x : Byte) (k : Nat.Fast) : Byte :=
  let place := fun (y : Byte) .
    match y with
    | Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0 =>
        Byte.introduction y6 y5 y4 y3 y2 y1 y0 y7
    end in
  match k with
  | Nat.Fast.Unity         => place x
  | Nat.Fast.AppendZero k' => fast (fast x k') k'
  | Nat.Fast.AppendOne k'  => place (fast (fast x k') k')
  end.

End nat. (* Byte.rotate.left.nat *)

End left. (* Byte.rotate.left *)

Module right. (* Byte.rotate.right *)

Module nat. (* Byte.rotate.right.nat *)

(* [k] places toward the least significant end, each bit leaving there
 * coming back at the other; [k :: 1] takes its one place first, the reverse
 * of [rotate.left.nat.fast], so that each undoes the other.
 *)
(* Byte.rotate.right.nat.fast *)
(* [Byte -> Nat.Fast -> Byte] *)
Fixpoint fast (x : Byte) (k : Nat.Fast) : Byte :=
  let place := fun (y : Byte) .
    match y with
    | Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0 =>
        Byte.introduction y0 y7 y6 y5 y4 y3 y2 y1
    end in
  match k with
  | Nat.Fast.Unity         => place x
  | Nat.Fast.AppendZero k' => fast (fast x k') k'
  | Nat.Fast.AppendOne k'  => fast (fast (place x) k') k'
  end.

End nat. (* Byte.rotate.right.nat *)

End right. (* Byte.rotate.right *)

(* A rotation by eight places gives the byte back, so [k] is taken modulo
 * eight, [1000] in binary digits, first.
 *)
(* Byte.rotate.left *)
(* [Byte -> Nat0.Fast -> Byte] *)
Definition left := fun (x : Byte) (k : Nat0.Fast) .
  match (k %. 1000%nat_fast)%nat0_fast with
  | Nat0.Fast.Zero       => x
  | Nat0.Fast.Positive n => left.nat.fast x n
  end.

(* As [rotate.left], [k] taken modulo eight first. *)
(* Byte.rotate.right *)
(* [Byte -> Nat0.Fast -> Byte] *)
Definition right := fun (x : Byte) (k : Nat0.Fast) .
  match (k %. 1000%nat_fast)%nat0_fast with
  | Nat0.Fast.Zero       => x
  | Nat0.Fast.Positive n => right.nat.fast x n
  end.

End rotate. (* Byte.rotate *)

Module bit. (* Byte.bit *)

(* The most significant bit. *)
(* Byte.bit.highest *)
(* [Byte -> Bit] *)
Definition highest := fun (x : Byte) .
  match x with
  | Byte.introduction x7 _ _ _ _ _ _ _ => x7
  end.

(* The least significant bit. *)
(* Byte.bit.lowest *)
(* [Byte -> Bit] *)
Definition lowest := fun (x : Byte) .
  match x with
  | Byte.introduction _ _ _ _ _ _ _ x0 => x0
  end.

End bit. (* Byte.bit *)

Module append. (* Byte.append *)

(* [x] with [c] written after its lowest bit, the highest bit dropped. *)
(* Byte.append.bit *)
(* [Bit -> Byte -> Byte] *)
Definition bit := fun (c : Bit) (x : Byte) .
  match x with
  | Byte.introduction _ x6 x5 x4 x3 x2 x1 x0 =>
      Byte.introduction x6 x5 x4 x3 x2 x1 x0 c
  end.

(* [x] with the four bits of a hexadecimal digit shifted in at the least
 * significant end, or [None] when that would push a 1 out at the other, so
 * that a literal past two significant digits is refused.
 *)
(* Byte.append.digit *)
(* [Option Byte -> Bit -> Bit -> Bit -> Bit -> Option Byte] *)
Definition digit := fun (x : Option Byte) (d3 : Bit) (d2 : Bit) (d1 : Bit) (d0 : Bit) .
  match x with
  | Some (Byte.introduction 0 0 0 0 x3 x2 x1 x0) =>
      Some (Byte.introduction x3 x2 x1 x0 d3 d2 d1 d0)
  | _ => None
  end.

Module nat0. (* Byte.append.nat0 *)

(* [n] with the eight bits of [x] written after its lowest bit: 256 times
 * [n], plus the value of [x].
 *)
(* Byte.append.nat0.fast *)
(* [Nat0.Fast -> Byte -> Nat0.Fast] *)
Definition fast := fun (n : Nat0.Fast) (x : Byte) .
  match x with
  | Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0 =>
      Nat0.Fast.append.bit (Bit.convert.into.bool x0)
        (Nat0.Fast.append.bit (Bit.convert.into.bool x1)
          (Nat0.Fast.append.bit (Bit.convert.into.bool x2)
            (Nat0.Fast.append.bit (Bit.convert.into.bool x3)
              (Nat0.Fast.append.bit (Bit.convert.into.bool x4)
                (Nat0.Fast.append.bit (Bit.convert.into.bool x5)
                  (Nat0.Fast.append.bit (Bit.convert.into.bool x6)
                    (Nat0.Fast.append.bit (Bit.convert.into.bool x7) n)))))))
  end.

End nat0. (* Byte.append.nat0 *)

End append. (* Byte.append *)

Module prepend. (* Byte.prepend *)

(* [x] with [c] written before its highest bit, the lowest bit dropped. *)
(* Byte.prepend.bit *)
(* [Bit -> Byte -> Byte] *)
Definition bit := fun (c : Bit) (x : Byte) .
  match x with
  | Byte.introduction x7 x6 x5 x4 x3 x2 x1 _ =>
      Byte.introduction c x7 x6 x5 x4 x3 x2 x1
  end.

End prepend. (* Byte.prepend *)

Module split. (* Byte.split *)

Module nat0. (* Byte.split.nat0 *)

(* The lowest eight bits of [n] as a byte, and [n] without them. *)
(* Byte.split.nat0.fast *)
(* [Nat0.Fast -> Product Byte Nat0.Fast] *)
Definition fast := fun (n : Nat0.Fast) .
  let lowest := fun (m : Nat0.Fast) .
    match m with
    | Nat0.Fast.Zero                             => Bit.Zero
    | Nat0.Fast.Positive Nat.Fast.Unity          => Bit.One
    | Nat0.Fast.Positive (Nat.Fast.AppendZero _) => Bit.Zero
    | Nat0.Fast.Positive (Nat.Fast.AppendOne _)  => Bit.One
    end in
  let n1 := Nat0.Fast.halve n in
  let n2 := Nat0.Fast.halve n1 in
  let n3 := Nat0.Fast.halve n2 in
  let n4 := Nat0.Fast.halve n3 in
  let n5 := Nat0.Fast.halve n4 in
  let n6 := Nat0.Fast.halve n5 in
  let n7 := Nat0.Fast.halve n6 in
  let n8 := Nat0.Fast.halve n7 in
  (Byte.introduction
    (lowest n7) (lowest n6) (lowest n5) (lowest n4) (lowest n3) (lowest n2) (lowest n1) (lowest n),
    n8)%prod.

End nat0. (* Byte.split.nat0 *)

End split. (* Byte.split *)

Module digit. (* Byte.digit *)

(* The hexadecimal digit of four bits, the most significant first, before
 * the digits [rest].
 *)
(* Byte.digit.hex *)
(* [Bit -> Bit -> Bit -> Bit -> Literal.HEX.Unsigned -> Literal.HEX.Unsigned] *)
Definition hex :=
  fun (d3 : Bit) (d2 : Bit) (d1 : Bit) (d0 : Bit) (rest : Literal.HEX.Unsigned) .
    match d3, d2, d1, d0 with
    | 0%bit, 0%bit, 0%bit, 0%bit => Literal.HEX.Unsigned.Zero     rest
    | 0%bit, 0%bit, 0%bit, 1%bit => Literal.HEX.Unsigned.One      rest
    | 0%bit, 0%bit, 1%bit, 0%bit => Literal.HEX.Unsigned.Two      rest
    | 0%bit, 0%bit, 1%bit, 1%bit => Literal.HEX.Unsigned.Three    rest
    | 0%bit, 1%bit, 0%bit, 0%bit => Literal.HEX.Unsigned.Four     rest
    | 0%bit, 1%bit, 0%bit, 1%bit => Literal.HEX.Unsigned.Five     rest
    | 0%bit, 1%bit, 1%bit, 0%bit => Literal.HEX.Unsigned.Six      rest
    | 0%bit, 1%bit, 1%bit, 1%bit => Literal.HEX.Unsigned.Seven    rest
    | 1%bit, 0%bit, 0%bit, 0%bit => Literal.HEX.Unsigned.Eight    rest
    | 1%bit, 0%bit, 0%bit, 1%bit => Literal.HEX.Unsigned.Nine     rest
    | 1%bit, 0%bit, 1%bit, 0%bit => Literal.HEX.Unsigned.Ten      rest
    | 1%bit, 0%bit, 1%bit, 1%bit => Literal.HEX.Unsigned.Eleven   rest
    | 1%bit, 1%bit, 0%bit, 0%bit => Literal.HEX.Unsigned.Twelve   rest
    | 1%bit, 1%bit, 0%bit, 1%bit => Literal.HEX.Unsigned.Thirteen rest
    | 1%bit, 1%bit, 1%bit, 0%bit => Literal.HEX.Unsigned.Fourteen rest
    | 1%bit, 1%bit, 1%bit, 1%bit => Literal.HEX.Unsigned.Fifteen  rest
    end.

End digit. (* Byte.digit *)

Module convert. (* Byte.convert *)

Module into. (* Byte.convert.into *)

Module nat0. (* Byte.convert.into.nat0 *)

(* The value of [x], from 0 to 255. *)
(* Byte.convert.into.nat0.fast *)
(* [Byte -> Nat0.Fast] *)
Definition fast := fun (x : Byte) . append.nat0.fast Nat0.Fast.Zero x.

End nat0. (* Byte.convert.into.nat0 *)

(* [x] as a literal of two hexadecimal digits. *)
(* Byte.convert.into.numeral *)
(* [Byte -> Literal.Unsigned] *)
Definition numeral := fun (x : Byte) .
  match x with
  | Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0 =>
      Literal.Unsigned.HEX
        (digit.hex x7 x6 x5 x4
          (digit.hex x3 x2 x1 x0 Literal.HEX.Unsigned.End))
  end.

Module literal. (* Byte.convert.into.literal *)

(* The literal byte of [x], written in hexadecimal beside its bits. *)
(* Byte.convert.into.literal.byte *)
(* [Byte -> Literal.Byte] *)
Definition byte := fun (x : Byte) .
  match x with
  | Byte.introduction 0 0 0 0 0 0 0 0 => 0x00%literal_byte
  | Byte.introduction 0 0 0 0 0 0 0 1 => 0x01%literal_byte
  | Byte.introduction 0 0 0 0 0 0 1 0 => 0x02%literal_byte
  | Byte.introduction 0 0 0 0 0 0 1 1 => 0x03%literal_byte
  | Byte.introduction 0 0 0 0 0 1 0 0 => 0x04%literal_byte
  | Byte.introduction 0 0 0 0 0 1 0 1 => 0x05%literal_byte
  | Byte.introduction 0 0 0 0 0 1 1 0 => 0x06%literal_byte
  | Byte.introduction 0 0 0 0 0 1 1 1 => 0x07%literal_byte
  | Byte.introduction 0 0 0 0 1 0 0 0 => 0x08%literal_byte
  | Byte.introduction 0 0 0 0 1 0 0 1 => 0x09%literal_byte
  | Byte.introduction 0 0 0 0 1 0 1 0 => 0x0a%literal_byte
  | Byte.introduction 0 0 0 0 1 0 1 1 => 0x0b%literal_byte
  | Byte.introduction 0 0 0 0 1 1 0 0 => 0x0c%literal_byte
  | Byte.introduction 0 0 0 0 1 1 0 1 => 0x0d%literal_byte
  | Byte.introduction 0 0 0 0 1 1 1 0 => 0x0e%literal_byte
  | Byte.introduction 0 0 0 0 1 1 1 1 => 0x0f%literal_byte
  | Byte.introduction 0 0 0 1 0 0 0 0 => 0x10%literal_byte
  | Byte.introduction 0 0 0 1 0 0 0 1 => 0x11%literal_byte
  | Byte.introduction 0 0 0 1 0 0 1 0 => 0x12%literal_byte
  | Byte.introduction 0 0 0 1 0 0 1 1 => 0x13%literal_byte
  | Byte.introduction 0 0 0 1 0 1 0 0 => 0x14%literal_byte
  | Byte.introduction 0 0 0 1 0 1 0 1 => 0x15%literal_byte
  | Byte.introduction 0 0 0 1 0 1 1 0 => 0x16%literal_byte
  | Byte.introduction 0 0 0 1 0 1 1 1 => 0x17%literal_byte
  | Byte.introduction 0 0 0 1 1 0 0 0 => 0x18%literal_byte
  | Byte.introduction 0 0 0 1 1 0 0 1 => 0x19%literal_byte
  | Byte.introduction 0 0 0 1 1 0 1 0 => 0x1a%literal_byte
  | Byte.introduction 0 0 0 1 1 0 1 1 => 0x1b%literal_byte
  | Byte.introduction 0 0 0 1 1 1 0 0 => 0x1c%literal_byte
  | Byte.introduction 0 0 0 1 1 1 0 1 => 0x1d%literal_byte
  | Byte.introduction 0 0 0 1 1 1 1 0 => 0x1e%literal_byte
  | Byte.introduction 0 0 0 1 1 1 1 1 => 0x1f%literal_byte
  | Byte.introduction 0 0 1 0 0 0 0 0 => 0x20%literal_byte
  | Byte.introduction 0 0 1 0 0 0 0 1 => 0x21%literal_byte
  | Byte.introduction 0 0 1 0 0 0 1 0 => 0x22%literal_byte
  | Byte.introduction 0 0 1 0 0 0 1 1 => 0x23%literal_byte
  | Byte.introduction 0 0 1 0 0 1 0 0 => 0x24%literal_byte
  | Byte.introduction 0 0 1 0 0 1 0 1 => 0x25%literal_byte
  | Byte.introduction 0 0 1 0 0 1 1 0 => 0x26%literal_byte
  | Byte.introduction 0 0 1 0 0 1 1 1 => 0x27%literal_byte
  | Byte.introduction 0 0 1 0 1 0 0 0 => 0x28%literal_byte
  | Byte.introduction 0 0 1 0 1 0 0 1 => 0x29%literal_byte
  | Byte.introduction 0 0 1 0 1 0 1 0 => 0x2a%literal_byte
  | Byte.introduction 0 0 1 0 1 0 1 1 => 0x2b%literal_byte
  | Byte.introduction 0 0 1 0 1 1 0 0 => 0x2c%literal_byte
  | Byte.introduction 0 0 1 0 1 1 0 1 => 0x2d%literal_byte
  | Byte.introduction 0 0 1 0 1 1 1 0 => 0x2e%literal_byte
  | Byte.introduction 0 0 1 0 1 1 1 1 => 0x2f%literal_byte
  | Byte.introduction 0 0 1 1 0 0 0 0 => 0x30%literal_byte
  | Byte.introduction 0 0 1 1 0 0 0 1 => 0x31%literal_byte
  | Byte.introduction 0 0 1 1 0 0 1 0 => 0x32%literal_byte
  | Byte.introduction 0 0 1 1 0 0 1 1 => 0x33%literal_byte
  | Byte.introduction 0 0 1 1 0 1 0 0 => 0x34%literal_byte
  | Byte.introduction 0 0 1 1 0 1 0 1 => 0x35%literal_byte
  | Byte.introduction 0 0 1 1 0 1 1 0 => 0x36%literal_byte
  | Byte.introduction 0 0 1 1 0 1 1 1 => 0x37%literal_byte
  | Byte.introduction 0 0 1 1 1 0 0 0 => 0x38%literal_byte
  | Byte.introduction 0 0 1 1 1 0 0 1 => 0x39%literal_byte
  | Byte.introduction 0 0 1 1 1 0 1 0 => 0x3a%literal_byte
  | Byte.introduction 0 0 1 1 1 0 1 1 => 0x3b%literal_byte
  | Byte.introduction 0 0 1 1 1 1 0 0 => 0x3c%literal_byte
  | Byte.introduction 0 0 1 1 1 1 0 1 => 0x3d%literal_byte
  | Byte.introduction 0 0 1 1 1 1 1 0 => 0x3e%literal_byte
  | Byte.introduction 0 0 1 1 1 1 1 1 => 0x3f%literal_byte
  | Byte.introduction 0 1 0 0 0 0 0 0 => 0x40%literal_byte
  | Byte.introduction 0 1 0 0 0 0 0 1 => 0x41%literal_byte
  | Byte.introduction 0 1 0 0 0 0 1 0 => 0x42%literal_byte
  | Byte.introduction 0 1 0 0 0 0 1 1 => 0x43%literal_byte
  | Byte.introduction 0 1 0 0 0 1 0 0 => 0x44%literal_byte
  | Byte.introduction 0 1 0 0 0 1 0 1 => 0x45%literal_byte
  | Byte.introduction 0 1 0 0 0 1 1 0 => 0x46%literal_byte
  | Byte.introduction 0 1 0 0 0 1 1 1 => 0x47%literal_byte
  | Byte.introduction 0 1 0 0 1 0 0 0 => 0x48%literal_byte
  | Byte.introduction 0 1 0 0 1 0 0 1 => 0x49%literal_byte
  | Byte.introduction 0 1 0 0 1 0 1 0 => 0x4a%literal_byte
  | Byte.introduction 0 1 0 0 1 0 1 1 => 0x4b%literal_byte
  | Byte.introduction 0 1 0 0 1 1 0 0 => 0x4c%literal_byte
  | Byte.introduction 0 1 0 0 1 1 0 1 => 0x4d%literal_byte
  | Byte.introduction 0 1 0 0 1 1 1 0 => 0x4e%literal_byte
  | Byte.introduction 0 1 0 0 1 1 1 1 => 0x4f%literal_byte
  | Byte.introduction 0 1 0 1 0 0 0 0 => 0x50%literal_byte
  | Byte.introduction 0 1 0 1 0 0 0 1 => 0x51%literal_byte
  | Byte.introduction 0 1 0 1 0 0 1 0 => 0x52%literal_byte
  | Byte.introduction 0 1 0 1 0 0 1 1 => 0x53%literal_byte
  | Byte.introduction 0 1 0 1 0 1 0 0 => 0x54%literal_byte
  | Byte.introduction 0 1 0 1 0 1 0 1 => 0x55%literal_byte
  | Byte.introduction 0 1 0 1 0 1 1 0 => 0x56%literal_byte
  | Byte.introduction 0 1 0 1 0 1 1 1 => 0x57%literal_byte
  | Byte.introduction 0 1 0 1 1 0 0 0 => 0x58%literal_byte
  | Byte.introduction 0 1 0 1 1 0 0 1 => 0x59%literal_byte
  | Byte.introduction 0 1 0 1 1 0 1 0 => 0x5a%literal_byte
  | Byte.introduction 0 1 0 1 1 0 1 1 => 0x5b%literal_byte
  | Byte.introduction 0 1 0 1 1 1 0 0 => 0x5c%literal_byte
  | Byte.introduction 0 1 0 1 1 1 0 1 => 0x5d%literal_byte
  | Byte.introduction 0 1 0 1 1 1 1 0 => 0x5e%literal_byte
  | Byte.introduction 0 1 0 1 1 1 1 1 => 0x5f%literal_byte
  | Byte.introduction 0 1 1 0 0 0 0 0 => 0x60%literal_byte
  | Byte.introduction 0 1 1 0 0 0 0 1 => 0x61%literal_byte
  | Byte.introduction 0 1 1 0 0 0 1 0 => 0x62%literal_byte
  | Byte.introduction 0 1 1 0 0 0 1 1 => 0x63%literal_byte
  | Byte.introduction 0 1 1 0 0 1 0 0 => 0x64%literal_byte
  | Byte.introduction 0 1 1 0 0 1 0 1 => 0x65%literal_byte
  | Byte.introduction 0 1 1 0 0 1 1 0 => 0x66%literal_byte
  | Byte.introduction 0 1 1 0 0 1 1 1 => 0x67%literal_byte
  | Byte.introduction 0 1 1 0 1 0 0 0 => 0x68%literal_byte
  | Byte.introduction 0 1 1 0 1 0 0 1 => 0x69%literal_byte
  | Byte.introduction 0 1 1 0 1 0 1 0 => 0x6a%literal_byte
  | Byte.introduction 0 1 1 0 1 0 1 1 => 0x6b%literal_byte
  | Byte.introduction 0 1 1 0 1 1 0 0 => 0x6c%literal_byte
  | Byte.introduction 0 1 1 0 1 1 0 1 => 0x6d%literal_byte
  | Byte.introduction 0 1 1 0 1 1 1 0 => 0x6e%literal_byte
  | Byte.introduction 0 1 1 0 1 1 1 1 => 0x6f%literal_byte
  | Byte.introduction 0 1 1 1 0 0 0 0 => 0x70%literal_byte
  | Byte.introduction 0 1 1 1 0 0 0 1 => 0x71%literal_byte
  | Byte.introduction 0 1 1 1 0 0 1 0 => 0x72%literal_byte
  | Byte.introduction 0 1 1 1 0 0 1 1 => 0x73%literal_byte
  | Byte.introduction 0 1 1 1 0 1 0 0 => 0x74%literal_byte
  | Byte.introduction 0 1 1 1 0 1 0 1 => 0x75%literal_byte
  | Byte.introduction 0 1 1 1 0 1 1 0 => 0x76%literal_byte
  | Byte.introduction 0 1 1 1 0 1 1 1 => 0x77%literal_byte
  | Byte.introduction 0 1 1 1 1 0 0 0 => 0x78%literal_byte
  | Byte.introduction 0 1 1 1 1 0 0 1 => 0x79%literal_byte
  | Byte.introduction 0 1 1 1 1 0 1 0 => 0x7a%literal_byte
  | Byte.introduction 0 1 1 1 1 0 1 1 => 0x7b%literal_byte
  | Byte.introduction 0 1 1 1 1 1 0 0 => 0x7c%literal_byte
  | Byte.introduction 0 1 1 1 1 1 0 1 => 0x7d%literal_byte
  | Byte.introduction 0 1 1 1 1 1 1 0 => 0x7e%literal_byte
  | Byte.introduction 0 1 1 1 1 1 1 1 => 0x7f%literal_byte
  | Byte.introduction 1 0 0 0 0 0 0 0 => 0x80%literal_byte
  | Byte.introduction 1 0 0 0 0 0 0 1 => 0x81%literal_byte
  | Byte.introduction 1 0 0 0 0 0 1 0 => 0x82%literal_byte
  | Byte.introduction 1 0 0 0 0 0 1 1 => 0x83%literal_byte
  | Byte.introduction 1 0 0 0 0 1 0 0 => 0x84%literal_byte
  | Byte.introduction 1 0 0 0 0 1 0 1 => 0x85%literal_byte
  | Byte.introduction 1 0 0 0 0 1 1 0 => 0x86%literal_byte
  | Byte.introduction 1 0 0 0 0 1 1 1 => 0x87%literal_byte
  | Byte.introduction 1 0 0 0 1 0 0 0 => 0x88%literal_byte
  | Byte.introduction 1 0 0 0 1 0 0 1 => 0x89%literal_byte
  | Byte.introduction 1 0 0 0 1 0 1 0 => 0x8a%literal_byte
  | Byte.introduction 1 0 0 0 1 0 1 1 => 0x8b%literal_byte
  | Byte.introduction 1 0 0 0 1 1 0 0 => 0x8c%literal_byte
  | Byte.introduction 1 0 0 0 1 1 0 1 => 0x8d%literal_byte
  | Byte.introduction 1 0 0 0 1 1 1 0 => 0x8e%literal_byte
  | Byte.introduction 1 0 0 0 1 1 1 1 => 0x8f%literal_byte
  | Byte.introduction 1 0 0 1 0 0 0 0 => 0x90%literal_byte
  | Byte.introduction 1 0 0 1 0 0 0 1 => 0x91%literal_byte
  | Byte.introduction 1 0 0 1 0 0 1 0 => 0x92%literal_byte
  | Byte.introduction 1 0 0 1 0 0 1 1 => 0x93%literal_byte
  | Byte.introduction 1 0 0 1 0 1 0 0 => 0x94%literal_byte
  | Byte.introduction 1 0 0 1 0 1 0 1 => 0x95%literal_byte
  | Byte.introduction 1 0 0 1 0 1 1 0 => 0x96%literal_byte
  | Byte.introduction 1 0 0 1 0 1 1 1 => 0x97%literal_byte
  | Byte.introduction 1 0 0 1 1 0 0 0 => 0x98%literal_byte
  | Byte.introduction 1 0 0 1 1 0 0 1 => 0x99%literal_byte
  | Byte.introduction 1 0 0 1 1 0 1 0 => 0x9a%literal_byte
  | Byte.introduction 1 0 0 1 1 0 1 1 => 0x9b%literal_byte
  | Byte.introduction 1 0 0 1 1 1 0 0 => 0x9c%literal_byte
  | Byte.introduction 1 0 0 1 1 1 0 1 => 0x9d%literal_byte
  | Byte.introduction 1 0 0 1 1 1 1 0 => 0x9e%literal_byte
  | Byte.introduction 1 0 0 1 1 1 1 1 => 0x9f%literal_byte
  | Byte.introduction 1 0 1 0 0 0 0 0 => 0xa0%literal_byte
  | Byte.introduction 1 0 1 0 0 0 0 1 => 0xa1%literal_byte
  | Byte.introduction 1 0 1 0 0 0 1 0 => 0xa2%literal_byte
  | Byte.introduction 1 0 1 0 0 0 1 1 => 0xa3%literal_byte
  | Byte.introduction 1 0 1 0 0 1 0 0 => 0xa4%literal_byte
  | Byte.introduction 1 0 1 0 0 1 0 1 => 0xa5%literal_byte
  | Byte.introduction 1 0 1 0 0 1 1 0 => 0xa6%literal_byte
  | Byte.introduction 1 0 1 0 0 1 1 1 => 0xa7%literal_byte
  | Byte.introduction 1 0 1 0 1 0 0 0 => 0xa8%literal_byte
  | Byte.introduction 1 0 1 0 1 0 0 1 => 0xa9%literal_byte
  | Byte.introduction 1 0 1 0 1 0 1 0 => 0xaa%literal_byte
  | Byte.introduction 1 0 1 0 1 0 1 1 => 0xab%literal_byte
  | Byte.introduction 1 0 1 0 1 1 0 0 => 0xac%literal_byte
  | Byte.introduction 1 0 1 0 1 1 0 1 => 0xad%literal_byte
  | Byte.introduction 1 0 1 0 1 1 1 0 => 0xae%literal_byte
  | Byte.introduction 1 0 1 0 1 1 1 1 => 0xaf%literal_byte
  | Byte.introduction 1 0 1 1 0 0 0 0 => 0xb0%literal_byte
  | Byte.introduction 1 0 1 1 0 0 0 1 => 0xb1%literal_byte
  | Byte.introduction 1 0 1 1 0 0 1 0 => 0xb2%literal_byte
  | Byte.introduction 1 0 1 1 0 0 1 1 => 0xb3%literal_byte
  | Byte.introduction 1 0 1 1 0 1 0 0 => 0xb4%literal_byte
  | Byte.introduction 1 0 1 1 0 1 0 1 => 0xb5%literal_byte
  | Byte.introduction 1 0 1 1 0 1 1 0 => 0xb6%literal_byte
  | Byte.introduction 1 0 1 1 0 1 1 1 => 0xb7%literal_byte
  | Byte.introduction 1 0 1 1 1 0 0 0 => 0xb8%literal_byte
  | Byte.introduction 1 0 1 1 1 0 0 1 => 0xb9%literal_byte
  | Byte.introduction 1 0 1 1 1 0 1 0 => 0xba%literal_byte
  | Byte.introduction 1 0 1 1 1 0 1 1 => 0xbb%literal_byte
  | Byte.introduction 1 0 1 1 1 1 0 0 => 0xbc%literal_byte
  | Byte.introduction 1 0 1 1 1 1 0 1 => 0xbd%literal_byte
  | Byte.introduction 1 0 1 1 1 1 1 0 => 0xbe%literal_byte
  | Byte.introduction 1 0 1 1 1 1 1 1 => 0xbf%literal_byte
  | Byte.introduction 1 1 0 0 0 0 0 0 => 0xc0%literal_byte
  | Byte.introduction 1 1 0 0 0 0 0 1 => 0xc1%literal_byte
  | Byte.introduction 1 1 0 0 0 0 1 0 => 0xc2%literal_byte
  | Byte.introduction 1 1 0 0 0 0 1 1 => 0xc3%literal_byte
  | Byte.introduction 1 1 0 0 0 1 0 0 => 0xc4%literal_byte
  | Byte.introduction 1 1 0 0 0 1 0 1 => 0xc5%literal_byte
  | Byte.introduction 1 1 0 0 0 1 1 0 => 0xc6%literal_byte
  | Byte.introduction 1 1 0 0 0 1 1 1 => 0xc7%literal_byte
  | Byte.introduction 1 1 0 0 1 0 0 0 => 0xc8%literal_byte
  | Byte.introduction 1 1 0 0 1 0 0 1 => 0xc9%literal_byte
  | Byte.introduction 1 1 0 0 1 0 1 0 => 0xca%literal_byte
  | Byte.introduction 1 1 0 0 1 0 1 1 => 0xcb%literal_byte
  | Byte.introduction 1 1 0 0 1 1 0 0 => 0xcc%literal_byte
  | Byte.introduction 1 1 0 0 1 1 0 1 => 0xcd%literal_byte
  | Byte.introduction 1 1 0 0 1 1 1 0 => 0xce%literal_byte
  | Byte.introduction 1 1 0 0 1 1 1 1 => 0xcf%literal_byte
  | Byte.introduction 1 1 0 1 0 0 0 0 => 0xd0%literal_byte
  | Byte.introduction 1 1 0 1 0 0 0 1 => 0xd1%literal_byte
  | Byte.introduction 1 1 0 1 0 0 1 0 => 0xd2%literal_byte
  | Byte.introduction 1 1 0 1 0 0 1 1 => 0xd3%literal_byte
  | Byte.introduction 1 1 0 1 0 1 0 0 => 0xd4%literal_byte
  | Byte.introduction 1 1 0 1 0 1 0 1 => 0xd5%literal_byte
  | Byte.introduction 1 1 0 1 0 1 1 0 => 0xd6%literal_byte
  | Byte.introduction 1 1 0 1 0 1 1 1 => 0xd7%literal_byte
  | Byte.introduction 1 1 0 1 1 0 0 0 => 0xd8%literal_byte
  | Byte.introduction 1 1 0 1 1 0 0 1 => 0xd9%literal_byte
  | Byte.introduction 1 1 0 1 1 0 1 0 => 0xda%literal_byte
  | Byte.introduction 1 1 0 1 1 0 1 1 => 0xdb%literal_byte
  | Byte.introduction 1 1 0 1 1 1 0 0 => 0xdc%literal_byte
  | Byte.introduction 1 1 0 1 1 1 0 1 => 0xdd%literal_byte
  | Byte.introduction 1 1 0 1 1 1 1 0 => 0xde%literal_byte
  | Byte.introduction 1 1 0 1 1 1 1 1 => 0xdf%literal_byte
  | Byte.introduction 1 1 1 0 0 0 0 0 => 0xe0%literal_byte
  | Byte.introduction 1 1 1 0 0 0 0 1 => 0xe1%literal_byte
  | Byte.introduction 1 1 1 0 0 0 1 0 => 0xe2%literal_byte
  | Byte.introduction 1 1 1 0 0 0 1 1 => 0xe3%literal_byte
  | Byte.introduction 1 1 1 0 0 1 0 0 => 0xe4%literal_byte
  | Byte.introduction 1 1 1 0 0 1 0 1 => 0xe5%literal_byte
  | Byte.introduction 1 1 1 0 0 1 1 0 => 0xe6%literal_byte
  | Byte.introduction 1 1 1 0 0 1 1 1 => 0xe7%literal_byte
  | Byte.introduction 1 1 1 0 1 0 0 0 => 0xe8%literal_byte
  | Byte.introduction 1 1 1 0 1 0 0 1 => 0xe9%literal_byte
  | Byte.introduction 1 1 1 0 1 0 1 0 => 0xea%literal_byte
  | Byte.introduction 1 1 1 0 1 0 1 1 => 0xeb%literal_byte
  | Byte.introduction 1 1 1 0 1 1 0 0 => 0xec%literal_byte
  | Byte.introduction 1 1 1 0 1 1 0 1 => 0xed%literal_byte
  | Byte.introduction 1 1 1 0 1 1 1 0 => 0xee%literal_byte
  | Byte.introduction 1 1 1 0 1 1 1 1 => 0xef%literal_byte
  | Byte.introduction 1 1 1 1 0 0 0 0 => 0xf0%literal_byte
  | Byte.introduction 1 1 1 1 0 0 0 1 => 0xf1%literal_byte
  | Byte.introduction 1 1 1 1 0 0 1 0 => 0xf2%literal_byte
  | Byte.introduction 1 1 1 1 0 0 1 1 => 0xf3%literal_byte
  | Byte.introduction 1 1 1 1 0 1 0 0 => 0xf4%literal_byte
  | Byte.introduction 1 1 1 1 0 1 0 1 => 0xf5%literal_byte
  | Byte.introduction 1 1 1 1 0 1 1 0 => 0xf6%literal_byte
  | Byte.introduction 1 1 1 1 0 1 1 1 => 0xf7%literal_byte
  | Byte.introduction 1 1 1 1 1 0 0 0 => 0xf8%literal_byte
  | Byte.introduction 1 1 1 1 1 0 0 1 => 0xf9%literal_byte
  | Byte.introduction 1 1 1 1 1 0 1 0 => 0xfa%literal_byte
  | Byte.introduction 1 1 1 1 1 0 1 1 => 0xfb%literal_byte
  | Byte.introduction 1 1 1 1 1 1 0 0 => 0xfc%literal_byte
  | Byte.introduction 1 1 1 1 1 1 0 1 => 0xfd%literal_byte
  | Byte.introduction 1 1 1 1 1 1 1 0 => 0xfe%literal_byte
  | Byte.introduction 1 1 1 1 1 1 1 1 => 0xff%literal_byte
  end.

End literal. (* Byte.convert.into.literal *)

End into. (* Byte.convert.into *)

Module from. (* Byte.convert.from *)

Module nat0. (* Byte.convert.from.nat0 *)

(* The lowest eight bits of [n]. *)
(* Byte.convert.from.nat0.fast *)
(* [Nat0.Fast -> Byte] *)
Definition fast := fun (n : Nat0.Fast) . (pi_1 (split.nat0.fast n))%prod.

End nat0. (* Byte.convert.from.nat0 *)

(* [x] with the hexadecimal digits [h] appended, most significant first. *)
(* Byte.convert.from.hex *)
(* [Option Byte -> Literal.HEX.Unsigned -> Option Byte] *)
Fixpoint hex (x : Option Byte) (h : Literal.HEX.Unsigned) : Option Byte :=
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
 * refused, since a byte is bits and not a number.
 *)
(* Byte.convert.from.numeral *)
(* [Literal.Unsigned -> Option Byte] *)
Definition numeral := fun (u : Literal.Unsigned) .
  match u with
  | Literal.Unsigned.DEC _     => None
  | Literal.Unsigned.HEX h => convert.from.hex (Some Zero) h
  end.

Module literal. (* Byte.convert.from.literal *)

(* The byte of the literal byte [s]. *)
(* Byte.convert.from.literal.byte *)
(* [Literal.Byte -> Byte] *)
Definition byte := fun (s : Literal.Byte) .
  match s with
  | 0x00%literal_byte => Byte.introduction 0 0 0 0 0 0 0 0
  | 0x01%literal_byte => Byte.introduction 0 0 0 0 0 0 0 1
  | 0x02%literal_byte => Byte.introduction 0 0 0 0 0 0 1 0
  | 0x03%literal_byte => Byte.introduction 0 0 0 0 0 0 1 1
  | 0x04%literal_byte => Byte.introduction 0 0 0 0 0 1 0 0
  | 0x05%literal_byte => Byte.introduction 0 0 0 0 0 1 0 1
  | 0x06%literal_byte => Byte.introduction 0 0 0 0 0 1 1 0
  | 0x07%literal_byte => Byte.introduction 0 0 0 0 0 1 1 1
  | 0x08%literal_byte => Byte.introduction 0 0 0 0 1 0 0 0
  | 0x09%literal_byte => Byte.introduction 0 0 0 0 1 0 0 1
  | 0x0a%literal_byte => Byte.introduction 0 0 0 0 1 0 1 0
  | 0x0b%literal_byte => Byte.introduction 0 0 0 0 1 0 1 1
  | 0x0c%literal_byte => Byte.introduction 0 0 0 0 1 1 0 0
  | 0x0d%literal_byte => Byte.introduction 0 0 0 0 1 1 0 1
  | 0x0e%literal_byte => Byte.introduction 0 0 0 0 1 1 1 0
  | 0x0f%literal_byte => Byte.introduction 0 0 0 0 1 1 1 1
  | 0x10%literal_byte => Byte.introduction 0 0 0 1 0 0 0 0
  | 0x11%literal_byte => Byte.introduction 0 0 0 1 0 0 0 1
  | 0x12%literal_byte => Byte.introduction 0 0 0 1 0 0 1 0
  | 0x13%literal_byte => Byte.introduction 0 0 0 1 0 0 1 1
  | 0x14%literal_byte => Byte.introduction 0 0 0 1 0 1 0 0
  | 0x15%literal_byte => Byte.introduction 0 0 0 1 0 1 0 1
  | 0x16%literal_byte => Byte.introduction 0 0 0 1 0 1 1 0
  | 0x17%literal_byte => Byte.introduction 0 0 0 1 0 1 1 1
  | 0x18%literal_byte => Byte.introduction 0 0 0 1 1 0 0 0
  | 0x19%literal_byte => Byte.introduction 0 0 0 1 1 0 0 1
  | 0x1a%literal_byte => Byte.introduction 0 0 0 1 1 0 1 0
  | 0x1b%literal_byte => Byte.introduction 0 0 0 1 1 0 1 1
  | 0x1c%literal_byte => Byte.introduction 0 0 0 1 1 1 0 0
  | 0x1d%literal_byte => Byte.introduction 0 0 0 1 1 1 0 1
  | 0x1e%literal_byte => Byte.introduction 0 0 0 1 1 1 1 0
  | 0x1f%literal_byte => Byte.introduction 0 0 0 1 1 1 1 1
  | 0x20%literal_byte => Byte.introduction 0 0 1 0 0 0 0 0
  | 0x21%literal_byte => Byte.introduction 0 0 1 0 0 0 0 1
  | 0x22%literal_byte => Byte.introduction 0 0 1 0 0 0 1 0
  | 0x23%literal_byte => Byte.introduction 0 0 1 0 0 0 1 1
  | 0x24%literal_byte => Byte.introduction 0 0 1 0 0 1 0 0
  | 0x25%literal_byte => Byte.introduction 0 0 1 0 0 1 0 1
  | 0x26%literal_byte => Byte.introduction 0 0 1 0 0 1 1 0
  | 0x27%literal_byte => Byte.introduction 0 0 1 0 0 1 1 1
  | 0x28%literal_byte => Byte.introduction 0 0 1 0 1 0 0 0
  | 0x29%literal_byte => Byte.introduction 0 0 1 0 1 0 0 1
  | 0x2a%literal_byte => Byte.introduction 0 0 1 0 1 0 1 0
  | 0x2b%literal_byte => Byte.introduction 0 0 1 0 1 0 1 1
  | 0x2c%literal_byte => Byte.introduction 0 0 1 0 1 1 0 0
  | 0x2d%literal_byte => Byte.introduction 0 0 1 0 1 1 0 1
  | 0x2e%literal_byte => Byte.introduction 0 0 1 0 1 1 1 0
  | 0x2f%literal_byte => Byte.introduction 0 0 1 0 1 1 1 1
  | 0x30%literal_byte => Byte.introduction 0 0 1 1 0 0 0 0
  | 0x31%literal_byte => Byte.introduction 0 0 1 1 0 0 0 1
  | 0x32%literal_byte => Byte.introduction 0 0 1 1 0 0 1 0
  | 0x33%literal_byte => Byte.introduction 0 0 1 1 0 0 1 1
  | 0x34%literal_byte => Byte.introduction 0 0 1 1 0 1 0 0
  | 0x35%literal_byte => Byte.introduction 0 0 1 1 0 1 0 1
  | 0x36%literal_byte => Byte.introduction 0 0 1 1 0 1 1 0
  | 0x37%literal_byte => Byte.introduction 0 0 1 1 0 1 1 1
  | 0x38%literal_byte => Byte.introduction 0 0 1 1 1 0 0 0
  | 0x39%literal_byte => Byte.introduction 0 0 1 1 1 0 0 1
  | 0x3a%literal_byte => Byte.introduction 0 0 1 1 1 0 1 0
  | 0x3b%literal_byte => Byte.introduction 0 0 1 1 1 0 1 1
  | 0x3c%literal_byte => Byte.introduction 0 0 1 1 1 1 0 0
  | 0x3d%literal_byte => Byte.introduction 0 0 1 1 1 1 0 1
  | 0x3e%literal_byte => Byte.introduction 0 0 1 1 1 1 1 0
  | 0x3f%literal_byte => Byte.introduction 0 0 1 1 1 1 1 1
  | 0x40%literal_byte => Byte.introduction 0 1 0 0 0 0 0 0
  | 0x41%literal_byte => Byte.introduction 0 1 0 0 0 0 0 1
  | 0x42%literal_byte => Byte.introduction 0 1 0 0 0 0 1 0
  | 0x43%literal_byte => Byte.introduction 0 1 0 0 0 0 1 1
  | 0x44%literal_byte => Byte.introduction 0 1 0 0 0 1 0 0
  | 0x45%literal_byte => Byte.introduction 0 1 0 0 0 1 0 1
  | 0x46%literal_byte => Byte.introduction 0 1 0 0 0 1 1 0
  | 0x47%literal_byte => Byte.introduction 0 1 0 0 0 1 1 1
  | 0x48%literal_byte => Byte.introduction 0 1 0 0 1 0 0 0
  | 0x49%literal_byte => Byte.introduction 0 1 0 0 1 0 0 1
  | 0x4a%literal_byte => Byte.introduction 0 1 0 0 1 0 1 0
  | 0x4b%literal_byte => Byte.introduction 0 1 0 0 1 0 1 1
  | 0x4c%literal_byte => Byte.introduction 0 1 0 0 1 1 0 0
  | 0x4d%literal_byte => Byte.introduction 0 1 0 0 1 1 0 1
  | 0x4e%literal_byte => Byte.introduction 0 1 0 0 1 1 1 0
  | 0x4f%literal_byte => Byte.introduction 0 1 0 0 1 1 1 1
  | 0x50%literal_byte => Byte.introduction 0 1 0 1 0 0 0 0
  | 0x51%literal_byte => Byte.introduction 0 1 0 1 0 0 0 1
  | 0x52%literal_byte => Byte.introduction 0 1 0 1 0 0 1 0
  | 0x53%literal_byte => Byte.introduction 0 1 0 1 0 0 1 1
  | 0x54%literal_byte => Byte.introduction 0 1 0 1 0 1 0 0
  | 0x55%literal_byte => Byte.introduction 0 1 0 1 0 1 0 1
  | 0x56%literal_byte => Byte.introduction 0 1 0 1 0 1 1 0
  | 0x57%literal_byte => Byte.introduction 0 1 0 1 0 1 1 1
  | 0x58%literal_byte => Byte.introduction 0 1 0 1 1 0 0 0
  | 0x59%literal_byte => Byte.introduction 0 1 0 1 1 0 0 1
  | 0x5a%literal_byte => Byte.introduction 0 1 0 1 1 0 1 0
  | 0x5b%literal_byte => Byte.introduction 0 1 0 1 1 0 1 1
  | 0x5c%literal_byte => Byte.introduction 0 1 0 1 1 1 0 0
  | 0x5d%literal_byte => Byte.introduction 0 1 0 1 1 1 0 1
  | 0x5e%literal_byte => Byte.introduction 0 1 0 1 1 1 1 0
  | 0x5f%literal_byte => Byte.introduction 0 1 0 1 1 1 1 1
  | 0x60%literal_byte => Byte.introduction 0 1 1 0 0 0 0 0
  | 0x61%literal_byte => Byte.introduction 0 1 1 0 0 0 0 1
  | 0x62%literal_byte => Byte.introduction 0 1 1 0 0 0 1 0
  | 0x63%literal_byte => Byte.introduction 0 1 1 0 0 0 1 1
  | 0x64%literal_byte => Byte.introduction 0 1 1 0 0 1 0 0
  | 0x65%literal_byte => Byte.introduction 0 1 1 0 0 1 0 1
  | 0x66%literal_byte => Byte.introduction 0 1 1 0 0 1 1 0
  | 0x67%literal_byte => Byte.introduction 0 1 1 0 0 1 1 1
  | 0x68%literal_byte => Byte.introduction 0 1 1 0 1 0 0 0
  | 0x69%literal_byte => Byte.introduction 0 1 1 0 1 0 0 1
  | 0x6a%literal_byte => Byte.introduction 0 1 1 0 1 0 1 0
  | 0x6b%literal_byte => Byte.introduction 0 1 1 0 1 0 1 1
  | 0x6c%literal_byte => Byte.introduction 0 1 1 0 1 1 0 0
  | 0x6d%literal_byte => Byte.introduction 0 1 1 0 1 1 0 1
  | 0x6e%literal_byte => Byte.introduction 0 1 1 0 1 1 1 0
  | 0x6f%literal_byte => Byte.introduction 0 1 1 0 1 1 1 1
  | 0x70%literal_byte => Byte.introduction 0 1 1 1 0 0 0 0
  | 0x71%literal_byte => Byte.introduction 0 1 1 1 0 0 0 1
  | 0x72%literal_byte => Byte.introduction 0 1 1 1 0 0 1 0
  | 0x73%literal_byte => Byte.introduction 0 1 1 1 0 0 1 1
  | 0x74%literal_byte => Byte.introduction 0 1 1 1 0 1 0 0
  | 0x75%literal_byte => Byte.introduction 0 1 1 1 0 1 0 1
  | 0x76%literal_byte => Byte.introduction 0 1 1 1 0 1 1 0
  | 0x77%literal_byte => Byte.introduction 0 1 1 1 0 1 1 1
  | 0x78%literal_byte => Byte.introduction 0 1 1 1 1 0 0 0
  | 0x79%literal_byte => Byte.introduction 0 1 1 1 1 0 0 1
  | 0x7a%literal_byte => Byte.introduction 0 1 1 1 1 0 1 0
  | 0x7b%literal_byte => Byte.introduction 0 1 1 1 1 0 1 1
  | 0x7c%literal_byte => Byte.introduction 0 1 1 1 1 1 0 0
  | 0x7d%literal_byte => Byte.introduction 0 1 1 1 1 1 0 1
  | 0x7e%literal_byte => Byte.introduction 0 1 1 1 1 1 1 0
  | 0x7f%literal_byte => Byte.introduction 0 1 1 1 1 1 1 1
  | 0x80%literal_byte => Byte.introduction 1 0 0 0 0 0 0 0
  | 0x81%literal_byte => Byte.introduction 1 0 0 0 0 0 0 1
  | 0x82%literal_byte => Byte.introduction 1 0 0 0 0 0 1 0
  | 0x83%literal_byte => Byte.introduction 1 0 0 0 0 0 1 1
  | 0x84%literal_byte => Byte.introduction 1 0 0 0 0 1 0 0
  | 0x85%literal_byte => Byte.introduction 1 0 0 0 0 1 0 1
  | 0x86%literal_byte => Byte.introduction 1 0 0 0 0 1 1 0
  | 0x87%literal_byte => Byte.introduction 1 0 0 0 0 1 1 1
  | 0x88%literal_byte => Byte.introduction 1 0 0 0 1 0 0 0
  | 0x89%literal_byte => Byte.introduction 1 0 0 0 1 0 0 1
  | 0x8a%literal_byte => Byte.introduction 1 0 0 0 1 0 1 0
  | 0x8b%literal_byte => Byte.introduction 1 0 0 0 1 0 1 1
  | 0x8c%literal_byte => Byte.introduction 1 0 0 0 1 1 0 0
  | 0x8d%literal_byte => Byte.introduction 1 0 0 0 1 1 0 1
  | 0x8e%literal_byte => Byte.introduction 1 0 0 0 1 1 1 0
  | 0x8f%literal_byte => Byte.introduction 1 0 0 0 1 1 1 1
  | 0x90%literal_byte => Byte.introduction 1 0 0 1 0 0 0 0
  | 0x91%literal_byte => Byte.introduction 1 0 0 1 0 0 0 1
  | 0x92%literal_byte => Byte.introduction 1 0 0 1 0 0 1 0
  | 0x93%literal_byte => Byte.introduction 1 0 0 1 0 0 1 1
  | 0x94%literal_byte => Byte.introduction 1 0 0 1 0 1 0 0
  | 0x95%literal_byte => Byte.introduction 1 0 0 1 0 1 0 1
  | 0x96%literal_byte => Byte.introduction 1 0 0 1 0 1 1 0
  | 0x97%literal_byte => Byte.introduction 1 0 0 1 0 1 1 1
  | 0x98%literal_byte => Byte.introduction 1 0 0 1 1 0 0 0
  | 0x99%literal_byte => Byte.introduction 1 0 0 1 1 0 0 1
  | 0x9a%literal_byte => Byte.introduction 1 0 0 1 1 0 1 0
  | 0x9b%literal_byte => Byte.introduction 1 0 0 1 1 0 1 1
  | 0x9c%literal_byte => Byte.introduction 1 0 0 1 1 1 0 0
  | 0x9d%literal_byte => Byte.introduction 1 0 0 1 1 1 0 1
  | 0x9e%literal_byte => Byte.introduction 1 0 0 1 1 1 1 0
  | 0x9f%literal_byte => Byte.introduction 1 0 0 1 1 1 1 1
  | 0xa0%literal_byte => Byte.introduction 1 0 1 0 0 0 0 0
  | 0xa1%literal_byte => Byte.introduction 1 0 1 0 0 0 0 1
  | 0xa2%literal_byte => Byte.introduction 1 0 1 0 0 0 1 0
  | 0xa3%literal_byte => Byte.introduction 1 0 1 0 0 0 1 1
  | 0xa4%literal_byte => Byte.introduction 1 0 1 0 0 1 0 0
  | 0xa5%literal_byte => Byte.introduction 1 0 1 0 0 1 0 1
  | 0xa6%literal_byte => Byte.introduction 1 0 1 0 0 1 1 0
  | 0xa7%literal_byte => Byte.introduction 1 0 1 0 0 1 1 1
  | 0xa8%literal_byte => Byte.introduction 1 0 1 0 1 0 0 0
  | 0xa9%literal_byte => Byte.introduction 1 0 1 0 1 0 0 1
  | 0xaa%literal_byte => Byte.introduction 1 0 1 0 1 0 1 0
  | 0xab%literal_byte => Byte.introduction 1 0 1 0 1 0 1 1
  | 0xac%literal_byte => Byte.introduction 1 0 1 0 1 1 0 0
  | 0xad%literal_byte => Byte.introduction 1 0 1 0 1 1 0 1
  | 0xae%literal_byte => Byte.introduction 1 0 1 0 1 1 1 0
  | 0xaf%literal_byte => Byte.introduction 1 0 1 0 1 1 1 1
  | 0xb0%literal_byte => Byte.introduction 1 0 1 1 0 0 0 0
  | 0xb1%literal_byte => Byte.introduction 1 0 1 1 0 0 0 1
  | 0xb2%literal_byte => Byte.introduction 1 0 1 1 0 0 1 0
  | 0xb3%literal_byte => Byte.introduction 1 0 1 1 0 0 1 1
  | 0xb4%literal_byte => Byte.introduction 1 0 1 1 0 1 0 0
  | 0xb5%literal_byte => Byte.introduction 1 0 1 1 0 1 0 1
  | 0xb6%literal_byte => Byte.introduction 1 0 1 1 0 1 1 0
  | 0xb7%literal_byte => Byte.introduction 1 0 1 1 0 1 1 1
  | 0xb8%literal_byte => Byte.introduction 1 0 1 1 1 0 0 0
  | 0xb9%literal_byte => Byte.introduction 1 0 1 1 1 0 0 1
  | 0xba%literal_byte => Byte.introduction 1 0 1 1 1 0 1 0
  | 0xbb%literal_byte => Byte.introduction 1 0 1 1 1 0 1 1
  | 0xbc%literal_byte => Byte.introduction 1 0 1 1 1 1 0 0
  | 0xbd%literal_byte => Byte.introduction 1 0 1 1 1 1 0 1
  | 0xbe%literal_byte => Byte.introduction 1 0 1 1 1 1 1 0
  | 0xbf%literal_byte => Byte.introduction 1 0 1 1 1 1 1 1
  | 0xc0%literal_byte => Byte.introduction 1 1 0 0 0 0 0 0
  | 0xc1%literal_byte => Byte.introduction 1 1 0 0 0 0 0 1
  | 0xc2%literal_byte => Byte.introduction 1 1 0 0 0 0 1 0
  | 0xc3%literal_byte => Byte.introduction 1 1 0 0 0 0 1 1
  | 0xc4%literal_byte => Byte.introduction 1 1 0 0 0 1 0 0
  | 0xc5%literal_byte => Byte.introduction 1 1 0 0 0 1 0 1
  | 0xc6%literal_byte => Byte.introduction 1 1 0 0 0 1 1 0
  | 0xc7%literal_byte => Byte.introduction 1 1 0 0 0 1 1 1
  | 0xc8%literal_byte => Byte.introduction 1 1 0 0 1 0 0 0
  | 0xc9%literal_byte => Byte.introduction 1 1 0 0 1 0 0 1
  | 0xca%literal_byte => Byte.introduction 1 1 0 0 1 0 1 0
  | 0xcb%literal_byte => Byte.introduction 1 1 0 0 1 0 1 1
  | 0xcc%literal_byte => Byte.introduction 1 1 0 0 1 1 0 0
  | 0xcd%literal_byte => Byte.introduction 1 1 0 0 1 1 0 1
  | 0xce%literal_byte => Byte.introduction 1 1 0 0 1 1 1 0
  | 0xcf%literal_byte => Byte.introduction 1 1 0 0 1 1 1 1
  | 0xd0%literal_byte => Byte.introduction 1 1 0 1 0 0 0 0
  | 0xd1%literal_byte => Byte.introduction 1 1 0 1 0 0 0 1
  | 0xd2%literal_byte => Byte.introduction 1 1 0 1 0 0 1 0
  | 0xd3%literal_byte => Byte.introduction 1 1 0 1 0 0 1 1
  | 0xd4%literal_byte => Byte.introduction 1 1 0 1 0 1 0 0
  | 0xd5%literal_byte => Byte.introduction 1 1 0 1 0 1 0 1
  | 0xd6%literal_byte => Byte.introduction 1 1 0 1 0 1 1 0
  | 0xd7%literal_byte => Byte.introduction 1 1 0 1 0 1 1 1
  | 0xd8%literal_byte => Byte.introduction 1 1 0 1 1 0 0 0
  | 0xd9%literal_byte => Byte.introduction 1 1 0 1 1 0 0 1
  | 0xda%literal_byte => Byte.introduction 1 1 0 1 1 0 1 0
  | 0xdb%literal_byte => Byte.introduction 1 1 0 1 1 0 1 1
  | 0xdc%literal_byte => Byte.introduction 1 1 0 1 1 1 0 0
  | 0xdd%literal_byte => Byte.introduction 1 1 0 1 1 1 0 1
  | 0xde%literal_byte => Byte.introduction 1 1 0 1 1 1 1 0
  | 0xdf%literal_byte => Byte.introduction 1 1 0 1 1 1 1 1
  | 0xe0%literal_byte => Byte.introduction 1 1 1 0 0 0 0 0
  | 0xe1%literal_byte => Byte.introduction 1 1 1 0 0 0 0 1
  | 0xe2%literal_byte => Byte.introduction 1 1 1 0 0 0 1 0
  | 0xe3%literal_byte => Byte.introduction 1 1 1 0 0 0 1 1
  | 0xe4%literal_byte => Byte.introduction 1 1 1 0 0 1 0 0
  | 0xe5%literal_byte => Byte.introduction 1 1 1 0 0 1 0 1
  | 0xe6%literal_byte => Byte.introduction 1 1 1 0 0 1 1 0
  | 0xe7%literal_byte => Byte.introduction 1 1 1 0 0 1 1 1
  | 0xe8%literal_byte => Byte.introduction 1 1 1 0 1 0 0 0
  | 0xe9%literal_byte => Byte.introduction 1 1 1 0 1 0 0 1
  | 0xea%literal_byte => Byte.introduction 1 1 1 0 1 0 1 0
  | 0xeb%literal_byte => Byte.introduction 1 1 1 0 1 0 1 1
  | 0xec%literal_byte => Byte.introduction 1 1 1 0 1 1 0 0
  | 0xed%literal_byte => Byte.introduction 1 1 1 0 1 1 0 1
  | 0xee%literal_byte => Byte.introduction 1 1 1 0 1 1 1 0
  | 0xef%literal_byte => Byte.introduction 1 1 1 0 1 1 1 1
  | 0xf0%literal_byte => Byte.introduction 1 1 1 1 0 0 0 0
  | 0xf1%literal_byte => Byte.introduction 1 1 1 1 0 0 0 1
  | 0xf2%literal_byte => Byte.introduction 1 1 1 1 0 0 1 0
  | 0xf3%literal_byte => Byte.introduction 1 1 1 1 0 0 1 1
  | 0xf4%literal_byte => Byte.introduction 1 1 1 1 0 1 0 0
  | 0xf5%literal_byte => Byte.introduction 1 1 1 1 0 1 0 1
  | 0xf6%literal_byte => Byte.introduction 1 1 1 1 0 1 1 0
  | 0xf7%literal_byte => Byte.introduction 1 1 1 1 0 1 1 1
  | 0xf8%literal_byte => Byte.introduction 1 1 1 1 1 0 0 0
  | 0xf9%literal_byte => Byte.introduction 1 1 1 1 1 0 0 1
  | 0xfa%literal_byte => Byte.introduction 1 1 1 1 1 0 1 0
  | 0xfb%literal_byte => Byte.introduction 1 1 1 1 1 0 1 1
  | 0xfc%literal_byte => Byte.introduction 1 1 1 1 1 1 0 0
  | 0xfd%literal_byte => Byte.introduction 1 1 1 1 1 1 0 1
  | 0xfe%literal_byte => Byte.introduction 1 1 1 1 1 1 1 0
  | 0xff%literal_byte => Byte.introduction 1 1 1 1 1 1 1 1
  end.

End literal. (* Byte.convert.from.literal *)

End from. (* Byte.convert.from *)

End convert. (* Byte.convert *)

Local Open Scope principia_byte_scope.

(* Eight equal fields make equal bytes; each law below is its [Bit]
 * counterpart taken field by field through this.
 *)
(* Byte.congruence *)
Lemma congruence
  : forall {a7 : Bit} {a6 : Bit} {a5 : Bit} {a4 : Bit}
      {a3 : Bit} {a2 : Bit} {a1 : Bit} {a0 : Bit}
      {b7 : Bit} {b6 : Bit} {b5 : Bit} {b4 : Bit}
      {b3 : Bit} {b2 : Bit} {b1 : Bit} {b0 : Bit},
      a7 = b7 -> a6 = b6 -> a5 = b5 -> a4 = b4 ->
      a3 = b3 -> a2 = b2 -> a1 = b1 -> a0 = b0 ->
      Byte.introduction a7 a6 a5 a4 a3 a2 a1 a0
        = Byte.introduction b7 b6 b5 b4 b3 b2 b1 b0.
Proof.
  intros a7 a6 a5 a4 a3 a2 a1 a0 b7 b6 b5 b4 b3 b2 b1 b0.
  intros e7 e6 e5 e4 e3 e2 e1 e0.
  leibniz &e7, &e6, &e5, &e4, &e3, &e2, &e1, &e0 in |- *.
  quod idem est.
Qed.

Module flipping. (* Byte.flipping *)

(* Byte.flipping.involution *)
Theorem involution : forall (x : Byte), ~. ~. x = x.
Proof.
  intros x.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  simpl in |- *.
  ipso
    (congruence
      (Bit.flipping.involution &x7) (Bit.flipping.involution &x6)
      (Bit.flipping.involution &x5) (Bit.flipping.involution &x4)
      (Bit.flipping.involution &x3) (Bit.flipping.involution &x2)
      (Bit.flipping.involution &x1) (Bit.flipping.involution &x0)).
Qed.

End flipping. (* Byte.flipping *)

Module conjunction. (* Byte.conjunction *)

(* Byte.conjunction.associativity *)
Theorem associativity
  : forall (x : Byte) (y : Byte) (z : Byte),
      (x &. y) &. z = x &. (y &. z).
Proof.
  intros x y z.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  match &z with | introduction z7 z6 z5 z4 z3 z2 z1 z0 end.
  simpl in |- *.
  ipso
    (congruence
      (Bit.conjunction.associativity &x7 &y7 &z7)
      (Bit.conjunction.associativity &x6 &y6 &z6)
      (Bit.conjunction.associativity &x5 &y5 &z5)
      (Bit.conjunction.associativity &x4 &y4 &z4)
      (Bit.conjunction.associativity &x3 &y3 &z3)
      (Bit.conjunction.associativity &x2 &y2 &z2)
      (Bit.conjunction.associativity &x1 &y1 &z1)
      (Bit.conjunction.associativity &x0 &y0 &z0)).
Qed.

(* Byte.conjunction.commutativity *)
Theorem commutativity
  : forall (x : Byte) (y : Byte), x &. y = y &. x.
Proof.
  intros x y.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  simpl in |- *.
  ipso
    (congruence
      (Bit.conjunction.commutativity &x7 &y7)
      (Bit.conjunction.commutativity &x6 &y6)
      (Bit.conjunction.commutativity &x5 &y5)
      (Bit.conjunction.commutativity &x4 &y4)
      (Bit.conjunction.commutativity &x3 &y3)
      (Bit.conjunction.commutativity &x2 &y2)
      (Bit.conjunction.commutativity &x1 &y1)
      (Bit.conjunction.commutativity &x0 &y0)).
Qed.

(* Byte.conjunction.identity *)
Theorem identity
  : forall (x : Byte), (~. Zero &. x = x) /\ (x &. ~. Zero = x).
Proof.
  intros x.
  divide et impera.
  - match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
    quod idem est.
  - leibniz (conjunction.commutativity &x (~. Zero)) in |- *.
    match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
    quod idem est.
Qed.

(* Byte.conjunction.idempotence *)
Theorem idempotence : forall (x : Byte), x &. x = x.
Proof.
  intros x.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  simpl in |- *.
  ipso
    (congruence
      (Bit.conjunction.idempotence &x7)
      (Bit.conjunction.idempotence &x6)
      (Bit.conjunction.idempotence &x5)
      (Bit.conjunction.idempotence &x4)
      (Bit.conjunction.idempotence &x3)
      (Bit.conjunction.idempotence &x2)
      (Bit.conjunction.idempotence &x1)
      (Bit.conjunction.idempotence &x0)).
Qed.

Module left. (* Byte.conjunction.left *)

Module distributivity. (* Byte.conjunction.left.distributivity *)

Module over. (* Byte.conjunction.left.distributivity.over *)

(* Byte.conjunction.left.distributivity.over.sejunction *)
Theorem sejunction
  : forall (x : Byte) (y : Byte) (z : Byte),
      x &. (y ^. z) = (x &. y) ^. (x &. z).
Proof.
  intros x y z.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  match &z with | introduction z7 z6 z5 z4 z3 z2 z1 z0 end.
  simpl in |- *.
  ipso
    (congruence
      (Bit.conjunction.left.distributivity.over.sejunction &x7 &y7 &z7)
      (Bit.conjunction.left.distributivity.over.sejunction &x6 &y6 &z6)
      (Bit.conjunction.left.distributivity.over.sejunction &x5 &y5 &z5)
      (Bit.conjunction.left.distributivity.over.sejunction &x4 &y4 &z4)
      (Bit.conjunction.left.distributivity.over.sejunction &x3 &y3 &z3)
      (Bit.conjunction.left.distributivity.over.sejunction &x2 &y2 &z2)
      (Bit.conjunction.left.distributivity.over.sejunction &x1 &y1 &z1)
      (Bit.conjunction.left.distributivity.over.sejunction &x0 &y0 &z0)).
Qed.

End over. (* Byte.conjunction.left.distributivity.over *)

End distributivity. (* Byte.conjunction.left.distributivity *)

End left. (* Byte.conjunction.left *)

Module right. (* Byte.conjunction.right *)

Module distributivity. (* Byte.conjunction.right.distributivity *)

Module over. (* Byte.conjunction.right.distributivity.over *)

(* Byte.conjunction.right.distributivity.over.sejunction *)
Theorem sejunction
  : forall (x : Byte) (y : Byte) (z : Byte),
      (y ^. z) &. x = (y &. x) ^. (z &. x).
Proof.
  intros x y z.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  match &z with | introduction z7 z6 z5 z4 z3 z2 z1 z0 end.
  simpl in |- *.
  ipso
    (congruence
      (Bit.conjunction.right.distributivity.over.sejunction &x7 &y7 &z7)
      (Bit.conjunction.right.distributivity.over.sejunction &x6 &y6 &z6)
      (Bit.conjunction.right.distributivity.over.sejunction &x5 &y5 &z5)
      (Bit.conjunction.right.distributivity.over.sejunction &x4 &y4 &z4)
      (Bit.conjunction.right.distributivity.over.sejunction &x3 &y3 &z3)
      (Bit.conjunction.right.distributivity.over.sejunction &x2 &y2 &z2)
      (Bit.conjunction.right.distributivity.over.sejunction &x1 &y1 &z1)
      (Bit.conjunction.right.distributivity.over.sejunction &x0 &y0 &z0)).
Qed.

End over. (* Byte.conjunction.right.distributivity.over *)

End distributivity. (* Byte.conjunction.right.distributivity *)

End right. (* Byte.conjunction.right *)

Module distributivity. (* Byte.conjunction.distributivity *)

Module over. (* Byte.conjunction.distributivity.over *)

(* Byte.conjunction.distributivity.over.sejunction *)
Theorem sejunction
  : forall (x : Byte) (y : Byte) (z : Byte),
      (x &. (y ^. z) = (x &. y) ^. (x &. z))
    /\ ((y ^. z) &. x = (y &. x) ^. (z &. x)).
Proof.
  intros x y z.
  divide et impera.
  - ipso (conjunction.left.distributivity.over.sejunction  &x &y &z).
  - ipso (conjunction.right.distributivity.over.sejunction &x &y &z).
Qed.

End over. (* Byte.conjunction.distributivity.over *)

End distributivity. (* Byte.conjunction.distributivity *)

End conjunction. (* Byte.conjunction *)

Module disjunction. (* Byte.disjunction *)

(* Byte.disjunction.associativity *)
Theorem associativity
  : forall (x : Byte) (y : Byte) (z : Byte),
      (x |. y) |. z = x |. (y |. z).
Proof.
  intros x y z.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  match &z with | introduction z7 z6 z5 z4 z3 z2 z1 z0 end.
  simpl in |- *.
  ipso
    (congruence
      (Bit.disjunction.associativity &x7 &y7 &z7)
      (Bit.disjunction.associativity &x6 &y6 &z6)
      (Bit.disjunction.associativity &x5 &y5 &z5)
      (Bit.disjunction.associativity &x4 &y4 &z4)
      (Bit.disjunction.associativity &x3 &y3 &z3)
      (Bit.disjunction.associativity &x2 &y2 &z2)
      (Bit.disjunction.associativity &x1 &y1 &z1)
      (Bit.disjunction.associativity &x0 &y0 &z0)).
Qed.

(* Byte.disjunction.commutativity *)
Theorem commutativity
  : forall (x : Byte) (y : Byte), x |. y = y |. x.
Proof.
  intros x y.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  simpl in |- *.
  ipso
    (congruence
      (Bit.disjunction.commutativity &x7 &y7)
      (Bit.disjunction.commutativity &x6 &y6)
      (Bit.disjunction.commutativity &x5 &y5)
      (Bit.disjunction.commutativity &x4 &y4)
      (Bit.disjunction.commutativity &x3 &y3)
      (Bit.disjunction.commutativity &x2 &y2)
      (Bit.disjunction.commutativity &x1 &y1)
      (Bit.disjunction.commutativity &x0 &y0)).
Qed.

(* Byte.disjunction.identity *)
Theorem identity
  : forall (x : Byte), (Zero |. x = x) /\ (x |. Zero = x).
Proof.
  intros x.
  divide et impera.
  - match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
    quod idem est.
  - leibniz (disjunction.commutativity &x Zero) in |- *.
    match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
    quod idem est.
Qed.

(* Byte.disjunction.idempotence *)
Theorem idempotence : forall (x : Byte), x |. x = x.
Proof.
  intros x.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  simpl in |- *.
  ipso
    (congruence
      (Bit.disjunction.idempotence &x7)
      (Bit.disjunction.idempotence &x6)
      (Bit.disjunction.idempotence &x5)
      (Bit.disjunction.idempotence &x4)
      (Bit.disjunction.idempotence &x3)
      (Bit.disjunction.idempotence &x2)
      (Bit.disjunction.idempotence &x1)
      (Bit.disjunction.idempotence &x0)).
Qed.

End disjunction. (* Byte.disjunction *)

Module sejunction. (* Byte.sejunction *)

(* Byte.sejunction.associativity *)
Theorem associativity
  : forall (x : Byte) (y : Byte) (z : Byte),
      (x ^. y) ^. z = x ^. (y ^. z).
Proof.
  intros x y z.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  match &z with | introduction z7 z6 z5 z4 z3 z2 z1 z0 end.
  simpl in |- *.
  ipso
    (congruence
      (Bit.sejunction.associativity &x7 &y7 &z7)
      (Bit.sejunction.associativity &x6 &y6 &z6)
      (Bit.sejunction.associativity &x5 &y5 &z5)
      (Bit.sejunction.associativity &x4 &y4 &z4)
      (Bit.sejunction.associativity &x3 &y3 &z3)
      (Bit.sejunction.associativity &x2 &y2 &z2)
      (Bit.sejunction.associativity &x1 &y1 &z1)
      (Bit.sejunction.associativity &x0 &y0 &z0)).
Qed.

(* Byte.sejunction.commutativity *)
Theorem commutativity
  : forall (x : Byte) (y : Byte), x ^. y = y ^. x.
Proof.
  intros x y.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  simpl in |- *.
  ipso
    (congruence
      (Bit.sejunction.commutativity &x7 &y7)
      (Bit.sejunction.commutativity &x6 &y6)
      (Bit.sejunction.commutativity &x5 &y5)
      (Bit.sejunction.commutativity &x4 &y4)
      (Bit.sejunction.commutativity &x3 &y3)
      (Bit.sejunction.commutativity &x2 &y2)
      (Bit.sejunction.commutativity &x1 &y1)
      (Bit.sejunction.commutativity &x0 &y0)).
Qed.

(* Byte.sejunction.identity *)
Theorem identity
  : forall (x : Byte), (Zero ^. x = x) /\ (x ^. Zero = x).
Proof.
  intros x.
  divide et impera.
  - match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
    quod idem est.
  - leibniz (sejunction.commutativity &x Zero) in |- *.
    match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
    quod idem est.
Qed.

(* Byte.sejunction.irreflexivity *)
Theorem irreflexivity : forall (x : Byte), x ^. x = Zero.
Proof.
  intros x.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  simpl Zero in |- *.
  simpl in |- *.
  ipso
    (congruence
      (Bit.sejunction.irreflexivity &x7) (Bit.sejunction.irreflexivity &x6)
      (Bit.sejunction.irreflexivity &x5) (Bit.sejunction.irreflexivity &x4)
      (Bit.sejunction.irreflexivity &x3) (Bit.sejunction.irreflexivity &x2)
      (Bit.sejunction.irreflexivity &x1) (Bit.sejunction.irreflexivity &x0)).
Qed.

(* Byte.sejunction.inverse *)
Theorem inverse
  : forall (x : Byte), (x ^. x = Zero) /\ (x ^. x = Zero).
Proof.
  intros x.
  divide et impera; ipso (sejunction.irreflexivity &x).
Qed.

End sejunction. (* Byte.sejunction *)

Module rotation. (* Byte.rotation *)

Module left. (* Byte.rotation.left *)

(* Byte.rotation.left.period *)
Theorem period : forall (x : Byte), rotate.left x 1000%nat0_fast = x.
Proof.
  intros x.
  quod idem est.
Qed.

(* Byte.rotation.left.inverse *)
Theorem inverse
  : forall (x : Byte) (k : Nat0.Fast), rotate.right (rotate.left x k) k = x.
Proof.
  lemma placed
    : forall (y : Byte),
        rotate.right.nat.fast (rotate.left.nat.fast y Nat.Fast.Unity) Nat.Fast.Unity = y.
  {
    intros y.
    match &y with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
    quod idem est.
  }
  lemma undone
    : forall (n : Nat.Fast) (y : Byte), rotate.right.nat.fast (rotate.left.nat.fast y n) n = y.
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
  match ((&k %. 1000%nat_fast)%nat0_fast) with | Zero | Positive n end.
  - quod idem est.
  - ipso (&undone &n &x).
Qed.

End left. (* Byte.rotation.left *)

Module right. (* Byte.rotation.right *)

(* Byte.rotation.right.period *)
Theorem period : forall (x : Byte), rotate.right x 1000%nat0_fast = x.
Proof.
  intros x.
  quod idem est.
Qed.

(* Byte.rotation.right.inverse *)
Theorem inverse
  : forall (x : Byte) (k : Nat0.Fast), rotate.left (rotate.right x k) k = x.
Proof.
  lemma placed
    : forall (y : Byte),
        rotate.left.nat.fast (rotate.right.nat.fast y Nat.Fast.Unity) Nat.Fast.Unity = y.
  {
    intros y.
    match &y with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
    quod idem est.
  }
  lemma undone
    : forall (n : Nat.Fast) (y : Byte), rotate.left.nat.fast (rotate.right.nat.fast y n) n = y.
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
  match ((&k %. 1000%nat_fast)%nat0_fast) with | Zero | Positive n end.
  - quod idem est.
  - ipso (&undone &n &x).
Qed.

End right. (* Byte.rotation.right *)

End rotation. (* Byte.rotation *)

Module conversion. (* Byte.conversion *)

Module literal. (* Byte.conversion.literal *)

Module byte. (* Byte.conversion.literal.byte *)

(* Each law is named by what [convert.into.literal.byte] is: [retraction] when
 * it undoes [convert.from.literal.byte], [section] when
 * [convert.from.literal.byte] undoes it.
 *)
(* Byte.conversion.literal.byte.section *)
Theorem section
  : forall (x : Byte), convert.from.literal.byte (convert.into.literal.byte x) = x.
Proof.
  intros x.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &x7 with | | end;
    match &x6 with | | end;
    match &x5 with | | end;
    match &x4 with | | end;
    match &x3 with | | end;
    match &x2 with | | end;
    match &x1 with | | end;
    match &x0 with | | end;
    quod idem est.
Qed.

(* Byte.conversion.literal.byte.retraction *)
Theorem retraction
  : forall (s : Literal.Byte), convert.into.literal.byte (convert.from.literal.byte s) = s.
Proof.
  intros s.
  match &s with
    | | | | | | | | | | | | | | | |
    | | | | | | | | | | | | | | | |
    | | | | | | | | | | | | | | | |
    | | | | | | | | | | | | | | | |
    | | | | | | | | | | | | | | | |
    | | | | | | | | | | | | | | | |
    | | | | | | | | | | | | | | | |
    | | | | | | | | | | | | | | | |
    | | | | | | | | | | | | | | | |
    | | | | | | | | | | | | | | | |
    | | | | | | | | | | | | | | | |
    | | | | | | | | | | | | | | | |
    | | | | | | | | | | | | | | | |
    | | | | | | | | | | | | | | | |
    | | | | | | | | | | | | | | | |
    | | | | | | | | | | | | | | | |
  end;
    quod idem est.
Qed.

Module mapping. (* Byte.conversion.literal.byte.mapping *)

(* [conversion.literal.byte.section] for every byte of a list. *)
(* Byte.conversion.literal.byte.mapping.section *)
Theorem section
  : forall (l : List Byte),
      List.map convert.from.literal.byte (List.map convert.into.literal.byte l) = l.
Proof.
  intros l.
  match &l with | Nil | Cons x (l' by IH) end per List.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz (conversion.literal.byte.section &x), &IH in |- *.
    quod idem est.
Qed.

End mapping. (* Byte.conversion.literal.byte.mapping *)

End byte. (* Byte.conversion.literal.byte *)

End literal. (* Byte.conversion.literal *)

Module nat0. (* Byte.conversion.nat0 *)

Module fast. (* Byte.conversion.nat0.fast *)

(* Byte.conversion.nat0.fast.boundedness *)
Theorem boundedness
  : forall (x : Byte), (convert.into.nat0.fast x < modulus)%nat0_fast.
Proof.
  intro x.
  match
    (Nat0.Fast.comparison.specification (convert.into.nat0.fast &x) modulus)
    with | strict _ end.
  lemma less
    : Nat0.Fast.compare (convert.into.nat0.fast &x) modulus = Comparison.Less.
  {
    match &x with | x7 x6 x5 x4 x3 x2 x1 x0 end.
    match &x7 with | | end; match &x6 with | | end; match &x5 with | | end;
      match &x4 with | | end; match &x3 with | | end; match &x2 with | | end;
      match &x1 with | | end; match &x0 with | | end; quod idem est.
  }
  ipso (modus aequans &strict, &less).
Qed.

(* Byte.conversion.nat0.fast.section *)
Theorem section
  : forall (x : Byte), convert.from.nat0.fast (convert.into.nat0.fast x) = x.
Proof.
  intro x.
  match &x with | x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &x7 with | | end; match &x6 with | | end; match &x5 with | | end;
    match &x4 with | | end; match &x3 with | | end; match &x2 with | | end;
    match &x1 with | | end; match &x0 with | | end; quod idem est.
Qed.

(* Byte.conversion.nat0.fast.appending *)
Theorem appending
  : forall (n : Nat0.Fast) (x : Byte),
      append.nat0.fast n x = (n * modulus + convert.into.nat0.fast x)%nat0_fast.
Proof.
  intros n x.
  leibniz (Nat0.Fast.multiplication.commutativity &n (Nat0.Fast.Positive modulus)) in |- *.
  match &x with | x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &n with | | p end;
    match &x7 with | | end; match &x6 with | | end; match &x5 with | | end;
    match &x4 with | | end; match &x3 with | | end; match &x2 with | | end;
    match &x1 with | | end; match &x0 with | | end; quod idem est.
Qed.

(* A number is its lowest byte written after the rest of it. *)
(* Byte.conversion.nat0.fast.split_recomposition *)
Local Lemma split_recomposition
  : forall (n : Nat0.Fast),
      (append.nat0.fast (pi_2 (split.nat0.fast n)) (pi_1 (split.nat0.fast n)))%prod = n.
Proof.
  intro n.
  match &n with | | p end.
  - quod idem est.
  - match &p with | | p1 | p1 end; try? quod idem est;
      match &p1 with | | p2 | p2 end; try? quod idem est;
      match &p2 with | | p3 | p3 end; try? quod idem est;
      match &p3 with | | p4 | p4 end; try? quod idem est;
      match &p4 with | | p5 | p5 end; try? quod idem est;
      match &p5 with | | p6 | p6 end; try? quod idem est;
      match &p6 with | | p7 | p7 end; try? quod idem est;
      match &p7 with | | p8 | p8 end; quod idem est.
Qed.

(* The rest of a number without its lowest byte is its quotient by 256, and
 * the value of that byte its remainder.
 *)
(* Byte.conversion.nat0.fast.split_division *)
Local Lemma split_division
  : forall (n : Nat0.Fast),
      ((n /. modulus) = pi_2 (split.nat0.fast n))%prod%nat0_fast
      /\ ((n %. modulus) = convert.into.nat0.fast (convert.from.nat0.fast n))%nat0_fast.
Proof.
  intro n.
  lemma witness
    : ((pi_2 (split.nat0.fast &n))%prod * modulus
        + convert.into.nat0.fast (convert.from.nat0.fast &n) = &n
      /\ convert.into.nat0.fast (convert.from.nat0.fast &n) < modulus)%nat0_fast.
  {
    divide et impera.
    - leibniz
        <- (appending (pi_2 (split.nat0.fast &n))%prod (convert.from.nat0.fast &n))
        in |- *.
      ipso (split_recomposition &n).
    - ipso (boundedness (convert.from.nat0.fast &n)).
  }
  match &witness with | sum below end.
  mutatis mutandis in &sum, &below.
  match (Nat0.division.uniqueness _ _ _ _ (conjoin &sum, &below)) with | quotient remainder end.
  divide et impera.
  - mutatis mutandis in |- *.
    ipso &quotient.
  - mutatis mutandis in |- *.
    ipso &remainder.
Qed.

(* Byte.conversion.nat0.fast.reduction *)
Theorem reduction
  : forall (n : Nat0.Fast),
      convert.into.nat0.fast (convert.from.nat0.fast n) = (n %. modulus)%nat0_fast.
Proof.
  intro n.
  match (split_division &n) with | _ remainder end.
  ipso &remainder.
Qed.

(* Byte.conversion.nat0.fast.splitting *)
Theorem splitting
  : forall (n : Nat0.Fast),
      split.nat0.fast n = (convert.from.nat0.fast n, (n /. modulus)%nat0_fast)%prod.
Proof.
  intro n.
  match (split_division &n) with | quotient _ end.
  leibniz &quotient in |- *.
  simpl convert.from.nat0.fast in |- *.
  match (split.nat0.fast &n) with | b r end.
  quod idem est.
Qed.

Module splitting. (* Byte.conversion.nat0.fast.splitting *)

Module inversion. (* Byte.conversion.nat0.fast.splitting.inversion *)

(* Byte.conversion.nat0.fast.splitting.inversion.appending *)
Theorem appending
  : forall (n : Nat0.Fast) (x : Byte), split.nat0.fast (append.nat0.fast n x) = (x, n)%prod.
Proof.
  intros n x.
  match &x with | x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &n with | | p end;
    match &x7 with | | end; match &x6 with | | end; match &x5 with | | end;
    match &x4 with | | end; match &x3 with | | end; match &x2 with | | end;
    match &x1 with | | end; match &x0 with | | end; quod idem est.
Qed.

End inversion. (* Byte.conversion.nat0.fast.splitting.inversion *)

End splitting. (* Byte.conversion.nat0.fast.splitting *)

(* A bit written after a number doubles the number and adds the bit; [10] is
 * two in binary digits.
 *)
(* Byte.conversion.nat0.fast.bit_appending *)
Local Lemma bit_appending
  : forall (b : Bit) (n : Nat0.Fast),
      Nat0.Fast.append.bit (Bit.convert.into.bool b) n
      = (10 * n + Bit.convert.into.nat0.fast b)%nat0_fast.
Proof.
  intros b n.
  match &b with | | end; match &n with | | p end; quod idem est.
Qed.

Module boundedness. (* Byte.conversion.nat0.fast.boundedness *)

(* Byte.conversion.nat0.fast.boundedness.propagation *)
Theorem propagation
  : forall (m : Nat0.Fast) (k : Nat0.Fast) (x : Byte),
      (m < k -> append.nat0.fast m x < k * modulus)%nat0_fast.
Proof.
  intros m k x h.
  lemma step
    : forall (g : Nat0.Fast) (n : Nat0.Fast) (b : Bit),
        (g < n -> Nat0.Fast.append.bit (Bit.convert.into.bool b) g < 10 * n)%nat0_fast.
  {
    intros g n b e.
    leibniz (bit_appending &b &g) in |- *.
    ipso (Bit.conversion.binary.boundedness.propagation &g &n &b &e).
  }
  lemma shape
    : (&k * modulus = 10 * (10 * (10 * (10 * (10 * (10 * (10 * (10 * &k))))))))%nat0_fast.
  {
    leibniz (Nat0.Fast.multiplication.commutativity &k (Nat0.Fast.Positive modulus)) in |- *.
    match &k with | | q end; quod idem est.
  }
  leibniz &shape in |- *.
  match &x with | x7 x6 x5 x4 x3 x2 x1 x0 end.
  ipso
    (&step _ _ &x0 (&step _ _ &x1 (&step _ _ &x2 (&step _ _ &x3
      (&step _ _ &x4 (&step _ _ &x5 (&step _ _ &x6 (&step _ _ &x7 &h)))))))).
Qed.

Module lower. (* Byte.conversion.nat0.fast.boundedness.lower *)

(* A lower bound of a number goes up one byte: if [m] is [k] or more, then
 * [m] with a byte appended is [k * 256] or more.
 *)
(* Byte.conversion.nat0.fast.boundedness.lower.propagation *)
Theorem propagation
  : forall (m : Nat0.Fast) (k : Nat0.Fast) (x : Byte),
      (k <= m -> k * modulus <= append.nat0.fast m x)%nat0_fast.
Proof.
  intros m k x h.
  leibniz (conversion.nat0.fast.appending &m &x) in |- *.
  mutatis mutandis in &h |- *.
  let m' := Nat0.Fast.convert.into.nat0 &m in &h |- *.
  let k' := Nat0.Fast.convert.into.nat0 &k in &h |- *.
  let i := Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &x) in |- *.
  let u := Nat0.Positive (Nat.Fast.convert.into.nat modulus) in |- *.
  let proof scaled := Nat0.multiplication.left.order.monotonicity &u &k' &m' &h.
  leibniz
    (Nat0.multiplication.commutativity &u &k'),
    (Nat0.multiplication.commutativity &u &m')
    in &scaled.
  let proof wide := Nat0.addition.right.order.extensivity &i (&m' * &u)%n0.
  leibniz (Nat0.addition.commutativity &i (&m' * &u)%n0) in &wide.
  ipso (Closure.Reflexive.transitivity _ _ _ &scaled &wide).
Qed.

End lower. (* Byte.conversion.nat0.fast.boundedness.lower *)

End boundedness. (* Byte.conversion.nat0.fast.boundedness *)

Module highest. (* Byte.conversion.nat0.fast.highest *)

(* A byte whose highest bit is clear is below 128, [10000000] in binary
 * digits.
 *)
(* Byte.conversion.nat0.fast.highest.clear *)
Theorem clear
  : forall (x : Byte),
      bit.highest x = Bit.Zero -> (convert.into.nat0.fast x < 10000000)%nat0_fast.
Proof.
  intros x h.
  match
    (Nat0.Fast.comparison.specification (convert.into.nat0.fast &x) 10000000%nat0_fast)
    with | strict _ end.
  lemma less
    : Nat0.Fast.compare (convert.into.nat0.fast &x) 10000000%nat0_fast = Comparison.Less.
  {
    match &x with | x7 x6 x5 x4 x3 x2 x1 x0 end.
    match &x7 with | | end.
    - match &x6 with | | end; match &x5 with | | end; match &x4 with | | end;
        match &x3 with | | end; match &x2 with | | end; match &x1 with | | end;
        match &x0 with | | end; quod idem est.
    - ex &h quodlibet.
  }
  ipso (modus aequans &strict, &less).
Qed.

(* A byte whose highest bit is set is 128 or more. *)
(* Byte.conversion.nat0.fast.highest.set *)
Theorem set
  : forall (x : Byte),
      bit.highest x = Bit.One -> (10000000 <= convert.into.nat0.fast x)%nat0_fast.
Proof.
  intros x h.
  match
    (Nat0.Fast.comparison.specification (convert.into.nat0.fast &x) 10000000%nat0_fast)
    with | strict _ end.
  lemma above : ~ (convert.into.nat0.fast &x < 10000000)%nat0_fast.
  {
    simpl (~ _) in |- *.
    intro l.
    let proof e := modus aequans &strict, &l.
    match &x with | x7 x6 x5 x4 x3 x2 x1 x0 end.
    match &x7 with | | end.
    - ex &h quodlibet.
    - match &x6 with | | end; match &x5 with | | end; match &x4 with | | end;
        match &x3 with | | end; match &x2 with | | end; match &x1 with | | end;
        match &x0 with | | end; ex &e quodlibet.
  }
  ipso
    (modus aequans
      (Closure.Reflexive.negation (convert.into.nat0.fast &x) 10000000%nat0_fast), &above).
Qed.

End highest. (* Byte.conversion.nat0.fast.highest *)

(* A bit written before the highest bit of a byte adds 128 when it is set. *)
(* Byte.conversion.nat0.fast.prepending *)
Theorem prepending
  : forall (c : Bit) (x : Byte),
      (convert.into.nat0.fast (prepend.bit c x)
        = convert.into.nat0.fast (prepend.bit Bit.Zero x)
          + Bit.convert.into.nat0.fast c * 10000000)%nat0_fast.
Proof.
  intros c x.
  match &x with | x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &c with | | end; match &x7 with | | end; match &x6 with | | end;
    match &x5 with | | end; match &x4 with | | end; match &x3 with | | end;
    match &x2 with | | end; match &x1 with | | end; quod idem est.
Qed.

(* A number [c * p + t] with a byte appended is [c * (p * 256)] plus [t] with
 * that byte appended.
 *)
(* Byte.conversion.nat0.fast.appending_decomposition *)
Local Lemma appending_decomposition
  : forall (v : Nat0.Fast) (c : Nat0.Fast) (p : Nat0.Fast) (t : Nat0.Fast) (x : Byte),
      v = (c * p + t)%nat0_fast ->
      append.nat0.fast v x = (c * (p * modulus) + append.nat0.fast t x)%nat0_fast.
Proof.
  intros v c p t x e.
  match
    (Nat0.Fast.multiplication.distributivity.over.addition
      (Nat0.Fast.Positive modulus) (&c * &p)%nat0_fast &t)
    with | _ spread end.
  leibniz
    &e,
    (appending (&c * &p + &t)%nat0_fast &x),
    (appending &t &x),
    &spread,
    (Nat0.Fast.multiplication.associativity &c &p (Nat0.Fast.Positive modulus)),
    (Nat0.Fast.addition.associativity
      (&c * (&p * modulus))%nat0_fast (&t * modulus)%nat0_fast (convert.into.nat0.fast &x))
    in |- *.
  quod idem est.
Qed.

Module appending. (* Byte.conversion.nat0.fast.appending *)

(* Byte.conversion.nat0.fast.appending.injectivity *)
Theorem injectivity
  : forall (a : Nat0.Fast) (b : Nat0.Fast) (y : Byte) (z : Byte),
      append.nat0.fast a y = append.nat0.fast b z -> a = b /\ y = z.
Proof.
  intros a b y z e.
  congru split.nat0.fast, &e |- s.
  leibniz
    (splitting.inversion.appending &a &y),
    (splitting.inversion.appending &b &z)
    in &s.
  divide et impera.
  - ipso (congru Product.second, &s).
  - ipso (congru Product.first, &s).
Qed.

(* Appending a byte keeps a remainder: the remainder by [k] with the byte
 * appended is the remainder by [k * 256] of the number with it appended.
 *)
(* Byte.conversion.nat0.fast.appending.reduction *)
Theorem reduction
  : forall (r : Nat0.Fast) (k : Nat.Fast) (x : Byte),
      (append.nat0.fast (r %. k) x
        = append.nat0.fast r x %. (k * modulus)%nat_fast)%nat0_fast.
Proof.
  intros r k x.
  lemma decomposed : &r = ((&r /. &k) * Nat0.Fast.Positive &k + (&r %. &k))%nat0_fast.
  {
    mutatis mutandis in |- *.
    ipso (Nat0.division.dividend.reconstruction _ _).
  }
  let proof spread :=
    appending_decomposition
      &r (&r /. &k)%nat0_fast (Nat0.Fast.Positive &k) (&r %. &k)%nat0_fast &x &decomposed.
  lemma remainder : (&r %. &k < Nat0.Fast.Positive &k)%nat0_fast.
  {
    mutatis mutandis in |- *.
    ipso (Nat0.division.remainder.boundedness _ _).
  }
  lemma witness
    : ((&r /. &k) * Nat0.Fast.Positive (&k * modulus)%nat_fast
        + append.nat0.fast (&r %. &k) &x = append.nat0.fast &r &x
      /\ append.nat0.fast (&r %. &k) &x
          < Nat0.Fast.Positive (&k * modulus)%nat_fast)%nat0_fast.
  {
    divide et impera.
    - ipso &spread.
    - ipso (boundedness.propagation _ _ &x &remainder).
  }
  match &witness with | sum below end.
  mutatis mutandis in &sum, &below.
  match (Nat0.division.uniqueness _ _ _ _ (conjoin &sum, &below)) with | _ rest end.
  mutatis mutandis in |- *.
  ipso &rest.
Qed.

(* A number with a byte appended, doubled with a bit added: the byte takes
 * the bit after its lowest, and its highest bit is added to the double of
 * the number above.
 *)
(* Byte.conversion.nat0.fast.appending.doubling *)
Theorem doubling
  : forall (n : Nat0.Fast) (x : Byte) (c : Bit),
      Nat0.Fast.append.bit (Bit.convert.into.bool c) (append.nat0.fast n x)
      = append.nat0.fast
          (Nat0.Fast.append.bit (Bit.convert.into.bool (bit.highest x)) n) (append.bit c x).
Proof.
  intros n x c.
  match &x with | x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &n with | | p end; match &c with | | end;
    match &x7 with | | end; match &x6 with | | end; match &x5 with | | end;
    match &x4 with | | end; match &x3 with | | end; match &x2 with | | end;
    match &x1 with | | end; match &x0 with | | end; quod idem est.
Qed.

(* A number with a byte appended, halved: the number above is halved, and
 * its lowest bit is written before the highest bit of the byte.
 *)
(* Byte.conversion.nat0.fast.appending.halving *)
Theorem halving
  : forall (n : Nat0.Fast) (x : Byte),
      Nat0.Fast.halve (append.nat0.fast n x)
      = append.nat0.fast
          (Nat0.Fast.halve n) (prepend.bit (bit.lowest (convert.from.nat0.fast n)) x).
Proof.
  intros n x.
  match &x with | x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &n with | | p end.
  - match &x7 with | | end; match &x6 with | | end; match &x5 with | | end;
      match &x4 with | | end; match &x3 with | | end; match &x2 with | | end;
      match &x1 with | | end; match &x0 with | | end; quod idem est.
  - match &p with | | q | q end;
      match &x7 with | | end; match &x6 with | | end; match &x5 with | | end;
      match &x4 with | | end; match &x3 with | | end; match &x2 with | | end;
      match &x1 with | | end; match &x0 with | | end; quod idem est.
Qed.

(* Appending a byte to [n + c] adds [c * 256] to the number with the byte
 * appended to [n].
 *)
(* Byte.conversion.nat0.fast.appending.additivity *)
Theorem additivity
  : forall (n : Nat0.Fast) (c : Nat0.Fast) (x : Byte),
      (append.nat0.fast (n + c) x = append.nat0.fast n x + c * modulus)%nat0_fast.
Proof.
  intros n c x.
  leibniz
    (conversion.nat0.fast.appending (&n + &c)%nat0_fast &x),
    (conversion.nat0.fast.appending &n &x)
    in |- *.
  mutatis mutandis in |- *.
  let n' := Nat0.Fast.convert.into.nat0 &n in |- *.
  let c' := Nat0.Fast.convert.into.nat0 &c in |- *.
  let i := Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &x) in |- *.
  let u := Nat0.Positive (Nat.Fast.convert.into.nat modulus) in |- *.
  leibniz
    (Nat0.multiplication.right.distributivity.over.addition &u &n' &c'),
    (Nat0.addition.associativity (&n' * &u)%n0 (&c' * &u)%n0 &i),
    (Nat0.addition.commutativity (&c' * &u)%n0 &i),
    <- (Nat0.addition.associativity (&n' * &u)%n0 &i (&c' * &u)%n0)
    in |- *.
  quod idem est.
Qed.

Module additivity. (* Byte.conversion.nat0.fast.appending.additivity *)

(* One byte of a sum: if [t] is [n + c], then [t] with a byte appended is [n]
 * with the byte appended, plus [c * 256].
 *)
(* Byte.conversion.nat0.fast.appending.additivity.propagation *)
Theorem propagation
  : forall (n : Nat0.Fast) (c : Nat0.Fast) (x : Byte) (t : Nat0.Fast),
      t = (n + c)%nat0_fast ->
      (append.nat0.fast t x = append.nat0.fast n x + c * modulus)%nat0_fast.
Proof.
  intros n c x t e.
  leibniz &e in |- *.
  ipso (conversion.nat0.fast.appending.additivity &n &c &x).
Qed.

End additivity. (* Byte.conversion.nat0.fast.appending.additivity *)

End appending. (* Byte.conversion.nat0.fast.appending *)

Module reduction. (* Byte.conversion.nat0.fast.reduction *)

(* Byte.conversion.nat0.fast.reduction.propagation *)
Theorem propagation
  : forall (n : Nat0.Fast) (k : Nat.Fast),
      (append.nat0.fast ((pi_2 (split.nat0.fast n))%prod %. k) (pi_1 (split.nat0.fast n))%prod
        = n %. (k * modulus)%nat_fast)%nat0_fast.
Proof.
  intros n k.
  let proof facto :=
    appending.reduction
      (pi_2 (split.nat0.fast &n))%prod &k (pi_1 (split.nat0.fast &n))%prod.
  leibniz (split_recomposition &n) in &facto.
  ipso &facto.
Qed.

End reduction. (* Byte.conversion.nat0.fast.reduction *)

Module doubling. (* Byte.conversion.nat0.fast.doubling *)

(* One byte of a doubling under a remainder: if [t] is the remainder by [k]
 * of the double of the number above with the byte's highest bit added, then
 * [t] with the byte appended, [c] written after its lowest bit, is the
 * remainder by [k * 256] of the double of the whole with [c] added.
 *)
(* Byte.conversion.nat0.fast.doubling.propagation *)
Theorem propagation
  : forall (n : Nat0.Fast) (x : Byte) (c : Bit) (t : Nat0.Fast) (k : Nat.Fast),
      t = (Nat0.Fast.append.bit (Bit.convert.into.bool (bit.highest x)) n %. k)%nat0_fast ->
      append.nat0.fast t (append.bit c x)
      = (Nat0.Fast.append.bit (Bit.convert.into.bool c) (append.nat0.fast n x)
          %. (k * modulus)%nat_fast)%nat0_fast.
Proof.
  intros n x c t k e.
  leibniz &e, (appending.doubling &n &x &c) in |- *.
  ipso
    (appending.reduction
      (Nat0.Fast.append.bit (Bit.convert.into.bool (bit.highest &x)) &n) &k (append.bit &c &x)).
Qed.

End doubling. (* Byte.conversion.nat0.fast.doubling *)

Module halving. (* Byte.conversion.nat0.fast.halving *)

(* One byte of a halving: if [t] is the half of the number above, whose last
 * byte is [y], then [t] with [x] appended, the lowest bit of [y] written
 * before its highest, is the half of the whole.
 *)
(* Byte.conversion.nat0.fast.halving.propagation *)
Theorem propagation
  : forall (n : Nat0.Fast) (y : Byte) (x : Byte) (t : Nat0.Fast),
      t = Nat0.Fast.halve (append.nat0.fast n y) ->
      append.nat0.fast t (prepend.bit (bit.lowest y) x)
      = Nat0.Fast.halve (append.nat0.fast (append.nat0.fast n y) x).
Proof.
  intros n y x t e.
  lemma last : convert.from.nat0.fast (append.nat0.fast &n &y) = &y.
  {
    simpl convert.from.nat0.fast in |- *.
    leibniz (splitting.inversion.appending &n &y) in |- *.
    quod idem est.
  }
  leibniz &e, (appending.halving (append.nat0.fast &n &y) &x), &last in |- *.
  quod idem est.
Qed.

End halving. (* Byte.conversion.nat0.fast.halving *)

End fast. (* Byte.conversion.nat0.fast *)

End nat0. (* Byte.conversion.nat0 *)

End conversion. (* Byte.conversion *)

Module equality. (* Byte.equality *)

(* Byte.equality.reflection *)
Theorem reflection
  : forall (x : Byte) (y : Byte), equal_to x y = true <-> x = y.
Proof.
  intros x y.
  divide et impera.
  - intro e.
    match &x with | x7 x6 x5 x4 x3 x2 x1 x0 end.
    match &y with | y7 y6 y5 y4 y3 y2 y1 y0 end.
    simpl in &e.
    modus aequans (Bool.conjunction.truth.specification _ _), &e |- s7.
    match &s7 with | e7 r7 end.
    modus aequans (Bool.conjunction.truth.specification _ _), &r7 |- s6.
    match &s6 with | e6 r6 end.
    modus aequans (Bool.conjunction.truth.specification _ _), &r6 |- s5.
    match &s5 with | e5 r5 end.
    modus aequans (Bool.conjunction.truth.specification _ _), &r5 |- s4.
    match &s4 with | e4 r4 end.
    modus aequans (Bool.conjunction.truth.specification _ _), &r4 |- s3.
    match &s3 with | e3 r3 end.
    modus aequans (Bool.conjunction.truth.specification _ _), &r3 |- s2.
    match &s2 with | e2 r2 end.
    modus aequans (Bool.conjunction.truth.specification _ _), &r2 |- s1.
    match &s1 with | e1 e0 end.
    leibniz
      (modus aequans (Bit.equality.reflection &x7 &y7), &e7),
      (modus aequans (Bit.equality.reflection &x6 &y6), &e6),
      (modus aequans (Bit.equality.reflection &x5 &y5), &e5),
      (modus aequans (Bit.equality.reflection &x4 &y4), &e4),
      (modus aequans (Bit.equality.reflection &x3 &y3), &e3),
      (modus aequans (Bit.equality.reflection &x2 &y2), &e2),
      (modus aequans (Bit.equality.reflection &x1 &y1), &e1),
      (modus aequans (Bit.equality.reflection &x0 &y0), &e0)
      in |- *.
    quod idem est.
  - intro e.
    leibniz <- &e in |- *.
    match &x with | x7 x6 x5 x4 x3 x2 x1 x0 end.
    simpl in |- *.
    leibniz
      (modus aequans (Bit.equality.reflection &x7 &x7), (Identity.reflexivity &x7)),
      (modus aequans (Bit.equality.reflection &x6 &x6), (Identity.reflexivity &x6)),
      (modus aequans (Bit.equality.reflection &x5 &x5), (Identity.reflexivity &x5)),
      (modus aequans (Bit.equality.reflection &x4 &x4), (Identity.reflexivity &x4)),
      (modus aequans (Bit.equality.reflection &x3 &x3), (Identity.reflexivity &x3)),
      (modus aequans (Bit.equality.reflection &x2 &x2), (Identity.reflexivity &x2)),
      (modus aequans (Bit.equality.reflection &x1 &x1), (Identity.reflexivity &x1)),
      (modus aequans (Bit.equality.reflection &x0 &x0), (Identity.reflexivity &x0))
      in |- *.
    quod idem est.
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Byte.equality.reflection) :: known ().

End equality. (* Byte.equality *)

Instance Byte_comparable
  : Comparable T :=
  {| Comparable.equal_to := equal_to
   ; Comparable.reflection := equality.reflection |}.

End Byte. (* Byte *)

Abbreviation Byte := Byte.T.

Existing Instance Byte.Byte_comparable.

Export (notations) Byte.

(* A byte is written in hexadecimal under its scope, [0xFF%byte], and a
 * closed one prints the same way, in two digits.
 *)
Number Notation Byte.T Byte.convert.from.numeral Byte.convert.into.numeral
  : principia_byte_scope.

Bind Scope principia_byte_scope with Byte.T.

Instance Byte_and_monoid
  : Monoid Byte.and (Byte.flip Byte.Zero) :=
  {| Monoid.semigroup :=
      {| Semi.Group.associativity := Byte.conjunction.associativity |}
   ; Monoid.identity := Byte.conjunction.identity |}.

Instance Byte_or_monoid
  : Monoid Byte.or Byte.Zero :=
  {| Monoid.semigroup :=
      {| Semi.Group.associativity := Byte.disjunction.associativity |}
   ; Monoid.identity := Byte.disjunction.identity |}.

Instance Byte_xor_monoid
  : Monoid Byte.xor Byte.Zero :=
  {| Monoid.semigroup :=
      {| Semi.Group.associativity := Byte.sejunction.associativity |}
   ; Monoid.identity := Byte.sejunction.identity |}.

Instance Byte_and_commutative
  : Commutative Byte.and :=
  {| Commutative.commutativity := Byte.conjunction.commutativity |}.

Instance Byte_or_commutative
  : Commutative Byte.or :=
  {| Commutative.commutativity := Byte.disjunction.commutativity |}.

Instance Byte_xor_commutative
  : Commutative Byte.xor :=
  {| Commutative.commutativity := Byte.sejunction.commutativity |}.

Instance Byte_and_idempotent
  : Idempotent Byte.and :=
  {| Idempotent.idempotence := Byte.conjunction.idempotence |}.

Instance Byte_or_idempotent
  : Idempotent Byte.or :=
  {| Idempotent.idempotence := Byte.disjunction.idempotence |}.

Instance Byte_xor_group
  : Group Byte.xor Byte.Zero (fun (x : Byte) . x) :=
  {| Group.monoid := Byte_xor_monoid
   ; Group.inverse := Byte.sejunction.inverse |}.

Instance Byte_xor_abelian_group
  : Group.Abelian Byte.xor Byte.Zero (fun (x : Byte) . x) :=
  {| Group.Abelian.group := Byte_xor_group
   ; Group.Abelian.commutative := Byte_xor_commutative |}.

Instance Byte_ring
  : Ring Byte.xor Byte.Zero (fun (x : Byte) . x) Byte.and (Byte.flip Byte.Zero) :=
  {| Ring.abelian_group := Byte_xor_abelian_group
   ; Ring.monoid := Byte_and_monoid
   ; Ring.distributivity := Byte.conjunction.distributivity.over.sejunction |}.
