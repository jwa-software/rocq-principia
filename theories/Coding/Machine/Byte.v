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
From Principia Require Import Types.Number.Nat.Fast.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Number.Nat0.Fast.
From Principia Require Import Types.Typeclass.Add.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Div.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.
From Principia Require Import Types.Typeclass.Implies.
From Principia Require Import Types.Typeclass.Into.
From Principia Require Import Types.Typeclass.Modulo.
From Principia Require Import Types.Typeclass.Mul.
From Principia Require Import Types.Typeclass.Nand.
From Principia Require Import Types.Typeclass.Nimplies.
From Principia Require Import Types.Typeclass.Nor.
From Principia Require Import Types.Typeclass.Not.
From Principia Require Import Types.Typeclass.Or.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Xnor.
From Principia Require Import Types.Typeclass.Xor.

#[local]
Unset Elimination Schemes.

Module Byte. (* Byte *)

(* Eight bits, the most significant first, as a binary number is written. *)
(* Byte.T *)
Inductive T : \Universe :=
  | introduction : Bit -> Bit -> Bit -> Bit -> Bit -> Bit -> Bit -> Bit -> T.

#[export]
Abbreviation Byte := T.

(* Byte.Zero *)
(* [Byte] *)
Definition Zero :=
  Byte.introduction
    0 0 0 0 0 0 0 0.

(* The number of values, 256 (2^8), written in binary digits. *)
(* Byte.modulus *)
(* [\Nat.Fast] *)
Definition modulus := 100000000%nat_fast.

(* Bit by bit, the most significant first. *)
(* Byte.equal_to *)
(* [Byte -> Byte -> \Bool] *)
Definition equal_to := \fun (x : Byte) (y : Byte) .
  match x, y with
  | Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0, Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0 =>
      (Bit.equal_to x7 y7 \and (Bit.equal_to x6 y6 \and (Bit.equal_to x5 y5
        \and (Bit.equal_to x4 y4 \and (Bit.equal_to x3 y3 \and (Bit.equal_to x2 y2
        \and (Bit.equal_to x1 y1 \and Bit.equal_to x0 y0)))))))
  end.

Module hash. (* Byte.hash *)

(* [x] read into a hasher as its eight bits, the most significant first.
 * Every byte gives eight, so those of one byte never begin another's.
 *)
(* Byte.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> Byte -> S -> S] *)
Definition absorb
  := \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} (x : Byte) (s : S) .
  match x with
  | Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0 =>
      Bit.hash.absorb x0 (Bit.hash.absorb x1 (Bit.hash.absorb x2 (Bit.hash.absorb x3
        (Bit.hash.absorb x4 (Bit.hash.absorb x5 (Bit.hash.absorb x6 (Bit.hash.absorb x7 s)))))))
  end.

End hash. (* Byte.hash *)

(* Byte.not *)
(* [Byte -> Byte] *)
Definition not := \fun (x : Byte) .
  match x with
  | Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0 =>
      Byte.introduction
        (\not x7) (\not x6) (\not x5) (\not x4)
        (\not x3) (\not x2) (\not x1) (\not x0)
  end.

#[export]
Instance Byte_not
  : Not Byte Byte :=
  {| Not.not := not |}.

(* Byte.and *)
(* [Byte -> Byte -> Byte] *)
Definition and := \fun (x : Byte) (y : Byte) .
  match x with
  | Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0 =>
      match y with
      | Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0 =>
          Byte.introduction
            (x7 \and y7) (x6 \and y6) (x5 \and y5) (x4 \and y4)
            (x3 \and y3) (x2 \and y2) (x1 \and y1) (x0 \and y0)
      end
  end.

#[export]
Instance Byte_and
  : And Byte Byte Byte :=
  {| And.and := and |}.

(* Byte.or *)
(* [Byte -> Byte -> Byte] *)
Definition or := \fun (x : Byte) (y : Byte) .
  match x with
  | Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0 =>
      match y with
      | Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0 =>
          Byte.introduction
            (x7 \or y7) (x6 \or y6) (x5 \or y5) (x4 \or y4)
            (x3 \or y3) (x2 \or y2) (x1 \or y1) (x0 \or y0)
      end
  end.

#[export]
Instance Byte_or
  : Or Byte Byte Byte :=
  {| Or.or := or |}.

(* Byte.xor *)
(* [Byte -> Byte -> Byte] *)
Definition xor := \fun (x : Byte) (y : Byte) .
  match x with
  | Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0 =>
      match y with
      | Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0 =>
          Byte.introduction
            (x7 \xor y7) (x6 \xor y6) (x5 \xor y5) (x4 \xor y4)
            (x3 \xor y3) (x2 \xor y2) (x1 \xor y1) (x0 \xor y0)
      end
  end.

#[export]
Instance Byte_xor
  : Xor Byte Byte Byte :=
  {| Xor.xor := xor |}.

(* The other gates, bit by bit, by their meaning. *)
(* Byte.nand *)
(* [Byte -> Byte -> Byte] *)
Definition nand := \fun (x : Byte) (y : Byte) . \not (x \and y).

#[export]
Instance Byte_nand
  : Nand Byte Byte Byte :=
  {| Nand.nand := nand |}.

(* Byte.nor *)
(* [Byte -> Byte -> Byte] *)
Definition nor := \fun (x : Byte) (y : Byte) . \not (x \or y).

#[export]
Instance Byte_nor
  : Nor Byte Byte Byte :=
  {| Nor.nor := nor |}.

(* Byte.xnor *)
(* [Byte -> Byte -> Byte] *)
Definition xnor := \fun (x : Byte) (y : Byte) . \not (x \xor y).

#[export]
Instance Byte_xnor
  : Xnor Byte Byte Byte :=
  {| Xnor.xnor := xnor |}.

(* Byte.implies *)
(* [Byte -> Byte -> Byte] *)
Definition implies := \fun (x : Byte) (y : Byte) . (\not x) \or y.

#[export]
Instance Byte_implies
  : Implies Byte Byte Byte :=
  {| Implies.implies := implies |}.

(* Byte.nimplies *)
(* [Byte -> Byte -> Byte] *)
Definition nimplies := \fun (x : Byte) (y : Byte) . x \and (\not y).

#[export]
Instance Byte_nimplies
  : Nimplies Byte Byte Byte :=
  {| Nimplies.nimplies := nimplies |}.

Module bit. (* Byte.bit *)

(* The most significant bit. *)
(* Byte.bit.highest *)
(* [Byte -> Bit] *)
Definition highest := \fun (x : Byte) .
  match x with
  | Byte.introduction x7 _ _ _ _ _ _ _ => x7
  end.

(* The least significant bit. *)
(* Byte.bit.lowest *)
(* [Byte -> Bit] *)
Definition lowest := \fun (x : Byte) .
  match x with
  | Byte.introduction _ _ _ _ _ _ _ x0 => x0
  end.

End bit. (* Byte.bit *)

Module append. (* Byte.append *)

(* [x] with [c] written after its lowest bit, the highest bit dropped. *)
(* Byte.append.bit *)
(* [Bit -> Byte -> Byte] *)
Definition bit := \fun (c : Bit) (x : Byte) .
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
Definition digit := \fun (x : Option Byte) (d3 : Bit) (d2 : Bit) (d1 : Bit) (d0 : Bit) .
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
(* [\Nat0.Fast -> Byte -> \Nat0.Fast] *)
Definition fast := \fun (n : \Nat0.Fast) (x : Byte) .
  match x with
  | Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0 =>
      Nat0.Fast.append.bit (Bit.represent.bool x0)
        (Nat0.Fast.append.bit (Bit.represent.bool x1)
          (Nat0.Fast.append.bit (Bit.represent.bool x2)
            (Nat0.Fast.append.bit (Bit.represent.bool x3)
              (Nat0.Fast.append.bit (Bit.represent.bool x4)
                (Nat0.Fast.append.bit (Bit.represent.bool x5)
                  (Nat0.Fast.append.bit (Bit.represent.bool x6)
                    (Nat0.Fast.append.bit (Bit.represent.bool x7) n)))))))
  end.

End nat0. (* Byte.append.nat0 *)

End append. (* Byte.append *)

Module prepend. (* Byte.prepend *)

(* [x] with [c] written before its highest bit, the lowest bit dropped. *)
(* Byte.prepend.bit *)
(* [Bit -> Byte -> Byte] *)
Definition bit := \fun (c : Bit) (x : Byte) .
  match x with
  | Byte.introduction x7 x6 x5 x4 x3 x2 x1 _ =>
      Byte.introduction c x7 x6 x5 x4 x3 x2 x1
  end.

End prepend. (* Byte.prepend *)

Module split. (* Byte.split *)

Module nat0. (* Byte.split.nat0 *)

(* The lowest eight bits of [n] as a byte, and [n] without them. *)
(* Byte.split.nat0.fast *)
(* [\Nat0.Fast -> Byte \Product \Nat0.Fast] *)
Definition fast := \fun (n : \Nat0.Fast) .
  let lowest := \fun (m : \Nat0.Fast) .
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
  ((Byte.introduction
    (lowest n7) (lowest n6) (lowest n5) (lowest n4) (lowest n3) (lowest n2) (lowest n1) (lowest n))
    \product n8).

End nat0. (* Byte.split.nat0 *)

End split. (* Byte.split *)

Module digit. (* Byte.digit *)

(* The hexadecimal digit of four bits, the most significant first, before
 * the digits [rest].
 *)
(* Byte.digit.hex *)
(* [Bit -> Bit -> Bit -> Bit -> Literal.HEX.Unsigned -> Literal.HEX.Unsigned] *)
Definition hex :=
  \fun (d3 : Bit) (d2 : Bit) (d1 : Bit) (d0 : Bit) (rest : Literal.HEX.Unsigned) .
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

(* The literal byte of [x], written in hexadecimal beside its bits. *)
#[export]
Instance Byte_into_literal_byte
  : Byte \Into Literal.Byte :=
  {| Into.into :=
      \fun (x : Byte) .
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
        end |}.

(* The byte of the literal byte [s]. *)
#[export]
Instance Literal_Byte_into_byte
  : Literal.Byte \Into Byte :=
  {| Into.into :=
      \fun (s : Literal.Byte) .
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
        end |}.

Module represent. (* Byte.represent *)

Module nat0. (* Byte.represent.nat0 *)

(* The value of [x], from 0 to 255. *)
(* Byte.represent.nat0.fast *)
(* [Byte -> \Nat0.Fast] *)
Definition fast := \fun (x : Byte) . append.nat0.fast Nat0.Fast.Zero x.

End nat0. (* Byte.represent.nat0 *)

(* [x] as a literal of two hexadecimal digits. *)
(* Byte.represent.numeral *)
(* [Byte -> Literal.Unsigned] *)
Definition numeral := \fun (x : Byte) .
  match x with
  | Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0 =>
      Literal.Unsigned.HEX
        (digit.hex x7 x6 x5 x4
          (digit.hex x3 x2 x1 x0 Literal.HEX.Unsigned.End))
  end.

End represent. (* Byte.represent *)

Module interpret. (* Byte.interpret *)

Module nat0. (* Byte.interpret.nat0 *)

(* The lowest eight bits of [n]. *)
(* Byte.interpret.nat0.fast *)
(* [\Nat0.Fast -> Byte] *)
Definition fast := \fun (n : \Nat0.Fast) . (\pi_1 (split.nat0.fast n)).

End nat0. (* Byte.interpret.nat0 *)

(* [x] with the hexadecimal digits [h] appended, most significant first. *)
(* Byte.interpret.hex *)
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
(* Byte.interpret.numeral *)
(* [Literal.Unsigned -> Option Byte] *)
Definition numeral := \fun (u : Literal.Unsigned) .
  match u with
  | Literal.Unsigned.DEC _     => None
  | Literal.Unsigned.HEX h => interpret.hex (Some Zero) h
  end.

End interpret. (* Byte.interpret *)

#[local]
Open Scope principia_byte_scope.

Module Law. (* Byte.Law *)

(* Eight equal fields make equal bytes; each law below is its [Bit]
 * counterpart taken field by field through this.
 *)
(* Byte.Law.congruence *)
Lemma congruence
  : \forall {a7 : Bit} {a6 : Bit} {a5 : Bit} {a4 : Bit}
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
  leibniz
    -> &e7,
    -> &e6,
    -> &e5,
    -> &e4,
    -> &e3,
    -> &e2,
    -> &e1,
    -> &e0
    in |- *.
  quod idem est.
Qed.

Module not. (* Byte.Law.not *)

(* Byte.Law.not.involution *)
Theorem involution : \forall (x : Byte), \not \not x = x.
Proof.
  intros x.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  unfold (\not _) in |- *.
  ipso
    (congruence
      (Bit.Law.not.involution &x7) (Bit.Law.not.involution &x6)
      (Bit.Law.not.involution &x5) (Bit.Law.not.involution &x4)
      (Bit.Law.not.involution &x3) (Bit.Law.not.involution &x2)
      (Bit.Law.not.involution &x1) (Bit.Law.not.involution &x0)).
Qed.

End not. (* Byte.Law.not *)

Module and. (* Byte.Law.and *)

(* Byte.Law.and.associativity *)
Theorem associativity
  : \forall (x : Byte) (y : Byte) (z : Byte),
      (x \and y) \and z = x \and (y \and z).
Proof.
  intros x y z.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  match &z with | introduction z7 z6 z5 z4 z3 z2 z1 z0 end.
  unfold (_ \and _) in |- *.
  ipso
    (congruence
      (Bit.Law.and.associativity &x7 &y7 &z7)
      (Bit.Law.and.associativity &x6 &y6 &z6)
      (Bit.Law.and.associativity &x5 &y5 &z5)
      (Bit.Law.and.associativity &x4 &y4 &z4)
      (Bit.Law.and.associativity &x3 &y3 &z3)
      (Bit.Law.and.associativity &x2 &y2 &z2)
      (Bit.Law.and.associativity &x1 &y1 &z1)
      (Bit.Law.and.associativity &x0 &y0 &z0)).
Qed.

(* Byte.Law.and.commutativity *)
Theorem commutativity
  : \forall (x : Byte) (y : Byte), x \and y = y \and x.
Proof.
  intros x y.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  unfold (_ \and _) in |- *.
  ipso
    (congruence
      (Bit.Law.and.commutativity &x7 &y7)
      (Bit.Law.and.commutativity &x6 &y6)
      (Bit.Law.and.commutativity &x5 &y5)
      (Bit.Law.and.commutativity &x4 &y4)
      (Bit.Law.and.commutativity &x3 &y3)
      (Bit.Law.and.commutativity &x2 &y2)
      (Bit.Law.and.commutativity &x1 &y1)
      (Bit.Law.and.commutativity &x0 &y0)).
Qed.

(* Byte.Law.and.identity *)
Theorem identity
  : \forall (x : Byte), ((\not Zero) \and x = x) \Conjunction (x \and (\not Zero) = x).
Proof.
  intros x.
  divide et impera.
  - match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
    quod idem est.
  - leibniz (and.commutativity &x (\not Zero)) in |- *.
    match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
    quod idem est.
Qed.

(* Byte.Law.and.idempotence *)
Theorem idempotence : \forall (x : Byte), x \and x = x.
Proof.
  intros x.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  unfold (_ \and _) in |- *.
  ipso
    (congruence
      (Bit.Law.and.idempotence &x7)
      (Bit.Law.and.idempotence &x6)
      (Bit.Law.and.idempotence &x5)
      (Bit.Law.and.idempotence &x4)
      (Bit.Law.and.idempotence &x3)
      (Bit.Law.and.idempotence &x2)
      (Bit.Law.and.idempotence &x1)
      (Bit.Law.and.idempotence &x0)).
Qed.

Module left. (* Byte.Law.and.left *)

Module distributivity. (* Byte.Law.and.left.distributivity *)

Module over. (* Byte.Law.and.left.distributivity.over *)

(* Byte.Law.and.left.distributivity.over.xor *)
Theorem xor
  : \forall (x : Byte) (y : Byte) (z : Byte),
      x \and (y \xor z) = (x \and y) \xor (x \and z).
Proof.
  intros x y z.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  match &z with | introduction z7 z6 z5 z4 z3 z2 z1 z0 end.
  unfold (_ \xor _) in |- *.
  ipso
    (congruence
      (Bit.Law.and.left.distributivity.over.xor &x7 &y7 &z7)
      (Bit.Law.and.left.distributivity.over.xor &x6 &y6 &z6)
      (Bit.Law.and.left.distributivity.over.xor &x5 &y5 &z5)
      (Bit.Law.and.left.distributivity.over.xor &x4 &y4 &z4)
      (Bit.Law.and.left.distributivity.over.xor &x3 &y3 &z3)
      (Bit.Law.and.left.distributivity.over.xor &x2 &y2 &z2)
      (Bit.Law.and.left.distributivity.over.xor &x1 &y1 &z1)
      (Bit.Law.and.left.distributivity.over.xor &x0 &y0 &z0)).
Qed.

End over. (* Byte.Law.and.left.distributivity.over *)

End distributivity. (* Byte.Law.and.left.distributivity *)

End left. (* Byte.Law.and.left *)

Module right. (* Byte.Law.and.right *)

Module distributivity. (* Byte.Law.and.right.distributivity *)

Module over. (* Byte.Law.and.right.distributivity.over *)

(* Byte.Law.and.right.distributivity.over.xor *)
Theorem xor
  : \forall (x : Byte) (y : Byte) (z : Byte),
      (y \xor z) \and x = (y \and x) \xor (z \and x).
Proof.
  intros x y z.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  match &z with | introduction z7 z6 z5 z4 z3 z2 z1 z0 end.
  unfold (_ \xor _) in |- *.
  ipso
    (congruence
      (Bit.Law.and.right.distributivity.over.xor &x7 &y7 &z7)
      (Bit.Law.and.right.distributivity.over.xor &x6 &y6 &z6)
      (Bit.Law.and.right.distributivity.over.xor &x5 &y5 &z5)
      (Bit.Law.and.right.distributivity.over.xor &x4 &y4 &z4)
      (Bit.Law.and.right.distributivity.over.xor &x3 &y3 &z3)
      (Bit.Law.and.right.distributivity.over.xor &x2 &y2 &z2)
      (Bit.Law.and.right.distributivity.over.xor &x1 &y1 &z1)
      (Bit.Law.and.right.distributivity.over.xor &x0 &y0 &z0)).
Qed.

End over. (* Byte.Law.and.right.distributivity.over *)

End distributivity. (* Byte.Law.and.right.distributivity *)

End right. (* Byte.Law.and.right *)

Module distributivity. (* Byte.Law.and.distributivity *)

Module over. (* Byte.Law.and.distributivity.over *)

(* Byte.Law.and.distributivity.over.xor *)
Theorem xor
  : \forall (x : Byte) (y : Byte) (z : Byte),
      (x \and (y \xor z) = (x \and y) \xor (x \and z))
    \Conjunction ((y \xor z) \and x = (y \and x) \xor (z \and x)).
Proof.
  intros x y z.
  divide et impera.
  - ipso (and.left.distributivity.over.xor  &x &y &z).
  - ipso (and.right.distributivity.over.xor &x &y &z).
Qed.

End over. (* Byte.Law.and.distributivity.over *)

End distributivity. (* Byte.Law.and.distributivity *)

End and. (* Byte.Law.and *)

Module or. (* Byte.Law.or *)

(* Byte.Law.or.associativity *)
Theorem associativity
  : \forall (x : Byte) (y : Byte) (z : Byte),
      (x \or y) \or z = x \or (y \or z).
Proof.
  intros x y z.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  match &z with | introduction z7 z6 z5 z4 z3 z2 z1 z0 end.
  unfold (_ \or _) in |- *.
  ipso
    (congruence
      (Bit.Law.or.associativity &x7 &y7 &z7)
      (Bit.Law.or.associativity &x6 &y6 &z6)
      (Bit.Law.or.associativity &x5 &y5 &z5)
      (Bit.Law.or.associativity &x4 &y4 &z4)
      (Bit.Law.or.associativity &x3 &y3 &z3)
      (Bit.Law.or.associativity &x2 &y2 &z2)
      (Bit.Law.or.associativity &x1 &y1 &z1)
      (Bit.Law.or.associativity &x0 &y0 &z0)).
Qed.

(* Byte.Law.or.commutativity *)
Theorem commutativity
  : \forall (x : Byte) (y : Byte), x \or y = y \or x.
Proof.
  intros x y.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  unfold (_ \or _) in |- *.
  ipso
    (congruence
      (Bit.Law.or.commutativity &x7 &y7)
      (Bit.Law.or.commutativity &x6 &y6)
      (Bit.Law.or.commutativity &x5 &y5)
      (Bit.Law.or.commutativity &x4 &y4)
      (Bit.Law.or.commutativity &x3 &y3)
      (Bit.Law.or.commutativity &x2 &y2)
      (Bit.Law.or.commutativity &x1 &y1)
      (Bit.Law.or.commutativity &x0 &y0)).
Qed.

(* Byte.Law.or.identity *)
Theorem identity
  : \forall (x : Byte), (Zero \or x = x) \Conjunction (x \or Zero = x).
Proof.
  intros x.
  divide et impera.
  - match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
    quod idem est.
  - leibniz (or.commutativity &x Zero) in |- *.
    match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
    quod idem est.
Qed.

(* Byte.Law.or.idempotence *)
Theorem idempotence : \forall (x : Byte), x \or x = x.
Proof.
  intros x.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  unfold (_ \or _) in |- *.
  ipso
    (congruence
      (Bit.Law.or.idempotence &x7)
      (Bit.Law.or.idempotence &x6)
      (Bit.Law.or.idempotence &x5)
      (Bit.Law.or.idempotence &x4)
      (Bit.Law.or.idempotence &x3)
      (Bit.Law.or.idempotence &x2)
      (Bit.Law.or.idempotence &x1)
      (Bit.Law.or.idempotence &x0)).
Qed.

End or. (* Byte.Law.or *)

Module xor. (* Byte.Law.xor *)

(* Byte.Law.xor.associativity *)
Theorem associativity
  : \forall (x : Byte) (y : Byte) (z : Byte),
      (x \xor y) \xor z = x \xor (y \xor z).
Proof.
  intros x y z.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  match &z with | introduction z7 z6 z5 z4 z3 z2 z1 z0 end.
  unfold (_ \xor _) in |- *.
  ipso
    (congruence
      (Bit.Law.xor.associativity &x7 &y7 &z7)
      (Bit.Law.xor.associativity &x6 &y6 &z6)
      (Bit.Law.xor.associativity &x5 &y5 &z5)
      (Bit.Law.xor.associativity &x4 &y4 &z4)
      (Bit.Law.xor.associativity &x3 &y3 &z3)
      (Bit.Law.xor.associativity &x2 &y2 &z2)
      (Bit.Law.xor.associativity &x1 &y1 &z1)
      (Bit.Law.xor.associativity &x0 &y0 &z0)).
Qed.

(* Byte.Law.xor.commutativity *)
Theorem commutativity
  : \forall (x : Byte) (y : Byte), x \xor y = y \xor x.
Proof.
  intros x y.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  unfold (_ \xor _) in |- *.
  ipso
    (congruence
      (Bit.Law.xor.commutativity &x7 &y7)
      (Bit.Law.xor.commutativity &x6 &y6)
      (Bit.Law.xor.commutativity &x5 &y5)
      (Bit.Law.xor.commutativity &x4 &y4)
      (Bit.Law.xor.commutativity &x3 &y3)
      (Bit.Law.xor.commutativity &x2 &y2)
      (Bit.Law.xor.commutativity &x1 &y1)
      (Bit.Law.xor.commutativity &x0 &y0)).
Qed.

(* Byte.Law.xor.identity *)
Theorem identity
  : \forall (x : Byte), (Zero \xor x = x) \Conjunction (x \xor Zero = x).
Proof.
  intros x.
  divide et impera.
  - match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
    quod idem est.
  - leibniz (xor.commutativity &x Zero) in |- *.
    match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
    quod idem est.
Qed.

(* Byte.Law.xor.irreflexivity *)
Theorem irreflexivity : \forall (x : Byte), x \xor x = Zero.
Proof.
  intros x.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  unfold Zero in |- *.
  unfold (_ \xor _) in |- *.
  ipso
    (congruence
      (Bit.Law.xor.irreflexivity &x7) (Bit.Law.xor.irreflexivity &x6)
      (Bit.Law.xor.irreflexivity &x5) (Bit.Law.xor.irreflexivity &x4)
      (Bit.Law.xor.irreflexivity &x3) (Bit.Law.xor.irreflexivity &x2)
      (Bit.Law.xor.irreflexivity &x1) (Bit.Law.xor.irreflexivity &x0)).
Qed.

(* Byte.Law.xor.inverse *)
Theorem inverse
  : \forall (x : Byte), (x \xor x = Zero) \Conjunction (x \xor x = Zero).
Proof.
  intros x.
  divide et impera; ipso (xor.irreflexivity &x).
Qed.

End xor. (* Byte.Law.xor *)

Module nand. (* Byte.Law.nand *)

(* Byte.Law.nand.specification *)
Theorem specification : \forall (x : Byte) (y : Byte), x \nand y = \not (x \and y).
Proof.
  intros x y.
  ipso (Identity.reflexivity (nand &x &y)).
Qed.

End nand. (* Byte.Law.nand *)

Module nor. (* Byte.Law.nor *)

(* Byte.Law.nor.specification *)
Theorem specification : \forall (x : Byte) (y : Byte), x \nor y = \not (x \or y).
Proof.
  intros x y.
  ipso (Identity.reflexivity (nor &x &y)).
Qed.

End nor. (* Byte.Law.nor *)

Module xnor. (* Byte.Law.xnor *)

(* Byte.Law.xnor.specification *)
Theorem specification : \forall (x : Byte) (y : Byte), x \xnor y = \not (x \xor y).
Proof.
  intros x y.
  ipso (Identity.reflexivity (xnor &x &y)).
Qed.

End xnor. (* Byte.Law.xnor *)

Module implies. (* Byte.Law.implies *)

(* Byte.Law.implies.specification *)
Theorem specification : \forall (x : Byte) (y : Byte), x \implies y = (\not x) \or y.
Proof.
  intros x y.
  ipso (Identity.reflexivity (implies &x &y)).
Qed.

End implies. (* Byte.Law.implies *)

Module nimplies. (* Byte.Law.nimplies *)

(* Byte.Law.nimplies.specification *)
Theorem specification : \forall (x : Byte) (y : Byte), x \nimplies y = x \and (\not y).
Proof.
  intros x y.
  ipso (Identity.reflexivity (nimplies &x &y)).
Qed.

End nimplies. (* Byte.Law.nimplies *)

Module representation1. (* Byte.Law.representation *)

Module nat0. (* Byte.Law.representation.nat0 *)

Module fast. (* Byte.Law.representation.nat0.fast *)

(* Byte.Law.representation.nat0.fast.boundedness *)
Theorem boundedness
  : \forall (x : Byte), (represent.nat0.fast x < (modulus \into \Nat0.Fast))%nat0_fast.
Proof.
  intro x.
  let proof strict := Ordered.reflection (represent.nat0.fast &x) (modulus \into \Nat0.Fast).
  lemma less
    : ((represent.nat0.fast &x) \precedes (modulus \into \Nat0.Fast)) = true.
  {
    match &x with | x7 x6 x5 x4 x3 x2 x1 x0 end.
    match &x7 with | | end; match &x6 with | | end; match &x5 with | | end;
      match &x4 with | | end; match &x3 with | | end; match &x2 with | | end;
      match &x1 with | | end; match &x0 with | | end; quod idem est.
  }
  ipso (modus aequans &strict, &less).
Qed.

(* Byte.Law.representation.nat0.fast.appending *)
Theorem appending
  : \forall (n : \Nat0.Fast) (x : Byte),
      append.nat0.fast n x = (n \mul (modulus \into \Nat0.Fast) \add represent.nat0.fast x).
Proof.
  intros n x.
  leibniz (Nat0.Fast.Law.multiplication.commutativity &n (modulus \into \Nat0.Fast)) in |- *.
  match &x with | x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &n with | | p end;
    match &x7 with | | end; match &x6 with | | end; match &x5 with | | end;
    match &x4 with | | end; match &x3 with | | end; match &x2 with | | end;
    match &x1 with | | end; match &x0 with | | end; quod idem est.
Qed.

Module highest. (* Byte.Law.representation.nat0.fast.highest *)

(* A byte whose highest bit is clear is below 128, [10000000] in binary
 * digits.
 *)
(* Byte.Law.representation.nat0.fast.highest.clear *)
Theorem clear
  : \forall (x : Byte),
      bit.highest x = Bit.Zero -> (represent.nat0.fast x < 10000000)%nat0_fast.
Proof.
  intros x h.
  let proof strict := Ordered.reflection (represent.nat0.fast &x) 10000000%nat0_fast.
  lemma less
    : ((represent.nat0.fast &x) \precedes 10000000%nat0_fast) = true.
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
(* Byte.Law.representation.nat0.fast.highest.set *)
Theorem set
  : \forall (x : Byte),
      bit.highest x = Bit.One -> (10000000 <= represent.nat0.fast x)%nat0_fast.
Proof.
  intros x h.
  let proof strict := Ordered.reflection (represent.nat0.fast &x) 10000000%nat0_fast.
  lemma above : \neg (represent.nat0.fast &x < 10000000)%nat0_fast.
  {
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
      (Closure.Reflexive.Law.negation (represent.nat0.fast &x) 10000000%nat0_fast), &above).
Qed.

End highest. (* Byte.Law.representation.nat0.fast.highest *)

(* A bit written before the highest bit of a byte adds 128 when it is set. *)
(* Byte.Law.representation.nat0.fast.prepending *)
Theorem prepending
  : \forall (c : Bit) (x : Byte),
      (represent.nat0.fast (prepend.bit c x)
        = represent.nat0.fast (prepend.bit Bit.Zero x)
          \add (c \into \Nat0.Fast) \mul 10000000)%nat0_fast.
Proof.
  intros c x.
  match &x with | x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &c with | | end; match &x7 with | | end; match &x6 with | | end;
    match &x5 with | | end; match &x4 with | | end; match &x3 with | | end;
    match &x2 with | | end; match &x1 with | | end; quod idem est.
Qed.

Module appending. (* Byte.Law.representation.nat0.fast.appending *)

(* A number with a byte appended, doubled with a bit added: the byte takes
 * the bit after its lowest, and its highest bit is added to the double of
 * the number above.
 *)
(* Byte.Law.representation.nat0.fast.appending.doubling *)
Theorem doubling
  : \forall (n : \Nat0.Fast) (x : Byte) (c : Bit),
      Nat0.Fast.append.bit (Bit.represent.bool c) (append.nat0.fast n x)
      = append.nat0.fast
          (Nat0.Fast.append.bit (Bit.represent.bool (bit.highest x)) n) (append.bit c x).
Proof.
  intros n x c.
  match &x with | x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &n with | | p end; match &c with | | end;
    match &x7 with | | end; match &x6 with | | end; match &x5 with | | end;
    match &x4 with | | end; match &x3 with | | end; match &x2 with | | end;
    match &x1 with | | end; match &x0 with | | end; quod idem est.
Qed.

End appending. (* Byte.Law.representation.nat0.fast.appending *)

End fast. (* Byte.Law.representation.nat0.fast *)

End nat0. (* Byte.Law.representation.nat0 *)

End representation1. (* Byte.Law.representation *)

Module interpretation1. (* Byte.Law.interpretation *)

Module nat0. (* Byte.Law.interpretation.nat0 *)

Module fast. (* Byte.Law.interpretation.nat0.fast *)

(* Byte.Law.interpretation.nat0.fast.section *)
Theorem section
  : \forall (x : Byte), interpret.nat0.fast (represent.nat0.fast x) = x.
Proof.
  intro x.
  match &x with | x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &x7 with | | end; match &x6 with | | end; match &x5 with | | end;
    match &x4 with | | end; match &x3 with | | end; match &x2 with | | end;
    match &x1 with | | end; match &x0 with | | end; quod idem est.
Qed.

Module appending. (* Byte.Law.interpretation.nat0.fast.appending *)

(* A number with a byte appended, halved: the number above is halved, and
 * its lowest bit is written before the highest bit of the byte.
 *)
(* Byte.Law.interpretation.nat0.fast.appending.halving *)
Theorem halving
  : \forall (n : \Nat0.Fast) (x : Byte),
      Nat0.Fast.halve (append.nat0.fast n x)
      = append.nat0.fast
          (Nat0.Fast.halve n) (prepend.bit (bit.lowest (interpret.nat0.fast n)) x).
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

End appending. (* Byte.Law.interpretation.nat0.fast.appending *)

End fast. (* Byte.Law.interpretation.nat0.fast *)

End nat0. (* Byte.Law.interpretation.nat0 *)

End interpretation1. (* Byte.Law.interpretation *)

Module conversion1. (* Byte.Law.conversion *)

Module literal. (* Byte.Law.conversion.literal *)

Module byte. (* Byte.Law.conversion.literal.byte *)

(* Each law is named by what the conversion of a byte into a literal byte is:
 * [retraction] when it undoes the conversion back, [section] when that
 * conversion undoes it.
 *)
(* Byte.Law.conversion.literal.byte.section *)
Theorem section
  : \forall (x : Byte), x \into Literal.Byte \into Byte = x.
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

(* Byte.Law.conversion.literal.byte.retraction *)
Theorem retraction
  : \forall (s : Literal.Byte), s \into Byte \into Literal.Byte = s.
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

Module mapping. (* Byte.Law.conversion.literal.byte.mapping *)

(* [conversion1.literal.byte.section] for every byte of a list. *)
(* Byte.Law.conversion.literal.byte.mapping.section *)
Theorem section
  : \forall (l : \List[Byte]),
      (\into Byte) \map ((\into Literal.Byte) \map l) = l.
Proof.
  intros l.
  let proof c
    := List.Law.mapping.composition (\into Literal.Byte) (\into Byte) &l.
  let proof e
    := List.Law.mapping.extensionality
        (\fun (b : Byte) . b \into Literal.Byte \into Byte)
        (\fun (b : Byte) . b) &l conversion1.literal.byte.section.
  ipso (trans &c, (trans &e, (List.Law.mapping.identity &l))).
Qed.

End mapping. (* Byte.Law.conversion.literal.byte.mapping *)

End byte. (* Byte.Law.conversion.literal.byte *)

End literal. (* Byte.Law.conversion.literal *)

Module nat0. (* Byte.Law.conversion.nat0 *)

Module fast. (* Byte.Law.conversion.nat0.fast *)

(* A number is its lowest byte written after the rest of it. *)
(* Byte.Law.conversion.nat0.fast.split_recomposition *)
#[local]
Lemma split_recomposition
  : \forall (n : \Nat0.Fast),
      (append.nat0.fast (\pi_2 (split.nat0.fast n)) (\pi_1 (split.nat0.fast n))) = n.
Proof.
  intro n.
  match &n with | | p end.
  - quod idem est.
  - match &p with | | p1 | p1 end; try? [quod idem est];
      match &p1 with | | p2 | p2 end; try? [quod idem est];
      match &p2 with | | p3 | p3 end; try? [quod idem est];
      match &p3 with | | p4 | p4 end; try? [quod idem est];
      match &p4 with | | p5 | p5 end; try? [quod idem est];
      match &p5 with | | p6 | p6 end; try? [quod idem est];
      match &p6 with | | p7 | p7 end; try? [quod idem est];
      match &p7 with | | p8 | p8 end; quod idem est.
Qed.

End fast. (* Byte.Law.conversion.nat0.fast *)

End nat0. (* Byte.Law.conversion.nat0 *)

End conversion1. (* Byte.Law.conversion *)

Module representation2. (* Byte.Law.representation *)

Module nat0. (* Byte.Law.representation.nat0 *)

Module fast. (* Byte.Law.representation.nat0.fast *)

(* The rest of a number without its lowest byte is its quotient by 256, and
 * the value of that byte its remainder.
 *)
(* Byte.Law.representation.nat0.fast.split_division *)
#[local]
Lemma split_division
  : \forall (n : \Nat0.Fast),
      ((n \div modulus) = \pi_2 (split.nat0.fast n))
      \Conjunction ((n \modulo modulus) = represent.nat0.fast (interpret.nat0.fast n)).
Proof.
  intro n.
  lemma witness
    : ((\pi_2 (split.nat0.fast &n)) \mul (modulus \into \Nat0.Fast)
        \add represent.nat0.fast (interpret.nat0.fast &n) = &n
      \Conjunction represent.nat0.fast (interpret.nat0.fast &n)
                    < (modulus \into \Nat0.Fast))%nat0_fast.
  {
    divide et impera.
    - leibniz (symm (representation1.nat0.fast.appending (\pi_2 (split.nat0.fast &n)) (interpret.nat0.fast &n))) in |- *.
      ipso (conversion1.nat0.fast.split_recomposition &n).
    - ipso (representation1.nat0.fast.boundedness (interpret.nat0.fast &n)).
  }
  match &witness with | sum below end.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in &sum, &below.
  match (Nat0.Law.division.uniqueness _ _ _ _ (&sum \conj &below)) with | quotient remainder end.
  divide et impera.
  - mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    ipso &quotient.
  - mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    ipso &remainder.
Qed.

(* Byte.Law.representation.nat0.fast.reduction *)
Theorem reduction
  : \forall (n : \Nat0.Fast),
      represent.nat0.fast (interpret.nat0.fast n) = (n \modulo modulus).
Proof.
  intro n.
  match (representation2.nat0.fast.split_division &n) with | _ remainder end.
  ipso &remainder.
Qed.

End fast. (* Byte.Law.representation.nat0.fast *)

End nat0. (* Byte.Law.representation.nat0 *)

End representation2. (* Byte.Law.representation *)

Module interpretation2. (* Byte.Law.interpretation *)

Module nat0. (* Byte.Law.interpretation.nat0 *)

Module fast. (* Byte.Law.interpretation.nat0.fast *)

(* Byte.Law.interpretation.nat0.fast.splitting *)
Theorem splitting
  : \forall (n : \Nat0.Fast),
      split.nat0.fast n = ((interpret.nat0.fast n) \product (n \div modulus)).
Proof.
  intro n.
  match (representation2.nat0.fast.split_division &n) with | quotient _ end.
  leibniz &quotient in |- *.
  unfold interpret.nat0.fast in |- *.
  match (split.nat0.fast &n) with | b r end.
  quod idem est.
Qed.

End fast. (* Byte.Law.interpretation.nat0.fast *)

End nat0. (* Byte.Law.interpretation.nat0 *)

End interpretation2. (* Byte.Law.interpretation *)

Module conversion2. (* Byte.Law.conversion *)

Module nat0. (* Byte.Law.conversion.nat0 *)

Module fast. (* Byte.Law.conversion.nat0.fast *)

Module splitting. (* Byte.Law.interpretation.nat0.fast.splitting *)

Module inversion. (* Byte.Law.conversion.nat0.fast.splitting.inversion *)

(* Byte.Law.conversion.nat0.fast.splitting.inversion.appending *)
Theorem appending
  : \forall (n : \Nat0.Fast) (x : Byte), split.nat0.fast (append.nat0.fast n x) = (x \product n).
Proof.
  intros n x.
  match &x with | x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &n with | | p end;
    match &x7 with | | end; match &x6 with | | end; match &x5 with | | end;
    match &x4 with | | end; match &x3 with | | end; match &x2 with | | end;
    match &x1 with | | end; match &x0 with | | end; quod idem est.
Qed.

End inversion. (* Byte.Law.conversion.nat0.fast.splitting.inversion *)

End splitting. (* Byte.Law.interpretation.nat0.fast.splitting *)

(* A bit written after a number doubles the number and adds the bit; [10] is
 * two in binary digits.
 *)
(* Byte.Law.conversion.nat0.fast.bit_appending *)
#[local]
Lemma bit_appending
  : \forall (b : Bit) (n : \Nat0.Fast),
      Nat0.Fast.append.bit (Bit.represent.bool b) n
      = (10 \mul n \add (b \into \Nat0.Fast))%nat0_fast.
Proof.
  intros b n.
  match &b with | | end; match &n with | | p end; quod idem est.
Qed.

Module boundedness. (* Byte.Law.representation.nat0.fast.boundedness *)

(* Byte.Law.conversion.nat0.fast.boundedness.propagation *)
Theorem propagation
  : \forall (m : \Nat0.Fast) (k : \Nat0.Fast) (x : Byte),
      (m < k -> append.nat0.fast m x < k \mul (modulus \into \Nat0.Fast))%nat0_fast.
Proof.
  intros m k x h.
  lemma step
    : \forall (g : \Nat0.Fast) (n : \Nat0.Fast) (b : Bit),
        (g < n -> Nat0.Fast.append.bit (Bit.represent.bool b) g < 10 \mul n)%nat0_fast.
  {
    intros g n b e.
    leibniz (bit_appending &b &g) in |- *.
    ipso (Bit.Law.conversion.binary.boundedness.propagation &g &n &b &e).
  }
  lemma shape
    : (&k \mul (modulus \into \Nat0.Fast)
      = 10 \mul (10 \mul (10 \mul (10 \mul (10 \mul (10 \mul (10 \mul (10 \mul &k))))))))%nat0_fast.
  {
    leibniz (Nat0.Fast.Law.multiplication.commutativity &k (modulus \into \Nat0.Fast)) in |- *.
    match &k with | | q end; quod idem est.
  }
  leibniz &shape in |- *.
  match &x with | x7 x6 x5 x4 x3 x2 x1 x0 end.
  ipso
    (&step _ _ &x0 (&step _ _ &x1 (&step _ _ &x2 (&step _ _ &x3
      (&step _ _ &x4 (&step _ _ &x5 (&step _ _ &x6 (&step _ _ &x7 &h)))))))).
Qed.

Module lower. (* Byte.Law.conversion.nat0.fast.boundedness.lower *)

(* A lower bound of a number goes up one byte: if [m] is [k] or more, then
 * [m] with a byte appended is [k \mul 256] or more.
 *)
(* Byte.Law.conversion.nat0.fast.boundedness.lower.propagation *)
Theorem propagation
  : \forall (m : \Nat0.Fast) (k : \Nat0.Fast) (x : Byte),
      (k <= m -> k \mul (modulus \into \Nat0.Fast) <= append.nat0.fast m x)%nat0_fast.
Proof.
  intros m k x h.
  leibniz (representation1.nat0.fast.appending &m &x) in |- *.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in &h |- *.
  let m' := &m \into \Nat0 in &h |- *.
  let k' := &k \into \Nat0 in &h |- *.
  let i := (represent.nat0.fast &x) \into \Nat0 in |- *.
  let u := modulus \into \Nat0.Fast \into \Nat0 in |- *.
  let proof scaled := Nat0.Law.multiplication.left.order.monotonicity &u &k' &m' &h.
  leibniz
    -> (Nat0.Law.multiplication.commutativity &u &k'),
    -> (Nat0.Law.multiplication.commutativity &u &m')
    in &scaled.
  let proof wide := Nat0.Law.addition.right.order.extensivity &i (&m' \mul &u).
  leibniz (Nat0.Law.addition.commutativity &i (&m' \mul &u)) in &wide.
  ipso (Closure.Reflexive.Law.transitivity _ _ _ &scaled &wide).
Qed.

End lower. (* Byte.Law.conversion.nat0.fast.boundedness.lower *)

End boundedness. (* Byte.Law.representation.nat0.fast.boundedness *)

(* A number [c \mul p \add t] with a byte appended is [c \mul (p \mul 256)] plus [t] with
 * that byte appended.
 *)
(* Byte.Law.conversion.nat0.fast.appending_decomposition *)
#[local]
Lemma appending_decomposition
  : \forall (v : \Nat0.Fast) (c : \Nat0.Fast) (p : \Nat0.Fast) (t : \Nat0.Fast) (x : Byte),
      v = (c \mul p \add t) ->
      append.nat0.fast v x = (c \mul (p \mul (modulus \into \Nat0.Fast)) \add append.nat0.fast t x).
Proof.
  intros v c p t x e.
  match
    (Nat0.Fast.Law.multiplication.distributivity.over.addition
      (modulus \into \Nat0.Fast) (&c \mul &p) &t)
    with | _ spread end.
  leibniz
    -> &e,
    -> (representation1.nat0.fast.appending (&c \mul &p \add &t) &x),
    -> (representation1.nat0.fast.appending &t &x),
    -> &spread,
    -> (Nat0.Fast.Law.multiplication.associativity &c &p (modulus \into \Nat0.Fast)),
    -> (Nat0.Fast.Law.addition.associativity
      (&c \mul (&p \mul (modulus \into \Nat0.Fast))) (&t \mul (modulus \into \Nat0.Fast))
        (represent.nat0.fast &x))
    in |- *.
  quod idem est.
Qed.

Module appending. (* Byte.Law.representation.nat0.fast.appending *)

(* Byte.Law.conversion.nat0.fast.appending.injectivity *)
Theorem injectivity
  : \forall (a : \Nat0.Fast) (b : \Nat0.Fast) (y : Byte) (z : Byte),
      append.nat0.fast a y = append.nat0.fast b z -> a = b \Conjunction y = z.
Proof.
  intros a b y z e.
  congru split.nat0.fast, &e |- s.
  leibniz
    -> (splitting.inversion.appending &a &y),
    -> (splitting.inversion.appending &b &z)
    in &s.
  divide et impera.
  - ipso (congru \pi_2, &s).
  - ipso (congru \pi_1, &s).
Qed.

(* Appending a byte keeps a remainder: the remainder by [k] with the byte
 * appended is the remainder by [k \mul 256] of the number with it appended.
 *)
(* Byte.Law.conversion.nat0.fast.appending.reduction *)
Theorem reduction
  : \forall (r : \Nat0.Fast) (k : \Nat.Fast) (x : Byte),
      (append.nat0.fast (r \modulo k) x
        = append.nat0.fast r x \modulo (k \mul modulus))%nat0_fast.
Proof.
  intros r k x.
  lemma decomposed : &r = ((&r \div &k) \mul (&k \into \Nat0.Fast) \add (&r \modulo &k)).
  {
    mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    ipso (Nat0.Law.division.dividend.reconstruction _ _).
  }
  let proof spread
    := appending_decomposition
      &r (&r \div &k) (&k \into \Nat0.Fast) (&r \modulo &k) &x &decomposed.
  lemma remainder : (&r \modulo &k < (&k \into \Nat0.Fast))%nat0_fast.
  {
    mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    ipso (Nat0.Law.division.remainder.boundedness _ _).
  }
  lemma witness
    : ((&r \div &k) \mul ((&k \mul modulus) \into \Nat0.Fast)
        \add append.nat0.fast (&r \modulo &k) &x = append.nat0.fast &r &x
      \Conjunction append.nat0.fast (&r \modulo &k) &x
                    < ((&k \mul modulus) \into \Nat0.Fast))%nat0_fast.
  {
    divide et impera.
    - ipso &spread.
    - ipso (boundedness.propagation _ _ &x &remainder).
  }
  match &witness with | sum below end.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in &sum, &below.
  match (Nat0.Law.division.uniqueness _ _ _ _ (&sum \conj &below)) with | _ rest end.
  mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &rest |- *.
  ipso &rest.
Qed.

(* Appending a byte to [n \add c] adds [c \mul 256] to the number with the byte
 * appended to [n].
 *)
(* Byte.Law.conversion.nat0.fast.appending.additivity *)
Theorem additivity
  : \forall (n : \Nat0.Fast) (c : \Nat0.Fast) (x : Byte),
      (append.nat0.fast (n \add c) x = append.nat0.fast n x \add c \mul (modulus \into \Nat0.Fast)).
Proof.
  intros n c x.
  leibniz
    -> (representation1.nat0.fast.appending (&n \add &c) &x),
    -> (representation1.nat0.fast.appending &n &x)
    in |- *.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
  let n' := &n \into \Nat0 in |- *.
  let c' := &c \into \Nat0 in |- *.
  let i := (represent.nat0.fast &x) \into \Nat0 in |- *.
  let u := modulus \into \Nat0.Fast \into \Nat0 in |- *.
  leibniz?
    (Nat0.Law.multiplication.right.distributivity.over.addition &u &n' &c'),
    (Nat0.Law.addition.associativity (&n' \mul &u) (&c' \mul &u) &i),
    (Nat0.Law.addition.commutativity (&c' \mul &u) &i),
    (Nat0.Law.addition.associativity (&n' \mul &u) &i (&c' \mul &u))
    in |- *.
  quod idem est.
Qed.

Module additivity. (* Byte.Law.conversion.nat0.fast.appending.additivity *)

(* One byte of a sum: if [t] is [n \add c], then [t] with a byte appended is [n]
 * with the byte appended, plus [c \mul 256].
 *)
(* Byte.Law.conversion.nat0.fast.appending.additivity.propagation *)
Theorem propagation
  : \forall (n : \Nat0.Fast) (c : \Nat0.Fast) (x : Byte) (t : \Nat0.Fast),
      t = (n \add c) ->
      (append.nat0.fast t x = append.nat0.fast n x \add c \mul (modulus \into \Nat0.Fast)).
Proof.
  intros n c x t e.
  leibniz &e in |- *.
  ipso (conversion2.nat0.fast.appending.additivity &n &c &x).
Qed.

End additivity. (* Byte.Law.conversion.nat0.fast.appending.additivity *)

End appending. (* Byte.Law.representation.nat0.fast.appending *)

Module reduction. (* Byte.Law.representation.nat0.fast.reduction *)

(* Byte.Law.conversion.nat0.fast.reduction.propagation *)
Theorem propagation
  : \forall (n : \Nat0.Fast) (k : \Nat.Fast),
      (append.nat0.fast ((\pi_2 (split.nat0.fast n)) \modulo k) (\pi_1 (split.nat0.fast n))
        = n \modulo (k \mul modulus))%nat0_fast.
Proof.
  intros n k.
  let proof facto
    := appending.reduction
      (\pi_2 (split.nat0.fast &n)) &k (\pi_1 (split.nat0.fast &n)).
  leibniz (conversion1.nat0.fast.split_recomposition &n) in &facto.
  ipso &facto.
Qed.

End reduction. (* Byte.Law.representation.nat0.fast.reduction *)

Module doubling. (* Byte.Law.conversion.nat0.fast.doubling *)

(* One byte of a doubling under a remainder: if [t] is the remainder by [k]
 * of the double of the number above with the byte's highest bit added, then
 * [t] with the byte appended, [c] written after its lowest bit, is the
 * remainder by [k \mul 256] of the double of the whole with [c] added.
 *)
(* Byte.Law.conversion.nat0.fast.doubling.propagation *)
Theorem propagation
  : \forall (n : \Nat0.Fast) (x : Byte) (c : Bit) (t : \Nat0.Fast) (k : \Nat.Fast),
      t = (Nat0.Fast.append.bit (Bit.represent.bool (bit.highest x)) n \modulo k) ->
      append.nat0.fast t (append.bit c x)
      = (Nat0.Fast.append.bit (Bit.represent.bool c) (append.nat0.fast n x)
          \modulo (k \mul modulus))%nat0_fast.
Proof.
  intros n x c t k e.
  leibniz
    -> &e,
    -> (representation1.nat0.fast.appending.doubling &n &x &c)
    in |- *.
  ipso
    (appending.reduction
      (Nat0.Fast.append.bit (Bit.represent.bool (bit.highest &x)) &n) &k (append.bit &c &x)).
Qed.

End doubling. (* Byte.Law.conversion.nat0.fast.doubling *)

Module halving. (* Byte.Law.conversion.nat0.fast.halving *)

(* One byte of a halving: if [t] is the half of the number above, whose last
 * byte is [y], then [t] with [x] appended, the lowest bit of [y] written
 * before its highest, is the half of the whole.
 *)
(* Byte.Law.conversion.nat0.fast.halving.propagation *)
Theorem propagation
  : \forall (n : \Nat0.Fast) (y : Byte) (x : Byte) (t : \Nat0.Fast),
      t = Nat0.Fast.halve (append.nat0.fast n y) ->
      append.nat0.fast t (prepend.bit (bit.lowest y) x)
      = Nat0.Fast.halve (append.nat0.fast (append.nat0.fast n y) x).
Proof.
  intros n y x t e.
  lemma last : interpret.nat0.fast (append.nat0.fast &n &y) = &y.
  {
    unfold interpret.nat0.fast in |- *.
    leibniz (splitting.inversion.appending &n &y) in |- *.
    quod idem est.
  }
  leibniz
    -> &e,
    -> (interpretation1.nat0.fast.appending.halving (append.nat0.fast &n &y) &x),
    -> &last
    in |- *.
  quod idem est.
Qed.

End halving. (* Byte.Law.conversion.nat0.fast.halving *)

End fast. (* Byte.Law.conversion.nat0.fast *)

End nat0. (* Byte.Law.conversion.nat0 *)

End conversion2. (* Byte.Law.conversion *)

Module representation. (* Byte.Law.representation *)

Module nat0. (* Byte.Law.representation.nat0 *)

Module fast. (* Byte.Law.representation.nat0.fast *)

Include representation1.nat0.fast.
Include representation2.nat0.fast.

End fast. (* Byte.Law.representation.nat0.fast *)

End nat0. (* Byte.Law.representation.nat0 *)

End representation. (* Byte.Law.representation *)

Module interpretation. (* Byte.Law.interpretation *)

Module nat0. (* Byte.Law.interpretation.nat0 *)

Module fast. (* Byte.Law.interpretation.nat0.fast *)

Include interpretation1.nat0.fast.
Include interpretation2.nat0.fast.

End fast. (* Byte.Law.interpretation.nat0.fast *)

End nat0. (* Byte.Law.interpretation.nat0 *)

End interpretation. (* Byte.Law.interpretation *)

Module conversion. (* Byte.Law.conversion *)

Module literal. (* Byte.Law.conversion.literal *)

Include conversion1.literal.

End literal. (* Byte.Law.conversion.literal *)

Module nat0. (* Byte.Law.conversion.nat0 *)

Module fast. (* Byte.Law.conversion.nat0.fast *)

Include conversion1.nat0.fast.
Include conversion2.nat0.fast.

End fast. (* Byte.Law.conversion.nat0.fast *)

End nat0. (* Byte.Law.conversion.nat0 *)

End conversion. (* Byte.Law.conversion *)

Module equality. (* Byte.Law.equality *)

(* Byte.Law.equality.reflection *)
Theorem reflection
  : \forall (x : Byte) (y : Byte), equal_to x y = true \Biconditional x = y.
Proof.
  intros x y.
  divide et impera.
  - intro e.
    match &x with | x7 x6 x5 x4 x3 x2 x1 x0 end.
    match &y with | y7 y6 y5 y4 y3 y2 y1 y0 end.
    simpl &e.
    modus aequans (Bool.Law.and.truth.specification _ _), &e |- s7.
    match &s7 with | e7 r7 end.
    modus aequans (Bool.Law.and.truth.specification _ _), &r7 |- s6.
    match &s6 with | e6 r6 end.
    modus aequans (Bool.Law.and.truth.specification _ _), &r6 |- s5.
    match &s5 with | e5 r5 end.
    modus aequans (Bool.Law.and.truth.specification _ _), &r5 |- s4.
    match &s4 with | e4 r4 end.
    modus aequans (Bool.Law.and.truth.specification _ _), &r4 |- s3.
    match &s3 with | e3 r3 end.
    modus aequans (Bool.Law.and.truth.specification _ _), &r3 |- s2.
    match &s2 with | e2 r2 end.
    modus aequans (Bool.Law.and.truth.specification _ _), &r2 |- s1.
    match &s1 with | e1 e0 end.
    leibniz
      -> (modus aequans (Bit.Law.equality.reflection &x7 &y7), &e7),
      -> (modus aequans (Bit.Law.equality.reflection &x6 &y6), &e6),
      -> (modus aequans (Bit.Law.equality.reflection &x5 &y5), &e5),
      -> (modus aequans (Bit.Law.equality.reflection &x4 &y4), &e4),
      -> (modus aequans (Bit.Law.equality.reflection &x3 &y3), &e3),
      -> (modus aequans (Bit.Law.equality.reflection &x2 &y2), &e2),
      -> (modus aequans (Bit.Law.equality.reflection &x1 &y1), &e1),
      -> (modus aequans (Bit.Law.equality.reflection &x0 &y0), &e0)
      in |- *.
    quod idem est.
  - intro e.
    leibniz (symm &e) in |- *.
    match &x with | x7 x6 x5 x4 x3 x2 x1 x0 end.
    simpl.
    leibniz
      -> (modus aequans (Bit.Law.equality.reflection &x7 &x7), (Identity.reflexivity &x7)),
      -> (modus aequans (Bit.Law.equality.reflection &x6 &x6), (Identity.reflexivity &x6)),
      -> (modus aequans (Bit.Law.equality.reflection &x5 &x5), (Identity.reflexivity &x5)),
      -> (modus aequans (Bit.Law.equality.reflection &x4 &x4), (Identity.reflexivity &x4)),
      -> (modus aequans (Bit.Law.equality.reflection &x3 &x3), (Identity.reflexivity &x3)),
      -> (modus aequans (Bit.Law.equality.reflection &x2 &x2), (Identity.reflexivity &x2)),
      -> (modus aequans (Bit.Law.equality.reflection &x1 &x1), (Identity.reflexivity &x1)),
      -> (modus aequans (Bit.Law.equality.reflection &x0 &x0), (Identity.reflexivity &x0))
      in |- *.
    quod idem est.
Qed.

End equality. (* Byte.Law.equality *)

End Law. (* Byte.Law *)

#[export]
Instance Byte_comparable
  : Comparable T :=
  {| Setoid.Decidable.equal_to := equal_to
   ; Setoid.Decidable.reflection := Byte.Law.equality.reflection |}.

#[export]
Instance Byte_hash
  : Hash T :=
  {| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

End Byte. (* Byte *)

#[export]
Abbreviation Byte := Byte.T.

#[export]
Existing Instance Byte.Byte_into_literal_byte.
#[export]
Existing Instance Byte.Literal_Byte_into_byte.
#[export]
Existing Instance Byte.Byte_and.
#[export]
Existing Instance Byte.Byte_not.
#[export]
Existing Instance Byte.Byte_or.
#[export]
Existing Instance Byte.Byte_xor.
#[export]
Existing Instance Byte.Byte_implies.
#[export]
Existing Instance Byte.Byte_nand.
#[export]
Existing Instance Byte.Byte_nimplies.
#[export]
Existing Instance Byte.Byte_nor.
#[export]
Existing Instance Byte.Byte_xnor.
#[export]
Existing Instance Byte.Byte_comparable.
#[export]
Existing Instance Byte.Byte_hash.

Export (notations) Byte.

(* A byte is written in hexadecimal under its scope, [0xFF%byte], and a
 * closed one prints the same way, in two digits.
 *)
#[global]
Number Notation Byte Byte.interpret.numeral Byte.represent.numeral
  : principia_byte_scope.

#[global]
Bind Scope principia_byte_scope with Byte.

#[export]
Instance Byte_and_monoid
  : Monoid (\and) (\not Byte.Zero) :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity
        := {| Associative.associativity := Byte.Law.and.associativity |} |}
   ; Monoid.identity := Byte.Law.and.identity |}.

#[export]
Instance Byte_or_monoid
  : Monoid (\or) Byte.Zero :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity := {| Associative.associativity := Byte.Law.or.associativity |} |}
   ; Monoid.identity := Byte.Law.or.identity |}.

#[export]
Instance Byte_xor_monoid
  : Monoid (\xor) Byte.Zero :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity
        := {| Associative.associativity := Byte.Law.xor.associativity |} |}
   ; Monoid.identity := Byte.Law.xor.identity |}.

#[export]
Instance Byte_and_commutative
  : Commutative (A := Byte) (\and) :=
  {| Commutative.commutativity := Byte.Law.and.commutativity |}.

#[export]
Instance Byte_or_commutative
  : Commutative (A := Byte) (\or) :=
  {| Commutative.commutativity := Byte.Law.or.commutativity |}.

#[export]
Instance Byte_xor_commutative
  : Commutative (A := Byte) (\xor) :=
  {| Commutative.commutativity := Byte.Law.xor.commutativity |}.

#[export]
Instance Byte_and_idempotent
  : Idempotent (A := Byte) (\and) :=
  {| Idempotent.idempotence := Byte.Law.and.idempotence |}.

#[export]
Instance Byte_or_idempotent
  : Idempotent (A := Byte) (\or) :=
  {| Idempotent.idempotence := Byte.Law.or.idempotence |}.

#[export]
Instance Byte_xor_group
  : Group (\xor) Byte.Zero (\fun (x : Byte) . x) :=
  {| Group.monoid := Byte_xor_monoid
   ; Group.inverse := Byte.Law.xor.inverse |}.

#[export]
Instance Byte_xor_abelian_group
  : Group.Abelian (\xor) Byte.Zero (\fun (x : Byte) . x) :=
  {| Group.Abelian.group := Byte_xor_group
   ; Group.Abelian.commutativity := Byte_xor_commutative |}.

#[export]
Instance Byte_ring
  : Ring (\xor) Byte.Zero (\fun (x : Byte) . x) (\and) (\not Byte.Zero) :=
  {| Ring.abelian_group := Byte_xor_abelian_group
   ; Ring.monoid := Byte_and_monoid
   ; Ring.distributivity
      := {| Distributive.distributivity := Byte.Law.and.distributivity.over.xor |} |}.
