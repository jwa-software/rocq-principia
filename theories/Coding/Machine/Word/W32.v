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
From Principia Require Import Types.Number.Nat.Fast.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Number.Nat0.Fast.
From Principia Require Import Types.Typeclass.Add.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Comparable.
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
From Principia Require Import Types.Typeclass.Xnor.
From Principia Require Import Types.Typeclass.Xor.

#[local]
Unset Elimination Schemes.

Module Word. (* Word *)

Module W32. (* Word.W32 *)

(* Thirty-two bits as four bytes, the most significant first. A word has no
 * byte order of its own; an order comes in only where it is laid out as
 * bytes, by [represent.bytes].
 *)
(* Word.W32.T *)
Inductive T : \Universe :=
  | introduction : Byte -> Byte -> Byte -> Byte -> T.

#[export]
Abbreviation W32 := T.

Module byte. (* Word.W32.byte *)

(* The most significant byte; [byte.two] to [byte.zero] follow down in
 * significance.
 *)
(* Word.W32.byte.three *)
(* [W32 -> Byte] *)
Definition three := \fun (x : W32) .
  match x with
  | Word.W32.introduction b3 _ _ _ => b3
  end.

(* Word.W32.byte.two *)
(* [W32 -> Byte] *)
Definition two := \fun (x : W32) .
  match x with
  | Word.W32.introduction _ b2 _ _ => b2
  end.

(* Word.W32.byte.one *)
(* [W32 -> Byte] *)
Definition one := \fun (x : W32) .
  match x with
  | Word.W32.introduction _ _ b1 _ => b1
  end.

(* Word.W32.byte.zero *)
(* [W32 -> Byte] *)
Definition zero := \fun (x : W32) .
  match x with
  | Word.W32.introduction _ _ _ b0 => b0
  end.

End byte. (* Word.W32.byte *)

Module bit. (* Word.W32.bit *)

(* The most significant bit. *)
(* Word.W32.bit.highest *)
(* [W32 -> Bit] *)
Definition highest := \fun (x : W32) .
  match x with
  | Word.W32.introduction x3 _ _ _ => Byte.bit.highest x3
  end.

End bit. (* Word.W32.bit *)

(* Word.W32.Zero *)
(* [W32] *)
Definition Zero := Word.W32.introduction Byte.Zero Byte.Zero Byte.Zero Byte.Zero.

(* The number of values, 4294967296 (2^32), written in binary digits. *)
(* Word.W32.modulus *)
(* [\Nat.Fast] *)
Definition modulus := 100000000000000000000000000000000%nat_fast.

(* Word.W32.not *)
(* [W32 -> W32] *)
Definition not := \fun (x : W32) .
  Word.W32.introduction
    (\not (byte.three x)) (\not (byte.two x)) (\not (byte.one x)) (\not (byte.zero x)).

#[export]
Instance W32_not
  : Not W32 W32 :=
  {| Not.not := not |}.

(* Byte by byte. *)
(* Word.W32.and *)
(* [W32 -> W32 -> W32] *)
Definition and := \fun (x : W32) (y : W32) .
  Word.W32.introduction
    ((byte.three x) \and (byte.three y)) ((byte.two x) \and (byte.two y))
    ((byte.one x) \and (byte.one y)) ((byte.zero x) \and (byte.zero y)).

#[export]
Instance W32_and
  : And W32 W32 W32 :=
  {| And.and := and |}.

(* Word.W32.or *)
(* [W32 -> W32 -> W32] *)
Definition or := \fun (x : W32) (y : W32) .
  Word.W32.introduction
    ((byte.three x) \or (byte.three y)) ((byte.two x) \or (byte.two y))
    ((byte.one x) \or (byte.one y)) ((byte.zero x) \or (byte.zero y)).

#[export]
Instance W32_or
  : Or W32 W32 W32 :=
  {| Or.or := or |}.

(* Word.W32.xor *)
(* [W32 -> W32 -> W32] *)
Definition xor := \fun (x : W32) (y : W32) .
  Word.W32.introduction
    ((byte.three x) \xor (byte.three y)) ((byte.two x) \xor (byte.two y))
    ((byte.one x) \xor (byte.one y)) ((byte.zero x) \xor (byte.zero y)).

#[export]
Instance W32_xor
  : Xor W32 W32 W32 :=
  {| Xor.xor := xor |}.

(* The other gates, bit by bit, by their meaning. *)
(* Word.W32.nand *)
(* [W32 -> W32 -> W32] *)
Definition nand := \fun (x : W32) (y : W32) . \not (x \and y).

#[export]
Instance W32_nand
  : Nand W32 W32 W32 :=
  {| Nand.nand := nand |}.

(* Word.W32.nor *)
(* [W32 -> W32 -> W32] *)
Definition nor := \fun (x : W32) (y : W32) . \not (x \or y).

#[export]
Instance W32_nor
  : Nor W32 W32 W32 :=
  {| Nor.nor := nor |}.

(* Word.W32.xnor *)
(* [W32 -> W32 -> W32] *)
Definition xnor := \fun (x : W32) (y : W32) . \not (x \xor y).

#[export]
Instance W32_xnor
  : Xnor W32 W32 W32 :=
  {| Xnor.xnor := xnor |}.

(* Word.W32.implies *)
(* [W32 -> W32 -> W32] *)
Definition implies := \fun (x : W32) (y : W32) . (\not x) \or y.

#[export]
Instance W32_implies
  : Implies W32 W32 W32 :=
  {| Implies.implies := implies |}.

(* Word.W32.nimplies *)
(* [W32 -> W32 -> W32] *)
Definition nimplies := \fun (x : W32) (y : W32) . x \and (\not y).

#[export]
Instance W32_nimplies
  : Nimplies W32 W32 W32 :=
  {| Nimplies.nimplies := nimplies |}.

(* One place toward the most significant end, a [0] coming in at the other. *)
(* Word.W32.double *)
(* [W32 -> W32] *)
Definition double := \fun (x : W32) .
  match x with
  | Word.W32.introduction
      (Byte.introduction y31 y30 y29 y28 y27 y26 y25 y24)
      (Byte.introduction y23 y22 y21 y20 y19 y18 y17 y16)
      (Byte.introduction y15 y14 y13 y12 y11 y10 y9 y8)
      (Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0) =>
      Word.W32.introduction
        (Byte.introduction y30 y29 y28 y27 y26 y25 y24 y23)
        (Byte.introduction y22 y21 y20 y19 y18 y17 y16 y15)
        (Byte.introduction y14 y13 y12 y11 y10 y9 y8 y7)
        (Byte.introduction y6 y5 y4 y3 y2 y1 y0 0)
  end.

(* One place toward the least significant end, a [0] coming in at the other. *)
(* Word.W32.halve *)
(* [W32 -> W32] *)
Definition halve := \fun (x : W32) .
  match x with
  | Word.W32.introduction
      (Byte.introduction y31 y30 y29 y28 y27 y26 y25 y24)
      (Byte.introduction y23 y22 y21 y20 y19 y18 y17 y16)
      (Byte.introduction y15 y14 y13 y12 y11 y10 y9 y8)
      (Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0) =>
      Word.W32.introduction
        (Byte.introduction 0 y31 y30 y29 y28 y27 y26 y25)
        (Byte.introduction y24 y23 y22 y21 y20 y19 y18 y17)
        (Byte.introduction y16 y15 y14 y13 y12 y11 y10 y9)
        (Byte.introduction y8 y7 y6 y5 y4 y3 y2 y1)
  end.

Module halve. (* Word.W32.halve *)

(* One place toward the least significant end, the most significant bit kept
 * where it is.
 *)
(* Word.W32.halve.signed *)
(* [W32 -> W32] *)
Definition signed := \fun (x : W32) .
  match x with
  | Word.W32.introduction
      (Byte.introduction y31 y30 y29 y28 y27 y26 y25 y24)
      (Byte.introduction y23 y22 y21 y20 y19 y18 y17 y16)
      (Byte.introduction y15 y14 y13 y12 y11 y10 y9 y8)
      (Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0) =>
      Word.W32.introduction
        (Byte.introduction y31 y31 y30 y29 y28 y27 y26 y25)
        (Byte.introduction y24 y23 y22 y21 y20 y19 y18 y17)
        (Byte.introduction y16 y15 y14 y13 y12 y11 y10 y9)
        (Byte.introduction y8 y7 y6 y5 y4 y3 y2 y1)
  end.

End halve. (* Word.W32.halve *)

Module append. (* Word.W32.append *)

(* [x] with the four bits of a hexadecimal digit shifted in at the least
 * significant end, or [None] when that would push a 1 out at the other, so
 * that a literal past eight significant digits is refused.
 *)
(* Word.W32.append.digit *)
(* [Option W32 -> Bit -> Bit -> Bit -> Bit -> Option W32] *)
Definition digit := \fun (x : Option W32) (d3 : Bit) (d2 : Bit) (d1 : Bit) (d0 : Bit) .
  match x with
  | Some
      (Word.W32.introduction
        (Byte.introduction 0 0 0 0 x27 x26 x25 x24)
        (Byte.introduction x23 x22 x21 x20 x19 x18 x17 x16)
        (Byte.introduction x15 x14 x13 x12 x11 x10 x9 x8)
        (Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0)) =>
      Some
        (Word.W32.introduction
          (Byte.introduction x27 x26 x25 x24 x23 x22 x21 x20)
          (Byte.introduction x19 x18 x17 x16 x15 x14 x13 x12)
          (Byte.introduction x11 x10 x9 x8 x7 x6 x5 x4)
          (Byte.introduction x3 x2 x1 x0 d3 d2 d1 d0))
  | _ => None
  end.

End append. (* Word.W32.append *)

Module represent. (* Word.W32.represent *)

Module nat0. (* Word.W32.represent.nat0 *)

(* The bits read as a number in base two, the most significant first, from 0
 * to 4294967295.
 *)
(* Word.W32.represent.nat0.fast *)
(* [W32 -> \Nat0.Fast] *)
Definition fast := \fun (x : W32) .
  match x with
  | Word.W32.introduction x3 x2 x1 x0 =>
      Byte.append.nat0.fast
        (Byte.append.nat0.fast
          (Byte.append.nat0.fast (Byte.append.nat0.fast Nat0.Fast.Zero x3) x2) x1)
        x0
  end.

End nat0. (* Word.W32.represent.nat0 *)

(* The four bytes as the order [e] lays them out: the least significant
 * first when it is little-endian, the most significant first when it is big.
 *)
(* Word.W32.represent.bytes *)
(* [Endian -> W32 -> \List[Byte]] *)
Definition bytes := \fun (e : Endian) (x : W32) .
  match e, x with
  | Endian.Little, Word.W32.introduction b3 b2 b1 b0 =>
      List.Cons b0 (List.Cons b1 (List.Cons b2 (List.Cons b3 List.Nil)))
  | Endian.Big,    Word.W32.introduction b3 b2 b1 b0 =>
      List.Cons b3 (List.Cons b2 (List.Cons b1 (List.Cons b0 List.Nil)))
  end.

(* [x] as a literal of eight hexadecimal digits, the most significant byte's
 * first.
 *)
(* Word.W32.represent.numeral *)
(* [W32 -> Literal.Unsigned] *)
Definition numeral := \fun (x : W32) .
  match x with
  | Word.W32.introduction
      (Byte.introduction x31 x30 x29 x28 x27 x26 x25 x24)
      (Byte.introduction x23 x22 x21 x20 x19 x18 x17 x16)
      (Byte.introduction x15 x14 x13 x12 x11 x10 x9 x8)
      (Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0) =>
      Literal.Unsigned.HEX
        (Byte.digit.hex x31 x30 x29 x28
          (Byte.digit.hex x27 x26 x25 x24
            (Byte.digit.hex x23 x22 x21 x20
              (Byte.digit.hex x19 x18 x17 x16
                (Byte.digit.hex x15 x14 x13 x12
                  (Byte.digit.hex x11 x10 x9 x8
                    (Byte.digit.hex x7 x6 x5 x4
                      (Byte.digit.hex x3 x2 x1 x0
                        Literal.HEX.Unsigned.End))))))))
  end.

End represent. (* Word.W32.represent *)

Module interpret. (* Word.W32.interpret *)

Module nat0. (* Word.W32.interpret.nat0 *)

(* The lowest thirty-two bits of [n]. *)
(* Word.W32.interpret.nat0.fast *)
(* [\Nat0.Fast -> W32] *)
Definition fast := \fun (n : \Nat0.Fast) .
  (let s0 := Byte.split.nat0.fast n in
  let s1 := Byte.split.nat0.fast (\pi_2 s0) in
  let s2 := Byte.split.nat0.fast (\pi_2 s1) in
  let s3 := Byte.split.nat0.fast (\pi_2 s2) in
  Word.W32.introduction (\pi_1 s3) (\pi_1 s2) (\pi_1 s1) (\pi_1 s0)).

End nat0. (* Word.W32.interpret.nat0 *)

(* The word the bytes of [l] spell in the order [e], or [None] for a list of
 * any length but four.
 *)
(* Word.W32.interpret.bytes *)
(* [Endian -> \List[Byte] -> Option W32] *)
Definition bytes := \fun (e : Endian) (l : \List[Byte]) .
  match e, l with
  | Endian.Little, List.Cons b0 (List.Cons b1 (List.Cons b2 (List.Cons b3 List.Nil))) =>
      Some (Word.W32.introduction b3 b2 b1 b0)
  | Endian.Big,    List.Cons b3 (List.Cons b2 (List.Cons b1 (List.Cons b0 List.Nil))) =>
      Some (Word.W32.introduction b3 b2 b1 b0)
  | _,             _ =>
      None
  end.

(* [x] with the hexadecimal digits [h] appended, most significant first. *)
(* Word.W32.interpret.hex *)
(* [Option W32 -> Literal.HEX.Unsigned -> Option W32] *)
Fixpoint hex (x : Option W32) (h : Literal.HEX.Unsigned) : Option W32 :=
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
 * refused, since a word is bits and not a number.
 *)
(* Word.W32.interpret.numeral *)
(* [Literal.Unsigned -> Option W32] *)
Definition numeral := \fun (u : Literal.Unsigned) .
  match u with
  | Literal.Unsigned.DEC _     => None
  | Literal.Unsigned.HEX h => interpret.hex (Some Zero) h
  end.

End interpret. (* Word.W32.interpret *)

(* The same bytes in the same places. *)
(* Word.W32.equal_to *)
(* [W32 -> W32 -> \Bool] *)
Definition equal_to := \fun (x : W32) (y : W32) .
  List.equal_to Byte.equal_to (represent.bytes Endian.Big x) (represent.bytes Endian.Big y).

Module hash. (* Word.W32.hash *)

(* [x] read into a hasher as its bytes, the most significant first, each by
 * [Byte.hash.absorb]. Every value gives thirty-two bits, so those of one
 * never begin another's.
 *)
(* Word.W32.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> W32 -> S -> S] *)
Definition absorb := \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} (x : W32) (s : S) .
  List.fold.left (\fun (t : S) (b : Byte) . Byte.hash.absorb b t) s
    (represent.bytes Endian.Big x).

End hash. (* Word.W32.hash *)

#[local]
Open Scope principia_w32_scope.

(* [W32] as a [Word.Width]: its operations, each tied to the bytes by
 * computation. [Word.Model] gives the laws of the operations from these.
 *)
Module Width <: Word.Width. (* Word.W32.Width *)

(* Word.W32.Width.T *)
Definition T := T.
(* Word.W32.Width.bits *)
Definition bits := 100000%nat_fast.
(* Word.W32.Width.modulus *)
Definition modulus := modulus.

(* Word.W32.Width.Zero *)
Definition Zero := Zero.
(* Word.W32.Width.not *)
Definition not := not.
(* Word.W32.Width.Not_instance *)
Definition Not_instance := W32_not.
(* Word.W32.Width.and *)
Definition and := and.
(* Word.W32.Width.And_instance *)
Definition And_instance := W32_and.
(* Word.W32.Width.or *)
Definition or := or.
(* Word.W32.Width.Or_instance *)
Definition Or_instance := W32_or.
(* Word.W32.Width.xor *)
Definition xor := xor.
(* Word.W32.Width.Xor_instance *)
Definition Xor_instance := W32_xor.
(* Word.W32.Width.Nand_instance *)
Definition Nand_instance := W32_nand.
(* Word.W32.Width.Nor_instance *)
Definition Nor_instance := W32_nor.
(* Word.W32.Width.Xnor_instance *)
Definition Xnor_instance := W32_xnor.
(* Word.W32.Width.Implies_instance *)
Definition Implies_instance := W32_implies.
(* Word.W32.Width.Nimplies_instance *)
Definition Nimplies_instance := W32_nimplies.

Module bit. (* Word.W32.Width.bit *)

(* Word.W32.Width.bit.highest *)
Definition highest := bit.highest.

End bit. (* Word.W32.Width.bit *)

Module rotate. (* Word.W32.Width.rotate *)

Module left. (* Word.W32.Width.rotate.left *)

(* The bit leaving each byte at its top enters the next byte up at its
 * bottom. The word is taken apart once, by one pattern: through
 * [byte.three] to [byte.zero] it would be taken apart four times, and
 * [simpl] would copy a rotation by more places into each.
 *)
(* Word.W32.Width.rotate.left.once *)
(* [W32 -> W32] *)
Definition once := \fun (x : W32) .
  match x with
  | Word.W32.introduction
      (Byte.introduction y31 y30 y29 y28 y27 y26 y25 y24)
      (Byte.introduction y23 y22 y21 y20 y19 y18 y17 y16)
      (Byte.introduction y15 y14 y13 y12 y11 y10 y9 y8)
      (Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0) =>
      Word.W32.introduction
        (Byte.introduction y30 y29 y28 y27 y26 y25 y24 y23)
        (Byte.introduction y22 y21 y20 y19 y18 y17 y16 y15)
        (Byte.introduction y14 y13 y12 y11 y10 y9 y8 y7)
        (Byte.introduction y6 y5 y4 y3 y2 y1 y0 y31)
  end.

End left. (* Word.W32.Width.rotate.left *)

Module right. (* Word.W32.Width.rotate.right *)

(* Word.W32.Width.rotate.right.once *)
(* [W32 -> W32] *)
Definition once := \fun (x : W32) .
  match x with
  | Word.W32.introduction
      (Byte.introduction y31 y30 y29 y28 y27 y26 y25 y24)
      (Byte.introduction y23 y22 y21 y20 y19 y18 y17 y16)
      (Byte.introduction y15 y14 y13 y12 y11 y10 y9 y8)
      (Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0) =>
      Word.W32.introduction
        (Byte.introduction y0 y31 y30 y29 y28 y27 y26 y25)
        (Byte.introduction y24 y23 y22 y21 y20 y19 y18 y17)
        (Byte.introduction y16 y15 y14 y13 y12 y11 y10 y9)
        (Byte.introduction y8 y7 y6 y5 y4 y3 y2 y1)
  end.

End right. (* Word.W32.Width.rotate.right *)

End rotate. (* Word.W32.Width.rotate *)

(* Word.W32.Width.double *)
Definition double := double.
(* Word.W32.Width.halve *)
Definition halve := halve.

Module halve. (* Word.W32.Width.halve *)

(* Word.W32.Width.halve.signed *)
Definition signed := halve.signed.

End halve. (* Word.W32.Width.halve *)

Module represent. (* Word.W32.Width.represent *)

(* Word.W32.Width.represent.bytes *)
Definition bytes := represent.bytes.

Module nat0. (* Word.W32.Width.represent.nat0 *)

(* Word.W32.Width.represent.nat0.fast *)
Definition fast := represent.nat0.fast.

End nat0. (* Word.W32.Width.represent.nat0 *)

End represent. (* Word.W32.Width.represent *)

Module interpret. (* Word.W32.Width.interpret *)

(* Word.W32.Width.interpret.bytes *)
Definition bytes := interpret.bytes.

Module nat0. (* Word.W32.Width.interpret.nat0 *)

(* Word.W32.Width.interpret.nat0.fast *)
Definition fast := interpret.nat0.fast.

End nat0. (* Word.W32.Width.interpret.nat0 *)

End interpret. (* Word.W32.Width.interpret *)

(* Word.W32.Width.equal_to *)
Definition equal_to := equal_to.

Module Law. (* Word.W32.Width.Law *)

Module not. (* Word.W32.Width.Law.not *)

(* Word.W32.Width.Law.not.specification *)
Theorem specification : \forall (x : T), \not x = not x.
Proof.
  intros x.
  quod idem est.
Qed.

End not. (* Word.W32.Width.Law.not *)

Module and. (* Word.W32.Width.Law.and *)

(* Word.W32.Width.Law.and.specification *)
Theorem specification : \forall (x : T) (y : T), x \and y = and x y.
Proof.
  intros x y.
  quod idem est.
Qed.

End and. (* Word.W32.Width.Law.and *)

Module or. (* Word.W32.Width.Law.or *)

(* Word.W32.Width.Law.or.specification *)
Theorem specification : \forall (x : T) (y : T), x \or y = or x y.
Proof.
  intros x y.
  quod idem est.
Qed.

End or. (* Word.W32.Width.Law.or *)

Module xor. (* Word.W32.Width.Law.xor *)

(* Word.W32.Width.Law.xor.specification *)
Theorem specification : \forall (x : T) (y : T), x \xor y = xor x y.
Proof.
  intros x y.
  quod idem est.
Qed.

End xor. (* Word.W32.Width.Law.xor *)

Module nand. (* Word.W32.Width.Law.nand *)

(* Word.W32.Width.Law.nand.specification *)
Theorem specification : \forall (x : T) (y : T), x \nand y = \not (x \and y).
Proof.
  intros x y.
  quod idem est.
Qed.

End nand. (* Word.W32.Width.Law.nand *)

Module nor. (* Word.W32.Width.Law.nor *)

(* Word.W32.Width.Law.nor.specification *)
Theorem specification : \forall (x : T) (y : T), x \nor y = \not (x \or y).
Proof.
  intros x y.
  quod idem est.
Qed.

End nor. (* Word.W32.Width.Law.nor *)

Module xnor. (* Word.W32.Width.Law.xnor *)

(* Word.W32.Width.Law.xnor.specification *)
Theorem specification : \forall (x : T) (y : T), x \xnor y = \not (x \xor y).
Proof.
  intros x y.
  quod idem est.
Qed.

End xnor. (* Word.W32.Width.Law.xnor *)

Module implies. (* Word.W32.Width.Law.implies *)

(* Word.W32.Width.Law.implies.specification *)
Theorem specification : \forall (x : T) (y : T), x \implies y = (\not x) \or y.
Proof.
  intros x y.
  quod idem est.
Qed.

End implies. (* Word.W32.Width.Law.implies *)

Module nimplies. (* Word.W32.Width.Law.nimplies *)

(* Word.W32.Width.Law.nimplies.specification *)
Theorem specification : \forall (x : T) (y : T), x \nimplies y = x \and (\not y).
Proof.
  intros x y.
  quod idem est.
Qed.

End nimplies. (* Word.W32.Width.Law.nimplies *)

Module modulus. (* Word.W32.Width.Law.modulus *)

(* Word.W32.Width.Law.modulus.specification *)
Theorem specification
  : (modulus \into \Nat0.Fast) = Nat0.Fast.shift.left 1%nat0_fast (bits \into \Nat0.Fast).
Proof.
  quod idem est.
Qed.

End modulus. (* Word.W32.Width.Law.modulus *)

Module representation. (* Word.W32.Width.Law.representation *)

Module bytes. (* Word.W32.Width.Law.representation.bytes *)

(* Word.W32.Width.Law.representation.bytes.zero *)
Theorem zero
  : \forall (e : Endian) (x : T),
      represent.bytes e Zero = (\fun (b : Byte) . Byte.Zero) \map (represent.bytes e x).
Proof.
  intros e x.
  match &x with | introduction x3 x2 x1 x0 end.
  match &e with | Little | Big end; quod idem est.
Qed.

(* Word.W32.Width.Law.representation.bytes.not *)
Theorem not
  : \forall (e : Endian) (x : T),
      represent.bytes e (not x) = (\not) \map (represent.bytes e x).
Proof.
  intros e x.
  match &x with | introduction x3 x2 x1 x0 end.
  match &e with | Little | Big end; quod idem est.
Qed.

(* Word.W32.Width.Law.representation.bytes.and *)
Theorem and
  : \forall (e : Endian) (x : T) (y : T),
      represent.bytes e (and x y)
      = List.zip.avec (\and) (represent.bytes e x) (represent.bytes e y).
Proof.
  intros e x y.
  match &x with | introduction x3 x2 x1 x0 end.
  match &y with | introduction y3 y2 y1 y0 end.
  match &e with | Little | Big end; quod idem est.
Qed.

(* Word.W32.Width.Law.representation.bytes.or *)
Theorem or
  : \forall (e : Endian) (x : T) (y : T),
      represent.bytes e (or x y)
      = List.zip.avec (\or) (represent.bytes e x) (represent.bytes e y).
Proof.
  intros e x y.
  match &x with | introduction x3 x2 x1 x0 end.
  match &y with | introduction y3 y2 y1 y0 end.
  match &e with | Little | Big end; quod idem est.
Qed.

(* Word.W32.Width.Law.representation.bytes.xor *)
Theorem xor
  : \forall (e : Endian) (x : T) (y : T),
      represent.bytes e (xor x y)
      = List.zip.avec (\xor) (represent.bytes e x) (represent.bytes e y).
Proof.
  intros e x y.
  match &x with | introduction x3 x2 x1 x0 end.
  match &y with | introduction y3 y2 y1 y0 end.
  match &e with | Little | Big end; quod idem est.
Qed.

(* Word.W32.Width.Law.representation.bytes.equality *)
Theorem equality
  : \forall (x : T) (y : T),
      equal_to x y
      = List.equal_to Byte.equal_to
          (represent.bytes Endian.Big x) (represent.bytes Endian.Big y).
Proof.
  intros x y.
  quod idem est.
Qed.

End bytes. (* Word.W32.Width.Law.representation.bytes *)

Module nat0. (* Word.W32.Width.Law.representation.nat0 *)

Module fast. (* Word.W32.Width.Law.representation.nat0.fast *)

(* Word.W32.Width.Law.representation.nat0.fast.boundedness *)
Theorem boundedness
  : \forall (x : T), (represent.nat0.fast x < (modulus \into \Nat0.Fast))%nat0_fast.
Proof.
  intro x.
  match &x with | introduction x3 x2 x1 x0 end.
  lemma unity : (0 < 1)%nat0_fast.
  {
    unfold Nat0.Fast.LessThan in |- *.
    exists Nat.Fast.Unity.
    quod idem est.
  }
  ipso
    (Byte.Law.conversion.nat0.fast.boundedness.propagation _ _ &x0
      (Byte.Law.conversion.nat0.fast.boundedness.propagation _ _ &x1
        (Byte.Law.conversion.nat0.fast.boundedness.propagation _ _ &x2
          (Byte.Law.conversion.nat0.fast.boundedness.propagation _ _ &x3 &unity)))).
Qed.

(* Word.W32.Width.Law.representation.nat0.fast.reduction *)
Theorem reduction
  : \forall (n : \Nat0.Fast),
      represent.nat0.fast (interpret.nat0.fast n) = (n \modulo modulus).
Proof.
  intro n.
  lemma step
    : \forall (m : \Nat0.Fast) (k : \Nat.Fast) (t : \Nat0.Fast),
        t = ((\pi_2 (Byte.split.nat0.fast m)) \modulo k) ->
        Byte.append.nat0.fast t (\pi_1 (Byte.split.nat0.fast m))
        = (m \modulo (k \mul Byte.modulus))%nat0_fast.
  {
    intros m k t e.
    leibniz &e in |- *.
    ipso (Byte.Law.conversion.nat0.fast.reduction.propagation &m &k).
  }
  let r0 := (\pi_2 (Byte.split.nat0.fast &n)).
  let r1 := (\pi_2 (Byte.split.nat0.fast &r0)).
  let r2 := (\pi_2 (Byte.split.nat0.fast &r1)).
  let k1 := Byte.modulus.
  let k2 := (&k1 \mul Byte.modulus).
  let k3 := (&k2 \mul Byte.modulus).
  ipso
    (&step &n &k3 _
      (&step &r0 &k2 _
        (&step &r1 &k1 _ (Byte.Law.representation.nat0.fast.reduction &r2)))).
Qed.

(* Word.W32.Width.Law.representation.nat0.fast.zero *)
Theorem zero : represent.nat0.fast Zero = 0%nat0_fast.
Proof.
  quod idem est.
Qed.

(* Word.W32.Width.Law.representation.nat0.fast.doubling *)
Theorem doubling
  : \forall (x : T),
      (represent.nat0.fast (double x)
        = (10 \mul represent.nat0.fast x) \modulo modulus)%nat0_fast.
Proof.
  intro x.
  match &x with | introduction x3 x2 x1 x0 end.
  lemma same
    : double (Word.W32.introduction &x3 &x2 &x1 &x0)
      = Word.W32.introduction
          (Byte.append.bit (Byte.bit.highest &x2) &x3)
          (Byte.append.bit (Byte.bit.highest &x1) &x2)
          (Byte.append.bit (Byte.bit.highest &x0) &x1)
          (Byte.append.bit Bit.Zero &x0).
  {
    match &x3 with | a7 a6 a5 a4 a3 a2 a1 a0 end.
    match &x2 with | b7 b6 b5 b4 b3 b2 b1 b0 end.
    match &x1 with | c7 c6 c5 c4 c3 c2 c1 c0 end.
    match &x0 with | d7 d6 d5 d4 d3 d2 d1 d0 end.
    quod idem est.
  }
  lemma twice
    : \forall (n : \Nat0.Fast), (10 \mul n)%nat0_fast = Nat0.Fast.append.bit false n.
  {
    intro n.
    match &n with | | p end; quod idem est.
  }
  lemma unit : \forall (n : \Nat0.Fast), Nat0.Fast.Zero = (n \modulo Nat.Fast.Unity).
  {
    intro n.
    mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
    let w := &n \into \Nat0 in |- *.
    lemma sum : ((&w \mul 1%n0) \add Nat0.Zero = &w).
    {
      leibniz
        -> (Nat0.Law.addition.right.identity (&w \mul 1%n0)),
        -> (Nat0.Law.multiplication.right.identity &w)
        in |- *.
      quod idem est.
    }
    match
      (Nat0.Law.division.uniqueness &w Nat.One &w Nat0.Zero
        (&sum \conj (Nat0.Law.positive.order.positivity Nat.One)))
      with | _ rest end.
    ipso &rest.
  }
  leibniz
    -> &same,
    -> (&twice (represent.nat0.fast (Word.W32.introduction &x3 &x2 &x1 &x0)))
    in |- *.
  let k0 := Nat.Fast.Unity.
  let k1 := (&k0 \mul Byte.modulus).
  let k2 := (&k1 \mul Byte.modulus).
  let k3 := (&k2 \mul Byte.modulus).
  let a1 := Byte.append.nat0.fast Nat0.Fast.Zero &x3.
  let a2 := Byte.append.nat0.fast &a1 &x2.
  let a3 := Byte.append.nat0.fast &a2 &x1.
  ipso
    (Byte.Law.conversion.nat0.fast.doubling.propagation &a3 &x0 Bit.Zero _ &k3
      (Byte.Law.conversion.nat0.fast.doubling.propagation &a2 &x1 (Byte.bit.highest &x0) _ &k2
        (Byte.Law.conversion.nat0.fast.doubling.propagation &a1 &x2 (Byte.bit.highest &x1) _ &k1
          (Byte.Law.conversion.nat0.fast.doubling.propagation
            Nat0.Fast.Zero &x3 (Byte.bit.highest &x2) _ &k0
            (&unit
              (Nat0.Fast.append.bit
                (Bit.represent.bool (Byte.bit.highest &x3)) Nat0.Fast.Zero)))))).
Qed.

(* Word.W32.Width.Law.representation.nat0.fast.halving *)
Theorem halving
  : \forall (x : T),
      represent.nat0.fast (halve x) = Nat0.Fast.halve (represent.nat0.fast x).
Proof.
  intro x.
  match &x with | introduction x3 x2 x1 x0 end.
  lemma same
    : halve (Word.W32.introduction &x3 &x2 &x1 &x0)
      = Word.W32.introduction
          (Byte.prepend.bit Bit.Zero &x3)
          (Byte.prepend.bit (Byte.bit.lowest &x3) &x2)
          (Byte.prepend.bit (Byte.bit.lowest &x2) &x1)
          (Byte.prepend.bit (Byte.bit.lowest &x1) &x0).
  {
    match &x3 with | a7 a6 a5 a4 a3 a2 a1 a0 end.
    match &x2 with | b7 b6 b5 b4 b3 b2 b1 b0 end.
    match &x1 with | c7 c6 c5 c4 c3 c2 c1 c0 end.
    match &x0 with | d7 d6 d5 d4 d3 d2 d1 d0 end.
    quod idem est.
  }
  leibniz &same in |- *.
  let a1 := Byte.append.nat0.fast Nat0.Fast.Zero &x3.
  let a2 := Byte.append.nat0.fast &a1 &x2.
  ipso
    (Byte.Law.conversion.nat0.fast.halving.propagation &a2 &x1 &x0 _
      (Byte.Law.conversion.nat0.fast.halving.propagation &a1 &x2 &x1 _
        (Byte.Law.conversion.nat0.fast.halving.propagation Nat0.Fast.Zero &x3 &x2 _
          (symm (Byte.Law.interpretation.nat0.fast.appending.halving Nat0.Fast.Zero &x3))))).
Qed.

Module highest. (* Word.W32.Width.Law.representation.nat0.fast.highest *)

(* Word.W32.Width.Law.representation.nat0.fast.highest.clear *)
Theorem clear
  : \forall (x : T),
      bit.highest x = Bit.Zero ->
      (represent.nat0.fast x < Nat0.Fast.halve (modulus \into \Nat0.Fast))%nat0_fast.
Proof.
  intros x h.
  match &x with | introduction x3 x2 x1 x0 end.
  ipso
    (Byte.Law.conversion.nat0.fast.boundedness.propagation _ _ &x0
      (Byte.Law.conversion.nat0.fast.boundedness.propagation _ _ &x1
        (Byte.Law.conversion.nat0.fast.boundedness.propagation _ _ &x2
          (Byte.Law.representation.nat0.fast.highest.clear &x3 &h)))).
Qed.

(* Word.W32.Width.Law.representation.nat0.fast.highest.set *)
Theorem set
  : \forall (x : T),
      bit.highest x = Bit.One ->
      (Nat0.Fast.halve (modulus \into \Nat0.Fast) <= represent.nat0.fast x)%nat0_fast.
Proof.
  intros x h.
  match &x with | introduction x3 x2 x1 x0 end.
  ipso
    (Byte.Law.conversion.nat0.fast.boundedness.lower.propagation _ _ &x0
      (Byte.Law.conversion.nat0.fast.boundedness.lower.propagation _ _ &x1
        (Byte.Law.conversion.nat0.fast.boundedness.lower.propagation _ _ &x2
          (Byte.Law.representation.nat0.fast.highest.set &x3 &h)))).
Qed.

End highest. (* Word.W32.Width.Law.representation.nat0.fast.highest *)

Module halving. (* Word.W32.Width.Law.representation.nat0.fast.halving *)

(* Word.W32.Width.Law.representation.nat0.fast.halving.signed *)
Theorem signed
  : \forall (x : T),
      (represent.nat0.fast (halve.signed x)
        = Nat0.Fast.halve (represent.nat0.fast x)
          \add (bit.highest x \into \Nat0.Fast)
            \mul Nat0.Fast.halve (modulus \into \Nat0.Fast)).
Proof.
  intro x.
  leibniz (symm (halving &x)) in |- *.
  match &x with | introduction x3 x2 x1 x0 end.
  let y2 := Byte.prepend.bit (Byte.bit.lowest &x3) &x2.
  let y1 := Byte.prepend.bit (Byte.bit.lowest &x2) &x1.
  let y0 := Byte.prepend.bit (Byte.bit.lowest &x1) &x0.
  lemma same
    : halve.signed (Word.W32.introduction &x3 &x2 &x1 &x0)
      = Word.W32.introduction (Byte.prepend.bit (Byte.bit.highest &x3) &x3) &y2 &y1 &y0.
  {
    match &x3 with | a7 a6 a5 a4 a3 a2 a1 a0 end.
    match &x2 with | b7 b6 b5 b4 b3 b2 b1 b0 end.
    match &x1 with | c7 c6 c5 c4 c3 c2 c1 c0 end.
    match &x0 with | d7 d6 d5 d4 d3 d2 d1 d0 end.
    quod idem est.
  }
  lemma halved
    : halve (Word.W32.introduction &x3 &x2 &x1 &x0)
      = Word.W32.introduction (Byte.prepend.bit Bit.Zero &x3) &y2 &y1 &y0.
  {
    match &x3 with | a7 a6 a5 a4 a3 a2 a1 a0 end.
    match &x2 with | b7 b6 b5 b4 b3 b2 b1 b0 end.
    match &x1 with | c7 c6 c5 c4 c3 c2 c1 c0 end.
    match &x0 with | d7 d6 d5 d4 d3 d2 d1 d0 end.
    quod idem est.
  }
  leibniz
    -> &same,
    -> &halved
    in |- *.
  let proof s3 := Byte.Law.representation.nat0.fast.prepending (Byte.bit.highest &x3) &x3.
  let proof s2 := Byte.Law.conversion.nat0.fast.appending.additivity.propagation _ _ &y2 _ &s3.
  let proof s1 := Byte.Law.conversion.nat0.fast.appending.additivity.propagation _ _ &y1 _ &s2.
  let proof s0 := Byte.Law.conversion.nat0.fast.appending.additivity.propagation _ _ &y0 _ &s1.
  match &x3 with | a7 a6 a5 a4 a3 a2 a1 a0 end.
  match &a7 with | | end; ipso &s0.
Qed.

End halving. (* Word.W32.Width.Law.representation.nat0.fast.halving *)

End fast. (* Word.W32.Width.Law.representation.nat0.fast *)

End nat0. (* Word.W32.Width.Law.representation.nat0 *)

End representation. (* Word.W32.Width.Law.representation *)

Module interpretation. (* Word.W32.Width.Law.interpretation *)

Module bytes. (* Word.W32.Width.Law.interpretation.bytes *)

(* Word.W32.Width.Law.interpretation.bytes.section *)
Theorem section
  : \forall (e : Endian) (x : T), interpret.bytes e (represent.bytes e x) = Some x.
Proof.
  intros e x.
  match &x with | introduction x3 x2 x1 x0 end.
  match &e with | Little | Big end; quod idem est.
Qed.

End bytes. (* Word.W32.Width.Law.interpretation.bytes *)

Module nat0. (* Word.W32.Width.Law.interpretation.nat0 *)

Module fast. (* Word.W32.Width.Law.interpretation.nat0.fast *)

(* Word.W32.Width.Law.interpretation.nat0.fast.section *)
Theorem section
  : \forall (x : T), interpret.nat0.fast (represent.nat0.fast x) = x.
Proof.
  intro x.
  lemma injective
    : \forall (u : T) (v : T), represent.nat0.fast u = represent.nat0.fast v -> u = v.
  {
    intros u v e.
    match &u with | introduction u3 u2 u1 u0 end.
    match &v with | introduction v3 v2 v1 v0 end.
    unfold represent.nat0.fast, Word.W32.represent.nat0.fast in &e.
    match (Byte.Law.conversion.nat0.fast.appending.injectivity _ _ _ _&e) with | e1 q0 end.
    match (Byte.Law.conversion.nat0.fast.appending.injectivity _ _ _ _&e1) with | e2 q1 end.
    match (Byte.Law.conversion.nat0.fast.appending.injectivity _ _ _ _&e2) with | e3 q2 end.
    match (Byte.Law.conversion.nat0.fast.appending.injectivity _ _ _ _&e3) with | _ q3 end.
    leibniz
      -> &q0,
      -> &q1,
      -> &q2,
      -> &q3
      in |- *.
    quod idem est.
  }
  lemma small
    : \forall (m : \Nat0.Fast), (m < (modulus \into \Nat0.Fast) -> m \modulo modulus = m)%nat0_fast.
  {
    intros m h.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in &h |- *.
    ipso (Nat0.Law.modulo.identity _ _ &h).
  }
  lemma fixed
    : represent.nat0.fast (interpret.nat0.fast (represent.nat0.fast &x))
      = represent.nat0.fast &x.
  {
    leibniz
      -> (representation.nat0.fast.reduction (represent.nat0.fast &x)),
      -> (&small (represent.nat0.fast &x) (representation.nat0.fast.boundedness &x))
      in |- *.
    quod idem est.
  }
  ipso (&injective _ _ &fixed).
Qed.

End fast. (* Word.W32.Width.Law.interpretation.nat0.fast *)

End nat0. (* Word.W32.Width.Law.interpretation.nat0 *)

End interpretation. (* Word.W32.Width.Law.interpretation *)

Module rotation. (* Word.W32.Width.Law.rotation *)

Module left. (* Word.W32.Width.Law.rotation.left *)

Module once. (* Word.W32.Width.Law.rotation.left.once *)

(* Word.W32.Width.Law.rotation.left.once.inverse *)
Theorem inverse : \forall (x : W32), rotate.right.once (rotate.left.once x) = x.
Proof.
  intros x.
  match &x with | introduction b3 b2 b1 b0 end.
  match &b3 with | introduction p7 p6 p5 p4 p3 p2 p1 p0 end.
  match &b2 with | introduction q7 q6 q5 q4 q3 q2 q1 q0 end.
  match &b1 with | introduction r7 r6 r5 r4 r3 r2 r1 r0 end.
  match &b0 with | introduction s7 s6 s5 s4 s3 s2 s1 s0 end.
  quod idem est.
Qed.

End once. (* Word.W32.Width.Law.rotation.left.once *)

End left. (* Word.W32.Width.Law.rotation.left *)

Module right. (* Word.W32.Width.Law.rotation.right *)

Module once. (* Word.W32.Width.Law.rotation.right.once *)

(* Word.W32.Width.Law.rotation.right.once.inverse *)
Theorem inverse : \forall (x : W32), rotate.left.once (rotate.right.once x) = x.
Proof.
  intros x.
  match &x with | introduction b3 b2 b1 b0 end.
  match &b3 with | introduction p7 p6 p5 p4 p3 p2 p1 p0 end.
  match &b2 with | introduction q7 q6 q5 q4 q3 q2 q1 q0 end.
  match &b1 with | introduction r7 r6 r5 r4 r3 r2 r1 r0 end.
  match &b0 with | introduction s7 s6 s5 s4 s3 s2 s1 s0 end.
  quod idem est.
Qed.

End once. (* Word.W32.Width.Law.rotation.right.once *)

End right. (* Word.W32.Width.Law.rotation.right *)

End rotation. (* Word.W32.Width.Law.rotation *)

End Law. (* Word.W32.Width.Law *)

End Width. (* Word.W32.Width *)

Include Word.Model Width.

#[export]
Instance W32_comparable
  : Comparable T :=
  {| Setoid.Decidable.equal_to := equal_to
   ; Setoid.Decidable.reflection := Word.W32.Law.equality.reflection |}.

#[export]
Instance W32_hash
  : Hash T :=
  {| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

End W32. (* Word.W32 *)

#[export]
Abbreviation W32 := W32.T.

End Word. (* Word *)

#[export]
Existing Instance Word.W32.W32_and.
#[export]
Existing Instance Word.W32.W32_not.
#[export]
Existing Instance Word.W32.W32_or.
#[export]
Existing Instance Word.W32.W32_xor.
#[export]
Existing Instance Word.W32.W32_implies.
#[export]
Existing Instance Word.W32.W32_nand.
#[export]
Existing Instance Word.W32.W32_nimplies.
#[export]
Existing Instance Word.W32.W32_nor.
#[export]
Existing Instance Word.W32.W32_xnor.
#[export]
Existing Instance Word.W32.W32_comparable.
#[export]
Existing Instance Word.W32.W32_hash.

Export (notations) Word.W32.

(* A word is written in hexadecimal, most significant digit first, and
 * prints back the same way, in eight digits: [0x12345678%w32] has the most
 * significant byte [0x12] and the least significant [0x78].
 *)
#[global]
Number Notation Word.W32 Word.W32.interpret.numeral Word.W32.represent.numeral
  : principia_w32_scope.

#[global]
Bind Scope principia_w32_scope with Word.W32.

#[export]
Instance W32_and_monoid
  : Monoid (\and) (\not Word.W32.Zero) :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity :=
        {| Associative.associativity := Word.W32.Law.and.associativity |} |}
   ; Monoid.identity := Word.W32.Law.and.identity |}.

#[export]
Instance W32_or_monoid
  : Monoid (\or) Word.W32.Zero :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity :=
        {| Associative.associativity := Word.W32.Law.or.associativity |} |}
   ; Monoid.identity := Word.W32.Law.or.identity |}.

#[export]
Instance W32_xor_monoid
  : Monoid (\xor) Word.W32.Zero :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity :=
        {| Associative.associativity := Word.W32.Law.xor.associativity |} |}
   ; Monoid.identity := Word.W32.Law.xor.identity |}.

#[export]
Instance W32_and_commutative
  : Commutative (A := Word.W32) (\and) :=
  {| Commutative.commutativity := Word.W32.Law.and.commutativity |}.

#[export]
Instance W32_or_commutative
  : Commutative (A := Word.W32) (\or) :=
  {| Commutative.commutativity := Word.W32.Law.or.commutativity |}.

#[export]
Instance W32_xor_commutative
  : Commutative (A := Word.W32) (\xor) :=
  {| Commutative.commutativity := Word.W32.Law.xor.commutativity |}.

#[export]
Instance W32_and_idempotent
  : Idempotent (A := Word.W32) (\and) :=
  {| Idempotent.idempotence := Word.W32.Law.and.idempotence |}.

#[export]
Instance W32_or_idempotent
  : Idempotent (A := Word.W32) (\or) :=
  {| Idempotent.idempotence := Word.W32.Law.or.idempotence |}.

#[export]
Instance W32_xor_group
  : Group (\xor) Word.W32.Zero (\fun (x : Word.W32) . x) :=
  {| Group.monoid := W32_xor_monoid
   ; Group.inverse := Word.W32.Law.xor.inverse |}.

#[export]
Instance W32_xor_abelian_group
  : Group.Abelian (\xor) Word.W32.Zero (\fun (x : Word.W32) . x) :=
  {| Group.Abelian.group := W32_xor_group
   ; Group.Abelian.commutativity := W32_xor_commutative |}.

#[export]
Instance W32_ring
  : Ring
      (\xor) Word.W32.Zero (\fun (x : Word.W32) . x)
      (\and) (\not Word.W32.Zero) :=
  {| Ring.abelian_group := W32_xor_abelian_group
   ; Ring.monoid := W32_and_monoid
   ; Ring.distributivity :=
      {| Distributive.distributivity := Word.W32.Law.and.distributivity.over.xor |} |}.
