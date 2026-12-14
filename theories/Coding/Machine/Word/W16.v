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

Module W16. (* Word.W16 *)

(* Sixteen bits as two bytes, the most significant first. A half word has
 * no byte order of its own; an order comes in only where it is laid out as
 * bytes, by [represent.bytes].
 *)
(* Word.W16.T *)
Inductive T : \Universe :=
  | introduction : Byte -> Byte -> T.

#[export]
Abbreviation W16 := T.

Module byte. (* Word.W16.byte *)

(* The most significant byte. *)
(* Word.W16.byte.one *)
(* [W16 -> Byte] *)
Definition one := \fun (x : W16) .
  match x with
  | Word.W16.introduction h _ => h
  end.

(* The least significant byte. *)
(* Word.W16.byte.zero *)
(* [W16 -> Byte] *)
Definition zero := \fun (x : W16) .
  match x with
  | Word.W16.introduction _ l => l
  end.

End byte. (* Word.W16.byte *)

Module bit. (* Word.W16.bit *)

(* The most significant bit. *)
(* Word.W16.bit.highest *)
(* [W16 -> Bit] *)
Definition highest := \fun (x : W16) .
  match x with
  | Word.W16.introduction x1 _ => Byte.bit.highest x1
  end.

End bit. (* Word.W16.bit *)

(* Word.W16.Zero *)
(* [W16] *)
Definition Zero := Word.W16.introduction Byte.Zero Byte.Zero.

(* The number of values, 65536 (2^16), written in binary digits. *)
(* Word.W16.modulus *)
(* [\Nat.Fast] *)
Definition modulus := 10000000000000000%nat_fast.

(* Word.W16.not *)
(* [W16 -> W16] *)
Definition not := \fun (x : W16) .
  Word.W16.introduction (\not (byte.one x)) (\not (byte.zero x)).

#[export]
Instance W16_not
  : Not W16 W16 :=
  {| Not.not := not |}.

(* Byte by byte. *)
(* Word.W16.and *)
(* [W16 -> W16 -> W16] *)
Definition and := \fun (x : W16) (y : W16) .
  Word.W16.introduction
    ((byte.one x) \and (byte.one y)) ((byte.zero x) \and (byte.zero y)).

#[export]
Instance W16_and
  : And W16 W16 W16 :=
  {| And.and := and |}.

(* Word.W16.or *)
(* [W16 -> W16 -> W16] *)
Definition or := \fun (x : W16) (y : W16) .
  Word.W16.introduction
    ((byte.one x) \or (byte.one y)) ((byte.zero x) \or (byte.zero y)).

#[export]
Instance W16_or
  : Or W16 W16 W16 :=
  {| Or.or := or |}.

(* Word.W16.xor *)
(* [W16 -> W16 -> W16] *)
Definition xor := \fun (x : W16) (y : W16) .
  Word.W16.introduction
    ((byte.one x) \xor (byte.one y)) ((byte.zero x) \xor (byte.zero y)).

#[export]
Instance W16_xor
  : Xor W16 W16 W16 :=
  {| Xor.xor := xor |}.

(* The other gates, bit by bit, by their meaning. *)
(* Word.W16.nand *)
(* [W16 -> W16 -> W16] *)
Definition nand := \fun (x : W16) (y : W16) . \not (x \and y).

#[export]
Instance W16_nand
  : Nand W16 W16 W16 :=
  {| Nand.nand := nand |}.

(* Word.W16.nor *)
(* [W16 -> W16 -> W16] *)
Definition nor := \fun (x : W16) (y : W16) . \not (x \or y).

#[export]
Instance W16_nor
  : Nor W16 W16 W16 :=
  {| Nor.nor := nor |}.

(* Word.W16.xnor *)
(* [W16 -> W16 -> W16] *)
Definition xnor := \fun (x : W16) (y : W16) . \not (x \xor y).

#[export]
Instance W16_xnor
  : Xnor W16 W16 W16 :=
  {| Xnor.xnor := xnor |}.

(* Word.W16.implies *)
(* [W16 -> W16 -> W16] *)
Definition implies := \fun (x : W16) (y : W16) . (\not x) \or y.

#[export]
Instance W16_implies
  : Implies W16 W16 W16 :=
  {| Implies.implies := implies |}.

(* Word.W16.nimplies *)
(* [W16 -> W16 -> W16] *)
Definition nimplies := \fun (x : W16) (y : W16) . x \and (\not y).

#[export]
Instance W16_nimplies
  : Nimplies W16 W16 W16 :=
  {| Nimplies.nimplies := nimplies |}.

(* One place toward the most significant end, a [0] coming in at the other. *)
(* Word.W16.double *)
(* [W16 -> W16] *)
Definition double := \fun (x : W16) .
  match x with
  | Word.W16.introduction
      (Byte.introduction y15 y14 y13 y12 y11 y10 y9 y8)
      (Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0) =>
      Word.W16.introduction
        (Byte.introduction y14 y13 y12 y11 y10 y9 y8 y7)
        (Byte.introduction y6 y5 y4 y3 y2 y1 y0 0)
  end.

(* One place toward the least significant end, a [0] coming in at the other. *)
(* Word.W16.halve *)
(* [W16 -> W16] *)
Definition halve := \fun (x : W16) .
  match x with
  | Word.W16.introduction
      (Byte.introduction y15 y14 y13 y12 y11 y10 y9 y8)
      (Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0) =>
      Word.W16.introduction
        (Byte.introduction 0 y15 y14 y13 y12 y11 y10 y9)
        (Byte.introduction y8 y7 y6 y5 y4 y3 y2 y1)
  end.

Module halve. (* Word.W16.halve *)

(* One place toward the least significant end, the most significant bit kept
 * where it is.
 *)
(* Word.W16.halve.signed *)
(* [W16 -> W16] *)
Definition signed := \fun (x : W16) .
  match x with
  | Word.W16.introduction
      (Byte.introduction y15 y14 y13 y12 y11 y10 y9 y8)
      (Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0) =>
      Word.W16.introduction
        (Byte.introduction y15 y15 y14 y13 y12 y11 y10 y9)
        (Byte.introduction y8 y7 y6 y5 y4 y3 y2 y1)
  end.

End halve. (* Word.W16.halve *)

Module append. (* Word.W16.append *)

(* [x] with the four bits of a hexadecimal digit shifted in at the least
 * significant end, or [None] when that would push a 1 out at the other, so
 * that a literal past four significant digits is refused.
 *)
(* Word.W16.append.digit *)
(* [Option W16 -> Bit -> Bit -> Bit -> Bit -> Option W16] *)
Definition digit := \fun (x : Option W16) (d3 : Bit) (d2 : Bit) (d1 : Bit) (d0 : Bit) .
  match x with
  | Some
      (Word.W16.introduction
        (Byte.introduction 0 0 0 0 x11 x10 x9 x8)
        (Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0)) =>
      Some
        (Word.W16.introduction
          (Byte.introduction x11 x10 x9 x8 x7 x6 x5 x4)
          (Byte.introduction x3 x2 x1 x0 d3 d2 d1 d0))
  | _ => None
  end.

End append. (* Word.W16.append *)

Module represent. (* Word.W16.represent *)

Module nat0. (* Word.W16.represent.nat0 *)

(* The bits read as a number in base two, the most significant first, from 0
 * to 65535.
 *)
(* Word.W16.represent.nat0.fast *)
(* [W16 -> \Nat0.Fast] *)
Definition fast := \fun (x : W16) .
  match x with
  | Word.W16.introduction x1 x0 =>
      Byte.append.nat0.fast (Byte.append.nat0.fast Nat0.Fast.Zero x1) x0
  end.

End nat0. (* Word.W16.represent.nat0 *)

(* The two bytes as the order [e] lays them out: the least significant first
 * when it is little-endian, the most significant first when it is big.
 *)
(* Word.W16.represent.bytes *)
(* [Endian -> W16 -> \List[Byte]] *)
Definition bytes := \fun (e : Endian) (x : W16) .
  match e with
  | Endian.Little => List.Cons (byte.zero x) (List.Cons (byte.one x) List.Nil)
  | Endian.Big    => List.Cons (byte.one x) (List.Cons (byte.zero x) List.Nil)
  end.

(* [x] as a literal of four hexadecimal digits, the high byte's first. *)
(* Word.W16.represent.numeral *)
(* [W16 -> Literal.Unsigned] *)
Definition numeral := \fun (x : W16) .
  match x with
  | Word.W16.introduction
      (Byte.introduction x15 x14 x13 x12 x11 x10 x9 x8)
      (Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0) =>
      Literal.Unsigned.HEX
        (Byte.digit.hex x15 x14 x13 x12
          (Byte.digit.hex x11 x10 x9 x8
            (Byte.digit.hex x7 x6 x5 x4
              (Byte.digit.hex x3 x2 x1 x0 Literal.HEX.Unsigned.End))))
  end.

End represent. (* Word.W16.represent *)

Module interpret. (* Word.W16.interpret *)

Module nat0. (* Word.W16.interpret.nat0 *)

(* The lowest sixteen bits of [n]. *)
(* Word.W16.interpret.nat0.fast *)
(* [\Nat0.Fast -> W16] *)
Definition fast := \fun (n : \Nat0.Fast) .
  (let s0 := Byte.split.nat0.fast n in
  let s1 := Byte.split.nat0.fast (\pi_2 s0) in
  Word.W16.introduction (\pi_1 s1) (\pi_1 s0)).

End nat0. (* Word.W16.interpret.nat0 *)

(* The half word the bytes of [l] spell in the order [e], or [None] for a
 * list of any length but two.
 *)
(* Word.W16.interpret.bytes *)
(* [Endian -> \List[Byte] -> Option W16] *)
Definition bytes := \fun (e : Endian) (l : \List[Byte]) .
  match e, l with
  | Endian.Little, List.Cons l0 (List.Cons h0 List.Nil) => Some (Word.W16.introduction h0 l0)
  | Endian.Big,    List.Cons h0 (List.Cons l0 List.Nil) => Some (Word.W16.introduction h0 l0)
  | _,             _                                    => None
  end.

(* [x] with the hexadecimal digits [h] appended, most significant first. *)
(* Word.W16.interpret.hex *)
(* [Option W16 -> Literal.HEX.Unsigned -> Option W16] *)
Fixpoint hex (x : Option W16) (h : Literal.HEX.Unsigned) : Option W16 :=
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
 * refused, since a half word is bits and not a number.
 *)
(* Word.W16.interpret.numeral *)
(* [Literal.Unsigned -> Option W16] *)
Definition numeral := \fun (u : Literal.Unsigned) .
  match u with
  | Literal.Unsigned.DEC _     => None
  | Literal.Unsigned.HEX h => interpret.hex (Some Zero) h
  end.

End interpret. (* Word.W16.interpret *)

(* The same bytes in the same places. *)
(* Word.W16.equal_to *)
(* [W16 -> W16 -> \Bool] *)
Definition equal_to := \fun (x : W16) (y : W16) .
  List.equal_to Byte.equal_to (represent.bytes Endian.Big x) (represent.bytes Endian.Big y).

Module hash. (* Word.W16.hash *)

(* [x] read into a hasher as its bytes, the most significant first, each by
 * [Byte.hash.absorb]. Every value gives sixteen bits, so those of one never
 * begin another's.
 *)
(* Word.W16.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> W16 -> S -> S] *)
Definition absorb := \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} (x : W16) (s : S) .
  List.fold.left (\fun (t : S) (b : Byte) . Byte.hash.absorb b t) s
    (represent.bytes Endian.Big x).

End hash. (* Word.W16.hash *)

#[local]
Open Scope principia_w16_scope.

(* [W16] as a [Word.Width]: its operations, each tied to the bytes by
 * computation. [Word.Model] gives the laws of the operations from these.
 *)
Module Width <: Word.Width. (* Word.W16.Width *)

(* Word.W16.Width.T *)
Definition T := T.
(* Word.W16.Width.bits *)
Definition bits := 10000%nat_fast.
(* Word.W16.Width.modulus *)
Definition modulus := modulus.

(* Word.W16.Width.Zero *)
Definition Zero := Zero.
(* Word.W16.Width.not *)
Definition not := not.
(* Word.W16.Width.Not_instance *)
Definition Not_instance := W16_not.
(* Word.W16.Width.and *)
Definition and := and.
(* Word.W16.Width.And_instance *)
Definition And_instance := W16_and.
(* Word.W16.Width.or *)
Definition or := or.
(* Word.W16.Width.Or_instance *)
Definition Or_instance := W16_or.
(* Word.W16.Width.xor *)
Definition xor := xor.
(* Word.W16.Width.Xor_instance *)
Definition Xor_instance := W16_xor.
(* Word.W16.Width.Nand_instance *)
Definition Nand_instance := W16_nand.
(* Word.W16.Width.Nor_instance *)
Definition Nor_instance := W16_nor.
(* Word.W16.Width.Xnor_instance *)
Definition Xnor_instance := W16_xnor.
(* Word.W16.Width.Implies_instance *)
Definition Implies_instance := W16_implies.
(* Word.W16.Width.Nimplies_instance *)
Definition Nimplies_instance := W16_nimplies.

Module bit. (* Word.W16.Width.bit *)

(* Word.W16.Width.bit.highest *)
Definition highest := bit.highest.

End bit. (* Word.W16.Width.bit *)

Module rotate. (* Word.W16.Width.rotate *)

Module left. (* Word.W16.Width.rotate.left *)

(* The bit leaving the low byte at its top enters the high byte at its
 * bottom.
 *)
(* Word.W16.Width.rotate.left.once *)
(* [W16 -> W16] *)
Definition once := \fun (x : W16) .
  match x with
  | Word.W16.introduction
      (Byte.introduction y15 y14 y13 y12 y11 y10 y9 y8)
      (Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0) =>
      Word.W16.introduction
        (Byte.introduction y14 y13 y12 y11 y10 y9 y8 y7)
        (Byte.introduction y6 y5 y4 y3 y2 y1 y0 y15)
  end.

End left. (* Word.W16.Width.rotate.left *)

Module right. (* Word.W16.Width.rotate.right *)

(* Word.W16.Width.rotate.right.once *)
(* [W16 -> W16] *)
Definition once := \fun (x : W16) .
  match x with
  | Word.W16.introduction
      (Byte.introduction y15 y14 y13 y12 y11 y10 y9 y8)
      (Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0) =>
      Word.W16.introduction
        (Byte.introduction y0 y15 y14 y13 y12 y11 y10 y9)
        (Byte.introduction y8 y7 y6 y5 y4 y3 y2 y1)
  end.

End right. (* Word.W16.Width.rotate.right *)

End rotate. (* Word.W16.Width.rotate *)

(* Word.W16.Width.double *)
Definition double := double.
(* Word.W16.Width.halve *)
Definition halve := halve.

Module halve. (* Word.W16.Width.halve *)

(* Word.W16.Width.halve.signed *)
Definition signed := halve.signed.

End halve. (* Word.W16.Width.halve *)

Module represent. (* Word.W16.Width.represent *)

(* Word.W16.Width.represent.bytes *)
Definition bytes := represent.bytes.

Module nat0. (* Word.W16.Width.represent.nat0 *)

(* Word.W16.Width.represent.nat0.fast *)
Definition fast := represent.nat0.fast.

End nat0. (* Word.W16.Width.represent.nat0 *)

End represent. (* Word.W16.Width.represent *)

Module interpret. (* Word.W16.Width.interpret *)

(* Word.W16.Width.interpret.bytes *)
Definition bytes := interpret.bytes.

Module nat0. (* Word.W16.Width.interpret.nat0 *)

(* Word.W16.Width.interpret.nat0.fast *)
Definition fast := interpret.nat0.fast.

End nat0. (* Word.W16.Width.interpret.nat0 *)

End interpret. (* Word.W16.Width.interpret *)

(* Word.W16.Width.equal_to *)
Definition equal_to := equal_to.

Module Law. (* Word.W16.Width.Law *)

Module not. (* Word.W16.Width.Law.not *)

(* Word.W16.Width.Law.not.specification *)
Theorem specification : \forall (x : T), \not x = not x.
Proof.
  intros x.
  quod idem est.
Qed.

End not. (* Word.W16.Width.Law.not *)

Module and. (* Word.W16.Width.Law.and *)

(* Word.W16.Width.Law.and.specification *)
Theorem specification : \forall (x : T) (y : T), x \and y = and x y.
Proof.
  intros x y.
  quod idem est.
Qed.

End and. (* Word.W16.Width.Law.and *)

Module or. (* Word.W16.Width.Law.or *)

(* Word.W16.Width.Law.or.specification *)
Theorem specification : \forall (x : T) (y : T), x \or y = or x y.
Proof.
  intros x y.
  quod idem est.
Qed.

End or. (* Word.W16.Width.Law.or *)

Module xor. (* Word.W16.Width.Law.xor *)

(* Word.W16.Width.Law.xor.specification *)
Theorem specification : \forall (x : T) (y : T), x \xor y = xor x y.
Proof.
  intros x y.
  quod idem est.
Qed.

End xor. (* Word.W16.Width.Law.xor *)

Module nand. (* Word.W16.Width.Law.nand *)

(* Word.W16.Width.Law.nand.specification *)
Theorem specification : \forall (x : T) (y : T), x \nand y = \not (x \and y).
Proof.
  intros x y.
  quod idem est.
Qed.

End nand. (* Word.W16.Width.Law.nand *)

Module nor. (* Word.W16.Width.Law.nor *)

(* Word.W16.Width.Law.nor.specification *)
Theorem specification : \forall (x : T) (y : T), x \nor y = \not (x \or y).
Proof.
  intros x y.
  quod idem est.
Qed.

End nor. (* Word.W16.Width.Law.nor *)

Module xnor. (* Word.W16.Width.Law.xnor *)

(* Word.W16.Width.Law.xnor.specification *)
Theorem specification : \forall (x : T) (y : T), x \xnor y = \not (x \xor y).
Proof.
  intros x y.
  quod idem est.
Qed.

End xnor. (* Word.W16.Width.Law.xnor *)

Module implies. (* Word.W16.Width.Law.implies *)

(* Word.W16.Width.Law.implies.specification *)
Theorem specification : \forall (x : T) (y : T), x \implies y = (\not x) \or y.
Proof.
  intros x y.
  quod idem est.
Qed.

End implies. (* Word.W16.Width.Law.implies *)

Module nimplies. (* Word.W16.Width.Law.nimplies *)

(* Word.W16.Width.Law.nimplies.specification *)
Theorem specification : \forall (x : T) (y : T), x \nimplies y = x \and (\not y).
Proof.
  intros x y.
  quod idem est.
Qed.

End nimplies. (* Word.W16.Width.Law.nimplies *)

Module modulus. (* Word.W16.Width.Law.modulus *)

(* Word.W16.Width.Law.modulus.specification *)
Theorem specification
  : (modulus \into \Nat0.Fast) = Nat0.Fast.shift.left 1%nat0_fast (bits \into \Nat0.Fast).
Proof.
  quod idem est.
Qed.

End modulus. (* Word.W16.Width.Law.modulus *)

Module representation. (* Word.W16.Width.Law.representation *)

Module bytes. (* Word.W16.Width.Law.representation.bytes *)

(* Word.W16.Width.Law.representation.bytes.zero *)
Theorem zero
  : \forall (e : Endian) (x : T),
      represent.bytes e Zero = (\fun (b : Byte) . Byte.Zero) \map (represent.bytes e x).
Proof.
  intros e x.
  match &x with | introduction x1 x0 end.
  match &e with | Little | Big end; quod idem est.
Qed.

(* Word.W16.Width.Law.representation.bytes.not *)
Theorem not
  : \forall (e : Endian) (x : T),
      represent.bytes e (not x) = (\not) \map (represent.bytes e x).
Proof.
  intros e x.
  match &x with | introduction x1 x0 end.
  match &e with | Little | Big end; quod idem est.
Qed.

(* Word.W16.Width.Law.representation.bytes.and *)
Theorem and
  : \forall (e : Endian) (x : T) (y : T),
      represent.bytes e (and x y)
      = List.zip.avec (\and) (represent.bytes e x) (represent.bytes e y).
Proof.
  intros e x y.
  match &x with | introduction x1 x0 end.
  match &y with | introduction y1 y0 end.
  match &e with | Little | Big end; quod idem est.
Qed.

(* Word.W16.Width.Law.representation.bytes.or *)
Theorem or
  : \forall (e : Endian) (x : T) (y : T),
      represent.bytes e (or x y)
      = List.zip.avec (\or) (represent.bytes e x) (represent.bytes e y).
Proof.
  intros e x y.
  match &x with | introduction x1 x0 end.
  match &y with | introduction y1 y0 end.
  match &e with | Little | Big end; quod idem est.
Qed.

(* Word.W16.Width.Law.representation.bytes.xor *)
Theorem xor
  : \forall (e : Endian) (x : T) (y : T),
      represent.bytes e (xor x y)
      = List.zip.avec (\xor) (represent.bytes e x) (represent.bytes e y).
Proof.
  intros e x y.
  match &x with | introduction x1 x0 end.
  match &y with | introduction y1 y0 end.
  match &e with | Little | Big end; quod idem est.
Qed.

(* Word.W16.Width.Law.representation.bytes.equality *)
Theorem equality
  : \forall (x : T) (y : T),
      equal_to x y
      = List.equal_to Byte.equal_to
          (represent.bytes Endian.Big x) (represent.bytes Endian.Big y).
Proof.
  intros x y.
  quod idem est.
Qed.

End bytes. (* Word.W16.Width.Law.representation.bytes *)

Module nat0. (* Word.W16.Width.Law.representation.nat0 *)

Module fast. (* Word.W16.Width.Law.representation.nat0.fast *)

(* Word.W16.Width.Law.representation.nat0.fast.boundedness *)
Theorem boundedness
  : \forall (x : T), (represent.nat0.fast x < (modulus \into \Nat0.Fast))%nat0_fast.
Proof.
  intro x.
  match &x with | introduction x1 x0 end.
  lemma unity : (0 < 1)%nat0_fast.
  {
    unfold Nat0.Fast.LessThan in |- *.
    exists Nat.Fast.Unity.
    quod idem est.
  }
  ipso
    (Byte.Law.conversion.nat0.fast.boundedness.propagation _ _ &x0
      (Byte.Law.conversion.nat0.fast.boundedness.propagation _ _ &x1 &unity)).
Qed.

(* Word.W16.Width.Law.representation.nat0.fast.reduction *)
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
  ipso (&step &n Byte.modulus _ (Byte.Law.representation.nat0.fast.reduction &r0)).
Qed.

(* Word.W16.Width.Law.representation.nat0.fast.zero *)
Theorem zero : represent.nat0.fast Zero = 0%nat0_fast.
Proof.
  quod idem est.
Qed.

(* Word.W16.Width.Law.representation.nat0.fast.doubling *)
Theorem doubling
  : \forall (x : T),
      (represent.nat0.fast (double x)
      = (10 \mul represent.nat0.fast x) \modulo modulus)%nat0_fast.
Proof.
  intro x.
  match &x with | introduction x1 x0 end.
  lemma same
    : double (Word.W16.introduction &x1 &x0)
      = Word.W16.introduction
          (Byte.append.bit (Byte.bit.highest &x0) &x1) (Byte.append.bit Bit.Zero &x0).
  {
    match &x1 with | a7 a6 a5 a4 a3 a2 a1 a0 end.
    match &x0 with | b7 b6 b5 b4 b3 b2 b1 b0 end.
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
    -> (&twice (represent.nat0.fast (Word.W16.introduction &x1 &x0)))
    in |- *.
  let k0 := Nat.Fast.Unity.
  let k1 := (&k0 \mul Byte.modulus).
  let a1 := Byte.append.nat0.fast Nat0.Fast.Zero &x1.
  ipso
    (Byte.Law.conversion.nat0.fast.doubling.propagation &a1 &x0 Bit.Zero _ &k1
      (Byte.Law.conversion.nat0.fast.doubling.propagation
        Nat0.Fast.Zero &x1 (Byte.bit.highest &x0) _ &k0
        (&unit
          (Nat0.Fast.append.bit
            (Bit.represent.bool (Byte.bit.highest &x1)) Nat0.Fast.Zero)))).
Qed.

(* Word.W16.Width.Law.representation.nat0.fast.halving *)
Theorem halving
  : \forall (x : T),
      represent.nat0.fast (halve x) = Nat0.Fast.halve (represent.nat0.fast x).
Proof.
  intro x.
  match &x with | introduction x1 x0 end.
  lemma same
    : halve (Word.W16.introduction &x1 &x0)
      = Word.W16.introduction
          (Byte.prepend.bit Bit.Zero &x1) (Byte.prepend.bit (Byte.bit.lowest &x1) &x0).
  {
    match &x1 with | a7 a6 a5 a4 a3 a2 a1 a0 end.
    match &x0 with | b7 b6 b5 b4 b3 b2 b1 b0 end.
    quod idem est.
  }
  leibniz &same in |- *.
  ipso
    (Byte.Law.conversion.nat0.fast.halving.propagation Nat0.Fast.Zero &x1 &x0 _
      (symm (Byte.Law.interpretation.nat0.fast.appending.halving Nat0.Fast.Zero &x1))).
Qed.

Module highest. (* Word.W16.Width.Law.representation.nat0.fast.highest *)

(* Word.W16.Width.Law.representation.nat0.fast.highest.clear *)
Theorem clear
  : \forall (x : T),
      bit.highest x = Bit.Zero ->
      (represent.nat0.fast x < Nat0.Fast.halve (modulus \into \Nat0.Fast))%nat0_fast.
Proof.
  intros x h.
  match &x with | introduction x1 x0 end.
  ipso
    (Byte.Law.conversion.nat0.fast.boundedness.propagation _ _ &x0
      (Byte.Law.representation.nat0.fast.highest.clear &x1 &h)).
Qed.

(* Word.W16.Width.Law.representation.nat0.fast.highest.set *)
Theorem set
  : \forall (x : T),
      bit.highest x = Bit.One ->
      (Nat0.Fast.halve (modulus \into \Nat0.Fast) <= represent.nat0.fast x)%nat0_fast.
Proof.
  intros x h.
  match &x with | introduction x1 x0 end.
  ipso
    (Byte.Law.conversion.nat0.fast.boundedness.lower.propagation _ _ &x0
      (Byte.Law.representation.nat0.fast.highest.set &x1 &h)).
Qed.

End highest. (* Word.W16.Width.Law.representation.nat0.fast.highest *)

Module halving. (* Word.W16.Width.Law.representation.nat0.fast.halving *)

(* Word.W16.Width.Law.representation.nat0.fast.halving.signed *)
Theorem signed
  : \forall (x : T),
      (represent.nat0.fast (halve.signed x)
        = Nat0.Fast.halve (represent.nat0.fast x)
          \add (bit.highest x \into \Nat0.Fast)
            \mul Nat0.Fast.halve (modulus \into \Nat0.Fast)).
Proof.
  intro x.
  leibniz (symm (halving &x)) in |- *.
  match &x with | introduction x1 x0 end.
  lemma same
    : halve.signed (Word.W16.introduction &x1 &x0)
      = Word.W16.introduction
          (Byte.prepend.bit (Byte.bit.highest &x1) &x1)
          (Byte.prepend.bit (Byte.bit.lowest &x1) &x0).
  {
    match &x1 with | a7 a6 a5 a4 a3 a2 a1 a0 end.
    match &x0 with | b7 b6 b5 b4 b3 b2 b1 b0 end.
    quod idem est.
  }
  lemma halved
    : halve (Word.W16.introduction &x1 &x0)
      = Word.W16.introduction
          (Byte.prepend.bit Bit.Zero &x1) (Byte.prepend.bit (Byte.bit.lowest &x1) &x0).
  {
    match &x1 with | a7 a6 a5 a4 a3 a2 a1 a0 end.
    match &x0 with | b7 b6 b5 b4 b3 b2 b1 b0 end.
    quod idem est.
  }
  leibniz
    -> &same,
    -> &halved
    in |- *.
  let proof s1 := Byte.Law.representation.nat0.fast.prepending (Byte.bit.highest &x1) &x1.
  let proof s0
    := Byte.Law.conversion.nat0.fast.appending.additivity.propagation
        _ _ (Byte.prepend.bit (Byte.bit.lowest &x1) &x0) _ &s1.
  match &x1 with | a7 a6 a5 a4 a3 a2 a1 a0 end.
  match &a7 with | | end; ipso &s0.
Qed.

End halving. (* Word.W16.Width.Law.representation.nat0.fast.halving *)

End fast. (* Word.W16.Width.Law.representation.nat0.fast *)

End nat0. (* Word.W16.Width.Law.representation.nat0 *)

End representation. (* Word.W16.Width.Law.representation *)

Module interpretation. (* Word.W16.Width.Law.interpretation *)

Module bytes. (* Word.W16.Width.Law.interpretation.bytes *)

(* Word.W16.Width.Law.interpretation.bytes.section *)
Theorem section
  : \forall (e : Endian) (x : T), interpret.bytes e (represent.bytes e x) = Some x.
Proof.
  intros e x.
  match &x with | introduction x1 x0 end.
  match &e with | Little | Big end; quod idem est.
Qed.

End bytes. (* Word.W16.Width.Law.interpretation.bytes *)

Module nat0. (* Word.W16.Width.Law.interpretation.nat0 *)

Module fast. (* Word.W16.Width.Law.interpretation.nat0.fast *)

(* Word.W16.Width.Law.interpretation.nat0.fast.section *)
Theorem section
  : \forall (x : T), interpret.nat0.fast (represent.nat0.fast x) = x.
Proof.
  intro x.
  lemma injective
    : \forall (u : T) (v : T), represent.nat0.fast u = represent.nat0.fast v -> u = v.
  {
    intros u v e.
    match &u with | introduction u1 u0 end.
    match &v with | introduction v1 v0 end.
    unfold represent.nat0.fast, Word.W16.represent.nat0.fast in &e.
    match (Byte.Law.conversion.nat0.fast.appending.injectivity _ _ _ _&e) with | e1 q0 end.
    match (Byte.Law.conversion.nat0.fast.appending.injectivity _ _ _ _&e1) with | _ q1 end.
    leibniz
      -> &q0,
      -> &q1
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

End fast. (* Word.W16.Width.Law.interpretation.nat0.fast *)

End nat0. (* Word.W16.Width.Law.interpretation.nat0 *)

End interpretation. (* Word.W16.Width.Law.interpretation *)

Module rotation. (* Word.W16.Width.Law.rotation *)

Module left. (* Word.W16.Width.Law.rotation.left *)

Module once. (* Word.W16.Width.Law.rotation.left.once *)

(* Word.W16.Width.Law.rotation.left.once.inverse *)
Theorem inverse : \forall (x : W16), rotate.right.once (rotate.left.once x) = x.
Proof.
  intros x.
  match &x with | introduction b1 b0 end.
  match &b1 with | introduction p7 p6 p5 p4 p3 p2 p1 p0 end.
  match &b0 with | introduction q7 q6 q5 q4 q3 q2 q1 q0 end.
  quod idem est.
Qed.

End once. (* Word.W16.Width.Law.rotation.left.once *)

End left. (* Word.W16.Width.Law.rotation.left *)

Module right. (* Word.W16.Width.Law.rotation.right *)

Module once. (* Word.W16.Width.Law.rotation.right.once *)

(* Word.W16.Width.Law.rotation.right.once.inverse *)
Theorem inverse : \forall (x : W16), rotate.left.once (rotate.right.once x) = x.
Proof.
  intros x.
  match &x with | introduction b1 b0 end.
  match &b1 with | introduction p7 p6 p5 p4 p3 p2 p1 p0 end.
  match &b0 with | introduction q7 q6 q5 q4 q3 q2 q1 q0 end.
  quod idem est.
Qed.

End once. (* Word.W16.Width.Law.rotation.right.once *)

End right. (* Word.W16.Width.Law.rotation.right *)

End rotation. (* Word.W16.Width.Law.rotation *)

End Law. (* Word.W16.Width.Law *)

End Width. (* Word.W16.Width *)

Include Word.Model Width.

#[export]
Instance W16_comparable
  : Comparable T :=
  {| Setoid.Decidable.equal_to := equal_to
   ; Setoid.Decidable.reflection := Word.W16.Law.equality.reflection |}.

#[export]
Instance W16_hash
  : Hash T :=
  {| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

End W16. (* Word.W16 *)

#[export]
Abbreviation W16 := W16.T.

End Word. (* Word *)

#[export]
Existing Instance Word.W16.W16_and.
#[export]
Existing Instance Word.W16.W16_not.
#[export]
Existing Instance Word.W16.W16_or.
#[export]
Existing Instance Word.W16.W16_xor.
#[export]
Existing Instance Word.W16.W16_implies.
#[export]
Existing Instance Word.W16.W16_nand.
#[export]
Existing Instance Word.W16.W16_nimplies.
#[export]
Existing Instance Word.W16.W16_nor.
#[export]
Existing Instance Word.W16.W16_xnor.
#[export]
Existing Instance Word.W16.W16_comparable.
#[export]
Existing Instance Word.W16.W16_hash.

Export (notations) Word.W16.

(* A half word is written in hexadecimal, most significant digit first, and
 * prints back the same way, in four digits: [0x1234%w16] has the high byte
 * [0x12] and the low byte [0x34].
 *)
#[global]
Number Notation Word.W16 Word.W16.interpret.numeral Word.W16.represent.numeral
  : principia_w16_scope.

#[global]
Bind Scope principia_w16_scope with Word.W16.

#[export]
Instance W16_and_monoid
  : Monoid (\and) (\not Word.W16.Zero) :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity :=
          {| Associative.associativity := Word.W16.Law.and.associativity |} |}
   ; Monoid.identity := Word.W16.Law.and.identity |}.

#[export]
Instance W16_or_monoid
  : Monoid (\or) Word.W16.Zero :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity :=
          {| Associative.associativity := Word.W16.Law.or.associativity |} |}
   ; Monoid.identity := Word.W16.Law.or.identity |}.

#[export]
Instance W16_xor_monoid
  : Monoid (\xor) Word.W16.Zero :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity :=
          {| Associative.associativity := Word.W16.Law.xor.associativity |} |}
   ; Monoid.identity := Word.W16.Law.xor.identity |}.

#[export]
Instance W16_and_commutative
  : Commutative (A := Word.W16) (\and) :=
  {| Commutative.commutativity := Word.W16.Law.and.commutativity |}.

#[export]
Instance W16_or_commutative
  : Commutative (A := Word.W16) (\or) :=
  {| Commutative.commutativity := Word.W16.Law.or.commutativity |}.

#[export]
Instance W16_xor_commutative
  : Commutative (A := Word.W16) (\xor) :=
  {| Commutative.commutativity := Word.W16.Law.xor.commutativity |}.

#[export]
Instance W16_and_idempotent
  : Idempotent (A := Word.W16) (\and) :=
  {| Idempotent.idempotence := Word.W16.Law.and.idempotence |}.

#[export]
Instance W16_or_idempotent
  : Idempotent (A := Word.W16) (\or) :=
  {| Idempotent.idempotence := Word.W16.Law.or.idempotence |}.

#[export]
Instance W16_xor_group
  : Group (\xor) Word.W16.Zero (\fun (x : Word.W16) . x) :=
  {| Group.monoid := W16_xor_monoid
   ; Group.inverse := Word.W16.Law.xor.inverse |}.

#[export]
Instance W16_xor_abelian_group
  : Group.Abelian (\xor) Word.W16.Zero (\fun (x : Word.W16) . x) :=
  {| Group.Abelian.group := W16_xor_group
   ; Group.Abelian.commutativity := W16_xor_commutative |}.

#[export]
Instance W16_ring
  : Ring
      (\xor) Word.W16.Zero (\fun (x : Word.W16) . x)
      (\and) (\not Word.W16.Zero) :=
  {| Ring.abelian_group := W16_xor_abelian_group
   ; Ring.monoid := W16_and_monoid
   ; Ring.distributivity :=
        {| Distributive.distributivity := Word.W16.Law.and.distributivity.over.xor |} |}.
