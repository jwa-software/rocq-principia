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

Module W16. (* Word.W16 *)

(* Sixteen bits as two bytes, the most significant first. A half word has
 * no byte order of its own; an order comes in only where it is laid out as
 * bytes, by [convert.into.bytes].
 *)
(* Word.W16.T *)
Inductive T : Type :=
  | introduction : Byte -> Byte -> T.

Abbreviation W16 := T.

Module byte. (* Word.W16.byte *)

(* The most significant byte. *)
(* Word.W16.byte.one *)
(* [W16 -> Byte] *)
Definition one := fun (x : W16) .
  match x with
  | Word.W16.introduction h _ => h
  end.

(* The least significant byte. *)
(* Word.W16.byte.zero *)
(* [W16 -> Byte] *)
Definition zero := fun (x : W16) .
  match x with
  | Word.W16.introduction _ l => l
  end.

End byte. (* Word.W16.byte *)

Module bit. (* Word.W16.bit *)

(* The most significant bit. *)
(* Word.W16.bit.highest *)
(* [W16 -> Bit] *)
Definition highest := fun (x : W16) .
  match x with
  | Word.W16.introduction x1 _ => Byte.bit.highest x1
  end.

End bit. (* Word.W16.bit *)

(* Word.W16.Zero *)
(* [W16] *)
Definition Zero := Word.W16.introduction Byte.Zero Byte.Zero.

(* The number of values, 65536 (2^16), written in binary digits. *)
(* Word.W16.modulus *)
(* [Nat.Fast] *)
Definition modulus := 10000000000000000%nat_fast.

(* Word.W16.flip *)
(* [W16 -> W16] *)
Definition flip := fun (x : W16) .
  Word.W16.introduction (Byte.flip (byte.one x)) (Byte.flip (byte.zero x)).

Notation "~. x" := (flip x) (only parsing)
  : principia_w16_scope.

(* Byte by byte. *)
(* Word.W16.and *)
(* [W16 -> W16 -> W16] *)
Definition and := fun (x : W16) (y : W16) .
  Word.W16.introduction
    (Byte.and (byte.one x) (byte.one y)) (Byte.and (byte.zero x) (byte.zero y)).

Notation "x &. y" := (and x y) (only parsing)
  : principia_w16_scope.

(* Word.W16.or *)
(* [W16 -> W16 -> W16] *)
Definition or := fun (x : W16) (y : W16) .
  Word.W16.introduction
    (Byte.or (byte.one x) (byte.one y)) (Byte.or (byte.zero x) (byte.zero y)).

Notation "x |. y" := (or x y) (only parsing)
  : principia_w16_scope.

(* Word.W16.xor *)
(* [W16 -> W16 -> W16] *)
Definition xor := fun (x : W16) (y : W16) .
  Word.W16.introduction
    (Byte.xor (byte.one x) (byte.one y)) (Byte.xor (byte.zero x) (byte.zero y)).

Notation "x ^. y" := (xor x y) (only parsing)
  : principia_w16_scope.

Module rotate. (* Word.W16.rotate *)

Module left. (* Word.W16.rotate.left *)

Module nat. (* Word.W16.rotate.left.nat *)

(* [k] places toward the most significant end, each bit leaving there coming
 * back at the other, read off the bits of [k]: [k :: 0] rotates by [k]
 * twice, [k :: 1] twice and then one place. The bit leaving the low byte at
 * its top enters the high byte at its bottom.
 *)
(* Word.W16.rotate.left.nat.fast *)
(* [W16 -> Nat.Fast -> W16] *)
Fixpoint fast (x : W16) (k : Nat.Fast) : W16 :=
  let place := fun (y : W16) .
    match y with
    | Word.W16.introduction
        (Byte.introduction y15 y14 y13 y12 y11 y10 y9 y8)
        (Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0) =>
        Word.W16.introduction
          (Byte.introduction y14 y13 y12 y11 y10 y9 y8 y7)
          (Byte.introduction y6 y5 y4 y3 y2 y1 y0 y15)
    end in
  match k with
  | Nat.Fast.Unity         => place x
  | Nat.Fast.AppendZero k' => fast (fast x k') k'
  | Nat.Fast.AppendOne k'  => place (fast (fast x k') k')
  end.

End nat. (* Word.W16.rotate.left.nat *)

End left. (* Word.W16.rotate.left *)

Module right. (* Word.W16.rotate.right *)

Module nat. (* Word.W16.rotate.right.nat *)

(* [k] places toward the least significant end, each bit leaving there
 * coming back at the other; [k :: 1] takes its one place first, the reverse
 * of [rotate.left.nat.fast], so that each undoes the other.
 *)
(* Word.W16.rotate.right.nat.fast *)
(* [W16 -> Nat.Fast -> W16] *)
Fixpoint fast (x : W16) (k : Nat.Fast) : W16 :=
  let place := fun (y : W16) .
    match y with
    | Word.W16.introduction
        (Byte.introduction y15 y14 y13 y12 y11 y10 y9 y8)
        (Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0) =>
        Word.W16.introduction
          (Byte.introduction y0 y15 y14 y13 y12 y11 y10 y9)
          (Byte.introduction y8 y7 y6 y5 y4 y3 y2 y1)
    end in
  match k with
  | Nat.Fast.Unity         => place x
  | Nat.Fast.AppendZero k' => fast (fast x k') k'
  | Nat.Fast.AppendOne k'  => fast (fast (place x) k') k'
  end.

End nat. (* Word.W16.rotate.right.nat *)

End right. (* Word.W16.rotate.right *)

(* A rotation by sixteen places gives the word back, so [k] is taken modulo
 * sixteen, [10000] in binary digits, first.
 *)
(* Word.W16.rotate.left *)
(* [W16 -> Nat0.Fast -> W16] *)
Definition left := fun (x : W16) (k : Nat0.Fast) .
  match (k %. 10000%nat_fast)%nat0_fast with
  | Nat0.Fast.Zero       => x
  | Nat0.Fast.Positive n => left.nat.fast x n
  end.

(* As [rotate.left], [k] taken modulo sixteen first. *)
(* Word.W16.rotate.right *)
(* [W16 -> Nat0.Fast -> W16] *)
Definition right := fun (x : W16) (k : Nat0.Fast) .
  match (k %. 10000%nat_fast)%nat0_fast with
  | Nat0.Fast.Zero       => x
  | Nat0.Fast.Positive n => right.nat.fast x n
  end.

End rotate. (* Word.W16.rotate *)

(* One place toward the most significant end, a [0] coming in at the other. *)
(* Word.W16.double *)
(* [W16 -> W16] *)
Definition double := fun (x : W16) .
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
Definition halve := fun (x : W16) .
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
Definition signed := fun (x : W16) .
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
Definition digit := fun (x : Option W16) (d3 : Bit) (d2 : Bit) (d1 : Bit) (d0 : Bit) .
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

Module convert. (* Word.W16.convert *)

Module into. (* Word.W16.convert.into *)

Module nat0. (* Word.W16.convert.into.nat0 *)

(* The bits read as a number in base two, the most significant first, from 0
 * to 65535.
 *)
(* Word.W16.convert.into.nat0.fast *)
(* [W16 -> Nat0.Fast] *)
Definition fast := fun (x : W16) .
  match x with
  | Word.W16.introduction x1 x0 =>
      Byte.append.nat0.fast (Byte.append.nat0.fast Nat0.Fast.Zero x1) x0
  end.

End nat0. (* Word.W16.convert.into.nat0 *)

(* The two bytes as the order [e] lays them out: the least significant first
 * when it is little-endian, the most significant first when it is big.
 *)
(* Word.W16.convert.into.bytes *)
(* [Endian -> W16 -> List Byte] *)
Definition bytes := fun (e : Endian) (x : W16) .
  match e with
  | Endian.Little => List.Cons (byte.zero x) (List.Cons (byte.one x) List.Nil)
  | Endian.Big    => List.Cons (byte.one x) (List.Cons (byte.zero x) List.Nil)
  end.

(* [x] as a literal of four hexadecimal digits, the high byte's first. *)
(* Word.W16.convert.into.numeral *)
(* [W16 -> Literal.Unsigned] *)
Definition numeral := fun (x : W16) .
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

End into. (* Word.W16.convert.into *)

Module from. (* Word.W16.convert.from *)

Module nat0. (* Word.W16.convert.from.nat0 *)

(* The lowest sixteen bits of [n]. *)
(* Word.W16.convert.from.nat0.fast *)
(* [Nat0.Fast -> W16] *)
Definition fast := fun (n : Nat0.Fast) .
  (let s0 := Byte.split.nat0.fast n in
   let s1 := Byte.split.nat0.fast (pi_2 s0) in
   Word.W16.introduction (pi_1 s1) (pi_1 s0))%prod.

End nat0. (* Word.W16.convert.from.nat0 *)

(* The half word the bytes of [l] spell in the order [e], or [None] for a
 * list of any length but two.
 *)
(* Word.W16.convert.from.bytes *)
(* [Endian -> List Byte -> Option W16] *)
Definition bytes := fun (e : Endian) (l : List Byte) .
  match e, l with
  | Endian.Little, List.Cons l0 (List.Cons h0 List.Nil) => Some (Word.W16.introduction h0 l0)
  | Endian.Big,    List.Cons h0 (List.Cons l0 List.Nil) => Some (Word.W16.introduction h0 l0)
  | _,             _                                    => None
  end.

(* [x] with the hexadecimal digits [h] appended, most significant first. *)
(* Word.W16.convert.from.hex *)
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
(* Word.W16.convert.from.numeral *)
(* [Literal.Unsigned -> Option W16] *)
Definition numeral := fun (u : Literal.Unsigned) .
  match u with
  | Literal.Unsigned.DEC _     => None
  | Literal.Unsigned.HEX h => convert.from.hex (Some Zero) h
  end.

End from. (* Word.W16.convert.from *)

End convert. (* Word.W16.convert *)

(* The same bytes in the same places. *)
(* Word.W16.equal_to *)
(* [W16 -> W16 -> Bool] *)
Definition equal_to := fun (x : W16) (y : W16) .
  List.equal_to Byte.equal_to (convert.into.bytes Endian.Big x) (convert.into.bytes Endian.Big y).

Local Open Scope principia_w16_scope.

Module rotation. (* Word.W16.rotation *)

Module left. (* Word.W16.rotation.left *)

(* Word.W16.rotation.left.period *)
Theorem period : forall (x : W16), rotate.left x 10000%nat0_fast = x.
Proof.
  intros x.
  quod idem est.
Qed.

(* Word.W16.rotation.left.inverse *)
Theorem inverse
  : forall (x : W16) (k : Nat0.Fast), rotate.right (rotate.left x k) k = x.
Proof.
  lemma placed
    : forall (y : W16),
        rotate.right.nat.fast (rotate.left.nat.fast y Nat.Fast.Unity) Nat.Fast.Unity = y.
  {
    intros y.
    match &y with | introduction b1 b0 end.
    match &b1 with | introduction p7 p6 p5 p4 p3 p2 p1 p0 end.
    match &b0 with | introduction q7 q6 q5 q4 q3 q2 q1 q0 end.
    quod idem est.
  }
  lemma undone
    : forall (n : Nat.Fast) (y : W16), rotate.right.nat.fast (rotate.left.nat.fast y n) n = y.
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
  match ((&k %. 10000%nat_fast)%nat0_fast) with | Zero | Positive n end.
  - quod idem est.
  - ipso (&undone &n &x).
Qed.

End left. (* Word.W16.rotation.left *)

Module right. (* Word.W16.rotation.right *)

(* Word.W16.rotation.right.period *)
Theorem period : forall (x : W16), rotate.right x 10000%nat0_fast = x.
Proof.
  intros x.
  quod idem est.
Qed.

(* Word.W16.rotation.right.inverse *)
Theorem inverse
  : forall (x : W16) (k : Nat0.Fast), rotate.left (rotate.right x k) k = x.
Proof.
  lemma placed
    : forall (y : W16),
        rotate.left.nat.fast (rotate.right.nat.fast y Nat.Fast.Unity) Nat.Fast.Unity = y.
  {
    intros y.
    match &y with | introduction b1 b0 end.
    match &b1 with | introduction p7 p6 p5 p4 p3 p2 p1 p0 end.
    match &b0 with | introduction q7 q6 q5 q4 q3 q2 q1 q0 end.
    quod idem est.
  }
  lemma undone
    : forall (n : Nat.Fast) (y : W16), rotate.left.nat.fast (rotate.right.nat.fast y n) n = y.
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
  match ((&k %. 10000%nat_fast)%nat0_fast) with | Zero | Positive n end.
  - quod idem est.
  - ipso (&undone &n &x).
Qed.

End right. (* Word.W16.rotation.right *)

End rotation. (* Word.W16.rotation *)

(* [W16] as a [Word.Width]: its operations, each tied to the bytes by
 * computation, and its rotation laws above. [Word.Laws] gives the laws of
 * the operations from these.
 *)
Module Width <: Word.Width. (* Word.W16.Width *)

(* Word.W16.Width.T *)
Definition T := T.
(* Word.W16.Width.bits *)
Definition bits := 10000%nat_fast.
(* Word.W16.Width.modulus *)
Definition modulus := modulus.

Module modulus. (* Word.W16.Width.modulus *)

(* Word.W16.Width.modulus.specification *)
Theorem specification
  : Nat0.Fast.Positive modulus = Nat0.Fast.shift.left 1%nat0_fast (Nat0.Fast.Positive bits).
Proof.
  quod idem est.
Qed.

End modulus. (* Word.W16.Width.modulus *)

(* Word.W16.Width.Zero *)
Definition Zero := Zero.
(* Word.W16.Width.flip *)
Definition flip := flip.
(* Word.W16.Width.and *)
Definition and := and.
(* Word.W16.Width.or *)
Definition or := or.
(* Word.W16.Width.xor *)
Definition xor := xor.

Module bit. (* Word.W16.Width.bit *)

(* Word.W16.Width.bit.highest *)
Definition highest := bit.highest.

End bit. (* Word.W16.Width.bit *)

Module rotate. (* Word.W16.Width.rotate *)

(* Word.W16.Width.rotate.left *)
Definition left := rotate.left.
(* Word.W16.Width.rotate.right *)
Definition right := rotate.right.

End rotate. (* Word.W16.Width.rotate *)

(* Word.W16.Width.double *)
Definition double := double.
(* Word.W16.Width.halve *)
Definition halve := halve.

Module halve. (* Word.W16.Width.halve *)

(* Word.W16.Width.halve.signed *)
Definition signed := halve.signed.

End halve. (* Word.W16.Width.halve *)

Module convert. (* Word.W16.Width.convert *)

Module into. (* Word.W16.Width.convert.into *)

(* Word.W16.Width.convert.into.bytes *)
Definition bytes := convert.into.bytes.

Module nat0. (* Word.W16.Width.convert.into.nat0 *)

(* Word.W16.Width.convert.into.nat0.fast *)
Definition fast := convert.into.nat0.fast.

End nat0. (* Word.W16.Width.convert.into.nat0 *)

End into. (* Word.W16.Width.convert.into *)

Module from. (* Word.W16.Width.convert.from *)

(* Word.W16.Width.convert.from.bytes *)
Definition bytes := convert.from.bytes.

Module nat0. (* Word.W16.Width.convert.from.nat0 *)

(* Word.W16.Width.convert.from.nat0.fast *)
Definition fast := convert.from.nat0.fast.

End nat0. (* Word.W16.Width.convert.from.nat0 *)

End from. (* Word.W16.Width.convert.from *)

End convert. (* Word.W16.Width.convert *)

(* Word.W16.Width.equal_to *)
Definition equal_to := equal_to.

Module conversion. (* Word.W16.Width.conversion *)

Module bytes. (* Word.W16.Width.conversion.bytes *)

(* Word.W16.Width.conversion.bytes.section *)
Theorem section
  : forall (e : Endian) (x : T), convert.from.bytes e (convert.into.bytes e x) = Some x.
Proof.
  intros e x.
  match &x with | introduction x1 x0 end.
  match &e with | Little | Big end; quod idem est.
Qed.

(* Word.W16.Width.conversion.bytes.zero *)
Theorem zero
  : forall (e : Endian) (x : T),
      convert.into.bytes e Zero = List.map (fun (b : Byte) . Byte.Zero) (convert.into.bytes e x).
Proof.
  intros e x.
  match &x with | introduction x1 x0 end.
  match &e with | Little | Big end; quod idem est.
Qed.

(* Word.W16.Width.conversion.bytes.flipping *)
Theorem flipping
  : forall (e : Endian) (x : T),
      convert.into.bytes e (flip x) = List.map Byte.flip (convert.into.bytes e x).
Proof.
  intros e x.
  match &x with | introduction x1 x0 end.
  match &e with | Little | Big end; quod idem est.
Qed.

(* Word.W16.Width.conversion.bytes.conjunction *)
Theorem conjunction
  : forall (e : Endian) (x : T) (y : T),
      convert.into.bytes e (and x y)
      = List.zip.with' Byte.and (convert.into.bytes e x) (convert.into.bytes e y).
Proof.
  intros e x y.
  match &x with | introduction x1 x0 end.
  match &y with | introduction y1 y0 end.
  match &e with | Little | Big end; quod idem est.
Qed.

(* Word.W16.Width.conversion.bytes.disjunction *)
Theorem disjunction
  : forall (e : Endian) (x : T) (y : T),
      convert.into.bytes e (or x y)
      = List.zip.with' Byte.or (convert.into.bytes e x) (convert.into.bytes e y).
Proof.
  intros e x y.
  match &x with | introduction x1 x0 end.
  match &y with | introduction y1 y0 end.
  match &e with | Little | Big end; quod idem est.
Qed.

(* Word.W16.Width.conversion.bytes.sejunction *)
Theorem sejunction
  : forall (e : Endian) (x : T) (y : T),
      convert.into.bytes e (xor x y)
      = List.zip.with' Byte.xor (convert.into.bytes e x) (convert.into.bytes e y).
Proof.
  intros e x y.
  match &x with | introduction x1 x0 end.
  match &y with | introduction y1 y0 end.
  match &e with | Little | Big end; quod idem est.
Qed.

(* Word.W16.Width.conversion.bytes.equality *)
Theorem equality
  : forall (x : T) (y : T),
      equal_to x y
      = List.equal_to Byte.equal_to
          (convert.into.bytes Endian.Big x) (convert.into.bytes Endian.Big y).
Proof.
  intros x y.
  quod idem est.
Qed.

End bytes. (* Word.W16.Width.conversion.bytes *)

Module nat0. (* Word.W16.Width.conversion.nat0 *)

Module fast. (* Word.W16.Width.conversion.nat0.fast *)

(* Word.W16.Width.conversion.nat0.fast.boundedness *)
Theorem boundedness
  : forall (x : T), (convert.into.nat0.fast x < Nat0.Fast.Positive modulus)%nat0_fast.
Proof.
  intro x.
  match &x with | introduction x1 x0 end.
  lemma unity : (0 < 1)%nat0_fast.
  {
    simpl Nat0.Fast.LessThan in |- *.
    exists Nat.Fast.Unity.
    quod idem est.
  }
  ipso
    (Byte.conversion.nat0.fast.boundedness.propagation _ _ &x0
      (Byte.conversion.nat0.fast.boundedness.propagation _ _ &x1 &unity)).
Qed.

(* Word.W16.Width.conversion.nat0.fast.reduction *)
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
  ipso (&step &n Byte.modulus _ (Byte.conversion.nat0.fast.reduction &r0)).
Qed.

(* Word.W16.Width.conversion.nat0.fast.section *)
Theorem section
  : forall (x : T), convert.from.nat0.fast (convert.into.nat0.fast x) = x.
Proof.
  intro x.
  lemma injective
    : forall (u : T) (v : T), convert.into.nat0.fast u = convert.into.nat0.fast v -> u = v.
  {
    intros u v e.
    match &u with | introduction u1 u0 end.
    match &v with | introduction v1 v0 end.
    simpl convert.into.nat0.fast, Word.W16.convert.into.nat0.fast in &e.
    match (Byte.conversion.nat0.fast.appending.injectivity _ _ _ _&e) with | e1 q0 end.
    match (Byte.conversion.nat0.fast.appending.injectivity _ _ _ _&e1) with | _ q1 end.
    leibniz &q0, &q1 in |- *.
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

(* Word.W16.Width.conversion.nat0.fast.zero *)
Theorem zero : convert.into.nat0.fast Zero = 0%nat0_fast.
Proof.
  quod idem est.
Qed.

(* Word.W16.Width.conversion.nat0.fast.doubling *)
Theorem doubling
  : forall (x : T),
      (convert.into.nat0.fast (double x) = (10 * convert.into.nat0.fast x) %. modulus)%nat0_fast.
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
  leibniz &same, (&twice (convert.into.nat0.fast (Word.W16.introduction &x1 &x0))) in |- *.
  let k0 := Nat.Fast.Unity.
  let k1 := (&k0 * Byte.modulus)%nat_fast.
  let a1 := Byte.append.nat0.fast Nat0.Fast.Zero &x1.
  ipso
    (Byte.conversion.nat0.fast.doubling.propagation &a1 &x0 Bit.Zero _ &k1
      (Byte.conversion.nat0.fast.doubling.propagation
        Nat0.Fast.Zero &x1 (Byte.bit.highest &x0) _ &k0
        (&unit
          (Nat0.Fast.append.bit
            (Bit.convert.into.bool (Byte.bit.highest &x1)) Nat0.Fast.Zero)))).
Qed.

(* Word.W16.Width.conversion.nat0.fast.halving *)
Theorem halving
  : forall (x : T),
      convert.into.nat0.fast (halve x) = Nat0.Fast.halve (convert.into.nat0.fast x).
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
    (Byte.conversion.nat0.fast.halving.propagation Nat0.Fast.Zero &x1 &x0 _
      (symm (Byte.conversion.nat0.fast.appending.halving Nat0.Fast.Zero &x1))).
Qed.

Module highest. (* Word.W16.Width.conversion.nat0.fast.highest *)

(* Word.W16.Width.conversion.nat0.fast.highest.clear *)
Theorem clear
  : forall (x : T),
      bit.highest x = Bit.Zero ->
      (convert.into.nat0.fast x < Nat0.Fast.halve (Nat0.Fast.Positive modulus))%nat0_fast.
Proof.
  intros x h.
  match &x with | introduction x1 x0 end.
  ipso
    (Byte.conversion.nat0.fast.boundedness.propagation _ _ &x0
      (Byte.conversion.nat0.fast.highest.clear &x1 &h)).
Qed.

(* Word.W16.Width.conversion.nat0.fast.highest.set *)
Theorem set
  : forall (x : T),
      bit.highest x = Bit.One ->
      (Nat0.Fast.halve (Nat0.Fast.Positive modulus) <= convert.into.nat0.fast x)%nat0_fast.
Proof.
  intros x h.
  match &x with | introduction x1 x0 end.
  ipso
    (Byte.conversion.nat0.fast.boundedness.lower.propagation _ _ &x0
      (Byte.conversion.nat0.fast.highest.set &x1 &h)).
Qed.

End highest. (* Word.W16.Width.conversion.nat0.fast.highest *)

Module halving. (* Word.W16.Width.conversion.nat0.fast.halving *)

(* Word.W16.Width.conversion.nat0.fast.halving.signed *)
Theorem signed
  : forall (x : T),
      (convert.into.nat0.fast (halve.signed x)
        = Nat0.Fast.halve (convert.into.nat0.fast x)
          + Bit.convert.into.nat0.fast (bit.highest x)
            * Nat0.Fast.halve (Nat0.Fast.Positive modulus))%nat0_fast.
Proof.
  intro x.
  leibniz <- (halving &x) in |- *.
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
  leibniz &same, &halved in |- *.
  let proof s1 := Byte.conversion.nat0.fast.prepending (Byte.bit.highest &x1) &x1.
  let proof s0
    := Byte.conversion.nat0.fast.appending.additivity.propagation
         _ _ (Byte.prepend.bit (Byte.bit.lowest &x1) &x0) _ &s1.
  match &x1 with | a7 a6 a5 a4 a3 a2 a1 a0 end.
  match &a7 with | | end; ipso &s0.
Qed.

End halving. (* Word.W16.Width.conversion.nat0.fast.halving *)

End fast. (* Word.W16.Width.conversion.nat0.fast *)

End nat0. (* Word.W16.Width.conversion.nat0 *)

End conversion. (* Word.W16.Width.conversion *)

Module rotation. (* Word.W16.Width.rotation *)

Module left. (* Word.W16.Width.rotation.left *)

(* Word.W16.Width.rotation.left.period *)
Definition period := Word.W16.rotation.left.period.
(* Word.W16.Width.rotation.left.inverse *)
Definition inverse := Word.W16.rotation.left.inverse.

End left. (* Word.W16.Width.rotation.left *)

Module right. (* Word.W16.Width.rotation.right *)

(* Word.W16.Width.rotation.right.period *)
Definition period := Word.W16.rotation.right.period.
(* Word.W16.Width.rotation.right.inverse *)
Definition inverse := Word.W16.rotation.right.inverse.

End right. (* Word.W16.Width.rotation.right *)

End rotation. (* Word.W16.Width.rotation *)

End Width. (* Word.W16.Width *)

Include Word.Laws Width.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Word.W16.equality.reflection) :: known ().

Instance W16_comparable
  : Comparable T :=
  {| Comparable.equal_to := equal_to
   ; Comparable.reflection := equality.reflection |}.

End W16. (* Word.W16 *)

Abbreviation W16 := W16.T.

End Word. (* Word *)

Existing Instance Word.W16.W16_comparable.

Export (notations) Word.W16.

(* A half word is written in hexadecimal, most significant digit first, and
 * prints back the same way, in four digits: [0x1234%w16] has the high byte
 * [0x12] and the low byte [0x34].
 *)
Number Notation Word.W16.T Word.W16.convert.from.numeral Word.W16.convert.into.numeral
  : principia_w16_scope.

Bind Scope principia_w16_scope with Word.W16.T.
