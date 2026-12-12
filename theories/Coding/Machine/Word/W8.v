(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Coding.Machine.Bit.
From Principia Require Import Coding.Machine.Byte.
From Principia Require Import Coding.Machine.Endian.
From Principia Require Import Coding.Machine.Word.
From Principia Require Import Core.All.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat.Fast.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Number.Nat0.Fast.
From Principia Require Import Types.Typeclass.Add.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Implies.
From Principia Require Import Types.Typeclass.Modulo.
From Principia Require Import Types.Typeclass.Mul.
From Principia Require Import Types.Typeclass.Nand.
From Principia Require Import Types.Typeclass.Nimplies.
From Principia Require Import Types.Typeclass.Nor.
From Principia Require Import Types.Typeclass.Not.
From Principia Require Import Types.Typeclass.Or.
From Principia Require Import Types.Typeclass.Xnor.
From Principia Require Import Types.Typeclass.Xor.

Module Word. (* Word *)

Module W8. (* Word.W8 *)

(* Eight bits as a word, beside [Word.W16] to [Word.W128]. Its values are
 * those of [Byte], and every operation that [Byte] has keeps its name here.
 *)
(* Word.W8.T *)
#[export]
Abbreviation T := Byte.T.

#[export]
Abbreviation W8 := T.

(* Word.W8.Zero *)
#[export]
Abbreviation Zero := Byte.Zero.

(* Word.W8.modulus *)
#[export]
Abbreviation modulus := Byte.modulus.

(* Word.W8.not *)
#[export]
Abbreviation not := Byte.not.

(* Word.W8.and *)
#[export]
Abbreviation and := Byte.and.

(* Word.W8.or *)
#[export]
Abbreviation or := Byte.or.

(* Word.W8.xor *)
#[export]
Abbreviation xor := Byte.xor.

Module bit := Byte.bit. (* Word.W8.bit *)

(* One place toward the most significant end, a [0] coming in at the other. *)
(* Word.W8.double *)
(* [W8 -> W8] *)
Definition double := \fun (x : W8) . Byte.append.bit Bit.Zero x.

(* One place toward the least significant end, a [0] coming in at the other. *)
(* Word.W8.halve *)
(* [W8 -> W8] *)
Definition halve := \fun (x : W8) . Byte.prepend.bit Bit.Zero x.

Module halve. (* Word.W8.halve *)

(* One place toward the least significant end, the most significant bit kept
 * where it is.
 *)
(* Word.W8.halve.signed *)
(* [W8 -> W8] *)
Definition signed := \fun (x : W8) . Byte.prepend.bit (Byte.bit.highest x) x.

End halve. (* Word.W8.halve *)

Module convert. (* Word.W8.convert *)

Module into. (* Word.W8.convert.into *)

Module nat0 := Byte.convert.into.nat0. (* Word.W8.convert.into.nat0 *)

(* The one byte, which every order lays out alike. *)
(* Word.W8.convert.into.bytes *)
(* [Endian -> W8 -> \List[Byte]] *)
Definition bytes := \fun (e : Endian) (x : W8) . List.Cons x List.Nil.

End into. (* Word.W8.convert.into *)

Module from. (* Word.W8.convert.from *)

Module nat0 := Byte.convert.from.nat0. (* Word.W8.convert.from.nat0 *)

(* The byte of [l], or [None] for a list of any length but one. *)
(* Word.W8.convert.from.bytes *)
(* [Endian -> \List[Byte] -> Option W8] *)
Definition bytes := \fun (e : Endian) (l : \List[Byte]) .
  match l with
  | List.Cons x List.Nil => Some x
  | _                    => None
  end.

End from. (* Word.W8.convert.from *)

End convert. (* Word.W8.convert *)

(* Word.W8.equal_to *)
#[export]
Abbreviation equal_to := Byte.equal_to.

(* [W8] as a [Word.Width]: its operations, each tied to its byte by
 * computation. [Word.Model] gives the laws of the operations from these.
 *)
Module Width <: Word.Width. (* Word.W8.Width *)

(* Word.W8.Width.T *)
Definition T := T.
(* Word.W8.Width.bits *)
Definition bits := 1000%nat_fast.
(* Word.W8.Width.modulus *)
Definition modulus := modulus.

(* Word.W8.Width.Zero *)
Definition Zero := Zero.
(* Word.W8.Width.not *)
Definition not := not.
(* Word.W8.Width.Not_instance *)
Definition Not_instance := Byte.Byte_not.
(* Word.W8.Width.and *)
Definition and := and.
(* Word.W8.Width.And_instance *)
Definition And_instance := Byte.Byte_and.
(* Word.W8.Width.or *)
Definition or := or.
(* Word.W8.Width.Or_instance *)
Definition Or_instance := Byte.Byte_or.
(* Word.W8.Width.xor *)
Definition xor := xor.
(* Word.W8.Width.Xor_instance *)
Definition Xor_instance := Byte.Byte_xor.
(* Word.W8.Width.Nand_instance *)
Definition Nand_instance := Byte.Byte_nand.
(* Word.W8.Width.Nor_instance *)
Definition Nor_instance := Byte.Byte_nor.
(* Word.W8.Width.Xnor_instance *)
Definition Xnor_instance := Byte.Byte_xnor.
(* Word.W8.Width.Implies_instance *)
Definition Implies_instance := Byte.Byte_implies.
(* Word.W8.Width.Nimplies_instance *)
Definition Nimplies_instance := Byte.Byte_nimplies.

Module bit. (* Word.W8.Width.bit *)

(* Word.W8.Width.bit.highest *)
Definition highest := bit.highest.

End bit. (* Word.W8.Width.bit *)

Module rotate. (* Word.W8.Width.rotate *)

Module left. (* Word.W8.Width.rotate.left *)

(* Word.W8.Width.rotate.left.once *)
(* [W8 -> W8] *)
Definition once := \fun (x : W8) .
  match x with
  | Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0 =>
      Byte.introduction y6 y5 y4 y3 y2 y1 y0 y7
  end.

End left. (* Word.W8.Width.rotate.left *)

Module right. (* Word.W8.Width.rotate.right *)

(* Word.W8.Width.rotate.right.once *)
(* [W8 -> W8] *)
Definition once := \fun (x : W8) .
  match x with
  | Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0 =>
      Byte.introduction y0 y7 y6 y5 y4 y3 y2 y1
  end.

End right. (* Word.W8.Width.rotate.right *)

End rotate. (* Word.W8.Width.rotate *)

(* Word.W8.Width.double *)
Definition double := double.
(* Word.W8.Width.halve *)
Definition halve := halve.

Module halve. (* Word.W8.Width.halve *)

(* Word.W8.Width.halve.signed *)
Definition signed := halve.signed.

End halve. (* Word.W8.Width.halve *)

Module convert. (* Word.W8.Width.convert *)

Module into. (* Word.W8.Width.convert.into *)

(* Word.W8.Width.convert.into.bytes *)
Definition bytes := convert.into.bytes.

Module nat0. (* Word.W8.Width.convert.into.nat0 *)

(* Word.W8.Width.convert.into.nat0.fast *)
Definition fast := convert.into.nat0.fast.

End nat0. (* Word.W8.Width.convert.into.nat0 *)

End into. (* Word.W8.Width.convert.into *)

Module from. (* Word.W8.Width.convert.from *)

(* Word.W8.Width.convert.from.bytes *)
Definition bytes := convert.from.bytes.

Module nat0. (* Word.W8.Width.convert.from.nat0 *)

(* Word.W8.Width.convert.from.nat0.fast *)
Definition fast := convert.from.nat0.fast.

End nat0. (* Word.W8.Width.convert.from.nat0 *)

End from. (* Word.W8.Width.convert.from *)

End convert. (* Word.W8.Width.convert *)

(* Word.W8.Width.equal_to *)
Definition equal_to := equal_to.

Module Law. (* Word.W8.Width.Law *)

Module not. (* Word.W8.Width.Law.not *)

(* Word.W8.Width.Law.not.specification *)
Theorem specification : \forall (x : T), \not x = not x.
Proof.
  intros x.
  quod idem est.
Qed.

End not. (* Word.W8.Width.Law.not *)

Module and. (* Word.W8.Width.Law.and *)

(* Word.W8.Width.Law.and.specification *)
Theorem specification : \forall (x : T) (y : T), x \and y = and x y.
Proof.
  intros x y.
  quod idem est.
Qed.

End and. (* Word.W8.Width.Law.and *)

Module or. (* Word.W8.Width.Law.or *)

(* Word.W8.Width.Law.or.specification *)
Theorem specification : \forall (x : T) (y : T), x \or y = or x y.
Proof.
  intros x y.
  quod idem est.
Qed.

End or. (* Word.W8.Width.Law.or *)

Module xor. (* Word.W8.Width.Law.xor *)

(* Word.W8.Width.Law.xor.specification *)
Theorem specification : \forall (x : T) (y : T), x \xor y = xor x y.
Proof.
  intros x y.
  quod idem est.
Qed.

End xor. (* Word.W8.Width.Law.xor *)

Module nand. (* Word.W8.Width.Law.nand *)

(* Word.W8.Width.Law.nand.specification *)
Theorem specification : \forall (x : T) (y : T), x \nand y = \not (x \and y).
Proof.
  intros x y.
  quod idem est.
Qed.

End nand. (* Word.W8.Width.Law.nand *)

Module nor. (* Word.W8.Width.Law.nor *)

(* Word.W8.Width.Law.nor.specification *)
Theorem specification : \forall (x : T) (y : T), x \nor y = \not (x \or y).
Proof.
  intros x y.
  quod idem est.
Qed.

End nor. (* Word.W8.Width.Law.nor *)

Module xnor. (* Word.W8.Width.Law.xnor *)

(* Word.W8.Width.Law.xnor.specification *)
Theorem specification : \forall (x : T) (y : T), x \xnor y = \not (x \xor y).
Proof.
  intros x y.
  quod idem est.
Qed.

End xnor. (* Word.W8.Width.Law.xnor *)

Module implies. (* Word.W8.Width.Law.implies *)

(* Word.W8.Width.Law.implies.specification *)
Theorem specification : \forall (x : T) (y : T), x \implies y = (\not x) \or y.
Proof.
  intros x y.
  quod idem est.
Qed.

End implies. (* Word.W8.Width.Law.implies *)

Module nimplies. (* Word.W8.Width.Law.nimplies *)

(* Word.W8.Width.Law.nimplies.specification *)
Theorem specification : \forall (x : T) (y : T), x \nimplies y = x \and (\not y).
Proof.
  intros x y.
  quod idem est.
Qed.

End nimplies. (* Word.W8.Width.Law.nimplies *)

Module modulus. (* Word.W8.Width.Law.modulus *)

(* Word.W8.Width.Law.modulus.specification *)
Theorem specification
  : Nat0.Fast.Positive modulus = Nat0.Fast.shift.left 1%nat0_fast (Nat0.Fast.Positive bits).
Proof.
  quod idem est.
Qed.

End modulus. (* Word.W8.Width.Law.modulus *)

Module conversion. (* Word.W8.Width.Law.conversion *)

Module bytes. (* Word.W8.Width.Law.conversion.bytes *)

(* Word.W8.Width.Law.conversion.bytes.section *)
Theorem section
  : \forall (e : Endian) (x : T), convert.from.bytes e (convert.into.bytes e x) = Some x.
Proof.
  intros e x.
  quod idem est.
Qed.

(* Word.W8.Width.Law.conversion.bytes.zero *)
Theorem zero
  : \forall (e : Endian) (x : T),
      convert.into.bytes e Zero = (\fun (b : Byte) . Byte.Zero) \map (convert.into.bytes e x).
Proof.
  intros e x.
  quod idem est.
Qed.

(* Word.W8.Width.Law.conversion.bytes.not *)
Theorem not
  : \forall (e : Endian) (x : T),
      convert.into.bytes e (not x) = (\not) \map (convert.into.bytes e x).
Proof.
  intros e x.
  quod idem est.
Qed.

(* Word.W8.Width.Law.conversion.bytes.and *)
Theorem and
  : \forall (e : Endian) (x : T) (y : T),
      convert.into.bytes e (and x y)
      = List.zip.with' (\and) (convert.into.bytes e x) (convert.into.bytes e y).
Proof.
  intros e x y.
  quod idem est.
Qed.

(* Word.W8.Width.Law.conversion.bytes.or *)
Theorem or
  : \forall (e : Endian) (x : T) (y : T),
      convert.into.bytes e (or x y)
      = List.zip.with' (\or) (convert.into.bytes e x) (convert.into.bytes e y).
Proof.
  intros e x y.
  quod idem est.
Qed.

(* Word.W8.Width.Law.conversion.bytes.xor *)
Theorem xor
  : \forall (e : Endian) (x : T) (y : T),
      convert.into.bytes e (xor x y)
      = List.zip.with' (\xor) (convert.into.bytes e x) (convert.into.bytes e y).
Proof.
  intros e x y.
  quod idem est.
Qed.

(* Word.W8.Width.Law.conversion.bytes.equality *)
Theorem equality
  : \forall (x : T) (y : T),
      equal_to x y
      = List.equal_to Byte.equal_to
          (convert.into.bytes Endian.Big x) (convert.into.bytes Endian.Big y).
Proof.
  intros x y.
  match (Bool.Law.and.identity (Byte.equal_to &x &y)) with | _ right end.
  ipso &right.
Qed.

End bytes. (* Word.W8.Width.Law.conversion.bytes *)

Module nat0. (* Word.W8.Width.Law.conversion.nat0 *)

Module fast. (* Word.W8.Width.Law.conversion.nat0.fast *)

(* Word.W8.Width.Law.conversion.nat0.fast.boundedness *)
Theorem boundedness
  : \forall (x : T), (convert.into.nat0.fast x < Nat0.Fast.Positive modulus)%nat0_fast.
Proof.
  intro x.
  ipso (Byte.Law.conversion.nat0.fast.boundedness &x).
Qed.

(* Word.W8.Width.Law.conversion.nat0.fast.reduction *)
Theorem reduction
  : \forall (n : \Nat0.Fast),
      convert.into.nat0.fast (convert.from.nat0.fast n) = (n \modulo modulus).
Proof.
  intro n.
  ipso (Byte.Law.conversion.nat0.fast.reduction &n).
Qed.

(* Word.W8.Width.Law.conversion.nat0.fast.section *)
Theorem section
  : \forall (x : T), convert.from.nat0.fast (convert.into.nat0.fast x) = x.
Proof.
  intro x.
  ipso (Byte.Law.conversion.nat0.fast.section &x).
Qed.

(* Word.W8.Width.Law.conversion.nat0.fast.zero *)
Theorem zero : convert.into.nat0.fast Zero = 0%nat0_fast.
Proof.
  quod idem est.
Qed.

(* Word.W8.Width.Law.conversion.nat0.fast.doubling *)
Theorem doubling
  : \forall (x : T),
      (convert.into.nat0.fast (double x)
        = (10 \mul convert.into.nat0.fast x) \modulo modulus)%nat0_fast.
Proof.
  intro x.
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
    let w := Nat0.Fast.convert.into.nat0 &n in |- *.
    lemma sum : ((&w \mul Nat0.Positive Nat.One) \add Nat0.Zero = &w).
    {
      leibniz
        -> (Nat0.Law.addition.right.identity (&w \mul Nat0.Positive Nat.One)),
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
  leibniz (&twice (convert.into.nat0.fast &x)) in |- *.
  let k0 := Nat.Fast.Unity.
  ipso
    (Byte.Law.conversion.nat0.fast.doubling.propagation Nat0.Fast.Zero &x Bit.Zero _ &k0
      (&unit
        (Nat0.Fast.append.bit (Bit.convert.into.bool (Byte.bit.highest &x)) Nat0.Fast.Zero))).
Qed.

(* Word.W8.Width.Law.conversion.nat0.fast.halving *)
Theorem halving
  : \forall (x : T),
      convert.into.nat0.fast (halve x) = Nat0.Fast.halve (convert.into.nat0.fast x).
Proof.
  intro x.
  ipso (symm (Byte.Law.conversion.nat0.fast.appending.halving Nat0.Fast.Zero &x)).
Qed.

Module highest. (* Word.W8.Width.Law.conversion.nat0.fast.highest *)

(* Word.W8.Width.Law.conversion.nat0.fast.highest.clear *)
Theorem clear
  : \forall (x : T),
      bit.highest x = Bit.Zero ->
      (convert.into.nat0.fast x < Nat0.Fast.halve (Nat0.Fast.Positive modulus))%nat0_fast.
Proof.
  intros x h.
  ipso (Byte.Law.conversion.nat0.fast.highest.clear &x &h).
Qed.

(* Word.W8.Width.Law.conversion.nat0.fast.highest.set *)
Theorem set
  : \forall (x : T),
      bit.highest x = Bit.One ->
      (Nat0.Fast.halve (Nat0.Fast.Positive modulus) <= convert.into.nat0.fast x)%nat0_fast.
Proof.
  intros x h.
  ipso (Byte.Law.conversion.nat0.fast.highest.set &x &h).
Qed.

End highest. (* Word.W8.Width.Law.conversion.nat0.fast.highest *)

Module halving. (* Word.W8.Width.Law.conversion.nat0.fast.halving *)

(* Word.W8.Width.Law.conversion.nat0.fast.halving.signed *)
Theorem signed
  : \forall (x : T),
      (convert.into.nat0.fast (halve.signed x)
        = Nat0.Fast.halve (convert.into.nat0.fast x)
          \add Bit.convert.into.nat0.fast (bit.highest x)
            \mul Nat0.Fast.halve (Nat0.Fast.Positive modulus)).
Proof.
  intro x.
  leibniz (symm (halving &x)) in |- *.
  ipso (Byte.Law.conversion.nat0.fast.prepending (Byte.bit.highest &x) &x).
Qed.

End halving. (* Word.W8.Width.Law.conversion.nat0.fast.halving *)

End fast. (* Word.W8.Width.Law.conversion.nat0.fast *)

End nat0. (* Word.W8.Width.Law.conversion.nat0 *)

End conversion. (* Word.W8.Width.Law.conversion *)

Module rotation. (* Word.W8.Width.Law.rotation *)

Module left. (* Word.W8.Width.Law.rotation.left *)

Module once. (* Word.W8.Width.Law.rotation.left.once *)

(* Word.W8.Width.Law.rotation.left.once.inverse *)
Theorem inverse : \forall (x : W8), rotate.right.once (rotate.left.once x) = x.
Proof.
  intros x.
  match &x with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  quod idem est.
Qed.

End once. (* Word.W8.Width.Law.rotation.left.once *)

End left. (* Word.W8.Width.Law.rotation.left *)

Module right. (* Word.W8.Width.Law.rotation.right *)

Module once. (* Word.W8.Width.Law.rotation.right.once *)

(* Word.W8.Width.Law.rotation.right.once.inverse *)
Theorem inverse : \forall (x : W8), rotate.left.once (rotate.right.once x) = x.
Proof.
  intros x.
  match &x with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  quod idem est.
Qed.

End once. (* Word.W8.Width.Law.rotation.right.once *)

End right. (* Word.W8.Width.Law.rotation.right *)

End rotation. (* Word.W8.Width.Law.rotation *)

End Law. (* Word.W8.Width.Law *)

End Width. (* Word.W8.Width *)

Include Word.Model Width.

End W8. (* Word.W8 *)

#[export]
Abbreviation W8 := W8.T.

End Word. (* Word *)
