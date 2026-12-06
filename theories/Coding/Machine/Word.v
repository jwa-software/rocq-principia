(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Coding.Machine.Byte.
From Principia Require Import Coding.Machine.Endian.
From Principia Require Import Core.All.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Typeclass.Comparable.

(* What a word of any width provides: its operations, its conversions to and
 * from bytes, and facts about them. Each [Parameter] is a field that every
 * width fills, not an axiom; they are [Inline], so the laws a width includes
 * are stated with its own operations, such as [Word.W32.and].
 *
 * Most facts say what an operation does to the bytes: [and x y] is [Byte.and]
 * byte by byte, and so on. A width proves them by computation, and [Laws]
 * turns them into the laws of the width.
 *)
Module Type Width. (* Word.Width *)

(* Word.Width.T *)
Parameter Inline T : Type.

(* The number of bits, after which a rotation comes back. *)
(* Word.Width.bits *)
Parameter Inline bits : Nat0.Fast.

(* The number of values, two to the power of [bits]. *)
(* Word.Width.modulus *)
Parameter Inline modulus : Nat.Fast.

(* Word.Width.Zero *)
Parameter Inline Zero : T.
(* Word.Width.flip *)
Parameter Inline flip : T -> T.
(* Word.Width.and *)
Parameter Inline and : T -> T -> T.
(* Word.Width.or *)
Parameter Inline or : T -> T -> T.
(* Word.Width.xor *)
Parameter Inline xor : T -> T -> T.

Module rotate. (* Word.Width.rotate *)

(* Word.Width.rotate.left *)
Parameter Inline left : T -> Nat0.Fast -> T.
(* Word.Width.rotate.right *)
Parameter Inline right : T -> Nat0.Fast -> T.

End rotate. (* Word.Width.rotate *)

Module shift. (* Word.Width.shift *)

(* Word.Width.shift.left *)
Parameter Inline left : T -> Nat0.Fast -> T.
(* Word.Width.shift.right *)
Parameter Inline right : T -> Nat0.Fast -> T.

End shift. (* Word.Width.shift *)

Module convert. (* Word.Width.convert *)

Module into. (* Word.Width.convert.into *)

(* Word.Width.convert.into.bytes *)
Parameter Inline bytes : Endian -> T -> List Byte.

Module nat0. (* Word.Width.convert.into.nat0 *)

(* The bits read as a number in base two, the most significant first. *)
(* Word.Width.convert.into.nat0.fast *)
Parameter Inline fast : T -> Nat0.Fast.

End nat0. (* Word.Width.convert.into.nat0 *)

End into. (* Word.Width.convert.into *)

Module from. (* Word.Width.convert.from *)

(* Word.Width.convert.from.bytes *)
Parameter Inline bytes : Endian -> List Byte -> Option T.

Module nat0. (* Word.Width.convert.from.nat0 *)

(* The lowest [bits] bits of a number. *)
(* Word.Width.convert.from.nat0.fast *)
Parameter Inline fast : Nat0.Fast -> T.

End nat0. (* Word.Width.convert.from.nat0 *)

End from. (* Word.Width.convert.from *)

End convert. (* Word.Width.convert *)

(* Word.Width.equal_to *)
Parameter Inline equal_to : T -> T -> Bool.

Module conversion. (* Word.Width.conversion *)

Module bytes. (* Word.Width.conversion.bytes *)

(* Word.Width.conversion.bytes.section *)
Parameter section
  : forall (e : Endian) (x : T), convert.from.bytes e (convert.into.bytes e x) = Some x.

(* [Zero] is a zero byte in every place of a word, so it has as many as
 * [x], whichever word [x] is.
 *)
(* Word.Width.conversion.bytes.zero *)
Parameter zero
  : forall (e : Endian) (x : T),
      convert.into.bytes e Zero = List.map (fun (b : Byte) . Byte.Zero) (convert.into.bytes e x).

(* Word.Width.conversion.bytes.flipping *)
Parameter flipping
  : forall (e : Endian) (x : T),
      convert.into.bytes e (flip x) = List.map Byte.flip (convert.into.bytes e x).

(* Word.Width.conversion.bytes.conjunction *)
Parameter conjunction
  : forall (e : Endian) (x : T) (y : T),
      convert.into.bytes e (and x y)
      = List.zip.with' Byte.and (convert.into.bytes e x) (convert.into.bytes e y).

(* Word.Width.conversion.bytes.disjunction *)
Parameter disjunction
  : forall (e : Endian) (x : T) (y : T),
      convert.into.bytes e (or x y)
      = List.zip.with' Byte.or (convert.into.bytes e x) (convert.into.bytes e y).

(* Word.Width.conversion.bytes.sejunction *)
Parameter sejunction
  : forall (e : Endian) (x : T) (y : T),
      convert.into.bytes e (xor x y)
      = List.zip.with' Byte.xor (convert.into.bytes e x) (convert.into.bytes e y).

(* Word.Width.conversion.bytes.equality *)
Parameter equality
  : forall (x : T) (y : T),
      equal_to x y
      = List.equal_to Byte.equal_to
          (convert.into.bytes Endian.Big x) (convert.into.bytes Endian.Big y).

End bytes. (* Word.Width.conversion.bytes *)

Module nat0. (* Word.Width.conversion.nat0 *)

Module fast. (* Word.Width.conversion.nat0.fast *)

(* Word.Width.conversion.nat0.fast.boundedness *)
Parameter boundedness
  : forall (x : T), (convert.into.nat0.fast x < Nat0.Fast.Positive modulus)%nat0_fast.

(* Word.Width.conversion.nat0.fast.reduction *)
Parameter reduction
  : forall (n : Nat0.Fast),
      convert.into.nat0.fast (convert.from.nat0.fast n) = (n %. modulus)%nat0_fast.

(* Word.Width.conversion.nat0.fast.section *)
Parameter section
  : forall (x : T), convert.from.nat0.fast (convert.into.nat0.fast x) = x.

End fast. (* Word.Width.conversion.nat0.fast *)

End nat0. (* Word.Width.conversion.nat0 *)

End conversion. (* Word.Width.conversion *)

Module rotation. (* Word.Width.rotation *)

Module left. (* Word.Width.rotation.left *)

(* Word.Width.rotation.left.period *)
Parameter period : forall (x : T), rotate.left x bits = x.

(* Word.Width.rotation.left.inverse *)
Parameter inverse : forall (x : T) (k : Nat0.Fast), rotate.right (rotate.left x k) k = x.

End left. (* Word.Width.rotation.left *)

Module right. (* Word.Width.rotation.right *)

(* Word.Width.rotation.right.period *)
Parameter period : forall (x : T), rotate.right x bits = x.

(* Word.Width.rotation.right.inverse *)
Parameter inverse : forall (x : T) (k : Nat0.Fast), rotate.left (rotate.right x k) k = x.

End right. (* Word.Width.rotation.right *)

End rotation. (* Word.Width.rotation *)

End Width. (* Word.Width *)

(* The laws of the bitwise operations, for every width, each proved from the
 * law of [Byte] in every byte.
 *)
Module Laws (W : Width). (* Word.Laws *)

Local Notation "~. x" := (W.flip x) (only parsing)
  : principia_word_scope.
Local Notation "x &. y" := (W.and x y) (only parsing)
  : principia_word_scope.
Local Notation "x |. y" := (W.or x y) (only parsing)
  : principia_word_scope.
Local Notation "x ^. y" := (W.xor x y) (only parsing)
  : principia_word_scope.
#[local] Bind Scope principia_word_scope with W.T.
Local Open Scope principia_word_scope.

Module conversion. (* Word.Laws.conversion *)

Module bytes. (* Word.Laws.conversion.bytes *)

(* Laid out as bytes in either order and read back in the same order, a
 * word comes back unchanged.
 *)
(* Word.Laws.conversion.bytes.section *)
Theorem section
  : forall (e : Endian) (x : W.T), W.convert.from.bytes e (W.convert.into.bytes e x) = Some x.
Proof.
  intros e x.
  ipso (W.conversion.bytes.section &e &x).
Qed.

(* Two words laid out alike are one word. *)
(* Word.Laws.conversion.bytes.injectivity *)
Theorem injectivity
  : forall (e : Endian) (x : W.T) (y : W.T),
      W.convert.into.bytes e x = W.convert.into.bytes e y -> x = y.
Proof.
  intros e x y h.
  let proof sx := W.conversion.bytes.section &e &x.
  let proof sy := W.conversion.bytes.section &e &y.
  leibniz &h in &sx.
  leibniz &sy in &sx.
  ipso (Option.some.injectivity &sx).
Qed.

(* Word.Laws.conversion.bytes.zero *)
Theorem zero
  : forall (e : Endian) (x : W.T),
      W.convert.into.bytes e W.Zero
      = List.map (fun (b : Byte) . Byte.Zero) (W.convert.into.bytes e x).
Proof.
  intros e x.
  ipso (W.conversion.bytes.zero &e &x).
Qed.

(* Word.Laws.conversion.bytes.flipping *)
Theorem flipping
  : forall (e : Endian) (x : W.T),
      W.convert.into.bytes e (~. x) = List.map Byte.flip (W.convert.into.bytes e x).
Proof.
  intros e x.
  ipso (W.conversion.bytes.flipping &e &x).
Qed.

(* Word.Laws.conversion.bytes.conjunction *)
Theorem conjunction
  : forall (e : Endian) (x : W.T) (y : W.T),
      W.convert.into.bytes e (x &. y)
      = List.zip.with' Byte.and (W.convert.into.bytes e x) (W.convert.into.bytes e y).
Proof.
  intros e x y.
  ipso (W.conversion.bytes.conjunction &e &x &y).
Qed.

(* Word.Laws.conversion.bytes.disjunction *)
Theorem disjunction
  : forall (e : Endian) (x : W.T) (y : W.T),
      W.convert.into.bytes e (x |. y)
      = List.zip.with' Byte.or (W.convert.into.bytes e x) (W.convert.into.bytes e y).
Proof.
  intros e x y.
  ipso (W.conversion.bytes.disjunction &e &x &y).
Qed.

(* Word.Laws.conversion.bytes.sejunction *)
Theorem sejunction
  : forall (e : Endian) (x : W.T) (y : W.T),
      W.convert.into.bytes e (x ^. y)
      = List.zip.with' Byte.xor (W.convert.into.bytes e x) (W.convert.into.bytes e y).
Proof.
  intros e x y.
  ipso (W.conversion.bytes.sejunction &e &x &y).
Qed.

(* Word.Laws.conversion.bytes.equality *)
Theorem equality
  : forall (x : W.T) (y : W.T),
      W.equal_to x y
      = List.equal_to Byte.equal_to
          (W.convert.into.bytes Endian.Big x) (W.convert.into.bytes Endian.Big y).
Proof.
  intros x y.
  ipso (W.conversion.bytes.equality &x &y).
Qed.

End bytes. (* Word.Laws.conversion.bytes *)

Module nat0. (* Word.Laws.conversion.nat0 *)

Module fast. (* Word.Laws.conversion.nat0.fast *)

(* The number a word is read as is below the number of its values. *)
(* Word.Laws.conversion.nat0.fast.boundedness *)
Theorem boundedness
  : forall (x : W.T),
      (W.convert.into.nat0.fast x < Nat0.Fast.Positive W.modulus)%nat0_fast.
Proof.
  intro x.
  ipso (W.conversion.nat0.fast.boundedness &x).
Qed.

(* A number written as a word and read back is its remainder by the number
 * of values.
 *)
(* Word.Laws.conversion.nat0.fast.reduction *)
Theorem reduction
  : forall (n : Nat0.Fast),
      W.convert.into.nat0.fast (W.convert.from.nat0.fast n) = (n %. W.modulus)%nat0_fast.
Proof.
  intro n.
  ipso (W.conversion.nat0.fast.reduction &n).
Qed.

(* A word read as a number and written back is unchanged. *)
(* Word.Laws.conversion.nat0.fast.section *)
Theorem section
  : forall (x : W.T), W.convert.from.nat0.fast (W.convert.into.nat0.fast x) = x.
Proof.
  intro x.
  ipso (W.conversion.nat0.fast.section &x).
Qed.

End fast. (* Word.Laws.conversion.nat0.fast *)

End nat0. (* Word.Laws.conversion.nat0 *)

End conversion. (* Word.Laws.conversion *)

Module flipping. (* Word.Laws.flipping *)

(* Word.Laws.flipping.involution *)
Theorem involution : forall (x : W.T), ~. ~. x = x.
Proof.
  intros x.
  lemma bytes
    : W.convert.into.bytes Endian.Big (~. ~. &x) = W.convert.into.bytes Endian.Big &x.
  {
    leibniz
      (W.conversion.bytes.flipping Endian.Big (W.flip &x)),
      (W.conversion.bytes.flipping Endian.Big &x)
      in |- *.
    ipso
      (List.mapping.involution Byte.flip Byte.flipping.involution
        (W.convert.into.bytes Endian.Big &x)).
  }
  ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

End flipping. (* Word.Laws.flipping *)

Module conjunction. (* Word.Laws.conjunction *)

(* Word.Laws.conjunction.associativity *)
Theorem associativity
  : forall (x : W.T) (y : W.T) (z : W.T),
      (x &. y) &. z = x &. (y &. z).
Proof.
  intros x y z.
  lemma bytes
    : W.convert.into.bytes Endian.Big ((&x &. &y) &. &z)
      = W.convert.into.bytes Endian.Big (&x &. (&y &. &z)).
  {
    leibniz
      (W.conversion.bytes.conjunction Endian.Big (W.and &x &y) &z),
      (W.conversion.bytes.conjunction Endian.Big &x &y),
      (W.conversion.bytes.conjunction Endian.Big &x (W.and &y &z)),
      (W.conversion.bytes.conjunction Endian.Big &y &z)
      in |- *.
    ipso (List.zipping.with'.associativity Byte.and Byte.conjunction.associativity _ _ _).
  }
  ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

(* Word.Laws.conjunction.commutativity *)
Theorem commutativity
  : forall (x : W.T) (y : W.T), x &. y = y &. x.
Proof.
  intros x y.
  lemma bytes
    : W.convert.into.bytes Endian.Big (&x &. &y) = W.convert.into.bytes Endian.Big (&y &. &x).
  {
    leibniz
      (W.conversion.bytes.conjunction Endian.Big &x &y),
      (W.conversion.bytes.conjunction Endian.Big &y &x)
      in |- *.
    ipso (List.zipping.with'.commutativity Byte.and Byte.conjunction.commutativity _ _).
  }
  ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

(* Word.Laws.conjunction.identity *)
Theorem identity
  : forall (x : W.T), (~. W.Zero &. x = x) /\ (x &. ~. W.Zero = x).
Proof.
  intros x.
  lemma on_left : forall (a : Byte), Byte.and (Byte.flip Byte.Zero) a = a.
  {
    intros a.
    match (Byte.conjunction.identity &a) with | l r end.
    ipso &l.
  }
  lemma on_right : forall (a : Byte), Byte.and a (Byte.flip Byte.Zero) = a.
  {
    intros a.
    match (Byte.conjunction.identity &a) with | l r end.
    ipso &r.
  }
  divide et impera.
  - lemma bytes
      : W.convert.into.bytes Endian.Big (~. W.Zero &. &x) = W.convert.into.bytes Endian.Big &x.
    {
      leibniz
        (W.conversion.bytes.conjunction Endian.Big (W.flip W.Zero) &x),
        (W.conversion.bytes.flipping Endian.Big W.Zero),
        (W.conversion.bytes.zero Endian.Big &x),
        (List.mapping.composition
          (fun (b : Byte) . Byte.Zero) Byte.flip (W.convert.into.bytes Endian.Big &x))
        in |- *.
      ipso
        (List.zipping.with'.left.identity Byte.and (fun (b : Byte) . Byte.flip Byte.Zero) &on_left
          (W.convert.into.bytes Endian.Big &x)).
    }
    ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
  - lemma bytes
      : W.convert.into.bytes Endian.Big (&x &. ~. W.Zero) = W.convert.into.bytes Endian.Big &x.
    {
      leibniz
        (W.conversion.bytes.conjunction Endian.Big &x (W.flip W.Zero)),
        (W.conversion.bytes.flipping Endian.Big W.Zero),
        (W.conversion.bytes.zero Endian.Big &x),
        (List.mapping.composition
          (fun (b : Byte) . Byte.Zero) Byte.flip (W.convert.into.bytes Endian.Big &x))
        in |- *.
      ipso
        (List.zipping.with'.right.identity Byte.and (fun (b : Byte) . Byte.flip Byte.Zero) &on_right
          (W.convert.into.bytes Endian.Big &x)).
    }
    ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

Module left. (* Word.Laws.conjunction.left *)

Module distributivity. (* Word.Laws.conjunction.left.distributivity *)

Module over. (* Word.Laws.conjunction.left.distributivity.over *)

(* Word.Laws.conjunction.left.distributivity.over.sejunction *)
Theorem sejunction
  : forall (x : W.T) (y : W.T) (z : W.T),
      x &. (y ^. z) = (x &. y) ^. (x &. z).
Proof.
  intros x y z.
  lemma bytes
    : W.convert.into.bytes Endian.Big (&x &. (&y ^. &z))
      = W.convert.into.bytes Endian.Big ((&x &. &y) ^. (&x &. &z)).
  {
    leibniz
      (W.conversion.bytes.conjunction Endian.Big &x (W.xor &y &z)),
      (W.conversion.bytes.sejunction Endian.Big &y &z),
      (W.conversion.bytes.sejunction Endian.Big (W.and &x &y) (W.and &x &z)),
      (W.conversion.bytes.conjunction Endian.Big &x &y),
      (W.conversion.bytes.conjunction Endian.Big &x &z)
      in |- *.
    ipso
      (List.zipping.with'.left.distributivity Byte.and Byte.xor
        Byte.conjunction.left.distributivity.over.sejunction _ _ _).
  }
  ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

End over. (* Word.Laws.conjunction.left.distributivity.over *)

End distributivity. (* Word.Laws.conjunction.left.distributivity *)

End left. (* Word.Laws.conjunction.left *)

Module right. (* Word.Laws.conjunction.right *)

Module distributivity. (* Word.Laws.conjunction.right.distributivity *)

Module over. (* Word.Laws.conjunction.right.distributivity.over *)

(* Word.Laws.conjunction.right.distributivity.over.sejunction *)
Theorem sejunction
  : forall (x : W.T) (y : W.T) (z : W.T),
      (y ^. z) &. x = (y &. x) ^. (z &. x).
Proof.
  intros x y z.
  lemma bytes
    : W.convert.into.bytes Endian.Big ((&y ^. &z) &. &x)
      = W.convert.into.bytes Endian.Big ((&y &. &x) ^. (&z &. &x)).
  {
    leibniz
      (W.conversion.bytes.conjunction Endian.Big (W.xor &y &z) &x),
      (W.conversion.bytes.sejunction Endian.Big &y &z),
      (W.conversion.bytes.sejunction Endian.Big (W.and &y &x) (W.and &z &x)),
      (W.conversion.bytes.conjunction Endian.Big &y &x),
      (W.conversion.bytes.conjunction Endian.Big &z &x)
      in |- *.
    ipso
      (List.zipping.with'.right.distributivity Byte.and Byte.xor
        Byte.conjunction.right.distributivity.over.sejunction _ _ _).
  }
  ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

End over. (* Word.Laws.conjunction.right.distributivity.over *)

End distributivity. (* Word.Laws.conjunction.right.distributivity *)

End right. (* Word.Laws.conjunction.right *)

Module distributivity. (* Word.Laws.conjunction.distributivity *)

Module over. (* Word.Laws.conjunction.distributivity.over *)

(* Word.Laws.conjunction.distributivity.over.sejunction *)
Theorem sejunction
  : forall (x : W.T) (y : W.T) (z : W.T),
      (x &. (y ^. z) = (x &. y) ^. (x &. z))
    /\ ((y ^. z) &. x = (y &. x) ^. (z &. x)).
Proof.
  intros x y z.
  divide et impera.
  - ipso (conjunction.left.distributivity.over.sejunction  &x &y &z).
  - ipso (conjunction.right.distributivity.over.sejunction &x &y &z).
Qed.

End over. (* Word.Laws.conjunction.distributivity.over *)

End distributivity. (* Word.Laws.conjunction.distributivity *)

End conjunction. (* Word.Laws.conjunction *)

Module disjunction. (* Word.Laws.disjunction *)

(* Word.Laws.disjunction.associativity *)
Theorem associativity
  : forall (x : W.T) (y : W.T) (z : W.T),
      (x |. y) |. z = x |. (y |. z).
Proof.
  intros x y z.
  lemma bytes
    : W.convert.into.bytes Endian.Big ((&x |. &y) |. &z)
      = W.convert.into.bytes Endian.Big (&x |. (&y |. &z)).
  {
    leibniz
      (W.conversion.bytes.disjunction Endian.Big (W.or &x &y) &z),
      (W.conversion.bytes.disjunction Endian.Big &x &y),
      (W.conversion.bytes.disjunction Endian.Big &x (W.or &y &z)),
      (W.conversion.bytes.disjunction Endian.Big &y &z)
      in |- *.
    ipso (List.zipping.with'.associativity Byte.or Byte.disjunction.associativity _ _ _).
  }
  ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

(* Word.Laws.disjunction.commutativity *)
Theorem commutativity
  : forall (x : W.T) (y : W.T), x |. y = y |. x.
Proof.
  intros x y.
  lemma bytes
    : W.convert.into.bytes Endian.Big (&x |. &y) = W.convert.into.bytes Endian.Big (&y |. &x).
  {
    leibniz
      (W.conversion.bytes.disjunction Endian.Big &x &y),
      (W.conversion.bytes.disjunction Endian.Big &y &x)
      in |- *.
    ipso (List.zipping.with'.commutativity Byte.or Byte.disjunction.commutativity _ _).
  }
  ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

(* Word.Laws.disjunction.identity *)
Theorem identity
  : forall (x : W.T), (W.Zero |. x = x) /\ (x |. W.Zero = x).
Proof.
  intros x.
  lemma on_left : forall (a : Byte), Byte.or Byte.Zero a = a.
  {
    intros a.
    match (Byte.disjunction.identity &a) with | l r end.
    ipso &l.
  }
  lemma on_right : forall (a : Byte), Byte.or a Byte.Zero = a.
  {
    intros a.
    match (Byte.disjunction.identity &a) with | l r end.
    ipso &r.
  }
  divide et impera.
  - lemma bytes
      : W.convert.into.bytes Endian.Big (W.Zero |. &x) = W.convert.into.bytes Endian.Big &x.
    {
      leibniz
        (W.conversion.bytes.disjunction Endian.Big W.Zero &x),
        (W.conversion.bytes.zero Endian.Big &x)
        in |- *.
      ipso
        (List.zipping.with'.left.identity Byte.or (fun (b : Byte) . Byte.Zero) &on_left
          (W.convert.into.bytes Endian.Big &x)).
    }
    ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
  - lemma bytes
      : W.convert.into.bytes Endian.Big (&x |. W.Zero) = W.convert.into.bytes Endian.Big &x.
    {
      leibniz
        (W.conversion.bytes.disjunction Endian.Big &x W.Zero),
        (W.conversion.bytes.zero Endian.Big &x)
        in |- *.
      ipso
        (List.zipping.with'.right.identity Byte.or (fun (b : Byte) . Byte.Zero) &on_right
          (W.convert.into.bytes Endian.Big &x)).
    }
    ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

End disjunction. (* Word.Laws.disjunction *)

Module sejunction. (* Word.Laws.sejunction *)

(* Word.Laws.sejunction.associativity *)
Theorem associativity
  : forall (x : W.T) (y : W.T) (z : W.T),
      (x ^. y) ^. z = x ^. (y ^. z).
Proof.
  intros x y z.
  lemma bytes
    : W.convert.into.bytes Endian.Big ((&x ^. &y) ^. &z)
      = W.convert.into.bytes Endian.Big (&x ^. (&y ^. &z)).
  {
    leibniz
      (W.conversion.bytes.sejunction Endian.Big (W.xor &x &y) &z),
      (W.conversion.bytes.sejunction Endian.Big &x &y),
      (W.conversion.bytes.sejunction Endian.Big &x (W.xor &y &z)),
      (W.conversion.bytes.sejunction Endian.Big &y &z)
      in |- *.
    ipso (List.zipping.with'.associativity Byte.xor Byte.sejunction.associativity _ _ _).
  }
  ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

(* Word.Laws.sejunction.commutativity *)
Theorem commutativity
  : forall (x : W.T) (y : W.T), x ^. y = y ^. x.
Proof.
  intros x y.
  lemma bytes
    : W.convert.into.bytes Endian.Big (&x ^. &y) = W.convert.into.bytes Endian.Big (&y ^. &x).
  {
    leibniz
      (W.conversion.bytes.sejunction Endian.Big &x &y),
      (W.conversion.bytes.sejunction Endian.Big &y &x)
      in |- *.
    ipso (List.zipping.with'.commutativity Byte.xor Byte.sejunction.commutativity _ _).
  }
  ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

(* Word.Laws.sejunction.identity *)
Theorem identity
  : forall (x : W.T), (W.Zero ^. x = x) /\ (x ^. W.Zero = x).
Proof.
  intros x.
  lemma on_left : forall (a : Byte), Byte.xor Byte.Zero a = a.
  {
    intros a.
    match (Byte.sejunction.identity &a) with | l r end.
    ipso &l.
  }
  lemma on_right : forall (a : Byte), Byte.xor a Byte.Zero = a.
  {
    intros a.
    match (Byte.sejunction.identity &a) with | l r end.
    ipso &r.
  }
  divide et impera.
  - lemma bytes
      : W.convert.into.bytes Endian.Big (W.Zero ^. &x) = W.convert.into.bytes Endian.Big &x.
    {
      leibniz
        (W.conversion.bytes.sejunction Endian.Big W.Zero &x),
        (W.conversion.bytes.zero Endian.Big &x)
        in |- *.
      ipso
        (List.zipping.with'.left.identity Byte.xor (fun (b : Byte) . Byte.Zero) &on_left
          (W.convert.into.bytes Endian.Big &x)).
    }
    ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
  - lemma bytes
      : W.convert.into.bytes Endian.Big (&x ^. W.Zero) = W.convert.into.bytes Endian.Big &x.
    {
      leibniz
        (W.conversion.bytes.sejunction Endian.Big &x W.Zero),
        (W.conversion.bytes.zero Endian.Big &x)
        in |- *.
      ipso
        (List.zipping.with'.right.identity Byte.xor (fun (b : Byte) . Byte.Zero) &on_right
          (W.convert.into.bytes Endian.Big &x)).
    }
    ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

(* Word.Laws.sejunction.irreflexivity *)
Theorem irreflexivity : forall (x : W.T), x ^. x = W.Zero.
Proof.
  intros x.
  lemma bytes
    : W.convert.into.bytes Endian.Big (&x ^. &x) = W.convert.into.bytes Endian.Big W.Zero.
  {
    leibniz
      (W.conversion.bytes.sejunction Endian.Big &x &x),
      (W.conversion.bytes.zero Endian.Big &x)
      in |- *.
    ipso
      (List.zipping.with'.diagonal Byte.xor (fun (b : Byte) . Byte.Zero)
        Byte.sejunction.irreflexivity (W.convert.into.bytes Endian.Big &x)).
  }
  ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

End sejunction. (* Word.Laws.sejunction *)

Module equality. (* Word.Laws.equality *)

(* Word.Laws.equality.reflection *)
Theorem reflection
  : forall (x : W.T) (y : W.T), W.equal_to x y = true <-> x = y.
Proof.
  intros x y.
  leibniz (W.conversion.bytes.equality &x &y) in |- *.
  divide et impera.
  - intro e.
    let proof bytes
      : List.equal_to Byte.equal_to
          (W.convert.into.bytes Endian.Big &x) (W.convert.into.bytes Endian.Big &y) = true
        <-> W.convert.into.bytes Endian.Big &x = W.convert.into.bytes Endian.Big &y
      := List.equality.reflection
           (W.convert.into.bytes Endian.Big &x) (W.convert.into.bytes Endian.Big &y).
    ipso (conversion.bytes.injectivity Endian.Big _ _ (modus aequans &bytes, &e)).
  - intro e.
    leibniz <- &e in |- *.
    let proof bytes
      : List.equal_to Byte.equal_to
          (W.convert.into.bytes Endian.Big &x) (W.convert.into.bytes Endian.Big &x) = true
        <-> W.convert.into.bytes Endian.Big &x = W.convert.into.bytes Endian.Big &x
      := List.equality.reflection
           (W.convert.into.bytes Endian.Big &x) (W.convert.into.bytes Endian.Big &x).
    ipso (modus aequans &bytes, (Identity.reflexivity (W.convert.into.bytes Endian.Big &x))).
Qed.

End equality. (* Word.Laws.equality *)

End Laws. (* Word.Laws *)
