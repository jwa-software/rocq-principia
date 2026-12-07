(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Coding.Machine.Bit.
From Principia Require Import Coding.Machine.Byte.
From Principia Require Import Coding.Machine.Endian.
From Principia Require Import Core.All.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat.Fast.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Number.Nat0.Fast.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Ordered.

(* What a word of any width provides: its operations, its conversions to and
 * from bytes, and facts about them. Each [Parameter] is a field that every
 * width fills, not an axiom; they are [Inline], so the laws a width includes
 * are stated with its own operations, such as [Word.W32.and].
 *
 * Most facts say what an operation does to the bytes: [and x y] is [Byte.and]
 * byte by byte, and so on. A width proves them by computation, and [Theory]
 * turns them into the laws of the width.
 *)
Module Type Width. (* Word.Width *)

(* Word.Width.T *)
Parameter Inline T : Type.

(* The number of bits, after which a rotation comes back. *)
(* Word.Width.bits *)
Parameter Inline bits : Nat.Fast.

(* The number of values, two to the power of [bits]. *)
(* Word.Width.modulus *)
Parameter Inline modulus : Nat.Fast.

Module modulus. (* Word.Width.modulus *)

(* Word.Width.modulus.specification *)
Parameter specification
  : Nat0.Fast.Positive modulus = Nat0.Fast.shift.left 1%nat0_fast (Nat0.Fast.Positive bits).

End modulus. (* Word.Width.modulus *)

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

Module bit. (* Word.Width.bit *)

(* The most significant bit. *)
(* Word.Width.bit.highest *)
Parameter Inline highest : T -> Bit.

End bit. (* Word.Width.bit *)

Module rotate. (* Word.Width.rotate *)

Module left. (* Word.Width.rotate.left *)

(* The bits moved one place to the left, the highest coming back at the
 * lowest place.
 *)
(* Word.Width.rotate.left.once *)
Parameter Inline once : T -> T.

End left. (* Word.Width.rotate.left *)

Module right. (* Word.Width.rotate.right *)

(* The bits moved one place to the right, the lowest coming back at the
 * highest place.
 *)
(* Word.Width.rotate.right.once *)
Parameter Inline once : T -> T.

End right. (* Word.Width.rotate.right *)

End rotate. (* Word.Width.rotate *)

(* The bits moved one place to the left, a 0 at the lowest place. *)
(* Word.Width.double *)
Parameter Inline double : T -> T.

(* The bits moved one place to the right, a 0 at the highest place. *)
(* Word.Width.halve *)
Parameter Inline halve : T -> T.

Module halve. (* Word.Width.halve *)

(* The bits moved one place to the right, the highest bit kept where it is. *)
(* Word.Width.halve.signed *)
Parameter Inline signed : T -> T.

End halve. (* Word.Width.halve *)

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

(* Word.Width.conversion.nat0.fast.zero *)
Parameter zero : convert.into.nat0.fast Zero = 0%nat0_fast.

(* [10] is two in binary digits. *)
(* Word.Width.conversion.nat0.fast.doubling *)
Parameter doubling
  : forall (x : T),
      (convert.into.nat0.fast (double x) = (10 * convert.into.nat0.fast x) %. modulus)%nat0_fast.

(* Word.Width.conversion.nat0.fast.halving *)
Parameter halving
  : forall (x : T),
      convert.into.nat0.fast (halve x) = Nat0.Fast.halve (convert.into.nat0.fast x).

Module highest. (* Word.Width.conversion.nat0.fast.highest *)

(* Word.Width.conversion.nat0.fast.highest.clear *)
Parameter clear
  : forall (x : T),
      bit.highest x = Bit.Zero ->
      (convert.into.nat0.fast x < Nat0.Fast.halve (Nat0.Fast.Positive modulus))%nat0_fast.

(* Word.Width.conversion.nat0.fast.highest.set *)
Parameter set
  : forall (x : T),
      bit.highest x = Bit.One ->
      (Nat0.Fast.halve (Nat0.Fast.Positive modulus) <= convert.into.nat0.fast x)%nat0_fast.

End highest. (* Word.Width.conversion.nat0.fast.highest *)

Module halving. (* Word.Width.conversion.nat0.fast.halving *)

(* Word.Width.conversion.nat0.fast.halving.signed *)
Parameter signed
  : forall (x : T),
      (convert.into.nat0.fast (halve.signed x)
        = Nat0.Fast.halve (convert.into.nat0.fast x)
          + Bit.convert.into.nat0.fast (bit.highest x)
            * Nat0.Fast.halve (Nat0.Fast.Positive modulus))%nat0_fast.

End halving. (* Word.Width.conversion.nat0.fast.halving *)

End fast. (* Word.Width.conversion.nat0.fast *)

End nat0. (* Word.Width.conversion.nat0 *)

End conversion. (* Word.Width.conversion *)

Module rotation. (* Word.Width.rotation *)

Module left. (* Word.Width.rotation.left *)

Module once. (* Word.Width.rotation.left.once *)

(* Word.Width.rotation.left.once.inverse *)
Parameter inverse : forall (x : T), rotate.right.once (rotate.left.once x) = x.

End once. (* Word.Width.rotation.left.once *)

End left. (* Word.Width.rotation.left *)

Module right. (* Word.Width.rotation.right *)

Module once. (* Word.Width.rotation.right.once *)

(* Word.Width.rotation.right.once.inverse *)
Parameter inverse : forall (x : T), rotate.left.once (rotate.right.once x) = x.

End once. (* Word.Width.rotation.right.once *)

End right. (* Word.Width.rotation.right *)

End rotation. (* Word.Width.rotation *)

End Width. (* Word.Width *)

(* The laws of the bitwise operations, for every width, each proved from the
 * law of [Byte] in every byte.
 *)
Module Theory (W : Width). (* Word.Theory *)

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

Module modulus. (* Word.Theory.modulus *)

(* The number of values is two to the power of the number of bits. *)
(* Word.Theory.modulus.specification *)
Theorem specification
  : Nat0.Fast.Positive W.modulus
    = Nat0.Fast.shift.left 1%nat0_fast (Nat0.Fast.Positive W.bits).
Proof.
  ipso W.modulus.specification.
Qed.

End modulus. (* Word.Theory.modulus *)

Module shift. (* Word.Theory.shift *)

Module left. (* Word.Theory.shift.left *)

Module nat. (* Word.Theory.shift.left.nat *)

(* [x] moved [k] places to the left, a 0 at each place it leaves: a shift by
 * [2k'] is two shifts by [k'], and one by [2k' + 1] a shift by one more.
 *)
(* Word.Theory.shift.left.nat.fast *)
(* [W.T -> Nat.Fast -> W.T] *)
Fixpoint fast (x : W.T) (k : Nat.Fast) : W.T :=
  match k with
  | Nat.Fast.Unity         => W.double x
  | Nat.Fast.AppendZero k' => fast (fast x k') k'
  | Nat.Fast.AppendOne k'  => W.double (fast (fast x k') k')
  end.

End nat. (* Word.Theory.shift.left.nat *)

End left. (* Word.Theory.shift.left *)

Module right. (* Word.Theory.shift.right *)

Module nat. (* Word.Theory.shift.right.nat *)

(* [x] moved [k] places to the right, a 0 at each place it leaves. *)
(* Word.Theory.shift.right.nat.fast *)
(* [W.T -> Nat.Fast -> W.T] *)
Fixpoint fast (x : W.T) (k : Nat.Fast) : W.T :=
  match k with
  | Nat.Fast.Unity         => W.halve x
  | Nat.Fast.AppendZero k' => fast (fast x k') k'
  | Nat.Fast.AppendOne k'  => fast (fast (W.halve x) k') k'
  end.

End nat. (* Word.Theory.shift.right.nat *)

Module signed. (* Word.Theory.shift.right.signed *)

Module nat. (* Word.Theory.shift.right.signed.nat *)

(* [x] moved [k] places to the right, a copy of its highest bit at each
 * place it leaves.
 *)
(* Word.Theory.shift.right.signed.nat.fast *)
(* [W.T -> Nat.Fast -> W.T] *)
Fixpoint fast (x : W.T) (k : Nat.Fast) : W.T :=
  match k with
  | Nat.Fast.Unity         => W.halve.signed x
  | Nat.Fast.AppendZero k' => fast (fast x k') k'
  | Nat.Fast.AppendOne k'  => fast (fast (W.halve.signed x) k') k'
  end.

End nat. (* Word.Theory.shift.right.signed.nat *)

End signed. (* Word.Theory.shift.right.signed *)

(* [x] moved [k] places to the right, its highest bit copied in; after
 * [W.bits] places every bit is that copy, so a larger [k] moves by [W.bits].
 *)
(* Word.Theory.shift.right.signed *)
(* [W.T -> Nat0.Fast -> W.T] *)
Definition signed := fun (x : W.T) (k : Nat0.Fast) .
  match k with
  | Nat0.Fast.Zero       => x
  | Nat0.Fast.Positive n =>
      match Nat.Fast.compare n W.bits with
      | Comparison.Less => signed.nat.fast x n
      | _               => signed.nat.fast x W.bits
      end
  end.

End right. (* Word.Theory.shift.right *)

(* [x] moved [k] places to the left; a shift by [W.bits] or more leaves no
 * bit of [x].
 *)
(* Word.Theory.shift.left *)
(* [W.T -> Nat0.Fast -> W.T] *)
Definition left := fun (x : W.T) (k : Nat0.Fast) .
  match k with
  | Nat0.Fast.Zero       => x
  | Nat0.Fast.Positive n =>
      match Nat.Fast.compare n W.bits with
      | Comparison.Less => left.nat.fast x n
      | _               => W.Zero
      end
  end.

(* [x] moved [k] places to the right. *)
(* Word.Theory.shift.right *)
(* [W.T -> Nat0.Fast -> W.T] *)
Definition right := fun (x : W.T) (k : Nat0.Fast) .
  match k with
  | Nat0.Fast.Zero       => x
  | Nat0.Fast.Positive n =>
      match Nat.Fast.compare n W.bits with
      | Comparison.Less => right.nat.fast x n
      | _               => W.Zero
      end
  end.

End shift. (* Word.Theory.shift *)

Module rotate. (* Word.Theory.rotate *)

Module left. (* Word.Theory.rotate.left *)

(* Word.Theory.rotate.left.once *)
(* [W.T -> W.T] *)
Definition once := W.rotate.left.once.

Module nat. (* Word.Theory.rotate.left.nat *)

(* [k] places toward the most significant end, each bit leaving there coming
 * back at the other, read off the bits of [k]: [k :: 0] rotates by [k]
 * twice, [k :: 1] twice and then one place.
 *)
(* Word.Theory.rotate.left.nat.fast *)
(* [W.T -> Nat.Fast -> W.T] *)
Fixpoint fast (x : W.T) (k : Nat.Fast) : W.T :=
  match k with
  | Nat.Fast.Unity         => once x
  | Nat.Fast.AppendZero k' => fast (fast x k') k'
  | Nat.Fast.AppendOne k'  => once (fast (fast x k') k')
  end.

End nat. (* Word.Theory.rotate.left.nat *)

End left. (* Word.Theory.rotate.left *)

Module right. (* Word.Theory.rotate.right *)

(* Word.Theory.rotate.right.once *)
(* [W.T -> W.T] *)
Definition once := W.rotate.right.once.

Module nat. (* Word.Theory.rotate.right.nat *)

(* [k] places toward the least significant end, each bit leaving there
 * coming back at the other; [k :: 1] takes its one place first, the reverse
 * of [rotate.left.nat.fast], so that each undoes the other.
 *)
(* Word.Theory.rotate.right.nat.fast *)
(* [W.T -> Nat.Fast -> W.T] *)
Fixpoint fast (x : W.T) (k : Nat.Fast) : W.T :=
  match k with
  | Nat.Fast.Unity         => once x
  | Nat.Fast.AppendZero k' => fast (fast x k') k'
  | Nat.Fast.AppendOne k'  => fast (fast (once x) k') k'
  end.

End nat. (* Word.Theory.rotate.right.nat *)

End right. (* Word.Theory.rotate.right *)

(* A rotation by [W.bits] places gives the word back, so [k] is taken modulo
 * [W.bits] first.
 *)
(* Word.Theory.rotate.left *)
(* [W.T -> Nat0.Fast -> W.T] *)
Definition left := fun (x : W.T) (k : Nat0.Fast) .
  match (k %. W.bits)%nat0_fast with
  | Nat0.Fast.Zero       => x
  | Nat0.Fast.Positive n => left.nat.fast x n
  end.

(* As [rotate.left], [k] taken modulo [W.bits] first. *)
(* Word.Theory.rotate.right *)
(* [W.T -> Nat0.Fast -> W.T] *)
Definition right := fun (x : W.T) (k : Nat0.Fast) .
  match (k %. W.bits)%nat0_fast with
  | Nat0.Fast.Zero       => x
  | Nat0.Fast.Positive n => right.nat.fast x n
  end.

End rotate. (* Word.Theory.rotate *)

Module conversion. (* Word.Theory.conversion *)

Module bytes. (* Word.Theory.conversion.bytes *)

(* Laid out as bytes in either order and read back in the same order, a
 * word comes back unchanged.
 *)
(* Word.Theory.conversion.bytes.section *)
Theorem section
  : forall (e : Endian) (x : W.T), W.convert.from.bytes e (W.convert.into.bytes e x) = Some x.
Proof.
  intros e x.
  ipso (W.conversion.bytes.section &e &x).
Qed.

(* Two words laid out alike are one word. *)
(* Word.Theory.conversion.bytes.injectivity *)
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

(* Word.Theory.conversion.bytes.zero *)
Theorem zero
  : forall (e : Endian) (x : W.T),
      W.convert.into.bytes e W.Zero
      = List.map (fun (b : Byte) . Byte.Zero) (W.convert.into.bytes e x).
Proof.
  intros e x.
  ipso (W.conversion.bytes.zero &e &x).
Qed.

(* Word.Theory.conversion.bytes.flipping *)
Theorem flipping
  : forall (e : Endian) (x : W.T),
      W.convert.into.bytes e (~. x) = List.map Byte.flip (W.convert.into.bytes e x).
Proof.
  intros e x.
  ipso (W.conversion.bytes.flipping &e &x).
Qed.

(* Word.Theory.conversion.bytes.conjunction *)
Theorem conjunction
  : forall (e : Endian) (x : W.T) (y : W.T),
      W.convert.into.bytes e (x &. y)
      = List.zip.with' Byte.and (W.convert.into.bytes e x) (W.convert.into.bytes e y).
Proof.
  intros e x y.
  ipso (W.conversion.bytes.conjunction &e &x &y).
Qed.

(* Word.Theory.conversion.bytes.disjunction *)
Theorem disjunction
  : forall (e : Endian) (x : W.T) (y : W.T),
      W.convert.into.bytes e (x |. y)
      = List.zip.with' Byte.or (W.convert.into.bytes e x) (W.convert.into.bytes e y).
Proof.
  intros e x y.
  ipso (W.conversion.bytes.disjunction &e &x &y).
Qed.

(* Word.Theory.conversion.bytes.sejunction *)
Theorem sejunction
  : forall (e : Endian) (x : W.T) (y : W.T),
      W.convert.into.bytes e (x ^. y)
      = List.zip.with' Byte.xor (W.convert.into.bytes e x) (W.convert.into.bytes e y).
Proof.
  intros e x y.
  ipso (W.conversion.bytes.sejunction &e &x &y).
Qed.

(* Word.Theory.conversion.bytes.equality *)
Theorem equality
  : forall (x : W.T) (y : W.T),
      W.equal_to x y
      = List.equal_to Byte.equal_to
          (W.convert.into.bytes Endian.Big x) (W.convert.into.bytes Endian.Big y).
Proof.
  intros x y.
  ipso (W.conversion.bytes.equality &x &y).
Qed.

End bytes. (* Word.Theory.conversion.bytes *)

Module nat0. (* Word.Theory.conversion.nat0 *)

Module fast. (* Word.Theory.conversion.nat0.fast *)

(* The number a word is read as is below the number of its values. *)
(* Word.Theory.conversion.nat0.fast.boundedness *)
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
(* Word.Theory.conversion.nat0.fast.reduction *)
Theorem reduction
  : forall (n : Nat0.Fast),
      W.convert.into.nat0.fast (W.convert.from.nat0.fast n) = (n %. W.modulus)%nat0_fast.
Proof.
  intro n.
  ipso (W.conversion.nat0.fast.reduction &n).
Qed.

(* A word read as a number and written back is unchanged. *)
(* Word.Theory.conversion.nat0.fast.section *)
Theorem section
  : forall (x : W.T), W.convert.from.nat0.fast (W.convert.into.nat0.fast x) = x.
Proof.
  intro x.
  ipso (W.conversion.nat0.fast.section &x).
Qed.

(* Word.Theory.conversion.nat0.fast.zero *)
Theorem zero : W.convert.into.nat0.fast W.Zero = 0%nat0_fast.
Proof.
  ipso W.conversion.nat0.fast.zero.
Qed.

(* A shift by one place to the left doubles the number, modulo the number
 * of values.
 *)
(* Word.Theory.conversion.nat0.fast.doubling *)
Theorem doubling
  : forall (x : W.T),
      (W.convert.into.nat0.fast (W.double x)
        = (10 * W.convert.into.nat0.fast x) %. W.modulus)%nat0_fast.
Proof.
  intro x.
  ipso (W.conversion.nat0.fast.doubling &x).
Qed.

(* A shift by one place to the right halves the number. *)
(* Word.Theory.conversion.nat0.fast.halving *)
Theorem halving
  : forall (x : W.T),
      W.convert.into.nat0.fast (W.halve x) = Nat0.Fast.halve (W.convert.into.nat0.fast x).
Proof.
  intro x.
  ipso (W.conversion.nat0.fast.halving &x).
Qed.

Module highest. (* Word.Theory.conversion.nat0.fast.highest *)

(* A word whose highest bit is clear is read as a number below half the
 * number of values.
 *)
(* Word.Theory.conversion.nat0.fast.highest.clear *)
Theorem clear
  : forall (x : W.T),
      W.bit.highest x = Bit.Zero ->
      (W.convert.into.nat0.fast x < Nat0.Fast.halve (Nat0.Fast.Positive W.modulus))%nat0_fast.
Proof.
  intros x h.
  ipso (W.conversion.nat0.fast.highest.clear &x &h).
Qed.

(* A word whose highest bit is set is read as half the number of values or
 * more.
 *)
(* Word.Theory.conversion.nat0.fast.highest.set *)
Theorem set
  : forall (x : W.T),
      W.bit.highest x = Bit.One ->
      (Nat0.Fast.halve (Nat0.Fast.Positive W.modulus) <= W.convert.into.nat0.fast x)%nat0_fast.
Proof.
  intros x h.
  ipso (W.conversion.nat0.fast.highest.set &x &h).
Qed.

End highest. (* Word.Theory.conversion.nat0.fast.highest *)

Module halving. (* Word.Theory.conversion.nat0.fast.halving *)

(* A shift by one place to the right that keeps the highest bit halves the
 * number and, when that bit is set, adds half the number of values.
 *)
(* Word.Theory.conversion.nat0.fast.halving.signed *)
Theorem signed
  : forall (x : W.T),
      (W.convert.into.nat0.fast (W.halve.signed x)
        = Nat0.Fast.halve (W.convert.into.nat0.fast x)
          + Bit.convert.into.nat0.fast (W.bit.highest x)
            * Nat0.Fast.halve (Nat0.Fast.Positive W.modulus))%nat0_fast.
Proof.
  intro x.
  ipso (W.conversion.nat0.fast.halving.signed &x).
Qed.

End halving. (* Word.Theory.conversion.nat0.fast.halving *)

Module shifting. (* Word.Theory.conversion.nat0.fast.shifting *)

Local Abbreviation into := W.convert.into.nat0.fast (only parsing).

(* A shift of the bits to the left is the shift of the number, modulo the
 * number of values.
 *)
(* Word.Theory.conversion.nat0.fast.shifting.left *)
Theorem left
  : forall (x : W.T) (k : Nat0.Fast),
      (into (shift.left x k) = Nat0.Fast.shift.left (into x) k %. W.modulus)%nat0_fast.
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
        (Nat0.Fast.shift.left (y %. W.modulus) j %. W.modulus
          = Nat0.Fast.shift.left y j %. W.modulus)%nat0_fast.
  {
    intros y j.
    mutatis mutandis in |- *.
    let u := Nat.Fast.convert.into.nat W.modulus in |- *.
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
  lemma doubled : forall (v : Nat0.Fast), (Nat0.Fast.shift.left v 1 = 10 * v)%nat0_fast.
  {
    intros v.
    match &v with | Zero | Positive p end; quod idem est.
  }
  lemma once
    : forall (b : W.T),
        (into (shift.left.nat.fast b Nat.Fast.Unity)
          = Nat0.Fast.shift.left (into b) 1 %. W.modulus)%nat0_fast.
  {
    intros b.
    lemma unfolding : shift.left.nat.fast &b Nat.Fast.Unity = W.double &b.
    {
      quod idem est.
    }
    leibniz &unfolding, (W.conversion.nat0.fast.doubling &b), (&doubled (into &b)) in |- *.
    quod idem est.
  }
  lemma placed
    : forall (n : Nat.Fast) (b : W.T),
        (into (shift.left.nat.fast b n)
          = Nat0.Fast.shift.left (into b) (Nat0.Fast.Positive n) %. W.modulus)%nat0_fast.
  {
    intro n.
    match n with | Unity | AppendZero (n' by IH) | AppendOne (n' by IH) end per Nat.Fast.induction.
    - ipso &once.
    - intros b.
      lemma unfolding
        : shift.left.nat.fast &b (Nat.Fast.AppendZero &n')
          = shift.left.nat.fast (shift.left.nat.fast &b &n') &n'.
      {
        quod idem est.
      }
      lemma twice
        : forall (v : Nat0.Fast),
            Nat0.Fast.shift.left v (Nat0.Fast.Positive (Nat.Fast.AppendZero &n'))
            = Nat0.Fast.shift.left
                (Nat0.Fast.shift.left v (Nat0.Fast.Positive &n')) (Nat0.Fast.Positive &n').
      {
        intros v.
        quod idem est.
      }
      leibniz
        &unfolding,
        (&IH (shift.left.nat.fast &b &n')),
        (&IH &b),
        (&absorbed
          (Nat0.Fast.shift.left (into &b) (Nat0.Fast.Positive &n')) (Nat0.Fast.Positive &n')),
        (&twice (into &b))
        in |- *.
      quod idem est.
    - intros b.
      lemma unfolding
        : shift.left.nat.fast &b (Nat.Fast.AppendOne &n')
          = shift.left.nat.fast
              (shift.left.nat.fast (shift.left.nat.fast &b &n') &n') Nat.Fast.Unity.
      {
        quod idem est.
      }
      lemma thrice
        : forall (v : Nat0.Fast),
            Nat0.Fast.shift.left v (Nat0.Fast.Positive (Nat.Fast.AppendOne &n'))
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
        (&once (shift.left.nat.fast (shift.left.nat.fast &b &n') &n')),
        (&IH (shift.left.nat.fast &b &n')),
        (&IH &b),
        (&absorbed
          (Nat0.Fast.shift.left (into &b) (Nat0.Fast.Positive &n')) (Nat0.Fast.Positive &n')),
        (&absorbed
          (Nat0.Fast.shift.left
            (Nat0.Fast.shift.left (into &b) (Nat0.Fast.Positive &n'))
            (Nat0.Fast.Positive &n'))
          1%nat0_fast),
        (&thrice (into &b))
        in |- *.
      quod idem est.
  }
  lemma multiple
    : forall (v : Nat0.Fast),
        (Nat0.Fast.shift.left v (Nat0.Fast.Positive W.bits) %. W.modulus = 0)%nat0_fast.
  {
    intros v.
    let proof s := W.modulus.specification.
    mutatis mutandis in &s |- *.
    let u := Nat.Fast.convert.into.nat W.modulus in &s |- *.
    let t := Nat0.Positive (Nat.Fast.convert.into.nat W.bits) in &s |- *.
    let w := Nat0.Fast.convert.into.nat0 &v in |- *.
    leibniz (Nat0.shifting.left.multiplication &w &t), <- &s in |- *.
    match
      (Nat0.division.uniqueness (&w * Nat0.Positive &u)%n0 &u &w Nat0.Zero
        (conjoin (Nat0.addition.right.identity (&w * Nat0.Positive &u)%n0),
          (Nat0.positive.order.positivity &u)))
      with | _ rest end.
    ipso &rest.
  }
  lemma emptied : forall (b : W.T), into (shift.left.nat.fast b W.bits) = 0%nat0_fast.
  {
    intros b.
    leibniz (&placed W.bits &b), (&multiple (into &b)) in |- *.
    quod idem est.
  }
  lemma vanishing
    : forall (j : Nat0.Fast), (Nat0.Fast.shift.left 0 j %. W.modulus = 0)%nat0_fast.
  {
    intros j.
    mutatis mutandis in |- *.
    let u := Nat.Fast.convert.into.nat W.modulus in |- *.
    match
      (Nat0.division.uniqueness
        (Nat0.shift.left Nat0.Zero (Nat0.Fast.convert.into.nat0 &j)) &u Nat0.Zero Nat0.Zero
        (conjoin (Identity.reflexivity _), (Nat0.positive.order.positivity &u)))
      with | _ rest end.
    ipso &rest.
  }
  intros x k.
  match &k with | Zero | Positive n end.
  - lemma unchanged : shift.left &x 0%nat0_fast = &x.
    {
      quod idem est.
    }
    leibniz &unchanged in |- *.
    simpl Nat0.Fast.shift.left in |- *.
    let proof bound := W.conversion.nat0.fast.boundedness &x.
    mutatis mutandis in &bound |- *.
    ipso (symm (Nat0.modulo.identity _ _ &bound)).
  - match (Nat.Fast.compare &n W.bits) with | | | end |- c.
    + lemma reduced
        : shift.left &x (Nat0.Fast.Positive &n) = shift.left.nat.fast &x &n.
      {
        simpl shift.left in |- *.
        leibniz &c in |- *.
        quod idem est.
      }
      leibniz &reduced in |- *.
      ipso (&placed &n &x).
    + lemma cleared : shift.left &x (Nat0.Fast.Positive &n) = W.Zero.
      {
        simpl shift.left in |- *.
        leibniz &c in |- *.
        quod idem est.
      }
      match (Nat.Fast.comparison.specification &n W.bits) with | _ equality end.
      modus aequans &equality, &c |- e.
      leibniz
        &cleared, W.conversion.nat0.fast.zero, &e, <- (&placed W.bits &x), (&emptied &x)
        in |- *.
      quod idem est.
    + lemma cleared : shift.left &x (Nat0.Fast.Positive &n) = W.Zero.
      {
        simpl shift.left in |- *.
        leibniz &c in |- *.
        quod idem est.
      }
      modus aequans (Ordered.comparison.strict.transposition.specification &n W.bits), &c
        |- below.
      simpl Nat.Fast.LessThan in &below.
      match &below with | j e end.
      leibniz
        &cleared,
        W.conversion.nat0.fast.zero,
        <- &e,
        (&additivity (into &x) W.bits &j),
        <- (&absorbed
              (Nat0.Fast.shift.left (into &x) (Nat0.Fast.Positive W.bits))
              (Nat0.Fast.Positive &j)),
        <- (&placed W.bits &x),
        (&emptied &x),
        (&vanishing (Nat0.Fast.Positive &j))
        in |- *.
      quod idem est.
Qed.

(* A shift of the bits to the right is the shift of the number. *)
(* Word.Theory.conversion.nat0.fast.shifting.right *)
Theorem right
  : forall (x : W.T) (k : Nat0.Fast),
      into (shift.right x k) = Nat0.Fast.shift.right (into x) k.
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
  lemma halved
    : forall (v : Nat0.Fast), Nat0.Fast.shift.right v 1%nat0_fast = Nat0.Fast.halve v.
  {
    intros v.
    quod idem est.
  }
  lemma once
    : forall (b : W.T),
        into (shift.right.nat.fast b Nat.Fast.Unity)
        = Nat0.Fast.shift.right (into b) 1%nat0_fast.
  {
    intros b.
    lemma unfolding : shift.right.nat.fast &b Nat.Fast.Unity = W.halve &b.
    {
      quod idem est.
    }
    leibniz &unfolding, (W.conversion.nat0.fast.halving &b), (&halved (into &b)) in |- *.
    quod idem est.
  }
  lemma placed
    : forall (n : Nat.Fast) (b : W.T),
        into (shift.right.nat.fast b n)
        = Nat0.Fast.shift.right (into b) (Nat0.Fast.Positive n).
  {
    intro n.
    match n with | Unity | AppendZero (n' by IH) | AppendOne (n' by IH) end per Nat.Fast.induction.
    - ipso &once.
    - intros b.
      lemma unfolding
        : shift.right.nat.fast &b (Nat.Fast.AppendZero &n')
          = shift.right.nat.fast (shift.right.nat.fast &b &n') &n'.
      {
        quod idem est.
      }
      lemma twice
        : forall (v : Nat0.Fast),
            Nat0.Fast.shift.right v (Nat0.Fast.Positive (Nat.Fast.AppendZero &n'))
            = Nat0.Fast.shift.right
                (Nat0.Fast.shift.right v (Nat0.Fast.Positive &n')) (Nat0.Fast.Positive &n').
      {
        intros v.
        quod idem est.
      }
      leibniz
        &unfolding, (&IH (shift.right.nat.fast &b &n')), (&IH &b), (&twice (into &b))
        in |- *.
      quod idem est.
    - intros b.
      lemma unfolding
        : shift.right.nat.fast &b (Nat.Fast.AppendOne &n')
          = shift.right.nat.fast
              (shift.right.nat.fast (shift.right.nat.fast &b Nat.Fast.Unity) &n') &n'.
      {
        quod idem est.
      }
      lemma thrice
        : forall (v : Nat0.Fast),
            Nat0.Fast.shift.right v (Nat0.Fast.Positive (Nat.Fast.AppendOne &n'))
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
        (&IH (shift.right.nat.fast (shift.right.nat.fast &b Nat.Fast.Unity) &n')),
        (&IH (shift.right.nat.fast &b Nat.Fast.Unity)),
        (&once &b),
        (&thrice (into &b))
        in |- *.
      quod idem est.
  }
  lemma emptied : forall (b : W.T), into (shift.right.nat.fast b W.bits) = 0%nat0_fast.
  {
    intros b.
    leibniz (&placed W.bits &b) in |- *.
    let proof bound := W.conversion.nat0.fast.boundedness &b.
    let proof s := W.modulus.specification.
    mutatis mutandis in &bound, &s |- *.
    let w := Nat0.Fast.convert.into.nat0 (into &b) in &bound |- *.
    let u := Nat.Fast.convert.into.nat W.modulus in &bound, &s.
    let t := Nat.Fast.convert.into.nat W.bits in &s |- *.
    simpl Nat0.shift.left in &s.
    simpl Nat0.shift.right in |- *.
    simpl Nat0.power in &s.
    let d := Nat.power (Nat.Successor Nat.One) &t in &s |- *.
    leibniz (Nat0.multiplication.left.identity (Nat0.Positive &d)) in &s.
    leibniz &s in &bound.
    match
      (Nat0.division.uniqueness &w &d Nat0.Zero &w
        (conjoin (Nat0.addition.left.identity &w), &bound))
      with | quotient _ end.
    ipso &quotient.
  }
  lemma vanishing
    : forall (j : Nat.Fast),
        Nat0.Fast.shift.right 0%nat0_fast (Nat0.Fast.Positive j) = 0%nat0_fast.
  {
    intro j.
    match j with | Unity | AppendZero (j' by IH) | AppendOne (j' by IH) end per Nat.Fast.induction.
    - quod idem est.
    - lemma twice
        : Nat0.Fast.shift.right 0%nat0_fast (Nat0.Fast.Positive (Nat.Fast.AppendZero &j'))
          = Nat0.Fast.shift.right
              (Nat0.Fast.shift.right 0%nat0_fast (Nat0.Fast.Positive &j'))
              (Nat0.Fast.Positive &j').
      {
        quod idem est.
      }
      leibniz &twice, &IH in |- *.
      ipso &IH.
    - lemma thrice
        : Nat0.Fast.shift.right 0%nat0_fast (Nat0.Fast.Positive (Nat.Fast.AppendOne &j'))
          = Nat0.Fast.shift.right
              (Nat0.Fast.shift.right 0%nat0_fast (Nat0.Fast.Positive &j'))
              (Nat0.Fast.Positive &j').
      {
        quod idem est.
      }
      leibniz &thrice, &IH in |- *.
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
  - match (Nat.Fast.compare &n W.bits) with | | | end |- c.
    + lemma reduced
        : shift.right &x (Nat0.Fast.Positive &n) = shift.right.nat.fast &x &n.
      {
        simpl shift.right in |- *.
        leibniz &c in |- *.
        quod idem est.
      }
      leibniz &reduced in |- *.
      ipso (&placed &n &x).
    + lemma cleared : shift.right &x (Nat0.Fast.Positive &n) = W.Zero.
      {
        simpl shift.right in |- *.
        leibniz &c in |- *.
        quod idem est.
      }
      match (Nat.Fast.comparison.specification &n W.bits) with | _ equality end.
      modus aequans &equality, &c |- e.
      leibniz
        &cleared, W.conversion.nat0.fast.zero, &e, <- (&placed W.bits &x), (&emptied &x)
        in |- *.
      quod idem est.
    + lemma cleared : shift.right &x (Nat0.Fast.Positive &n) = W.Zero.
      {
        simpl shift.right in |- *.
        leibniz &c in |- *.
        quod idem est.
      }
      modus aequans (Ordered.comparison.strict.transposition.specification &n W.bits), &c
        |- below.
      simpl Nat.Fast.LessThan in &below.
      match &below with | j e end.
      leibniz
        &cleared,
        W.conversion.nat0.fast.zero,
        <- &e,
        (&additivity (into &x) W.bits &j),
        <- (&placed W.bits &x),
        (&emptied &x),
        (&vanishing &j)
        in |- *.
      quod idem est.
Qed.

End shifting. (* Word.Theory.conversion.nat0.fast.shifting *)

End fast. (* Word.Theory.conversion.nat0.fast *)

End nat0. (* Word.Theory.conversion.nat0 *)

End conversion. (* Word.Theory.conversion *)

Module flipping. (* Word.Theory.flipping *)

(* Word.Theory.flipping.involution *)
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

End flipping. (* Word.Theory.flipping *)

Module conjunction. (* Word.Theory.conjunction *)

(* Word.Theory.conjunction.associativity *)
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

(* Word.Theory.conjunction.commutativity *)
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

(* Word.Theory.conjunction.identity *)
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

(* Word.Theory.conjunction.idempotence *)
Theorem idempotence : forall (x : W.T), x &. x = x.
Proof.
  intros x.
  lemma bytes
    : W.convert.into.bytes Endian.Big (&x &. &x) = W.convert.into.bytes Endian.Big &x.
  {
    leibniz
      (W.conversion.bytes.conjunction Endian.Big &x &x),
      (List.zipping.with'.diagonal Byte.and (fun (b : Byte) . b)
        Byte.conjunction.idempotence (W.convert.into.bytes Endian.Big &x))
      in |- *.
    ipso (List.mapping.identity (W.convert.into.bytes Endian.Big &x)).
  }
  ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

Module left. (* Word.Theory.conjunction.left *)

Module distributivity. (* Word.Theory.conjunction.left.distributivity *)

Module over. (* Word.Theory.conjunction.left.distributivity.over *)

(* Word.Theory.conjunction.left.distributivity.over.sejunction *)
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

End over. (* Word.Theory.conjunction.left.distributivity.over *)

End distributivity. (* Word.Theory.conjunction.left.distributivity *)

End left. (* Word.Theory.conjunction.left *)

Module right. (* Word.Theory.conjunction.right *)

Module distributivity. (* Word.Theory.conjunction.right.distributivity *)

Module over. (* Word.Theory.conjunction.right.distributivity.over *)

(* Word.Theory.conjunction.right.distributivity.over.sejunction *)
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

End over. (* Word.Theory.conjunction.right.distributivity.over *)

End distributivity. (* Word.Theory.conjunction.right.distributivity *)

End right. (* Word.Theory.conjunction.right *)

Module distributivity. (* Word.Theory.conjunction.distributivity *)

Module over. (* Word.Theory.conjunction.distributivity.over *)

(* Word.Theory.conjunction.distributivity.over.sejunction *)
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

End over. (* Word.Theory.conjunction.distributivity.over *)

End distributivity. (* Word.Theory.conjunction.distributivity *)

End conjunction. (* Word.Theory.conjunction *)

Module disjunction. (* Word.Theory.disjunction *)

(* Word.Theory.disjunction.associativity *)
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

(* Word.Theory.disjunction.commutativity *)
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

(* Word.Theory.disjunction.identity *)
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

(* Word.Theory.disjunction.idempotence *)
Theorem idempotence : forall (x : W.T), x |. x = x.
Proof.
  intros x.
  lemma bytes
    : W.convert.into.bytes Endian.Big (&x |. &x) = W.convert.into.bytes Endian.Big &x.
  {
    leibniz
      (W.conversion.bytes.disjunction Endian.Big &x &x),
      (List.zipping.with'.diagonal Byte.or (fun (b : Byte) . b)
        Byte.disjunction.idempotence (W.convert.into.bytes Endian.Big &x))
      in |- *.
    ipso (List.mapping.identity (W.convert.into.bytes Endian.Big &x)).
  }
  ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

End disjunction. (* Word.Theory.disjunction *)

Module sejunction. (* Word.Theory.sejunction *)

(* Word.Theory.sejunction.associativity *)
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

(* Word.Theory.sejunction.commutativity *)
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

(* Word.Theory.sejunction.identity *)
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

(* Word.Theory.sejunction.irreflexivity *)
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

(* Word.Theory.sejunction.inverse *)
Theorem inverse
  : forall (x : W.T), (x ^. x = W.Zero) /\ (x ^. x = W.Zero).
Proof.
  intros x.
  divide et impera; ipso (sejunction.irreflexivity &x).
Qed.

End sejunction. (* Word.Theory.sejunction *)

Module equality. (* Word.Theory.equality *)

(* Word.Theory.equality.reflection *)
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

End equality. (* Word.Theory.equality *)

Module rotation. (* Word.Theory.rotation *)

(* A number leaves no remainder by itself. *)
(* Word.Theory.rotation.remainder_vanishing *)
Local Lemma remainder_vanishing
  : forall (m : Nat.Fast), (Nat0.Fast.Positive m %. m = 0)%nat0_fast.
Proof.
  intros m.
  mutatis mutandis in |- *.
  let d := Nat.Fast.convert.into.nat &m in |- *.
  ipso
    (modus aequans
      (Nat0.divisibility.remainder (Nat0.Positive &d) &d),
      (Nat0.divisibility.reflexivity (Nat0.Positive &d))).
Qed.

Module left. (* Word.Theory.rotation.left *)

(* Word.Theory.rotation.left.period *)
Theorem period : forall (x : W.T), rotate.left x W.bits = x.
Proof.
  intros x.
  simpl rotate.left in |- *.
  leibniz (remainder_vanishing W.bits) in |- *.
  quod idem est.
Qed.

(* Word.Theory.rotation.left.inverse *)
Theorem inverse
  : forall (x : W.T) (k : Nat0.Fast), rotate.right (rotate.left x k) k = x.
Proof.
  lemma placed
    : forall (y : W.T),
        rotate.right.nat.fast (rotate.left.nat.fast y Nat.Fast.Unity) Nat.Fast.Unity = y.
  {
    ipso W.rotation.left.once.inverse.
  }
  lemma undone
    : forall (n : Nat.Fast) (y : W.T), rotate.right.nat.fast (rotate.left.nat.fast y n) n = y.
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
  match ((&k %. W.bits)%nat0_fast) with | Zero | Positive n end.
  - quod idem est.
  - ipso (&undone &n &x).
Qed.

End left. (* Word.Theory.rotation.left *)

Module right. (* Word.Theory.rotation.right *)

(* Word.Theory.rotation.right.period *)
Theorem period : forall (x : W.T), rotate.right x W.bits = x.
Proof.
  intros x.
  simpl rotate.right in |- *.
  leibniz (remainder_vanishing W.bits) in |- *.
  quod idem est.
Qed.

(* Word.Theory.rotation.right.inverse *)
Theorem inverse
  : forall (x : W.T) (k : Nat0.Fast), rotate.left (rotate.right x k) k = x.
Proof.
  lemma placed
    : forall (y : W.T),
        rotate.left.nat.fast (rotate.right.nat.fast y Nat.Fast.Unity) Nat.Fast.Unity = y.
  {
    ipso W.rotation.right.once.inverse.
  }
  lemma undone
    : forall (n : Nat.Fast) (y : W.T), rotate.left.nat.fast (rotate.right.nat.fast y n) n = y.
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
  match ((&k %. W.bits)%nat0_fast) with | Zero | Positive n end.
  - quod idem est.
  - ipso (&undone &n &x).
Qed.

End right. (* Word.Theory.rotation.right *)

End rotation. (* Word.Theory.rotation *)

End Theory. (* Word.Theory *)
