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
From Principia Require Import Types.Typeclass.Add.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Functor.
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
From Principia Require Import Types.Typeclass.Pow.
From Principia Require Import Types.Typeclass.Xnor.
From Principia Require Import Types.Typeclass.Xor.

(* What a word of any width provides: its operations, its conversions to and
 * from bytes, and facts about them. Each [Parameter] is a field that every
 * width fills, not an axiom; they are [Inline], so the laws a width includes
 * are stated with its own operations and instances, such as [Word.W32.and]
 * and [Word.W32.W32_and].
 *
 * Most facts say what an operation does to the bytes: [and x y] is [Byte.and]
 * byte by byte, and so on. A width proves them by computation, and [Model]
 * turns them into the laws of the width.
 *)
Module Type Width. (* Word.Width *)

(* Word.Width.T *)
Parameter Inline T : \Universe.

(* The number of bits, after which a rotation comes back. *)
(* Word.Width.bits *)
Parameter Inline bits : \Nat.Fast.

(* The number of values, two to the power of [bits]. *)
(* Word.Width.modulus *)
Parameter Inline modulus : \Nat.Fast.

(* Word.Width.Zero *)
Parameter Inline Zero : T.
(* Word.Width.not *)
Parameter Inline not : T -> T.
(* Word.Width.Not_instance *)
Parameter Inline Not_instance : Not T T.
#[local]
Existing Instance Not_instance.
(* Word.Width.and *)
Parameter Inline and : T -> T -> T.
(* Word.Width.And_instance *)
Parameter Inline And_instance : And T T T.
#[local]
Existing Instance And_instance.
(* Word.Width.or *)
Parameter Inline or : T -> T -> T.
(* Word.Width.Or_instance *)
Parameter Inline Or_instance : Or T T T.
#[local]
Existing Instance Or_instance.
(* Word.Width.xor *)
Parameter Inline xor : T -> T -> T.
(* Word.Width.Xor_instance *)
Parameter Inline Xor_instance : Xor T T T.
#[local]
Existing Instance Xor_instance.
(* Word.Width.Nand_instance *)
Parameter Inline Nand_instance : Nand T T T.
#[local]
Existing Instance Nand_instance.
(* Word.Width.Nor_instance *)
Parameter Inline Nor_instance : Nor T T T.
#[local]
Existing Instance Nor_instance.
(* Word.Width.Xnor_instance *)
Parameter Inline Xnor_instance : Xnor T T T.
#[local]
Existing Instance Xnor_instance.
(* Word.Width.Implies_instance *)
Parameter Inline Implies_instance : Implies T T T.
#[local]
Existing Instance Implies_instance.
(* Word.Width.Nimplies_instance *)
Parameter Inline Nimplies_instance : Nimplies T T T.
#[local]
Existing Instance Nimplies_instance.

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

Module represent. (* Word.Width.represent *)

(* Word.Width.represent.bytes *)
Parameter Inline bytes : Endian -> T -> \List[Byte].

Module nat0. (* Word.Width.represent.nat0 *)

(* The bits read as a number in base two, the most significant first. *)
(* Word.Width.represent.nat0.fast *)
Parameter Inline fast : T -> \Nat0.Fast.

End nat0. (* Word.Width.represent.nat0 *)

End represent. (* Word.Width.represent *)

Module interpret. (* Word.Width.interpret *)

(* Word.Width.interpret.bytes *)
Parameter Inline bytes : Endian -> \List[Byte] -> Option T.

Module nat0. (* Word.Width.interpret.nat0 *)

(* The lowest [bits] bits of a number. *)
(* Word.Width.interpret.nat0.fast *)
Parameter Inline fast : \Nat0.Fast -> T.

End nat0. (* Word.Width.interpret.nat0 *)

End interpret. (* Word.Width.interpret *)

(* Word.Width.equal_to *)
Parameter Inline equal_to : T -> T -> \Bool.

Module Law. (* Word.Width.Law *)

(* What each gate's word is, by the width's operations. *)
Module not. (* Word.Width.Law.not *)

(* Word.Width.Law.not.specification *)
Parameter specification : \forall (x : T), \not x = not x.

End not. (* Word.Width.Law.not *)

Module and. (* Word.Width.Law.and *)

(* Word.Width.Law.and.specification *)
Parameter specification : \forall (x : T) (y : T), x \and y = and x y.

End and. (* Word.Width.Law.and *)

Module or. (* Word.Width.Law.or *)

(* Word.Width.Law.or.specification *)
Parameter specification : \forall (x : T) (y : T), x \or y = or x y.

End or. (* Word.Width.Law.or *)

Module xor. (* Word.Width.Law.xor *)

(* Word.Width.Law.xor.specification *)
Parameter specification : \forall (x : T) (y : T), x \xor y = xor x y.

End xor. (* Word.Width.Law.xor *)

Module nand. (* Word.Width.Law.nand *)

(* Word.Width.Law.nand.specification *)
Parameter specification : \forall (x : T) (y : T), x \nand y = \not (x \and y).

End nand. (* Word.Width.Law.nand *)

Module nor. (* Word.Width.Law.nor *)

(* Word.Width.Law.nor.specification *)
Parameter specification : \forall (x : T) (y : T), x \nor y = \not (x \or y).

End nor. (* Word.Width.Law.nor *)

Module xnor. (* Word.Width.Law.xnor *)

(* Word.Width.Law.xnor.specification *)
Parameter specification : \forall (x : T) (y : T), x \xnor y = \not (x \xor y).

End xnor. (* Word.Width.Law.xnor *)

Module implies. (* Word.Width.Law.implies *)

(* Word.Width.Law.implies.specification *)
Parameter specification : \forall (x : T) (y : T), x \implies y = (\not x) \or y.

End implies. (* Word.Width.Law.implies *)

Module nimplies. (* Word.Width.Law.nimplies *)

(* Word.Width.Law.nimplies.specification *)
Parameter specification : \forall (x : T) (y : T), x \nimplies y = x \and (\not y).

End nimplies. (* Word.Width.Law.nimplies *)

Module modulus. (* Word.Width.Law.modulus *)

(* Word.Width.Law.modulus.specification *)
Parameter specification
  : (modulus \into \Nat0.Fast) = Nat0.Fast.shift.left 1%nat0_fast (bits \into \Nat0.Fast).

End modulus. (* Word.Width.Law.modulus *)

Module representation. (* Word.Width.Law.representation *)

Module bytes. (* Word.Width.Law.representation.bytes *)

(* [Zero] is a zero byte in every place of a word, so it has as many as
 * [x], whichever word [x] is.
 *)
(* Word.Width.Law.representation.bytes.zero *)
Parameter zero
  : \forall (e : Endian) (x : T),
      represent.bytes e Zero = (\fun (b : Byte) . Byte.Zero) \map (represent.bytes e x).

(* Word.Width.Law.representation.bytes.not *)
Parameter not
  : \forall (e : Endian) (x : T),
      represent.bytes e (not x) = (\not) \map (represent.bytes e x).

(* Word.Width.Law.representation.bytes.and *)
Parameter and
  : \forall (e : Endian) (x : T) (y : T),
      represent.bytes e (and x y)
      = List.zip.avec (\and) (represent.bytes e x) (represent.bytes e y).

(* Word.Width.Law.representation.bytes.or *)
Parameter or
  : \forall (e : Endian) (x : T) (y : T),
      represent.bytes e (or x y)
      = List.zip.avec (\or) (represent.bytes e x) (represent.bytes e y).

(* Word.Width.Law.representation.bytes.xor *)
Parameter xor
  : \forall (e : Endian) (x : T) (y : T),
      represent.bytes e (xor x y)
      = List.zip.avec (\xor) (represent.bytes e x) (represent.bytes e y).

(* Word.Width.Law.representation.bytes.equality *)
Parameter equality
  : \forall (x : T) (y : T),
      equal_to x y
      = List.equal_to Byte.equal_to
          (represent.bytes Endian.Big x) (represent.bytes Endian.Big y).

End bytes. (* Word.Width.Law.representation.bytes *)

Module nat0. (* Word.Width.Law.representation.nat0 *)

Module fast. (* Word.Width.Law.representation.nat0.fast *)

(* Word.Width.Law.representation.nat0.fast.boundedness *)
Parameter boundedness
  : \forall (x : T), (represent.nat0.fast x < (modulus \into \Nat0.Fast))%nat0_fast.

(* Word.Width.Law.representation.nat0.fast.reduction *)
Parameter reduction
  : \forall (n : \Nat0.Fast),
      represent.nat0.fast (interpret.nat0.fast n) = (n \modulo modulus).

(* Word.Width.Law.representation.nat0.fast.zero *)
Parameter zero : represent.nat0.fast Zero = 0%nat0_fast.

(* [10] is two in binary digits. *)
(* Word.Width.Law.representation.nat0.fast.doubling *)
Parameter doubling
  : \forall (x : T),
      (represent.nat0.fast (double x)
      = (10 \mul represent.nat0.fast x) \modulo modulus)%nat0_fast.

(* Word.Width.Law.representation.nat0.fast.halving *)
Parameter halving
  : \forall (x : T),
      represent.nat0.fast (halve x) = Nat0.Fast.halve (represent.nat0.fast x).

Module highest. (* Word.Width.Law.representation.nat0.fast.highest *)

(* Word.Width.Law.representation.nat0.fast.highest.clear *)
Parameter clear
  : \forall (x : T),
      bit.highest x = Bit.Zero ->
      (represent.nat0.fast x < Nat0.Fast.halve (modulus \into \Nat0.Fast))%nat0_fast.

(* Word.Width.Law.representation.nat0.fast.highest.set *)
Parameter set
  : \forall (x : T),
      bit.highest x = Bit.One ->
      (Nat0.Fast.halve (modulus \into \Nat0.Fast) <= represent.nat0.fast x)%nat0_fast.

End highest. (* Word.Width.Law.representation.nat0.fast.highest *)

Module halving. (* Word.Width.Law.representation.nat0.fast.halving *)

(* Word.Width.Law.representation.nat0.fast.halving.signed *)
Parameter signed
  : \forall (x : T),
      (represent.nat0.fast (halve.signed x)
        = Nat0.Fast.halve (represent.nat0.fast x)
          \add (bit.highest x \into \Nat0.Fast)
            \mul Nat0.Fast.halve (modulus \into \Nat0.Fast)).

End halving. (* Word.Width.Law.representation.nat0.fast.halving *)

End fast. (* Word.Width.Law.representation.nat0.fast *)

End nat0. (* Word.Width.Law.representation.nat0 *)

End representation. (* Word.Width.Law.representation *)

Module interpretation. (* Word.Width.Law.interpretation *)

Module bytes. (* Word.Width.Law.interpretation.bytes *)

(* Word.Width.Law.interpretation.bytes.section *)
Parameter section
  : \forall (e : Endian) (x : T), interpret.bytes e (represent.bytes e x) = Some x.

End bytes. (* Word.Width.Law.interpretation.bytes *)

Module nat0. (* Word.Width.Law.interpretation.nat0 *)

Module fast. (* Word.Width.Law.interpretation.nat0.fast *)

(* Word.Width.Law.interpretation.nat0.fast.section *)
Parameter section
  : \forall (x : T), interpret.nat0.fast (represent.nat0.fast x) = x.

End fast. (* Word.Width.Law.interpretation.nat0.fast *)

End nat0. (* Word.Width.Law.interpretation.nat0 *)

End interpretation. (* Word.Width.Law.interpretation *)

Module rotation. (* Word.Width.Law.rotation *)

Module left. (* Word.Width.Law.rotation.left *)

Module once. (* Word.Width.Law.rotation.left.once *)

(* Word.Width.Law.rotation.left.once.inverse *)
Parameter inverse : \forall (x : T), rotate.right.once (rotate.left.once x) = x.

End once. (* Word.Width.Law.rotation.left.once *)

End left. (* Word.Width.Law.rotation.left *)

Module right. (* Word.Width.Law.rotation.right *)

Module once. (* Word.Width.Law.rotation.right.once *)

(* Word.Width.Law.rotation.right.once.inverse *)
Parameter inverse : \forall (x : T), rotate.left.once (rotate.right.once x) = x.

End once. (* Word.Width.Law.rotation.right.once *)

End right. (* Word.Width.Law.rotation.right *)

End rotation. (* Word.Width.Law.rotation *)

End Law. (* Word.Width.Law *)

End Width. (* Word.Width *)

(* The laws of the bitwise operations, for every width, each proved from the
 * law of [Byte] in every byte.
 *)
Module Model (W : Width). (* Word.Model *)

(* The gates that [W] gives, for the words. *)
#[local]
Existing Instance W.Not_instance.
#[local]
Existing Instance W.And_instance.
#[local]
Existing Instance W.Or_instance.
#[local]
Existing Instance W.Xor_instance.
#[local]
Existing Instance W.Nand_instance.
#[local]
Existing Instance W.Nor_instance.
#[local]
Existing Instance W.Xnor_instance.
#[local]
Existing Instance W.Implies_instance.
#[local]
Existing Instance W.Nimplies_instance.

Module shift. (* Word.Model.shift *)

Module left. (* Word.Model.shift.left *)

Module nat. (* Word.Model.shift.left.nat *)

(* [x] moved [k] places to the left, a 0 at each place it leaves: a shift by
 * [2k'] is two shifts by [k'], and one by [2k' \add 1] a shift by one more.
 *)
(* Word.Model.shift.left.nat.fast *)
(* [W.T -> \Nat.Fast -> W.T] *)
Fixpoint fast (x : W.T) (k : \Nat.Fast) : W.T :=
  match k with
  | Nat.Fast.Unity         => W.double x
  | Nat.Fast.AppendZero k' => fast (fast x k') k'
  | Nat.Fast.AppendOne k'  => W.double (fast (fast x k') k')
  end.

End nat. (* Word.Model.shift.left.nat *)

End left. (* Word.Model.shift.left *)

Module right. (* Word.Model.shift.right *)

Module nat. (* Word.Model.shift.right.nat *)

(* [x] moved [k] places to the right, a 0 at each place it leaves. *)
(* Word.Model.shift.right.nat.fast *)
(* [W.T -> \Nat.Fast -> W.T] *)
Fixpoint fast (x : W.T) (k : \Nat.Fast) : W.T :=
  match k with
  | Nat.Fast.Unity         => W.halve x
  | Nat.Fast.AppendZero k' => fast (fast x k') k'
  | Nat.Fast.AppendOne k'  => fast (fast (W.halve x) k') k'
  end.

End nat. (* Word.Model.shift.right.nat *)

Module signed. (* Word.Model.shift.right.signed *)

Module nat. (* Word.Model.shift.right.signed.nat *)

(* [x] moved [k] places to the right, a copy of its highest bit at each
 * place it leaves.
 *)
(* Word.Model.shift.right.signed.nat.fast *)
(* [W.T -> \Nat.Fast -> W.T] *)
Fixpoint fast (x : W.T) (k : \Nat.Fast) : W.T :=
  match k with
  | Nat.Fast.Unity         => W.halve.signed x
  | Nat.Fast.AppendZero k' => fast (fast x k') k'
  | Nat.Fast.AppendOne k'  => fast (fast (W.halve.signed x) k') k'
  end.

End nat. (* Word.Model.shift.right.signed.nat *)

End signed. (* Word.Model.shift.right.signed *)

(* [x] moved [k] places to the right, its highest bit copied in; after
 * [W.bits] places every bit is that copy, so a larger [k] moves by [W.bits].
 *)
(* Word.Model.shift.right.signed *)
(* [W.T -> \Nat0.Fast -> W.T] *)
Definition signed := \fun (x : W.T) (k : \Nat0.Fast) .
  match k with
  | Nat0.Fast.Zero       => x
  | Nat0.Fast.Positive n =>
      match (n <=> W.bits) with
      | Comparison.Less => signed.nat.fast x n
      | _               => signed.nat.fast x W.bits
      end
  end.

End right. (* Word.Model.shift.right *)

(* [x] moved [k] places to the left; a shift by [W.bits] or more leaves no
 * bit of [x].
 *)
(* Word.Model.shift.left *)
(* [W.T -> \Nat0.Fast -> W.T] *)
Definition left := \fun (x : W.T) (k : \Nat0.Fast) .
  match k with
  | Nat0.Fast.Zero       => x
  | Nat0.Fast.Positive n =>
      match (n <=> W.bits) with
      | Comparison.Less => left.nat.fast x n
      | _               => W.Zero
      end
  end.

(* [x] moved [k] places to the right. *)
(* Word.Model.shift.right *)
(* [W.T -> \Nat0.Fast -> W.T] *)
Definition right := \fun (x : W.T) (k : \Nat0.Fast) .
  match k with
  | Nat0.Fast.Zero       => x
  | Nat0.Fast.Positive n =>
      match (n <=> W.bits) with
      | Comparison.Less => right.nat.fast x n
      | _               => W.Zero
      end
  end.

End shift. (* Word.Model.shift *)

Module rotate. (* Word.Model.rotate *)

Module left. (* Word.Model.rotate.left *)

(* Word.Model.rotate.left.once *)
(* [W.T -> W.T] *)
Definition once := W.rotate.left.once.

Module nat. (* Word.Model.rotate.left.nat *)

(* [k] places toward the most significant end, each bit leaving there coming
 * back at the other, read off the bits of [k]: [k :: 0] rotates by [k]
 * twice, [k :: 1] twice and then one place.
 *)
(* Word.Model.rotate.left.nat.fast *)
(* [W.T -> \Nat.Fast -> W.T] *)
Fixpoint fast (x : W.T) (k : \Nat.Fast) : W.T :=
  match k with
  | Nat.Fast.Unity         => once x
  | Nat.Fast.AppendZero k' => fast (fast x k') k'
  | Nat.Fast.AppendOne k'  => once (fast (fast x k') k')
  end.

End nat. (* Word.Model.rotate.left.nat *)

End left. (* Word.Model.rotate.left *)

Module right. (* Word.Model.rotate.right *)

(* Word.Model.rotate.right.once *)
(* [W.T -> W.T] *)
Definition once := W.rotate.right.once.

Module nat. (* Word.Model.rotate.right.nat *)

(* [k] places toward the least significant end, each bit leaving there
 * coming back at the other; [k :: 1] takes its one place first, the reverse
 * of [rotate.left.nat.fast], so that each undoes the other.
 *)
(* Word.Model.rotate.right.nat.fast *)
(* [W.T -> \Nat.Fast -> W.T] *)
Fixpoint fast (x : W.T) (k : \Nat.Fast) : W.T :=
  match k with
  | Nat.Fast.Unity         => once x
  | Nat.Fast.AppendZero k' => fast (fast x k') k'
  | Nat.Fast.AppendOne k'  => fast (fast (once x) k') k'
  end.

End nat. (* Word.Model.rotate.right.nat *)

End right. (* Word.Model.rotate.right *)

(* A rotation by [W.bits] places gives the word back, so [k] is taken modulo
 * [W.bits] first.
 *)
(* Word.Model.rotate.left *)
(* [W.T -> \Nat0.Fast -> W.T] *)
Definition left := \fun (x : W.T) (k : \Nat0.Fast) .
  match (k \modulo W.bits) with
  | Nat0.Fast.Zero       => x
  | Nat0.Fast.Positive n => left.nat.fast x n
  end.

(* As [rotate.left], [k] taken modulo [W.bits] first. *)
(* Word.Model.rotate.right *)
(* [W.T -> \Nat0.Fast -> W.T] *)
Definition right := \fun (x : W.T) (k : \Nat0.Fast) .
  match (k \modulo W.bits) with
  | Nat0.Fast.Zero       => x
  | Nat0.Fast.Positive n => right.nat.fast x n
  end.

End rotate. (* Word.Model.rotate *)

Module Law. (* Word.Model.Law *)

Module modulus. (* Word.Model.Law.modulus *)

(* The number of values is two to the power of the number of bits. *)
(* Word.Model.Law.modulus.specification *)
Theorem specification
  : (W.modulus \into \Nat0.Fast)
    = Nat0.Fast.shift.left 1%nat0_fast (W.bits \into \Nat0.Fast).
Proof.
  ipso W.Law.modulus.specification.
Qed.

End modulus. (* Word.Model.Law.modulus *)

Module representation. (* Word.Model.Law.representation *)

Module bytes. (* Word.Model.Law.representation.bytes *)

(* Two words laid out alike are one word. *)
(* Word.Model.Law.representation.bytes.injectivity *)
Theorem injectivity
  : \forall (e : Endian) (x : W.T) (y : W.T),
      W.represent.bytes e x = W.represent.bytes e y -> x = y.
Proof.
  intros e x y h.
  let proof sx := W.Law.interpretation.bytes.section &e &x.
  let proof sy := W.Law.interpretation.bytes.section &e &y.
  leibniz &h in &sx.
  leibniz &sy in &sx.
  ipso (Option.Law.some.injectivity &sx).
Qed.

(* Word.Model.Law.representation.bytes.zero *)
Theorem zero
  : \forall (e : Endian) (x : W.T),
      W.represent.bytes e W.Zero
      = (\fun (b : Byte) . Byte.Zero) \map (W.represent.bytes e x).
Proof.
  intros e x.
  ipso (W.Law.representation.bytes.zero &e &x).
Qed.

(* Word.Model.Law.representation.bytes.not *)
Theorem not
  : \forall (e : Endian) (x : W.T),
      W.represent.bytes e (\not x) = (\not) \map (W.represent.bytes e x).
Proof.
  intros e x.
  leibniz (W.Law.not.specification &x) in |- *.
  ipso (W.Law.representation.bytes.not &e &x).
Qed.

(* Word.Model.Law.representation.bytes.and *)
Theorem and
  : \forall (e : Endian) (x : W.T) (y : W.T),
      W.represent.bytes e (x \and y)
      = List.zip.avec (\and) (W.represent.bytes e x) (W.represent.bytes e y).
Proof.
  intros e x y.
  leibniz (W.Law.and.specification &x &y) in |- *.
  ipso (W.Law.representation.bytes.and &e &x &y).
Qed.

(* Word.Model.Law.representation.bytes.or *)
Theorem or
  : \forall (e : Endian) (x : W.T) (y : W.T),
      W.represent.bytes e (x \or y)
      = List.zip.avec (\or) (W.represent.bytes e x) (W.represent.bytes e y).
Proof.
  intros e x y.
  leibniz (W.Law.or.specification &x &y) in |- *.
  ipso (W.Law.representation.bytes.or &e &x &y).
Qed.

(* Word.Model.Law.representation.bytes.xor *)
Theorem xor
  : \forall (e : Endian) (x : W.T) (y : W.T),
      W.represent.bytes e (x \xor y)
      = List.zip.avec (\xor) (W.represent.bytes e x) (W.represent.bytes e y).
Proof.
  intros e x y.
  leibniz (W.Law.xor.specification &x &y) in |- *.
  ipso (W.Law.representation.bytes.xor &e &x &y).
Qed.

(* Word.Model.Law.representation.bytes.equality *)
Theorem equality
  : \forall (x : W.T) (y : W.T),
      W.equal_to x y
      = List.equal_to Byte.equal_to
          (W.represent.bytes Endian.Big x) (W.represent.bytes Endian.Big y).
Proof.
  intros x y.
  ipso (W.Law.representation.bytes.equality &x &y).
Qed.

End bytes. (* Word.Model.Law.representation.bytes *)

Module nat0. (* Word.Model.Law.representation.nat0 *)

Module fast. (* Word.Model.Law.representation.nat0.fast *)

(* The number a word is read as is below the number of its values. *)
(* Word.Model.Law.representation.nat0.fast.boundedness *)
Theorem boundedness
  : \forall (x : W.T),
      (W.represent.nat0.fast x < (W.modulus \into \Nat0.Fast))%nat0_fast.
Proof.
  intro x.
  ipso (W.Law.representation.nat0.fast.boundedness &x).
Qed.

(* A number written as a word and read back is its remainder by the number
 * of values.
 *)
(* Word.Model.Law.representation.nat0.fast.reduction *)
Theorem reduction
  : \forall (n : \Nat0.Fast),
      W.represent.nat0.fast (W.interpret.nat0.fast n) = (n \modulo W.modulus).
Proof.
  intro n.
  ipso (W.Law.representation.nat0.fast.reduction &n).
Qed.

(* Word.Model.Law.representation.nat0.fast.zero *)
Theorem zero : W.represent.nat0.fast W.Zero = 0%nat0_fast.
Proof.
  ipso W.Law.representation.nat0.fast.zero.
Qed.

(* A shift by one place to the left doubles the number, modulo the number
 * of values.
 *)
(* Word.Model.Law.representation.nat0.fast.doubling *)
Theorem doubling
  : \forall (x : W.T),
      (W.represent.nat0.fast (W.double x)
        = (10 \mul W.represent.nat0.fast x) \modulo W.modulus)%nat0_fast.
Proof.
  intro x.
  ipso (W.Law.representation.nat0.fast.doubling &x).
Qed.

(* A shift by one place to the right halves the number. *)
(* Word.Model.Law.representation.nat0.fast.halving *)
Theorem halving
  : \forall (x : W.T),
      W.represent.nat0.fast (W.halve x) = Nat0.Fast.halve (W.represent.nat0.fast x).
Proof.
  intro x.
  ipso (W.Law.representation.nat0.fast.halving &x).
Qed.

Module highest. (* Word.Model.Law.representation.nat0.fast.highest *)

(* A word whose highest bit is clear is read as a number below half the
 * number of values.
 *)
(* Word.Model.Law.representation.nat0.fast.highest.clear *)
Theorem clear
  : \forall (x : W.T),
      W.bit.highest x = Bit.Zero ->
      (W.represent.nat0.fast x < Nat0.Fast.halve (W.modulus \into \Nat0.Fast))%nat0_fast.
Proof.
  intros x h.
  ipso (W.Law.representation.nat0.fast.highest.clear &x &h).
Qed.

(* A word whose highest bit is set is read as half the number of values or
 * more.
 *)
(* Word.Model.Law.representation.nat0.fast.highest.set *)
Theorem set
  : \forall (x : W.T),
      W.bit.highest x = Bit.One ->
      (Nat0.Fast.halve (W.modulus \into \Nat0.Fast) <= W.represent.nat0.fast x)%nat0_fast.
Proof.
  intros x h.
  ipso (W.Law.representation.nat0.fast.highest.set &x &h).
Qed.

End highest. (* Word.Model.Law.representation.nat0.fast.highest *)

Module halving. (* Word.Model.Law.representation.nat0.fast.halving *)

(* A shift by one place to the right that keeps the highest bit halves the
 * number and, when that bit is set, adds half the number of values.
 *)
(* Word.Model.Law.representation.nat0.fast.halving.signed *)
Theorem signed
  : \forall (x : W.T),
      (W.represent.nat0.fast (W.halve.signed x)
        = Nat0.Fast.halve (W.represent.nat0.fast x)
          \add (W.bit.highest x \into \Nat0.Fast)
            \mul Nat0.Fast.halve (W.modulus \into \Nat0.Fast)).
Proof.
  intro x.
  ipso (W.Law.representation.nat0.fast.halving.signed &x).
Qed.

End halving. (* Word.Model.Law.representation.nat0.fast.halving *)

Module shifting. (* Word.Model.Law.representation.nat0.fast.shifting *)

#[local]
Abbreviation into := W.represent.nat0.fast (only parsing).

(* A shift of the bits to the left is the shift of the number, modulo the
 * number of values.
 *)
(* Word.Model.Law.representation.nat0.fast.shifting.left *)
Theorem left
  : \forall (x : W.T) (k : \Nat0.Fast),
      (into (shift.left x k) = Nat0.Fast.shift.left (into x) k \modulo W.modulus).
Proof.
  lemma additivity
    : \forall (v : \Nat0.Fast) (i : \Nat.Fast) (j : \Nat.Fast),
        Nat0.Fast.shift.left v ((i \add j) \into \Nat0.Fast)
        = Nat0.Fast.shift.left
            (Nat0.Fast.shift.left v (i \into \Nat0.Fast)) (j \into \Nat0.Fast).
  {
    intros v i j.
    leibniz
      -> (Nat0.Fast.Law.conversion.from.nat.fast.computation (&i \add &j)),
      -> (Nat0.Fast.Law.conversion.from.nat.fast.computation &i),
      -> (Nat0.Fast.Law.conversion.from.nat.fast.computation &j)
      in |- *.
    mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
    ipso
      (Nat0.Law.shifting.left.additivity
        (&v \into \Nat0)
        (&i \into \Nat \into \Nat0)
        (&j \into \Nat \into \Nat0)).
  }
  lemma absorbed
    : \forall (y : \Nat0.Fast) (j : \Nat0.Fast),
        (Nat0.Fast.shift.left (y \modulo W.modulus) j \modulo W.modulus
          = Nat0.Fast.shift.left y j \modulo W.modulus).
  {
    intros y j.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    let u := W.modulus \into \Nat in |- *.
    leibniz?
      (Nat0.Law.shifting.left.multiplication
        ((&y \into \Nat0) \modulo &u) (&j \into \Nat0)),
      (Nat0.Law.modulo.product.left.absorption
        (&y \into \Nat0)
        (Nat0.shift.left 1%n0 (&j \into \Nat0)) &u),
      (Nat0.Law.shifting.left.multiplication
          (&y \into \Nat0) (&j \into \Nat0))
      in |- *.
    quod idem est.
  }
  lemma doubled : \forall (v : \Nat0.Fast), (Nat0.Fast.shift.left v 1 = 10 \mul v)%nat0_fast.
  {
    intros v.
    match &v with | Zero | Positive p end; quod idem est.
  }
  lemma once
    : \forall (b : W.T),
        (into (shift.left.nat.fast b Nat.Fast.Unity)
          = Nat0.Fast.shift.left (into b) 1 \modulo W.modulus)%nat0_fast.
  {
    intros b.
    lemma unfolding : shift.left.nat.fast &b Nat.Fast.Unity = W.double &b.
    {
      quod idem est.
    }
    leibniz
      -> &unfolding,
      -> (W.Law.representation.nat0.fast.doubling &b),
      -> (&doubled (into &b))
      in |- *.
    quod idem est.
  }
  lemma placed
    : \forall (n : \Nat.Fast) (b : W.T),
        (into (shift.left.nat.fast b n)
          = Nat0.Fast.shift.left (into b) (n \into \Nat0.Fast) \modulo W.modulus).
  {
    intro n.
    match n with | Unity | AppendZero (n' by IH) | AppendOne (n' by IH) end by Nat.Fast.induction.
    - ipso &once.
    - intros b.
      lemma unfolding
        : shift.left.nat.fast &b (Nat.Fast.AppendZero &n')
          = shift.left.nat.fast (shift.left.nat.fast &b &n') &n'.
      {
        quod idem est.
      }
      lemma twice
        : \forall (v : \Nat0.Fast),
            Nat0.Fast.shift.left v ((Nat.Fast.AppendZero &n') \into \Nat0.Fast)
            = Nat0.Fast.shift.left
                (Nat0.Fast.shift.left v (&n' \into \Nat0.Fast)) (&n' \into \Nat0.Fast).
      {
        intros v.
        quod idem est.
      }
      leibniz
        -> &unfolding,
        -> (&IH (shift.left.nat.fast &b &n')),
        -> (&IH &b),
        -> (&absorbed
          (Nat0.Fast.shift.left (into &b) (&n' \into \Nat0.Fast)) (&n' \into \Nat0.Fast)),
        -> (&twice (into &b))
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
        : \forall (v : \Nat0.Fast),
            Nat0.Fast.shift.left v ((Nat.Fast.AppendOne &n') \into \Nat0.Fast)
            = Nat0.Fast.shift.left
                (Nat0.Fast.shift.left
                  (Nat0.Fast.shift.left v (&n' \into \Nat0.Fast)) (&n' \into \Nat0.Fast))
                1%nat0_fast.
      {
        intros v.
        quod idem est.
      }
      leibniz
        -> &unfolding,
        -> (&once (shift.left.nat.fast (shift.left.nat.fast &b &n') &n')),
        -> (&IH (shift.left.nat.fast &b &n')),
        -> (&IH &b),
        -> (&absorbed
          (Nat0.Fast.shift.left (into &b) (&n' \into \Nat0.Fast)) (&n' \into \Nat0.Fast)),
        -> (&absorbed
          (Nat0.Fast.shift.left
            (Nat0.Fast.shift.left (into &b) (&n' \into \Nat0.Fast))
            (&n' \into \Nat0.Fast))
          1%nat0_fast),
        -> (&thrice (into &b))
        in |- *.
      quod idem est.
  }
  lemma multiple
    : \forall (v : \Nat0.Fast),
        (Nat0.Fast.shift.left v (W.bits \into \Nat0.Fast) \modulo W.modulus = 0)%nat0_fast.
  {
    intros v.
    let proof s := W.Law.modulus.specification.
    leibniz
      -> (Nat0.Fast.Law.conversion.from.nat.fast.computation W.modulus),
      -> (Nat0.Fast.Law.conversion.from.nat.fast.computation W.bits)
      in &s.
    leibniz (Nat0.Fast.Law.conversion.from.nat.fast.computation W.bits) in |- *.
    mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &s |- *.
    leibniz (symm (Nat0.Law.conversion.from.nat.computation (W.modulus \into \Nat))) in &s.
    leibniz
      (symm (Nat0.Law.conversion.from.nat.computation (W.bits \into \Nat)))
      in &s |- *.
    let w := &v \into \Nat0 in |- *.
    leibniz?
      (Nat0.Law.shifting.left.multiplication &w (W.bits \into \Nat \into \Nat0)),
      &s
      in |- *.
    match
      (Nat0.Law.division.uniqueness (&w \mul (W.modulus \into \Nat \into \Nat0))
        (W.modulus \into \Nat) &w Nat0.Zero
        ((Nat0.Law.addition.right.identity (&w \mul (W.modulus \into \Nat \into \Nat0))) \conj
          (Nat0.Law.positive.order.positivity (W.modulus \into \Nat))))
      with | _ rest end.
    ipso &rest.
  }
  lemma emptied : \forall (b : W.T), into (shift.left.nat.fast b W.bits) = 0%nat0_fast.
  {
    intros b.
    leibniz
      -> (&placed W.bits &b),
      -> (&multiple (into &b))
      in |- *.
    quod idem est.
  }
  lemma vanishing
    : \forall (j : \Nat0.Fast), (Nat0.Fast.shift.left 0 j \modulo W.modulus = 0)%nat0_fast.
  {
    intros j.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    let u := W.modulus \into \Nat in |- *.
    match
      (Nat0.Law.division.uniqueness
        (Nat0.shift.left Nat0.Zero (&j \into \Nat0)) &u Nat0.Zero Nat0.Zero
        ((Identity.reflexivity _) \conj (Nat0.Law.positive.order.positivity &u)))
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
    unfold Nat0.Fast.shift.left in |- *.
    let proof bound := W.Law.representation.nat0.fast.boundedness &x.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in &bound |- *.
    ipso (symm (Nat0.Law.modulo.identity _ _ &bound)).
  - leibniz (symm (Nat0.Fast.Law.conversion.from.nat.fast.computation &n)) in |- *.
    match (&n <=> W.bits) with | Less | Equal | Greater end |- c.
    + lemma reduced
        : shift.left &x (&n \into \Nat0.Fast) = shift.left.nat.fast &x &n.
      {
        unfold shift.left in |- *.
        leibniz (Nat0.Fast.Law.conversion.from.nat.fast.computation &n) in |- *.
        simpl.
        leibniz &c in |- *.
        quod idem est.
      }
      leibniz &reduced in |- *.
      ipso (&placed &n &x).
    + lemma cleared : shift.left &x (&n \into \Nat0.Fast) = W.Zero.
      {
        unfold shift.left in |- *.
        leibniz (Nat0.Fast.Law.conversion.from.nat.fast.computation &n) in |- *.
        simpl.
        leibniz &c in |- *.
        quod idem est.
      }
      match (Ordered.Law.comparison.specification &n W.bits) : Conjunction with
      | introduction _ equality
      end.
      modus aequans &equality, &c |- e.
      leibniz?
        &cleared,
        W.Law.representation.nat0.fast.zero,
        &e,
        (&placed W.bits &x),
        (&emptied &x)
        in |- *.
      quod idem est.
    + lemma cleared : shift.left &x (&n \into \Nat0.Fast) = W.Zero.
      {
        unfold shift.left in |- *.
        leibniz (Nat0.Fast.Law.conversion.from.nat.fast.computation &n) in |- *.
        simpl.
        leibniz &c in |- *.
        quod idem est.
      }
      modus aequans (Ordered.Law.comparison.strict.transposition.specification &n W.bits), &c
        |- below.
      match &below with | j e end.
      leibniz?
        &cleared,
        W.Law.representation.nat0.fast.zero,
        &e,
        (&additivity (into &x) W.bits &j),
        (&absorbed
              (Nat0.Fast.shift.left (into &x) (W.bits \into \Nat0.Fast))
              (&j \into \Nat0.Fast)),
        (&placed W.bits &x),
        (&emptied &x),
        (&vanishing (&j \into \Nat0.Fast))
        in |- *.
      quod idem est.
Qed.

(* A shift of the bits to the right is the shift of the number. *)
(* Word.Model.Law.representation.nat0.fast.shifting.right *)
Theorem right
  : \forall (x : W.T) (k : \Nat0.Fast),
      into (shift.right x k) = Nat0.Fast.shift.right (into x) k.
Proof.
  lemma additivity
    : \forall (v : \Nat0.Fast) (i : \Nat.Fast) (j : \Nat.Fast),
        Nat0.Fast.shift.right v ((i \add j) \into \Nat0.Fast)
        = Nat0.Fast.shift.right
            (Nat0.Fast.shift.right v (i \into \Nat0.Fast)) (j \into \Nat0.Fast).
  {
    intros v i j.
    leibniz
      -> (Nat0.Fast.Law.conversion.from.nat.fast.computation (&i \add &j)),
      -> (Nat0.Fast.Law.conversion.from.nat.fast.computation &i),
      -> (Nat0.Fast.Law.conversion.from.nat.fast.computation &j)
      in |- *.
    mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
    ipso
      (Nat0.Law.shifting.right.additivity
        (&v \into \Nat0)
        (&i \into \Nat \into \Nat0)
        (&j \into \Nat \into \Nat0)).
  }
  lemma halved
    : \forall (v : \Nat0.Fast), Nat0.Fast.shift.right v 1%nat0_fast = Nat0.Fast.halve v.
  {
    intros v.
    quod idem est.
  }
  lemma once
    : \forall (b : W.T),
        into (shift.right.nat.fast b Nat.Fast.Unity)
        = Nat0.Fast.shift.right (into b) 1%nat0_fast.
  {
    intros b.
    lemma unfolding : shift.right.nat.fast &b Nat.Fast.Unity = W.halve &b.
    {
      quod idem est.
    }
    leibniz
      -> &unfolding,
      -> (W.Law.representation.nat0.fast.halving &b),
      -> (&halved (into &b))
      in |- *.
    quod idem est.
  }
  lemma placed
    : \forall (n : \Nat.Fast) (b : W.T),
        into (shift.right.nat.fast b n)
        = Nat0.Fast.shift.right (into b) (n \into \Nat0.Fast).
  {
    intro n.
    match n with | Unity | AppendZero (n' by IH) | AppendOne (n' by IH) end by Nat.Fast.induction.
    - ipso &once.
    - intros b.
      lemma unfolding
        : shift.right.nat.fast &b (Nat.Fast.AppendZero &n')
          = shift.right.nat.fast (shift.right.nat.fast &b &n') &n'.
      {
        quod idem est.
      }
      lemma twice
        : \forall (v : \Nat0.Fast),
            Nat0.Fast.shift.right v ((Nat.Fast.AppendZero &n') \into \Nat0.Fast)
            = Nat0.Fast.shift.right
                (Nat0.Fast.shift.right v (&n' \into \Nat0.Fast)) (&n' \into \Nat0.Fast).
      {
        intros v.
        quod idem est.
      }
      leibniz
        -> &unfolding,
        -> (&IH (shift.right.nat.fast &b &n')),
        -> (&IH &b),
        -> (&twice (into &b))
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
        : \forall (v : \Nat0.Fast),
            Nat0.Fast.shift.right v ((Nat.Fast.AppendOne &n') \into \Nat0.Fast)
            = Nat0.Fast.shift.right
                (Nat0.Fast.shift.right
                  (Nat0.Fast.shift.right v 1%nat0_fast) (&n' \into \Nat0.Fast))
                (&n' \into \Nat0.Fast).
      {
        intros v.
        quod idem est.
      }
      leibniz
        -> &unfolding,
        -> (&IH (shift.right.nat.fast (shift.right.nat.fast &b Nat.Fast.Unity) &n')),
        -> (&IH (shift.right.nat.fast &b Nat.Fast.Unity)),
        -> (&once &b),
        -> (&thrice (into &b))
        in |- *.
      quod idem est.
  }
  lemma emptied : \forall (b : W.T), into (shift.right.nat.fast b W.bits) = 0%nat0_fast.
  {
    intros b.
    leibniz (&placed W.bits &b) in |- *.
    let proof bound := W.Law.representation.nat0.fast.boundedness &b.
    let proof s := W.Law.modulus.specification.
    leibniz
      -> (Nat0.Fast.Law.conversion.from.nat.fast.computation W.modulus),
      -> (Nat0.Fast.Law.conversion.from.nat.fast.computation W.bits)
      in &s.
    leibniz (Nat0.Fast.Law.conversion.from.nat.fast.computation W.modulus) in &bound.
    leibniz (Nat0.Fast.Law.conversion.from.nat.fast.computation W.bits) in |- *.
    mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &bound, &s |- *.
    leibniz
      -> (symm (Nat0.Law.conversion.from.nat.computation (W.modulus \into \Nat))),
      -> (symm (Nat0.Law.conversion.from.nat.computation (W.bits \into \Nat))),
      -> (Nat0.Law.shifting.left.product 1%n0 (W.bits \into \Nat)),
      -> (Nat0.Law.multiplication.left.identity
            (((Nat.Successor Nat.One) \pow (W.bits \into \Nat)) \into \Nat0))
      in &s.
    leibniz (symm (Nat0.Law.conversion.from.nat.computation (W.modulus \into \Nat))) in &bound.
    leibniz &s in &bound.
    leibniz
      (Nat0.Law.conversion.from.nat.computation ((Nat.Successor Nat.One) \pow (W.bits \into \Nat)))
      in &bound.
    leibniz (Nat0.Law.shifting.right.quotient ((into &b) \into \Nat0) (W.bits \into \Nat)) in |- *.
    match
      (Nat0.Law.division.uniqueness ((into &b) \into \Nat0)
        ((Nat.Successor Nat.One) \pow (W.bits \into \Nat)) Nat0.Zero ((into &b) \into \Nat0)
        ((Nat0.Law.addition.left.identity ((into &b) \into \Nat0)) \conj &bound))
      with | quotient _ end.
    ipso &quotient.
  }
  lemma vanishing
    : \forall (j : \Nat.Fast),
        Nat0.Fast.shift.right 0%nat0_fast (j \into \Nat0.Fast) = 0%nat0_fast.
  {
    intro j.
    match j with | Unity | AppendZero (j' by IH) | AppendOne (j' by IH) end by Nat.Fast.induction.
    - quod idem est.
    - lemma twice
        : Nat0.Fast.shift.right 0%nat0_fast ((Nat.Fast.AppendZero &j') \into \Nat0.Fast)
          = Nat0.Fast.shift.right
              (Nat0.Fast.shift.right 0%nat0_fast (&j' \into \Nat0.Fast))
              (&j' \into \Nat0.Fast).
      {
        quod idem est.
      }
      leibniz
        -> &twice,
        -> &IH
        in |- *.
      ipso &IH.
    - lemma thrice
        : Nat0.Fast.shift.right 0%nat0_fast ((Nat.Fast.AppendOne &j') \into \Nat0.Fast)
          = Nat0.Fast.shift.right
              (Nat0.Fast.shift.right 0%nat0_fast (&j' \into \Nat0.Fast))
              (&j' \into \Nat0.Fast).
      {
        quod idem est.
      }
      leibniz
        -> &thrice,
        -> &IH
        in |- *.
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
  - leibniz (symm (Nat0.Fast.Law.conversion.from.nat.fast.computation &n)) in |- *.
    match (&n <=> W.bits) with | Less | Equal | Greater end |- c.
    + lemma reduced
        : shift.right &x (&n \into \Nat0.Fast) = shift.right.nat.fast &x &n.
      {
        unfold shift.right in |- *.
        leibniz (Nat0.Fast.Law.conversion.from.nat.fast.computation &n) in |- *.
        simpl.
        leibniz &c in |- *.
        quod idem est.
      }
      leibniz &reduced in |- *.
      ipso (&placed &n &x).
    + lemma cleared : shift.right &x (&n \into \Nat0.Fast) = W.Zero.
      {
        unfold shift.right in |- *.
        leibniz (Nat0.Fast.Law.conversion.from.nat.fast.computation &n) in |- *.
        simpl.
        leibniz &c in |- *.
        quod idem est.
      }
      match (Ordered.Law.comparison.specification &n W.bits) : Conjunction with
      | introduction _ equality
      end.
      modus aequans &equality, &c |- e.
      leibniz?
        &cleared,
        W.Law.representation.nat0.fast.zero,
        &e,
        (&placed W.bits &x),
        (&emptied &x)
        in |- *.
      quod idem est.
    + lemma cleared : shift.right &x (&n \into \Nat0.Fast) = W.Zero.
      {
        unfold shift.right in |- *.
        leibniz (Nat0.Fast.Law.conversion.from.nat.fast.computation &n) in |- *.
        simpl.
        leibniz &c in |- *.
        quod idem est.
      }
      modus aequans (Ordered.Law.comparison.strict.transposition.specification &n W.bits), &c
        |- below.
      match &below with | j e end.
      leibniz?
        &cleared,
        W.Law.representation.nat0.fast.zero,
        &e,
        (&additivity (into &x) W.bits &j),
        (&placed W.bits &x),
        (&emptied &x),
        (&vanishing &j)
        in |- *.
      quod idem est.
Qed.

End shifting. (* Word.Model.Law.representation.nat0.fast.shifting *)

End fast. (* Word.Model.Law.representation.nat0.fast *)

End nat0. (* Word.Model.Law.representation.nat0 *)

End representation. (* Word.Model.Law.representation *)

Module interpretation. (* Word.Model.Law.interpretation *)

Module bytes. (* Word.Model.Law.interpretation.bytes *)

(* Laid out as bytes in either order and read back in the same order, a
 * word comes back unchanged.
 *)
(* Word.Model.Law.interpretation.bytes.section *)
Theorem section
  : \forall (e : Endian) (x : W.T), W.interpret.bytes e (W.represent.bytes e x) = Some x.
Proof.
  intros e x.
  ipso (W.Law.interpretation.bytes.section &e &x).
Qed.

End bytes. (* Word.Model.Law.interpretation.bytes *)

Module nat0. (* Word.Model.Law.interpretation.nat0 *)

Module fast. (* Word.Model.Law.interpretation.nat0.fast *)

(* A word read as a number and written back is unchanged. *)
(* Word.Model.Law.interpretation.nat0.fast.section *)
Theorem section
  : \forall (x : W.T), W.interpret.nat0.fast (W.represent.nat0.fast x) = x.
Proof.
  intro x.
  ipso (W.Law.interpretation.nat0.fast.section &x).
Qed.

End fast. (* Word.Model.Law.interpretation.nat0.fast *)

End nat0. (* Word.Model.Law.interpretation.nat0 *)

End interpretation. (* Word.Model.Law.interpretation *)

Module not. (* Word.Model.Law.not *)

(* Word.Model.Law.not.involution *)
Theorem involution : \forall (x : W.T), \not \not x = x.
Proof.
  intros x.
  lemma bytes
    : W.represent.bytes Endian.Big (\not \not &x) = W.represent.bytes Endian.Big &x.
  {
    leibniz
      -> (W.Law.not.specification &x),
      -> (W.Law.not.specification (W.not &x))
      in |- *.
    leibniz
      -> (W.Law.representation.bytes.not Endian.Big (W.not &x)),
      -> (W.Law.representation.bytes.not Endian.Big &x)
      in |- *.
    ipso
      (List.Law.mapping.involution (\not) Byte.Law.not.involution
        (W.represent.bytes Endian.Big &x)).
  }
  ipso (representation.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

End not. (* Word.Model.Law.not *)

Module and. (* Word.Model.Law.and *)

(* Word.Model.Law.and.associativity *)
Theorem associativity
  : \forall (x : W.T) (y : W.T) (z : W.T),
      (x \and y) \and z = x \and (y \and z).
Proof.
  intros x y z.
  lemma bytes
    : W.represent.bytes Endian.Big ((&x \and &y) \and &z)
      = W.represent.bytes Endian.Big (&x \and (&y \and &z)).
  {
    leibniz
      -> (W.Law.and.specification &x &y),
      -> (W.Law.and.specification (W.and &x &y) &z),
      -> (W.Law.and.specification &y &z),
      -> (W.Law.and.specification &x (W.and &y &z))
      in |- *.
    leibniz
      -> (W.Law.representation.bytes.and Endian.Big (W.and &x &y) &z),
      -> (W.Law.representation.bytes.and Endian.Big &x &y),
      -> (W.Law.representation.bytes.and Endian.Big &x (W.and &y &z)),
      -> (W.Law.representation.bytes.and Endian.Big &y &z)
      in |- *.
    ipso (List.Law.zipping.avec.associativity (\and) Byte.Law.and.associativity _ _ _).
  }
  ipso (representation.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

(* Word.Model.Law.and.commutativity *)
Theorem commutativity
  : \forall (x : W.T) (y : W.T), x \and y = y \and x.
Proof.
  intros x y.
  lemma bytes
    : W.represent.bytes Endian.Big (&x \and &y) = W.represent.bytes Endian.Big (&y \and &x).
  {
    leibniz
      -> (W.Law.and.specification &x &y),
      -> (W.Law.and.specification &y &x)
      in |- *.
    leibniz
      -> (W.Law.representation.bytes.and Endian.Big &x &y),
      -> (W.Law.representation.bytes.and Endian.Big &y &x)
      in |- *.
    ipso (List.Law.zipping.avec.commutativity (\and) Byte.Law.and.commutativity _ _).
  }
  ipso (representation.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

(* Word.Model.Law.and.identity *)
Theorem identity
  : \forall (x : W.T), ((\not W.Zero) \and x = x) \Conjunction (x \and (\not W.Zero) = x).
Proof.
  intros x.
  lemma on_left : \forall (a : Byte), (\not Byte.Zero) \and a = a.
  {
    intros a.
    match (Byte.Law.and.identity &a) with | l r end.
    ipso &l.
  }
  lemma on_right : \forall (a : Byte), a \and (\not Byte.Zero) = a.
  {
    intros a.
    match (Byte.Law.and.identity &a) with | l r end.
    ipso &r.
  }
  divide et impera.
  - lemma bytes
      : W.represent.bytes Endian.Big ((\not W.Zero) \and &x)
        = W.represent.bytes Endian.Big &x.
    {
      leibniz
        -> (W.Law.not.specification W.Zero),
        -> (W.Law.and.specification (W.not W.Zero) &x)
        in |- *.
      leibniz
        -> (W.Law.representation.bytes.and Endian.Big (W.not W.Zero) &x),
        -> (W.Law.representation.bytes.not Endian.Big W.Zero),
        -> (W.Law.representation.bytes.zero Endian.Big &x),
        -> (Functor.composition _ _ _
          (\fun (b : Byte) . Byte.Zero) (\not) (W.represent.bytes Endian.Big &x))
        in |- *.
      ipso
        (List.Law.zipping.avec.left.identity (\and) (\fun (b : Byte) . \not Byte.Zero) &on_left
          (W.represent.bytes Endian.Big &x)).
    }
    ipso (representation.bytes.injectivity Endian.Big _ _ &bytes).
  - lemma bytes
      : W.represent.bytes Endian.Big (&x \and (\not W.Zero))
        = W.represent.bytes Endian.Big &x.
    {
      leibniz
        -> (W.Law.not.specification W.Zero),
        -> (W.Law.and.specification &x (W.not W.Zero))
        in |- *.
      leibniz
        -> (W.Law.representation.bytes.and Endian.Big &x (W.not W.Zero)),
        -> (W.Law.representation.bytes.not Endian.Big W.Zero),
        -> (W.Law.representation.bytes.zero Endian.Big &x),
        -> (Functor.composition _ _ _
          (\fun (b : Byte) . Byte.Zero) (\not) (W.represent.bytes Endian.Big &x))
        in |- *.
      ipso
        (List.Law.zipping.avec.right.identity (\and) (\fun (b : Byte) . \not Byte.Zero) &on_right
          (W.represent.bytes Endian.Big &x)).
    }
    ipso (representation.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

(* Word.Model.Law.and.idempotence *)
Theorem idempotence : \forall (x : W.T), x \and x = x.
Proof.
  intros x.
  lemma bytes
    : W.represent.bytes Endian.Big (&x \and &x) = W.represent.bytes Endian.Big &x.
  {
    leibniz (W.Law.and.specification &x &x) in |- *.
    leibniz
      -> (W.Law.representation.bytes.and Endian.Big &x &x),
      -> (List.Law.zipping.avec.diagonal (\and) (\fun (b : Byte) . b)
        Byte.Law.and.idempotence (W.represent.bytes Endian.Big &x))
      in |- *.
    ipso (List.Law.mapping.identity (W.represent.bytes Endian.Big &x)).
  }
  ipso (representation.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

Module left. (* Word.Model.Law.and.left *)

Module distributivity. (* Word.Model.Law.and.left.distributivity *)

Module over. (* Word.Model.Law.and.left.distributivity.over *)

(* Word.Model.Law.and.left.distributivity.over.xor *)
Theorem xor
  : \forall (x : W.T) (y : W.T) (z : W.T),
      x \and (y \xor z) = (x \and y) \xor (x \and z).
Proof.
  intros x y z.
  lemma bytes
    : W.represent.bytes Endian.Big (&x \and (&y \xor &z))
      = W.represent.bytes Endian.Big ((&x \and &y) \xor (&x \and &z)).
  {
    leibniz
      -> (W.Law.xor.specification &y &z),
      -> (W.Law.and.specification &x (W.xor &y &z)),
      -> (W.Law.and.specification &x &y),
      -> (W.Law.and.specification &x &z),
      -> (W.Law.xor.specification (W.and &x &y) (W.and &x &z))
      in |- *.
    leibniz
      -> (W.Law.representation.bytes.and Endian.Big &x (W.xor &y &z)),
      -> (W.Law.representation.bytes.xor Endian.Big &y &z),
      -> (W.Law.representation.bytes.xor Endian.Big (W.and &x &y) (W.and &x &z)),
      -> (W.Law.representation.bytes.and Endian.Big &x &y),
      -> (W.Law.representation.bytes.and Endian.Big &x &z)
      in |- *.
    ipso
      (List.Law.zipping.avec.left.distributivity (\and) (\xor)
        Byte.Law.and.left.distributivity.over.xor _ _ _).
  }
  ipso (representation.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

End over. (* Word.Model.Law.and.left.distributivity.over *)

End distributivity. (* Word.Model.Law.and.left.distributivity *)

End left. (* Word.Model.Law.and.left *)

Module right. (* Word.Model.Law.and.right *)

Module distributivity. (* Word.Model.Law.and.right.distributivity *)

Module over. (* Word.Model.Law.and.right.distributivity.over *)

(* Word.Model.Law.and.right.distributivity.over.xor *)
Theorem xor
  : \forall (x : W.T) (y : W.T) (z : W.T),
      (y \xor z) \and x = (y \and x) \xor (z \and x).
Proof.
  intros x y z.
  lemma bytes
    : W.represent.bytes Endian.Big ((&y \xor &z) \and &x)
      = W.represent.bytes Endian.Big ((&y \and &x) \xor (&z \and &x)).
  {
    leibniz
      -> (W.Law.xor.specification &y &z),
      -> (W.Law.and.specification (W.xor &y &z) &x),
      -> (W.Law.and.specification &y &x),
      -> (W.Law.and.specification &z &x),
      -> (W.Law.xor.specification (W.and &y &x) (W.and &z &x))
      in |- *.
    leibniz
      -> (W.Law.representation.bytes.and Endian.Big (W.xor &y &z) &x),
      -> (W.Law.representation.bytes.xor Endian.Big &y &z),
      -> (W.Law.representation.bytes.xor Endian.Big (W.and &y &x) (W.and &z &x)),
      -> (W.Law.representation.bytes.and Endian.Big &y &x),
      -> (W.Law.representation.bytes.and Endian.Big &z &x)
      in |- *.
    ipso
      (List.Law.zipping.avec.right.distributivity (\and) (\xor)
        Byte.Law.and.right.distributivity.over.xor _ _ _).
  }
  ipso (representation.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

End over. (* Word.Model.Law.and.right.distributivity.over *)

End distributivity. (* Word.Model.Law.and.right.distributivity *)

End right. (* Word.Model.Law.and.right *)

Module distributivity. (* Word.Model.Law.and.distributivity *)

Module over. (* Word.Model.Law.and.distributivity.over *)

(* Word.Model.Law.and.distributivity.over.xor *)
Theorem xor
  : \forall (x : W.T) (y : W.T) (z : W.T),
      (x \and (y \xor z) = (x \and y) \xor (x \and z))
    \Conjunction ((y \xor z) \and x = (y \and x) \xor (z \and x)).
Proof.
  intros x y z.
  divide et impera.
  - ipso (and.left.distributivity.over.xor  &x &y &z).
  - ipso (and.right.distributivity.over.xor &x &y &z).
Qed.

End over. (* Word.Model.Law.and.distributivity.over *)

End distributivity. (* Word.Model.Law.and.distributivity *)

End and. (* Word.Model.Law.and *)

Module or. (* Word.Model.Law.or *)

(* Word.Model.Law.or.associativity *)
Theorem associativity
  : \forall (x : W.T) (y : W.T) (z : W.T),
      (x \or y) \or z = x \or (y \or z).
Proof.
  intros x y z.
  lemma bytes
    : W.represent.bytes Endian.Big ((&x \or &y) \or &z)
      = W.represent.bytes Endian.Big (&x \or (&y \or &z)).
  {
    leibniz
      -> (W.Law.or.specification &x &y),
      -> (W.Law.or.specification (W.or &x &y) &z),
      -> (W.Law.or.specification &y &z),
      -> (W.Law.or.specification &x (W.or &y &z))
      in |- *.
    leibniz
      -> (W.Law.representation.bytes.or Endian.Big (W.or &x &y) &z),
      -> (W.Law.representation.bytes.or Endian.Big &x &y),
      -> (W.Law.representation.bytes.or Endian.Big &x (W.or &y &z)),
      -> (W.Law.representation.bytes.or Endian.Big &y &z)
      in |- *.
    ipso (List.Law.zipping.avec.associativity (\or) Byte.Law.or.associativity _ _ _).
  }
  ipso (representation.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

(* Word.Model.Law.or.commutativity *)
Theorem commutativity
  : \forall (x : W.T) (y : W.T), x \or y = y \or x.
Proof.
  intros x y.
  lemma bytes
    : W.represent.bytes Endian.Big (&x \or &y) = W.represent.bytes Endian.Big (&y \or &x).
  {
    leibniz
      -> (W.Law.or.specification &x &y),
      -> (W.Law.or.specification &y &x)
      in |- *.
    leibniz
      -> (W.Law.representation.bytes.or Endian.Big &x &y),
      -> (W.Law.representation.bytes.or Endian.Big &y &x)
      in |- *.
    ipso (List.Law.zipping.avec.commutativity (\or) Byte.Law.or.commutativity _ _).
  }
  ipso (representation.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

(* Word.Model.Law.or.identity *)
Theorem identity
  : \forall (x : W.T), (W.Zero \or x = x) \Conjunction (x \or W.Zero = x).
Proof.
  intros x.
  lemma on_left : \forall (a : Byte), Byte.Zero \or a = a.
  {
    intros a.
    match (Byte.Law.or.identity &a) with | l r end.
    ipso &l.
  }
  lemma on_right : \forall (a : Byte), a \or Byte.Zero = a.
  {
    intros a.
    match (Byte.Law.or.identity &a) with | l r end.
    ipso &r.
  }
  divide et impera.
  - lemma bytes
      : W.represent.bytes Endian.Big (W.Zero \or &x) = W.represent.bytes Endian.Big &x.
    {
      leibniz (W.Law.or.specification W.Zero &x) in |- *.
      leibniz
        -> (W.Law.representation.bytes.or Endian.Big W.Zero &x),
        -> (W.Law.representation.bytes.zero Endian.Big &x)
        in |- *.
      ipso
        (List.Law.zipping.avec.left.identity (\or) (\fun (b : Byte) . Byte.Zero) &on_left
          (W.represent.bytes Endian.Big &x)).
    }
    ipso (representation.bytes.injectivity Endian.Big _ _ &bytes).
  - lemma bytes
      : W.represent.bytes Endian.Big (&x \or W.Zero) = W.represent.bytes Endian.Big &x.
    {
      leibniz (W.Law.or.specification &x W.Zero) in |- *.
      leibniz
        -> (W.Law.representation.bytes.or Endian.Big &x W.Zero),
        -> (W.Law.representation.bytes.zero Endian.Big &x)
        in |- *.
      ipso
        (List.Law.zipping.avec.right.identity (\or) (\fun (b : Byte) . Byte.Zero) &on_right
          (W.represent.bytes Endian.Big &x)).
    }
    ipso (representation.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

(* Word.Model.Law.or.idempotence *)
Theorem idempotence : \forall (x : W.T), x \or x = x.
Proof.
  intros x.
  lemma bytes
    : W.represent.bytes Endian.Big (&x \or &x) = W.represent.bytes Endian.Big &x.
  {
    leibniz (W.Law.or.specification &x &x) in |- *.
    leibniz
      -> (W.Law.representation.bytes.or Endian.Big &x &x),
      -> (List.Law.zipping.avec.diagonal (\or) (\fun (b : Byte) . b)
        Byte.Law.or.idempotence (W.represent.bytes Endian.Big &x))
      in |- *.
    ipso (List.Law.mapping.identity (W.represent.bytes Endian.Big &x)).
  }
  ipso (representation.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

End or. (* Word.Model.Law.or *)

Module xor. (* Word.Model.Law.xor *)

(* Word.Model.Law.xor.associativity *)
Theorem associativity
  : \forall (x : W.T) (y : W.T) (z : W.T),
      (x \xor y) \xor z = x \xor (y \xor z).
Proof.
  intros x y z.
  lemma bytes
    : W.represent.bytes Endian.Big ((&x \xor &y) \xor &z)
      = W.represent.bytes Endian.Big (&x \xor (&y \xor &z)).
  {
    leibniz
      -> (W.Law.xor.specification &x &y),
      -> (W.Law.xor.specification (W.xor &x &y) &z),
      -> (W.Law.xor.specification &y &z),
      -> (W.Law.xor.specification &x (W.xor &y &z))
      in |- *.
    leibniz
      -> (W.Law.representation.bytes.xor Endian.Big (W.xor &x &y) &z),
      -> (W.Law.representation.bytes.xor Endian.Big &x &y),
      -> (W.Law.representation.bytes.xor Endian.Big &x (W.xor &y &z)),
      -> (W.Law.representation.bytes.xor Endian.Big &y &z)
      in |- *.
    ipso (List.Law.zipping.avec.associativity (\xor) Byte.Law.xor.associativity _ _ _).
  }
  ipso (representation.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

(* Word.Model.Law.xor.commutativity *)
Theorem commutativity
  : \forall (x : W.T) (y : W.T), x \xor y = y \xor x.
Proof.
  intros x y.
  lemma bytes
    : W.represent.bytes Endian.Big (&x \xor &y) = W.represent.bytes Endian.Big (&y \xor &x).
  {
    leibniz
      -> (W.Law.xor.specification &x &y),
      -> (W.Law.xor.specification &y &x)
      in |- *.
    leibniz
      -> (W.Law.representation.bytes.xor Endian.Big &x &y),
      -> (W.Law.representation.bytes.xor Endian.Big &y &x)
      in |- *.
    ipso (List.Law.zipping.avec.commutativity (\xor) Byte.Law.xor.commutativity _ _).
  }
  ipso (representation.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

(* Word.Model.Law.xor.identity *)
Theorem identity
  : \forall (x : W.T), (W.Zero \xor x = x) \Conjunction (x \xor W.Zero = x).
Proof.
  intros x.
  lemma on_left : \forall (a : Byte), Byte.Zero \xor a = a.
  {
    intros a.
    match (Byte.Law.xor.identity &a) with | l r end.
    ipso &l.
  }
  lemma on_right : \forall (a : Byte), a \xor Byte.Zero = a.
  {
    intros a.
    match (Byte.Law.xor.identity &a) with | l r end.
    ipso &r.
  }
  divide et impera.
  - lemma bytes
      : W.represent.bytes Endian.Big (W.Zero \xor &x) = W.represent.bytes Endian.Big &x.
    {
      leibniz (W.Law.xor.specification W.Zero &x) in |- *.
      leibniz
        -> (W.Law.representation.bytes.xor Endian.Big W.Zero &x),
        -> (W.Law.representation.bytes.zero Endian.Big &x)
        in |- *.
      ipso
        (List.Law.zipping.avec.left.identity (\xor) (\fun (b : Byte) . Byte.Zero) &on_left
          (W.represent.bytes Endian.Big &x)).
    }
    ipso (representation.bytes.injectivity Endian.Big _ _ &bytes).
  - lemma bytes
      : W.represent.bytes Endian.Big (&x \xor W.Zero) = W.represent.bytes Endian.Big &x.
    {
      leibniz (W.Law.xor.specification &x W.Zero) in |- *.
      leibniz
        -> (W.Law.representation.bytes.xor Endian.Big &x W.Zero),
        -> (W.Law.representation.bytes.zero Endian.Big &x)
        in |- *.
      ipso
        (List.Law.zipping.avec.right.identity (\xor) (\fun (b : Byte) . Byte.Zero) &on_right
          (W.represent.bytes Endian.Big &x)).
    }
    ipso (representation.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

(* Word.Model.Law.xor.irreflexivity *)
Theorem irreflexivity : \forall (x : W.T), x \xor x = W.Zero.
Proof.
  intros x.
  lemma bytes
    : W.represent.bytes Endian.Big (&x \xor &x) = W.represent.bytes Endian.Big W.Zero.
  {
    leibniz (W.Law.xor.specification &x &x) in |- *.
    leibniz
      -> (W.Law.representation.bytes.xor Endian.Big &x &x),
      -> (W.Law.representation.bytes.zero Endian.Big &x)
      in |- *.
    ipso
      (List.Law.zipping.avec.diagonal (\xor) (\fun (b : Byte) . Byte.Zero)
        Byte.Law.xor.irreflexivity (W.represent.bytes Endian.Big &x)).
  }
  ipso (representation.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

(* Word.Model.Law.xor.inverse *)
Theorem inverse
  : \forall (x : W.T), (x \xor x = W.Zero) \Conjunction (x \xor x = W.Zero).
Proof.
  intros x.
  divide et impera; ipso (xor.irreflexivity &x).
Qed.

End xor. (* Word.Model.Law.xor *)

Module equality. (* Word.Model.Law.equality *)

(* Word.Model.Law.equality.reflection *)
Theorem reflection
  : \forall (x : W.T) (y : W.T), W.equal_to x y = true \Biconditional x = y.
Proof.
  intros x y.
  leibniz (W.Law.representation.bytes.equality &x &y) in |- *.
  divide et impera.
  - intro e.
    let proof bytes
      : List.equal_to Byte.equal_to
          (W.represent.bytes Endian.Big &x) (W.represent.bytes Endian.Big &y) = true
        \Biconditional W.represent.bytes Endian.Big &x = W.represent.bytes Endian.Big &y
      := List.Law.equality.reflection
          (W.represent.bytes Endian.Big &x) (W.represent.bytes Endian.Big &y).
    ipso (representation.bytes.injectivity Endian.Big _ _ (modus aequans &bytes, &e)).
  - intro e.
    leibniz (symm &e) in |- *.
    let proof bytes
      : List.equal_to Byte.equal_to
          (W.represent.bytes Endian.Big &x) (W.represent.bytes Endian.Big &x) = true
        \Biconditional W.represent.bytes Endian.Big &x = W.represent.bytes Endian.Big &x
      := List.Law.equality.reflection
          (W.represent.bytes Endian.Big &x) (W.represent.bytes Endian.Big &x).
    ipso (modus aequans &bytes, (Identity.reflexivity (W.represent.bytes Endian.Big &x))).
Qed.

End equality. (* Word.Model.Law.equality *)

Module rotation. (* Word.Model.Law.rotation *)

(* A number leaves no remainder by itself. *)
(* Word.Model.Law.rotation.remainder_vanishing *)
#[local]
Lemma remainder_vanishing
  : \forall (m : \Nat.Fast), ((m \into \Nat0.Fast) \modulo m = 0)%nat0_fast.
Proof.
  intros m.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
  let d := &m \into \Nat in |- *.
  let proof reflexive := Nat0.Law.divisibility.reflexivity (&d \into \Nat0).
  modus aequans (Nat0.Law.divisibility.remainder _ _), &reflexive |- z.
  ipso &z.
Qed.

Module left. (* Word.Model.Law.rotation.left *)

(* Word.Model.Law.rotation.left.period *)
Theorem period : \forall (x : W.T), rotate.left x (W.bits \into \Nat0.Fast) = x.
Proof.
  intros x.
  unfold rotate.left in |- *.
  leibniz (remainder_vanishing W.bits) in |- *.
  quod idem est.
Qed.

(* Word.Model.Law.rotation.left.inverse *)
Theorem inverse
  : \forall (x : W.T) (k : \Nat0.Fast), rotate.right (rotate.left x k) k = x.
Proof.
  lemma placed
    : \forall (y : W.T),
        rotate.right.nat.fast (rotate.left.nat.fast y Nat.Fast.Unity) Nat.Fast.Unity = y.
  {
    ipso W.Law.rotation.left.once.inverse.
  }
  lemma undone
    : \forall (n : \Nat.Fast) (y : W.T), rotate.right.nat.fast (rotate.left.nat.fast y n) n = y.
  {
    intro n.
    match n with | Unity | AppendZero (n' by IH) | AppendOne (n' by IH) end by Nat.Fast.induction.
    - ipso &placed.
    - intros y.
      simpl.
      leibniz
        -> (&IH (rotate.left.nat.fast &y &n')),
        -> (&IH &y)
        in |- *.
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
        -> &unfolding,
        -> (&placed (rotate.left.nat.fast (rotate.left.nat.fast &y &n') &n')),
        -> (&IH (rotate.left.nat.fast &y &n')),
        -> (&IH &y)
        in |- *.
      quod idem est.
  }
  intros x k.
  unfold rotate.left, rotate.right in |- *.
  match ((&k \modulo W.bits)) with | Zero | Positive n end.
  - quod idem est.
  - ipso (&undone &n &x).
Qed.

End left. (* Word.Model.Law.rotation.left *)

Module right. (* Word.Model.Law.rotation.right *)

(* Word.Model.Law.rotation.right.period *)
Theorem period : \forall (x : W.T), rotate.right x (W.bits \into \Nat0.Fast) = x.
Proof.
  intros x.
  unfold rotate.right in |- *.
  leibniz (remainder_vanishing W.bits) in |- *.
  quod idem est.
Qed.

(* Word.Model.Law.rotation.right.inverse *)
Theorem inverse
  : \forall (x : W.T) (k : \Nat0.Fast), rotate.left (rotate.right x k) k = x.
Proof.
  lemma placed
    : \forall (y : W.T),
        rotate.left.nat.fast (rotate.right.nat.fast y Nat.Fast.Unity) Nat.Fast.Unity = y.
  {
    ipso W.Law.rotation.right.once.inverse.
  }
  lemma undone
    : \forall (n : \Nat.Fast) (y : W.T), rotate.left.nat.fast (rotate.right.nat.fast y n) n = y.
  {
    intro n.
    match n with | Unity | AppendZero (n' by IH) | AppendOne (n' by IH) end by Nat.Fast.induction.
    - ipso &placed.
    - intros y.
      simpl.
      leibniz
        -> (&IH (rotate.right.nat.fast &y &n')),
        -> (&IH &y)
        in |- *.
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
        -> &unfolding,
        -> (&IH (rotate.right.nat.fast (rotate.right.nat.fast &y Nat.Fast.Unity) &n')),
        -> (&IH (rotate.right.nat.fast &y Nat.Fast.Unity)),
        -> (&placed &y)
        in |- *.
      quod idem est.
  }
  intros x k.
  unfold rotate.left, rotate.right in |- *.
  match ((&k \modulo W.bits)) with | Zero | Positive n end.
  - quod idem est.
  - ipso (&undone &n &x).
Qed.

End right. (* Word.Model.Law.rotation.right *)

End rotation. (* Word.Model.Law.rotation *)

Module nand. (* Word.Model.Law.nand *)

(* Word.Model.Law.nand.specification *)
Theorem specification : \forall (x : W.T) (y : W.T), x \nand y = \not (x \and y).
Proof.
  intros x y.
  ipso (W.Law.nand.specification &x &y).
Qed.

End nand. (* Word.Model.Law.nand *)

Module nor. (* Word.Model.Law.nor *)

(* Word.Model.Law.nor.specification *)
Theorem specification : \forall (x : W.T) (y : W.T), x \nor y = \not (x \or y).
Proof.
  intros x y.
  ipso (W.Law.nor.specification &x &y).
Qed.

End nor. (* Word.Model.Law.nor *)

Module xnor. (* Word.Model.Law.xnor *)

(* Word.Model.Law.xnor.specification *)
Theorem specification : \forall (x : W.T) (y : W.T), x \xnor y = \not (x \xor y).
Proof.
  intros x y.
  ipso (W.Law.xnor.specification &x &y).
Qed.

End xnor. (* Word.Model.Law.xnor *)

Module implies. (* Word.Model.Law.implies *)

(* Word.Model.Law.implies.specification *)
Theorem specification : \forall (x : W.T) (y : W.T), x \implies y = (\not x) \or y.
Proof.
  intros x y.
  ipso (W.Law.implies.specification &x &y).
Qed.

End implies. (* Word.Model.Law.implies *)

Module nimplies. (* Word.Model.Law.nimplies *)

(* Word.Model.Law.nimplies.specification *)
Theorem specification : \forall (x : W.T) (y : W.T), x \nimplies y = x \and (\not y).
Proof.
  intros x y.
  ipso (W.Law.nimplies.specification &x &y).
Qed.

End nimplies. (* Word.Model.Law.nimplies *)

End Law. (* Word.Model.Law *)

End Model. (* Word.Model *)
