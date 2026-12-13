(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Monoid.
From Principia Require Import Algebra.Semi.Group.
From Principia Require Import Coding.Machine.Bit.
From Principia Require Import Coding.Machine.Byte.
From Principia Require Import Coding.Machine.Unsigned.U8.
From Principia Require Import Core.All.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Former.Assert.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Literal.Literal.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Number.Nat0.Fast.
From Principia Require Import Types.Typeclass.Add.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Container.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.
From Principia Require Import Types.Typeclass.Iterable.
From Principia Require Import Types.Typeclass.Not.
From Principia Require Import Types.Typeclass.Or.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Sized.

#[local]
Unset Elimination Schemes.

Module Ascii. (* Ascii *)

(* A character of one byte: codes 0 to 127 are ASCII, and 128 to 255 are
 * Latin-1, which maps them one to one onto U+0080 to U+00FF.
 *)
(* Ascii.T *)
Inductive T : \Universe :=
  | introduction : Byte -> T.

#[export]
Abbreviation Ascii := T.

#[local]
Open Scope principia_list_scope.

Module convert. (* Ascii.convert *)

Module into. (* Ascii.convert.into *)

(* Ascii.convert.into.byte *)
(* [Ascii -> Byte] *)
Definition byte := \fun (c : Ascii) .
  match c with
  | Ascii.introduction b => b
  end.

Module literal. (* Ascii.convert.into.literal *)

(* The UTF-8 bytes of [c], as the table at [convert.from.literal.bytes] lays
 * them out.
 *)
(* Ascii.convert.into.literal.bytes *)
(* [Ascii -> \List[Literal.Byte]] *)
Definition bytes := \fun (c : Ascii) .
  match c with
  | Ascii.introduction (Byte.introduction 0 b6 b5 b4 b3 b2 b1 b0) =>
      Byte.convert.into.literal.byte (Byte.introduction 0 b6 b5 b4 b3 b2 b1 b0) :: []
  | Ascii.introduction (Byte.introduction 1 b6 b5 b4 b3 b2 b1 b0) =>
      Byte.convert.into.literal.byte
        (Byte.introduction 1 1 0 0 0 0 1 b6)
      :: Byte.convert.into.literal.byte (Byte.introduction 1 0 b5 b4 b3 b2 b1 b0)
      :: []
  end.

End literal. (* Ascii.convert.into.literal *)

(* The character's code, from 0 to 255, as an unsigned byte. *)
(* Ascii.convert.into.u8 *)
(* [Ascii -> U8] *)
Definition u8 := \fun (c : Ascii) . U8.convert.from.bits (convert.into.byte c).

End into. (* Ascii.convert.into *)

Module from. (* Ascii.convert.from *)

(* Ascii.convert.from.byte *)
(* [Byte -> Ascii] *)
Definition byte := \fun (b : Byte) . Ascii.introduction b.

Module literal. (* Ascii.convert.from.literal *)

(* Reads the UTF-8 bytes of a string literal as one character:
 *
 *   Some c   the bytes spell exactly one character c, of code 0 to 255
 *   None     otherwise: no character, two or more, a code above 255, or bytes
 *            that are not UTF-8
 *
 * The code's bits, most significant first, and the UTF-8 bytes that spell it:
 *
 *   0 b6 b5 b4 b3 b2 b1 b0   one byte    0  b6 b5 b4 b3 b2 b1 b0
 *   1 b6 b5 b4 b3 b2 b1 b0   two bytes   1  1  0  0  0  0  1  b6
 *                                        1  0  b5 b4 b3 b2 b1 b0
 *)
(* Ascii.convert.from.literal.bytes *)
(* [\List[Literal.Byte] -> Option Ascii] *)
Definition bytes := \fun (l : \List[Literal.Byte]) .
  match l with
  | s :: [] =>
      match Byte.convert.from.literal.byte s with
      | Byte.introduction 0 b6 b5 b4 b3 b2 b1 b0 =>
          Some (Ascii.introduction (Byte.introduction 0 b6 b5 b4 b3 b2 b1 b0))
      | _ => None
      end
  | s1 :: s2 :: [] =>
      match Byte.convert.from.literal.byte s1, Byte.convert.from.literal.byte s2 with
      | Byte.introduction 1 1 0  0  0  0  1  b6,
        Byte.introduction 1 0 b5 b4 b3 b2 b1 b0 =>
          Some (Ascii.introduction (Byte.introduction 1 b6 b5 b4 b3 b2 b1 b0))
      | _, _ => None
      end
  | _ => None
  end.

End literal. (* Ascii.convert.from.literal *)

End from. (* Ascii.convert.from *)

End convert. (* Ascii.convert *)

(* Characters are ordered by their codes. *)
(* Ascii.Precedes *)
(* [Ascii -> Ascii -> \Prop] *)
Definition Precedes := \fun (x : Ascii) (y : Ascii) . (convert.into.u8 x < convert.into.u8 y)%u8.

#[global]
Notation "x < y" := (Precedes x y) (only parsing)
  : principia_ascii_scope.

(* Ascii.PrecedesOrEqualTo *)
(* [Ascii -> Ascii -> \Prop] *)
Definition PrecedesOrEqualTo := Closure.Reflexive Precedes.

#[global]
Notation "x <= y" := (PrecedesOrEqualTo x y) (only parsing)
  : principia_ascii_scope.

#[global]
Notation "x > y" := (Precedes y x) (only parsing)
  : principia_ascii_scope.
#[global]
Notation "x >= y" := (PrecedesOrEqualTo y x) (only parsing)
  : principia_ascii_scope.

#[global]
Notation "'(<)'" := Precedes (only parsing)
  : principia_ascii_scope.
#[global]
Notation "'(<=)'" := PrecedesOrEqualTo (only parsing)
  : principia_ascii_scope.

(* Ascii.equal_to *)
(* [Ascii -> Ascii -> \Bool] *)
Definition equal_to := \fun (x : Ascii) (y : Ascii) .
  ((convert.into.u8 x) == (convert.into.u8 y)).

Module hash. (* Ascii.hash *)

(* [x] read into a hasher as its code, by [U8.hash.absorb]. *)
(* Ascii.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> Ascii -> S -> S] *)
Definition absorb :=
  \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} (x : Ascii) (s : S) .
  U8.hash.absorb (convert.into.u8 x) s.

End hash. (* Ascii.hash *)

(* Ascii.precedes *)
(* [Ascii -> Ascii -> \Bool] *)
Definition precedes := \fun (x : Ascii) (y : Ascii) .
  ((convert.into.u8 x) \precedes (convert.into.u8 y)).


Module test. (* Ascii.test *)

(* The digits [0] to [9], codes 0x30 to 0x39. *)
(* Ascii.test.digit *)
(* [Ascii -> \Bool] *)
Definition digit := \fun (c : Ascii) .
  (\not (precedes c (convert.from.byte 0x30%byte))) \and
    (\not (precedes (convert.from.byte 0x39%byte) c)).

(* The letters of the English alphabet, [A] to [Z] in either case; other
 * alphabets have letters of their own.
 *)
Module en. (* Ascii.test.en *)

(* The upper case letters [A] to [Z], codes 0x41 to 0x5a. *)
(* Ascii.test.en.upper *)
(* [Ascii -> \Bool] *)
Definition upper := \fun (c : Ascii) .
  (\not (precedes c (convert.from.byte 0x41%byte))) \and
    (\not (precedes (convert.from.byte 0x5a%byte) c)).

(* The lower case letters [a] to [z], codes 0x61 to 0x7a. *)
(* Ascii.test.en.lower *)
(* [Ascii -> \Bool] *)
Definition lower := \fun (c : Ascii) .
  (\not (precedes c (convert.from.byte 0x61%byte))) \and
    (\not (precedes (convert.from.byte 0x7a%byte) c)).

(* The ASCII letters of either case; a Latin-1 letter is none of them. *)
(* Ascii.test.en.letter *)
(* [Ascii -> \Bool] *)
Definition letter := \fun (c : Ascii) . (test.en.upper c) \or (test.en.lower c).

End en. (* Ascii.test.en *)

(* The space, code 0x20, and the controls tab, line feed, vertical tab, form
 * feed and carriage return, codes 0x09 to 0x0d.
 *)
(* Ascii.test.whitespace *)
(* [Ascii -> \Bool] *)
Definition whitespace := \fun (c : Ascii) .
  (equal_to c (convert.from.byte 0x20%byte)) \or
    ((\not (precedes c (convert.from.byte 0x09%byte))) \and
      (\not (precedes (convert.from.byte 0x0d%byte) c))).

End test. (* Ascii.test *)

Module case. (* Ascii.case *)

(* The case maps of the English alphabet, which change only its letters. *)
Module en. (* Ascii.case.en *)

(* A lower case letter turned upper case by clearing the bit 0x20 that tells
 * the two cases apart; any other character unchanged.
 *)
(* Ascii.case.en.upper *)
(* [Ascii -> Ascii] *)
Definition upper := \fun (c : Ascii) .
  match test.en.lower c with
  | true  => convert.from.byte ((convert.into.byte c) \and 0xdf%byte)
  | false => c
  end.

(* An upper case letter turned lower case by setting the bit 0x20; any other
 * character unchanged.
 *)
(* Ascii.case.en.lower *)
(* [Ascii -> Ascii] *)
Definition lower := \fun (c : Ascii) .
  match test.en.upper c with
  | true  => convert.from.byte ((convert.into.byte c) \or 0x20%byte)
  | false => c
  end.

End en. (* Ascii.case.en *)

End case. (* Ascii.case *)

#[local]
Open Scope principia_ascii_scope.

Module Law1. (* Ascii.Law *)

Module conversion. (* Ascii.conversion *)

Module byte. (* Ascii.Law.conversion.byte *)

(* Each law is named by what [convert.into.byte] is: [retraction] when it
 * undoes [convert.from.byte], [section] when [convert.from.byte] undoes it.
 *)
(* Ascii.Law.conversion.byte.retraction *)
Theorem retraction : \forall (b : Byte), convert.into.byte (convert.from.byte b) = b.
Proof.
  intros b.
  quod idem est.
Qed.

(* Ascii.Law.conversion.byte.section *)
Theorem section : \forall (c : Ascii), convert.from.byte (convert.into.byte c) = c.
Proof.
  intros c.
  match &c with | introduction b end.
  quod idem est.
Qed.

End byte. (* Ascii.Law.conversion.byte *)

Module u8. (* Ascii.Law.conversion.u8 *)

(* Ascii.Law.conversion.u8.injectivity *)
Theorem injectivity : \forall {x : Ascii} {y : Ascii},
  convert.into.u8 x = convert.into.u8 y -> x = y.
Proof.
  intros x y e.
  unfold convert.into.u8 in &e.
  congru U8.convert.into.bits, &e |- f.
  leibniz
    -> (U8.Law.conversion.bits.retraction (convert.into.byte &x)),
    -> (U8.Law.conversion.bits.retraction (convert.into.byte &y))
    in &f.
  congru convert.from.byte, &f |- g.
  leibniz
    -> (conversion.byte.section &x),
    -> (conversion.byte.section &y)
    in &g.
  ipso &g.
Qed.

End u8. (* Ascii.Law.conversion.u8 *)

Module literal. (* Ascii.Law.conversion.literal *)

Module bytes. (* Ascii.Law.conversion.literal.bytes *)

(* Every character prints as a literal that reads back. *)
(* Ascii.Law.conversion.literal.bytes.section *)
Theorem section : \forall (c : Ascii),
  convert.from.literal.bytes (convert.into.literal.bytes c) = Some c.
Proof.
  intros c.
  match &c with | introduction b end.
  match &b with | introduction b7 b6 b5 b4 b3 b2 b1 b0 end.
  match &b7 with | Zero | One end.
  - unfold convert.into.literal.bytes, convert.from.literal.bytes in |- *.
    leibniz
      (Byte.Law.conversion.literal.byte.section
        (Byte.introduction 0 &b6 &b5 &b4 &b3 &b2 &b1 &b0))
      in |- *.
    quod idem est.
  - unfold convert.into.literal.bytes, convert.from.literal.bytes in |- *.
    leibniz
      -> (Byte.Law.conversion.literal.byte.section
        (Byte.introduction 1 1 0 0 0 0 1 &b6)),
      -> (Byte.Law.conversion.literal.byte.section
        (Byte.introduction 1 0 &b5 &b4 &b3 &b2 &b1 &b0))
      in |- *.
    quod idem est.
Qed.

End bytes. (* Ascii.Law.conversion.literal.bytes *)

End literal. (* Ascii.Law.conversion.literal *)

End conversion. (* Ascii.conversion *)

Module equality. (* Ascii.Law.equality *)

(* Ascii.Law.equality.reflection *)
Theorem reflection : \forall (x : Ascii) (y : Ascii), equal_to x y = true \Biconditional x = y.
Proof.
  intros x y.
  unfold equal_to in |- *.
  let proof r := Setoid.Decidable.reflection (convert.into.u8 &x) (convert.into.u8 &y).
  divide et impera.
  - intro c.
    ipso (conversion.u8.injectivity (modus aequans &r, &c)).
  - intro e.
    ipso (modus aequans &r, (congru convert.into.u8, &e)).
Qed.

End equality. (* Ascii.Law.equality *)

Module order. (* Ascii.order *)

Module strict. (* Ascii.Law.order.strict *)

(* Ascii.Law.order.strict.transitivity *)
Theorem transitivity
  : \forall {x : Ascii} {y : Ascii} {z : Ascii}, x < y -> y < z -> x < z.
Proof.
  intros x y z h1 h2.
  unfold Precedes in &h1, &h2 |- *.
  ipso (U8.Law.order.strict.transitivity &h1 &h2).
Qed.


(* Ascii.Law.order.strict.irreflexivity *)
Theorem irreflexivity : \forall (x : Ascii), \neg (x < x).
Proof.
  intro x.
  unfold Precedes in |- *.
  ipso (U8.Law.order.strict.irreflexivity (convert.into.u8 &x)).
Qed.

(* Ascii.Law.order.strict.trichotomy *)
Theorem trichotomy : \forall (x : Ascii) (y : Ascii), x < y \Disjunction x = y \Disjunction y < x.
Proof.
  intros x y.
  let proof t := U8.Law.order.strict.trichotomy (convert.into.u8 &x) (convert.into.u8 &y).
  match &t : Disjunction with | introduction_left less | introduction_right rest end.
  - disj &less, _.
  - match &rest : Disjunction with | introduction_left equal | introduction_right greater end.
    + ipso (_ \disj ((conversion.u8.injectivity &equal) \disj _)).
    + ipso (_ \disj (_ \disj &greater)).
Qed.

(* Ascii.Law.order.strict.reflection *)
Theorem reflection : \forall (x : Ascii) (y : Ascii), precedes x y = true \Biconditional x < y.
Proof.
  intros x y.
  unfold precedes, Precedes in |- *.
  ipso (Ordered.reflection (convert.into.u8 &x) (convert.into.u8 &y)).
Qed.

End strict. (* Ascii.Law.order.strict *)

End order. (* Ascii.order *)

End Law1. (* Ascii.Law *)
Import Law1.

#[export]
Instance Ascii_comparable
  : Comparable Ascii :=
  {| Setoid.Decidable.equal_to   := equal_to
   ; Setoid.Decidable.reflection := equality.reflection |}.

#[export]
Instance Ascii_hash
  : Hash Ascii :=
  {| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

#[export]
Instance Ascii_ordered
  : Ordered (<) :=
  {| Ordered.precedes      := precedes
   ; Ordered.reflection    := order.strict.reflection
   ; Ordered.irreflexivity := order.strict.irreflexivity
   ; Ordered.transitivity  := @order.strict.transitivity
   ; Ordered.trichotomy    := order.strict.trichotomy |}.

Module Law2. (* Ascii.Law *)

Module classification. (* Ascii.classification *)

Module range. (* Ascii.Law.classification.range *)

(* The two comparisons a class makes, read as the two orders they decide. *)
(* Ascii.Law.classification.range.specification *)
Lemma specification
  : \forall (low : Ascii) (high : Ascii) (c : Ascii),
      (low \precedes_or_equal_to c) \and (c \precedes_or_equal_to high) = true
      \Biconditional low <= c \Conjunction c <= high.
Proof.
  intros low high c.
  let proof h := Ordered.Law.order.reflection (R := Precedes) &c &high.
  unfold (\and) in |- *.
  match (&low \precedes_or_equal_to &c) with | | end |- el.
  - let proof l := Ordered.Law.order.reflection (R := Precedes) &low &c.
    divide et impera.
    + intro e.
      divide et impera.
      * ipso (modus aequans &l, &el).
      * ipso (modus aequans &h, &e).
    + intro p.
      match &p with | _ q end.
      ipso (modus aequans &h, &q).
  - let proof l := Ordered.Law.order.reflection (R := Precedes) &low &c.
    divide et impera.
    + quod est absurdum.
    + intro p.
      match &p with | q _ end.
      let proof t := modus aequans &l, &q.
      leibniz &el in &t.
      ex t quodlibet.
Qed.

End range. (* Ascii.Law.classification.range *)

Module digit. (* Ascii.Law.classification.digit *)

(* Ascii.Law.classification.digit.specification *)
Theorem specification
  : \forall (c : Ascii),
      test.digit c = true
        \Biconditional convert.from.byte 0x30%byte <= c
          \Conjunction c <= convert.from.byte 0x39%byte.
Proof.
  intros c.
  unfold test.digit in |- *.
  ipso
    (classification.range.specification (convert.from.byte 0x30%byte) (convert.from.byte 0x39%byte)
      &c).
Qed.

End digit. (* Ascii.Law.classification.digit *)

Module upper. (* Ascii.Law.classification.upper *)

(* Ascii.Law.classification.upper.specification *)
Theorem specification
  : \forall (c : Ascii),
      test.en.upper c = true
        \Biconditional convert.from.byte 0x41%byte <= c
          \Conjunction c <= convert.from.byte 0x5a%byte.
Proof.
  intros c.
  unfold test.en.upper in |- *.
  ipso
    (classification.range.specification (convert.from.byte 0x41%byte) (convert.from.byte 0x5a%byte)
      &c).
Qed.

End upper. (* Ascii.Law.classification.upper *)

Module lower. (* Ascii.Law.classification.lower *)

(* Ascii.Law.classification.lower.specification *)
Theorem specification
  : \forall (c : Ascii),
      test.en.lower c = true
        \Biconditional convert.from.byte 0x61%byte <= c
          \Conjunction c <= convert.from.byte 0x7a%byte.
Proof.
  intros c.
  unfold test.en.lower in |- *.
  ipso
    (classification.range.specification (convert.from.byte 0x61%byte) (convert.from.byte 0x7a%byte)
      &c).
Qed.

End lower. (* Ascii.Law.classification.lower *)

Module letter. (* Ascii.Law.classification.letter *)

(* Ascii.Law.classification.letter.specification *)
Theorem specification
  : \forall (c : Ascii),
        test.en.letter c = true
          \Biconditional test.en.upper c = true \Disjunction test.en.lower c = true.
Proof.
  intros c.
  unfold test.en.letter in |- *.
  unfold (\or) in |- *.
  match (test.en.upper &c) with | | end.
  - divide et impera.
    + intro e.
      ipso (e \disj _).
    + intro d.
      quod idem est.
  - divide et impera.
    + intro e.
      ipso (_ \disj e).
    + intro d.
      match &d with | e | e end.
      * ex e quodlibet.
      * ipso &e.
Qed.

End letter. (* Ascii.Law.classification.letter *)

Module whitespace. (* Ascii.Law.classification.whitespace *)

(* Ascii.Law.classification.whitespace.specification *)
Theorem specification
  : \forall (c : Ascii),
      test.whitespace c = true
      \Biconditional c = convert.from.byte 0x20%byte
        \Disjunction (convert.from.byte 0x09%byte <= c
                      \Conjunction c <= convert.from.byte 0x0d%byte).
Proof.
  intros c.
  let proof r
    := classification.range.specification (convert.from.byte 0x09%byte)
      (convert.from.byte 0x0d%byte) &c.
  unfold test.whitespace in |- *.
  unfold (\or) in |- *.
  match (equal_to &c (convert.from.byte 0x20%byte)) with | | end |- e.
  - let proof s
      := equality.reflection &c (convert.from.byte 0x20%byte).
    divide et impera.
    + intro t.
      ipso ((modus aequans &s, &e) \disj _).
    + intro d.
      quod idem est.
  - let proof s
      := equality.reflection &c (convert.from.byte 0x20%byte).
    divide et impera.
    + intro t.
      ipso (_ \disj (modus aequans &r, &t)).
    + intro d.
      match &d with | q | q end.
      * let proof t := modus aequans &s, &q.
        leibniz &e in &t.
        ex t quodlibet.
      * ipso (modus aequans &r, &q).
Qed.

End whitespace. (* Ascii.Law.classification.whitespace *)

(* No character is both upper and lower case. *)
(* Ascii.Law.classification.exclusion *)
Theorem exclusion : \forall (c : Ascii), (test.en.upper c) \and (test.en.lower c) = false.
Proof.
  intros c.
  match &c with | introduction b end.
  match &b with | introduction b7 b6 b5 b4 b3 b2 b1 b0 end.
  match &b7 with | Zero | One end;
    match &b6 with | Zero | One end;
    match &b5 with | Zero | One end;
    match &b4 with | Zero | One end;
    match &b3 with | Zero | One end;
    match &b2 with | Zero | One end;
    match &b1 with | Zero | One end;
    match &b0 with | Zero | One end;
    quod idem est.
Qed.

End classification. (* Ascii.classification *)

Module casing. (* Ascii.casing *)

Module en. (* Ascii.Law.casing.en *)

Module upper. (* Ascii.Law.casing.en.upper *)

(* Ascii.Law.casing.en.upper.invariance *)
Theorem invariance : \forall (c : Ascii), test.en.lower c = false -> case.en.upper c = c.
Proof.
  intros c h.
  unfold case.en.upper in |- *.
  leibniz &h in |- *.
  quod idem est.
Qed.

(* Ascii.Law.casing.en.upper.idempotence *)
Theorem idempotence : \forall (c : Ascii), case.en.upper (case.en.upper c) = case.en.upper c.
Proof.
  intros c.
  match &c with | introduction b end.
  match &b with | introduction b7 b6 b5 b4 b3 b2 b1 b0 end.
  match &b7 with | Zero | One end;
    match &b6 with | Zero | One end;
    match &b5 with | Zero | One end;
    match &b4 with | Zero | One end;
    match &b3 with | Zero | One end;
    match &b2 with | Zero | One end;
    match &b1 with | Zero | One end;
    match &b0 with | Zero | One end;
    quod idem est.
Qed.

(* Turning a character lower case first changes nothing [case.en.upper] makes of
 * it.
 *)
(* Ascii.Law.casing.en.upper.absorption *)
Theorem absorption : \forall (c : Ascii), case.en.upper (case.en.lower c) = case.en.upper c.
Proof.
  intros c.
  match &c with | introduction b end.
  match &b with | introduction b7 b6 b5 b4 b3 b2 b1 b0 end.
  match &b7 with | Zero | One end;
    match &b6 with | Zero | One end;
    match &b5 with | Zero | One end;
    match &b4 with | Zero | One end;
    match &b3 with | Zero | One end;
    match &b2 with | Zero | One end;
    match &b1 with | Zero | One end;
    match &b0 with | Zero | One end;
    quod idem est.
Qed.

Module inversion. (* Ascii.Law.casing.en.upper.inversion *)

(* Ascii.Law.casing.en.upper.inversion.lower *)
Theorem lower : \forall (c : Ascii), test.en.upper c = true -> case.en.upper (case.en.lower c) = c.
Proof.
  intros c h.
  let proof x := classification.exclusion &c.
  leibniz &h in &x.
  match (Bool.Law.and.identity (test.en.lower &c)) with | l _ end.
  leibniz &l in &x.
  leibniz (casing.en.upper.absorption &c) in |- *.
  ipso (casing.en.upper.invariance &c &x).
Qed.

End inversion. (* Ascii.Law.casing.en.upper.inversion *)

End upper. (* Ascii.Law.casing.en.upper *)

Module lower. (* Ascii.Law.casing.en.lower *)

(* Ascii.Law.casing.en.lower.invariance *)
Theorem invariance : \forall (c : Ascii), test.en.upper c = false -> case.en.lower c = c.
Proof.
  intros c h.
  unfold case.en.lower in |- *.
  leibniz &h in |- *.
  quod idem est.
Qed.

(* Ascii.Law.casing.en.lower.idempotence *)
Theorem idempotence : \forall (c : Ascii), case.en.lower (case.en.lower c) = case.en.lower c.
Proof.
  intros c.
  match &c with | introduction b end.
  match &b with | introduction b7 b6 b5 b4 b3 b2 b1 b0 end.
  match &b7 with | Zero | One end;
    match &b6 with | Zero | One end;
    match &b5 with | Zero | One end;
    match &b4 with | Zero | One end;
    match &b3 with | Zero | One end;
    match &b2 with | Zero | One end;
    match &b1 with | Zero | One end;
    match &b0 with | Zero | One end;
    quod idem est.
Qed.

(* Turning a character upper case first changes nothing [case.en.lower] makes of
 * it.
 *)
(* Ascii.Law.casing.en.lower.absorption *)
Theorem absorption : \forall (c : Ascii), case.en.lower (case.en.upper c) = case.en.lower c.
Proof.
  intros c.
  match &c with | introduction b end.
  match &b with | introduction b7 b6 b5 b4 b3 b2 b1 b0 end.
  match &b7 with | Zero | One end;
    match &b6 with | Zero | One end;
    match &b5 with | Zero | One end;
    match &b4 with | Zero | One end;
    match &b3 with | Zero | One end;
    match &b2 with | Zero | One end;
    match &b1 with | Zero | One end;
    match &b0 with | Zero | One end;
    quod idem est.
Qed.

Module inversion. (* Ascii.Law.casing.en.lower.inversion *)

(* Ascii.Law.casing.en.lower.inversion.upper *)
Theorem upper : \forall (c : Ascii), test.en.lower c = true -> case.en.lower (case.en.upper c) = c.
Proof.
  intros c h.
  let proof x := classification.exclusion &c.
  leibniz &h in &x.
  match (Bool.Law.and.identity (test.en.upper &c)) with | _ r end.
  leibniz &r in &x.
  leibniz (casing.en.lower.absorption &c) in |- *.
  ipso (casing.en.lower.invariance &c &x).
Qed.

End inversion. (* Ascii.Law.casing.en.lower.inversion *)

End lower. (* Ascii.Law.casing.en.lower *)

End en. (* Ascii.Law.casing.en *)

End casing. (* Ascii.casing *)

End Law2. (* Ascii.Law *)
Import Law2.

Module Law := Law1 <+ Law2. (* Ascii.Law *)

#[local]
Close Scope principia_ascii_scope.

Module String. (* Ascii.String *)

(* A string of [Ascii] characters, the first character first. *)
(* Ascii.String.T *)
Inductive T : \Universe :=
  | introduction : \List[Ascii] -> T.

#[export]
Abbreviation String := T.

#[local]
Open Scope principia_list_scope.

Module list. (* Ascii.String.list *)

Module from. (* Ascii.String.list.from *)

Module literal. (* Ascii.String.list.from.literal *)

(* Reads the UTF-8 bytes of a string literal as characters, one at a time, by
 * [Ascii.convert.from.literal.bytes]:
 *
 *   Some cs   every character reads, from one byte or else from two
 *   None      otherwise
 *)
(* Ascii.String.list.from.literal.bytes *)
(* [\List[Literal.Byte] -> Option (\List[Ascii])] *)
Definition bytes := \fun (l : \List[Literal.Byte]) .
  (fix go (m : \List[Literal.Byte]) (r : \List[Ascii]) : Option (\List[Ascii]) :=
    match m with
    | [] => Some (List.reverse r)
    | s :: rest =>
        match Ascii.convert.from.literal.bytes (s :: []) with
        | Some c => go rest (c :: r)
        | None =>
            match rest with
            | [] => None
            | s2 :: rest' =>
                match Ascii.convert.from.literal.bytes (s :: s2 :: []) with
                | Some c => go rest' (c :: r)
                | None => None
                end
            end
        end
    end)
    l [].

End literal. (* Ascii.String.list.from.literal *)

End from. (* Ascii.String.list.from *)

End list. (* Ascii.String.list *)

Module convert. (* Ascii.String.convert *)

Module into. (* Ascii.String.convert.into *)

(* Ascii.String.convert.into.list *)
(* [String -> \List[Ascii]] *)
Definition list := \fun (s : String) .
  match s with
  | Ascii.String.introduction l => l
  end.

Module literal. (* Ascii.String.convert.into.literal *)

(* The UTF-8 bytes of [s], each character's bytes by
 * [Ascii.convert.into.literal.bytes].
 *)
(* Ascii.String.convert.into.literal.bytes *)
(* [String -> \List[Literal.Byte]] *)
Definition bytes := \fun (s : String) .
  List.fold.right
    (\fun (c : Ascii) (bytes : \List[Literal.Byte]) . Ascii.convert.into.literal.bytes c ++ bytes)
    []
    (convert.into.list s).

End literal. (* Ascii.String.convert.into.literal *)

End into. (* Ascii.String.convert.into *)

Module from. (* Ascii.String.convert.from *)

(* Ascii.String.convert.from.list *)
(* [\List[Ascii] -> String] *)
Definition list := \fun (l : \List[Ascii]) . Ascii.String.introduction l.

Module literal. (* Ascii.String.convert.from.literal *)

(* Ascii.String.convert.from.literal.bytes *)
(* [\List[Literal.Byte] -> Option String] *)
Definition bytes := \fun (l : \List[Literal.Byte]) .
  Ascii.String.introduction \map (list.from.literal.bytes l).

End literal. (* Ascii.String.convert.from.literal *)

(* The digits as the characters [0] to [9], the most significant first. *)
(* Ascii.String.convert.from.dec *)
(* [Literal.DEC.Unsigned -> String] *)
Definition dec := \fun (d : Literal.DEC.Unsigned) .
  Ascii.String.introduction
    ((fix go (d : Literal.DEC.Unsigned) (r : \List[Ascii]) : \List[Ascii] :=
        match d with
        | Literal.DEC.Unsigned.End      => List.reverse r
        | Literal.DEC.Unsigned.Zero d'  => go d' (Ascii.convert.from.byte 0x30%byte :: r)
        | Literal.DEC.Unsigned.One d'   => go d' (Ascii.convert.from.byte 0x31%byte :: r)
        | Literal.DEC.Unsigned.Two d'   => go d' (Ascii.convert.from.byte 0x32%byte :: r)
        | Literal.DEC.Unsigned.Three d' => go d' (Ascii.convert.from.byte 0x33%byte :: r)
        | Literal.DEC.Unsigned.Four d'  => go d' (Ascii.convert.from.byte 0x34%byte :: r)
        | Literal.DEC.Unsigned.Five d'  => go d' (Ascii.convert.from.byte 0x35%byte :: r)
        | Literal.DEC.Unsigned.Six d'   => go d' (Ascii.convert.from.byte 0x36%byte :: r)
        | Literal.DEC.Unsigned.Seven d' => go d' (Ascii.convert.from.byte 0x37%byte :: r)
        | Literal.DEC.Unsigned.Eight d' => go d' (Ascii.convert.from.byte 0x38%byte :: r)
        | Literal.DEC.Unsigned.Nine d'  => go d' (Ascii.convert.from.byte 0x39%byte :: r)
        end) d []).

End from. (* Ascii.String.convert.from *)

End convert. (* Ascii.String.convert *)

(* Ascii.String.empty *)
(* [String] *)
Definition empty := Ascii.String.introduction [].

(* Ascii.String.concat *)
(* [String -> String -> String] *)
Definition concat := \fun (s : String) (t : String) .
  Ascii.String.introduction (convert.into.list s ++ convert.into.list t).

#[global]
Notation "s ++ t" := (concat s t) (only parsing)
  : principia_ascii_string_scope.

(* Ascii.String.length *)
(* [String -> \Nat0.Fast] *)
Definition length := \fun (s : String) . \cardinality (convert.into.list s).

#[export]
Instance Ascii_String_sized
  : Sized String :=
  {| Sized.cardinality := length |}.

(* [c] is a character of [s]. *)
(* Ascii.String.Contains *)
(* [Ascii -> String -> \Prop] *)
Definition Contains := \fun (c : Ascii) (s : String) . List.Contains c (convert.into.list s).

Module test. (* Ascii.String.test *)

(* Whether [c] is a character of [s]. *)
(* Ascii.String.test.member *)
(* [Ascii -> String -> \Bool] *)
Definition member := \fun (c : Ascii) (s : String) . List.test.member c (convert.into.list s).

End test. (* Ascii.String.test *)

Module case. (* Ascii.String.case *)

Module en. (* Ascii.String.case.en *)

(* Every character of [s] by [Ascii.case.en.upper]. *)
(* Ascii.String.case.en.upper *)
(* [String -> String] *)
Definition upper := \fun (s : String) .
  Ascii.String.introduction (Ascii.case.en.upper \map (convert.into.list s)).

(* Every character of [s] by [Ascii.case.en.lower]. *)
(* Ascii.String.case.en.lower *)
(* [String -> String] *)
Definition lower := \fun (s : String) .
  Ascii.String.introduction (Ascii.case.en.lower \map (convert.into.list s)).

End en. (* Ascii.String.case.en *)

End case. (* Ascii.String.case *)

(* The character at position [i], counting from 0, and [None] from [length s]
 * on.
 *)
(* Ascii.String.get *)
(* [String -> \Nat0.Fast -> Option Ascii] *)
Definition get := \fun (s : String) (i : \Nat0.Fast) . List.nth i (convert.into.list s).

(* The [len] characters of [s] from position [start], fewer where [s] ends
 * sooner.
 *)
(* Ascii.String.substring *)
(* [String -> \Nat0.Fast -> \Nat0.Fast -> String] *)
Definition substring := \fun (s : String) (start : \Nat0.Fast) (len : \Nat0.Fast) .
  Ascii.String.introduction (List.take len (List.drop start (convert.into.list s))).

(* Strings are ordered lexicographically by their characters' codes, a
 * proper prefix first.
 *)
(* Ascii.String.equal_to *)
(* [String -> String -> \Bool] *)
Definition equal_to := \fun (s : String) (t : String) .
  ((convert.into.list s) == (convert.into.list t)).

Module hash. (* Ascii.String.hash *)

(* [s] read into a hasher as the list of its characters, each by
 * [Ascii.hash.absorb].
 *)
(* Ascii.String.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> String -> S -> S] *)
Definition absorb :=
  \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} (t : String) (s : S) .
  List.hash.absorb Ascii.hash.absorb (convert.into.list t) s.

End hash. (* Ascii.String.hash *)

(* Ascii.String.precedes *)
(* [String -> String -> \Bool] *)
Definition precedes := \fun (s : String) (t : String) .
  ((convert.into.list s) \precedes (convert.into.list t)).

(* Ascii.String.Precedes *)
(* [String -> String -> \Prop] *)
Definition Precedes := \fun (s : String) (t : String) .
  List.Precedes Ascii.Precedes (convert.into.list s) (convert.into.list t).

#[global]
Notation "s < t" := (Precedes s t) (only parsing)
  : principia_ascii_string_scope.

(* Ascii.String.PrecedesOrEqualTo *)
(* [String -> String -> \Prop] *)
Definition PrecedesOrEqualTo := Closure.Reflexive Precedes.

#[global]
Notation "s <= t" := (PrecedesOrEqualTo s t) (only parsing)
  : principia_ascii_string_scope.

#[global]
Notation "s > t" := (Precedes t s) (only parsing)
  : principia_ascii_string_scope.
#[global]
Notation "s >= t" := (PrecedesOrEqualTo t s) (only parsing)
  : principia_ascii_string_scope.

#[global]
Notation "'(<)'" := Precedes (only parsing)
  : principia_ascii_string_scope.
#[global]
Notation "'(<=)'" := PrecedesOrEqualTo (only parsing)
  : principia_ascii_string_scope.


Module conversion. (* Ascii.String.conversion *)

Module dec. (* Ascii.String.conversion.dec *)

(* The digits the characters of [s] spell, a character that is no digit passed
 * over.
 *)
(* Ascii.String.conversion.dec.digits *)
(* [String -> Literal.DEC.Unsigned] *)
#[local]
Definition digits := \fun (s : String) .
  List.fold.right
    (\fun (c : Ascii) (rest : Literal.DEC.Unsigned) .
      match c with
      | Ascii.introduction (Byte.introduction 0 0 1 1 0 0 0 0) => Literal.DEC.Unsigned.Zero rest
      | Ascii.introduction (Byte.introduction 0 0 1 1 0 0 0 1) => Literal.DEC.Unsigned.One rest
      | Ascii.introduction (Byte.introduction 0 0 1 1 0 0 1 0) => Literal.DEC.Unsigned.Two rest
      | Ascii.introduction (Byte.introduction 0 0 1 1 0 0 1 1) => Literal.DEC.Unsigned.Three rest
      | Ascii.introduction (Byte.introduction 0 0 1 1 0 1 0 0) => Literal.DEC.Unsigned.Four rest
      | Ascii.introduction (Byte.introduction 0 0 1 1 0 1 0 1) => Literal.DEC.Unsigned.Five rest
      | Ascii.introduction (Byte.introduction 0 0 1 1 0 1 1 0) => Literal.DEC.Unsigned.Six rest
      | Ascii.introduction (Byte.introduction 0 0 1 1 0 1 1 1) => Literal.DEC.Unsigned.Seven rest
      | Ascii.introduction (Byte.introduction 0 0 1 1 1 0 0 0) => Literal.DEC.Unsigned.Eight rest
      | Ascii.introduction (Byte.introduction 0 0 1 1 1 0 0 1) => Literal.DEC.Unsigned.Nine rest
      | _                                                      => rest
      end)
    Literal.DEC.Unsigned.End
    (convert.into.list s).

End dec. (* Ascii.String.conversion.dec *)

End conversion. (* Ascii.String.conversion *)

(* A string walks as the list of its characters, the first character first. *)
#[export]
Instance Ascii_String_iterable
  : Iterable String Ascii :=
  {| Iterable.State := \List[Ascii]
   ; Iterable.seed := \fun (s : String) . convert.into.list s
   ; Iterable.iterator :=
      {| Iterator.next := \fun (l : \List[Ascii]) . List.pop l ; Iterator.wf := List.wf |} |}.

Module Law. (* Ascii.String.Law *)

Module conversion. (* Ascii.String.conversion *)

Module list. (* Ascii.String.Law.conversion.list *)

(* Each law is named by what [convert.into.list] is: [retraction] when it
 * undoes [convert.from.list], [section] when [convert.from.list] undoes it.
 *)
(* Ascii.String.Law.conversion.list.retraction *)
Theorem retraction : \forall (l : \List[Ascii]), convert.into.list (convert.from.list l) = l.
Proof.
  intros l.
  quod idem est.
Qed.

(* Ascii.String.Law.conversion.list.section *)
Theorem section : \forall (s : String), convert.from.list (convert.into.list s) = s.
Proof.
  intros s.
  match &s with | introduction l end.
  quod idem est.
Qed.

End list. (* Ascii.String.Law.conversion.list *)

Module literal. (* Ascii.String.Law.conversion.literal *)

Module bytes. (* Ascii.String.Law.conversion.literal.bytes *)

(* The loop of [list.from.literal.bytes] puts its accumulator, reversed, in front of what
 * [list.from.literal.bytes] reads; stated at [l] and at one byte before [l], since a character
 * takes one byte or two.
 *)
#[local]
Lemma loop
  : \forall (l : \List[Literal.Byte]),
      (\forall (r : \List[Ascii]),
        (fix go (m : \List[Literal.Byte]) (r : \List[Ascii]) : Option (\List[Ascii]) :=
          match m with
          | [] => Some (List.reverse r)
          | s :: rest =>
              match Ascii.convert.from.literal.bytes (s :: []) with
              | Some c => go rest (c :: r)
              | None =>
                  match rest with
                  | [] => None
                  | s2 :: rest' =>
                      match Ascii.convert.from.literal.bytes (s :: s2 :: []) with
                      | Some c => go rest' (c :: r)
                      | None => None
                      end
                  end
              end
          end)
          l r
        = (\fun (k : \List[Ascii]) . List.fold.left (\fun (u : \List[Ascii]) (x : Ascii) . x :: u) k r)
            \map (list.from.literal.bytes l))
      \Conjunction
      (\forall (y : Literal.Byte) (r : \List[Ascii]),
        (fix go (m : \List[Literal.Byte]) (r : \List[Ascii]) : Option (\List[Ascii]) :=
          match m with
          | [] => Some (List.reverse r)
          | s :: rest =>
              match Ascii.convert.from.literal.bytes (s :: []) with
              | Some c => go rest (c :: r)
              | None =>
                  match rest with
                  | [] => None
                  | s2 :: rest' =>
                      match Ascii.convert.from.literal.bytes (s :: s2 :: []) with
                      | Some c => go rest' (c :: r)
                      | None => None
                      end
                  end
              end
          end)
          (y :: l) r
        = (\fun (k : \List[Ascii]) . List.fold.left (\fun (u : \List[Ascii]) (x : Ascii) . x :: u) k r)
            \map (list.from.literal.bytes (y :: l))).
Proof.
  intro l.
  match &l with | Nil | Cons w (l' by IH) end per List.induction.
  - divide et impera.
    + intro r.
      quod idem est.
    + intros y r.
      apply \delta-reduction list.from.literal.bytes to |- *.
      apply \beta-reduction to |- *.
      apply \iota-reduction to |- *.
      apply \beta-reduction to |- *.
      apply \iota-reduction to |- *.
      match (Ascii.convert.from.literal.bytes (&y :: [])) with | None | Some c end;
        quod idem est.
  - match &IH with | first second end.
    divide et impera.
    + intro r.
      ipso (&second &w &r).
    + intros y r.
      apply \delta-reduction list.from.literal.bytes to |- *.
      apply \beta-reduction to |- *.
      apply \iota-reduction to |- *.
      apply \beta-reduction to |- *.
      apply \iota-reduction to |- *.
      match (Ascii.convert.from.literal.bytes (&y :: [])) with | None | Some c end.
      * match (Ascii.convert.from.literal.bytes (&y :: &w :: [])) with | None | Some c end;
          try? [quod idem est].
        leibniz
          -> (&first (&c :: &r)),
          -> (&first (&c :: []))
          in |- *.
        match (list.from.literal.bytes &l') with | None | Some k end; quod idem est.
      * leibniz
          -> (&second &w (&c :: &r)),
          -> (&second &w (&c :: []))
          in |- *.
        match (list.from.literal.bytes (&w :: &l')) with | None | Some k end; quod idem est.
Qed.

Module case. (* Ascii.String.Law.conversion.literal.bytes.case *)

(* Ascii.String.Law.conversion.literal.bytes.case.base *)
Theorem base : list.from.literal.bytes [] = Some [].
Proof.
  quod idem est.
Qed.

(* Ascii.String.Law.conversion.literal.bytes.case.recurrence *)
Theorem recurrence
  : \forall (s : Literal.Byte) (rest : \List[Literal.Byte]),
      list.from.literal.bytes (s :: rest)
      = match Ascii.convert.from.literal.bytes (s :: []) with
        | Some c => (List.Cons c) \map (list.from.literal.bytes rest)
        | None =>
            match rest with
            | [] => None
            | s2 :: rest' =>
                match Ascii.convert.from.literal.bytes (s :: s2 :: []) with
                | Some c => (List.Cons c) \map (list.from.literal.bytes rest')
                | None => None
                end
            end
        end.
Proof.
  intros s rest.
  match (conversion.literal.bytes.loop &rest) with | first second end.
  apply \delta-reduction list.from.literal.bytes to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  match (Ascii.convert.from.literal.bytes (&s :: [])) with | None | Some c end.
  - match &rest with | Nil | Cons s2 rest' end; try? [quod idem est].
    match (conversion.literal.bytes.loop &rest') with | first' second' end.
    match (Ascii.convert.from.literal.bytes (&s :: &s2 :: [])) with | None | Some c end;
      try? [quod idem est].
    ipso (&first' (&c :: [])).
  - ipso (&first (&c :: [])).
Qed.

End case. (* Ascii.String.Law.conversion.literal.bytes.case *)

(* A character's bytes, read off the front of a longer list, give that
 * character and leave the rest to be read.
 *)
(* Ascii.String.Law.conversion.literal.bytes.prefix *)
Lemma prefix
  : \forall (c : Ascii) (rest : \List[Literal.Byte]),
      list.from.literal.bytes (Ascii.convert.into.literal.bytes c ++ rest)
      = (List.Cons c) \map (list.from.literal.bytes rest).
Proof.
  intros c rest.
  match &c with | introduction b end.
  match &b with | introduction b7 b6 b5 b4 b3 b2 b1 b0 end.
  match &b7 with | Zero | One end.
  - apply \delta-reduction Ascii.convert.into.literal.bytes to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    let x := Byte.convert.into.literal.byte (Byte.introduction 0 &b6 &b5 &b4 &b3 &b2 &b1 &b0)
      in |- *.
    let proof hx
      : Byte.convert.from.literal.byte &x = Byte.introduction 0 &b6 &b5 &b4 &b3 &b2 &b1 &b0
      := Byte.Law.conversion.literal.byte.section
          (Byte.introduction 0 &b6 &b5 &b4 &b3 &b2 &b1 &b0).
    let proof x := &x.
    lemma head : (&x :: []) ++ &rest = &x :: &rest.
    { quod idem est. }
    leibniz
      -> &head,
      -> (conversion.literal.bytes.case.recurrence &x &rest)
      in |- *.
    simpl.
    leibniz &hx in |- *.
    quod idem est.
  - apply \delta-reduction Ascii.convert.into.literal.bytes to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    let x1 :=
      Byte.convert.into.literal.byte
        (Byte.introduction 1 1 0 0 0 0 1 &b6)
      in |- *.
    let x2 := Byte.convert.into.literal.byte (Byte.introduction 1 0 &b5 &b4 &b3 &b2 &b1 &b0)
      in |- *.
    let proof hx1
      : Byte.convert.from.literal.byte &x1
        = Byte.introduction 1 1 0 0 0 0 1 &b6
      := Byte.Law.conversion.literal.byte.section
          (Byte.introduction 1 1 0 0 0 0 1 &b6).
    let proof hx2
      : Byte.convert.from.literal.byte &x2 = Byte.introduction 1 0 &b5 &b4 &b3 &b2 &b1 &b0
      := Byte.Law.conversion.literal.byte.section
          (Byte.introduction 1 0 &b5 &b4 &b3 &b2 &b1 &b0).
    let proof x1 := &x1.
    let proof x2 := &x2.
    lemma head : (&x1 :: &x2 :: []) ++ &rest = &x1 :: &x2 :: &rest.
    { quod idem est. }
    leibniz
      -> &head,
      -> (conversion.literal.bytes.case.recurrence &x1 (&x2 :: &rest))
      in |- *.
    simpl.
    leibniz
      -> &hx1,
      -> &hx2
      in |- *.
    quod idem est.
Qed.

(* Every string prints as a literal that reads back. *)
(* Ascii.String.Law.conversion.literal.bytes.section *)
Theorem section : \forall (s : String),
  convert.from.literal.bytes (convert.into.literal.bytes s) = Some s.
Proof.
  intros s.
  match &s with | introduction l end.
  lemma characters
    : \forall (cs : \List[Ascii]),
        list.from.literal.bytes
          (List.fold.right
            (\fun (c : Ascii) (bytes : \List[Literal.Byte]) .
              Ascii.convert.into.literal.bytes c ++ bytes)
            [] cs)
        = Some cs.
  {
    intros cs.
    match cs with | Nil | Cons c (cs' by IH) end per List.induction.
    - quod idem est.
    - lemma unfolding
        : List.fold.right
            (\fun (c : Ascii) (bytes : \List[Literal.Byte]) .
              Ascii.convert.into.literal.bytes c ++ bytes)
            [] (&c :: &cs')
          = Ascii.convert.into.literal.bytes &c
            ++ List.fold.right
                (\fun (c : Ascii) (bytes : \List[Literal.Byte]) .
                  Ascii.convert.into.literal.bytes c ++ bytes)
                [] &cs'.
      {
        ipso (List.Law.folding.right.case.recurrence _ _ _ _).
      }
      leibniz
        -> &unfolding,
        -> (conversion.literal.bytes.prefix &c
          (List.fold.right
            (\fun (c : Ascii) (bytes : \List[Literal.Byte]) .
              Ascii.convert.into.literal.bytes c ++ bytes)
            [] &cs')),
        -> &IH
        in |- *.
      quod idem est.
  }
  apply \delta-reduction convert.from.literal.bytes, convert.into.literal.bytes, convert.into.list to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  leibniz (&characters &l) in |- *.
  quod idem est.
Qed.

End bytes. (* Ascii.String.Law.conversion.literal.bytes *)

End literal. (* Ascii.String.Law.conversion.literal *)

Module dec. (* Ascii.String.Law.conversion.dec *)

(* The loop of [convert.from.dec] puts its accumulator, reversed, in front of the characters
 * [convert.from.dec] writes.
 *)
#[local]
Lemma loop
  : \forall (d : Literal.DEC.Unsigned) (r : \List[Ascii]),
      (fix go (d : Literal.DEC.Unsigned) (r : \List[Ascii]) : \List[Ascii] :=
        match d with
        | Literal.DEC.Unsigned.End      => List.reverse r
        | Literal.DEC.Unsigned.Zero d'  => go d' (Ascii.convert.from.byte 0x30%byte :: r)
        | Literal.DEC.Unsigned.One d'   => go d' (Ascii.convert.from.byte 0x31%byte :: r)
        | Literal.DEC.Unsigned.Two d'   => go d' (Ascii.convert.from.byte 0x32%byte :: r)
        | Literal.DEC.Unsigned.Three d' => go d' (Ascii.convert.from.byte 0x33%byte :: r)
        | Literal.DEC.Unsigned.Four d'  => go d' (Ascii.convert.from.byte 0x34%byte :: r)
        | Literal.DEC.Unsigned.Five d'  => go d' (Ascii.convert.from.byte 0x35%byte :: r)
        | Literal.DEC.Unsigned.Six d'   => go d' (Ascii.convert.from.byte 0x36%byte :: r)
        | Literal.DEC.Unsigned.Seven d' => go d' (Ascii.convert.from.byte 0x37%byte :: r)
        | Literal.DEC.Unsigned.Eight d' => go d' (Ascii.convert.from.byte 0x38%byte :: r)
        | Literal.DEC.Unsigned.Nine d'  => go d' (Ascii.convert.from.byte 0x39%byte :: r)
        end) d r
      = List.fold.left (\fun (u : \List[Ascii]) (c : Ascii) . c :: u)
          (convert.into.list (convert.from.dec d)) r.
Proof.
  intro d.
  match &d with
  | | d' by IH | d' by IH | d' by IH | d' by IH | d' by IH
  | d' by IH | d' by IH | d' by IH | d' by IH | d' by IH
  end per Literal.DEC.Unsigned.induction;
    intro r;
    apply \delta-reduction convert.from.dec, convert.into.list to |- *;
    apply \beta-reduction to |- *;
    apply \iota-reduction to |- *;
    apply \beta-reduction to |- *;
    apply \iota-reduction to |- *.
  - quod idem est.
  - leibniz
      -> (&IH (Ascii.convert.from.byte 0x30%byte :: &r)),
      -> (&IH (Ascii.convert.from.byte 0x30%byte :: []))
      in |- *.
    quod idem est.
  - leibniz
      -> (&IH (Ascii.convert.from.byte 0x31%byte :: &r)),
      -> (&IH (Ascii.convert.from.byte 0x31%byte :: []))
      in |- *.
    quod idem est.
  - leibniz
      -> (&IH (Ascii.convert.from.byte 0x32%byte :: &r)),
      -> (&IH (Ascii.convert.from.byte 0x32%byte :: []))
      in |- *.
    quod idem est.
  - leibniz
      -> (&IH (Ascii.convert.from.byte 0x33%byte :: &r)),
      -> (&IH (Ascii.convert.from.byte 0x33%byte :: []))
      in |- *.
    quod idem est.
  - leibniz
      -> (&IH (Ascii.convert.from.byte 0x34%byte :: &r)),
      -> (&IH (Ascii.convert.from.byte 0x34%byte :: []))
      in |- *.
    quod idem est.
  - leibniz
      -> (&IH (Ascii.convert.from.byte 0x35%byte :: &r)),
      -> (&IH (Ascii.convert.from.byte 0x35%byte :: []))
      in |- *.
    quod idem est.
  - leibniz
      -> (&IH (Ascii.convert.from.byte 0x36%byte :: &r)),
      -> (&IH (Ascii.convert.from.byte 0x36%byte :: []))
      in |- *.
    quod idem est.
  - leibniz
      -> (&IH (Ascii.convert.from.byte 0x37%byte :: &r)),
      -> (&IH (Ascii.convert.from.byte 0x37%byte :: []))
      in |- *.
    quod idem est.
  - leibniz
      -> (&IH (Ascii.convert.from.byte 0x38%byte :: &r)),
      -> (&IH (Ascii.convert.from.byte 0x38%byte :: []))
      in |- *.
    quod idem est.
  - leibniz
      -> (&IH (Ascii.convert.from.byte 0x39%byte :: &r)),
      -> (&IH (Ascii.convert.from.byte 0x39%byte :: []))
      in |- *.
    quod idem est.
Qed.

Module case. (* Ascii.String.Law.conversion.dec.case *)

(* Ascii.String.Law.conversion.dec.case.base *)
Theorem base : convert.into.list (convert.from.dec Literal.DEC.Unsigned.End) = [].
Proof.
  quod idem est.
Qed.

Module recurrence. (* Ascii.String.Law.conversion.dec.case.recurrence *)

(* Ascii.String.Law.conversion.dec.case.recurrence.zero *)
Theorem zero
  : \forall (d : Literal.DEC.Unsigned),
      convert.into.list (convert.from.dec (Literal.DEC.Unsigned.Zero d))
      = Ascii.convert.from.byte 0x30%byte :: convert.into.list (convert.from.dec d).
Proof.
  intro d.
  ipso (conversion.dec.loop &d (Ascii.convert.from.byte 0x30%byte :: [])).
Qed.

(* Ascii.String.Law.conversion.dec.case.recurrence.one *)
Theorem one
  : \forall (d : Literal.DEC.Unsigned),
      convert.into.list (convert.from.dec (Literal.DEC.Unsigned.One d))
      = Ascii.convert.from.byte 0x31%byte :: convert.into.list (convert.from.dec d).
Proof.
  intro d.
  ipso (conversion.dec.loop &d (Ascii.convert.from.byte 0x31%byte :: [])).
Qed.

(* Ascii.String.Law.conversion.dec.case.recurrence.two *)
Theorem two
  : \forall (d : Literal.DEC.Unsigned),
      convert.into.list (convert.from.dec (Literal.DEC.Unsigned.Two d))
      = Ascii.convert.from.byte 0x32%byte :: convert.into.list (convert.from.dec d).
Proof.
  intro d.
  ipso (conversion.dec.loop &d (Ascii.convert.from.byte 0x32%byte :: [])).
Qed.

(* Ascii.String.Law.conversion.dec.case.recurrence.three *)
Theorem three
  : \forall (d : Literal.DEC.Unsigned),
      convert.into.list (convert.from.dec (Literal.DEC.Unsigned.Three d))
      = Ascii.convert.from.byte 0x33%byte :: convert.into.list (convert.from.dec d).
Proof.
  intro d.
  ipso (conversion.dec.loop &d (Ascii.convert.from.byte 0x33%byte :: [])).
Qed.

(* Ascii.String.Law.conversion.dec.case.recurrence.four *)
Theorem four
  : \forall (d : Literal.DEC.Unsigned),
      convert.into.list (convert.from.dec (Literal.DEC.Unsigned.Four d))
      = Ascii.convert.from.byte 0x34%byte :: convert.into.list (convert.from.dec d).
Proof.
  intro d.
  ipso (conversion.dec.loop &d (Ascii.convert.from.byte 0x34%byte :: [])).
Qed.

(* Ascii.String.Law.conversion.dec.case.recurrence.five *)
Theorem five
  : \forall (d : Literal.DEC.Unsigned),
      convert.into.list (convert.from.dec (Literal.DEC.Unsigned.Five d))
      = Ascii.convert.from.byte 0x35%byte :: convert.into.list (convert.from.dec d).
Proof.
  intro d.
  ipso (conversion.dec.loop &d (Ascii.convert.from.byte 0x35%byte :: [])).
Qed.

(* Ascii.String.Law.conversion.dec.case.recurrence.six *)
Theorem six
  : \forall (d : Literal.DEC.Unsigned),
      convert.into.list (convert.from.dec (Literal.DEC.Unsigned.Six d))
      = Ascii.convert.from.byte 0x36%byte :: convert.into.list (convert.from.dec d).
Proof.
  intro d.
  ipso (conversion.dec.loop &d (Ascii.convert.from.byte 0x36%byte :: [])).
Qed.

(* Ascii.String.Law.conversion.dec.case.recurrence.seven *)
Theorem seven
  : \forall (d : Literal.DEC.Unsigned),
      convert.into.list (convert.from.dec (Literal.DEC.Unsigned.Seven d))
      = Ascii.convert.from.byte 0x37%byte :: convert.into.list (convert.from.dec d).
Proof.
  intro d.
  ipso (conversion.dec.loop &d (Ascii.convert.from.byte 0x37%byte :: [])).
Qed.

(* Ascii.String.Law.conversion.dec.case.recurrence.eight *)
Theorem eight
  : \forall (d : Literal.DEC.Unsigned),
      convert.into.list (convert.from.dec (Literal.DEC.Unsigned.Eight d))
      = Ascii.convert.from.byte 0x38%byte :: convert.into.list (convert.from.dec d).
Proof.
  intro d.
  ipso (conversion.dec.loop &d (Ascii.convert.from.byte 0x38%byte :: [])).
Qed.

(* Ascii.String.Law.conversion.dec.case.recurrence.nine *)
Theorem nine
  : \forall (d : Literal.DEC.Unsigned),
      convert.into.list (convert.from.dec (Literal.DEC.Unsigned.Nine d))
      = Ascii.convert.from.byte 0x39%byte :: convert.into.list (convert.from.dec d).
Proof.
  intro d.
  ipso (conversion.dec.loop &d (Ascii.convert.from.byte 0x39%byte :: [])).
Qed.

End recurrence. (* Ascii.String.Law.conversion.dec.case.recurrence *)

End case. (* Ascii.String.Law.conversion.dec.case *)

(* Ascii.String.Law.conversion.dec.retraction *)
#[local]
Lemma retraction
  : \forall (d : Literal.DEC.Unsigned), conversion.dec.digits (convert.from.dec d) = d.
Proof.
  intros d.
  apply \delta-reduction conversion.dec.digits to |- *.
  apply \beta-reduction to |- *.
  match &d with
  | | d' by IH | d' by IH | d' by IH | d' by IH | d' by IH
  | d' by IH | d' by IH | d' by IH | d' by IH | d' by IH
  end per Literal.DEC.Unsigned.induction.
  - quod idem est.
  - leibniz (conversion.dec.case.recurrence.zero &d') in |- *.
    ipso (trans (List.Law.folding.right.case.recurrence _ _ _ _), (congru Literal.DEC.Unsigned.Zero, &IH)).
  - leibniz (conversion.dec.case.recurrence.one &d') in |- *.
    ipso (trans (List.Law.folding.right.case.recurrence _ _ _ _), (congru Literal.DEC.Unsigned.One, &IH)).
  - leibniz (conversion.dec.case.recurrence.two &d') in |- *.
    ipso (trans (List.Law.folding.right.case.recurrence _ _ _ _), (congru Literal.DEC.Unsigned.Two, &IH)).
  - leibniz (conversion.dec.case.recurrence.three &d') in |- *.
    ipso (trans (List.Law.folding.right.case.recurrence _ _ _ _), (congru Literal.DEC.Unsigned.Three, &IH)).
  - leibniz (conversion.dec.case.recurrence.four &d') in |- *.
    ipso (trans (List.Law.folding.right.case.recurrence _ _ _ _), (congru Literal.DEC.Unsigned.Four, &IH)).
  - leibniz (conversion.dec.case.recurrence.five &d') in |- *.
    ipso (trans (List.Law.folding.right.case.recurrence _ _ _ _), (congru Literal.DEC.Unsigned.Five, &IH)).
  - leibniz (conversion.dec.case.recurrence.six &d') in |- *.
    ipso (trans (List.Law.folding.right.case.recurrence _ _ _ _), (congru Literal.DEC.Unsigned.Six, &IH)).
  - leibniz (conversion.dec.case.recurrence.seven &d') in |- *.
    ipso (trans (List.Law.folding.right.case.recurrence _ _ _ _), (congru Literal.DEC.Unsigned.Seven, &IH)).
  - leibniz (conversion.dec.case.recurrence.eight &d') in |- *.
    ipso (trans (List.Law.folding.right.case.recurrence _ _ _ _), (congru Literal.DEC.Unsigned.Eight, &IH)).
  - leibniz (conversion.dec.case.recurrence.nine &d') in |- *.
    ipso (trans (List.Law.folding.right.case.recurrence _ _ _ _), (congru Literal.DEC.Unsigned.Nine, &IH)).
Qed.

(* Two numerals written with the same characters have the same digits. *)
(* Ascii.String.Law.conversion.dec.injectivity *)
Theorem injectivity
  : \forall {d1 : Literal.DEC.Unsigned} {d2 : Literal.DEC.Unsigned},
      convert.from.dec d1 = convert.from.dec d2 -> d1 = d2.
Proof.
  intros d1 d2 e.
  congru conversion.dec.digits, &e |- f.
  leibniz
    -> (conversion.dec.retraction &d1),
    -> (conversion.dec.retraction &d2)
    in &f.
  ipso &f.
Qed.

End dec. (* Ascii.String.Law.conversion.dec *)

End conversion. (* Ascii.String.conversion *)

Module membership. (* Ascii.String.membership *)

(* Ascii.String.Law.membership.reflection *)
Theorem reflection : \forall (c : Ascii) (s : String),
  Assert (test.member c s) \Biconditional Contains c s.
Proof.
  intros c s.
  unfold test.member, Contains in |- *.
  ipso (List.Law.membership.reflection &c (convert.into.list &s)).
Qed.

End membership. (* Ascii.String.membership *)

Module concatenation. (* Ascii.String.concatenation *)

(* Ascii.String.Law.concatenation.associativity *)
Theorem associativity
  : \forall (s : String) (t : String) (u : String), ((s ++ t) ++ u = s ++ (t ++ u))%a.
Proof.
  intros s t u.
  match &s with | introduction l1 end.
  match &t with | introduction l2 end.
  match &u with | introduction l3 end.
  unfold concat, convert.into.list in |- *.
  leibniz (List.Law.concatenation.associativity &l1 &l2 &l3) in |- *.
  quod idem est.
Qed.

(* Ascii.String.Law.concatenation.identity *)
Theorem identity
  : \forall (s : String), ((empty ++ s = s) \Conjunction (s ++ empty = s))%a.
Proof.
  intros s.
  match &s with | introduction l end.
  match (List.Law.concatenation.identity &l) with | left right end.
  divide et impera.
  - unfold concat, convert.into.list, empty in |- *.
    leibniz &left in |- *.
    quod idem est.
  - unfold concat, convert.into.list, empty in |- *.
    leibniz &right in |- *.
    quod idem est.
Qed.

End concatenation. (* Ascii.String.concatenation *)

Module length. (* Ascii.String.length *)

Module additivity. (* Ascii.String.Law.length.additivity *)

Module over. (* Ascii.String.Law.length.additivity.over *)

(* Ascii.String.Law.length.additivity.over.concatenation *)
Theorem concatenation
  : \forall (s : String) (t : String),
      \cardinality (s ++ t)%a = (\cardinality s \add \cardinality t).
Proof.
  intros s t.
  unfold (\cardinality _), Ascii_String_sized in |- *.
  match &s with | introduction l1 end.
  match &t with | introduction l2 end.
  unfold length, concat, convert.into.list in |- *.
  ipso (List.Law.length.additivity.over.concatenation &l1 &l2).
Qed.

End over. (* Ascii.String.Law.length.additivity.over *)

End additivity. (* Ascii.String.Law.length.additivity *)

End length. (* Ascii.String.length *)

Module casing. (* Ascii.String.casing *)

Module en. (* Ascii.String.Law.casing.en *)

Module upper. (* Ascii.String.Law.casing.en.upper *)

Module preservation. (* Ascii.String.Law.casing.en.upper.preservation *)

(* Ascii.String.Law.casing.en.upper.preservation.length *)
Theorem length : \forall (s : String), \cardinality (case.en.upper s) = \cardinality s.
Proof.
  intros s.
  unfold (\cardinality _), Ascii_String_sized in |- *.
  match &s with | introduction l end.
  unfold length, case.en.upper, convert.into.list in |- *.
  ipso (List.Law.mapping.preservation.length Ascii.case.en.upper &l).
Qed.

End preservation. (* Ascii.String.Law.casing.en.upper.preservation *)

Module distributivity. (* Ascii.String.Law.casing.en.upper.distributivity *)

Module over. (* Ascii.String.Law.casing.en.upper.distributivity.over *)

(* Ascii.String.Law.casing.en.upper.distributivity.over.concatenation *)
Theorem concatenation
  : \forall (s : String) (t : String),
        (case.en.upper (s ++ t) = case.en.upper s ++ case.en.upper t)%a.
Proof.
  intros s t.
  match &s with | introduction l1 end.
  match &t with | introduction l2 end.
  unfold case.en.upper, concat, convert.into.list in |- *.
  ipso
    (congru Ascii.String.introduction,
      (List.Law.mapping.distributivity.over.concatenation Ascii.case.en.upper &l1 &l2)).
Qed.

End over. (* Ascii.String.Law.casing.en.upper.distributivity.over *)

End distributivity. (* Ascii.String.Law.casing.en.upper.distributivity *)

End upper. (* Ascii.String.Law.casing.en.upper *)

Module lower. (* Ascii.String.Law.casing.en.lower *)

Module preservation. (* Ascii.String.Law.casing.en.lower.preservation *)

(* Ascii.String.Law.casing.en.lower.preservation.length *)
Theorem length : \forall (s : String), \cardinality (case.en.lower s) = \cardinality s.
Proof.
  intros s.
  unfold (\cardinality _), Ascii_String_sized in |- *.
  match &s with | introduction l end.
  unfold length, case.en.lower, convert.into.list in |- *.
  ipso (List.Law.mapping.preservation.length Ascii.case.en.lower &l).
Qed.

End preservation. (* Ascii.String.Law.casing.en.lower.preservation *)

Module distributivity. (* Ascii.String.Law.casing.en.lower.distributivity *)

Module over. (* Ascii.String.Law.casing.en.lower.distributivity.over *)

(* Ascii.String.Law.casing.en.lower.distributivity.over.concatenation *)
Theorem concatenation
  : \forall (s : String) (t : String),
        (case.en.lower (s ++ t) = case.en.lower s ++ case.en.lower t)%a.
Proof.
  intros s t.
  match &s with | introduction l1 end.
  match &t with | introduction l2 end.
  unfold case.en.lower, concat, convert.into.list in |- *.
  ipso
    (congru Ascii.String.introduction,
      (List.Law.mapping.distributivity.over.concatenation Ascii.case.en.lower &l1 &l2)).
Qed.

End over. (* Ascii.String.Law.casing.en.lower.distributivity.over *)

End distributivity. (* Ascii.String.Law.casing.en.lower.distributivity *)

End lower. (* Ascii.String.Law.casing.en.lower *)

End en. (* Ascii.String.Law.casing.en *)

End casing. (* Ascii.String.casing *)

Module indexing. (* Ascii.String.indexing *)

(* Ascii.String.Law.indexing.specification *)
Theorem specification
  : \forall (s : String) (i : \Nat0.Fast),
      (\forsome (c : Ascii), get s i = Some c) \Biconditional (i < \cardinality s)%nat0_fast.
Proof.
  intros s i.
  unfold (\cardinality _), Ascii_String_sized in |- *.
  match &s with | introduction l end.
  unfold get, length, convert.into.list in |- *.
  ipso (List.Law.indexing.specification &i &l).
Qed.

Module left. (* Ascii.String.Law.indexing.left *)

(* Ascii.String.Law.indexing.left.invariance *)
Theorem invariance
  : \forall (s : String) (t : String) (i : \Nat0.Fast),
      (i < \cardinality s)%nat0_fast -> get (s ++ t)%a i = get s i.
Proof.
  intros s t i h.
  match &s with | introduction l1 end.
  match &t with | introduction l2 end.
  unfold (\cardinality _), Ascii_String_sized, length, convert.into.list in &h.
  unfold get, concat, convert.into.list in |- *.
  ipso (List.Law.indexing.left.invariance &i &l1 &l2 &h).
Qed.

End left. (* Ascii.String.Law.indexing.left *)

Module right. (* Ascii.String.Law.indexing.right *)

(* Ascii.String.Law.indexing.right.translation *)
Theorem translation
  : \forall (s : String) (t : String) (i : \Nat0.Fast),
      get (s ++ t)%a (\cardinality s \add i) = get t i.
Proof.
  intros s t i.
  unfold (\cardinality _), Ascii_String_sized in |- *.
  match &s with | introduction l1 end.
  match &t with | introduction l2 end.
  unfold get, length, concat, convert.into.list in |- *.
  ipso (List.Law.indexing.right.translation &i &l1 &l2).
Qed.

End right. (* Ascii.String.Law.indexing.right *)

End indexing. (* Ascii.String.indexing *)

Module substring. (* Ascii.String.substring *)

(* Ascii.String.Law.substring.identity *)
Theorem identity : \forall (s : String), substring s Nat0.Fast.Zero (\cardinality s) = s.
Proof.
  intros s.
  unfold (\cardinality _), Ascii_String_sized in |- *.
  match &s with | introduction l end.
  unfold substring, length, convert.into.list in |- *.
  leibniz
    -> (List.Law.dropping.identity &l),
    -> (List.Law.taking.identity &l)
    in |- *.
  quod idem est.
Qed.

(* Ascii.String.Law.substring.length *)
Theorem length
  : \forall (s : String) (start : \Nat0.Fast) (len : \Nat0.Fast),
      \cardinality (substring s start len)
      = \min len (Nat0.Fast.sub.saturating (\cardinality s) start).
Proof.
  intros s start len.
  unfold (\cardinality _), Ascii_String_sized in |- *.
  match &s with | introduction l end.
  unfold length, substring, convert.into.list in |- *.
  leibniz
    -> (List.Law.taking.length (List.drop &start &l) &len),
    -> (List.Law.dropping.length &l &start)
    in |- *.
  quod idem est.
Qed.

End substring. (* Ascii.String.substring *)

Module equality. (* Ascii.String.Law.equality *)

(* Ascii.String.Law.equality.reflection *)
Theorem reflection : \forall (s : String) (t : String), equal_to s t = true \Biconditional s = t.
Proof.
  intros s t.
  match &s with | introduction l end.
  match &t with | introduction m end.
  unfold equal_to, convert.into.list in |- *.
  let proof r := Setoid.Decidable.reflection &l &m.
  divide et impera.
  - intro e.
    ipso (congru Ascii.String.introduction, (modus aequans &r, &e)).
  - intro e.
    congru convert.into.list, &e |- e'.
    simpl &e'.
    ipso (modus aequans &r, &e').
Qed.

End equality. (* Ascii.String.Law.equality *)

Module order. (* Ascii.String.order *)

Module strict. (* Ascii.String.Law.order.strict *)

(* Ascii.String.Law.order.strict.transitivity *)
Theorem transitivity
  : \forall {s : String} {t : String} {u : String}, (s < t -> t < u -> s < u)%a.
Proof.
  intros s t u h1 h2.
  unfold Precedes in &h1, &h2 |- *.
  ipso (Ordered.transitivity _ _ _ &h1 &h2).
Qed.


(* Ascii.String.Law.order.strict.irreflexivity *)
Theorem irreflexivity : \forall (s : String), \neg (Precedes s s).
Proof.
  intro s.
  unfold Precedes in |- *.
  ipso (Ordered.irreflexivity _).
Qed.

(* Ascii.String.Law.order.strict.trichotomy *)
Theorem trichotomy : \forall (s : String) (t : String),
  Precedes s t \Disjunction s = t \Disjunction Precedes t s.
Proof.
  intros s t.
  match &s with | introduction l end.
  match &t with | introduction m end.
  unfold Precedes, convert.into.list in |- *.
  match (Ordered.trichotomy &l &m) : Disjunction with
  | introduction_left less | introduction_right rest
  end.
  - disj &less, _.
  - match &rest : Disjunction with | introduction_left same | introduction_right greater end.
    + disj _, ((congru Ascii.String.introduction, &same) \disj _).
    + disj _, (_ \disj &greater).
Qed.

(* Ascii.String.Law.order.strict.reflection *)
Theorem reflection : \forall (s : String) (t : String),
  precedes s t = true \Biconditional Precedes s t.
Proof.
  intros s t.
  unfold precedes, Precedes in |- *.
  ipso (Ordered.reflection _ _).
Qed.

End strict. (* Ascii.String.Law.order.strict *)

End order. (* Ascii.String.order *)

Module iteration. (* Ascii.String.iteration *)

(* Ascii.String.Law.iteration.specification *)
Theorem specification
  : \forall (s : String), List.convert.from.iterator (Iterable.seed s) = convert.into.list s.
Proof.
  intros s.
  ipso (List.Law.conversion.iterator.identity (convert.into.list &s)).
Qed.

End iteration. (* Ascii.String.iteration *)

End Law. (* Ascii.String.Law *)

#[export]
Instance Ascii_String_comparable
  : Comparable String :=
  {| Setoid.Decidable.equal_to   := equal_to
   ; Setoid.Decidable.reflection := Ascii.String.Law.equality.reflection |}.

#[export]
Instance Ascii_String_hash
  : Hash String :=
  {| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

#[export]
Instance Ascii_String_ordered
  : Ordered Precedes :=
  {| Ordered.precedes      := precedes
   ; Ordered.reflection    := Ascii.String.Law.order.strict.reflection
   ; Ordered.irreflexivity := Ascii.String.Law.order.strict.irreflexivity
   ; Ordered.transitivity  := @Ascii.String.Law.order.strict.transitivity
   ; Ordered.trichotomy    := Ascii.String.Law.order.strict.trichotomy |}.

End String. (* Ascii.String *)

#[export]
Abbreviation String := String.T.

End Ascii. (* Ascii *)

#[export]
Abbreviation Ascii := Ascii.T.

Export (notations) Ascii.

(* A character is written as a string of one character under its key,
 * ["A"%ac], and a closed one prints back so.
 *)
#[global]
String Notation Ascii Ascii.convert.from.literal.bytes Ascii.convert.into.literal.bytes
  : principia_ascii_scope.

#[global]
Bind Scope principia_ascii_scope with Ascii.

#[export]
Existing Instance Ascii.Ascii_comparable.
#[export]
Existing Instance Ascii.Ascii_hash.
#[export]
Existing Instance Ascii.Ascii_ordered.


Export (notations) Ascii.String.

(* A string is written as a string literal under its key, ["abc"%a], and a
 * closed one prints back so.
 *)
#[global]
String Notation Ascii.String Ascii.String.convert.from.literal.bytes
  Ascii.String.convert.into.literal.bytes
  : principia_ascii_string_scope.

#[global]
Bind Scope principia_ascii_string_scope with Ascii.String.

#[export]
Existing Instance Ascii.String.Ascii_String_comparable.
#[export]
Existing Instance Ascii.String.Ascii_String_hash.
#[export]
Existing Instance Ascii.String.Ascii_String_ordered.

#[export]
Existing Instance Ascii.String.Ascii_String_iterable.
#[export]
Existing Instance Ascii.String.Ascii_String_sized.

#[export]
Instance Ascii_String_concat_monoid
  : Monoid Ascii.String.concat Ascii.String.empty :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity :=
        {| Associative.associativity := Ascii.String.Law.concatenation.associativity |} |}
   ; Monoid.identity := Ascii.String.Law.concatenation.identity |}.

#[export]
Instance Ascii_String_container
  : Container Ascii.String Ascii :=
  {| Container.Contains := Ascii.String.Contains |}.
