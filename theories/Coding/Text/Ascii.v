(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Monoid.
From Principia Require Import Algebra.Semi.Group.
From Principia Require Import Coding.Machine.Bit.
From Principia Require Import Coding.Machine.Byte.
From Principia Require Import Coding.Machine.Unsigned.U8.
From Principia Require Import Core.All.
From Principia Require Import Relation.Closure.
From Principia Require Import Relation.Lattice.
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
From Principia Require Import Types.Typeclass.Into.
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

(* The byte of a character. *)
#[export]
Instance Ascii_into_byte
  : Ascii \Into Byte :=
  {| Into.into :=
      \fun (c : Ascii) .
        match c with
        | Ascii.introduction b => b
        end |}.

(* The character of a byte. *)
#[export]
Instance Byte_into_ascii
  : Byte \Into Ascii :=
  {| Into.into :=
      \fun (b : Byte) .
        Ascii.introduction b |}.

(* The character's code, from 0 to 255, as an unsigned byte. *)
#[export]
Instance Ascii_into_u8
  : Ascii \Into U8 :=
  {| Into.into :=
      \fun (c : Ascii) .
        c \into Byte \into U8 |}.

Module represent. (* Ascii.represent *)

Module literal. (* Ascii.represent.literal *)

(* The UTF-8 bytes of [c], as the table at [interpret.literal.bytes] lays
 * them out.
 *)
(* Ascii.represent.literal.bytes *)
(* [Ascii -> \List[Literal.Byte]] *)
Definition bytes := \fun (c : Ascii) .
  match c with
  | Ascii.introduction (Byte.introduction 0 b6 b5 b4 b3 b2 b1 b0) =>
      (Byte.introduction 0 b6 b5 b4 b3 b2 b1 b0 \into Literal.Byte) :: []
  | Ascii.introduction (Byte.introduction 1 b6 b5 b4 b3 b2 b1 b0) =>
      (Byte.introduction 1 1 0 0 0 0 1 b6 \into Literal.Byte)
      :: (Byte.introduction 1 0 b5 b4 b3 b2 b1 b0 \into Literal.Byte)
      :: []
  end.

End literal. (* Ascii.represent.literal *)

End represent. (* Ascii.represent *)

Module interpret. (* Ascii.interpret *)

Module literal. (* Ascii.interpret.literal *)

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
(* Ascii.interpret.literal.bytes *)
(* [\List[Literal.Byte] -> Option Ascii] *)
Definition bytes := \fun (l : \List[Literal.Byte]) .
  match l with
  | s :: [] =>
      match (s \into Byte) with
      | Byte.introduction 0 b6 b5 b4 b3 b2 b1 b0 =>
          Some (Ascii.introduction (Byte.introduction 0 b6 b5 b4 b3 b2 b1 b0))
      | _ => None
      end
  | s1 :: s2 :: [] =>
      match (s1 \into Byte), (s2 \into Byte) with
      | Byte.introduction 1 1 0  0  0  0  1  b6,
        Byte.introduction 1 0 b5 b4 b3 b2 b1 b0 =>
          Some (Ascii.introduction (Byte.introduction 1 b6 b5 b4 b3 b2 b1 b0))
      | _, _ => None
      end
  | _ => None
  end.

End literal. (* Ascii.interpret.literal *)

End interpret. (* Ascii.interpret *)

(* Characters are ordered by their codes. *)
(* Ascii.Precedes *)
(* [Ascii -> Ascii -> \Prop] *)
Definition Precedes := \fun (x : Ascii) (y : Ascii) . ((x \into U8) < (y \into U8))%u8.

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
  ((x \into U8) == (y \into U8)).

Module hash. (* Ascii.hash *)

(* [x] read into a hasher as its code, by [U8.hash.absorb]. *)
(* Ascii.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> Ascii -> S -> S] *)
Definition absorb :=
  \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} .
    (U8.hash.absorb \compose (\into U8) : Ascii -> S -> S).

End hash. (* Ascii.hash *)

(* Ascii.precedes *)
(* [Ascii -> Ascii -> \Bool] *)
Definition precedes := \fun (x : Ascii) (y : Ascii) .
  ((x \into U8) \precedes (y \into U8)).


Module test. (* Ascii.test *)

(* The digits [0] to [9], codes 0x30 to 0x39. *)
(* Ascii.test.digit *)
(* [Ascii -> \Bool] *)
Definition digit := \fun (c : Ascii) .
  (\not (precedes c (0x30%byte \into Ascii))) \and
    (\not (precedes (0x39%byte \into Ascii) c)).

(* The letters of the English alphabet, [A] to [Z] in either case; other
 * alphabets have letters of their own.
 *)
Module en. (* Ascii.test.en *)

(* The upper case letters [A] to [Z], codes 0x41 to 0x5a. *)
(* Ascii.test.en.upper *)
(* [Ascii -> \Bool] *)
Definition upper := \fun (c : Ascii) .
  (\not (precedes c (0x41%byte \into Ascii))) \and
    (\not (precedes (0x5a%byte \into Ascii) c)).

(* The lower case letters [a] to [z], codes 0x61 to 0x7a. *)
(* Ascii.test.en.lower *)
(* [Ascii -> \Bool] *)
Definition lower := \fun (c : Ascii) .
  (\not (precedes c (0x61%byte \into Ascii))) \and
    (\not (precedes (0x7a%byte \into Ascii) c)).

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
  (equal_to c (0x20%byte \into Ascii)) \or
    ((\not (precedes c (0x09%byte \into Ascii))) \and
      (\not (precedes (0x0d%byte \into Ascii) c))).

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
  | true  => ((c \into Byte) \and 0xdf%byte) \into Ascii
  | false => c
  end.

(* An upper case letter turned lower case by setting the bit 0x20; any other
 * character unchanged.
 *)
(* Ascii.case.en.lower *)
(* [Ascii -> Ascii] *)
Definition lower := \fun (c : Ascii) .
  match test.en.upper c with
  | true  => ((c \into Byte) \or 0x20%byte) \into Ascii
  | false => c
  end.

End en. (* Ascii.case.en *)

End case. (* Ascii.case *)

#[local]
Open Scope principia_ascii_scope.

Module Law1. (* Ascii.Law *)

Module interpretation. (* Ascii.Law.interpretation *)

Module literal. (* Ascii.Law.interpretation.literal *)

Module bytes. (* Ascii.Law.interpretation.literal.bytes *)

(* Every character prints as a literal that reads back. *)
(* Ascii.Law.interpretation.literal.bytes.section *)
Theorem section : \forall (c : Ascii),
  interpret.literal.bytes (represent.literal.bytes c) = Some c.
Proof.
  intros c.
  match &c with | introduction b end.
  match &b with | introduction b7 b6 b5 b4 b3 b2 b1 b0 end.
  match &b7 with | Zero | One end.
  - unfold represent.literal.bytes, interpret.literal.bytes in |- *.
    leibniz
      (Byte.Law.conversion.literal.byte.section
        (Byte.introduction 0 &b6 &b5 &b4 &b3 &b2 &b1 &b0))
      in |- *.
    quod idem est.
  - unfold represent.literal.bytes, interpret.literal.bytes in |- *.
    leibniz
      -> (Byte.Law.conversion.literal.byte.section
        (Byte.introduction 1 1 0 0 0 0 1 &b6)),
      -> (Byte.Law.conversion.literal.byte.section
        (Byte.introduction 1 0 &b5 &b4 &b3 &b2 &b1 &b0))
      in |- *.
    quod idem est.
Qed.

End bytes. (* Ascii.Law.interpretation.literal.bytes *)

End literal. (* Ascii.Law.interpretation.literal *)

End interpretation. (* Ascii.Law.interpretation *)

Module conversion. (* Ascii.Law.conversion *)

Module byte. (* Ascii.Law.conversion.byte *)

(* The byte of a character is the byte it is made of. *)
(* Ascii.Law.conversion.byte.computation *)
Theorem computation : \forall (b : Byte), (Ascii.introduction b) \into Byte = b.
Proof.
  intros b.
  quod idem est.
Qed.

(* Each law is named by what the conversion of a character into a byte is:
 * [retraction] when it undoes the conversion of a byte into a character,
 * [section] when that conversion undoes it.
 *)
(* Ascii.Law.conversion.byte.retraction *)
Theorem retraction : \forall (b : Byte), b \into Ascii \into Byte = b.
Proof.
  intros b.
  quod idem est.
Qed.

(* Ascii.Law.conversion.byte.section *)
Theorem section : \forall (c : Ascii), c \into Byte \into Ascii = c.
Proof.
  intros c.
  match &c with | introduction b end.
  quod idem est.
Qed.

End byte. (* Ascii.Law.conversion.byte *)

Module u8. (* Ascii.Law.conversion.u8 *)

(* The code of a character is its byte read as an unsigned byte. *)
(* Ascii.Law.conversion.u8.factorization *)
Theorem factorization : \forall (c : Ascii), c \into U8 = c \into Byte \into U8.
Proof.
  intros c.
  quod idem est.
Qed.

(* Ascii.Law.conversion.u8.injectivity *)
Theorem injectivity : \forall {x : Ascii} {y : Ascii},
  x \into U8 = y \into U8 -> x = y.
Proof.
  intros x y e.
  leibniz
    -> (conversion.u8.factorization &x),
    -> (conversion.u8.factorization &y)
    in &e.
  congru (\into Byte), &e |- f.
  leibniz
    -> (U8.Law.conversion.bits.retraction (&x \into Byte)),
    -> (U8.Law.conversion.bits.retraction (&y \into Byte))
    in &f.
  congru (\into Ascii), &f |- g.
  leibniz
    -> (conversion.byte.section &x),
    -> (conversion.byte.section &y)
    in &g.
  ipso &g.
Qed.

End u8. (* Ascii.Law.conversion.u8 *)

End conversion. (* Ascii.Law.conversion *)

Module equality. (* Ascii.Law.equality *)

(* Ascii.Law.equality.reflection *)
Theorem reflection : \forall (x : Ascii) (y : Ascii), equal_to x y = true \Biconditional x = y.
Proof.
  intros x y.
  unfold equal_to in |- *.
  let proof r := Setoid.Decidable.reflection (&x \into U8) (&y \into U8).
  divide et impera.
  - intro c.
    ipso (conversion.u8.injectivity (modus aequans &r, &c)).
  - intro e.
    ipso (modus aequans &r, (congru (\into U8), &e)).
Qed.

End equality. (* Ascii.Law.equality *)

Module order. (* Ascii.Law.order *)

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
  ipso (U8.Law.order.strict.irreflexivity (&x \into U8)).
Qed.

(* Ascii.Law.order.strict.trichotomy *)
Theorem trichotomy : \forall (x : Ascii) (y : Ascii), x < y \Disjunction x = y \Disjunction y < x.
Proof.
  intros x y.
  let proof t := U8.Law.order.strict.trichotomy (&x \into U8) (&y \into U8).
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
  ipso (Ordered.reflection (&x \into U8) (&y \into U8)).
Qed.

End strict. (* Ascii.Law.order.strict *)

End order. (* Ascii.Law.order *)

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

Module classification. (* Ascii.Law.classification *)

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
        \Biconditional (0x30%byte \into Ascii) <= c
          \Conjunction c <= (0x39%byte \into Ascii).
Proof.
  intros c.
  unfold test.digit in |- *.
  ipso
    (classification.range.specification ((0x30%byte \into Ascii)) ((0x39%byte \into Ascii))
      &c).
Qed.

End digit. (* Ascii.Law.classification.digit *)

Module upper. (* Ascii.Law.classification.upper *)

(* Ascii.Law.classification.upper.specification *)
Theorem specification
  : \forall (c : Ascii),
      test.en.upper c = true
        \Biconditional (0x41%byte \into Ascii) <= c
          \Conjunction c <= (0x5a%byte \into Ascii).
Proof.
  intros c.
  unfold test.en.upper in |- *.
  ipso
    (classification.range.specification ((0x41%byte \into Ascii)) ((0x5a%byte \into Ascii))
      &c).
Qed.

End upper. (* Ascii.Law.classification.upper *)

Module lower. (* Ascii.Law.classification.lower *)

(* Ascii.Law.classification.lower.specification *)
Theorem specification
  : \forall (c : Ascii),
      test.en.lower c = true
        \Biconditional (0x61%byte \into Ascii) <= c
          \Conjunction c <= (0x7a%byte \into Ascii).
Proof.
  intros c.
  unfold test.en.lower in |- *.
  ipso
    (classification.range.specification ((0x61%byte \into Ascii)) ((0x7a%byte \into Ascii))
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
      \Biconditional c = (0x20%byte \into Ascii)
        \Disjunction ((0x09%byte \into Ascii) <= c
                      \Conjunction c <= (0x0d%byte \into Ascii)).
Proof.
  intros c.
  let proof r
    := classification.range.specification ((0x09%byte \into Ascii))
      ((0x0d%byte \into Ascii)) &c.
  unfold test.whitespace in |- *.
  unfold (\or) in |- *.
  match (equal_to &c ((0x20%byte \into Ascii))) with | | end |- e.
  - let proof s
      := equality.reflection &c ((0x20%byte \into Ascii)).
    divide et impera.
    + intro t.
      ipso ((modus aequans &s, &e) \disj _).
    + intro d.
      quod idem est.
  - let proof s
      := equality.reflection &c ((0x20%byte \into Ascii)).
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

End classification. (* Ascii.Law.classification *)

Module casing. (* Ascii.Law.casing *)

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

End casing. (* Ascii.Law.casing *)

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
 * [Ascii.interpret.literal.bytes]:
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
        match Ascii.interpret.literal.bytes (s :: []) with
        | Some c => go rest (c :: r)
        | None =>
            match rest with
            | [] => None
            | s2 :: rest' =>
                match Ascii.interpret.literal.bytes (s :: s2 :: []) with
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

(* The characters of a string, the first character first. *)
#[export]
Instance Ascii_String_into_list
  : String \Into \List[Ascii] :=
  {| Into.into :=
      \fun (s : String) .
        match s with
        | Ascii.String.introduction l => l
        end |}.

(* The string of a list of characters. *)
#[export]
Instance List_into_ascii_string
  : \List[Ascii] \Into String :=
  {| Into.into :=
      \fun (l : \List[Ascii]) .
        Ascii.String.introduction l |}.

Module represent. (* Ascii.String.represent *)

Module literal. (* Ascii.String.represent.literal *)

(* The UTF-8 bytes of [s], each character's bytes by
 * [Ascii.represent.literal.bytes].
 *)
(* Ascii.String.represent.literal.bytes *)
(* [String -> \List[Literal.Byte]] *)
Definition bytes := \fun (s : String) .
  List.fold.right
    (\fun (c : Ascii) (bytes : \List[Literal.Byte]) . Ascii.represent.literal.bytes c ++ bytes)
    []
    (s \into \List[Ascii]).

End literal. (* Ascii.String.represent.literal *)

(* The digits the characters of [s] spell, a character that is no digit passed
 * over.
 *)
(* Ascii.String.represent.dec *)
(* [String -> Literal.DEC.Unsigned] *)
#[local]
Definition dec := \fun (s : String) .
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
    (s \into \List[Ascii]).

End represent. (* Ascii.String.represent *)

Module interpret. (* Ascii.String.interpret *)

Module literal. (* Ascii.String.interpret.literal *)

(* Ascii.String.interpret.literal.bytes *)
(* [\List[Literal.Byte] -> Option String] *)
Definition bytes := (\map) Ascii.String.introduction \compose list.from.literal.bytes.

End literal. (* Ascii.String.interpret.literal *)

(* The digits as the characters [0] to [9], the most significant first. *)
(* Ascii.String.interpret.dec *)
(* [Literal.DEC.Unsigned -> String] *)
Definition dec := \fun (d : Literal.DEC.Unsigned) .
  Ascii.String.introduction
    ((fix go (d : Literal.DEC.Unsigned) (r : \List[Ascii]) : \List[Ascii] :=
        match d with
        | Literal.DEC.Unsigned.End      => List.reverse r
        | Literal.DEC.Unsigned.Zero d'  => go d' ((0x30%byte \into Ascii) :: r)
        | Literal.DEC.Unsigned.One d'   => go d' ((0x31%byte \into Ascii) :: r)
        | Literal.DEC.Unsigned.Two d'   => go d' ((0x32%byte \into Ascii) :: r)
        | Literal.DEC.Unsigned.Three d' => go d' ((0x33%byte \into Ascii) :: r)
        | Literal.DEC.Unsigned.Four d'  => go d' ((0x34%byte \into Ascii) :: r)
        | Literal.DEC.Unsigned.Five d'  => go d' ((0x35%byte \into Ascii) :: r)
        | Literal.DEC.Unsigned.Six d'   => go d' ((0x36%byte \into Ascii) :: r)
        | Literal.DEC.Unsigned.Seven d' => go d' ((0x37%byte \into Ascii) :: r)
        | Literal.DEC.Unsigned.Eight d' => go d' ((0x38%byte \into Ascii) :: r)
        | Literal.DEC.Unsigned.Nine d'  => go d' ((0x39%byte \into Ascii) :: r)
        end) d []).

End interpret. (* Ascii.String.interpret *)

(* Ascii.String.empty *)
(* [String] *)
Definition empty := Ascii.String.introduction [].

(* Ascii.String.concat *)
(* [String -> String -> String] *)
Definition concat := \fun (s : String) (t : String) .
  Ascii.String.introduction ((s \into \List[Ascii]) ++ (t \into \List[Ascii])).

#[global]
Notation "s ++ t" := (concat s t) (only parsing)
  : principia_ascii_string_scope.

(* Ascii.String.length *)
(* [String -> \Nat0.Fast] *)
Definition length := \fun (s : String) . \cardinality (s \into \List[Ascii]).

#[export]
Instance Ascii_String_sized
  : Sized String :=
  {| Sized.cardinality := length |}.

(* [c] is a character of [s]. *)
(* Ascii.String.Contains *)
(* [Ascii -> String -> \Prop] *)
Definition Contains := \fun (c : Ascii) (s : String) . List.Contains c (s \into \List[Ascii]).

Module test. (* Ascii.String.test *)

(* Whether [c] is a character of [s]. *)
(* Ascii.String.test.member *)
(* [Ascii -> String -> \Bool] *)
Definition member := \fun (c : Ascii) (s : String) .
  List.test.member c (s \into \List[Ascii]).

End test. (* Ascii.String.test *)

Module case. (* Ascii.String.case *)

Module en. (* Ascii.String.case.en *)

(* Every character of [s] by [Ascii.case.en.upper]. *)
(* Ascii.String.case.en.upper *)
(* [String -> String] *)
Definition upper := \fun (s : String) .
  Ascii.String.introduction (Ascii.case.en.upper \map (s \into \List[Ascii])).

(* Every character of [s] by [Ascii.case.en.lower]. *)
(* Ascii.String.case.en.lower *)
(* [String -> String] *)
Definition lower := \fun (s : String) .
  Ascii.String.introduction (Ascii.case.en.lower \map (s \into \List[Ascii])).

End en. (* Ascii.String.case.en *)

End case. (* Ascii.String.case *)

(* The character at position [i], counting from 0, and [None] from [length s]
 * on.
 *)
(* Ascii.String.get *)
(* [String -> \Nat0.Fast -> Option Ascii] *)
Definition get := \fun (s : String) (i : \Nat0.Fast) . List.nth i (s \into \List[Ascii]).

(* The [len] characters of [s] from position [start], fewer where [s] ends
 * sooner.
 *)
(* Ascii.String.substring *)
(* [String -> \Nat0.Fast -> \Nat0.Fast -> String] *)
Definition substring := \fun (s : String) (start : \Nat0.Fast) (len : \Nat0.Fast) .
  Ascii.String.introduction (List.take len (List.drop start (s \into \List[Ascii]))).

(* Strings are ordered lexicographically by their characters' codes, a
 * proper prefix first.
 *)
(* Ascii.String.equal_to *)
(* [String -> String -> \Bool] *)
Definition equal_to := \fun (s : String) (t : String) .
  ((s \into \List[Ascii]) == (t \into \List[Ascii])).

Module hash. (* Ascii.String.hash *)

(* [s] read into a hasher as the list of its characters, each by
 * [Ascii.hash.absorb].
 *)
(* Ascii.String.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> String -> S -> S] *)
Definition absorb :=
  \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} .
    (List.hash.absorb Ascii.hash.absorb \compose (\into \List[Ascii]) : String -> S -> S).

End hash. (* Ascii.String.hash *)

(* Ascii.String.precedes *)
(* [String -> String -> \Bool] *)
Definition precedes := \fun (s : String) (t : String) .
  ((s \into \List[Ascii]) \precedes (t \into \List[Ascii])).

(* Ascii.String.Precedes *)
(* [String -> String -> \Prop] *)
Definition Precedes := \fun (s : String) (t : String) .
  List.Precedes Ascii.Precedes (s \into \List[Ascii]) (t \into \List[Ascii]).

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

(* A string walks as the list of its characters, the first character first. *)
#[export]
Instance Ascii_String_iterable
  : Iterable String Ascii :=
  {| Iterable.State := \List[Ascii]
   ; Iterable.seed := \fun (s : String) . s \into \List[Ascii]
   ; Iterable.iterator :=
      {| Iterator.next := \fun (l : \List[Ascii]) . List.pop l ; Iterator.wf := List.wf |} |}.

Module Law. (* Ascii.String.Law *)

Module interpretation1. (* Ascii.String.Law.interpretation *)

Module literal. (* Ascii.String.Law.interpretation.literal *)

Module bytes. (* Ascii.String.Law.interpretation.literal.bytes *)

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
              match Ascii.interpret.literal.bytes (s :: []) with
              | Some c => go rest (c :: r)
              | None =>
                  match rest with
                  | [] => None
                  | s2 :: rest' =>
                      match Ascii.interpret.literal.bytes (s :: s2 :: []) with
                      | Some c => go rest' (c :: r)
                      | None => None
                      end
                  end
              end
          end)
          l r
        = (\fun (k : \List[Ascii]) . List.fold.left (\swap (::)) k r)
            \map (list.from.literal.bytes l))
      \Conjunction
      (\forall (y : Literal.Byte) (r : \List[Ascii]),
        (fix go (m : \List[Literal.Byte]) (r : \List[Ascii]) : Option (\List[Ascii]) :=
          match m with
          | [] => Some (List.reverse r)
          | s :: rest =>
              match Ascii.interpret.literal.bytes (s :: []) with
              | Some c => go rest (c :: r)
              | None =>
                  match rest with
                  | [] => None
                  | s2 :: rest' =>
                      match Ascii.interpret.literal.bytes (s :: s2 :: []) with
                      | Some c => go rest' (c :: r)
                      | None => None
                      end
                  end
              end
          end)
          (y :: l) r
        = (\fun (k : \List[Ascii]) . List.fold.left (\swap (::)) k r)
            \map (list.from.literal.bytes (y :: l))).
Proof.
  intro l.
  match &l with | Nil | Cons w (l' by IH) end by List.induction.
  - divide et impera.
    + intro r.
      quod idem est.
    + intros y r.
      apply \delta-reduction list.from.literal.bytes to |- *.
      apply \beta-reduction to |- *.
      apply \iota-reduction to |- *.
      apply \beta-reduction to |- *.
      apply \iota-reduction to |- *.
      match (Ascii.interpret.literal.bytes (&y :: [])) with | None | Some c end;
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
      match (Ascii.interpret.literal.bytes (&y :: [])) with | None | Some c end.
      * match (Ascii.interpret.literal.bytes (&y :: &w :: [])) with | None | Some c end;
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

Module case. (* Ascii.String.Law.interpretation.literal.bytes.case *)

(* Ascii.String.Law.interpretation.literal.bytes.case.recurrence *)
Theorem recurrence
  : \forall (s : Literal.Byte) (rest : \List[Literal.Byte]),
      list.from.literal.bytes (s :: rest)
      = match Ascii.interpret.literal.bytes (s :: []) with
        | Some c => ((::) c) \map (list.from.literal.bytes rest)
        | None =>
            match rest with
            | [] => None
            | s2 :: rest' =>
                match Ascii.interpret.literal.bytes (s :: s2 :: []) with
                | Some c => ((::) c) \map (list.from.literal.bytes rest')
                | None => None
                end
            end
        end.
Proof.
  intros s rest.
  match (interpretation1.literal.bytes.loop &rest) with | first second end.
  apply \delta-reduction list.from.literal.bytes to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  match (Ascii.interpret.literal.bytes (&s :: [])) with | None | Some c end.
  - match &rest with | Nil | Cons s2 rest' end; try? [quod idem est].
    match (interpretation1.literal.bytes.loop &rest') with | first' second' end.
    match (Ascii.interpret.literal.bytes (&s :: &s2 :: [])) with | None | Some c end;
      try? [quod idem est].
    ipso (&first' (&c :: [])).
  - ipso (&first (&c :: [])).
Qed.

End case. (* Ascii.String.Law.interpretation.literal.bytes.case *)

End bytes. (* Ascii.String.Law.interpretation.literal.bytes *)

End literal. (* Ascii.String.Law.interpretation.literal *)

Module dec. (* Ascii.String.Law.interpretation.dec *)

(* The loop of [interpret.dec] puts its accumulator, reversed, in front of the characters
 * [interpret.dec] writes.
 *)
#[local]
Lemma loop
  : \forall (d : Literal.DEC.Unsigned) (r : \List[Ascii]),
      (fix go (d : Literal.DEC.Unsigned) (r : \List[Ascii]) : \List[Ascii] :=
        match d with
        | Literal.DEC.Unsigned.End      => List.reverse r
        | Literal.DEC.Unsigned.Zero d'  => go d' ((0x30%byte \into Ascii) :: r)
        | Literal.DEC.Unsigned.One d'   => go d' ((0x31%byte \into Ascii) :: r)
        | Literal.DEC.Unsigned.Two d'   => go d' ((0x32%byte \into Ascii) :: r)
        | Literal.DEC.Unsigned.Three d' => go d' ((0x33%byte \into Ascii) :: r)
        | Literal.DEC.Unsigned.Four d'  => go d' ((0x34%byte \into Ascii) :: r)
        | Literal.DEC.Unsigned.Five d'  => go d' ((0x35%byte \into Ascii) :: r)
        | Literal.DEC.Unsigned.Six d'   => go d' ((0x36%byte \into Ascii) :: r)
        | Literal.DEC.Unsigned.Seven d' => go d' ((0x37%byte \into Ascii) :: r)
        | Literal.DEC.Unsigned.Eight d' => go d' ((0x38%byte \into Ascii) :: r)
        | Literal.DEC.Unsigned.Nine d'  => go d' ((0x39%byte \into Ascii) :: r)
        end) d r
      = List.fold.left (\swap (::))
          ((interpret.dec d) \into \List[Ascii]) r.
Proof.
  intro d.
  match &d with
  | | d' by IH | d' by IH | d' by IH | d' by IH | d' by IH
  | d' by IH | d' by IH | d' by IH | d' by IH | d' by IH
  end by Literal.DEC.Unsigned.induction;
    intro r;
    apply \delta-reduction interpret.dec to |- *;
    apply \beta-reduction to |- *;
    apply \iota-reduction to |- *;
    apply \beta-reduction to |- *;
    apply \iota-reduction to |- *.
  - quod idem est.
  - leibniz
      -> (&IH ((0x30%byte \into Ascii) :: &r)),
      -> (&IH ((0x30%byte \into Ascii) :: []))
      in |- *.
    quod idem est.
  - leibniz
      -> (&IH ((0x31%byte \into Ascii) :: &r)),
      -> (&IH ((0x31%byte \into Ascii) :: []))
      in |- *.
    quod idem est.
  - leibniz
      -> (&IH ((0x32%byte \into Ascii) :: &r)),
      -> (&IH ((0x32%byte \into Ascii) :: []))
      in |- *.
    quod idem est.
  - leibniz
      -> (&IH ((0x33%byte \into Ascii) :: &r)),
      -> (&IH ((0x33%byte \into Ascii) :: []))
      in |- *.
    quod idem est.
  - leibniz
      -> (&IH ((0x34%byte \into Ascii) :: &r)),
      -> (&IH ((0x34%byte \into Ascii) :: []))
      in |- *.
    quod idem est.
  - leibniz
      -> (&IH ((0x35%byte \into Ascii) :: &r)),
      -> (&IH ((0x35%byte \into Ascii) :: []))
      in |- *.
    quod idem est.
  - leibniz
      -> (&IH ((0x36%byte \into Ascii) :: &r)),
      -> (&IH ((0x36%byte \into Ascii) :: []))
      in |- *.
    quod idem est.
  - leibniz
      -> (&IH ((0x37%byte \into Ascii) :: &r)),
      -> (&IH ((0x37%byte \into Ascii) :: []))
      in |- *.
    quod idem est.
  - leibniz
      -> (&IH ((0x38%byte \into Ascii) :: &r)),
      -> (&IH ((0x38%byte \into Ascii) :: []))
      in |- *.
    quod idem est.
  - leibniz
      -> (&IH ((0x39%byte \into Ascii) :: &r)),
      -> (&IH ((0x39%byte \into Ascii) :: []))
      in |- *.
    quod idem est.
Qed.

Module case. (* Ascii.String.Law.interpretation.dec.case *)

(* Ascii.String.Law.interpretation.dec.case.base *)
Theorem base : (interpret.dec Literal.DEC.Unsigned.End) \into \List[Ascii] = [].
Proof.
  quod idem est.
Qed.

Module recurrence. (* Ascii.String.Law.interpretation.dec.case.recurrence *)

(* Ascii.String.Law.interpretation.dec.case.recurrence.zero *)
Theorem zero
  : \forall (d : Literal.DEC.Unsigned),
      (interpret.dec (Literal.DEC.Unsigned.Zero d)) \into \List[Ascii]
      = (0x30%byte \into Ascii) :: ((interpret.dec d) \into \List[Ascii]).
Proof.
  intro d.
  ipso (interpretation1.dec.loop &d ((0x30%byte \into Ascii) :: [])).
Qed.

(* Ascii.String.Law.interpretation.dec.case.recurrence.one *)
Theorem one
  : \forall (d : Literal.DEC.Unsigned),
      (interpret.dec (Literal.DEC.Unsigned.One d)) \into \List[Ascii]
      = (0x31%byte \into Ascii) :: ((interpret.dec d) \into \List[Ascii]).
Proof.
  intro d.
  ipso (interpretation1.dec.loop &d ((0x31%byte \into Ascii) :: [])).
Qed.

(* Ascii.String.Law.interpretation.dec.case.recurrence.two *)
Theorem two
  : \forall (d : Literal.DEC.Unsigned),
      (interpret.dec (Literal.DEC.Unsigned.Two d)) \into \List[Ascii]
      = (0x32%byte \into Ascii) :: ((interpret.dec d) \into \List[Ascii]).
Proof.
  intro d.
  ipso (interpretation1.dec.loop &d ((0x32%byte \into Ascii) :: [])).
Qed.

(* Ascii.String.Law.interpretation.dec.case.recurrence.three *)
Theorem three
  : \forall (d : Literal.DEC.Unsigned),
      (interpret.dec (Literal.DEC.Unsigned.Three d)) \into \List[Ascii]
      = (0x33%byte \into Ascii) :: ((interpret.dec d) \into \List[Ascii]).
Proof.
  intro d.
  ipso (interpretation1.dec.loop &d ((0x33%byte \into Ascii) :: [])).
Qed.

(* Ascii.String.Law.interpretation.dec.case.recurrence.four *)
Theorem four
  : \forall (d : Literal.DEC.Unsigned),
      (interpret.dec (Literal.DEC.Unsigned.Four d)) \into \List[Ascii]
      = (0x34%byte \into Ascii) :: ((interpret.dec d) \into \List[Ascii]).
Proof.
  intro d.
  ipso (interpretation1.dec.loop &d ((0x34%byte \into Ascii) :: [])).
Qed.

(* Ascii.String.Law.interpretation.dec.case.recurrence.five *)
Theorem five
  : \forall (d : Literal.DEC.Unsigned),
      (interpret.dec (Literal.DEC.Unsigned.Five d)) \into \List[Ascii]
      = (0x35%byte \into Ascii) :: ((interpret.dec d) \into \List[Ascii]).
Proof.
  intro d.
  ipso (interpretation1.dec.loop &d ((0x35%byte \into Ascii) :: [])).
Qed.

(* Ascii.String.Law.interpretation.dec.case.recurrence.six *)
Theorem six
  : \forall (d : Literal.DEC.Unsigned),
      (interpret.dec (Literal.DEC.Unsigned.Six d)) \into \List[Ascii]
      = (0x36%byte \into Ascii) :: ((interpret.dec d) \into \List[Ascii]).
Proof.
  intro d.
  ipso (interpretation1.dec.loop &d ((0x36%byte \into Ascii) :: [])).
Qed.

(* Ascii.String.Law.interpretation.dec.case.recurrence.seven *)
Theorem seven
  : \forall (d : Literal.DEC.Unsigned),
      (interpret.dec (Literal.DEC.Unsigned.Seven d)) \into \List[Ascii]
      = (0x37%byte \into Ascii) :: ((interpret.dec d) \into \List[Ascii]).
Proof.
  intro d.
  ipso (interpretation1.dec.loop &d ((0x37%byte \into Ascii) :: [])).
Qed.

(* Ascii.String.Law.interpretation.dec.case.recurrence.eight *)
Theorem eight
  : \forall (d : Literal.DEC.Unsigned),
      (interpret.dec (Literal.DEC.Unsigned.Eight d)) \into \List[Ascii]
      = (0x38%byte \into Ascii) :: ((interpret.dec d) \into \List[Ascii]).
Proof.
  intro d.
  ipso (interpretation1.dec.loop &d ((0x38%byte \into Ascii) :: [])).
Qed.

(* Ascii.String.Law.interpretation.dec.case.recurrence.nine *)
Theorem nine
  : \forall (d : Literal.DEC.Unsigned),
      (interpret.dec (Literal.DEC.Unsigned.Nine d)) \into \List[Ascii]
      = (0x39%byte \into Ascii) :: ((interpret.dec d) \into \List[Ascii]).
Proof.
  intro d.
  ipso (interpretation1.dec.loop &d ((0x39%byte \into Ascii) :: [])).
Qed.

End recurrence. (* Ascii.String.Law.interpretation.dec.case.recurrence *)

End case. (* Ascii.String.Law.interpretation.dec.case *)

End dec. (* Ascii.String.Law.interpretation.dec *)

End interpretation1. (* Ascii.String.Law.interpretation *)

Module representation. (* Ascii.String.Law.representation *)

Module literal. (* Ascii.String.Law.representation.literal *)

Module bytes. (* Ascii.String.Law.representation.literal.bytes *)

(* A character's bytes, read off the front of a longer list, give that
 * character and leave the rest to be read.
 *)
(* Ascii.String.Law.representation.literal.bytes.prefix *)
Lemma prefix
  : \forall (c : Ascii) (rest : \List[Literal.Byte]),
      list.from.literal.bytes (Ascii.represent.literal.bytes c ++ rest)
      = ((::) c) \map (list.from.literal.bytes rest).
Proof.
  intros c rest.
  match &c with | introduction b end.
  match &b with | introduction b7 b6 b5 b4 b3 b2 b1 b0 end.
  match &b7 with | Zero | One end.
  - apply \delta-reduction Ascii.represent.literal.bytes to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    let x := (Byte.introduction 0 &b6 &b5 &b4 &b3 &b2 &b1 &b0 \into Literal.Byte)
      in |- *.
    let proof hx
      : (&x \into Byte) = Byte.introduction 0 &b6 &b5 &b4 &b3 &b2 &b1 &b0
      := Byte.Law.conversion.literal.byte.section
          (Byte.introduction 0 &b6 &b5 &b4 &b3 &b2 &b1 &b0).
    let proof x := &x.
    lemma head : (&x :: []) ++ &rest = &x :: &rest.
    { quod idem est. }
    leibniz
      -> &head,
      -> (interpretation1.literal.bytes.case.recurrence &x &rest)
      in |- *.
    simpl.
    leibniz &hx in |- *.
    quod idem est.
  - apply \delta-reduction Ascii.represent.literal.bytes to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    let x1 := (Byte.introduction 1 1 0 0 0 0 1 &b6 \into Literal.Byte)
      in |- *.
    let x2 := (Byte.introduction 1 0 &b5 &b4 &b3 &b2 &b1 &b0 \into Literal.Byte)
      in |- *.
    let proof hx1
      : (&x1 \into Byte)
        = Byte.introduction 1 1 0 0 0 0 1 &b6
      := Byte.Law.conversion.literal.byte.section
          (Byte.introduction 1 1 0 0 0 0 1 &b6).
    let proof hx2
      : (&x2 \into Byte) = Byte.introduction 1 0 &b5 &b4 &b3 &b2 &b1 &b0
      := Byte.Law.conversion.literal.byte.section
          (Byte.introduction 1 0 &b5 &b4 &b3 &b2 &b1 &b0).
    let proof x1 := &x1.
    let proof x2 := &x2.
    lemma head : (&x1 :: &x2 :: []) ++ &rest = &x1 :: &x2 :: &rest.
    { quod idem est. }
    leibniz
      -> &head,
      -> (interpretation1.literal.bytes.case.recurrence &x1 (&x2 :: &rest))
      in |- *.
    simpl.
    leibniz
      -> &hx1,
      -> &hx2
      in |- *.
    quod idem est.
Qed.

End bytes. (* Ascii.String.Law.representation.literal.bytes *)

End literal. (* Ascii.String.Law.representation.literal *)

Module dec. (* Ascii.String.Law.representation.dec *)

(* Ascii.String.Law.representation.dec.retraction *)
#[local]
Lemma retraction
  : \forall (d : Literal.DEC.Unsigned), represent.dec (interpret.dec d) = d.
Proof.
  intros d.
  apply \delta-reduction represent.dec to |- *.
  apply \beta-reduction to |- *.
  match &d with
  | | d' by IH | d' by IH | d' by IH | d' by IH | d' by IH
  | d' by IH | d' by IH | d' by IH | d' by IH | d' by IH
  end by Literal.DEC.Unsigned.induction.
  - quod idem est.
  - leibniz (interpretation1.dec.case.recurrence.zero &d') in |- *.
    ipso (trans (List.Law.folding.right.case.recurrence _ _ _ _), (congru Literal.DEC.Unsigned.Zero, &IH)).
  - leibniz (interpretation1.dec.case.recurrence.one &d') in |- *.
    ipso (trans (List.Law.folding.right.case.recurrence _ _ _ _), (congru Literal.DEC.Unsigned.One, &IH)).
  - leibniz (interpretation1.dec.case.recurrence.two &d') in |- *.
    ipso (trans (List.Law.folding.right.case.recurrence _ _ _ _), (congru Literal.DEC.Unsigned.Two, &IH)).
  - leibniz (interpretation1.dec.case.recurrence.three &d') in |- *.
    ipso (trans (List.Law.folding.right.case.recurrence _ _ _ _), (congru Literal.DEC.Unsigned.Three, &IH)).
  - leibniz (interpretation1.dec.case.recurrence.four &d') in |- *.
    ipso (trans (List.Law.folding.right.case.recurrence _ _ _ _), (congru Literal.DEC.Unsigned.Four, &IH)).
  - leibniz (interpretation1.dec.case.recurrence.five &d') in |- *.
    ipso (trans (List.Law.folding.right.case.recurrence _ _ _ _), (congru Literal.DEC.Unsigned.Five, &IH)).
  - leibniz (interpretation1.dec.case.recurrence.six &d') in |- *.
    ipso (trans (List.Law.folding.right.case.recurrence _ _ _ _), (congru Literal.DEC.Unsigned.Six, &IH)).
  - leibniz (interpretation1.dec.case.recurrence.seven &d') in |- *.
    ipso (trans (List.Law.folding.right.case.recurrence _ _ _ _), (congru Literal.DEC.Unsigned.Seven, &IH)).
  - leibniz (interpretation1.dec.case.recurrence.eight &d') in |- *.
    ipso (trans (List.Law.folding.right.case.recurrence _ _ _ _), (congru Literal.DEC.Unsigned.Eight, &IH)).
  - leibniz (interpretation1.dec.case.recurrence.nine &d') in |- *.
    ipso (trans (List.Law.folding.right.case.recurrence _ _ _ _), (congru Literal.DEC.Unsigned.Nine, &IH)).
Qed.

End dec. (* Ascii.String.Law.representation.dec *)

End representation. (* Ascii.String.Law.representation *)

Module conversion. (* Ascii.String.Law.conversion *)

Module list. (* Ascii.String.Law.conversion.list *)

(* The characters of a string are the list it is made of. *)
(* Ascii.String.Law.conversion.list.computation *)
Theorem computation
  : \forall (l : \List[Ascii]), (Ascii.String.introduction l) \into \List[Ascii] = l.
Proof.
  intros l.
  quod idem est.
Qed.

(* Each law is named by what the conversion of a string into a list is:
 * [retraction] when it undoes the conversion of a list into a string,
 * [section] when that conversion undoes it.
 *)
(* Ascii.String.Law.conversion.list.retraction *)
Theorem retraction : \forall (l : \List[Ascii]), l \into String \into \List[Ascii] = l.
Proof.
  intros l.
  quod idem est.
Qed.

(* Ascii.String.Law.conversion.list.section *)
Theorem section : \forall (s : String), s \into \List[Ascii] \into String = s.
Proof.
  intros s.
  match &s with | introduction l end.
  quod idem est.
Qed.

End list. (* Ascii.String.Law.conversion.list *)

Module literal. (* Ascii.String.Law.conversion.literal *)

Module bytes. (* Ascii.String.Law.conversion.literal.bytes *)

Module case. (* Ascii.String.Law.conversion.literal.bytes.case *)

(* Ascii.String.Law.conversion.literal.bytes.case.base *)
Theorem base : list.from.literal.bytes [] = Some [].
Proof.
  quod idem est.
Qed.

End case. (* Ascii.String.Law.conversion.literal.bytes.case *)

End bytes. (* Ascii.String.Law.conversion.literal.bytes *)

End literal. (* Ascii.String.Law.conversion.literal *)

End conversion. (* Ascii.String.Law.conversion *)

Module interpretation2. (* Ascii.String.Law.interpretation *)

Module literal. (* Ascii.String.Law.interpretation.literal *)

Module bytes. (* Ascii.String.Law.interpretation.literal.bytes *)

(* Every string prints as a literal that reads back. *)
(* Ascii.String.Law.interpretation.literal.bytes.section *)
Theorem section : \forall (s : String),
  interpret.literal.bytes (represent.literal.bytes s) = Some s.
Proof.
  intros s.
  match &s with | introduction l end.
  lemma characters
    : \forall (cs : \List[Ascii]),
        list.from.literal.bytes
          (List.fold.right
            (\fun (c : Ascii) (bytes : \List[Literal.Byte]) .
              Ascii.represent.literal.bytes c ++ bytes)
            [] cs)
        = Some cs.
  {
    intros cs.
    match cs with | Nil | Cons c (cs' by IH) end by List.induction.
    - quod idem est.
    - lemma unfolding
        : List.fold.right
            (\fun (c : Ascii) (bytes : \List[Literal.Byte]) .
              Ascii.represent.literal.bytes c ++ bytes)
            [] (&c :: &cs')
          = Ascii.represent.literal.bytes &c
            ++ List.fold.right
                (\fun (c : Ascii) (bytes : \List[Literal.Byte]) .
                  Ascii.represent.literal.bytes c ++ bytes)
                [] &cs'.
      {
        ipso (List.Law.folding.right.case.recurrence _ _ _ _).
      }
      leibniz
        -> &unfolding,
        -> (representation.literal.bytes.prefix &c
          (List.fold.right
            (\fun (c : Ascii) (bytes : \List[Literal.Byte]) .
              Ascii.represent.literal.bytes c ++ bytes)
            [] &cs')),
        -> &IH
        in |- *.
      quod idem est.
  }
  apply \delta-reduction interpret.literal.bytes, represent.literal.bytes, (_ \compose _) to |- *.
  apply \beta-reduction to |- *.
  leibniz
    -> (conversion.list.computation &l),
    -> (&characters &l)
    in |- *.
  quod idem est.
Qed.

End bytes. (* Ascii.String.Law.interpretation.literal.bytes *)

End literal. (* Ascii.String.Law.interpretation.literal *)

Module dec. (* Ascii.String.Law.interpretation.dec *)

(* Two numerals written with the same characters have the same digits. *)
(* Ascii.String.Law.interpretation.dec.injectivity *)
Theorem injectivity
  : \forall {d1 : Literal.DEC.Unsigned} {d2 : Literal.DEC.Unsigned},
      interpret.dec d1 = interpret.dec d2 -> d1 = d2.
Proof.
  intros d1 d2 e.
  congru represent.dec, &e |- f.
  leibniz
    -> (representation.dec.retraction &d1),
    -> (representation.dec.retraction &d2)
    in &f.
  ipso &f.
Qed.

End dec. (* Ascii.String.Law.interpretation.dec *)

End interpretation2. (* Ascii.String.Law.interpretation *)

Module interpretation. (* Ascii.String.Law.interpretation *)

Module literal. (* Ascii.String.Law.interpretation.literal *)

Module bytes. (* Ascii.String.Law.interpretation.literal.bytes *)

Include interpretation1.literal.bytes.
Include interpretation2.literal.bytes.

End bytes. (* Ascii.String.Law.interpretation.literal.bytes *)

End literal. (* Ascii.String.Law.interpretation.literal *)

Module dec. (* Ascii.String.Law.interpretation.dec *)

Include interpretation1.dec.
Include interpretation2.dec.

End dec. (* Ascii.String.Law.interpretation.dec *)

End interpretation. (* Ascii.String.Law.interpretation *)

Module membership. (* Ascii.String.Law.membership *)

(* Ascii.String.Law.membership.reflection *)
Theorem reflection : \forall (c : Ascii) (s : String),
  Assert (test.member c s) \Biconditional Contains c s.
Proof.
  intros c s.
  unfold test.member, Contains in |- *.
  ipso (List.Law.membership.reflection &c (&s \into \List[Ascii])).
Qed.

End membership. (* Ascii.String.Law.membership *)

Module concatenation. (* Ascii.String.Law.concatenation *)

(* Ascii.String.Law.concatenation.associativity *)
Theorem associativity
  : \forall (s : String) (t : String) (u : String), ((s ++ t) ++ u = s ++ (t ++ u))%a.
Proof.
  intros s t u.
  match &s with | introduction l1 end.
  match &t with | introduction l2 end.
  match &u with | introduction l3 end.
  unfold concat in |- *.
  leibniz
    -> (conversion.list.computation &l1),
    -> (conversion.list.computation &l2),
    -> (conversion.list.computation &l3),
    -> (conversion.list.computation (&l1 ++ &l2)),
    -> (conversion.list.computation (&l2 ++ &l3)),
    -> (List.Law.concatenation.associativity &l1 &l2 &l3)
    in |- *.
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
  - unfold concat, empty in |- *.
    leibniz
      -> (conversion.list.computation (@List.Nil Ascii)),
      -> (conversion.list.computation &l),
      -> &left
      in |- *.
    quod idem est.
  - unfold concat, empty in |- *.
    leibniz
      -> (conversion.list.computation (@List.Nil Ascii)),
      -> (conversion.list.computation &l),
      -> &right
      in |- *.
    quod idem est.
Qed.

End concatenation. (* Ascii.String.Law.concatenation *)

Module length. (* Ascii.String.Law.length *)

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
  unfold length, concat in |- *.
  leibniz
    -> (conversion.list.computation &l1),
    -> (conversion.list.computation &l2),
    -> (conversion.list.computation (&l1 ++ &l2))
    in |- *.
  ipso (List.Law.length.additivity.over.concatenation &l1 &l2).
Qed.

End over. (* Ascii.String.Law.length.additivity.over *)

End additivity. (* Ascii.String.Law.length.additivity *)

End length. (* Ascii.String.Law.length *)

Module casing. (* Ascii.String.Law.casing *)

Module en. (* Ascii.String.Law.casing.en *)

Module upper. (* Ascii.String.Law.casing.en.upper *)

Module preservation. (* Ascii.String.Law.casing.en.upper.preservation *)

(* Ascii.String.Law.casing.en.upper.preservation.length *)
Theorem length : \forall (s : String), \cardinality (case.en.upper s) = \cardinality s.
Proof.
  intros s.
  unfold (\cardinality _), Ascii_String_sized in |- *.
  match &s with | introduction l end.
  unfold length, case.en.upper in |- *.
  leibniz
    -> (conversion.list.computation &l),
    -> (conversion.list.computation (Ascii.case.en.upper \map &l))
    in |- *.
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
  unfold case.en.upper, concat in |- *.
  leibniz
    -> (conversion.list.computation &l1),
    -> (conversion.list.computation &l2),
    -> (conversion.list.computation (&l1 ++ &l2)),
    -> (conversion.list.computation (Ascii.case.en.upper \map &l1)),
    -> (conversion.list.computation (Ascii.case.en.upper \map &l2))
    in |- *.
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
  unfold length, case.en.lower in |- *.
  leibniz
    -> (conversion.list.computation &l),
    -> (conversion.list.computation (Ascii.case.en.lower \map &l))
    in |- *.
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
  unfold case.en.lower, concat in |- *.
  leibniz
    -> (conversion.list.computation &l1),
    -> (conversion.list.computation &l2),
    -> (conversion.list.computation (&l1 ++ &l2)),
    -> (conversion.list.computation (Ascii.case.en.lower \map &l1)),
    -> (conversion.list.computation (Ascii.case.en.lower \map &l2))
    in |- *.
  ipso
    (congru Ascii.String.introduction,
      (List.Law.mapping.distributivity.over.concatenation Ascii.case.en.lower &l1 &l2)).
Qed.

End over. (* Ascii.String.Law.casing.en.lower.distributivity.over *)

End distributivity. (* Ascii.String.Law.casing.en.lower.distributivity *)

End lower. (* Ascii.String.Law.casing.en.lower *)

End en. (* Ascii.String.Law.casing.en *)

End casing. (* Ascii.String.Law.casing *)

Module indexing. (* Ascii.String.Law.indexing *)

(* Ascii.String.Law.indexing.specification *)
Theorem specification
  : \forall (s : String) (i : \Nat0.Fast),
      (\forsome (c : Ascii), get s i = Some c) \Biconditional (i < \cardinality s)%nat0_fast.
Proof.
  intros s i.
  unfold (\cardinality _), Ascii_String_sized in |- *.
  match &s with | introduction l end.
  unfold get, length in |- *.
  leibniz (conversion.list.computation &l) in |- *.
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
  unfold (\cardinality _), Ascii_String_sized, length in &h.
  leibniz (conversion.list.computation &l1) in &h.
  unfold get, concat in |- *.
  leibniz
    -> (conversion.list.computation &l1),
    -> (conversion.list.computation &l2),
    -> (conversion.list.computation (&l1 ++ &l2))
    in |- *.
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
  unfold get, length, concat in |- *.
  leibniz
    -> (conversion.list.computation &l1),
    -> (conversion.list.computation &l2),
    -> (conversion.list.computation (&l1 ++ &l2))
    in |- *.
  ipso (List.Law.indexing.right.translation &i &l1 &l2).
Qed.

End right. (* Ascii.String.Law.indexing.right *)

End indexing. (* Ascii.String.Law.indexing *)

Module substring. (* Ascii.String.Law.substring *)

(* Ascii.String.Law.substring.identity *)
Theorem identity : \forall (s : String), substring s 0%nat0_fast (\cardinality s) = s.
Proof.
  intros s.
  unfold (\cardinality _), Ascii_String_sized in |- *.
  match &s with | introduction l end.
  unfold substring, length in |- *.
  leibniz
    -> (conversion.list.computation &l),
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
  unfold length, substring in |- *.
  leibniz
    -> (conversion.list.computation &l),
    -> (conversion.list.computation (List.take &len (List.drop &start &l))),
    -> (List.Law.taking.length (List.drop &start &l) &len),
    -> (List.Law.dropping.length &l &start)
    in |- *.
  quod idem est.
Qed.

End substring. (* Ascii.String.Law.substring *)

Module equality. (* Ascii.String.Law.equality *)

(* Ascii.String.Law.equality.reflection *)
Theorem reflection : \forall (s : String) (t : String), equal_to s t = true \Biconditional s = t.
Proof.
  intros s t.
  match &s with | introduction l end.
  match &t with | introduction m end.
  unfold equal_to in |- *.
  leibniz
    -> (conversion.list.computation &l),
    -> (conversion.list.computation &m)
    in |- *.
  let proof r := Setoid.Decidable.reflection &l &m.
  divide et impera.
  - intro e.
    ipso (congru Ascii.String.introduction, (modus aequans &r, &e)).
  - intro e.
    congru (\into \List[Ascii]), &e |- e'.
    leibniz
      -> (conversion.list.computation &l),
      -> (conversion.list.computation &m)
      in &e'.
    ipso (modus aequans &r, &e').
Qed.

End equality. (* Ascii.String.Law.equality *)

Module order. (* Ascii.String.Law.order *)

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
  unfold Precedes in |- *.
  leibniz
    -> (conversion.list.computation &l),
    -> (conversion.list.computation &m)
    in |- *.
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

End order. (* Ascii.String.Law.order *)

Module iteration. (* Ascii.String.Law.iteration *)

(* Ascii.String.Law.iteration.specification *)
Theorem specification
  : \forall (s : String), List.collect (Iterable.seed s) = s \into \List[Ascii].
Proof.
  intros s.
  ipso (List.Law.collection.identity (&s \into \List[Ascii])).
Qed.

End iteration. (* Ascii.String.Law.iteration *)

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
String Notation Ascii Ascii.interpret.literal.bytes Ascii.represent.literal.bytes
  : principia_ascii_scope.

#[global]
Bind Scope principia_ascii_scope with Ascii.

#[export]
Existing Instance Ascii.Ascii_into_byte.
#[export]
Existing Instance Ascii.Byte_into_ascii.
#[export]
Existing Instance Ascii.Ascii_into_u8.
#[export]
Existing Instance Ascii.Ascii_comparable.
#[export]
Existing Instance Ascii.Ascii_hash.
#[export]
Existing Instance Ascii.Ascii_ordered.

#[export]
Instance Ascii_min_max_distributive_lattice
  : Lattice.Distributive (Closure.Reflexive Ascii.Precedes) (\min) (\max) :=
  Ordered.Law.lattice.distributive.


Export (notations) Ascii.String.

(* A string is written as a string literal under its key, ["abc"%a], and a
 * closed one prints back so.
 *)
#[global]
String Notation Ascii.String Ascii.String.interpret.literal.bytes
  Ascii.String.represent.literal.bytes
  : principia_ascii_string_scope.

#[global]
Bind Scope principia_ascii_string_scope with Ascii.String.

#[export]
Existing Instance Ascii.String.Ascii_String_into_list.
#[export]
Existing Instance Ascii.String.List_into_ascii_string.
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
