(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Monoid.
From Principia Require Import Algebra.Projection.
From Principia Require Import Algebra.Semi.Group.
From Principia Require Import Coding.Machine.Bit.
From Principia Require Import Coding.Machine.Byte.
From Principia Require Import Coding.Machine.Unsigned.U32.
From Principia Require Import Coding.Machine.Word.W32.
From Principia Require Import Coding.Text.Ascii.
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
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.
From Principia Require Import Types.Typeclass.Into.
From Principia Require Import Types.Typeclass.Iterable.
From Principia Require Import Types.Typeclass.Membership.
From Principia Require Import Types.Typeclass.Not.
From Principia Require Import Types.Typeclass.Or.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Sized.

#[local]
Unset Elimination Schemes.

Module Utf8. (* Utf8 *)

(* The constructors below take only bytes that spell a character, so the
 * checks they assert come first, and [test] takes them by alias. Each follows
 * a rule of the grammar of UTF-8 in RFC 3629, section 4, written below as the
 * bits of each byte, most significant first, with x for a bit of the
 * character's code.
 *)
Module bytes. (* Utf8.bytes *)

(* A continuation byte:
 *
 *   10xxxxxx
 *)
(* Utf8.bytes.tail *)
(* [Byte -> \Bool] *)
Definition tail := \fun (x : Byte) .
  match x with
  | Byte.introduction 1 0 _ _ _ _ _ _ => true
  | _ => false
  end.

(* A character of one byte:
 *
 *   0xxxxxxx
 *)
(* Utf8.bytes.one *)
(* [Byte -> \Bool] *)
Definition one := \fun (x : Byte) .
  match x with
  | Byte.introduction 0 _ _ _ _ _ _ _ => true
  | _ => false
  end.

(* A character of two bytes:
 *
 *   110xxxxx 10xxxxxx
 *
 * except a first byte 1100000x, which would spell U+0000 to U+007F again.
 *)
(* Utf8.bytes.two *)
(* [Byte -> Byte -> \Bool] *)
Definition two := \fun (x : Byte) (y : Byte) .
  match x with
  | Byte.introduction 1 1 0 0 0 0 0 _ => false
  | Byte.introduction 1 1 0 _ _ _ _ _ => bytes.tail y
  | _ => false
  end.

(* A character of three bytes:
 *
 *   1110xxxx 10xxxxxx 10xxxxxx
 *
 * except a second byte 100xxxxx after 11100000, which would spell U+0000 to
 * U+07FF again, and 101xxxxx after 11101101, which would spell the
 * surrogates U+D800 to U+DFFF.
 *)
(* Utf8.bytes.three *)
(* [Byte -> Byte -> Byte -> \Bool] *)
Definition three := \fun (x : Byte) (y : Byte) (z : Byte) .
  match x with
  | Byte.introduction 1 1 1 0 0 0 0 0 =>
      match y with
      | Byte.introduction 1 0 1 _ _ _ _ _ => bytes.tail z
      | _ => false
      end
  | Byte.introduction 1 1 1 0 1 1 0 1 =>
      match y with
      | Byte.introduction 1 0 0 _ _ _ _ _ => bytes.tail z
      | _ => false
      end
  | Byte.introduction 1 1 1 0 _ _ _ _ =>
      (bytes.tail y) \and (bytes.tail z)
  | _ => false
  end.

(* A character of four bytes:
 *
 *   11110xxx 10xxxxxx 10xxxxxx 10xxxxxx
 *
 * except a first byte past 11110100, a second byte 1000xxxx after 11110000,
 * which would spell U+0000 to U+FFFF again, and one past 1000xxxx after
 * 11110100, which would pass U+10FFFF.
 *)
(* Utf8.bytes.four *)
(* [Byte -> Byte -> Byte -> Byte -> \Bool] *)
Definition four := \fun (x : Byte) (y : Byte) (z : Byte) (w : Byte) .
  match x with
  | Byte.introduction 1 1 1 1 0 0 0 0 =>
      match y with
      | Byte.introduction 1 0 0 0 _ _ _ _ => false
      | Byte.introduction 1 0 _ _ _ _ _ _ => (bytes.tail z) \and (bytes.tail w)
      | _ => false
      end
  | Byte.introduction 1 1 1 1 0 1 0 0 =>
      match y with
      | Byte.introduction 1 0 0 0 _ _ _ _ =>
          (bytes.tail z) \and (bytes.tail w)
      | _ => false
      end
  | Byte.introduction 1 1 1 1 0 0 _ _ =>
      (bytes.tail y) \and ((bytes.tail z) \and (bytes.tail w))
  | _ => false
  end.

End bytes. (* Utf8.bytes *)

(* A Unicode character, U+0000 to U+10FFFF without the surrogates U+D800 to
 * U+DFFF, held as the one to four bytes UTF-8 spells it with, first byte
 * first. Each constructor carries the proof that its bytes spell a character,
 * so no other value can be built.
 *)
(* Utf8.T *)
Inductive T : \Universe :=
  | OneByte    : \forall (x : Byte), Assert (bytes.one x) -> T
  | TwoBytes   : \forall (x : Byte) (y : Byte), Assert (bytes.two x y) -> T
  | ThreeBytes : \forall (x : Byte) (y : Byte) (z : Byte), Assert (bytes.three x y z) -> T
  | FourBytes : \forall (x : Byte) (y : Byte) (z : Byte) (w : Byte),
    Assert (bytes.four x y z w) -> T.

#[export]
Abbreviation Utf8 := T.

#[local]
Open Scope principia_list_scope.

(* The code the bits of one to four UTF-8 bytes spell, their marker bits read
 * past: 0xxxxxxx gives xxxxxxx, 110xxxxx 10yyyyyy gives xxxxxyyyyyy, and so on
 * to four bytes; any other number of bytes gives 0.
 *)
(* Utf8.decode *)
(* [\List[Byte] -> U32] *)
Definition decode := \fun (l : \List[Byte]) .
  match l with
  | Byte.introduction _ a6 a5 a4 a3 a2 a1 a0 :: [] =>
      U32.introduction
        (Word.W32.introduction
          (Byte.introduction 0 0 0 0 0 0 0 0)
          (Byte.introduction 0 0 0 0 0 0 0 0)
          (Byte.introduction 0 0 0 0 0 0 0 0)
          (Byte.introduction 0 a6 a5 a4 a3 a2 a1 a0))
  | Byte.introduction _ _ _ a10 a9 a8 a7 a6
    :: Byte.introduction _ _ a5 a4 a3 a2 a1 a0
    :: [] =>
      U32.introduction
        (Word.W32.introduction
          (Byte.introduction 0 0 0 0 0 0 0 0)
          (Byte.introduction 0 0 0 0 0 0 0 0)
          (Byte.introduction 0 0 0 0 0 a10 a9 a8)
          (Byte.introduction a7 a6 a5 a4 a3 a2 a1 a0))
  | Byte.introduction _ _ _ _ a15 a14 a13 a12
    :: Byte.introduction _ _ a11 a10 a9 a8 a7 a6
    :: Byte.introduction _ _ a5 a4 a3 a2 a1 a0
    :: [] =>
      U32.introduction
        (Word.W32.introduction
          (Byte.introduction 0 0 0 0 0 0 0 0)
          (Byte.introduction 0 0 0 0 0 0 0 0)
          (Byte.introduction a15 a14 a13 a12 a11 a10 a9 a8)
          (Byte.introduction a7 a6 a5 a4 a3 a2 a1 a0))
  | Byte.introduction _ _ _ _ _ a20 a19 a18
    :: Byte.introduction _ _ a17 a16 a15 a14 a13 a12
    :: Byte.introduction _ _ a11 a10 a9 a8 a7 a6
    :: Byte.introduction _ _ a5 a4 a3 a2 a1 a0
    :: [] =>
      U32.introduction
        (Word.W32.introduction
          (Byte.introduction 0 0 0 0 0 0 0 0)
          (Byte.introduction 0 0 0 a20 a19 a18 a17 a16)
          (Byte.introduction a15 a14 a13 a12 a11 a10 a9 a8)
          (Byte.introduction a7 a6 a5 a4 a3 a2 a1 a0))
  | _ => U32.Zero
  end.

(* The UTF-8 bytes of a code, as few as its bits allow: one byte below 2^7,
 * two below 2^11, three below 2^16, four below 2^21, and none from 2^21 on.
 * No other rule of UTF-8 is applied, so a surrogate is written all the same.
 *)
(* Utf8.encode *)
(* [U32 -> \List[Byte]] *)
Definition encode := \fun (u : U32) .
  match u with
  | U32.introduction
      (Word.W32.introduction
        (Byte.introduction 0 0 0 0 0 0 0 0)
        (Byte.introduction 0 0 0 0 0 0 0 0)
        (Byte.introduction 0 0 0 0 0 0 0 0)
        (Byte.introduction 0 a6 a5 a4 a3 a2 a1 a0)) =>
      Byte.introduction 0 a6 a5 a4 a3 a2 a1 a0 :: []
  | U32.introduction
      (Word.W32.introduction
        (Byte.introduction 0 0 0 0 0 0 0 0)
        (Byte.introduction 0 0 0 0 0 0 0 0)
        (Byte.introduction 0 0 0 0 0 a10 a9 a8)
        (Byte.introduction a7 a6 a5 a4 a3 a2 a1 a0)) =>
      Byte.introduction 1 1 0 a10 a9 a8 a7 a6
      :: Byte.introduction 1 0 a5 a4 a3 a2 a1 a0
      :: []
  | U32.introduction
      (Word.W32.introduction
        (Byte.introduction 0 0 0 0 0 0 0 0)
        (Byte.introduction 0 0 0 0 0 0 0 0)
        (Byte.introduction a15 a14 a13 a12 a11 a10 a9 a8)
        (Byte.introduction a7 a6 a5 a4 a3 a2 a1 a0)) =>
      Byte.introduction 1 1 1 0 a15 a14 a13 a12
      :: Byte.introduction 1 0 a11 a10 a9 a8 a7 a6
      :: Byte.introduction 1 0 a5 a4 a3 a2 a1 a0
      :: []
  | U32.introduction
      (Word.W32.introduction
        (Byte.introduction 0 0 0 0 0 0 0 0)
        (Byte.introduction 0 0 0 a20 a19 a18 a17 a16)
        (Byte.introduction a15 a14 a13 a12 a11 a10 a9 a8)
        (Byte.introduction a7 a6 a5 a4 a3 a2 a1 a0)) =>
      Byte.introduction 1 1 1 1 0 a20 a19 a18
      :: Byte.introduction 1 0 a17 a16 a15 a14 a13 a12
      :: Byte.introduction 1 0 a11 a10 a9 a8 a7 a6
      :: Byte.introduction 1 0 a5 a4 a3 a2 a1 a0
      :: []
  | _ => []
  end.

(* The bytes of a character, first byte first. *)
#[export]
Instance Utf8_into_list_byte
  : Utf8 \Into \List[Byte] :=
  {| Into.into :=
      \fun (c : Utf8) .
        match c with
        | Utf8.OneByte x _ => x :: []
        | Utf8.TwoBytes x y _ => x :: y :: []
        | Utf8.ThreeBytes x y z _ => x :: y :: z :: []
        | Utf8.FourBytes x y z w _ => x :: y :: z :: w :: []
        end |}.

(* [Some c] when the bytes spell exactly one character [c], [None] otherwise. *)
#[export]
Instance List_Byte_into_option_utf8
  : \List[Byte] \Into Option Utf8 :=
  {| Into.into :=
      \fun (l : \List[Byte]) .
        match l with
        | x :: [] => Assert.guard (bytes.one x) (Utf8.OneByte x)
        | x :: y :: [] => Assert.guard (bytes.two x y) (Utf8.TwoBytes x y)
        | x :: y :: z :: [] => Assert.guard (bytes.three x y z) (Utf8.ThreeBytes x y z)
        | x :: y :: z :: w :: [] => Assert.guard (bytes.four x y z w) (Utf8.FourBytes x y z w)
        | _ => None
        end |}.

(* [Some a] for U+0000 to U+00FF, the characters an [Ascii] converts into, and
 * [None] from U+0100 on.
 *)
#[export]
Instance Utf8_into_option_ascii
  : Utf8 \Into Option Ascii :=
  {| Into.into :=
      \fun (c : Utf8) .
        match c with
        | Utf8.OneByte x _ => Some (Ascii.introduction x)
        | Utf8.TwoBytes
            (Byte.introduction 1 1 0 0 0 0 1 b6)
            (Byte.introduction 1 0 b5 b4 b3 b2 b1 b0)
            _ =>
            Some (Ascii.introduction (Byte.introduction 1 b6 b5 b4 b3 b2 b1 b0))
        | _ => None
        end |}.

(* An [Ascii] character read as Latin-1, whose 256 codes are U+0000 to
 * U+00FF: a code below 128 takes one byte, 0xxxxxxx, and one from 128 two,
 * 1100001x 10xxxxxx.
 *)
#[export]
Instance Ascii_into_utf8
  : Ascii \Into Utf8 :=
  {| Into.into :=
      \fun (a : Ascii) .
        match a with
        | Ascii.introduction (Byte.introduction 0 b6 b5 b4 b3 b2 b1 b0) =>
            Utf8.OneByte (Byte.introduction 0 b6 b5 b4 b3 b2 b1 b0) Assert.introduction
        | Ascii.introduction (Byte.introduction 1 b6 b5 b4 b3 b2 b1 b0) =>
            Utf8.TwoBytes
              (Byte.introduction 1 1 0 0 0 0 1 b6)
              (Byte.introduction 1 0 b5 b4 b3 b2 b1 b0)
              Assert.introduction
        end |}.

(* The code point of a character, U+0000 to U+10FFFF: the bits its bytes spell. *)
#[export]
Instance Utf8_into_u32
  : Utf8 \Into U32 :=
  {| Into.into :=
      \fun (c : Utf8) .
        decode (c \into \List[Byte]) |}.

(* [Some c] for the code of a character [c], and [None] for a surrogate,
 * U+D800 to U+DFFF, or a code past U+10FFFF, whose bytes from [encode] are
 * refused by the conversion of bytes into a character.
 *)
#[export]
Instance U32_into_option_utf8
  : U32 \Into Option Utf8 :=
  {| Into.into :=
      \fun (u : U32) .
        (encode u) \into Option Utf8 |}.

Module represent. (* Utf8.represent *)

Module literal. (* Utf8.represent.literal *)

(* The UTF-8 bytes of [c], which are its own bytes. *)
(* Utf8.represent.literal.bytes *)
(* [Utf8 -> \List[Literal.Byte]] *)
Definition bytes := \fun (c : Utf8) .
  (\into Literal.Byte) \map (c \into \List[Byte]).

End literal. (* Utf8.represent.literal *)

(* The decimal digit [c] spells, as the constructor of [Literal.DEC.Unsigned]
 * that writes it, or [None] when [c] is no decimal digit.
 *)
(* Utf8.represent.dec *)
(* [Utf8 -> Option (Literal.DEC.Unsigned -> Literal.DEC.Unsigned)] *)
Definition dec := \fun (c : Utf8) .
  match c with
  | Utf8.OneByte (Byte.introduction 0 0 1 1 0 0 0 0) _ => Some Literal.DEC.Unsigned.Zero
  | Utf8.OneByte (Byte.introduction 0 0 1 1 0 0 0 1) _ => Some Literal.DEC.Unsigned.One
  | Utf8.OneByte (Byte.introduction 0 0 1 1 0 0 1 0) _ => Some Literal.DEC.Unsigned.Two
  | Utf8.OneByte (Byte.introduction 0 0 1 1 0 0 1 1) _ => Some Literal.DEC.Unsigned.Three
  | Utf8.OneByte (Byte.introduction 0 0 1 1 0 1 0 0) _ => Some Literal.DEC.Unsigned.Four
  | Utf8.OneByte (Byte.introduction 0 0 1 1 0 1 0 1) _ => Some Literal.DEC.Unsigned.Five
  | Utf8.OneByte (Byte.introduction 0 0 1 1 0 1 1 0) _ => Some Literal.DEC.Unsigned.Six
  | Utf8.OneByte (Byte.introduction 0 0 1 1 0 1 1 1) _ => Some Literal.DEC.Unsigned.Seven
  | Utf8.OneByte (Byte.introduction 0 0 1 1 1 0 0 0) _ => Some Literal.DEC.Unsigned.Eight
  | Utf8.OneByte (Byte.introduction 0 0 1 1 1 0 0 1) _ => Some Literal.DEC.Unsigned.Nine
  | _                                                  => None
  end.

(* The value of the hexadecimal digit [c], in either case, or [None] when [c]
 * is no hexadecimal digit.
 *)
(* Utf8.represent.hex *)
(* [Utf8 -> Option \Nat0.Fast] *)
Definition hex := \fun (c : Utf8) .
  match c with
  | Utf8.OneByte (Byte.introduction 0 0 1 1 0 0 0 0) _ => Some 0%nat0_fast
  | Utf8.OneByte (Byte.introduction 0 0 1 1 0 0 0 1) _ => Some 1%nat0_fast
  | Utf8.OneByte (Byte.introduction 0 0 1 1 0 0 1 0) _ => Some 10%nat0_fast
  | Utf8.OneByte (Byte.introduction 0 0 1 1 0 0 1 1) _ => Some 11%nat0_fast
  | Utf8.OneByte (Byte.introduction 0 0 1 1 0 1 0 0) _ => Some 100%nat0_fast
  | Utf8.OneByte (Byte.introduction 0 0 1 1 0 1 0 1) _ => Some 101%nat0_fast
  | Utf8.OneByte (Byte.introduction 0 0 1 1 0 1 1 0) _ => Some 110%nat0_fast
  | Utf8.OneByte (Byte.introduction 0 0 1 1 0 1 1 1) _ => Some 111%nat0_fast
  | Utf8.OneByte (Byte.introduction 0 0 1 1 1 0 0 0) _ => Some 1000%nat0_fast
  | Utf8.OneByte (Byte.introduction 0 0 1 1 1 0 0 1) _ => Some 1001%nat0_fast
  | Utf8.OneByte (Byte.introduction 0 1 0 0 0 0 0 1) _ => Some 1010%nat0_fast
  | Utf8.OneByte (Byte.introduction 0 1 0 0 0 0 1 0) _ => Some 1011%nat0_fast
  | Utf8.OneByte (Byte.introduction 0 1 0 0 0 0 1 1) _ => Some 1100%nat0_fast
  | Utf8.OneByte (Byte.introduction 0 1 0 0 0 1 0 0) _ => Some 1101%nat0_fast
  | Utf8.OneByte (Byte.introduction 0 1 0 0 0 1 0 1) _ => Some 1110%nat0_fast
  | Utf8.OneByte (Byte.introduction 0 1 0 0 0 1 1 0) _ => Some 1111%nat0_fast
  | Utf8.OneByte (Byte.introduction 0 1 1 0 0 0 0 1) _ => Some 1010%nat0_fast
  | Utf8.OneByte (Byte.introduction 0 1 1 0 0 0 1 0) _ => Some 1011%nat0_fast
  | Utf8.OneByte (Byte.introduction 0 1 1 0 0 0 1 1) _ => Some 1100%nat0_fast
  | Utf8.OneByte (Byte.introduction 0 1 1 0 0 1 0 0) _ => Some 1101%nat0_fast
  | Utf8.OneByte (Byte.introduction 0 1 1 0 0 1 0 1) _ => Some 1110%nat0_fast
  | Utf8.OneByte (Byte.introduction 0 1 1 0 0 1 1 0) _ => Some 1111%nat0_fast
  | _ => None
  end.

End represent. (* Utf8.represent *)

Module interpret. (* Utf8.interpret *)

Module literal. (* Utf8.interpret.literal *)

(* Reads the UTF-8 bytes of a string literal as one character, by the
 * conversion of bytes into a character.
 *)
(* Utf8.interpret.literal.bytes *)
(* [\List[Literal.Byte] -> Option Utf8] *)
Definition bytes := \fun (l : \List[Literal.Byte]) .
  ((\into Byte) \map l) \into Option Utf8.

End literal. (* Utf8.interpret.literal *)

End interpret. (* Utf8.interpret *)

(* Characters are ordered by their codes. *)
(* Utf8.Precedes *)
(* [Utf8 -> Utf8 -> \Prop] *)
Definition Precedes := \fun (x : Utf8) (y : Utf8) . ((x \into U32) < (y \into U32))%u32.

#[global]
Notation "x < y" := (Precedes x y) (only parsing)
  : principia_utf8_scope.

(* Utf8.PrecedesOrEqualTo *)
(* [Utf8 -> Utf8 -> \Prop] *)
Definition PrecedesOrEqualTo := Closure.Reflexive Precedes.

#[global]
Notation "x <= y" := (PrecedesOrEqualTo x y) (only parsing)
  : principia_utf8_scope.

#[global]
Notation "x > y" := (Precedes y x) (only parsing)
  : principia_utf8_scope.
#[global]
Notation "x >= y" := (PrecedesOrEqualTo y x) (only parsing)
  : principia_utf8_scope.

#[global]
Notation "'(<)'" := Precedes (only parsing)
  : principia_utf8_scope.
#[global]
Notation "'(>)'" := (\swap Precedes) (only parsing)
  : principia_utf8_scope.
#[global]
Notation "'(<=)'" := PrecedesOrEqualTo (only parsing)
  : principia_utf8_scope.
#[global]
Notation "'(>=)'" := (\swap PrecedesOrEqualTo) (only parsing)
  : principia_utf8_scope.

(* Utf8.equal_to *)
(* [Utf8 -> Utf8 -> \Bool] *)
Definition equal_to := \fun (x : Utf8) (y : Utf8) .
  ((x \into U32) == (y \into U32)).

Module hash. (* Utf8.hash *)

(* [x] read into a hasher as its code point, by [U32.hash.absorb]. *)
(* Utf8.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> Utf8 -> S -> S] *)
Definition absorb :=
  \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} .
    (U32.hash.absorb \compose (\into U32) : Utf8 -> S -> S).

End hash. (* Utf8.hash *)

(* Utf8.precedes *)
(* [Utf8 -> Utf8 -> \Bool] *)
Definition precedes := \fun (x : Utf8) (y : Utf8) .
  ((x \into U32) \precedes (y \into U32)).


Module test. (* Utf8.test *)

Module bytes := bytes. (* Utf8.test.bytes *)

(* The digits [0] to [9], U+0030 to U+0039. *)
(* Utf8.test.digit *)
(* [Utf8 -> \Bool] *)
Definition digit := \fun (c : Utf8) .
  (\not (precedes c (Utf8.OneByte 0x30%byte Assert.introduction))) \and
    (\not (precedes (Utf8.OneByte 0x39%byte Assert.introduction) c)).

(* The letters of the English alphabet, [A] to [Z] in either case; other
 * alphabets have letters of their own.
 *)
Module en. (* Utf8.test.en *)

(* The upper case letters [A] to [Z], U+0041 to U+005A. *)
(* Utf8.test.en.upper *)
(* [Utf8 -> \Bool] *)
Definition upper := \fun (c : Utf8) .
  (\not (precedes c (Utf8.OneByte 0x41%byte Assert.introduction))) \and
    (\not (precedes (Utf8.OneByte 0x5a%byte Assert.introduction) c)).

(* The lower case letters [a] to [z], U+0061 to U+007A. *)
(* Utf8.test.en.lower *)
(* [Utf8 -> \Bool] *)
Definition lower := \fun (c : Utf8) .
  (\not (precedes c (Utf8.OneByte 0x61%byte Assert.introduction))) \and
    (\not (precedes (Utf8.OneByte 0x7a%byte Assert.introduction) c)).

(* The ASCII letters of either case; no other letter is one of them. *)
(* Utf8.test.en.letter *)
(* [Utf8 -> \Bool] *)
Definition letter := \fun (c : Utf8) . (test.en.upper c) \or (test.en.lower c).

End en. (* Utf8.test.en *)

(* The space, U+0020, and the controls tab, line feed, vertical tab, form
 * feed and carriage return, U+0009 to U+000D.
 *)
(* Utf8.test.whitespace *)
(* [Utf8 -> \Bool] *)
Definition whitespace := \fun (c : Utf8) .
  (equal_to c (Utf8.OneByte 0x20%byte Assert.introduction)) \or
    ((\not (precedes c (Utf8.OneByte 0x09%byte Assert.introduction))) \and
      (\not (precedes (Utf8.OneByte 0x0d%byte Assert.introduction) c))).

Module c0. (* Utf8.test.c0 *)

(* [c] is a C0 control, U+0000 to U+001F, the control set of ISO/IEC 6429
 * below the space.
 *)
(* Utf8.test.c0.control *)
(* [Utf8 -> \Bool] *)
Definition control := \fun (c : Utf8) .
  match c with
  | Utf8.OneByte (Byte.introduction 0 0 0 _ _ _ _ _) _ => true
  | _                                                  => false
  end.

End c0. (* Utf8.test.c0 *)

Module code. (* Utf8.test.code *)

(* [c] is the one code unit [b]: a character of one byte, that byte. A
 * character of more bytes is told apart by its constructor alone.
 *)
(* Utf8.test.code.unit *)
(* [Utf8 -> Byte -> \Bool] *)
Definition unit := \fun (c : Utf8) (b : Byte) .
  match c with
  | Utf8.OneByte x _ => Byte.equal_to x b
  | _                => false
  end.

End code. (* Utf8.test.code *)

End test. (* Utf8.test *)

Module case. (* Utf8.case *)

(* The case maps of the English alphabet, which change only its letters. *)
Module en. (* Utf8.case.en *)

(* A character up to U+00FF turned upper case by [Ascii.case.en.upper], which
 * changes the ASCII lower case letters alone; any other character unchanged.
 *)
(* Utf8.case.en.upper *)
(* [Utf8 -> Utf8] *)
Definition upper := \fun (c : Utf8) .
  match (c \into Option Ascii) with
  | None   => c
  | Some a => (Ascii.case.en.upper a) \into Utf8
  end.

(* A character up to U+00FF turned lower case by [Ascii.case.en.lower], which
 * changes the ASCII upper case letters alone; any other character unchanged.
 *)
(* Utf8.case.en.lower *)
(* [Utf8 -> Utf8] *)
Definition lower := \fun (c : Utf8) .
  match (c \into Option Ascii) with
  | None   => c
  | Some a => (Ascii.case.en.lower a) \into Utf8
  end.

End en. (* Utf8.case.en *)

End case. (* Utf8.case *)

#[local]
Open Scope principia_utf8_scope.

Module Law1. (* Utf8.Law *)

Module conversion1. (* Utf8.Law.conversion *)

Module bytes. (* Utf8.Law.conversion.bytes *)

(* A character's bytes read back as that character. *)
(* Utf8.Law.conversion.bytes.section *)
Theorem section : \forall (c : Utf8), c \into \List[Byte] \into Option Utf8 = Some c.
Proof.
  intros c.
  match c with
  | OneByte x p | TwoBytes x y p | ThreeBytes x y z p | FourBytes x y z w p
  end.
  - ipso (Assert.Law.guarding.evaluation (test.bytes.one x) (Utf8.OneByte x) p).
  - ipso (Assert.Law.guarding.evaluation (test.bytes.two x y) (Utf8.TwoBytes x y) p).
  - ipso (Assert.Law.guarding.evaluation (test.bytes.three x y z) (Utf8.ThreeBytes x y z) p).
  - ipso
      (Assert.Law.guarding.evaluation (test.bytes.four x y z w) (Utf8.FourBytes x y z w)
        p).
Qed.

(* The only bytes that read as a character are its own. *)
(* Utf8.Law.conversion.bytes.inversion *)
Theorem inversion
  : \forall (l : \List[Byte]) (c : Utf8), l \into Option Utf8 = Some c -> c \into \List[Byte] = l.
Proof.
  intros l c h.
  match l with | Nil | Cons x l1 end.
  - ex h quodlibet.
  - match l1 with | Nil | Cons y l2 end.
    + let proof k := Assert.Law.guarding.inversion (test.bytes.one x) (Utf8.OneByte x) c h.
      match k with | p e end.
      leibniz (symm e) in |- *.
      quod idem est.
    + match l2 with | Nil | Cons z l3 end.
      * let proof k :=
          Assert.Law.guarding.inversion (test.bytes.two x y) (Utf8.TwoBytes x y) c h.
        match k with | p e end.
        leibniz (symm e) in |- *.
        quod idem est.
      * match l3 with | Nil | Cons w l4 end.
        --
          let proof k
            := Assert.Law.guarding.inversion
              (test.bytes.three x y z) (Utf8.ThreeBytes x y z) c h.
          match k with | p e end.
          leibniz (symm e) in |- *.
          quod idem est.
        --
          match l4 with | Nil | Cons v l5 end.
          ++
            let proof k
              := Assert.Law.guarding.inversion
                (test.bytes.four x y z w) (Utf8.FourBytes x y z w) c h.
            match k with | p e end.
            leibniz (symm e) in |- *.
            quod idem est.
          ++ ex h quodlibet.
Qed.

(* Utf8.Law.conversion.bytes.injectivity *)
Theorem injectivity : \forall {c : Utf8} {d : Utf8},
  c \into \List[Byte] = d \into \List[Byte] -> c = d.
Proof.
  intros c d e.
  congru (\into Option Utf8), e |- f.
  leibniz
    -> (conversion1.bytes.section c),
    -> (conversion1.bytes.section d)
    in f.
  ipso (Option.Law.some.injectivity f).
Qed.

End bytes. (* Utf8.Law.conversion.bytes *)

End conversion1. (* Utf8.Law.conversion *)

Module interpretation. (* Utf8.Law.interpretation *)

Module literal. (* Utf8.Law.interpretation.literal *)

Module bytes. (* Utf8.Law.interpretation.literal.bytes *)

(* Every character prints as a literal that reads back. *)
(* Utf8.Law.interpretation.literal.bytes.section *)
Theorem section : \forall (c : Utf8),
  interpret.literal.bytes (represent.literal.bytes c) = Some c.
Proof.
  intros c.
  unfold interpret.literal.bytes, represent.literal.bytes in |- *.
  leibniz (Byte.Law.conversion.literal.byte.mapping.section (c \into \List[Byte])) in |- *.
  ipso (conversion1.bytes.section c).
Qed.

End bytes. (* Utf8.Law.interpretation.literal.bytes *)

End literal. (* Utf8.Law.interpretation.literal *)

End interpretation. (* Utf8.Law.interpretation *)

Module conversion2. (* Utf8.Law.conversion *)

Module ascii. (* Utf8.Law.conversion.ascii *)

(* Every [Ascii] character comes back from its [Utf8] form. *)
(* Utf8.Law.conversion.ascii.retraction *)
Theorem retraction : \forall (a : Ascii), a \into Utf8 \into Option Ascii = Some a.
Proof.
  intros a.
  match a with | introduction b end.
  match b with | introduction b7 b6 b5 b4 b3 b2 b1 b0 end.
  match b7 with | Zero | One end; quod idem est.
Qed.

(* The [Utf8] characters that read as [Ascii] are those an [Ascii] converts
 * into.
 *)
(* Utf8.Law.conversion.ascii.inversion *)
Theorem inversion
  : \forall (c : Utf8) (a : Ascii), c \into Option Ascii = Some a -> a \into Utf8 = c.
Proof.
  intros c a h.
  (* Both sides are [None] where the conversion of [c] into an [Ascii] answers
   * [None], so one chain of steps closes every case of the bits that
   * conversion and the proof in [c] read.
   *)
  lemma agreement
    : (\into Utf8) \map (c \into Option Ascii)
      = ((\left) c) \map (c \into Option Ascii).
  {
    match c with
    | OneByte x p | TwoBytes x y p | ThreeBytes x y z p | FourBytes x y z w p
    end.
    - match x with | introduction b7 b6 b5 b4 b3 b2 b1 b0 end.
      match b7 with | Zero | One end;
        try? [ex (Assert.Law.absurdity p) quodlibet];
        leibniz (Assert.Law.uniqueness _ p Assert.introduction) in |- *;
        quod idem est.
    - match x with | introduction b7 b6 b5 b4 b3 b2 b1 b0 end.
      match y with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
      match b7 with | Zero | One end;
        try? [ex (Assert.Law.absurdity p) quodlibet];
        match b6 with | Zero | One end;
        try? [ex (Assert.Law.absurdity p) quodlibet];
        match b5 with | Zero | One end;
        try? [ex (Assert.Law.absurdity p) quodlibet];
        match b4 with | Zero | One end;
        match b3 with | Zero | One end;
        match b2 with | Zero | One end;
        match b1 with | Zero | One end;
        match b0 with | Zero | One end;
        try? [ex (Assert.Law.absurdity p) quodlibet];
        match y7 with | Zero | One end;
        try? [ex (Assert.Law.absurdity p) quodlibet];
        match y6 with | Zero | One end;
        try? [ex (Assert.Law.absurdity p) quodlibet];
        leibniz (Assert.Law.uniqueness _ p Assert.introduction) in |- *;
        quod idem est.
    - quod idem est.
    - quod idem est.
  }
  leibniz h in agreement.
  unfold (_ \map _) in agreement.
  simpl agreement.
  ipso (Option.Law.some.injectivity agreement).
Qed.

Module classification. (* Utf8.Law.conversion.ascii.classification *)

(* The [Utf8] form of an [Ascii] character is upper case exactly when the
 * character is.
 *)
(* Utf8.Law.conversion.ascii.classification.upper *)
Theorem upper : \forall (a : Ascii), test.en.upper (a \into Utf8) = Ascii.test.en.upper a.
Proof.
  intros a.
  match a with | introduction b end.
  match b with | introduction b7 b6 b5 b4 b3 b2 b1 b0 end.
  match b7 with | Zero | One end;
    match b6 with | Zero | One end;
    match b5 with | Zero | One end;
    match b4 with | Zero | One end;
    match b3 with | Zero | One end;
    match b2 with | Zero | One end;
    match b1 with | Zero | One end;
    match b0 with | Zero | One end;
    quod idem est.
Qed.

(* The [Utf8] form of an [Ascii] character is lower case exactly when the
 * character is.
 *)
(* Utf8.Law.conversion.ascii.classification.lower *)
Theorem lower : \forall (a : Ascii), test.en.lower (a \into Utf8) = Ascii.test.en.lower a.
Proof.
  intros a.
  match a with | introduction b end.
  match b with | introduction b7 b6 b5 b4 b3 b2 b1 b0 end.
  match b7 with | Zero | One end;
    match b6 with | Zero | One end;
    match b5 with | Zero | One end;
    match b4 with | Zero | One end;
    match b3 with | Zero | One end;
    match b2 with | Zero | One end;
    match b1 with | Zero | One end;
    match b0 with | Zero | One end;
    quod idem est.
Qed.

End classification. (* Utf8.Law.conversion.ascii.classification *)

Module casing. (* Utf8.Law.conversion.ascii.casing *)

Module en. (* Utf8.Law.conversion.ascii.casing.en *)

(* Utf8.Law.conversion.ascii.casing.en.upper *)
Theorem upper
  : \forall (a : Ascii),
        case.en.upper (a \into Utf8) = (Ascii.case.en.upper a) \into Utf8.
Proof.
  intros a.
  unfold case.en.upper in |- *.
  leibniz (conversion2.ascii.retraction a) in |- *.
  quod idem est.
Qed.

(* Utf8.Law.conversion.ascii.casing.en.lower *)
Theorem lower
  : \forall (a : Ascii),
        case.en.lower (a \into Utf8) = (Ascii.case.en.lower a) \into Utf8.
Proof.
  intros a.
  unfold case.en.lower in |- *.
  leibniz (conversion2.ascii.retraction a) in |- *.
  quod idem est.
Qed.

End en. (* Utf8.Law.conversion.ascii.casing.en *)

End casing. (* Utf8.Law.conversion.ascii.casing *)

End ascii. (* Utf8.Law.conversion.ascii *)

Module u32. (* Utf8.Law.conversion.u32 *)

(* A character's code is written back as its own bytes: UTF-8 spells each
 * code one way. The bits a constructor's proof fixes are settled first and
 * the cases it refutes closed at once, so that only the free bits are split.
 *)
(* Utf8.Law.conversion.u32.encoding *)
Theorem encoding : \forall (c : Utf8), encode (c \into U32) = c \into \List[Byte].
Proof.
  intros c.
  match c with
  | OneByte x p | TwoBytes x y p | ThreeBytes x y z p | FourBytes x y z w p
  end.
  - match x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
    match x7 with | Zero | One end.
    2: ex (Assert.Law.absurdity p) quodlibet.
    quod idem est.
  - match x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
    match y with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
    match x7 with | Zero | One end.
    1: ex (Assert.Law.absurdity p) quodlibet.
    match x6 with | Zero | One end.
    1: ex (Assert.Law.absurdity p) quodlibet.
    match x5 with | Zero | One end.
    2: ex (Assert.Law.absurdity p) quodlibet.
    match x4 with | Zero | One end;
      match x3 with | Zero | One end;
      match x2 with | Zero | One end;
      match x1 with | Zero | One end;
      match y7 with | Zero | One end;
      match y6 with | Zero | One end;
      try? [ex (Assert.Law.absurdity p) quodlibet];
      leibniz (Assert.Law.uniqueness _ p Assert.introduction) in |- *;
      quod idem est.
  - match x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
    match y with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
    match z with | introduction z7 z6 z5 z4 z3 z2 z1 z0 end.
    match x7 with | Zero | One end.
    1: ex (Assert.Law.absurdity p) quodlibet.
    match x6 with | Zero | One end.
    1: ex (Assert.Law.absurdity p) quodlibet.
    match x5 with | Zero | One end.
    1: ex (Assert.Law.absurdity p) quodlibet.
    match x4 with | Zero | One end.
    2: ex (Assert.Law.absurdity p) quodlibet.
    match x3 with | Zero | One end;
      match x2 with | Zero | One end;
      match x1 with | Zero | One end;
      match x0 with | Zero | One end;
      match y7 with | Zero | One end;
      match y6 with | Zero | One end;
      match y5 with | Zero | One end;
      try? [ex (Assert.Law.absurdity p) quodlibet];
      match z7 with | Zero | One end;
      try? [ex (Assert.Law.absurdity p) quodlibet];
      match z6 with | Zero | One end;
      try? [ex (Assert.Law.absurdity p) quodlibet];
      leibniz (Assert.Law.uniqueness _ p Assert.introduction) in |- *;
      quod idem est.
  - match x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
    match y with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
    match z with | introduction z7 z6 z5 z4 z3 z2 z1 z0 end.
    match w with | introduction w7 w6 w5 w4 w3 w2 w1 w0 end.
    match x7 with | Zero | One end.
    1: ex (Assert.Law.absurdity p) quodlibet.
    match x6 with | Zero | One end.
    1: ex (Assert.Law.absurdity p) quodlibet.
    match x5 with | Zero | One end.
    1: ex (Assert.Law.absurdity p) quodlibet.
    match x4 with | Zero | One end.
    1: ex (Assert.Law.absurdity p) quodlibet.
    match x3 with | Zero | One end.
    2: ex (Assert.Law.absurdity p) quodlibet.
    match x2 with | Zero | One end;
      match x1 with | Zero | One end;
      match x0 with | Zero | One end;
      match y7 with | Zero | One end;
      match y6 with | Zero | One end;
      match y5 with | Zero | One end;
      match y4 with | Zero | One end;
      try? [ex (Assert.Law.absurdity p) quodlibet];
      match z7 with | Zero | One end;
      try? [ex (Assert.Law.absurdity p) quodlibet];
      match z6 with | Zero | One end;
      try? [ex (Assert.Law.absurdity p) quodlibet];
      match w7 with | Zero | One end;
      try? [ex (Assert.Law.absurdity p) quodlibet];
      match w6 with | Zero | One end;
      try? [ex (Assert.Law.absurdity p) quodlibet];
      leibniz (Assert.Law.uniqueness _ p Assert.introduction) in |- *;
      quod idem est.
Qed.

(* A code below 2^21 is read back from its bytes. The bits of [u] are split
 * from the most significant down, and each case [encode] has already decided
 * is closed at once: the code read back, or no byte written.
 *)
(* Utf8.Law.conversion.u32.decoding *)
Theorem decoding : \forall (u : U32), \neg (encode u = []) -> decode (encode u) = u.
Proof.
  intros u n.
  lemma all
    : match encode u with
      | [] => u
      | _ :: _ => decode (encode u)
      end = u.
  {
    match u with | introduction w end.
    match w with | introduction b3 b2 b1 b0 end.
    match b3 with | introduction x31 x30 x29 x28 x27 x26 x25 x24 end.
    match b2 with | introduction x23 x22 x21 x20 x19 x18 x17 x16 end.
    match b1 with | introduction x15 x14 x13 x12 x11 x10 x9 x8 end.
    match b0 with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
    match x31 with | Zero | One end.
    2: quod idem est.
    match x30 with | Zero | One end.
    2: quod idem est.
    match x29 with | Zero | One end.
    2: quod idem est.
    match x28 with | Zero | One end.
    2: quod idem est.
    match x27 with | Zero | One end.
    2: quod idem est.
    match x26 with | Zero | One end.
    2: quod idem est.
    match x25 with | Zero | One end.
    2: quod idem est.
    match x24 with | Zero | One end.
    2: quod idem est.
    match x23 with | Zero | One end.
    2: quod idem est.
    match x22 with | Zero | One end.
    2: quod idem est.
    match x21 with | Zero | One end.
    2: quod idem est.
    match x20 with | Zero | One end.
    2: quod idem est.
    match x19 with | Zero | One end.
    2: quod idem est.
    match x18 with | Zero | One end.
    2: quod idem est.
    match x17 with | Zero | One end.
    2: quod idem est.
    match x16 with | Zero | One end.
    2: quod idem est.
    match x15 with | Zero | One end.
    2: quod idem est.
    match x14 with | Zero | One end.
    2: quod idem est.
    match x13 with | Zero | One end.
    2: quod idem est.
    match x12 with | Zero | One end.
    2: quod idem est.
    match x11 with | Zero | One end.
    2: quod idem est.
    match x10 with | Zero | One end.
    2: quod idem est.
    match x9 with | Zero | One end.
    2: quod idem est.
    match x8 with | Zero | One end.
    2: quod idem est.
    match x7 with | Zero | One end;
      quod idem est.
  }
  match (encode u) with | | v l end.
  - ex (n (refl [])) quodlibet.
  - simpl all.
    ipso all.
Qed.

(* Every character comes back from its code. *)
(* Utf8.Law.conversion.u32.section *)
Theorem section : \forall (c : Utf8), c \into U32 \into Option Utf8 = Some c.
Proof.
  intros c.
  euclid c \into U32 \into Option Utf8
    = (encode (c \into U32)) \into Option Utf8   per definitionem
    = c \into \List[Byte] \into Option Utf8    per conversion2.u32.encoding c
    = Some c                                     per conversion1.bytes.section c.
Qed.

(* The character a code reads as has that code. *)
(* Utf8.Law.conversion.u32.inversion *)
Theorem inversion
  : \forall (u : U32) (c : Utf8), u \into Option Utf8 = Some c -> c \into U32 = u.
Proof.
  intros u c h.
  let proof b := conversion1.bytes.inversion (encode u) c h.
  lemma n : \neg (encode u = []).
  {
    intro e.
    euclid u \into Option Utf8
      = (encode u) \into Option Utf8                 per definitionem
      = ([] : \List[Byte]) \into Option Utf8          per e
      = None                                          per definitionem
      |- k.
    leibniz h in k.
    ex k quodlibet.
  }
  euclid c \into U32
    = decode (c \into \List[Byte])   per definitionem
    = decode (encode u)              per b
    = u                              per conversion2.u32.decoding u n.
Qed.

(* Utf8.Law.conversion.u32.injectivity *)
Theorem injectivity : \forall {c : Utf8} {d : Utf8},
  c \into U32 = d \into U32 -> c = d.
Proof.
  intros c d e.
  congru (\into Option Utf8), e |- f.
  leibniz
    -> (conversion2.u32.section c),
    -> (conversion2.u32.section d)
    in f.
  ipso (Option.Law.some.injectivity f).
Qed.

End u32. (* Utf8.Law.conversion.u32 *)

End conversion2. (* Utf8.Law.conversion *)

Module conversion := conversion1 <+ conversion2. (* Utf8.Law.conversion *)

Module equality. (* Utf8.Law.equality *)

(* Utf8.Law.equality.reflection *)
Theorem reflection : \forall (x : Utf8) (y : Utf8), equal_to x y = true \Biconditional x = y.
Proof.
  intros x y.
  unfold equal_to in |- *.
  let proof r := Setoid.Decidable.reflection (x \into U32) (y \into U32).
  divide et impera.
  - intro c.
    ipso (conversion.u32.injectivity (modus aequans r, c)).
  - intro e.
    ipso (modus aequans r, (congru (\into U32), e)).
Qed.

End equality. (* Utf8.Law.equality *)

Module order. (* Utf8.Law.order *)

Module strict. (* Utf8.Law.order.strict *)

(* Utf8.Law.order.strict.transitivity *)
Theorem transitivity
  : \forall {x : Utf8} {y : Utf8} {z : Utf8}, x < y -> y < z -> x < z.
Proof.
  intros x y z h1 h2.
  unfold Precedes in h1, h2 |- *.
  ipso (U32.Law.order.strict.transitivity h1 h2).
Qed.


(* Utf8.Law.order.strict.irreflexivity *)
Theorem irreflexivity : \forall (x : Utf8), \neg (x < x).
Proof.
  intro x.
  unfold Precedes in |- *.
  ipso (U32.Law.order.strict.irreflexivity (x \into U32)).
Qed.

(* Utf8.Law.order.strict.trichotomy *)
Theorem trichotomy : \forall (x : Utf8) (y : Utf8), x < y \Disjunction x = y \Disjunction y < x.
Proof.
  intros x y.
  let proof t := U32.Law.order.strict.trichotomy (x \into U32) (y \into U32).
  match t : Disjunction with | introduction_left less | introduction_right rest end.
  - disj less, _.
  - match rest : Disjunction with | introduction_left equal | introduction_right greater end.
    + ipso (_ \disj ((conversion.u32.injectivity equal) \disj _)).
    + ipso (_ \disj (_ \disj greater)).
Qed.

(* Utf8.Law.order.strict.reflection *)
Theorem reflection : \forall (x : Utf8) (y : Utf8), precedes x y = true \Biconditional x < y.
Proof.
  intros x y.
  unfold precedes, Precedes in |- *.
  ipso (Ordered.reflection (x \into U32) (y \into U32)).
Qed.

End strict. (* Utf8.Law.order.strict *)

End order. (* Utf8.Law.order *)

End Law1. (* Utf8.Law *)
Import Law1.

#[export]
Instance Utf8_comparable
  : Comparable Utf8 :=
  {| Setoid.Decidable.equal_to   := equal_to
   ; Setoid.Decidable.reflection := equality.reflection |}.

#[export]
Instance Utf8_hash
  : Hash Utf8 :=
  {| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

#[export]
Instance Utf8_ordered
  : Ordered (<) :=
  {| Ordered.precedes      := precedes
   ; Ordered.reflection    := order.strict.reflection
   ; Ordered.irreflexivity := order.strict.irreflexivity
   ; Ordered.transitivity  := @order.strict.transitivity
   ; Ordered.trichotomy    := order.strict.trichotomy |}.

Module Law2. (* Utf8.Law *)

Module classification. (* Utf8.Law.classification *)

Module range. (* Utf8.Law.classification.range *)

(* The two comparisons a class makes, read as the two orders they decide. *)
(* Utf8.Law.classification.range.specification *)
Lemma specification
  : \forall (low : Utf8) (high : Utf8) (c : Utf8),
      (low \precedes_or_equal_to c) \and (c \precedes_or_equal_to high) = true
      \Biconditional low <= c \Conjunction c <= high.
Proof.
  intros low high c.
  let proof h := Ordered.Law.order.reflection (R := Precedes) c high.
  unfold (\and) in |- *.
  match (low \precedes_or_equal_to c) with | | end |- el.
  - let proof l := Ordered.Law.order.reflection (R := Precedes) low c.
    divide et impera.
    + intro e.
      divide et impera.
      * ipso (modus aequans l, el).
      * ipso (modus aequans h, e).
    + intro p.
      match p with | _ q end.
      ipso (modus aequans h, q).
  - let proof l := Ordered.Law.order.reflection (R := Precedes) low c.
    divide et impera.
    + quod est absurdum.
    + intro p.
      match p with | q _ end.
      let proof t := modus aequans l, q.
      leibniz el in t.
      ex t quodlibet.
Qed.

End range. (* Utf8.Law.classification.range *)

Module digit. (* Utf8.Law.classification.digit *)

(* Utf8.Law.classification.digit.specification *)
Theorem specification
  : \forall (c : Utf8),
      test.digit c = true
        \Biconditional Utf8.OneByte 0x30%byte Assert.introduction <= c
          \Conjunction c <= Utf8.OneByte 0x39%byte Assert.introduction.
Proof.
  intros c.
  unfold test.digit in |- *.
  ipso
    (classification.range.specification
      (Utf8.OneByte 0x30%byte Assert.introduction) (Utf8.OneByte 0x39%byte Assert.introduction) c).
Qed.

End digit. (* Utf8.Law.classification.digit *)

Module upper. (* Utf8.Law.classification.upper *)

(* Utf8.Law.classification.upper.specification *)
Theorem specification
  : \forall (c : Utf8),
      test.en.upper c = true
        \Biconditional Utf8.OneByte 0x41%byte Assert.introduction <= c
          \Conjunction c <= Utf8.OneByte 0x5a%byte Assert.introduction.
Proof.
  intros c.
  unfold test.en.upper in |- *.
  ipso
    (classification.range.specification
      (Utf8.OneByte 0x41%byte Assert.introduction) (Utf8.OneByte 0x5a%byte Assert.introduction) c).
Qed.

End upper. (* Utf8.Law.classification.upper *)

Module lower. (* Utf8.Law.classification.lower *)

(* Utf8.Law.classification.lower.specification *)
Theorem specification
  : \forall (c : Utf8),
      test.en.lower c = true
        \Biconditional Utf8.OneByte 0x61%byte Assert.introduction <= c
          \Conjunction c <= Utf8.OneByte 0x7a%byte Assert.introduction.
Proof.
  intros c.
  unfold test.en.lower in |- *.
  ipso
    (classification.range.specification
      (Utf8.OneByte 0x61%byte Assert.introduction) (Utf8.OneByte 0x7a%byte Assert.introduction) c).
Qed.

End lower. (* Utf8.Law.classification.lower *)

Module letter. (* Utf8.Law.classification.letter *)

(* Utf8.Law.classification.letter.specification *)
Theorem specification
  : \forall (c : Utf8),
        test.en.letter c = true
          \Biconditional test.en.upper c = true \Disjunction test.en.lower c = true.
Proof.
  intros c.
  unfold test.en.letter in |- *.
  unfold (\or) in |- *.
  match (test.en.upper c) with | | end.
  - divide et impera.
    + intro e.
      ipso (e \disj _).
    + intro d.
      quod idem est.
  - divide et impera.
    + intro e.
      ipso (_ \disj e).
    + intro d.
      match d with | e | e end.
      * ex e quodlibet.
      * ipso e.
Qed.

End letter. (* Utf8.Law.classification.letter *)

Module whitespace. (* Utf8.Law.classification.whitespace *)

(* Utf8.Law.classification.whitespace.specification *)
Theorem specification
  : \forall (c : Utf8),
      test.whitespace c = true
      \Biconditional c = Utf8.OneByte 0x20%byte Assert.introduction
        \Disjunction (Utf8.OneByte 0x09%byte Assert.introduction <= c
                      \Conjunction c <= Utf8.OneByte 0x0d%byte Assert.introduction).
Proof.
  intros c.
  let proof r
    := classification.range.specification
      (Utf8.OneByte 0x09%byte Assert.introduction) (Utf8.OneByte 0x0d%byte Assert.introduction) c.
  unfold test.whitespace in |- *.
  unfold (\or) in |- *.
  match (equal_to c (Utf8.OneByte 0x20%byte Assert.introduction)) with | | end |- e.
  - let proof s
      := equality.reflection c (Utf8.OneByte 0x20%byte Assert.introduction).
    divide et impera.
    + intro t.
      ipso ((modus aequans s, e) \disj _).
    + intro d.
      quod idem est.
  - let proof s
      := equality.reflection c (Utf8.OneByte 0x20%byte Assert.introduction).
    divide et impera.
    + intro t.
      ipso (_ \disj (modus aequans r, t)).
    + intro d.
      match d with | q | q end.
      * let proof t := modus aequans s, q.
        leibniz e in t.
        ex t quodlibet.
      * ipso (modus aequans r, q).
Qed.

End whitespace. (* Utf8.Law.classification.whitespace *)

(* No character is both upper and lower case: one that were would lie
 * between [a] and [Z], and [Z] comes before [a].
 *)
(* Utf8.Law.classification.exclusion *)
Theorem exclusion : \forall (c : Utf8), (test.en.upper c) \and (test.en.lower c) = false.
Proof.
  intros c.
  match (test.en.upper c) with | | end |- u.
  - match (test.en.lower c) with | | end |- l.
    + let proof s := modus aequans (classification.upper.specification c), u.
      let proof t := modus aequans (classification.lower.specification c), l.
      match s with | _ high end.
      match t with | low _ end.
      let proof b
        := Closure.Reflexive.Law.transitivity
          (R := Precedes)
          (Utf8.OneByte 0x61%byte Assert.introduction) c (Utf8.OneByte 0x5a%byte Assert.introduction) low high.
      let proof r
        := Ordered.Law.order.reflection
          (R := Precedes)
          (Utf8.OneByte 0x61%byte Assert.introduction) (Utf8.OneByte 0x5a%byte Assert.introduction).
      let proof f := modus aequans r, b.
      ex f quodlibet.
    + quod idem est.
  - quod idem est.
Qed.

End classification. (* Utf8.Law.classification *)

Module casing. (* Utf8.Law.casing *)

Module en. (* Utf8.Law.casing.en *)

Module upper. (* Utf8.Law.casing.en.upper *)

(* Utf8.Law.casing.en.upper.invariance *)
Theorem invariance : \forall (c : Utf8), test.en.lower c = false -> case.en.upper c = c.
Proof.
  intros c h.
  match (c \into Option Ascii) with | | a end |- e.
  - unfold case.en.upper in |- *.
    leibniz e in |- *.
    quod idem est.
  - let proof i := conversion.ascii.inversion c a e.
    leibniz (symm i) in h |- *.
    leibniz (conversion.ascii.classification.lower a) in h.
    leibniz
      -> (conversion.ascii.casing.en.upper a),
      -> (Ascii.Law.casing.en.upper.invariance a h)
      in |- *.
    quod idem est.
Qed.

(* Utf8.Law.casing.en.upper.idempotence *)
Theorem idempotence : \forall (c : Utf8), case.en.upper (case.en.upper c) = case.en.upper c.
Proof.
  intros c.
  match (c \into Option Ascii) with | | a end |- e.
  - lemma u : case.en.upper c = c.
    {
      unfold case.en.upper in |- *.
      leibniz e in |- *.
      quod idem est.
    }
    leibniz
      -> u,
      -> u
      in |- *.
    quod idem est.
  - let proof i := conversion.ascii.inversion c a e.
    leibniz (symm i) in |- *.
    euclid case.en.upper (case.en.upper (a \into Utf8))
      = case.en.upper ((Ascii.case.en.upper a) \into Utf8)
          per conversion.ascii.casing.en.upper a
      = (Ascii.case.en.upper (Ascii.case.en.upper a)) \into Utf8
          per conversion.ascii.casing.en.upper (Ascii.case.en.upper a)
      = (Ascii.case.en.upper a) \into Utf8           per Ascii.Law.casing.en.upper.idempotence a
      = case.en.upper (a \into Utf8)         per conversion.ascii.casing.en.upper a.
Qed.

(* Turning a character lower case first changes nothing [case.en.upper] makes of
 * it.
 *)
(* Utf8.Law.casing.en.upper.absorption *)
Theorem absorption : \forall (c : Utf8), case.en.upper (case.en.lower c) = case.en.upper c.
Proof.
  intros c.
  match (c \into Option Ascii) with | | a end |- e.
  - lemma l : case.en.lower c = c.
    {
      unfold case.en.lower in |- *.
      leibniz e in |- *.
      quod idem est.
    }
    leibniz l in |- *.
    quod idem est.
  - let proof i := conversion.ascii.inversion c a e.
    leibniz (symm i) in |- *.
    euclid case.en.upper (case.en.lower (a \into Utf8))
      = case.en.upper ((Ascii.case.en.lower a) \into Utf8)
          per conversion.ascii.casing.en.lower a
      = (Ascii.case.en.upper (Ascii.case.en.lower a)) \into Utf8
          per conversion.ascii.casing.en.upper (Ascii.case.en.lower a)
      = (Ascii.case.en.upper a) \into Utf8           per Ascii.Law.casing.en.upper.absorption a
      = case.en.upper (a \into Utf8)         per conversion.ascii.casing.en.upper a.
Qed.

Module inversion. (* Utf8.Law.casing.en.upper.inversion *)

(* Utf8.Law.casing.en.upper.inversion.lower *)
Theorem lower : \forall (c : Utf8), test.en.upper c = true -> case.en.upper (case.en.lower c) = c.
Proof.
  intros c h.
  let proof x := classification.exclusion c.
  leibniz h in x.
  match (Bool.Law.and.identity (test.en.lower c)) with | l _ end.
  leibniz l in x.
  leibniz (casing.en.upper.absorption c) in |- *.
  ipso (casing.en.upper.invariance c x).
Qed.

End inversion. (* Utf8.Law.casing.en.upper.inversion *)

End upper. (* Utf8.Law.casing.en.upper *)

Module lower. (* Utf8.Law.casing.en.lower *)

(* Utf8.Law.casing.en.lower.invariance *)
Theorem invariance : \forall (c : Utf8), test.en.upper c = false -> case.en.lower c = c.
Proof.
  intros c h.
  match (c \into Option Ascii) with | | a end |- e.
  - unfold case.en.lower in |- *.
    leibniz e in |- *.
    quod idem est.
  - let proof i := conversion.ascii.inversion c a e.
    leibniz (symm i) in h |- *.
    leibniz (conversion.ascii.classification.upper a) in h.
    leibniz
      -> (conversion.ascii.casing.en.lower a),
      -> (Ascii.Law.casing.en.lower.invariance a h)
      in |- *.
    quod idem est.
Qed.

(* Utf8.Law.casing.en.lower.idempotence *)
Theorem idempotence : \forall (c : Utf8), case.en.lower (case.en.lower c) = case.en.lower c.
Proof.
  intros c.
  match (c \into Option Ascii) with | | a end |- e.
  - lemma l : case.en.lower c = c.
    {
      unfold case.en.lower in |- *.
      leibniz e in |- *.
      quod idem est.
    }
    leibniz
      -> l,
      -> l
      in |- *.
    quod idem est.
  - let proof i := conversion.ascii.inversion c a e.
    leibniz (symm i) in |- *.
    euclid case.en.lower (case.en.lower (a \into Utf8))
      = case.en.lower ((Ascii.case.en.lower a) \into Utf8)
          per conversion.ascii.casing.en.lower a
      = (Ascii.case.en.lower (Ascii.case.en.lower a)) \into Utf8
          per conversion.ascii.casing.en.lower (Ascii.case.en.lower a)
      = (Ascii.case.en.lower a) \into Utf8           per Ascii.Law.casing.en.lower.idempotence a
      = case.en.lower (a \into Utf8)         per conversion.ascii.casing.en.lower a.
Qed.

(* Turning a character upper case first changes nothing [case.en.lower] makes of
 * it.
 *)
(* Utf8.Law.casing.en.lower.absorption *)
Theorem absorption : \forall (c : Utf8), case.en.lower (case.en.upper c) = case.en.lower c.
Proof.
  intros c.
  match (c \into Option Ascii) with | | a end |- e.
  - lemma u : case.en.upper c = c.
    {
      unfold case.en.upper in |- *.
      leibniz e in |- *.
      quod idem est.
    }
    leibniz u in |- *.
    quod idem est.
  - let proof i := conversion.ascii.inversion c a e.
    leibniz (symm i) in |- *.
    euclid case.en.lower (case.en.upper (a \into Utf8))
      = case.en.lower ((Ascii.case.en.upper a) \into Utf8)
          per conversion.ascii.casing.en.upper a
      = (Ascii.case.en.lower (Ascii.case.en.upper a)) \into Utf8
          per conversion.ascii.casing.en.lower (Ascii.case.en.upper a)
      = (Ascii.case.en.lower a) \into Utf8           per Ascii.Law.casing.en.lower.absorption a
      = case.en.lower (a \into Utf8)         per conversion.ascii.casing.en.lower a.
Qed.

Module inversion. (* Utf8.Law.casing.en.lower.inversion *)

(* Utf8.Law.casing.en.lower.inversion.upper *)
Theorem upper : \forall (c : Utf8), test.en.lower c = true -> case.en.lower (case.en.upper c) = c.
Proof.
  intros c h.
  let proof x := classification.exclusion c.
  leibniz h in x.
  match (Bool.Law.and.identity (test.en.upper c)) with | _ r end.
  leibniz r in x.
  leibniz (casing.en.lower.absorption c) in |- *.
  ipso (casing.en.lower.invariance c x).
Qed.

End inversion. (* Utf8.Law.casing.en.lower.inversion *)

End lower. (* Utf8.Law.casing.en.lower *)

End en. (* Utf8.Law.casing.en *)

End casing. (* Utf8.Law.casing *)

End Law2. (* Utf8.Law *)
Import Law2.

Module Law := Law1 <+ Law2. (* Utf8.Law *)

#[local]
Close Scope principia_utf8_scope.

(* [Utf8.String.interpret.dec] below writes its digits as character literals. *)
#[global]
String Notation T interpret.literal.bytes represent.literal.bytes
  : principia_utf8_scope.

Module String. (* Utf8.String *)

(* A string of [Utf8] characters, the first character first. *)
(* Utf8.String.T *)
Inductive T : \Universe :=
  | introduction : \List[Utf8] -> T.

#[export]
Abbreviation String := T.

#[local]
Open Scope principia_list_scope.

Module list. (* Utf8.String.list *)

Module from. (* Utf8.String.list.from *)

(* Reads bytes as characters, one at a time, each from the fewest bytes
 * the conversion of bytes into a [Utf8] reads one from:
 *
 *   Some cs   every character reads
 *   None      otherwise
 *
 * No character's bytes begin another's, so the fewest are the only ones.
 *)
(* Utf8.String.list.from.bytes *)
(* [\List[Byte] -> Option (\List[Utf8])] *)
Definition bytes := \fun (l : \List[Byte]) .
  (fix go (m : \List[Byte]) (r : \List[Utf8]) : Option (\List[Utf8]) :=
    match m with
    | [] => Some (List.reverse r)
    | x :: l1 =>
        match ((x :: []) \into Option Utf8) with
        | Some c => go l1 (c :: r)
        | None =>
            match l1 with
            | [] => None
            | y :: l2 =>
                match ((x :: y :: []) \into Option Utf8) with
                | Some c => go l2 (c :: r)
                | None =>
                    match l2 with
                    | [] => None
                    | z :: l3 =>
                        match ((x :: y :: z :: []) \into Option Utf8) with
                        | Some c => go l3 (c :: r)
                        | None =>
                            match l3 with
                            | [] => None
                            | w :: l4 =>
                                match ((x :: y :: z :: w :: []) \into Option Utf8) with
                                | Some c => go l4 (c :: r)
                                | None => None
                                end
                            end
                        end
                    end
                end
            end
        end
    end)
    l [].

End from. (* Utf8.String.list.from *)

Module into. (* Utf8.String.list.into *)

(* Every character by its conversion into an [Ascii]: [Some] of them all, or
 * [None] when one is past U+00FF.
 *)
(* Utf8.String.list.into.ascii *)
(* [\List[Utf8] -> Option (\List[Ascii])] *)
Definition ascii := \fun (l : \List[Utf8]) .
  (fix go (m : \List[Utf8]) (r : \List[Ascii]) : Option (\List[Ascii]) :=
    match m with
    | [] => Some (List.reverse r)
    | c :: rest =>
        match (c \into Option Ascii) with
        | Some a => go rest (a :: r)
        | None => None
        end
    end)
    l [].

End into. (* Utf8.String.list.into *)

End list. (* Utf8.String.list *)

(* The characters of a string, the first character first. *)
#[export]
Instance Utf8_String_into_list
  : String \Into \List[Utf8] :=
  {| Into.into :=
      \fun (s : String) .
        match s with
        | Utf8.String.introduction l => l
        end |}.

(* The string of a list of characters. *)
#[export]
Instance List_into_utf8_string
  : \List[Utf8] \Into String :=
  {| Into.into :=
      \fun (l : \List[Utf8]) .
        Utf8.String.introduction l |}.

(* The UTF-8 bytes of a string, each character's bytes in turn. *)
#[export]
Instance Utf8_String_into_list_byte
  : String \Into \List[Byte] :=
  {| Into.into :=
      \fun (s : String) .
        List.fold.right
          (\fun (c : Utf8) (bytes : \List[Byte]) . (c \into \List[Byte]) ++ bytes)
          []
          (s \into \List[Utf8]) |}.

(* [Some] of the string the bytes spell, or [None] when they are not UTF-8. *)
#[export]
Instance List_Byte_into_option_utf8_string
  : \List[Byte] \Into Option String :=
  {| Into.into := (\map) Utf8.String.introduction \compose list.from.bytes |}.

(* Every character of an [Ascii.String], read as Latin-1. *)
#[export]
Instance Ascii_String_into_utf8_string
  : Ascii.String \Into String :=
  {| Into.into :=
      \fun (s : Ascii.String) .
        Utf8.String.introduction ((\into Utf8) \map (s \into \List[Ascii])) |}.

(* [Some] of the same characters as an [Ascii.String] when each is U+0000 to
 * U+00FF, [None] otherwise.
 *)
#[export]
Instance Utf8_String_into_option_ascii_string
  : String \Into Option Ascii.String :=
  {| Into.into :=
      \fun (s : String) .
        Ascii.String.introduction \map (list.into.ascii (s \into \List[Utf8])) |}.

Module represent. (* Utf8.String.represent *)

Module literal. (* Utf8.String.represent.literal *)

(* The UTF-8 bytes of [s], which are its own bytes. *)
(* Utf8.String.represent.literal.bytes *)
(* [String -> \List[Literal.Byte]] *)
Definition bytes := \fun (s : String) .
  (\into Literal.Byte) \map (s \into \List[Byte]).

End literal. (* Utf8.String.represent.literal *)

(* The digits the characters of [s] spell, a character that is no digit passed
 * over.
 *)
(* Utf8.String.represent.dec *)
(* [String -> Literal.DEC.Unsigned] *)
#[local]
Definition dec := \fun (s : String) .
  List.fold.right
    (\fun (c : Utf8) (rest : Literal.DEC.Unsigned) .
      match Utf8.represent.dec c with
      | Some digit => digit rest
      | None       => rest
      end)
    Literal.DEC.Unsigned.End
    (s \into \List[Utf8]).

End represent. (* Utf8.String.represent *)

Module interpret. (* Utf8.String.interpret *)

Module literal. (* Utf8.String.interpret.literal *)

(* Reads the UTF-8 bytes of a string literal, by the conversion of bytes into a
 * string.
 *)
(* Utf8.String.interpret.literal.bytes *)
(* [\List[Literal.Byte] -> Option String] *)
Definition bytes := \fun (l : \List[Literal.Byte]) .
  ((\into Byte) \map l) \into Option String.

End literal. (* Utf8.String.interpret.literal *)

(* The digits as the characters [0] to [9], the most significant first. *)
(* Utf8.String.interpret.dec *)
(* [Literal.DEC.Unsigned -> String] *)
Definition dec := \fun (d : Literal.DEC.Unsigned) .
  Utf8.String.introduction
    ((fix go (d : Literal.DEC.Unsigned) (r : \List[Utf8]) : \List[Utf8] :=
        match d with
        | Literal.DEC.Unsigned.End      => List.reverse r
        | Literal.DEC.Unsigned.Zero d'  => go d' ("0"%utf8c :: r)
        | Literal.DEC.Unsigned.One d'   => go d' ("1"%utf8c :: r)
        | Literal.DEC.Unsigned.Two d'   => go d' ("2"%utf8c :: r)
        | Literal.DEC.Unsigned.Three d' => go d' ("3"%utf8c :: r)
        | Literal.DEC.Unsigned.Four d'  => go d' ("4"%utf8c :: r)
        | Literal.DEC.Unsigned.Five d'  => go d' ("5"%utf8c :: r)
        | Literal.DEC.Unsigned.Six d'   => go d' ("6"%utf8c :: r)
        | Literal.DEC.Unsigned.Seven d' => go d' ("7"%utf8c :: r)
        | Literal.DEC.Unsigned.Eight d' => go d' ("8"%utf8c :: r)
        | Literal.DEC.Unsigned.Nine d'  => go d' ("9"%utf8c :: r)
        end) d []).

End interpret. (* Utf8.String.interpret *)

(* Utf8.String.empty *)
(* [String] *)
Definition empty := Utf8.String.introduction [].

(* Utf8.String.concat *)
(* [String -> String -> String] *)
Definition concat := \fun (s : String) (t : String) .
  Utf8.String.introduction ((s \into \List[Utf8]) ++ (t \into \List[Utf8])).

#[global]
Notation "s ++ t" := (concat s t) (only parsing)
  : principia_utf8_string_scope.
#[global]
Notation "( ++ )" := concat (only parsing)
  : principia_utf8_string_scope.

(* The number of characters, which is not the number of bytes. *)
(* Utf8.String.length *)
(* [String -> \Nat0.Fast] *)
Definition length := \fun (s : String) . \cardinality (s \into \List[Utf8]).

#[export]
Instance Utf8_String_sized
  : Sized String :=
  {| Sized.cardinality := length |}.

(* [c] is a character of [s]. *)
#[export]
Instance Utf8_String_membership
  : Membership String Utf8 :=
  {| Membership.BelongsTo :=
      \fun (c : Utf8) (s : String) . c \in (s \into \List[Utf8]) |}.

(* Whether [c] is a character of [s]. *)
(* Utf8.String.belongs_to *)
(* [Utf8 -> String -> \Bool] *)
Definition belongs_to := \fun (c : Utf8) (s : String) . List.belongs_to c (s \into \List[Utf8]).

Module case. (* Utf8.String.case *)

Module en. (* Utf8.String.case.en *)

(* Every character of [s] by [Utf8.case.en.upper]. *)
(* Utf8.String.case.en.upper *)
(* [String -> String] *)
Definition upper := \fun (s : String) .
  Utf8.String.introduction (Utf8.case.en.upper \map (s \into \List[Utf8])).

(* Every character of [s] by [Utf8.case.en.lower]. *)
(* Utf8.String.case.en.lower *)
(* [String -> String] *)
Definition lower := \fun (s : String) .
  Utf8.String.introduction (Utf8.case.en.lower \map (s \into \List[Utf8])).

End en. (* Utf8.String.case.en *)

End case. (* Utf8.String.case *)

(* The character at position [i], counting characters from 0, and [None] from
 * [length s] on.
 *)
(* Utf8.String.get *)
(* [String -> \Nat0.Fast -> Option Utf8] *)
Definition get := \fun (s : String) (i : \Nat0.Fast) . List.get i (s \into \List[Utf8]).

(* The [len] characters of [s] from position [start], both counted in
 * characters, fewer where [s] ends sooner.
 *)
(* Utf8.String.substring *)
(* [String -> \Nat0.Fast -> \Nat0.Fast -> String] *)
Definition substring := \fun (s : String) (start : \Nat0.Fast) (len : \Nat0.Fast) .
  Utf8.String.introduction (List.take len (List.drop start (s \into \List[Utf8]))).

(* Strings are ordered lexicographically by their characters' codes, a
 * proper prefix first.
 *)
(* Utf8.String.equal_to *)
(* [String -> String -> \Bool] *)
Definition equal_to := \fun (s : String) (t : String) .
  ((s \into \List[Utf8]) == (t \into \List[Utf8])).

Module hash. (* Utf8.String.hash *)

(* [s] read into a hasher as the list of its characters, each by
 * [Utf8.hash.absorb].
 *)
(* Utf8.String.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> String -> S -> S] *)
Definition absorb :=
  \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} .
    (List.hash.absorb Utf8.hash.absorb \compose (\into \List[Utf8]) : String -> S -> S).

End hash. (* Utf8.String.hash *)

(* Utf8.String.precedes *)
(* [String -> String -> \Bool] *)
Definition precedes := \fun (s : String) (t : String) .
  ((s \into \List[Utf8]) \precedes (t \into \List[Utf8])).

(* Utf8.String.Precedes *)
(* [String -> String -> \Prop] *)
Definition Precedes := \fun (s : String) (t : String) .
  List.Proposition.Precedes Utf8.Precedes (s \into \List[Utf8]) (t \into \List[Utf8]).

#[global]
Notation "s < t" := (Precedes s t) (only parsing)
  : principia_utf8_string_scope.

(* Utf8.String.PrecedesOrEqualTo *)
(* [String -> String -> \Prop] *)
Definition PrecedesOrEqualTo := Closure.Reflexive Precedes.

#[global]
Notation "s <= t" := (PrecedesOrEqualTo s t) (only parsing)
  : principia_utf8_string_scope.

#[global]
Notation "s > t" := (Precedes t s) (only parsing)
  : principia_utf8_string_scope.
#[global]
Notation "s >= t" := (PrecedesOrEqualTo t s) (only parsing)
  : principia_utf8_string_scope.

#[global]
Notation "'(<)'" := Precedes (only parsing)
  : principia_utf8_string_scope.
#[global]
Notation "'(>)'" := (\swap Precedes) (only parsing)
  : principia_utf8_string_scope.
#[global]
Notation "'(<=)'" := PrecedesOrEqualTo (only parsing)
  : principia_utf8_string_scope.
#[global]
Notation "'(>=)'" := (\swap PrecedesOrEqualTo) (only parsing)
  : principia_utf8_string_scope.

(* A string walks as the list of its characters, the first character first. *)
#[export]
Instance Utf8_String_iterable
  : Iterable String Utf8 :=
  {| Iterable.State := \List[Utf8]
   ; Iterable.seed := \fun (s : String) . s \into \List[Utf8]
   ; Iterable.iterator :=
      {| Iterator.curr := \fun (l : \List[Utf8]) . List.head l
       ; Iterator.next := \fun (l : \List[Utf8]) . List.pop l
       ; Iterator.wf   := List.wf |} |}.

Module Law. (* Utf8.String.Law *)

Module conversion1. (* Utf8.String.Law.conversion *)

Module list. (* Utf8.String.Law.conversion.list *)

(* The characters of a string are the list it is made of. *)
(* Utf8.String.Law.conversion.list.computation *)
Theorem computation
  : \forall (l : \List[Utf8]), (Utf8.String.introduction l) \into \List[Utf8] = l.
Proof.
  intros l.
  quod idem est.
Qed.

(* Each law is named by what the conversion of a string into a list is:
 * [retraction] when it undoes the conversion of a list into a string,
 * [section] when that conversion undoes it.
 *)
(* Utf8.String.Law.conversion.list.retraction *)
Theorem retraction : \forall (l : \List[Utf8]), l \into String \into \List[Utf8] = l.
Proof.
  intros l.
  quod idem est.
Qed.

(* Utf8.String.Law.conversion.list.section *)
Theorem section : \forall (s : String), s \into \List[Utf8] \into String = s.
Proof.
  intros s.
  match s with | introduction l end.
  quod idem est.
Qed.

End list. (* Utf8.String.Law.conversion.list *)

Module bytes. (* Utf8.String.Law.conversion.bytes *)

(* The loop of [list.from.bytes] puts its accumulator, reversed, in front of what
 * [list.from.bytes] reads; stated at [l] and at one, two and three bytes before [l], since a
 * character takes one byte to four.
 *)
#[local]
Lemma loop
  : \forall (l : \List[Byte]),
      (\forall (r : \List[Utf8]),
        (fix go (m : \List[Byte]) (r : \List[Utf8]) : Option (\List[Utf8]) :=
          match m with
          | [] => Some (List.reverse r)
          | x :: l1 =>
              match ((x :: []) \into Option Utf8) with
              | Some c => go l1 (c :: r)
              | None =>
                  match l1 with
                  | [] => None
                  | y :: l2 =>
                      match ((x :: y :: []) \into Option Utf8) with
                      | Some c => go l2 (c :: r)
                      | None =>
                          match l2 with
                          | [] => None
                          | z :: l3 =>
                              match ((x :: y :: z :: []) \into Option Utf8) with
                              | Some c => go l3 (c :: r)
                              | None =>
                                  match l3 with
                                  | [] => None
                                  | w :: l4 =>
                                      match ((x :: y :: z :: w :: []) \into Option Utf8) with
                                      | Some c => go l4 (c :: r)
                                      | None => None
                                      end
                                  end
                              end
                          end
                      end
                  end
              end
          end)
          l r
        = (\fun (k : \List[Utf8]) . List.fold.left (\swap (::)) k r)
            \map (list.from.bytes l))
      \Conjunction
      (\forall (y : Byte) (r : \List[Utf8]),
        (fix go (m : \List[Byte]) (r : \List[Utf8]) : Option (\List[Utf8]) :=
          match m with
          | [] => Some (List.reverse r)
          | x :: l1 =>
              match ((x :: []) \into Option Utf8) with
              | Some c => go l1 (c :: r)
              | None =>
                  match l1 with
                  | [] => None
                  | y :: l2 =>
                      match ((x :: y :: []) \into Option Utf8) with
                      | Some c => go l2 (c :: r)
                      | None =>
                          match l2 with
                          | [] => None
                          | z :: l3 =>
                              match ((x :: y :: z :: []) \into Option Utf8) with
                              | Some c => go l3 (c :: r)
                              | None =>
                                  match l3 with
                                  | [] => None
                                  | w :: l4 =>
                                      match ((x :: y :: z :: w :: []) \into Option Utf8) with
                                      | Some c => go l4 (c :: r)
                                      | None => None
                                      end
                                  end
                              end
                          end
                      end
                  end
              end
          end)
          (y :: l) r
        = (\fun (k : \List[Utf8]) . List.fold.left (\swap (::)) k r)
            \map (list.from.bytes (y :: l)))
      \Conjunction
      (\forall (y : Byte) (z : Byte) (r : \List[Utf8]),
        (fix go (m : \List[Byte]) (r : \List[Utf8]) : Option (\List[Utf8]) :=
          match m with
          | [] => Some (List.reverse r)
          | x :: l1 =>
              match ((x :: []) \into Option Utf8) with
              | Some c => go l1 (c :: r)
              | None =>
                  match l1 with
                  | [] => None
                  | y :: l2 =>
                      match ((x :: y :: []) \into Option Utf8) with
                      | Some c => go l2 (c :: r)
                      | None =>
                          match l2 with
                          | [] => None
                          | z :: l3 =>
                              match ((x :: y :: z :: []) \into Option Utf8) with
                              | Some c => go l3 (c :: r)
                              | None =>
                                  match l3 with
                                  | [] => None
                                  | w :: l4 =>
                                      match ((x :: y :: z :: w :: []) \into Option Utf8) with
                                      | Some c => go l4 (c :: r)
                                      | None => None
                                      end
                                  end
                              end
                          end
                      end
                  end
              end
          end)
          (y :: z :: l) r
        = (\fun (k : \List[Utf8]) . List.fold.left (\swap (::)) k r)
            \map (list.from.bytes (y :: z :: l)))
      \Conjunction
      (\forall (y : Byte) (z : Byte) (w : Byte) (r : \List[Utf8]),
        (fix go (m : \List[Byte]) (r : \List[Utf8]) : Option (\List[Utf8]) :=
          match m with
          | [] => Some (List.reverse r)
          | x :: l1 =>
              match ((x :: []) \into Option Utf8) with
              | Some c => go l1 (c :: r)
              | None =>
                  match l1 with
                  | [] => None
                  | y :: l2 =>
                      match ((x :: y :: []) \into Option Utf8) with
                      | Some c => go l2 (c :: r)
                      | None =>
                          match l2 with
                          | [] => None
                          | z :: l3 =>
                              match ((x :: y :: z :: []) \into Option Utf8) with
                              | Some c => go l3 (c :: r)
                              | None =>
                                  match l3 with
                                  | [] => None
                                  | w :: l4 =>
                                      match ((x :: y :: z :: w :: []) \into Option Utf8) with
                                      | Some c => go l4 (c :: r)
                                      | None => None
                                      end
                                  end
                              end
                          end
                      end
                  end
              end
          end)
          (y :: z :: w :: l) r
        = (\fun (k : \List[Utf8]) . List.fold.left (\swap (::)) k r)
            \map (list.from.bytes (y :: z :: w :: l))).
Proof.
  intro l.
  match l with | Nil | Cons b (l' by IH) end by List.induction.
  - divide et impera.
    + intro r.
      quod idem est.
    + divide et impera.
      * intros y r.
        apply \delta-reduction list.from.bytes to |- *.
        apply \beta-reduction to |- *.
        apply \iota-reduction to |- *.
        apply \beta-reduction to |- *.
        apply \iota-reduction to |- *.
        match (((y :: []) \into Option Utf8)) with | None | Some c end;
          quod idem est.
      * divide et impera.
        --
          intros y z r.
          apply \delta-reduction list.from.bytes to |- *.
          apply \beta-reduction to |- *.
          apply \iota-reduction to |- *.
          apply \beta-reduction to |- *.
          apply \iota-reduction to |- *.
          match (((y :: []) \into Option Utf8)) with | None | Some c end;
            match (((z :: []) \into Option Utf8)) with | None | Some c' end;
            match (((y :: z :: []) \into Option Utf8)) with | None | Some c'' end;
            quod idem est.
        --
          intros y z w r.
          apply \delta-reduction list.from.bytes to |- *.
          apply \beta-reduction to |- *.
          apply \iota-reduction to |- *.
          apply \beta-reduction to |- *.
          apply \iota-reduction to |- *.
          match (((y :: []) \into Option Utf8)) with | None | Some c end;
            match (((z :: []) \into Option Utf8)) with | None | Some c' end;
            match (((w :: []) \into Option Utf8)) with | None | Some c'' end;
            match (((y :: z :: []) \into Option Utf8)) with | None | Some d end;
            match (((z :: w :: []) \into Option Utf8)) with | None | Some d' end;
            match (((y :: z :: w :: []) \into Option Utf8)) with | None | Some e end;
            quod idem est.
  - match IH with | h0 rest end.
    match rest with | h1 rest' end.
    match rest' with | h2 h3 end.
    divide et impera; try? [ipso (h1 b)].
    divide et impera; try? [ipso (\fun (y : Byte) . h2 y b)].
    divide et impera; try? [ipso (\fun (y : Byte) (z : Byte) . h3 y z b)].
    intros y z w r.
    apply \delta-reduction list.from.bytes to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    match (((y :: []) \into Option Utf8)) with | None | Some c end.
    + match (((y :: z :: []) \into Option Utf8)) with | None | Some c end.
      * match (((y :: z :: w :: []) \into Option Utf8)) with | None | Some c end.
        --
          match (((y :: z :: w :: b :: []) \into Option Utf8)) with
          | None
          | Some c
          end; try? [quod idem est].
          leibniz
            -> (h0 (c :: r)),
            -> (h0 (c :: []))
            in |- *.
          match (list.from.bytes l') with | None | Some k end; quod idem est.
        --
          leibniz
            -> (h1 b (c :: r)),
            -> (h1 b (c :: []))
            in |- *.
          match (list.from.bytes (b :: l')) with | None | Some k end; quod idem est.
      * leibniz
          -> (h2 w b (c :: r)),
          -> (h2 w b (c :: []))
          in |- *.
        match (list.from.bytes (w :: b :: l')) with | None | Some k end; quod idem est.
    + leibniz
        -> (h3 z w b (c :: r)),
        -> (h3 z w b (c :: []))
        in |- *.
      match (list.from.bytes (z :: w :: b :: l')) with | None | Some k end;
        quod idem est.
Qed.

Module case. (* Utf8.String.Law.conversion.bytes.case *)

(* Utf8.String.Law.conversion.bytes.case.base *)
Theorem base : list.from.bytes [] = Some [].
Proof.
  quod idem est.
Qed.

(* Utf8.String.Law.conversion.bytes.case.recurrence *)
Theorem recurrence
  : \forall (x : Byte) (l1 : \List[Byte]),
      list.from.bytes (x :: l1)
      = match ((x :: []) \into Option Utf8) with
        | Some c => ((::) c) \map (list.from.bytes l1)
        | None =>
            match l1 with
            | [] => None
            | y :: l2 =>
                match ((x :: y :: []) \into Option Utf8) with
                | Some c => ((::) c) \map (list.from.bytes l2)
                | None =>
                    match l2 with
                    | [] => None
                    | z :: l3 =>
                        match ((x :: y :: z :: []) \into Option Utf8) with
                        | Some c => ((::) c) \map (list.from.bytes l3)
                        | None =>
                            match l3 with
                            | [] => None
                            | w :: l4 =>
                                match ((x :: y :: z :: w :: []) \into Option Utf8) with
                                | Some c => ((::) c) \map (list.from.bytes l4)
                                | None => None
                                end
                            end
                        end
                    end
                end
            end
        end.
Proof.
  intros x l1.
  match (conversion1.bytes.loop l1) with | h1 _ end.
  apply \delta-reduction list.from.bytes to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  match (((x :: []) \into Option Utf8)) with | None | Some c end.
  - match l1 with | Nil | Cons y l2 end; try? [quod idem est].
    match (conversion1.bytes.loop l2) with | h2 _ end.
    match (((x :: y :: []) \into Option Utf8)) with | None | Some c end.
    + match l2 with | Nil | Cons z l3 end; try? [quod idem est].
      match (conversion1.bytes.loop l3) with | h3 _ end.
      match (((x :: y :: z :: []) \into Option Utf8)) with | None | Some c end.
      * match l3 with | Nil | Cons w l4 end; try? [quod idem est].
        match (conversion1.bytes.loop l4) with | h4 _ end.
        match (((x :: y :: z :: w :: []) \into Option Utf8)) with | None | Some c end;
          try? [quod idem est].
        ipso (h4 (c :: [])).
      * ipso (h3 (c :: [])).
    + ipso (h2 (c :: [])).
  - ipso (h1 (c :: [])).
Qed.

End case. (* Utf8.String.Law.conversion.bytes.case *)

(* A character's bytes, read off the front of a longer list, give that
 * character and leave the rest to be read.
 *)
(* Utf8.String.Law.conversion.bytes.prefix *)
Lemma prefix
  : \forall (c : Utf8) (rest : \List[Byte]),
      list.from.bytes ((c \into \List[Byte]) ++ rest)
      = ((::) c) \map (list.from.bytes rest).
Proof.
  intros c rest.
  match c with
  | OneByte x p | TwoBytes x y p | ThreeBytes x y z p | FourBytes x y z w p
  end.
  - euclid ((x :: []) \into Option Utf8)
      = Assert.guard (Utf8.test.bytes.one x) (Utf8.OneByte x)   per definitionem
      = Some (Utf8.OneByte x p)
          per Assert.Law.guarding.evaluation (Utf8.test.bytes.one x) (Utf8.OneByte x) p
      |- one.
    euclid list.from.bytes (((Utf8.OneByte x p) \into \List[Byte]) ++ rest)
      = list.from.bytes (x :: rest)   per definitionem
      |- head.
    leibniz
      -> head,
      -> (conversion1.bytes.case.recurrence x rest)
      in |- *.
    leibniz one in |- *.
    quod idem est.
  (* The first byte, 110xxxxx, reads as no character on its own. *)
  - lemma one : ((x :: []) \into Option Utf8) = None.
    {
      match x with | introduction b7 b6 b5 b4 b3 b2 b1 b0 end.
      match b7 with | Zero | One end.
      - ex (Assert.Law.absurdity p) quodlibet.
      - quod idem est.
    }
    euclid ((x :: y :: []) \into Option Utf8)
      = Assert.guard (Utf8.test.bytes.two x y) (Utf8.TwoBytes x y)   per definitionem
      = Some (Utf8.TwoBytes x y p)
          per Assert.Law.guarding.evaluation (Utf8.test.bytes.two x y) (Utf8.TwoBytes x y) p
      |- two.
    euclid list.from.bytes (((Utf8.TwoBytes x y p) \into \List[Byte]) ++ rest)
      = list.from.bytes (x :: y :: rest)   per definitionem
      |- head.
    leibniz
      -> head,
      -> (conversion1.bytes.case.recurrence x (y :: rest))
      in |- *.
    apply \iota-reduction to |- *.
    leibniz
      -> one,
      -> two
      in |- *.
    quod idem est.
  (* The first byte, 1110xxxx, reads as no character alone or with one more. *)
  - lemma one : ((x :: []) \into Option Utf8) = None.
    {
      match x with | introduction b7 b6 b5 b4 b3 b2 b1 b0 end.
      match b7 with | Zero | One end.
      - ex (Assert.Law.absurdity p) quodlibet.
      - quod idem est.
    }
    lemma two : ((x :: y :: []) \into Option Utf8) = None.
    {
      match x with | introduction b7 b6 b5 b4 b3 b2 b1 b0 end.
      match b7 with | Zero | One end.
      - ex (Assert.Law.absurdity p) quodlibet.
      - match b6 with | Zero | One end.
        + ex (Assert.Law.absurdity p) quodlibet.
        + match b5 with | Zero | One end.
          * ex (Assert.Law.absurdity p) quodlibet.
          * quod idem est.
    }
    euclid ((x :: y :: z :: []) \into Option Utf8)
      = Assert.guard (Utf8.test.bytes.three x y z) (Utf8.ThreeBytes x y z)
          per definitionem
      = Some (Utf8.ThreeBytes x y z p)
          per Assert.Law.guarding.evaluation
            (Utf8.test.bytes.three x y z) (Utf8.ThreeBytes x y z) p
      |- three.
    euclid list.from.bytes (((Utf8.ThreeBytes x y z p) \into \List[Byte]) ++ rest)
      = list.from.bytes (x :: y :: z :: rest)   per definitionem
      |- head.
    leibniz
      -> head,
      -> (conversion1.bytes.case.recurrence x (y :: z :: rest))
      in |- *.
    apply \iota-reduction to |- *.
    leibniz
      -> one,
      -> two,
      -> three
      in |- *.
    quod idem est.
  (* The first byte, 11110xxx, reads as no character alone or with one or two
   * more.
   *)
  - lemma one : ((x :: []) \into Option Utf8) = None.
    {
      match x with | introduction b7 b6 b5 b4 b3 b2 b1 b0 end.
      match b7 with | Zero | One end.
      - ex (Assert.Law.absurdity p) quodlibet.
      - quod idem est.
    }
    lemma two : ((x :: y :: []) \into Option Utf8) = None.
    {
      match x with | introduction b7 b6 b5 b4 b3 b2 b1 b0 end.
      match b7 with | Zero | One end.
      - ex (Assert.Law.absurdity p) quodlibet.
      - match b6 with | Zero | One end.
        + ex (Assert.Law.absurdity p) quodlibet.
        + match b5 with | Zero | One end.
          * ex (Assert.Law.absurdity p) quodlibet.
          * quod idem est.
    }
    lemma three : ((x :: y :: z :: []) \into Option Utf8) = None.
    {
      match x with | introduction b7 b6 b5 b4 b3 b2 b1 b0 end.
      match b7 with | Zero | One end.
      - ex (Assert.Law.absurdity p) quodlibet.
      - match b6 with | Zero | One end.
        + ex (Assert.Law.absurdity p) quodlibet.
        + match b5 with | Zero | One end.
          * ex (Assert.Law.absurdity p) quodlibet.
          * match b4 with | Zero | One end.
            -- ex (Assert.Law.absurdity p) quodlibet.
            -- quod idem est.
    }
    euclid ((x :: y :: z :: w :: []) \into Option Utf8)
      = Assert.guard (Utf8.test.bytes.four x y z w) (Utf8.FourBytes x y z w)
          per definitionem
      = Some (Utf8.FourBytes x y z w p)
          per Assert.Law.guarding.evaluation
            (Utf8.test.bytes.four x y z w) (Utf8.FourBytes x y z w) p
      |- four.
    euclid list.from.bytes (((Utf8.FourBytes x y z w p) \into \List[Byte]) ++ rest)
      = list.from.bytes (x :: y :: z :: w :: rest)   per definitionem
      |- head.
    leibniz
      -> head,
      -> (conversion1.bytes.case.recurrence x (y :: z :: w :: rest))
      in |- *.
    apply \iota-reduction to |- *.
    leibniz
      -> one,
      -> two,
      -> three,
      -> four
      in |- *.
    quod idem est.
Qed.

(* A string's bytes read back as that string. *)
(* Utf8.String.Law.conversion.bytes.section *)
Theorem section : \forall (s : String), s \into \List[Byte] \into Option String = Some s.
Proof.
  intros s.
  match s with | introduction l end.
  lemma characters
    : \forall (cs : \List[Utf8]),
        list.from.bytes
          (List.fold.right
            (\fun (c : Utf8) (bytes : \List[Byte]) . (c \into \List[Byte]) ++ bytes) [] cs)
        = Some cs.
  {
    intros cs.
    match cs with | Nil | Cons c (cs' by IH) end by List.induction.
    - quod idem est.
    - lemma unfolding
        : List.fold.right
            (\fun (c : Utf8) (bytes : \List[Byte]) . (c \into \List[Byte]) ++ bytes) []
              (c :: cs')
          = (c \into \List[Byte])
            ++ List.fold.right
              (\fun (c : Utf8) (bytes : \List[Byte]) . (c \into \List[Byte]) ++ bytes) [] cs'.
      {
        ipso (List.Law.folding.right.case.recurrence _ _ _ _).
      }
      leibniz
        -> unfolding,
        -> (conversion1.bytes.prefix c
          (List.fold.right
            (\fun (c : Utf8) (bytes : \List[Byte]) . (c \into \List[Byte]) ++ bytes) [] cs')),
        -> IH
        in |- *.
      quod idem est.
  }
  euclid (Utf8.String.introduction l) \into \List[Byte] \into Option String
    = Utf8.String.introduction
        \map (list.from.bytes
          (List.fold.right
            (\fun (c : Utf8) (bytes : \List[Byte]) . (c \into \List[Byte]) ++ bytes) [] l))
        per definitionem
    = Utf8.String.introduction \map (Some l)   per characters l
    = Some (Utf8.String.introduction l)        per definitionem.
Qed.

(* Utf8.String.Law.conversion.bytes.injectivity *)
Theorem injectivity : \forall {s : String} {t : String},
  s \into \List[Byte] = t \into \List[Byte] -> s = t.
Proof.
  intros s t e.
  congru (\into Option String), e |- f.
  leibniz
    -> (conversion1.bytes.section s),
    -> (conversion1.bytes.section t)
    in f.
  ipso (Option.Law.some.injectivity f).
Qed.

End bytes. (* Utf8.String.Law.conversion.bytes *)

End conversion1. (* Utf8.String.Law.conversion *)

Module interpretation1. (* Utf8.String.Law.interpretation *)

Module literal. (* Utf8.String.Law.interpretation.literal *)

Module bytes. (* Utf8.String.Law.interpretation.literal.bytes *)

(* Every string prints as a literal that reads back. *)
(* Utf8.String.Law.interpretation.literal.bytes.section *)
Theorem section : \forall (s : String),
  interpret.literal.bytes (represent.literal.bytes s) = Some s.
Proof.
  intros s.
  unfold interpret.literal.bytes, represent.literal.bytes in |- *.
  leibniz (Byte.Law.conversion.literal.byte.mapping.section (s \into \List[Byte])) in |- *.
  ipso (conversion1.bytes.section s).
Qed.

End bytes. (* Utf8.String.Law.interpretation.literal.bytes *)

End literal. (* Utf8.String.Law.interpretation.literal *)

Module dec. (* Utf8.String.Law.interpretation.dec *)

(* The loop of [interpret.dec] puts its accumulator, reversed, in front of the characters
 * [interpret.dec] writes.
 *)
#[local]
Lemma loop
  : \forall (d : Literal.DEC.Unsigned) (r : \List[Utf8]),
      (fix go (d : Literal.DEC.Unsigned) (r : \List[Utf8]) : \List[Utf8] :=
        match d with
        | Literal.DEC.Unsigned.End      => List.reverse r
        | Literal.DEC.Unsigned.Zero d'  => go d' ("0"%utf8c :: r)
        | Literal.DEC.Unsigned.One d'   => go d' ("1"%utf8c :: r)
        | Literal.DEC.Unsigned.Two d'   => go d' ("2"%utf8c :: r)
        | Literal.DEC.Unsigned.Three d' => go d' ("3"%utf8c :: r)
        | Literal.DEC.Unsigned.Four d'  => go d' ("4"%utf8c :: r)
        | Literal.DEC.Unsigned.Five d'  => go d' ("5"%utf8c :: r)
        | Literal.DEC.Unsigned.Six d'   => go d' ("6"%utf8c :: r)
        | Literal.DEC.Unsigned.Seven d' => go d' ("7"%utf8c :: r)
        | Literal.DEC.Unsigned.Eight d' => go d' ("8"%utf8c :: r)
        | Literal.DEC.Unsigned.Nine d'  => go d' ("9"%utf8c :: r)
        end) d r
      = List.fold.left (\swap (::))
          ((interpret.dec d) \into \List[Utf8]) r.
Proof.
  intro d.
  match d with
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
      -> (IH ("0"%utf8c :: r)),
      -> (IH ("0"%utf8c :: []))
      in |- *.
    quod idem est.
  - leibniz
      -> (IH ("1"%utf8c :: r)),
      -> (IH ("1"%utf8c :: []))
      in |- *.
    quod idem est.
  - leibniz
      -> (IH ("2"%utf8c :: r)),
      -> (IH ("2"%utf8c :: []))
      in |- *.
    quod idem est.
  - leibniz
      -> (IH ("3"%utf8c :: r)),
      -> (IH ("3"%utf8c :: []))
      in |- *.
    quod idem est.
  - leibniz
      -> (IH ("4"%utf8c :: r)),
      -> (IH ("4"%utf8c :: []))
      in |- *.
    quod idem est.
  - leibniz
      -> (IH ("5"%utf8c :: r)),
      -> (IH ("5"%utf8c :: []))
      in |- *.
    quod idem est.
  - leibniz
      -> (IH ("6"%utf8c :: r)),
      -> (IH ("6"%utf8c :: []))
      in |- *.
    quod idem est.
  - leibniz
      -> (IH ("7"%utf8c :: r)),
      -> (IH ("7"%utf8c :: []))
      in |- *.
    quod idem est.
  - leibniz
      -> (IH ("8"%utf8c :: r)),
      -> (IH ("8"%utf8c :: []))
      in |- *.
    quod idem est.
  - leibniz
      -> (IH ("9"%utf8c :: r)),
      -> (IH ("9"%utf8c :: []))
      in |- *.
    quod idem est.
Qed.

Module case. (* Utf8.String.Law.interpretation.dec.case *)

(* Utf8.String.Law.interpretation.dec.case.base *)
Theorem base : (interpret.dec Literal.DEC.Unsigned.End) \into \List[Utf8] = [].
Proof.
  quod idem est.
Qed.

Module recurrence. (* Utf8.String.Law.interpretation.dec.case.recurrence *)

(* Utf8.String.Law.interpretation.dec.case.recurrence.zero *)
Theorem zero
  : \forall (d : Literal.DEC.Unsigned),
      (interpret.dec (Literal.DEC.Unsigned.Zero d)) \into \List[Utf8]
      = "0"%utf8c :: ((interpret.dec d) \into \List[Utf8]).
Proof.
  intro d.
  ipso (interpretation1.dec.loop d ("0"%utf8c :: [])).
Qed.

(* Utf8.String.Law.interpretation.dec.case.recurrence.one *)
Theorem one
  : \forall (d : Literal.DEC.Unsigned),
      (interpret.dec (Literal.DEC.Unsigned.One d)) \into \List[Utf8]
      = "1"%utf8c :: ((interpret.dec d) \into \List[Utf8]).
Proof.
  intro d.
  ipso (interpretation1.dec.loop d ("1"%utf8c :: [])).
Qed.

(* Utf8.String.Law.interpretation.dec.case.recurrence.two *)
Theorem two
  : \forall (d : Literal.DEC.Unsigned),
      (interpret.dec (Literal.DEC.Unsigned.Two d)) \into \List[Utf8]
      = "2"%utf8c :: ((interpret.dec d) \into \List[Utf8]).
Proof.
  intro d.
  ipso (interpretation1.dec.loop d ("2"%utf8c :: [])).
Qed.

(* Utf8.String.Law.interpretation.dec.case.recurrence.three *)
Theorem three
  : \forall (d : Literal.DEC.Unsigned),
      (interpret.dec (Literal.DEC.Unsigned.Three d)) \into \List[Utf8]
      = "3"%utf8c :: ((interpret.dec d) \into \List[Utf8]).
Proof.
  intro d.
  ipso (interpretation1.dec.loop d ("3"%utf8c :: [])).
Qed.

(* Utf8.String.Law.interpretation.dec.case.recurrence.four *)
Theorem four
  : \forall (d : Literal.DEC.Unsigned),
      (interpret.dec (Literal.DEC.Unsigned.Four d)) \into \List[Utf8]
      = "4"%utf8c :: ((interpret.dec d) \into \List[Utf8]).
Proof.
  intro d.
  ipso (interpretation1.dec.loop d ("4"%utf8c :: [])).
Qed.

(* Utf8.String.Law.interpretation.dec.case.recurrence.five *)
Theorem five
  : \forall (d : Literal.DEC.Unsigned),
      (interpret.dec (Literal.DEC.Unsigned.Five d)) \into \List[Utf8]
      = "5"%utf8c :: ((interpret.dec d) \into \List[Utf8]).
Proof.
  intro d.
  ipso (interpretation1.dec.loop d ("5"%utf8c :: [])).
Qed.

(* Utf8.String.Law.interpretation.dec.case.recurrence.six *)
Theorem six
  : \forall (d : Literal.DEC.Unsigned),
      (interpret.dec (Literal.DEC.Unsigned.Six d)) \into \List[Utf8]
      = "6"%utf8c :: ((interpret.dec d) \into \List[Utf8]).
Proof.
  intro d.
  ipso (interpretation1.dec.loop d ("6"%utf8c :: [])).
Qed.

(* Utf8.String.Law.interpretation.dec.case.recurrence.seven *)
Theorem seven
  : \forall (d : Literal.DEC.Unsigned),
      (interpret.dec (Literal.DEC.Unsigned.Seven d)) \into \List[Utf8]
      = "7"%utf8c :: ((interpret.dec d) \into \List[Utf8]).
Proof.
  intro d.
  ipso (interpretation1.dec.loop d ("7"%utf8c :: [])).
Qed.

(* Utf8.String.Law.interpretation.dec.case.recurrence.eight *)
Theorem eight
  : \forall (d : Literal.DEC.Unsigned),
      (interpret.dec (Literal.DEC.Unsigned.Eight d)) \into \List[Utf8]
      = "8"%utf8c :: ((interpret.dec d) \into \List[Utf8]).
Proof.
  intro d.
  ipso (interpretation1.dec.loop d ("8"%utf8c :: [])).
Qed.

(* Utf8.String.Law.interpretation.dec.case.recurrence.nine *)
Theorem nine
  : \forall (d : Literal.DEC.Unsigned),
      (interpret.dec (Literal.DEC.Unsigned.Nine d)) \into \List[Utf8]
      = "9"%utf8c :: ((interpret.dec d) \into \List[Utf8]).
Proof.
  intro d.
  ipso (interpretation1.dec.loop d ("9"%utf8c :: [])).
Qed.

End recurrence. (* Utf8.String.Law.interpretation.dec.case.recurrence *)

End case. (* Utf8.String.Law.interpretation.dec.case *)

End dec. (* Utf8.String.Law.interpretation.dec *)

End interpretation1. (* Utf8.String.Law.interpretation *)

Module representation. (* Utf8.String.Law.representation *)

Module dec. (* Utf8.String.Law.representation.dec *)

(* Utf8.String.Law.representation.dec.retraction *)
#[local]
Lemma retraction
  : \forall (d : Literal.DEC.Unsigned), represent.dec (interpret.dec d) = d.
Proof.
  intros d.
  apply \delta-reduction represent.dec to |- *.
  apply \beta-reduction to |- *.
  match d with
  | | d' by IH | d' by IH | d' by IH | d' by IH | d' by IH
  | d' by IH | d' by IH | d' by IH | d' by IH | d' by IH
  end by Literal.DEC.Unsigned.induction.
  - quod idem est.
  - leibniz (interpretation1.dec.case.recurrence.zero d') in |- *.
    ipso (trans (List.Law.folding.right.case.recurrence _ _ _ _), (congru Literal.DEC.Unsigned.Zero, IH)).
  - leibniz (interpretation1.dec.case.recurrence.one d') in |- *.
    ipso (trans (List.Law.folding.right.case.recurrence _ _ _ _), (congru Literal.DEC.Unsigned.One, IH)).
  - leibniz (interpretation1.dec.case.recurrence.two d') in |- *.
    ipso (trans (List.Law.folding.right.case.recurrence _ _ _ _), (congru Literal.DEC.Unsigned.Two, IH)).
  - leibniz (interpretation1.dec.case.recurrence.three d') in |- *.
    ipso (trans (List.Law.folding.right.case.recurrence _ _ _ _), (congru Literal.DEC.Unsigned.Three, IH)).
  - leibniz (interpretation1.dec.case.recurrence.four d') in |- *.
    ipso (trans (List.Law.folding.right.case.recurrence _ _ _ _), (congru Literal.DEC.Unsigned.Four, IH)).
  - leibniz (interpretation1.dec.case.recurrence.five d') in |- *.
    ipso (trans (List.Law.folding.right.case.recurrence _ _ _ _), (congru Literal.DEC.Unsigned.Five, IH)).
  - leibniz (interpretation1.dec.case.recurrence.six d') in |- *.
    ipso (trans (List.Law.folding.right.case.recurrence _ _ _ _), (congru Literal.DEC.Unsigned.Six, IH)).
  - leibniz (interpretation1.dec.case.recurrence.seven d') in |- *.
    ipso (trans (List.Law.folding.right.case.recurrence _ _ _ _), (congru Literal.DEC.Unsigned.Seven, IH)).
  - leibniz (interpretation1.dec.case.recurrence.eight d') in |- *.
    ipso (trans (List.Law.folding.right.case.recurrence _ _ _ _), (congru Literal.DEC.Unsigned.Eight, IH)).
  - leibniz (interpretation1.dec.case.recurrence.nine d') in |- *.
    ipso (trans (List.Law.folding.right.case.recurrence _ _ _ _), (congru Literal.DEC.Unsigned.Nine, IH)).
Qed.

End dec. (* Utf8.String.Law.representation.dec *)

End representation. (* Utf8.String.Law.representation *)

Module interpretation2. (* Utf8.String.Law.interpretation *)

Module dec. (* Utf8.String.Law.interpretation.dec *)

(* Two numerals written with the same characters have the same digits. *)
(* Utf8.String.Law.interpretation.dec.injectivity *)
Theorem injectivity
  : \forall {d1 : Literal.DEC.Unsigned} {d2 : Literal.DEC.Unsigned},
      interpret.dec d1 = interpret.dec d2 -> d1 = d2.
Proof.
  intros d1 d2 e.
  congru represent.dec, e |- f.
  leibniz
    -> (representation.dec.retraction d1),
    -> (representation.dec.retraction d2)
    in f.
  ipso f.
Qed.

End dec. (* Utf8.String.Law.interpretation.dec *)

End interpretation2. (* Utf8.String.Law.interpretation *)

Module interpretation. (* Utf8.String.Law.interpretation *)

Module literal. (* Utf8.String.Law.interpretation.literal *)

Include interpretation1.literal.

End literal. (* Utf8.String.Law.interpretation.literal *)

Module dec. (* Utf8.String.Law.interpretation.dec *)

Include interpretation1.dec.
Include interpretation2.dec.

End dec. (* Utf8.String.Law.interpretation.dec *)

End interpretation. (* Utf8.String.Law.interpretation *)

Module conversion2. (* Utf8.String.Law.conversion *)

Module ascii. (* Utf8.String.Law.conversion.ascii *)

Module string. (* Utf8.String.Law.conversion.ascii.string *)

(* The loop of [list.into.ascii] puts its accumulator, reversed, in front of what
 * [list.into.ascii] gives.
 *)
#[local]
Lemma loop
  : \forall (l : \List[Utf8]) (r : \List[Ascii]),
      (fix go (m : \List[Utf8]) (r : \List[Ascii]) : Option (\List[Ascii]) :=
        match m with
        | [] => Some (List.reverse r)
        | c :: rest =>
            match (c \into Option Ascii) with
            | Some a => go rest (a :: r)
            | None => None
            end
        end)
        l r
      = (\fun (k : \List[Ascii]) . List.fold.left (\swap (::)) k r)
          \map (list.into.ascii l).
Proof.
  intro l.
  match l with | Nil | Cons c (l' by IH) end by List.induction; intro r.
  - quod idem est.
  - apply \delta-reduction list.into.ascii to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    match (c \into Option Ascii) with | None | Some a end; try? [quod idem est].
    leibniz
      -> (IH (a :: r)),
      -> (IH (a :: []))
      in |- *.
    match (list.into.ascii l') with | None | Some k end; quod idem est.
Qed.

Module case. (* Utf8.String.Law.conversion.ascii.string.case *)

(* Utf8.String.Law.conversion.ascii.string.case.base *)
Theorem base : list.into.ascii [] = Some [].
Proof.
  quod idem est.
Qed.

(* Utf8.String.Law.conversion.ascii.string.case.recurrence *)
Theorem recurrence
  : \forall (c : Utf8) (rest : \List[Utf8]),
      list.into.ascii (c :: rest)
      = match (c \into Option Ascii) with
        | Some a => ((::) a) \map (list.into.ascii rest)
        | None => None
        end.
Proof.
  intros c rest.
  apply \delta-reduction list.into.ascii to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  match (c \into Option Ascii) with | None | Some a end; try? [quod idem est].
  ipso (conversion2.ascii.string.loop rest (a :: [])).
Qed.

End case. (* Utf8.String.Law.conversion.ascii.string.case *)

(* Every [Ascii.String] comes back from its [String] form. *)
(* Utf8.String.Law.conversion.ascii.string.retraction *)
Theorem retraction : \forall (s : Ascii.String),
  s \into String \into Option Ascii.String = Some s.
Proof.
  intros s.
  match s with | introduction l end.
  lemma characters
    : \forall (cs : \List[Ascii]), list.into.ascii ((\into Utf8) \map cs) = Some cs.
  {
    intros cs.
    match cs with | Nil | Cons a (cs' by IH) end by List.induction.
    - quod idem est.
    - leibniz
        -> (List.Law.mapping.case.recurrence (\into Utf8) a cs'),
        -> (conversion2.ascii.string.case.recurrence
          (a \into Utf8) ((\into Utf8) \map cs'))
        in |- *.
      leibniz (Utf8.Law.conversion.ascii.retraction a) in |- *.
      apply \iota-reduction to |- *.
      leibniz IH in |- *.
      quod idem est.
  }
  euclid (Ascii.String.introduction l) \into String \into Option Ascii.String
    = Ascii.String.introduction \map (list.into.ascii ((\into Utf8) \map l))
        per definitionem
    = Ascii.String.introduction \map (Some l)   per characters l
    = Some (Ascii.String.introduction l)        per definitionem.
Qed.

(* The strings that read as [Ascii.String] are those an [Ascii.String]
 * converts into.
 *)
(* Utf8.String.Law.conversion.ascii.string.inversion *)
Theorem inversion
  : \forall (t : String) (s : Ascii.String),
        t \into Option Ascii.String = Some s -> s \into String = t.
Proof.
  intros t s h.
  match t with | introduction l end.
  match s with | introduction m end.
  lemma characters
    : \forall (cs : \List[Utf8]) (bs : \List[Ascii]),
        list.into.ascii cs = Some bs -> (\into Utf8) \map bs = cs.
  {
    intros cs.
    match cs with | Nil | Cons c (cs' by IH) end by List.induction.
    - intros bs k.
      leibniz conversion2.ascii.string.case.base in k.
      let proof e := Option.Law.some.injectivity k.
      leibniz (symm e) in |- *.
      quod idem est.
    - intros bs k.
      leibniz (conversion2.ascii.string.case.recurrence c cs') in k.
      match (c \into Option Ascii) with | | a end |- ec.
      + ex k quodlibet.
      + match (list.into.ascii cs') with | | bs' end |- ek.
        * ex k quodlibet.
        (* The case split wrote [Some bs'] for [list.into.ascii cs'] in [IH]
         * too, so its premise is now met by reflexivity.
         *)
        *
          apply \delta-reduction (_ \map _) to k.
          apply \beta-reduction to k.
          simpl k.
          let proof e := Option.Law.some.injectivity k.
          leibniz (symm e) in |- *.
          leibniz (List.Law.mapping.case.recurrence (\into Utf8) a bs') in |- *.
          leibniz
            -> (Utf8.Law.conversion.ascii.inversion c a ec),
            -> (IH bs' (refl _))
            in |- *.
          quod idem est.
  }
  euclid Ascii.String.introduction \map (list.into.ascii l)
    = (Utf8.String.introduction l) \into Option Ascii.String   per definitionem
    = Some (Ascii.String.introduction m)                       per h
    |- k.
  apply \delta-reduction (_ \map _) to k.
  apply \beta-reduction to k.
  match (list.into.ascii l) with | | bs end |- e.
  - ex k quodlibet.
  - simpl k.
    let proof f := Option.Law.some.injectivity k.
    congru (\into \List[Ascii]), f |- g.
    leibniz
      -> (Ascii.String.Law.conversion.list.computation bs),
      -> (Ascii.String.Law.conversion.list.computation m)
      in g.
    euclid (Ascii.String.introduction m) \into String
      = Utf8.String.introduction ((\into Utf8) \map m)    per definitionem
      = Utf8.String.introduction ((\into Utf8) \map bs)   per g
      = Utf8.String.introduction l                        per characters l bs e.
Qed.

Module preservation. (* Utf8.String.Law.conversion.ascii.string.preservation *)

(* Utf8.String.Law.conversion.ascii.string.preservation.length *)
Theorem length : \forall (s : Ascii.String),
  \cardinality (s \into String) = \cardinality s.
Proof.
  intros s.
  ipso (List.Law.mapping.preservation.length (\into Utf8) (s \into \List[Ascii])).
Qed.

End preservation. (* Utf8.String.Law.conversion.ascii.string.preservation *)

End string. (* Utf8.String.Law.conversion.ascii.string *)

End ascii. (* Utf8.String.Law.conversion.ascii *)

End conversion2. (* Utf8.String.Law.conversion *)

Module conversion := conversion1 <+ conversion2. (* Utf8.String.Law.conversion *)

Module membership. (* Utf8.String.Law.membership *)

(* Utf8.String.Law.membership.specification *)
Theorem specification
  : \forall (c : Utf8) (s : String),
      c \in s \Biconditional c \in (s \into \List[Utf8]).
Proof.
  intros c s.
  ipso (Biconditional.Law.reflexivity _).
Qed.

(* Utf8.String.Law.membership.reflection *)
Theorem reflection : \forall (c : Utf8) (s : String),
  Assert (belongs_to c s) \Biconditional c \in s.
Proof.
  intros c s.
  unfold belongs_to in |- *.
  ipso (List.Law.membership.reflection c (s \into \List[Utf8])).
Qed.

End membership. (* Utf8.String.Law.membership *)

Module concatenation. (* Utf8.String.Law.concatenation *)

(* Utf8.String.Law.concatenation.associativity *)
Theorem associativity
  : \forall (s : String) (t : String) (u : String), ((s ++ t) ++ u = s ++ (t ++ u))%utf8.
Proof.
  intros s t u.
  match s with | introduction l1 end.
  match t with | introduction l2 end.
  match u with | introduction l3 end.
  unfold concat in |- *.
  leibniz
    -> (conversion.list.computation l1),
    -> (conversion.list.computation l2),
    -> (conversion.list.computation l3),
    -> (conversion.list.computation (l1 ++ l2)),
    -> (conversion.list.computation (l2 ++ l3))
    in |- *.
  leibniz (List.Law.concatenation.associativity l1 l2 l3) in |- *.
  quod idem est.
Qed.

(* Utf8.String.Law.concatenation.identity *)
Theorem identity
  : \forall (s : String), ((empty ++ s = s) \Conjunction (s ++ empty = s))%utf8.
Proof.
  intros s.
  match s with | introduction l end.
  match (List.Law.concatenation.identity l) with | left right end.
  divide et impera.
  - unfold concat, empty in |- *.
    leibniz
      -> (conversion.list.computation []),
      -> (conversion.list.computation l)
      in |- *.
    leibniz left in |- *.
    quod idem est.
  - unfold concat, empty in |- *.
    leibniz
      -> (conversion.list.computation []),
      -> (conversion.list.computation l)
      in |- *.
    leibniz right in |- *.
    quod idem est.
Qed.

End concatenation. (* Utf8.String.Law.concatenation *)

Module length. (* Utf8.String.Law.length *)

(* Utf8.String.Law.length.specification *)
Theorem specification : \forall (s : String), \cardinality s = length s.
Proof.
  intro s.
  quod idem est.
Qed.

Module additivity. (* Utf8.String.Law.length.additivity *)

Module over. (* Utf8.String.Law.length.additivity.over *)

(* Utf8.String.Law.length.additivity.over.concatenation *)
Theorem concatenation
  : \forall (s : String) (t : String),
      \cardinality (s ++ t)%utf8 = (\cardinality s \add \cardinality t).
Proof.
  intros s t.
  match s with | introduction l1 end.
  match t with | introduction l2 end.
  unfold concat in |- *.
  ipso (List.Law.length.additivity.over.concatenation l1 l2).
Qed.

End over. (* Utf8.String.Law.length.additivity.over *)

End additivity. (* Utf8.String.Law.length.additivity *)

End length. (* Utf8.String.Law.length *)

Module casing. (* Utf8.String.Law.casing *)

Module en. (* Utf8.String.Law.casing.en *)

Module upper. (* Utf8.String.Law.casing.en.upper *)

Module preservation. (* Utf8.String.Law.casing.en.upper.preservation *)

(* Utf8.String.Law.casing.en.upper.preservation.length *)
Theorem length : \forall (s : String), \cardinality (case.en.upper s) = \cardinality s.
Proof.
  intros s.
  match s with | introduction l end.
  unfold case.en.upper in |- *.
  ipso (List.Law.mapping.preservation.length Utf8.case.en.upper l).
Qed.

End preservation. (* Utf8.String.Law.casing.en.upper.preservation *)

Module distributivity. (* Utf8.String.Law.casing.en.upper.distributivity *)

Module over. (* Utf8.String.Law.casing.en.upper.distributivity.over *)

(* Utf8.String.Law.casing.en.upper.distributivity.over.concatenation *)
Theorem concatenation
  : \forall (s : String) (t : String),
        (case.en.upper (s ++ t) = case.en.upper s ++ case.en.upper t)%utf8.
Proof.
  intros s t.
  match s with | introduction l1 end.
  match t with | introduction l2 end.
  unfold case.en.upper, concat in |- *.
  ipso
    (congru Utf8.String.introduction,
      (List.Law.mapping.distributivity.over.concatenation Utf8.case.en.upper l1 l2)).
Qed.

End over. (* Utf8.String.Law.casing.en.upper.distributivity.over *)

End distributivity. (* Utf8.String.Law.casing.en.upper.distributivity *)

End upper. (* Utf8.String.Law.casing.en.upper *)

Module lower. (* Utf8.String.Law.casing.en.lower *)

Module preservation. (* Utf8.String.Law.casing.en.lower.preservation *)

(* Utf8.String.Law.casing.en.lower.preservation.length *)
Theorem length : \forall (s : String), \cardinality (case.en.lower s) = \cardinality s.
Proof.
  intros s.
  match s with | introduction l end.
  unfold case.en.lower in |- *.
  ipso (List.Law.mapping.preservation.length Utf8.case.en.lower l).
Qed.

End preservation. (* Utf8.String.Law.casing.en.lower.preservation *)

Module distributivity. (* Utf8.String.Law.casing.en.lower.distributivity *)

Module over. (* Utf8.String.Law.casing.en.lower.distributivity.over *)

(* Utf8.String.Law.casing.en.lower.distributivity.over.concatenation *)
Theorem concatenation
  : \forall (s : String) (t : String),
        (case.en.lower (s ++ t) = case.en.lower s ++ case.en.lower t)%utf8.
Proof.
  intros s t.
  match s with | introduction l1 end.
  match t with | introduction l2 end.
  unfold case.en.lower, concat in |- *.
  ipso
    (congru Utf8.String.introduction,
      (List.Law.mapping.distributivity.over.concatenation Utf8.case.en.lower l1 l2)).
Qed.

End over. (* Utf8.String.Law.casing.en.lower.distributivity.over *)

End distributivity. (* Utf8.String.Law.casing.en.lower.distributivity *)

End lower. (* Utf8.String.Law.casing.en.lower *)

End en. (* Utf8.String.Law.casing.en *)

End casing. (* Utf8.String.Law.casing *)

Module getting. (* Utf8.String.Law.getting *)

(* Utf8.String.Law.getting.specification *)
Theorem specification
  : \forall (s : String) (i : \Nat0.Fast),
      (\forsome (c : Utf8), get s i = Some c) \Biconditional (i < \cardinality s)%nat0_fast.
Proof.
  intros s i.
  match s with | introduction l end.
  unfold get in |- *.
  ipso (List.Law.getting.specification i l).
Qed.

Module left. (* Utf8.String.Law.getting.left *)

(* Utf8.String.Law.getting.left.invariance *)
Theorem invariance
  : \forall (s : String) (t : String) (i : \Nat0.Fast),
      (i < \cardinality s)%nat0_fast -> get (s ++ t)%utf8 i = get s i.
Proof.
  intros s t i h.
  match s with | introduction l1 end.
  match t with | introduction l2 end.
  unfold get, concat in |- *.
  ipso (List.Law.getting.left.invariance i l1 l2 h).
Qed.

End left. (* Utf8.String.Law.getting.left *)

Module right. (* Utf8.String.Law.getting.right *)

(* Utf8.String.Law.getting.right.translation *)
Theorem translation
  : \forall (s : String) (t : String) (i : \Nat0.Fast),
      get (s ++ t)%utf8 (\cardinality s \add i) = get t i.
Proof.
  intros s t i.
  match s with | introduction l1 end.
  match t with | introduction l2 end.
  unfold get, concat in |- *.
  ipso (List.Law.getting.right.translation i l1 l2).
Qed.

End right. (* Utf8.String.Law.getting.right *)

End getting. (* Utf8.String.Law.getting *)

Module substring. (* Utf8.String.Law.substring *)

(* Utf8.String.Law.substring.identity *)
Theorem identity : \forall (s : String), substring s Nat0.Fast.Zero (\cardinality s) = s.
Proof.
  intros s.
  leibniz (length.specification s) in |- *.
  match s with | introduction l end.
  unfold substring, length in |- *.
  leibniz (conversion.list.computation l) in |- *.
  leibniz
    -> (List.Law.dropping.identity l),
    -> (List.Law.taking.identity l)
    in |- *.
  quod idem est.
Qed.

(* Utf8.String.Law.substring.length *)
Theorem length
  : \forall (s : String) (start : \Nat0.Fast) (len : \Nat0.Fast),
      \cardinality (substring s start len)
      = \min len (Nat0.Fast.sub.saturating (\cardinality s) start).
Proof.
  intros s start len.
  leibniz
    -> (length.specification (substring s start len)),
    -> (length.specification s)
    in |- *.
  match s with | introduction l end.
  unfold length, substring in |- *.
  leibniz
    -> (conversion.list.computation l),
    -> (conversion.list.computation (List.take len (List.drop start l)))
    in |- *.
  leibniz
    -> (List.Law.taking.length (List.drop start l) len),
    -> (List.Law.dropping.length l start)
    in |- *.
  quod idem est.
Qed.

End substring. (* Utf8.String.Law.substring *)

Module equality. (* Utf8.String.Law.equality *)

(* Utf8.String.Law.equality.reflection *)
Theorem reflection : \forall (s : String) (t : String), equal_to s t = true \Biconditional s = t.
Proof.
  intros s t.
  match s with | introduction l end.
  match t with | introduction m end.
  unfold equal_to in |- *.
  let proof r := Setoid.Decidable.reflection l m.
  divide et impera.
  - intro e.
    ipso (congru Utf8.String.introduction, (modus aequans r, e)).
  - intro e.
    congru (\into \List[Utf8]), e |- e'.
    leibniz
      -> (conversion.list.computation l),
      -> (conversion.list.computation m)
      in e'.
    ipso (modus aequans r, e').
Qed.

End equality. (* Utf8.String.Law.equality *)

Module order. (* Utf8.String.Law.order *)

Module strict. (* Utf8.String.Law.order.strict *)

(* Utf8.String.Law.order.strict.transitivity *)
Theorem transitivity
  : \forall {s : String} {t : String} {u : String}, (s < t -> t < u -> s < u)%utf8.
Proof.
  intros s t u h1 h2.
  unfold Precedes in h1, h2 |- *.
  ipso (Ordered.transitivity _ _ _ h1 h2).
Qed.


(* Utf8.String.Law.order.strict.irreflexivity *)
Theorem irreflexivity : \forall (s : String), \neg (Precedes s s).
Proof.
  intro s.
  unfold Precedes in |- *.
  ipso (Ordered.irreflexivity _).
Qed.

(* Utf8.String.Law.order.strict.trichotomy *)
Theorem trichotomy : \forall (s : String) (t : String),
  Precedes s t \Disjunction s = t \Disjunction Precedes t s.
Proof.
  intros s t.
  match s with | introduction l end.
  match t with | introduction m end.
  unfold Precedes in |- *.
  match (Ordered.trichotomy l m) : Disjunction with
  | introduction_left less | introduction_right rest
  end.
  - disj less, _.
  - match rest : Disjunction with | introduction_left same | introduction_right greater end.
    + disj _, ((congru Utf8.String.introduction, same) \disj _).
    + disj _, (_ \disj greater).
Qed.

(* Utf8.String.Law.order.strict.reflection *)
Theorem reflection : \forall (s : String) (t : String),
  precedes s t = true \Biconditional Precedes s t.
Proof.
  intros s t.
  unfold precedes, Precedes in |- *.
  ipso (Ordered.reflection _ _).
Qed.

End strict. (* Utf8.String.Law.order.strict *)

End order. (* Utf8.String.Law.order *)

Module iteration. (* Utf8.String.Law.iteration *)

(* Utf8.String.Law.iteration.specification *)
Theorem specification
  : \forall (s : String), List.collect (Iterable.seed s) = s \into \List[Utf8].
Proof.
  intros s.
  ipso (List.Law.collecting.identity (s \into \List[Utf8])).
Qed.

End iteration. (* Utf8.String.Law.iteration *)

End Law. (* Utf8.String.Law *)

#[export]
Instance Utf8_String_comparable
  : Comparable String :=
  {| Setoid.Decidable.equal_to   := equal_to
   ; Setoid.Decidable.reflection := Utf8.String.Law.equality.reflection |}.

#[export]
Instance Utf8_String_hash
  : Hash String :=
  {| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

#[export]
Instance Utf8_String_ordered
  : Ordered Precedes :=
  {| Ordered.precedes      := precedes
   ; Ordered.reflection    := Utf8.String.Law.order.strict.reflection
   ; Ordered.irreflexivity := Utf8.String.Law.order.strict.irreflexivity
   ; Ordered.transitivity  := @Utf8.String.Law.order.strict.transitivity
   ; Ordered.trichotomy    := Utf8.String.Law.order.strict.trichotomy |}.

End String. (* Utf8.String *)

#[export]
Abbreviation String := String.T.

End Utf8. (* Utf8 *)

#[export]
Abbreviation Utf8 := Utf8.T.

Export (notations) Utf8.

(* A character is written as a string of one character under its key,
 * ["A"%utf8c], and a closed one prints back so.
 *)
#[global]
String Notation Utf8 Utf8.interpret.literal.bytes Utf8.represent.literal.bytes
  : principia_utf8_scope.

#[global]
Bind Scope principia_utf8_scope with Utf8.

#[export]
Existing Instance Utf8.Utf8_into_list_byte.
#[export]
Existing Instance Utf8.List_Byte_into_option_utf8.
#[export]
Existing Instance Utf8.Utf8_into_option_ascii.
#[export]
Existing Instance Utf8.Ascii_into_utf8.
#[export]
Existing Instance Utf8.Utf8_into_u32.
#[export]
Existing Instance Utf8.U32_into_option_utf8.
#[export]
Existing Instance Utf8.Utf8_comparable.
#[export]
Existing Instance Utf8.Utf8_hash.
#[export]
Existing Instance Utf8.Utf8_ordered.

#[export]
Instance Utf8_min_max_distributive_lattice
  : Lattice.Distributive (Closure.Reflexive Utf8.Precedes) (\min) (\max) :=
  Ordered.Law.lattice.distributivity.


Export (notations) Utf8.String.

(* A string is written as a string literal under its key, ["abc"%utf8], and a
 * closed one prints back so.
 *)
#[global]
String Notation Utf8.String Utf8.String.interpret.literal.bytes
  Utf8.String.represent.literal.bytes
  : principia_utf8_string_scope.

#[global]
Bind Scope principia_utf8_string_scope with Utf8.String.

#[export]
Existing Instance Utf8.String.Utf8_String_into_list.
#[export]
Existing Instance Utf8.String.List_into_utf8_string.
#[export]
Existing Instance Utf8.String.Utf8_String_into_list_byte.
#[export]
Existing Instance Utf8.String.List_Byte_into_option_utf8_string.
#[export]
Existing Instance Utf8.String.Ascii_String_into_utf8_string.
#[export]
Existing Instance Utf8.String.Utf8_String_into_option_ascii_string.
#[export]
Existing Instance Utf8.String.Utf8_String_comparable.
#[export]
Existing Instance Utf8.String.Utf8_String_hash.
#[export]
Existing Instance Utf8.String.Utf8_String_ordered.

#[export]
Existing Instance Utf8.String.Utf8_String_iterable.
#[export]
Existing Instance Utf8.String.Utf8_String_sized.

#[export]
Instance Utf8_String_concat_monoid
  : Monoid Utf8.String.concat Utf8.String.empty :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity :=
        {| Associative.associativity := Utf8.String.Law.concatenation.associativity |} |}
   ; Monoid.identity := Utf8.String.Law.concatenation.identity |}.

#[export]
Existing Instance Utf8.String.Utf8_String_membership.
