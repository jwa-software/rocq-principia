(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Export Types.Literal.DEC.
From Principia Require Export Types.Literal.HEX.
From Principia Require Import Core.All.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.
From Principia Require Import Types.Typeclass.Into.

(* Loads the plugin behind [Number Notation] and [String Notation]; a file that
 * declares either requires this one.
 *)
Declare ML Module "rocq-runtime.plugins.number_string_notation".

#[local]
Unset Elimination Schemes.

(* A number literal in either base: [Literal.Unsigned], [Literal.Signed] and
 * [Literal.Fractional] each hold a literal of [Literal.DEC] or of
 * [Literal.HEX], tagged [DEC] or [HEX]. [Number Notation] hands one of them to
 * the parsing function a notation names. A string literal arrives as a list
 * of [Literal.Byte].
 *)
Module Literal. (* Literal *)

Module Unsigned. (* Literal.Unsigned *)

(* Literal.Unsigned.T *)
Inductive T : \Universe :=
  | DEC     : Literal.DEC.Unsigned -> T
  | HEX : Literal.HEX.Unsigned -> T.

#[export]
Abbreviation Unsigned := T.

(* The same base and the same digits. *)
(* Literal.Unsigned.equal_to *)
(* [Unsigned -> Unsigned -> \Bool] *)
Definition equal_to := \fun (u1 : Unsigned) (u2 : Unsigned) .
  match u1, u2 with
  | Unsigned.DEC d1,     Unsigned.DEC d2     => Literal.DEC.Unsigned.equal_to d1 d2
  | Unsigned.HEX h1, Unsigned.HEX h2 => Literal.HEX.Unsigned.equal_to h1 h2
  | _,                       _                       => false
  end.

Module hash. (* Literal.Unsigned.hash *)

(* [u] read into a hasher: [0] for [DEC] or [1] for [HEX], then the digits. *)
(* Literal.Unsigned.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> Unsigned -> S -> S] *)
Definition absorb := \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} (u : Unsigned)
  (s : S) .
  match u with
  | Unsigned.DEC d => Literal.DEC.Unsigned.hash.absorb d (Hasher.absorb false s)
  | Unsigned.HEX h => Literal.HEX.Unsigned.hash.absorb h (Hasher.absorb true s)
  end.

End hash. (* Literal.Unsigned.hash *)

Module Law. (* Literal.Unsigned.Law *)

Module equality. (* Literal.Unsigned.Law.equality *)

(* Literal.Unsigned.Law.equality.reflection *)
Theorem reflection
  : \forall (u1 : Unsigned) (u2 : Unsigned), equal_to u1 u2 = true \Biconditional u1 = u2.
Proof.
  intros u1 u2.
  divide et impera.
  - intro e.
    match &u1 with | d1 | h1 end; match &u2 with | d2 | h2 end; simpl &e.
    + leibniz (modus aequans (Literal.DEC.Unsigned.Law.equality.reflection &d1 &d2), &e) in |- *.
      quod idem est.
    + ex &e quodlibet.
    + ex &e quodlibet.
    + leibniz (modus aequans (Literal.HEX.Unsigned.Law.equality.reflection &h1 &h2), &e) in |- *.
      quod idem est.
  - intro e.
    leibniz (symm &e) in |- *.
    rm &e.
    match &u1 with | d1 | h1 end; simpl.
    + ipso
        (modus aequans (Literal.DEC.Unsigned.Law.equality.reflection &d1 &d1),
          (Identity.reflexivity &d1)).
    + ipso
        (modus aequans (Literal.HEX.Unsigned.Law.equality.reflection &h1 &h1),
          (Identity.reflexivity &h1)).
Qed.

End equality. (* Literal.Unsigned.Law.equality *)

End Law. (* Literal.Unsigned.Law *)

#[export]
Instance Unsigned_comparable
  : Comparable T :=
  {| Setoid.Decidable.equal_to := equal_to
   ; Setoid.Decidable.reflection := Literal.Unsigned.Law.equality.reflection |}.

#[export]
Instance Unsigned_hash
  : Hash T :=
  {| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

End Unsigned. (* Literal.Unsigned *)

#[export]
Abbreviation Unsigned := Unsigned.T.

Module Signed. (* Literal.Signed *)

(* Literal.Signed.T *)
Inductive T : \Universe :=
  | DEC     : Literal.DEC.Signed -> T
  | HEX : Literal.HEX.Signed -> T.

#[export]
Abbreviation Signed := T.

(* The same base and the same signed digits. *)
(* Literal.Signed.equal_to *)
(* [Signed -> Signed -> \Bool] *)
Definition equal_to := \fun (s1 : Signed) (s2 : Signed) .
  match s1, s2 with
  | Signed.DEC d1,     Signed.DEC d2     => Literal.DEC.Signed.equal_to d1 d2
  | Signed.HEX h1, Signed.HEX h2 => Literal.HEX.Signed.equal_to h1 h2
  | _,                     _                     => false
  end.

Module hash. (* Literal.Signed.hash *)

(* [z] read into a hasher: [0] for [DEC] or [1] for [HEX], then the signed
 * digits.
 *)
(* Literal.Signed.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> Signed -> S -> S] *)
Definition absorb := \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} (z : Signed)
  (s : S) .
  match z with
  | Signed.DEC d => Literal.DEC.Signed.hash.absorb d (Hasher.absorb false s)
  | Signed.HEX h => Literal.HEX.Signed.hash.absorb h (Hasher.absorb true s)
  end.

End hash. (* Literal.Signed.hash *)

Module Law. (* Literal.Signed.Law *)

Module equality. (* Literal.Signed.Law.equality *)

(* Literal.Signed.Law.equality.reflection *)
Theorem reflection
  : \forall (s1 : Signed) (s2 : Signed), equal_to s1 s2 = true \Biconditional s1 = s2.
Proof.
  intros s1 s2.
  divide et impera.
  - intro e.
    match &s1 with | d1 | h1 end; match &s2 with | d2 | h2 end; simpl &e.
    + leibniz (modus aequans (Literal.DEC.Signed.Law.equality.reflection &d1 &d2), &e) in |- *.
      quod idem est.
    + ex &e quodlibet.
    + ex &e quodlibet.
    + leibniz (modus aequans (Literal.HEX.Signed.Law.equality.reflection &h1 &h2), &e) in |- *.
      quod idem est.
  - intro e.
    leibniz (symm &e) in |- *.
    rm &e.
    match &s1 with | d1 | h1 end; simpl.
    + ipso
        (modus aequans (Literal.DEC.Signed.Law.equality.reflection &d1 &d1),
          (Identity.reflexivity &d1)).
    + ipso
        (modus aequans (Literal.HEX.Signed.Law.equality.reflection &h1 &h1),
          (Identity.reflexivity &h1)).
Qed.

End equality. (* Literal.Signed.Law.equality *)

End Law. (* Literal.Signed.Law *)

#[export]
Instance Signed_comparable
  : Comparable T :=
  {| Setoid.Decidable.equal_to := equal_to
   ; Setoid.Decidable.reflection := Literal.Signed.Law.equality.reflection |}.

#[export]
Instance Signed_hash
  : Hash T :=
  {| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

End Signed. (* Literal.Signed *)

#[export]
Abbreviation Signed := Signed.T.

Module Fractional. (* Literal.Fractional *)

(* Literal.Fractional.T *)
Inductive T : \Universe :=
  | DEC     : Literal.DEC.Fractional -> T
  | HEX : Literal.HEX.Fractional -> T.

#[export]
Abbreviation Fractional := T.

(* The same base and the same fractional parts. *)
(* Literal.Fractional.equal_to *)
(* [Fractional -> Fractional -> \Bool] *)
Definition equal_to := \fun (f1 : Fractional) (f2 : Fractional) .
  match f1, f2 with
  | Fractional.DEC d1,     Fractional.DEC d2     => Literal.DEC.Fractional.equal_to d1 d2
  | Fractional.HEX h1, Fractional.HEX h2 => Literal.HEX.Fractional.equal_to h1 h2
  | _,                         _                         => false
  end.

Module hash. (* Literal.Fractional.hash *)

(* [f] read into a hasher: [0] for [DEC] or [1] for [HEX], then its parts. *)
(* Literal.Fractional.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> Fractional -> S -> S] *)
Definition absorb := \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} (f : Fractional)
  (s : S) .
  match f with
  | Fractional.DEC d => Literal.DEC.Fractional.hash.absorb d (Hasher.absorb false s)
  | Fractional.HEX h => Literal.HEX.Fractional.hash.absorb h (Hasher.absorb true s)
  end.

End hash. (* Literal.Fractional.hash *)

Module Law. (* Literal.Fractional.Law *)

Module equality. (* Literal.Fractional.Law.equality *)

(* Literal.Fractional.Law.equality.reflection *)
Theorem reflection
  : \forall (f1 : Fractional) (f2 : Fractional), equal_to f1 f2 = true \Biconditional f1 = f2.
Proof.
  intros f1 f2.
  divide et impera.
  - intro e.
    match &f1 with | d1 | h1 end; match &f2 with | d2 | h2 end; simpl &e.
    + leibniz (modus aequans (Literal.DEC.Fractional.Law.equality.reflection &d1 &d2), &e) in |- *.
      quod idem est.
    + ex &e quodlibet.
    + ex &e quodlibet.
    + leibniz (modus aequans (Literal.HEX.Fractional.Law.equality.reflection &h1 &h2), &e) in |- *.
      quod idem est.
  - intro e.
    leibniz (symm &e) in |- *.
    rm &e.
    match &f1 with | d1 | h1 end; simpl.
    + ipso
        (modus aequans (Literal.DEC.Fractional.Law.equality.reflection &d1 &d1),
          (Identity.reflexivity &d1)).
    + ipso
        (modus aequans (Literal.HEX.Fractional.Law.equality.reflection &h1 &h1),
          (Identity.reflexivity &h1)).
Qed.

End equality. (* Literal.Fractional.Law.equality *)

End Law. (* Literal.Fractional.Law *)

#[export]
Instance Fractional_comparable
  : Comparable T :=
  {| Setoid.Decidable.equal_to := equal_to
   ; Setoid.Decidable.reflection := Literal.Fractional.Law.equality.reflection |}.

#[export]
Instance Fractional_hash
  : Hash T :=
  {| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

End Fractional. (* Literal.Fractional *)

#[export]
Abbreviation Fractional := Fractional.T.

Module Byte. (* Literal.Byte *)

(* A byte of a string literal, as the plugin behind [String Notation] hands
 * the literal over: its UTF-8 bytes, each found by constructor position, so
 * the type has one argument-free constructor per value, [x00] to [xff] in
 * code order. It is written [0x41%literal_byte].
 *)
(* Literal.Byte.T *)
Inductive T : \Universe :=
  | x00 : T
  | x01 : T
  | x02 : T
  | x03 : T
  | x04 : T
  | x05 : T
  | x06 : T
  | x07 : T
  | x08 : T
  | x09 : T
  | x0a : T
  | x0b : T
  | x0c : T
  | x0d : T
  | x0e : T
  | x0f : T
  | x10 : T
  | x11 : T
  | x12 : T
  | x13 : T
  | x14 : T
  | x15 : T
  | x16 : T
  | x17 : T
  | x18 : T
  | x19 : T
  | x1a : T
  | x1b : T
  | x1c : T
  | x1d : T
  | x1e : T
  | x1f : T
  | x20 : T
  | x21 : T
  | x22 : T
  | x23 : T
  | x24 : T
  | x25 : T
  | x26 : T
  | x27 : T
  | x28 : T
  | x29 : T
  | x2a : T
  | x2b : T
  | x2c : T
  | x2d : T
  | x2e : T
  | x2f : T
  | x30 : T
  | x31 : T
  | x32 : T
  | x33 : T
  | x34 : T
  | x35 : T
  | x36 : T
  | x37 : T
  | x38 : T
  | x39 : T
  | x3a : T
  | x3b : T
  | x3c : T
  | x3d : T
  | x3e : T
  | x3f : T
  | x40 : T
  | x41 : T
  | x42 : T
  | x43 : T
  | x44 : T
  | x45 : T
  | x46 : T
  | x47 : T
  | x48 : T
  | x49 : T
  | x4a : T
  | x4b : T
  | x4c : T
  | x4d : T
  | x4e : T
  | x4f : T
  | x50 : T
  | x51 : T
  | x52 : T
  | x53 : T
  | x54 : T
  | x55 : T
  | x56 : T
  | x57 : T
  | x58 : T
  | x59 : T
  | x5a : T
  | x5b : T
  | x5c : T
  | x5d : T
  | x5e : T
  | x5f : T
  | x60 : T
  | x61 : T
  | x62 : T
  | x63 : T
  | x64 : T
  | x65 : T
  | x66 : T
  | x67 : T
  | x68 : T
  | x69 : T
  | x6a : T
  | x6b : T
  | x6c : T
  | x6d : T
  | x6e : T
  | x6f : T
  | x70 : T
  | x71 : T
  | x72 : T
  | x73 : T
  | x74 : T
  | x75 : T
  | x76 : T
  | x77 : T
  | x78 : T
  | x79 : T
  | x7a : T
  | x7b : T
  | x7c : T
  | x7d : T
  | x7e : T
  | x7f : T
  | x80 : T
  | x81 : T
  | x82 : T
  | x83 : T
  | x84 : T
  | x85 : T
  | x86 : T
  | x87 : T
  | x88 : T
  | x89 : T
  | x8a : T
  | x8b : T
  | x8c : T
  | x8d : T
  | x8e : T
  | x8f : T
  | x90 : T
  | x91 : T
  | x92 : T
  | x93 : T
  | x94 : T
  | x95 : T
  | x96 : T
  | x97 : T
  | x98 : T
  | x99 : T
  | x9a : T
  | x9b : T
  | x9c : T
  | x9d : T
  | x9e : T
  | x9f : T
  | xa0 : T
  | xa1 : T
  | xa2 : T
  | xa3 : T
  | xa4 : T
  | xa5 : T
  | xa6 : T
  | xa7 : T
  | xa8 : T
  | xa9 : T
  | xaa : T
  | xab : T
  | xac : T
  | xad : T
  | xae : T
  | xaf : T
  | xb0 : T
  | xb1 : T
  | xb2 : T
  | xb3 : T
  | xb4 : T
  | xb5 : T
  | xb6 : T
  | xb7 : T
  | xb8 : T
  | xb9 : T
  | xba : T
  | xbb : T
  | xbc : T
  | xbd : T
  | xbe : T
  | xbf : T
  | xc0 : T
  | xc1 : T
  | xc2 : T
  | xc3 : T
  | xc4 : T
  | xc5 : T
  | xc6 : T
  | xc7 : T
  | xc8 : T
  | xc9 : T
  | xca : T
  | xcb : T
  | xcc : T
  | xcd : T
  | xce : T
  | xcf : T
  | xd0 : T
  | xd1 : T
  | xd2 : T
  | xd3 : T
  | xd4 : T
  | xd5 : T
  | xd6 : T
  | xd7 : T
  | xd8 : T
  | xd9 : T
  | xda : T
  | xdb : T
  | xdc : T
  | xdd : T
  | xde : T
  | xdf : T
  | xe0 : T
  | xe1 : T
  | xe2 : T
  | xe3 : T
  | xe4 : T
  | xe5 : T
  | xe6 : T
  | xe7 : T
  | xe8 : T
  | xe9 : T
  | xea : T
  | xeb : T
  | xec : T
  | xed : T
  | xee : T
  | xef : T
  | xf0 : T
  | xf1 : T
  | xf2 : T
  | xf3 : T
  | xf4 : T
  | xf5 : T
  | xf6 : T
  | xf7 : T
  | xf8 : T
  | xf9 : T
  | xfa : T
  | xfb : T
  | xfc : T
  | xfd : T
  | xfe : T
  | xff : T.

#[export]
Abbreviation Byte := T.

(* The two hexadecimal digits of [b], the most significant first. *)
#[export]
Instance Literal_Byte_into_literal_hex_unsigned
  : Byte \Into Literal.HEX.Unsigned :=
  {| Into.into :=
      \fun (b : Byte) .
        match b with
        | x00 => Literal.HEX.Unsigned.Zero (Literal.HEX.Unsigned.Zero Literal.HEX.Unsigned.End)
        | x01 => Literal.HEX.Unsigned.Zero (Literal.HEX.Unsigned.One Literal.HEX.Unsigned.End)
        | x02 => Literal.HEX.Unsigned.Zero (Literal.HEX.Unsigned.Two Literal.HEX.Unsigned.End)
        | x03 => Literal.HEX.Unsigned.Zero (Literal.HEX.Unsigned.Three Literal.HEX.Unsigned.End)
        | x04 => Literal.HEX.Unsigned.Zero (Literal.HEX.Unsigned.Four Literal.HEX.Unsigned.End)
        | x05 => Literal.HEX.Unsigned.Zero (Literal.HEX.Unsigned.Five Literal.HEX.Unsigned.End)
        | x06 => Literal.HEX.Unsigned.Zero (Literal.HEX.Unsigned.Six Literal.HEX.Unsigned.End)
        | x07 => Literal.HEX.Unsigned.Zero (Literal.HEX.Unsigned.Seven Literal.HEX.Unsigned.End)
        | x08 => Literal.HEX.Unsigned.Zero (Literal.HEX.Unsigned.Eight Literal.HEX.Unsigned.End)
        | x09 => Literal.HEX.Unsigned.Zero (Literal.HEX.Unsigned.Nine Literal.HEX.Unsigned.End)
        | x0a => Literal.HEX.Unsigned.Zero (Literal.HEX.Unsigned.Ten Literal.HEX.Unsigned.End)
        | x0b => Literal.HEX.Unsigned.Zero (Literal.HEX.Unsigned.Eleven Literal.HEX.Unsigned.End)
        | x0c => Literal.HEX.Unsigned.Zero (Literal.HEX.Unsigned.Twelve Literal.HEX.Unsigned.End)
        | x0d => Literal.HEX.Unsigned.Zero (Literal.HEX.Unsigned.Thirteen Literal.HEX.Unsigned.End)
        | x0e => Literal.HEX.Unsigned.Zero (Literal.HEX.Unsigned.Fourteen Literal.HEX.Unsigned.End)
        | x0f => Literal.HEX.Unsigned.Zero (Literal.HEX.Unsigned.Fifteen Literal.HEX.Unsigned.End)
        | x10 => Literal.HEX.Unsigned.One (Literal.HEX.Unsigned.Zero Literal.HEX.Unsigned.End)
        | x11 => Literal.HEX.Unsigned.One (Literal.HEX.Unsigned.One Literal.HEX.Unsigned.End)
        | x12 => Literal.HEX.Unsigned.One (Literal.HEX.Unsigned.Two Literal.HEX.Unsigned.End)
        | x13 => Literal.HEX.Unsigned.One (Literal.HEX.Unsigned.Three Literal.HEX.Unsigned.End)
        | x14 => Literal.HEX.Unsigned.One (Literal.HEX.Unsigned.Four Literal.HEX.Unsigned.End)
        | x15 => Literal.HEX.Unsigned.One (Literal.HEX.Unsigned.Five Literal.HEX.Unsigned.End)
        | x16 => Literal.HEX.Unsigned.One (Literal.HEX.Unsigned.Six Literal.HEX.Unsigned.End)
        | x17 => Literal.HEX.Unsigned.One (Literal.HEX.Unsigned.Seven Literal.HEX.Unsigned.End)
        | x18 => Literal.HEX.Unsigned.One (Literal.HEX.Unsigned.Eight Literal.HEX.Unsigned.End)
        | x19 => Literal.HEX.Unsigned.One (Literal.HEX.Unsigned.Nine Literal.HEX.Unsigned.End)
        | x1a => Literal.HEX.Unsigned.One (Literal.HEX.Unsigned.Ten Literal.HEX.Unsigned.End)
        | x1b => Literal.HEX.Unsigned.One (Literal.HEX.Unsigned.Eleven Literal.HEX.Unsigned.End)
        | x1c => Literal.HEX.Unsigned.One (Literal.HEX.Unsigned.Twelve Literal.HEX.Unsigned.End)
        | x1d => Literal.HEX.Unsigned.One (Literal.HEX.Unsigned.Thirteen Literal.HEX.Unsigned.End)
        | x1e => Literal.HEX.Unsigned.One (Literal.HEX.Unsigned.Fourteen Literal.HEX.Unsigned.End)
        | x1f => Literal.HEX.Unsigned.One (Literal.HEX.Unsigned.Fifteen Literal.HEX.Unsigned.End)
        | x20 => Literal.HEX.Unsigned.Two (Literal.HEX.Unsigned.Zero Literal.HEX.Unsigned.End)
        | x21 => Literal.HEX.Unsigned.Two (Literal.HEX.Unsigned.One Literal.HEX.Unsigned.End)
        | x22 => Literal.HEX.Unsigned.Two (Literal.HEX.Unsigned.Two Literal.HEX.Unsigned.End)
        | x23 => Literal.HEX.Unsigned.Two (Literal.HEX.Unsigned.Three Literal.HEX.Unsigned.End)
        | x24 => Literal.HEX.Unsigned.Two (Literal.HEX.Unsigned.Four Literal.HEX.Unsigned.End)
        | x25 => Literal.HEX.Unsigned.Two (Literal.HEX.Unsigned.Five Literal.HEX.Unsigned.End)
        | x26 => Literal.HEX.Unsigned.Two (Literal.HEX.Unsigned.Six Literal.HEX.Unsigned.End)
        | x27 => Literal.HEX.Unsigned.Two (Literal.HEX.Unsigned.Seven Literal.HEX.Unsigned.End)
        | x28 => Literal.HEX.Unsigned.Two (Literal.HEX.Unsigned.Eight Literal.HEX.Unsigned.End)
        | x29 => Literal.HEX.Unsigned.Two (Literal.HEX.Unsigned.Nine Literal.HEX.Unsigned.End)
        | x2a => Literal.HEX.Unsigned.Two (Literal.HEX.Unsigned.Ten Literal.HEX.Unsigned.End)
        | x2b => Literal.HEX.Unsigned.Two (Literal.HEX.Unsigned.Eleven Literal.HEX.Unsigned.End)
        | x2c => Literal.HEX.Unsigned.Two (Literal.HEX.Unsigned.Twelve Literal.HEX.Unsigned.End)
        | x2d => Literal.HEX.Unsigned.Two (Literal.HEX.Unsigned.Thirteen Literal.HEX.Unsigned.End)
        | x2e => Literal.HEX.Unsigned.Two (Literal.HEX.Unsigned.Fourteen Literal.HEX.Unsigned.End)
        | x2f => Literal.HEX.Unsigned.Two (Literal.HEX.Unsigned.Fifteen Literal.HEX.Unsigned.End)
        | x30 => Literal.HEX.Unsigned.Three (Literal.HEX.Unsigned.Zero Literal.HEX.Unsigned.End)
        | x31 => Literal.HEX.Unsigned.Three (Literal.HEX.Unsigned.One Literal.HEX.Unsigned.End)
        | x32 => Literal.HEX.Unsigned.Three (Literal.HEX.Unsigned.Two Literal.HEX.Unsigned.End)
        | x33 => Literal.HEX.Unsigned.Three (Literal.HEX.Unsigned.Three Literal.HEX.Unsigned.End)
        | x34 => Literal.HEX.Unsigned.Three (Literal.HEX.Unsigned.Four Literal.HEX.Unsigned.End)
        | x35 => Literal.HEX.Unsigned.Three (Literal.HEX.Unsigned.Five Literal.HEX.Unsigned.End)
        | x36 => Literal.HEX.Unsigned.Three (Literal.HEX.Unsigned.Six Literal.HEX.Unsigned.End)
        | x37 => Literal.HEX.Unsigned.Three (Literal.HEX.Unsigned.Seven Literal.HEX.Unsigned.End)
        | x38 => Literal.HEX.Unsigned.Three (Literal.HEX.Unsigned.Eight Literal.HEX.Unsigned.End)
        | x39 => Literal.HEX.Unsigned.Three (Literal.HEX.Unsigned.Nine Literal.HEX.Unsigned.End)
        | x3a => Literal.HEX.Unsigned.Three (Literal.HEX.Unsigned.Ten Literal.HEX.Unsigned.End)
        | x3b => Literal.HEX.Unsigned.Three (Literal.HEX.Unsigned.Eleven Literal.HEX.Unsigned.End)
        | x3c => Literal.HEX.Unsigned.Three (Literal.HEX.Unsigned.Twelve Literal.HEX.Unsigned.End)
        | x3d => Literal.HEX.Unsigned.Three (Literal.HEX.Unsigned.Thirteen Literal.HEX.Unsigned.End)
        | x3e => Literal.HEX.Unsigned.Three (Literal.HEX.Unsigned.Fourteen Literal.HEX.Unsigned.End)
        | x3f => Literal.HEX.Unsigned.Three (Literal.HEX.Unsigned.Fifteen Literal.HEX.Unsigned.End)
        | x40 => Literal.HEX.Unsigned.Four (Literal.HEX.Unsigned.Zero Literal.HEX.Unsigned.End)
        | x41 => Literal.HEX.Unsigned.Four (Literal.HEX.Unsigned.One Literal.HEX.Unsigned.End)
        | x42 => Literal.HEX.Unsigned.Four (Literal.HEX.Unsigned.Two Literal.HEX.Unsigned.End)
        | x43 => Literal.HEX.Unsigned.Four (Literal.HEX.Unsigned.Three Literal.HEX.Unsigned.End)
        | x44 => Literal.HEX.Unsigned.Four (Literal.HEX.Unsigned.Four Literal.HEX.Unsigned.End)
        | x45 => Literal.HEX.Unsigned.Four (Literal.HEX.Unsigned.Five Literal.HEX.Unsigned.End)
        | x46 => Literal.HEX.Unsigned.Four (Literal.HEX.Unsigned.Six Literal.HEX.Unsigned.End)
        | x47 => Literal.HEX.Unsigned.Four (Literal.HEX.Unsigned.Seven Literal.HEX.Unsigned.End)
        | x48 => Literal.HEX.Unsigned.Four (Literal.HEX.Unsigned.Eight Literal.HEX.Unsigned.End)
        | x49 => Literal.HEX.Unsigned.Four (Literal.HEX.Unsigned.Nine Literal.HEX.Unsigned.End)
        | x4a => Literal.HEX.Unsigned.Four (Literal.HEX.Unsigned.Ten Literal.HEX.Unsigned.End)
        | x4b => Literal.HEX.Unsigned.Four (Literal.HEX.Unsigned.Eleven Literal.HEX.Unsigned.End)
        | x4c => Literal.HEX.Unsigned.Four (Literal.HEX.Unsigned.Twelve Literal.HEX.Unsigned.End)
        | x4d => Literal.HEX.Unsigned.Four (Literal.HEX.Unsigned.Thirteen Literal.HEX.Unsigned.End)
        | x4e => Literal.HEX.Unsigned.Four (Literal.HEX.Unsigned.Fourteen Literal.HEX.Unsigned.End)
        | x4f => Literal.HEX.Unsigned.Four (Literal.HEX.Unsigned.Fifteen Literal.HEX.Unsigned.End)
        | x50 => Literal.HEX.Unsigned.Five (Literal.HEX.Unsigned.Zero Literal.HEX.Unsigned.End)
        | x51 => Literal.HEX.Unsigned.Five (Literal.HEX.Unsigned.One Literal.HEX.Unsigned.End)
        | x52 => Literal.HEX.Unsigned.Five (Literal.HEX.Unsigned.Two Literal.HEX.Unsigned.End)
        | x53 => Literal.HEX.Unsigned.Five (Literal.HEX.Unsigned.Three Literal.HEX.Unsigned.End)
        | x54 => Literal.HEX.Unsigned.Five (Literal.HEX.Unsigned.Four Literal.HEX.Unsigned.End)
        | x55 => Literal.HEX.Unsigned.Five (Literal.HEX.Unsigned.Five Literal.HEX.Unsigned.End)
        | x56 => Literal.HEX.Unsigned.Five (Literal.HEX.Unsigned.Six Literal.HEX.Unsigned.End)
        | x57 => Literal.HEX.Unsigned.Five (Literal.HEX.Unsigned.Seven Literal.HEX.Unsigned.End)
        | x58 => Literal.HEX.Unsigned.Five (Literal.HEX.Unsigned.Eight Literal.HEX.Unsigned.End)
        | x59 => Literal.HEX.Unsigned.Five (Literal.HEX.Unsigned.Nine Literal.HEX.Unsigned.End)
        | x5a => Literal.HEX.Unsigned.Five (Literal.HEX.Unsigned.Ten Literal.HEX.Unsigned.End)
        | x5b => Literal.HEX.Unsigned.Five (Literal.HEX.Unsigned.Eleven Literal.HEX.Unsigned.End)
        | x5c => Literal.HEX.Unsigned.Five (Literal.HEX.Unsigned.Twelve Literal.HEX.Unsigned.End)
        | x5d => Literal.HEX.Unsigned.Five (Literal.HEX.Unsigned.Thirteen Literal.HEX.Unsigned.End)
        | x5e => Literal.HEX.Unsigned.Five (Literal.HEX.Unsigned.Fourteen Literal.HEX.Unsigned.End)
        | x5f => Literal.HEX.Unsigned.Five (Literal.HEX.Unsigned.Fifteen Literal.HEX.Unsigned.End)
        | x60 => Literal.HEX.Unsigned.Six (Literal.HEX.Unsigned.Zero Literal.HEX.Unsigned.End)
        | x61 => Literal.HEX.Unsigned.Six (Literal.HEX.Unsigned.One Literal.HEX.Unsigned.End)
        | x62 => Literal.HEX.Unsigned.Six (Literal.HEX.Unsigned.Two Literal.HEX.Unsigned.End)
        | x63 => Literal.HEX.Unsigned.Six (Literal.HEX.Unsigned.Three Literal.HEX.Unsigned.End)
        | x64 => Literal.HEX.Unsigned.Six (Literal.HEX.Unsigned.Four Literal.HEX.Unsigned.End)
        | x65 => Literal.HEX.Unsigned.Six (Literal.HEX.Unsigned.Five Literal.HEX.Unsigned.End)
        | x66 => Literal.HEX.Unsigned.Six (Literal.HEX.Unsigned.Six Literal.HEX.Unsigned.End)
        | x67 => Literal.HEX.Unsigned.Six (Literal.HEX.Unsigned.Seven Literal.HEX.Unsigned.End)
        | x68 => Literal.HEX.Unsigned.Six (Literal.HEX.Unsigned.Eight Literal.HEX.Unsigned.End)
        | x69 => Literal.HEX.Unsigned.Six (Literal.HEX.Unsigned.Nine Literal.HEX.Unsigned.End)
        | x6a => Literal.HEX.Unsigned.Six (Literal.HEX.Unsigned.Ten Literal.HEX.Unsigned.End)
        | x6b => Literal.HEX.Unsigned.Six (Literal.HEX.Unsigned.Eleven Literal.HEX.Unsigned.End)
        | x6c => Literal.HEX.Unsigned.Six (Literal.HEX.Unsigned.Twelve Literal.HEX.Unsigned.End)
        | x6d => Literal.HEX.Unsigned.Six (Literal.HEX.Unsigned.Thirteen Literal.HEX.Unsigned.End)
        | x6e => Literal.HEX.Unsigned.Six (Literal.HEX.Unsigned.Fourteen Literal.HEX.Unsigned.End)
        | x6f => Literal.HEX.Unsigned.Six (Literal.HEX.Unsigned.Fifteen Literal.HEX.Unsigned.End)
        | x70 => Literal.HEX.Unsigned.Seven (Literal.HEX.Unsigned.Zero Literal.HEX.Unsigned.End)
        | x71 => Literal.HEX.Unsigned.Seven (Literal.HEX.Unsigned.One Literal.HEX.Unsigned.End)
        | x72 => Literal.HEX.Unsigned.Seven (Literal.HEX.Unsigned.Two Literal.HEX.Unsigned.End)
        | x73 => Literal.HEX.Unsigned.Seven (Literal.HEX.Unsigned.Three Literal.HEX.Unsigned.End)
        | x74 => Literal.HEX.Unsigned.Seven (Literal.HEX.Unsigned.Four Literal.HEX.Unsigned.End)
        | x75 => Literal.HEX.Unsigned.Seven (Literal.HEX.Unsigned.Five Literal.HEX.Unsigned.End)
        | x76 => Literal.HEX.Unsigned.Seven (Literal.HEX.Unsigned.Six Literal.HEX.Unsigned.End)
        | x77 => Literal.HEX.Unsigned.Seven (Literal.HEX.Unsigned.Seven Literal.HEX.Unsigned.End)
        | x78 => Literal.HEX.Unsigned.Seven (Literal.HEX.Unsigned.Eight Literal.HEX.Unsigned.End)
        | x79 => Literal.HEX.Unsigned.Seven (Literal.HEX.Unsigned.Nine Literal.HEX.Unsigned.End)
        | x7a => Literal.HEX.Unsigned.Seven (Literal.HEX.Unsigned.Ten Literal.HEX.Unsigned.End)
        | x7b => Literal.HEX.Unsigned.Seven (Literal.HEX.Unsigned.Eleven Literal.HEX.Unsigned.End)
        | x7c => Literal.HEX.Unsigned.Seven (Literal.HEX.Unsigned.Twelve Literal.HEX.Unsigned.End)
        | x7d => Literal.HEX.Unsigned.Seven (Literal.HEX.Unsigned.Thirteen Literal.HEX.Unsigned.End)
        | x7e => Literal.HEX.Unsigned.Seven (Literal.HEX.Unsigned.Fourteen Literal.HEX.Unsigned.End)
        | x7f => Literal.HEX.Unsigned.Seven (Literal.HEX.Unsigned.Fifteen Literal.HEX.Unsigned.End)
        | x80 => Literal.HEX.Unsigned.Eight (Literal.HEX.Unsigned.Zero Literal.HEX.Unsigned.End)
        | x81 => Literal.HEX.Unsigned.Eight (Literal.HEX.Unsigned.One Literal.HEX.Unsigned.End)
        | x82 => Literal.HEX.Unsigned.Eight (Literal.HEX.Unsigned.Two Literal.HEX.Unsigned.End)
        | x83 => Literal.HEX.Unsigned.Eight (Literal.HEX.Unsigned.Three Literal.HEX.Unsigned.End)
        | x84 => Literal.HEX.Unsigned.Eight (Literal.HEX.Unsigned.Four Literal.HEX.Unsigned.End)
        | x85 => Literal.HEX.Unsigned.Eight (Literal.HEX.Unsigned.Five Literal.HEX.Unsigned.End)
        | x86 => Literal.HEX.Unsigned.Eight (Literal.HEX.Unsigned.Six Literal.HEX.Unsigned.End)
        | x87 => Literal.HEX.Unsigned.Eight (Literal.HEX.Unsigned.Seven Literal.HEX.Unsigned.End)
        | x88 => Literal.HEX.Unsigned.Eight (Literal.HEX.Unsigned.Eight Literal.HEX.Unsigned.End)
        | x89 => Literal.HEX.Unsigned.Eight (Literal.HEX.Unsigned.Nine Literal.HEX.Unsigned.End)
        | x8a => Literal.HEX.Unsigned.Eight (Literal.HEX.Unsigned.Ten Literal.HEX.Unsigned.End)
        | x8b => Literal.HEX.Unsigned.Eight (Literal.HEX.Unsigned.Eleven Literal.HEX.Unsigned.End)
        | x8c => Literal.HEX.Unsigned.Eight (Literal.HEX.Unsigned.Twelve Literal.HEX.Unsigned.End)
        | x8d => Literal.HEX.Unsigned.Eight (Literal.HEX.Unsigned.Thirteen Literal.HEX.Unsigned.End)
        | x8e => Literal.HEX.Unsigned.Eight (Literal.HEX.Unsigned.Fourteen Literal.HEX.Unsigned.End)
        | x8f => Literal.HEX.Unsigned.Eight (Literal.HEX.Unsigned.Fifteen Literal.HEX.Unsigned.End)
        | x90 => Literal.HEX.Unsigned.Nine (Literal.HEX.Unsigned.Zero Literal.HEX.Unsigned.End)
        | x91 => Literal.HEX.Unsigned.Nine (Literal.HEX.Unsigned.One Literal.HEX.Unsigned.End)
        | x92 => Literal.HEX.Unsigned.Nine (Literal.HEX.Unsigned.Two Literal.HEX.Unsigned.End)
        | x93 => Literal.HEX.Unsigned.Nine (Literal.HEX.Unsigned.Three Literal.HEX.Unsigned.End)
        | x94 => Literal.HEX.Unsigned.Nine (Literal.HEX.Unsigned.Four Literal.HEX.Unsigned.End)
        | x95 => Literal.HEX.Unsigned.Nine (Literal.HEX.Unsigned.Five Literal.HEX.Unsigned.End)
        | x96 => Literal.HEX.Unsigned.Nine (Literal.HEX.Unsigned.Six Literal.HEX.Unsigned.End)
        | x97 => Literal.HEX.Unsigned.Nine (Literal.HEX.Unsigned.Seven Literal.HEX.Unsigned.End)
        | x98 => Literal.HEX.Unsigned.Nine (Literal.HEX.Unsigned.Eight Literal.HEX.Unsigned.End)
        | x99 => Literal.HEX.Unsigned.Nine (Literal.HEX.Unsigned.Nine Literal.HEX.Unsigned.End)
        | x9a => Literal.HEX.Unsigned.Nine (Literal.HEX.Unsigned.Ten Literal.HEX.Unsigned.End)
        | x9b => Literal.HEX.Unsigned.Nine (Literal.HEX.Unsigned.Eleven Literal.HEX.Unsigned.End)
        | x9c => Literal.HEX.Unsigned.Nine (Literal.HEX.Unsigned.Twelve Literal.HEX.Unsigned.End)
        | x9d => Literal.HEX.Unsigned.Nine (Literal.HEX.Unsigned.Thirteen Literal.HEX.Unsigned.End)
        | x9e => Literal.HEX.Unsigned.Nine (Literal.HEX.Unsigned.Fourteen Literal.HEX.Unsigned.End)
        | x9f => Literal.HEX.Unsigned.Nine (Literal.HEX.Unsigned.Fifteen Literal.HEX.Unsigned.End)
        | xa0 => Literal.HEX.Unsigned.Ten (Literal.HEX.Unsigned.Zero Literal.HEX.Unsigned.End)
        | xa1 => Literal.HEX.Unsigned.Ten (Literal.HEX.Unsigned.One Literal.HEX.Unsigned.End)
        | xa2 => Literal.HEX.Unsigned.Ten (Literal.HEX.Unsigned.Two Literal.HEX.Unsigned.End)
        | xa3 => Literal.HEX.Unsigned.Ten (Literal.HEX.Unsigned.Three Literal.HEX.Unsigned.End)
        | xa4 => Literal.HEX.Unsigned.Ten (Literal.HEX.Unsigned.Four Literal.HEX.Unsigned.End)
        | xa5 => Literal.HEX.Unsigned.Ten (Literal.HEX.Unsigned.Five Literal.HEX.Unsigned.End)
        | xa6 => Literal.HEX.Unsigned.Ten (Literal.HEX.Unsigned.Six Literal.HEX.Unsigned.End)
        | xa7 => Literal.HEX.Unsigned.Ten (Literal.HEX.Unsigned.Seven Literal.HEX.Unsigned.End)
        | xa8 => Literal.HEX.Unsigned.Ten (Literal.HEX.Unsigned.Eight Literal.HEX.Unsigned.End)
        | xa9 => Literal.HEX.Unsigned.Ten (Literal.HEX.Unsigned.Nine Literal.HEX.Unsigned.End)
        | xaa => Literal.HEX.Unsigned.Ten (Literal.HEX.Unsigned.Ten Literal.HEX.Unsigned.End)
        | xab => Literal.HEX.Unsigned.Ten (Literal.HEX.Unsigned.Eleven Literal.HEX.Unsigned.End)
        | xac => Literal.HEX.Unsigned.Ten (Literal.HEX.Unsigned.Twelve Literal.HEX.Unsigned.End)
        | xad => Literal.HEX.Unsigned.Ten (Literal.HEX.Unsigned.Thirteen Literal.HEX.Unsigned.End)
        | xae => Literal.HEX.Unsigned.Ten (Literal.HEX.Unsigned.Fourteen Literal.HEX.Unsigned.End)
        | xaf => Literal.HEX.Unsigned.Ten (Literal.HEX.Unsigned.Fifteen Literal.HEX.Unsigned.End)
        | xb0 => Literal.HEX.Unsigned.Eleven (Literal.HEX.Unsigned.Zero Literal.HEX.Unsigned.End)
        | xb1 => Literal.HEX.Unsigned.Eleven (Literal.HEX.Unsigned.One Literal.HEX.Unsigned.End)
        | xb2 => Literal.HEX.Unsigned.Eleven (Literal.HEX.Unsigned.Two Literal.HEX.Unsigned.End)
        | xb3 => Literal.HEX.Unsigned.Eleven (Literal.HEX.Unsigned.Three Literal.HEX.Unsigned.End)
        | xb4 => Literal.HEX.Unsigned.Eleven (Literal.HEX.Unsigned.Four Literal.HEX.Unsigned.End)
        | xb5 => Literal.HEX.Unsigned.Eleven (Literal.HEX.Unsigned.Five Literal.HEX.Unsigned.End)
        | xb6 => Literal.HEX.Unsigned.Eleven (Literal.HEX.Unsigned.Six Literal.HEX.Unsigned.End)
        | xb7 => Literal.HEX.Unsigned.Eleven (Literal.HEX.Unsigned.Seven Literal.HEX.Unsigned.End)
        | xb8 => Literal.HEX.Unsigned.Eleven (Literal.HEX.Unsigned.Eight Literal.HEX.Unsigned.End)
        | xb9 => Literal.HEX.Unsigned.Eleven (Literal.HEX.Unsigned.Nine Literal.HEX.Unsigned.End)
        | xba => Literal.HEX.Unsigned.Eleven (Literal.HEX.Unsigned.Ten Literal.HEX.Unsigned.End)
        | xbb => Literal.HEX.Unsigned.Eleven (Literal.HEX.Unsigned.Eleven Literal.HEX.Unsigned.End)
        | xbc => Literal.HEX.Unsigned.Eleven (Literal.HEX.Unsigned.Twelve Literal.HEX.Unsigned.End)
        | xbd => Literal.HEX.Unsigned.Eleven (Literal.HEX.Unsigned.Thirteen Literal.HEX.Unsigned.End)
        | xbe => Literal.HEX.Unsigned.Eleven (Literal.HEX.Unsigned.Fourteen Literal.HEX.Unsigned.End)
        | xbf => Literal.HEX.Unsigned.Eleven (Literal.HEX.Unsigned.Fifteen Literal.HEX.Unsigned.End)
        | xc0 => Literal.HEX.Unsigned.Twelve (Literal.HEX.Unsigned.Zero Literal.HEX.Unsigned.End)
        | xc1 => Literal.HEX.Unsigned.Twelve (Literal.HEX.Unsigned.One Literal.HEX.Unsigned.End)
        | xc2 => Literal.HEX.Unsigned.Twelve (Literal.HEX.Unsigned.Two Literal.HEX.Unsigned.End)
        | xc3 => Literal.HEX.Unsigned.Twelve (Literal.HEX.Unsigned.Three Literal.HEX.Unsigned.End)
        | xc4 => Literal.HEX.Unsigned.Twelve (Literal.HEX.Unsigned.Four Literal.HEX.Unsigned.End)
        | xc5 => Literal.HEX.Unsigned.Twelve (Literal.HEX.Unsigned.Five Literal.HEX.Unsigned.End)
        | xc6 => Literal.HEX.Unsigned.Twelve (Literal.HEX.Unsigned.Six Literal.HEX.Unsigned.End)
        | xc7 => Literal.HEX.Unsigned.Twelve (Literal.HEX.Unsigned.Seven Literal.HEX.Unsigned.End)
        | xc8 => Literal.HEX.Unsigned.Twelve (Literal.HEX.Unsigned.Eight Literal.HEX.Unsigned.End)
        | xc9 => Literal.HEX.Unsigned.Twelve (Literal.HEX.Unsigned.Nine Literal.HEX.Unsigned.End)
        | xca => Literal.HEX.Unsigned.Twelve (Literal.HEX.Unsigned.Ten Literal.HEX.Unsigned.End)
        | xcb => Literal.HEX.Unsigned.Twelve (Literal.HEX.Unsigned.Eleven Literal.HEX.Unsigned.End)
        | xcc => Literal.HEX.Unsigned.Twelve (Literal.HEX.Unsigned.Twelve Literal.HEX.Unsigned.End)
        | xcd => Literal.HEX.Unsigned.Twelve (Literal.HEX.Unsigned.Thirteen Literal.HEX.Unsigned.End)
        | xce => Literal.HEX.Unsigned.Twelve (Literal.HEX.Unsigned.Fourteen Literal.HEX.Unsigned.End)
        | xcf => Literal.HEX.Unsigned.Twelve (Literal.HEX.Unsigned.Fifteen Literal.HEX.Unsigned.End)
        | xd0 => Literal.HEX.Unsigned.Thirteen (Literal.HEX.Unsigned.Zero Literal.HEX.Unsigned.End)
        | xd1 => Literal.HEX.Unsigned.Thirteen (Literal.HEX.Unsigned.One Literal.HEX.Unsigned.End)
        | xd2 => Literal.HEX.Unsigned.Thirteen (Literal.HEX.Unsigned.Two Literal.HEX.Unsigned.End)
        | xd3 => Literal.HEX.Unsigned.Thirteen (Literal.HEX.Unsigned.Three Literal.HEX.Unsigned.End)
        | xd4 => Literal.HEX.Unsigned.Thirteen (Literal.HEX.Unsigned.Four Literal.HEX.Unsigned.End)
        | xd5 => Literal.HEX.Unsigned.Thirteen (Literal.HEX.Unsigned.Five Literal.HEX.Unsigned.End)
        | xd6 => Literal.HEX.Unsigned.Thirteen (Literal.HEX.Unsigned.Six Literal.HEX.Unsigned.End)
        | xd7 => Literal.HEX.Unsigned.Thirteen (Literal.HEX.Unsigned.Seven Literal.HEX.Unsigned.End)
        | xd8 => Literal.HEX.Unsigned.Thirteen (Literal.HEX.Unsigned.Eight Literal.HEX.Unsigned.End)
        | xd9 => Literal.HEX.Unsigned.Thirteen (Literal.HEX.Unsigned.Nine Literal.HEX.Unsigned.End)
        | xda => Literal.HEX.Unsigned.Thirteen (Literal.HEX.Unsigned.Ten Literal.HEX.Unsigned.End)
        | xdb => Literal.HEX.Unsigned.Thirteen (Literal.HEX.Unsigned.Eleven Literal.HEX.Unsigned.End)
        | xdc => Literal.HEX.Unsigned.Thirteen (Literal.HEX.Unsigned.Twelve Literal.HEX.Unsigned.End)
        | xdd => Literal.HEX.Unsigned.Thirteen (Literal.HEX.Unsigned.Thirteen Literal.HEX.Unsigned.End)
        | xde => Literal.HEX.Unsigned.Thirteen (Literal.HEX.Unsigned.Fourteen Literal.HEX.Unsigned.End)
        | xdf => Literal.HEX.Unsigned.Thirteen (Literal.HEX.Unsigned.Fifteen Literal.HEX.Unsigned.End)
        | xe0 => Literal.HEX.Unsigned.Fourteen (Literal.HEX.Unsigned.Zero Literal.HEX.Unsigned.End)
        | xe1 => Literal.HEX.Unsigned.Fourteen (Literal.HEX.Unsigned.One Literal.HEX.Unsigned.End)
        | xe2 => Literal.HEX.Unsigned.Fourteen (Literal.HEX.Unsigned.Two Literal.HEX.Unsigned.End)
        | xe3 => Literal.HEX.Unsigned.Fourteen (Literal.HEX.Unsigned.Three Literal.HEX.Unsigned.End)
        | xe4 => Literal.HEX.Unsigned.Fourteen (Literal.HEX.Unsigned.Four Literal.HEX.Unsigned.End)
        | xe5 => Literal.HEX.Unsigned.Fourteen (Literal.HEX.Unsigned.Five Literal.HEX.Unsigned.End)
        | xe6 => Literal.HEX.Unsigned.Fourteen (Literal.HEX.Unsigned.Six Literal.HEX.Unsigned.End)
        | xe7 => Literal.HEX.Unsigned.Fourteen (Literal.HEX.Unsigned.Seven Literal.HEX.Unsigned.End)
        | xe8 => Literal.HEX.Unsigned.Fourteen (Literal.HEX.Unsigned.Eight Literal.HEX.Unsigned.End)
        | xe9 => Literal.HEX.Unsigned.Fourteen (Literal.HEX.Unsigned.Nine Literal.HEX.Unsigned.End)
        | xea => Literal.HEX.Unsigned.Fourteen (Literal.HEX.Unsigned.Ten Literal.HEX.Unsigned.End)
        | xeb => Literal.HEX.Unsigned.Fourteen (Literal.HEX.Unsigned.Eleven Literal.HEX.Unsigned.End)
        | xec => Literal.HEX.Unsigned.Fourteen (Literal.HEX.Unsigned.Twelve Literal.HEX.Unsigned.End)
        | xed => Literal.HEX.Unsigned.Fourteen (Literal.HEX.Unsigned.Thirteen Literal.HEX.Unsigned.End)
        | xee => Literal.HEX.Unsigned.Fourteen (Literal.HEX.Unsigned.Fourteen Literal.HEX.Unsigned.End)
        | xef => Literal.HEX.Unsigned.Fourteen (Literal.HEX.Unsigned.Fifteen Literal.HEX.Unsigned.End)
        | xf0 => Literal.HEX.Unsigned.Fifteen (Literal.HEX.Unsigned.Zero Literal.HEX.Unsigned.End)
        | xf1 => Literal.HEX.Unsigned.Fifteen (Literal.HEX.Unsigned.One Literal.HEX.Unsigned.End)
        | xf2 => Literal.HEX.Unsigned.Fifteen (Literal.HEX.Unsigned.Two Literal.HEX.Unsigned.End)
        | xf3 => Literal.HEX.Unsigned.Fifteen (Literal.HEX.Unsigned.Three Literal.HEX.Unsigned.End)
        | xf4 => Literal.HEX.Unsigned.Fifteen (Literal.HEX.Unsigned.Four Literal.HEX.Unsigned.End)
        | xf5 => Literal.HEX.Unsigned.Fifteen (Literal.HEX.Unsigned.Five Literal.HEX.Unsigned.End)
        | xf6 => Literal.HEX.Unsigned.Fifteen (Literal.HEX.Unsigned.Six Literal.HEX.Unsigned.End)
        | xf7 => Literal.HEX.Unsigned.Fifteen (Literal.HEX.Unsigned.Seven Literal.HEX.Unsigned.End)
        | xf8 => Literal.HEX.Unsigned.Fifteen (Literal.HEX.Unsigned.Eight Literal.HEX.Unsigned.End)
        | xf9 => Literal.HEX.Unsigned.Fifteen (Literal.HEX.Unsigned.Nine Literal.HEX.Unsigned.End)
        | xfa => Literal.HEX.Unsigned.Fifteen (Literal.HEX.Unsigned.Ten Literal.HEX.Unsigned.End)
        | xfb => Literal.HEX.Unsigned.Fifteen (Literal.HEX.Unsigned.Eleven Literal.HEX.Unsigned.End)
        | xfc => Literal.HEX.Unsigned.Fifteen (Literal.HEX.Unsigned.Twelve Literal.HEX.Unsigned.End)
        | xfd => Literal.HEX.Unsigned.Fifteen (Literal.HEX.Unsigned.Thirteen Literal.HEX.Unsigned.End)
        | xfe => Literal.HEX.Unsigned.Fifteen (Literal.HEX.Unsigned.Fourteen Literal.HEX.Unsigned.End)
        | xff => Literal.HEX.Unsigned.Fifteen (Literal.HEX.Unsigned.Fifteen Literal.HEX.Unsigned.End)
          end |}.

(* The byte the hexadecimal digits [d] spell, or [None] past two significant digits. *)
#[export]
Instance Literal_HEX_Unsigned_into_option_literal_byte
  : Literal.HEX.Unsigned \Into Option Byte :=
  {| Into.into :=
      \fun (d : Literal.HEX.Unsigned) .
        match Literal.HEX.Unsigned.significant d with
        | Literal.HEX.Unsigned.End => Some x00
        | Literal.HEX.Unsigned.One r =>
            match r with
            | Literal.HEX.Unsigned.End => Some x01
            | Literal.HEX.Unsigned.Zero Literal.HEX.Unsigned.End => Some x10
            | Literal.HEX.Unsigned.One Literal.HEX.Unsigned.End => Some x11
            | Literal.HEX.Unsigned.Two Literal.HEX.Unsigned.End => Some x12
            | Literal.HEX.Unsigned.Three Literal.HEX.Unsigned.End => Some x13
            | Literal.HEX.Unsigned.Four Literal.HEX.Unsigned.End => Some x14
            | Literal.HEX.Unsigned.Five Literal.HEX.Unsigned.End => Some x15
            | Literal.HEX.Unsigned.Six Literal.HEX.Unsigned.End => Some x16
            | Literal.HEX.Unsigned.Seven Literal.HEX.Unsigned.End => Some x17
            | Literal.HEX.Unsigned.Eight Literal.HEX.Unsigned.End => Some x18
            | Literal.HEX.Unsigned.Nine Literal.HEX.Unsigned.End => Some x19
            | Literal.HEX.Unsigned.Ten Literal.HEX.Unsigned.End => Some x1a
            | Literal.HEX.Unsigned.Eleven Literal.HEX.Unsigned.End => Some x1b
            | Literal.HEX.Unsigned.Twelve Literal.HEX.Unsigned.End => Some x1c
            | Literal.HEX.Unsigned.Thirteen Literal.HEX.Unsigned.End => Some x1d
            | Literal.HEX.Unsigned.Fourteen Literal.HEX.Unsigned.End => Some x1e
            | Literal.HEX.Unsigned.Fifteen Literal.HEX.Unsigned.End => Some x1f
            | _ => None
            end
        | Literal.HEX.Unsigned.Two r =>
            match r with
            | Literal.HEX.Unsigned.End => Some x02
            | Literal.HEX.Unsigned.Zero Literal.HEX.Unsigned.End => Some x20
            | Literal.HEX.Unsigned.One Literal.HEX.Unsigned.End => Some x21
            | Literal.HEX.Unsigned.Two Literal.HEX.Unsigned.End => Some x22
            | Literal.HEX.Unsigned.Three Literal.HEX.Unsigned.End => Some x23
            | Literal.HEX.Unsigned.Four Literal.HEX.Unsigned.End => Some x24
            | Literal.HEX.Unsigned.Five Literal.HEX.Unsigned.End => Some x25
            | Literal.HEX.Unsigned.Six Literal.HEX.Unsigned.End => Some x26
            | Literal.HEX.Unsigned.Seven Literal.HEX.Unsigned.End => Some x27
            | Literal.HEX.Unsigned.Eight Literal.HEX.Unsigned.End => Some x28
            | Literal.HEX.Unsigned.Nine Literal.HEX.Unsigned.End => Some x29
            | Literal.HEX.Unsigned.Ten Literal.HEX.Unsigned.End => Some x2a
            | Literal.HEX.Unsigned.Eleven Literal.HEX.Unsigned.End => Some x2b
            | Literal.HEX.Unsigned.Twelve Literal.HEX.Unsigned.End => Some x2c
            | Literal.HEX.Unsigned.Thirteen Literal.HEX.Unsigned.End => Some x2d
            | Literal.HEX.Unsigned.Fourteen Literal.HEX.Unsigned.End => Some x2e
            | Literal.HEX.Unsigned.Fifteen Literal.HEX.Unsigned.End => Some x2f
            | _ => None
            end
        | Literal.HEX.Unsigned.Three r =>
            match r with
            | Literal.HEX.Unsigned.End => Some x03
            | Literal.HEX.Unsigned.Zero Literal.HEX.Unsigned.End => Some x30
            | Literal.HEX.Unsigned.One Literal.HEX.Unsigned.End => Some x31
            | Literal.HEX.Unsigned.Two Literal.HEX.Unsigned.End => Some x32
            | Literal.HEX.Unsigned.Three Literal.HEX.Unsigned.End => Some x33
            | Literal.HEX.Unsigned.Four Literal.HEX.Unsigned.End => Some x34
            | Literal.HEX.Unsigned.Five Literal.HEX.Unsigned.End => Some x35
            | Literal.HEX.Unsigned.Six Literal.HEX.Unsigned.End => Some x36
            | Literal.HEX.Unsigned.Seven Literal.HEX.Unsigned.End => Some x37
            | Literal.HEX.Unsigned.Eight Literal.HEX.Unsigned.End => Some x38
            | Literal.HEX.Unsigned.Nine Literal.HEX.Unsigned.End => Some x39
            | Literal.HEX.Unsigned.Ten Literal.HEX.Unsigned.End => Some x3a
            | Literal.HEX.Unsigned.Eleven Literal.HEX.Unsigned.End => Some x3b
            | Literal.HEX.Unsigned.Twelve Literal.HEX.Unsigned.End => Some x3c
            | Literal.HEX.Unsigned.Thirteen Literal.HEX.Unsigned.End => Some x3d
            | Literal.HEX.Unsigned.Fourteen Literal.HEX.Unsigned.End => Some x3e
            | Literal.HEX.Unsigned.Fifteen Literal.HEX.Unsigned.End => Some x3f
            | _ => None
            end
        | Literal.HEX.Unsigned.Four r =>
            match r with
            | Literal.HEX.Unsigned.End => Some x04
            | Literal.HEX.Unsigned.Zero Literal.HEX.Unsigned.End => Some x40
            | Literal.HEX.Unsigned.One Literal.HEX.Unsigned.End => Some x41
            | Literal.HEX.Unsigned.Two Literal.HEX.Unsigned.End => Some x42
            | Literal.HEX.Unsigned.Three Literal.HEX.Unsigned.End => Some x43
            | Literal.HEX.Unsigned.Four Literal.HEX.Unsigned.End => Some x44
            | Literal.HEX.Unsigned.Five Literal.HEX.Unsigned.End => Some x45
            | Literal.HEX.Unsigned.Six Literal.HEX.Unsigned.End => Some x46
            | Literal.HEX.Unsigned.Seven Literal.HEX.Unsigned.End => Some x47
            | Literal.HEX.Unsigned.Eight Literal.HEX.Unsigned.End => Some x48
            | Literal.HEX.Unsigned.Nine Literal.HEX.Unsigned.End => Some x49
            | Literal.HEX.Unsigned.Ten Literal.HEX.Unsigned.End => Some x4a
            | Literal.HEX.Unsigned.Eleven Literal.HEX.Unsigned.End => Some x4b
            | Literal.HEX.Unsigned.Twelve Literal.HEX.Unsigned.End => Some x4c
            | Literal.HEX.Unsigned.Thirteen Literal.HEX.Unsigned.End => Some x4d
            | Literal.HEX.Unsigned.Fourteen Literal.HEX.Unsigned.End => Some x4e
            | Literal.HEX.Unsigned.Fifteen Literal.HEX.Unsigned.End => Some x4f
            | _ => None
            end
        | Literal.HEX.Unsigned.Five r =>
            match r with
            | Literal.HEX.Unsigned.End => Some x05
            | Literal.HEX.Unsigned.Zero Literal.HEX.Unsigned.End => Some x50
            | Literal.HEX.Unsigned.One Literal.HEX.Unsigned.End => Some x51
            | Literal.HEX.Unsigned.Two Literal.HEX.Unsigned.End => Some x52
            | Literal.HEX.Unsigned.Three Literal.HEX.Unsigned.End => Some x53
            | Literal.HEX.Unsigned.Four Literal.HEX.Unsigned.End => Some x54
            | Literal.HEX.Unsigned.Five Literal.HEX.Unsigned.End => Some x55
            | Literal.HEX.Unsigned.Six Literal.HEX.Unsigned.End => Some x56
            | Literal.HEX.Unsigned.Seven Literal.HEX.Unsigned.End => Some x57
            | Literal.HEX.Unsigned.Eight Literal.HEX.Unsigned.End => Some x58
            | Literal.HEX.Unsigned.Nine Literal.HEX.Unsigned.End => Some x59
            | Literal.HEX.Unsigned.Ten Literal.HEX.Unsigned.End => Some x5a
            | Literal.HEX.Unsigned.Eleven Literal.HEX.Unsigned.End => Some x5b
            | Literal.HEX.Unsigned.Twelve Literal.HEX.Unsigned.End => Some x5c
            | Literal.HEX.Unsigned.Thirteen Literal.HEX.Unsigned.End => Some x5d
            | Literal.HEX.Unsigned.Fourteen Literal.HEX.Unsigned.End => Some x5e
            | Literal.HEX.Unsigned.Fifteen Literal.HEX.Unsigned.End => Some x5f
            | _ => None
            end
        | Literal.HEX.Unsigned.Six r =>
            match r with
            | Literal.HEX.Unsigned.End => Some x06
            | Literal.HEX.Unsigned.Zero Literal.HEX.Unsigned.End => Some x60
            | Literal.HEX.Unsigned.One Literal.HEX.Unsigned.End => Some x61
            | Literal.HEX.Unsigned.Two Literal.HEX.Unsigned.End => Some x62
            | Literal.HEX.Unsigned.Three Literal.HEX.Unsigned.End => Some x63
            | Literal.HEX.Unsigned.Four Literal.HEX.Unsigned.End => Some x64
            | Literal.HEX.Unsigned.Five Literal.HEX.Unsigned.End => Some x65
            | Literal.HEX.Unsigned.Six Literal.HEX.Unsigned.End => Some x66
            | Literal.HEX.Unsigned.Seven Literal.HEX.Unsigned.End => Some x67
            | Literal.HEX.Unsigned.Eight Literal.HEX.Unsigned.End => Some x68
            | Literal.HEX.Unsigned.Nine Literal.HEX.Unsigned.End => Some x69
            | Literal.HEX.Unsigned.Ten Literal.HEX.Unsigned.End => Some x6a
            | Literal.HEX.Unsigned.Eleven Literal.HEX.Unsigned.End => Some x6b
            | Literal.HEX.Unsigned.Twelve Literal.HEX.Unsigned.End => Some x6c
            | Literal.HEX.Unsigned.Thirteen Literal.HEX.Unsigned.End => Some x6d
            | Literal.HEX.Unsigned.Fourteen Literal.HEX.Unsigned.End => Some x6e
            | Literal.HEX.Unsigned.Fifteen Literal.HEX.Unsigned.End => Some x6f
            | _ => None
            end
        | Literal.HEX.Unsigned.Seven r =>
            match r with
            | Literal.HEX.Unsigned.End => Some x07
            | Literal.HEX.Unsigned.Zero Literal.HEX.Unsigned.End => Some x70
            | Literal.HEX.Unsigned.One Literal.HEX.Unsigned.End => Some x71
            | Literal.HEX.Unsigned.Two Literal.HEX.Unsigned.End => Some x72
            | Literal.HEX.Unsigned.Three Literal.HEX.Unsigned.End => Some x73
            | Literal.HEX.Unsigned.Four Literal.HEX.Unsigned.End => Some x74
            | Literal.HEX.Unsigned.Five Literal.HEX.Unsigned.End => Some x75
            | Literal.HEX.Unsigned.Six Literal.HEX.Unsigned.End => Some x76
            | Literal.HEX.Unsigned.Seven Literal.HEX.Unsigned.End => Some x77
            | Literal.HEX.Unsigned.Eight Literal.HEX.Unsigned.End => Some x78
            | Literal.HEX.Unsigned.Nine Literal.HEX.Unsigned.End => Some x79
            | Literal.HEX.Unsigned.Ten Literal.HEX.Unsigned.End => Some x7a
            | Literal.HEX.Unsigned.Eleven Literal.HEX.Unsigned.End => Some x7b
            | Literal.HEX.Unsigned.Twelve Literal.HEX.Unsigned.End => Some x7c
            | Literal.HEX.Unsigned.Thirteen Literal.HEX.Unsigned.End => Some x7d
            | Literal.HEX.Unsigned.Fourteen Literal.HEX.Unsigned.End => Some x7e
            | Literal.HEX.Unsigned.Fifteen Literal.HEX.Unsigned.End => Some x7f
            | _ => None
            end
        | Literal.HEX.Unsigned.Eight r =>
            match r with
            | Literal.HEX.Unsigned.End => Some x08
            | Literal.HEX.Unsigned.Zero Literal.HEX.Unsigned.End => Some x80
            | Literal.HEX.Unsigned.One Literal.HEX.Unsigned.End => Some x81
            | Literal.HEX.Unsigned.Two Literal.HEX.Unsigned.End => Some x82
            | Literal.HEX.Unsigned.Three Literal.HEX.Unsigned.End => Some x83
            | Literal.HEX.Unsigned.Four Literal.HEX.Unsigned.End => Some x84
            | Literal.HEX.Unsigned.Five Literal.HEX.Unsigned.End => Some x85
            | Literal.HEX.Unsigned.Six Literal.HEX.Unsigned.End => Some x86
            | Literal.HEX.Unsigned.Seven Literal.HEX.Unsigned.End => Some x87
            | Literal.HEX.Unsigned.Eight Literal.HEX.Unsigned.End => Some x88
            | Literal.HEX.Unsigned.Nine Literal.HEX.Unsigned.End => Some x89
            | Literal.HEX.Unsigned.Ten Literal.HEX.Unsigned.End => Some x8a
            | Literal.HEX.Unsigned.Eleven Literal.HEX.Unsigned.End => Some x8b
            | Literal.HEX.Unsigned.Twelve Literal.HEX.Unsigned.End => Some x8c
            | Literal.HEX.Unsigned.Thirteen Literal.HEX.Unsigned.End => Some x8d
            | Literal.HEX.Unsigned.Fourteen Literal.HEX.Unsigned.End => Some x8e
            | Literal.HEX.Unsigned.Fifteen Literal.HEX.Unsigned.End => Some x8f
            | _ => None
            end
        | Literal.HEX.Unsigned.Nine r =>
            match r with
            | Literal.HEX.Unsigned.End => Some x09
            | Literal.HEX.Unsigned.Zero Literal.HEX.Unsigned.End => Some x90
            | Literal.HEX.Unsigned.One Literal.HEX.Unsigned.End => Some x91
            | Literal.HEX.Unsigned.Two Literal.HEX.Unsigned.End => Some x92
            | Literal.HEX.Unsigned.Three Literal.HEX.Unsigned.End => Some x93
            | Literal.HEX.Unsigned.Four Literal.HEX.Unsigned.End => Some x94
            | Literal.HEX.Unsigned.Five Literal.HEX.Unsigned.End => Some x95
            | Literal.HEX.Unsigned.Six Literal.HEX.Unsigned.End => Some x96
            | Literal.HEX.Unsigned.Seven Literal.HEX.Unsigned.End => Some x97
            | Literal.HEX.Unsigned.Eight Literal.HEX.Unsigned.End => Some x98
            | Literal.HEX.Unsigned.Nine Literal.HEX.Unsigned.End => Some x99
            | Literal.HEX.Unsigned.Ten Literal.HEX.Unsigned.End => Some x9a
            | Literal.HEX.Unsigned.Eleven Literal.HEX.Unsigned.End => Some x9b
            | Literal.HEX.Unsigned.Twelve Literal.HEX.Unsigned.End => Some x9c
            | Literal.HEX.Unsigned.Thirteen Literal.HEX.Unsigned.End => Some x9d
            | Literal.HEX.Unsigned.Fourteen Literal.HEX.Unsigned.End => Some x9e
            | Literal.HEX.Unsigned.Fifteen Literal.HEX.Unsigned.End => Some x9f
            | _ => None
            end
        | Literal.HEX.Unsigned.Ten r =>
            match r with
            | Literal.HEX.Unsigned.End => Some x0a
            | Literal.HEX.Unsigned.Zero Literal.HEX.Unsigned.End => Some xa0
            | Literal.HEX.Unsigned.One Literal.HEX.Unsigned.End => Some xa1
            | Literal.HEX.Unsigned.Two Literal.HEX.Unsigned.End => Some xa2
            | Literal.HEX.Unsigned.Three Literal.HEX.Unsigned.End => Some xa3
            | Literal.HEX.Unsigned.Four Literal.HEX.Unsigned.End => Some xa4
            | Literal.HEX.Unsigned.Five Literal.HEX.Unsigned.End => Some xa5
            | Literal.HEX.Unsigned.Six Literal.HEX.Unsigned.End => Some xa6
            | Literal.HEX.Unsigned.Seven Literal.HEX.Unsigned.End => Some xa7
            | Literal.HEX.Unsigned.Eight Literal.HEX.Unsigned.End => Some xa8
            | Literal.HEX.Unsigned.Nine Literal.HEX.Unsigned.End => Some xa9
            | Literal.HEX.Unsigned.Ten Literal.HEX.Unsigned.End => Some xaa
            | Literal.HEX.Unsigned.Eleven Literal.HEX.Unsigned.End => Some xab
            | Literal.HEX.Unsigned.Twelve Literal.HEX.Unsigned.End => Some xac
            | Literal.HEX.Unsigned.Thirteen Literal.HEX.Unsigned.End => Some xad
            | Literal.HEX.Unsigned.Fourteen Literal.HEX.Unsigned.End => Some xae
            | Literal.HEX.Unsigned.Fifteen Literal.HEX.Unsigned.End => Some xaf
            | _ => None
            end
        | Literal.HEX.Unsigned.Eleven r =>
            match r with
            | Literal.HEX.Unsigned.End => Some x0b
            | Literal.HEX.Unsigned.Zero Literal.HEX.Unsigned.End => Some xb0
            | Literal.HEX.Unsigned.One Literal.HEX.Unsigned.End => Some xb1
            | Literal.HEX.Unsigned.Two Literal.HEX.Unsigned.End => Some xb2
            | Literal.HEX.Unsigned.Three Literal.HEX.Unsigned.End => Some xb3
            | Literal.HEX.Unsigned.Four Literal.HEX.Unsigned.End => Some xb4
            | Literal.HEX.Unsigned.Five Literal.HEX.Unsigned.End => Some xb5
            | Literal.HEX.Unsigned.Six Literal.HEX.Unsigned.End => Some xb6
            | Literal.HEX.Unsigned.Seven Literal.HEX.Unsigned.End => Some xb7
            | Literal.HEX.Unsigned.Eight Literal.HEX.Unsigned.End => Some xb8
            | Literal.HEX.Unsigned.Nine Literal.HEX.Unsigned.End => Some xb9
            | Literal.HEX.Unsigned.Ten Literal.HEX.Unsigned.End => Some xba
            | Literal.HEX.Unsigned.Eleven Literal.HEX.Unsigned.End => Some xbb
            | Literal.HEX.Unsigned.Twelve Literal.HEX.Unsigned.End => Some xbc
            | Literal.HEX.Unsigned.Thirteen Literal.HEX.Unsigned.End => Some xbd
            | Literal.HEX.Unsigned.Fourteen Literal.HEX.Unsigned.End => Some xbe
            | Literal.HEX.Unsigned.Fifteen Literal.HEX.Unsigned.End => Some xbf
            | _ => None
            end
        | Literal.HEX.Unsigned.Twelve r =>
            match r with
            | Literal.HEX.Unsigned.End => Some x0c
            | Literal.HEX.Unsigned.Zero Literal.HEX.Unsigned.End => Some xc0
            | Literal.HEX.Unsigned.One Literal.HEX.Unsigned.End => Some xc1
            | Literal.HEX.Unsigned.Two Literal.HEX.Unsigned.End => Some xc2
            | Literal.HEX.Unsigned.Three Literal.HEX.Unsigned.End => Some xc3
            | Literal.HEX.Unsigned.Four Literal.HEX.Unsigned.End => Some xc4
            | Literal.HEX.Unsigned.Five Literal.HEX.Unsigned.End => Some xc5
            | Literal.HEX.Unsigned.Six Literal.HEX.Unsigned.End => Some xc6
            | Literal.HEX.Unsigned.Seven Literal.HEX.Unsigned.End => Some xc7
            | Literal.HEX.Unsigned.Eight Literal.HEX.Unsigned.End => Some xc8
            | Literal.HEX.Unsigned.Nine Literal.HEX.Unsigned.End => Some xc9
            | Literal.HEX.Unsigned.Ten Literal.HEX.Unsigned.End => Some xca
            | Literal.HEX.Unsigned.Eleven Literal.HEX.Unsigned.End => Some xcb
            | Literal.HEX.Unsigned.Twelve Literal.HEX.Unsigned.End => Some xcc
            | Literal.HEX.Unsigned.Thirteen Literal.HEX.Unsigned.End => Some xcd
            | Literal.HEX.Unsigned.Fourteen Literal.HEX.Unsigned.End => Some xce
            | Literal.HEX.Unsigned.Fifteen Literal.HEX.Unsigned.End => Some xcf
            | _ => None
            end
        | Literal.HEX.Unsigned.Thirteen r =>
            match r with
            | Literal.HEX.Unsigned.End => Some x0d
            | Literal.HEX.Unsigned.Zero Literal.HEX.Unsigned.End => Some xd0
            | Literal.HEX.Unsigned.One Literal.HEX.Unsigned.End => Some xd1
            | Literal.HEX.Unsigned.Two Literal.HEX.Unsigned.End => Some xd2
            | Literal.HEX.Unsigned.Three Literal.HEX.Unsigned.End => Some xd3
            | Literal.HEX.Unsigned.Four Literal.HEX.Unsigned.End => Some xd4
            | Literal.HEX.Unsigned.Five Literal.HEX.Unsigned.End => Some xd5
            | Literal.HEX.Unsigned.Six Literal.HEX.Unsigned.End => Some xd6
            | Literal.HEX.Unsigned.Seven Literal.HEX.Unsigned.End => Some xd7
            | Literal.HEX.Unsigned.Eight Literal.HEX.Unsigned.End => Some xd8
            | Literal.HEX.Unsigned.Nine Literal.HEX.Unsigned.End => Some xd9
            | Literal.HEX.Unsigned.Ten Literal.HEX.Unsigned.End => Some xda
            | Literal.HEX.Unsigned.Eleven Literal.HEX.Unsigned.End => Some xdb
            | Literal.HEX.Unsigned.Twelve Literal.HEX.Unsigned.End => Some xdc
            | Literal.HEX.Unsigned.Thirteen Literal.HEX.Unsigned.End => Some xdd
            | Literal.HEX.Unsigned.Fourteen Literal.HEX.Unsigned.End => Some xde
            | Literal.HEX.Unsigned.Fifteen Literal.HEX.Unsigned.End => Some xdf
            | _ => None
            end
        | Literal.HEX.Unsigned.Fourteen r =>
            match r with
            | Literal.HEX.Unsigned.End => Some x0e
            | Literal.HEX.Unsigned.Zero Literal.HEX.Unsigned.End => Some xe0
            | Literal.HEX.Unsigned.One Literal.HEX.Unsigned.End => Some xe1
            | Literal.HEX.Unsigned.Two Literal.HEX.Unsigned.End => Some xe2
            | Literal.HEX.Unsigned.Three Literal.HEX.Unsigned.End => Some xe3
            | Literal.HEX.Unsigned.Four Literal.HEX.Unsigned.End => Some xe4
            | Literal.HEX.Unsigned.Five Literal.HEX.Unsigned.End => Some xe5
            | Literal.HEX.Unsigned.Six Literal.HEX.Unsigned.End => Some xe6
            | Literal.HEX.Unsigned.Seven Literal.HEX.Unsigned.End => Some xe7
            | Literal.HEX.Unsigned.Eight Literal.HEX.Unsigned.End => Some xe8
            | Literal.HEX.Unsigned.Nine Literal.HEX.Unsigned.End => Some xe9
            | Literal.HEX.Unsigned.Ten Literal.HEX.Unsigned.End => Some xea
            | Literal.HEX.Unsigned.Eleven Literal.HEX.Unsigned.End => Some xeb
            | Literal.HEX.Unsigned.Twelve Literal.HEX.Unsigned.End => Some xec
            | Literal.HEX.Unsigned.Thirteen Literal.HEX.Unsigned.End => Some xed
            | Literal.HEX.Unsigned.Fourteen Literal.HEX.Unsigned.End => Some xee
            | Literal.HEX.Unsigned.Fifteen Literal.HEX.Unsigned.End => Some xef
            | _ => None
            end
        | Literal.HEX.Unsigned.Fifteen r =>
            match r with
            | Literal.HEX.Unsigned.End => Some x0f
            | Literal.HEX.Unsigned.Zero Literal.HEX.Unsigned.End => Some xf0
            | Literal.HEX.Unsigned.One Literal.HEX.Unsigned.End => Some xf1
            | Literal.HEX.Unsigned.Two Literal.HEX.Unsigned.End => Some xf2
            | Literal.HEX.Unsigned.Three Literal.HEX.Unsigned.End => Some xf3
            | Literal.HEX.Unsigned.Four Literal.HEX.Unsigned.End => Some xf4
            | Literal.HEX.Unsigned.Five Literal.HEX.Unsigned.End => Some xf5
            | Literal.HEX.Unsigned.Six Literal.HEX.Unsigned.End => Some xf6
            | Literal.HEX.Unsigned.Seven Literal.HEX.Unsigned.End => Some xf7
            | Literal.HEX.Unsigned.Eight Literal.HEX.Unsigned.End => Some xf8
            | Literal.HEX.Unsigned.Nine Literal.HEX.Unsigned.End => Some xf9
            | Literal.HEX.Unsigned.Ten Literal.HEX.Unsigned.End => Some xfa
            | Literal.HEX.Unsigned.Eleven Literal.HEX.Unsigned.End => Some xfb
            | Literal.HEX.Unsigned.Twelve Literal.HEX.Unsigned.End => Some xfc
            | Literal.HEX.Unsigned.Thirteen Literal.HEX.Unsigned.End => Some xfd
            | Literal.HEX.Unsigned.Fourteen Literal.HEX.Unsigned.End => Some xfe
            | Literal.HEX.Unsigned.Fifteen Literal.HEX.Unsigned.End => Some xff
            | _ => None
            end
        | _ => None
          end |}.

Module convert. (* Literal.Byte.convert *)

Module into. (* Literal.Byte.convert.into *)

(* [b] as the literal it is written as. *)
(* Literal.Byte.convert.into.numeral *)
(* [Byte -> Literal.Unsigned] *)
Definition numeral := \fun (b : Byte) . Literal.Unsigned.HEX (b \into Literal.HEX.Unsigned).

End into. (* Literal.Byte.convert.into *)

Module from. (* Literal.Byte.convert.from *)

(* A literal in hexadecimal, read as the byte it spells; a decimal one is
 * refused, since a byte is bits and not a number.
 *)
(* Literal.Byte.convert.from.numeral *)
(* [Literal.Unsigned -> Option Byte] *)
Definition numeral := \fun (u : Literal.Unsigned) .
  match u with
  | Literal.Unsigned.DEC _ => None
  | Literal.Unsigned.HEX d => d \into Option Byte
  end.

End from. (* Literal.Byte.convert.from *)

End convert. (* Literal.Byte.convert *)

(* The same byte. *)
(* Literal.Byte.equal_to *)
(* [Byte -> Byte -> \Bool] *)
Definition equal_to := \fun (b1 : Byte) (b2 : Byte) .
  Literal.HEX.Unsigned.equal_to (b1 \into Literal.HEX.Unsigned) (b2 \into Literal.HEX.Unsigned).

Module hash. (* Literal.Byte.hash *)

(* [b] read into a hasher as its two hexadecimal digits. *)
(* Literal.Byte.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> Byte -> S -> S] *)
Definition absorb := \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} (b : Byte)
  (s : S) .
  Literal.HEX.Unsigned.hash.absorb (b \into Literal.HEX.Unsigned) s.

End hash. (* Literal.Byte.hash *)

Module Law. (* Literal.Byte.Law *)

Module conversion. (* Literal.Byte.Law.conversion *)

Module hex. (* Literal.Byte.Law.conversion.hex *)

(* Literal.Byte.Law.conversion.hex.section *)
Theorem section : \forall (b : Byte), ((b \into Literal.HEX.Unsigned) \into Option Byte) = Some b.
Proof.
  intros b.
  match &b with
  | x00 | x01 | x02 | x03 | x04 | x05 | x06 | x07 | x08 | x09 | x0a | x0b | x0c | x0d | x0e | x0f
  | x10 | x11 | x12 | x13 | x14 | x15 | x16 | x17 | x18 | x19 | x1a | x1b | x1c | x1d | x1e | x1f
  | x20 | x21 | x22 | x23 | x24 | x25 | x26 | x27 | x28 | x29 | x2a | x2b | x2c | x2d | x2e | x2f
  | x30 | x31 | x32 | x33 | x34 | x35 | x36 | x37 | x38 | x39 | x3a | x3b | x3c | x3d | x3e | x3f
  | x40 | x41 | x42 | x43 | x44 | x45 | x46 | x47 | x48 | x49 | x4a | x4b | x4c | x4d | x4e | x4f
  | x50 | x51 | x52 | x53 | x54 | x55 | x56 | x57 | x58 | x59 | x5a | x5b | x5c | x5d | x5e | x5f
  | x60 | x61 | x62 | x63 | x64 | x65 | x66 | x67 | x68 | x69 | x6a | x6b | x6c | x6d | x6e | x6f
  | x70 | x71 | x72 | x73 | x74 | x75 | x76 | x77 | x78 | x79 | x7a | x7b | x7c | x7d | x7e | x7f
  | x80 | x81 | x82 | x83 | x84 | x85 | x86 | x87 | x88 | x89 | x8a | x8b | x8c | x8d | x8e | x8f
  | x90 | x91 | x92 | x93 | x94 | x95 | x96 | x97 | x98 | x99 | x9a | x9b | x9c | x9d | x9e | x9f
  | xa0 | xa1 | xa2 | xa3 | xa4 | xa5 | xa6 | xa7 | xa8 | xa9 | xaa | xab | xac | xad | xae | xaf
  | xb0 | xb1 | xb2 | xb3 | xb4 | xb5 | xb6 | xb7 | xb8 | xb9 | xba | xbb | xbc | xbd | xbe | xbf
  | xc0 | xc1 | xc2 | xc3 | xc4 | xc5 | xc6 | xc7 | xc8 | xc9 | xca | xcb | xcc | xcd | xce | xcf
  | xd0 | xd1 | xd2 | xd3 | xd4 | xd5 | xd6 | xd7 | xd8 | xd9 | xda | xdb | xdc | xdd | xde | xdf
  | xe0 | xe1 | xe2 | xe3 | xe4 | xe5 | xe6 | xe7 | xe8 | xe9 | xea | xeb | xec | xed | xee | xef
  | xf0 | xf1 | xf2 | xf3 | xf4 | xf5 | xf6 | xf7 | xf8 | xf9 | xfa | xfb | xfc | xfd | xfe | xff
  end;
    quod idem est.
Qed.

End hex. (* Literal.Byte.Law.conversion.hex *)

End conversion. (* Literal.Byte.Law.conversion *)

Module equality. (* Literal.Byte.Law.equality *)

(* Literal.Byte.Law.equality.reflection *)
Theorem reflection
  : \forall (b1 : Byte) (b2 : Byte), equal_to b1 b2 = true \Biconditional b1 = b2.
Proof.
  intros b1 b2.
  divide et impera.
  - intro e.
    unfold equal_to in &e.
    let proof same
      := modus aequans
        (Literal.HEX.Unsigned.Law.equality.reflection (&b1 \into Literal.HEX.Unsigned)
          (&b2 \into Literal.HEX.Unsigned)),
        &e.
    congru (\into Option Byte), &same |- f.
    leibniz
      -> (conversion.hex.section &b1),
      -> (conversion.hex.section &b2)
      in &f.
    ipso (Option.Law.some.injectivity &f).
  - intro e.
    leibniz (symm &e) in |- *.
    unfold equal_to in |- *.
    ipso
      (modus aequans
        (Literal.HEX.Unsigned.Law.equality.reflection (&b1 \into Literal.HEX.Unsigned)
          (&b1 \into Literal.HEX.Unsigned)),
        (Identity.reflexivity (&b1 \into Literal.HEX.Unsigned))).
Qed.

End equality. (* Literal.Byte.Law.equality *)

End Law. (* Literal.Byte.Law *)

#[export]
Instance Literal_Byte_comparable
  : Comparable T :=
  {| Setoid.Decidable.equal_to := equal_to
   ; Setoid.Decidable.reflection := Literal.Byte.Law.equality.reflection |}.

#[export]
Instance Literal_Byte_hash
  : Hash T :=
  {| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

End Byte. (* Literal.Byte *)

#[export]
Abbreviation Byte := Byte.T.

End Literal. (* Literal *)

#[export]
Existing Instance Literal.Unsigned.Unsigned_comparable.
#[export]
Existing Instance Literal.Unsigned.Unsigned_hash.
#[export]
Existing Instance Literal.Signed.Signed_comparable.
#[export]
Existing Instance Literal.Signed.Signed_hash.
#[export]
Existing Instance Literal.Fractional.Fractional_comparable.
#[export]
Existing Instance Literal.Fractional.Fractional_hash.
#[export]
Existing Instance Literal.Byte.Literal_Byte_into_literal_hex_unsigned.
#[export]
Existing Instance Literal.Byte.Literal_HEX_Unsigned_into_option_literal_byte.
#[export]
Existing Instance Literal.Byte.Literal_Byte_comparable.
#[export]
Existing Instance Literal.Byte.Literal_Byte_hash.

#[global]
Register Literal.Unsigned               as num.num_uint.type.
#[global]
Register Literal.Signed                 as num.num_int.type.
#[global]
Register Literal.Fractional             as num.number.type.

(* The plugin finds the byte type of a string literal by this name. *)
#[global]
Register Literal.Byte as core.byte.type.

#[global]
Number Notation Literal.Byte Literal.Byte.convert.from.numeral Literal.Byte.convert.into.numeral
  : principia_literal_byte_scope.

#[global]
Bind Scope principia_literal_byte_scope with Literal.Byte.
