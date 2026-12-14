(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Literal.DEC.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.

#[local]
Unset Elimination Schemes.

(* The types a hexadecimal literal, written after [0x], is read into:
 * [Unsigned], [Signed] and [Fractional], shaped as in [Literal.DEC] and fixed
 * by the plugin in the same way. Digits run most significant first: [0x1F] is
 * [One (Fifteen End)].
 *)
Module Literal. (* Literal *)

Module HEX. (* Literal.HEX *)

Module Unsigned. (* Literal.HEX.Unsigned *)

(* Literal.HEX.Unsigned.T *)
Inductive T : \Universe :=
  | End      : T
  | Zero     : T -> T
  | One      : T -> T
  | Two      : T -> T
  | Three    : T -> T
  | Four     : T -> T
  | Five     : T -> T
  | Six      : T -> T
  | Seven    : T -> T
  | Eight    : T -> T
  | Nine     : T -> T
  | Ten      : T -> T
  | Eleven   : T -> T
  | Twelve   : T -> T
  | Thirteen : T -> T
  | Fourteen : T -> T
  | Fifteen  : T -> T.

#[export]
Abbreviation Unsigned := T.

(* The eliminator that [match ... by] takes, written out. *)
(* Literal.HEX.Unsigned.induction *)
Definition induction
  : \forall (P : Unsigned -> \Prop),
      P Unsigned.End ->
      (\forall (d : Unsigned), P d -> P (Unsigned.Zero d)) ->
      (\forall (d : Unsigned), P d -> P (Unsigned.One d)) ->
      (\forall (d : Unsigned), P d -> P (Unsigned.Two d)) ->
      (\forall (d : Unsigned), P d -> P (Unsigned.Three d)) ->
      (\forall (d : Unsigned), P d -> P (Unsigned.Four d)) ->
      (\forall (d : Unsigned), P d -> P (Unsigned.Five d)) ->
      (\forall (d : Unsigned), P d -> P (Unsigned.Six d)) ->
      (\forall (d : Unsigned), P d -> P (Unsigned.Seven d)) ->
      (\forall (d : Unsigned), P d -> P (Unsigned.Eight d)) ->
      (\forall (d : Unsigned), P d -> P (Unsigned.Nine d)) ->
      (\forall (d : Unsigned), P d -> P (Unsigned.Ten d)) ->
      (\forall (d : Unsigned), P d -> P (Unsigned.Eleven d)) ->
      (\forall (d : Unsigned), P d -> P (Unsigned.Twelve d)) ->
      (\forall (d : Unsigned), P d -> P (Unsigned.Thirteen d)) ->
      (\forall (d : Unsigned), P d -> P (Unsigned.Fourteen d)) ->
      (\forall (d : Unsigned), P d -> P (Unsigned.Fifteen d)) ->
      (\forall (d : Unsigned), P d)
  := \fun (P : Unsigned -> \Prop) (base : P Unsigned.End)
      (zero : \forall (d : Unsigned), P d -> P (Unsigned.Zero d))
      (one : \forall (d : Unsigned), P d -> P (Unsigned.One d))
      (two : \forall (d : Unsigned), P d -> P (Unsigned.Two d))
      (three : \forall (d : Unsigned), P d -> P (Unsigned.Three d))
      (four : \forall (d : Unsigned), P d -> P (Unsigned.Four d))
      (five : \forall (d : Unsigned), P d -> P (Unsigned.Five d))
      (six : \forall (d : Unsigned), P d -> P (Unsigned.Six d))
      (seven : \forall (d : Unsigned), P d -> P (Unsigned.Seven d))
      (eight : \forall (d : Unsigned), P d -> P (Unsigned.Eight d))
      (nine : \forall (d : Unsigned), P d -> P (Unsigned.Nine d))
      (ten : \forall (d : Unsigned), P d -> P (Unsigned.Ten d))
      (eleven : \forall (d : Unsigned), P d -> P (Unsigned.Eleven d))
      (twelve : \forall (d : Unsigned), P d -> P (Unsigned.Twelve d))
      (thirteen : \forall (d : Unsigned), P d -> P (Unsigned.Thirteen d))
      (fourteen : \forall (d : Unsigned), P d -> P (Unsigned.Fourteen d))
      (fifteen : \forall (d : Unsigned), P d -> P (Unsigned.Fifteen d)) .
      fix go (d : Unsigned) : P d :=
        match d with
        | Unsigned.End         => base
        | Unsigned.Zero d'     => zero d' (go d')
        | Unsigned.One d'      => one d' (go d')
        | Unsigned.Two d'      => two d' (go d')
        | Unsigned.Three d'    => three d' (go d')
        | Unsigned.Four d'     => four d' (go d')
        | Unsigned.Five d'     => five d' (go d')
        | Unsigned.Six d'      => six d' (go d')
        | Unsigned.Seven d'    => seven d' (go d')
        | Unsigned.Eight d'    => eight d' (go d')
        | Unsigned.Nine d'     => nine d' (go d')
        | Unsigned.Ten d'      => ten d' (go d')
        | Unsigned.Eleven d'   => eleven d' (go d')
        | Unsigned.Twelve d'   => twelve d' (go d')
        | Unsigned.Thirteen d' => thirteen d' (go d')
        | Unsigned.Fourteen d' => fourteen d' (go d')
        | Unsigned.Fifteen d'  => fifteen d' (go d')
        end.

(* The same digits in the same order: [0x0F] and [0xF] differ. *)
(* Literal.HEX.Unsigned.equal_to *)
(* [Unsigned -> Unsigned -> \Bool] *)
Fixpoint equal_to (d1 : Unsigned) (d2 : Unsigned) : \Bool :=
  match d1, d2 with
  | Unsigned.End,          Unsigned.End          => true
  | Unsigned.Zero d1',     Unsigned.Zero d2'     => equal_to d1' d2'
  | Unsigned.One d1',      Unsigned.One d2'      => equal_to d1' d2'
  | Unsigned.Two d1',      Unsigned.Two d2'      => equal_to d1' d2'
  | Unsigned.Three d1',    Unsigned.Three d2'    => equal_to d1' d2'
  | Unsigned.Four d1',     Unsigned.Four d2'     => equal_to d1' d2'
  | Unsigned.Five d1',     Unsigned.Five d2'     => equal_to d1' d2'
  | Unsigned.Six d1',      Unsigned.Six d2'      => equal_to d1' d2'
  | Unsigned.Seven d1',    Unsigned.Seven d2'    => equal_to d1' d2'
  | Unsigned.Eight d1',    Unsigned.Eight d2'    => equal_to d1' d2'
  | Unsigned.Nine d1',     Unsigned.Nine d2'     => equal_to d1' d2'
  | Unsigned.Ten d1',      Unsigned.Ten d2'      => equal_to d1' d2'
  | Unsigned.Eleven d1',   Unsigned.Eleven d2'   => equal_to d1' d2'
  | Unsigned.Twelve d1',   Unsigned.Twelve d2'   => equal_to d1' d2'
  | Unsigned.Thirteen d1', Unsigned.Thirteen d2' => equal_to d1' d2'
  | Unsigned.Fourteen d1', Unsigned.Fourteen d2' => equal_to d1' d2'
  | Unsigned.Fifteen d1',  Unsigned.Fifteen d2'  => equal_to d1' d2'
  | _,                   _                   => false
  end.

(* [d] without the zeros at its front. *)
(* Literal.HEX.Unsigned.significant *)
(* [Unsigned -> Unsigned] *)
Fixpoint significant (d : Unsigned) : Unsigned :=
  match d with
  | Unsigned.Zero d' => significant d'
  | _                => d
  end.

Module hash. (* Literal.HEX.Unsigned.hash *)

(* [d] read into a hasher: each digit, from the first, as a [1] and its four
 * bits by [Literal.DEC.Unsigned.hash.absorb.digit], then a [0], so that the
 * bits of one literal never begin those of another.
 *)
(* Literal.HEX.Unsigned.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> Unsigned -> S -> S] *)
Fixpoint absorb {S : \Universe} {Code : \Universe} {H : Hasher S Code} (d : Unsigned) (s : S) : S :=
  match d with
  | Unsigned.End         => Hasher.absorb false s
  | Unsigned.Zero d'     => absorb d'
    (Literal.DEC.Unsigned.hash.absorb.digit false false false false s)
  | Unsigned.One d'      => absorb d'
    (Literal.DEC.Unsigned.hash.absorb.digit false false false true s)
  | Unsigned.Two d'      => absorb d'
    (Literal.DEC.Unsigned.hash.absorb.digit false false true false s)
  | Unsigned.Three d'    => absorb d'
    (Literal.DEC.Unsigned.hash.absorb.digit false false true true s)
  | Unsigned.Four d'     => absorb d'
    (Literal.DEC.Unsigned.hash.absorb.digit false true false false s)
  | Unsigned.Five d'     => absorb d'
    (Literal.DEC.Unsigned.hash.absorb.digit false true false true s)
  | Unsigned.Six d'      => absorb d'
    (Literal.DEC.Unsigned.hash.absorb.digit false true true false s)
  | Unsigned.Seven d'    => absorb d'
    (Literal.DEC.Unsigned.hash.absorb.digit false true true true s)
  | Unsigned.Eight d'    => absorb d'
    (Literal.DEC.Unsigned.hash.absorb.digit true false false false s)
  | Unsigned.Nine d'     => absorb d'
    (Literal.DEC.Unsigned.hash.absorb.digit true false false true s)
  | Unsigned.Ten d'      => absorb d'
    (Literal.DEC.Unsigned.hash.absorb.digit true false true false s)
  | Unsigned.Eleven d'   => absorb d'
    (Literal.DEC.Unsigned.hash.absorb.digit true false true true s)
  | Unsigned.Twelve d'   => absorb d'
    (Literal.DEC.Unsigned.hash.absorb.digit true true false false s)
  | Unsigned.Thirteen d' => absorb d'
    (Literal.DEC.Unsigned.hash.absorb.digit true true false true s)
  | Unsigned.Fourteen d' => absorb d'
    (Literal.DEC.Unsigned.hash.absorb.digit true true true false s)
  | Unsigned.Fifteen d'  => absorb d' (Literal.DEC.Unsigned.hash.absorb.digit true true true true s)
  end.

End hash. (* Literal.HEX.Unsigned.hash *)

Module Law. (* Literal.HEX.Unsigned.Law *)

Module equality. (* Literal.HEX.Unsigned.Law.equality *)

(* Literal.HEX.Unsigned.Law.equality.reflection *)
Theorem reflection
  : \forall (d1 : Unsigned) (d2 : Unsigned), equal_to d1 d2 = true \Biconditional d1 = d2.
Proof.
  intros d1 d2.
  divide et impera.
  - extro &d2.
    match &d1 with
    | | d1' by IH | d1' by IH | d1' by IH | d1' by IH | d1' by IH | d1' by IH | d1' by IH
    | d1' by IH | d1' by IH | d1' by IH | d1' by IH | d1' by IH | d1' by IH | d1' by IH
    | d1' by IH | d1' by IH
    end by Unsigned.induction.
    + intros d2 e.
      match &d2 with
      | | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2'
      | d2' | d2'
      end; simpl &e.
      * quod idem est.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
    + intros d2 e.
      match &d2 with
      | | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2'
      | d2' | d2'
      end; simpl &e.
      * ex &e quodlibet.
      * leibniz (&IH &d2' &e) in |- *.
        quod idem est.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
    + intros d2 e.
      match &d2 with
      | | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2'
      | d2' | d2'
      end; simpl &e.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * leibniz (&IH &d2' &e) in |- *.
        quod idem est.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
    + intros d2 e.
      match &d2 with
      | | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2'
      | d2' | d2'
      end; simpl &e.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * leibniz (&IH &d2' &e) in |- *.
        quod idem est.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
    + intros d2 e.
      match &d2 with
      | | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2'
      | d2' | d2'
      end; simpl &e.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * leibniz (&IH &d2' &e) in |- *.
        quod idem est.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
    + intros d2 e.
      match &d2 with
      | | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2'
      | d2' | d2'
      end; simpl &e.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * leibniz (&IH &d2' &e) in |- *.
        quod idem est.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
    + intros d2 e.
      match &d2 with
      | | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2'
      | d2' | d2'
      end; simpl &e.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * leibniz (&IH &d2' &e) in |- *.
        quod idem est.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
    + intros d2 e.
      match &d2 with
      | | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2'
      | d2' | d2'
      end; simpl &e.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * leibniz (&IH &d2' &e) in |- *.
        quod idem est.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
    + intros d2 e.
      match &d2 with
      | | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2'
      | d2' | d2'
      end; simpl &e.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * leibniz (&IH &d2' &e) in |- *.
        quod idem est.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
    + intros d2 e.
      match &d2 with
      | | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2'
      | d2' | d2'
      end; simpl &e.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * leibniz (&IH &d2' &e) in |- *.
        quod idem est.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
    + intros d2 e.
      match &d2 with
      | | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2'
      | d2' | d2'
      end; simpl &e.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * leibniz (&IH &d2' &e) in |- *.
        quod idem est.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
    + intros d2 e.
      match &d2 with
      | | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2'
      | d2' | d2'
      end; simpl &e.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * leibniz (&IH &d2' &e) in |- *.
        quod idem est.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
    + intros d2 e.
      match &d2 with
      | | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2'
      | d2' | d2'
      end; simpl &e.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * leibniz (&IH &d2' &e) in |- *.
        quod idem est.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
    + intros d2 e.
      match &d2 with
      | | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2'
      | d2' | d2'
      end; simpl &e.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * leibniz (&IH &d2' &e) in |- *.
        quod idem est.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
    + intros d2 e.
      match &d2 with
      | | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2'
      | d2' | d2'
      end; simpl &e.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * leibniz (&IH &d2' &e) in |- *.
        quod idem est.
      * ex &e quodlibet.
      * ex &e quodlibet.
    + intros d2 e.
      match &d2 with
      | | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2'
      | d2' | d2'
      end; simpl &e.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * leibniz (&IH &d2' &e) in |- *.
        quod idem est.
      * ex &e quodlibet.
    + intros d2 e.
      match &d2 with
      | | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2'
      | d2' | d2'
      end; simpl &e.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * leibniz (&IH &d2' &e) in |- *.
        quod idem est.
  - intro e.
    leibniz (symm &e) in |- *.
    rm &e.
    match &d1 with
    | | d1' by IH | d1' by IH | d1' by IH | d1' by IH | d1' by IH | d1' by IH | d1' by IH
    | d1' by IH | d1' by IH | d1' by IH | d1' by IH | d1' by IH | d1' by IH | d1' by IH
    | d1' by IH | d1' by IH
    end by Unsigned.induction; simpl.
    + quod idem est.
    + ipso &IH.
    + ipso &IH.
    + ipso &IH.
    + ipso &IH.
    + ipso &IH.
    + ipso &IH.
    + ipso &IH.
    + ipso &IH.
    + ipso &IH.
    + ipso &IH.
    + ipso &IH.
    + ipso &IH.
    + ipso &IH.
    + ipso &IH.
    + ipso &IH.
    + ipso &IH.
Qed.

End equality. (* Literal.HEX.Unsigned.Law.equality *)

End Law. (* Literal.HEX.Unsigned.Law *)

#[export]
Instance Unsigned_comparable
  : Comparable T :=
  {| Setoid.Decidable.equal_to := equal_to
   ; Setoid.Decidable.reflection := Literal.HEX.Unsigned.Law.equality.reflection |}.

#[export]
Instance Unsigned_hash
  : Hash T :=
  {| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

End Unsigned. (* Literal.HEX.Unsigned *)

#[export]
Abbreviation Unsigned := Unsigned.T.

Module Signed. (* Literal.HEX.Signed *)

(* Literal.HEX.Signed.T *)
Inductive T : \Universe :=
  | Positive : Unsigned -> T
  | Negative : Unsigned -> T.

#[export]
Abbreviation Signed := T.

(* The same sign and the same digits. *)
(* Literal.HEX.Signed.equal_to *)
(* [Signed -> Signed -> \Bool] *)
Definition equal_to := \fun (s1 : Signed) (s2 : Signed) .
  match s1, s2 with
  | Signed.Positive d1, Signed.Positive d2 => Unsigned.equal_to d1 d2
  | Signed.Negative d1, Signed.Negative d2 => Unsigned.equal_to d1 d2
  | _,                  _                  => false
  end.

Module hash. (* Literal.HEX.Signed.hash *)

(* [z] read into a hasher: [0] for [Positive] or [1] for [Negative], then
 * the digits by [Unsigned.hash.absorb].
 *)
(* Literal.HEX.Signed.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> Signed -> S -> S] *)
Definition absorb
  := \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} (z : Signed) (s : S) .
  match z with
  | Signed.Positive d => Unsigned.hash.absorb d (Hasher.absorb false s)
  | Signed.Negative d => Unsigned.hash.absorb d (Hasher.absorb true s)
  end.

End hash. (* Literal.HEX.Signed.hash *)

Module Law. (* Literal.HEX.Signed.Law *)

Module equality. (* Literal.HEX.Signed.Law.equality *)

(* Literal.HEX.Signed.Law.equality.reflection *)
Theorem reflection
  : \forall (s1 : Signed) (s2 : Signed), equal_to s1 s2 = true \Biconditional s1 = s2.
Proof.
  intros s1 s2.
  divide et impera.
  - intro e.
    match &s1 with | d1 | d1 end; match &s2 with | d2 | d2 end; simpl &e.
    + leibniz (modus aequans (Unsigned.Law.equality.reflection &d1 &d2), &e) in |- *.
      quod idem est.
    + ex &e quodlibet.
    + ex &e quodlibet.
    + leibniz (modus aequans (Unsigned.Law.equality.reflection &d1 &d2), &e) in |- *.
      quod idem est.
  - intro e.
    leibniz (symm &e) in |- *.
    rm &e.
    match &s1 with | d1 | d1 end; simpl.
    + ipso (modus aequans (Unsigned.Law.equality.reflection &d1 &d1), (Identity.reflexivity &d1)).
    + ipso (modus aequans (Unsigned.Law.equality.reflection &d1 &d1), (Identity.reflexivity &d1)).
Qed.

End equality. (* Literal.HEX.Signed.Law.equality *)

End Law. (* Literal.HEX.Signed.Law *)

#[export]
Instance Signed_comparable
  : Comparable T :=
  {| Setoid.Decidable.equal_to := equal_to
   ; Setoid.Decidable.reflection := Literal.HEX.Signed.Law.equality.reflection |}.

#[export]
Instance Signed_hash
  : Hash T :=
  {| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

End Signed. (* Literal.HEX.Signed *)

#[export]
Abbreviation Signed := Signed.T.

(* The exponent of a hexadecimal literal is written in decimal. *)
Module Fractional. (* Literal.HEX.Fractional *)

(* Literal.HEX.Fractional.T *)
Inductive T : \Universe :=
  | Point         : Signed -> Unsigned -> T
  | PointExponent : Signed -> Unsigned -> Literal.DEC.Signed -> T.

#[export]
Abbreviation Fractional := T.

(* The same form, and the same parts in it. *)
(* Literal.HEX.Fractional.equal_to *)
(* [Fractional -> Fractional -> \Bool] *)
Definition equal_to := \fun (f1 : Fractional) (f2 : Fractional) .
  match f1, f2 with
  | Fractional.Point s1 d1, Fractional.Point s2 d2 =>
      (Signed.equal_to s1 s2 \and Unsigned.equal_to d1 d2)
  | Fractional.PointExponent s1 d1 x1, Fractional.PointExponent s2 d2 x2 =>
      (Signed.equal_to s1 s2 \and (Unsigned.equal_to d1 d2 \and Literal.DEC.Signed.equal_to x1 x2))
  | _, _ => false
  end.

Module hash. (* Literal.HEX.Fractional.hash *)

(* [f] read into a hasher: [0] for [Point] or [1] for [PointExponent], then
 * its parts in order, the exponent by [Literal.DEC.Signed.hash.absorb].
 *)
(* Literal.HEX.Fractional.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> Fractional -> S -> S] *)
Definition absorb
  := \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} (f : Fractional) (s : S) .
  match f with
  | Fractional.Point z d =>
      Unsigned.hash.absorb d (Signed.hash.absorb z (Hasher.absorb false s))
  | Fractional.PointExponent z d x =>
      Literal.DEC.Signed.hash.absorb x
        (Unsigned.hash.absorb d (Signed.hash.absorb z (Hasher.absorb true s)))
  end.

End hash. (* Literal.HEX.Fractional.hash *)

Module Law. (* Literal.HEX.Fractional.Law *)

Module equality. (* Literal.HEX.Fractional.Law.equality *)

(* Literal.HEX.Fractional.Law.equality.reflection *)
Theorem reflection
  : \forall (f1 : Fractional) (f2 : Fractional), equal_to f1 f2 = true \Biconditional f1 = f2.
Proof.
  intros f1 f2.
  divide et impera.
  - intro e.
    match &f1 with | s1 d1 | s1 d1 x1 end; match &f2 with | s2 d2 | s2 d2 x2 end;
      simpl &e.
    + modus aequans (Bool.Law.and.truth.specification _ _), &e |- c.
      match &c with | es ed end.
      leibniz
        -> (modus aequans (Signed.Law.equality.reflection &s1 &s2), &es),
        -> (modus aequans (Unsigned.Law.equality.reflection &d1 &d2), &ed)
        in |- *.
      quod idem est.
    + ex &e quodlibet.
    + ex &e quodlibet.
    + modus aequans (Bool.Law.and.truth.specification _ _), &e |- c.
      match &c with | es rest end.
      modus aequans (Bool.Law.and.truth.specification _ _), &rest |- c'.
      match &c' with | ed ex end.
      leibniz
        -> (modus aequans (Signed.Law.equality.reflection &s1 &s2), &es),
        -> (modus aequans (Unsigned.Law.equality.reflection &d1 &d2), &ed),
        -> (modus aequans (Literal.DEC.Signed.Law.equality.reflection &x1 &x2), &ex)
        in |- *.
      quod idem est.
  - intro e.
    leibniz (symm &e) in |- *.
    rm &e.
    match &f1 with | s1 d1 | s1 d1 x1 end; simpl.
    + leibniz
        -> (modus aequans (Signed.Law.equality.reflection &s1 &s1), (Identity.reflexivity &s1)),
        -> (modus aequans (Unsigned.Law.equality.reflection &d1 &d1), (Identity.reflexivity &d1))
        in |- *.
      quod idem est.
    + leibniz
        -> (modus aequans (Signed.Law.equality.reflection &s1 &s1), (Identity.reflexivity &s1)),
        -> (modus aequans (Unsigned.Law.equality.reflection &d1 &d1), (Identity.reflexivity &d1)),
        -> (modus aequans (Literal.DEC.Signed.Law.equality.reflection &x1 &x1),
          (Identity.reflexivity &x1))
        in |- *.
      quod idem est.
Qed.

End equality. (* Literal.HEX.Fractional.Law.equality *)

End Law. (* Literal.HEX.Fractional.Law *)

#[export]
Instance Fractional_comparable
  : Comparable T :=
  {| Setoid.Decidable.equal_to := equal_to
   ; Setoid.Decidable.reflection := Literal.HEX.Fractional.Law.equality.reflection |}.

#[export]
Instance Fractional_hash
  : Hash T :=
  {| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

End Fractional. (* Literal.HEX.Fractional *)

#[export]
Abbreviation Fractional := Fractional.T.

End HEX. (* Literal.HEX *)

End Literal. (* Literal *)

#[export]
Existing Instance Literal.HEX.Unsigned.Unsigned_comparable.
#[export]
Existing Instance Literal.HEX.Unsigned.Unsigned_hash.
#[export]
Existing Instance Literal.HEX.Signed.Signed_comparable.
#[export]
Existing Instance Literal.HEX.Signed.Signed_hash.
#[export]
Existing Instance Literal.HEX.Fractional.Fractional_comparable.
#[export]
Existing Instance Literal.HEX.Fractional.Fractional_hash.

#[global]
Register Literal.HEX.Unsigned     as num.hexadecimal_uint.type.
#[global]
Register Literal.HEX.Signed     as num.hexadecimal_int.type.
#[global]
Register Literal.HEX.Fractional as num.hexadecimal.type.
