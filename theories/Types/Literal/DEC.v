(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.

#[local]
Unset Elimination Schemes.

(* The types a decimal literal is read into: [Unsigned], its digits;
 * [Signed], the digits with a sign; [Fractional], with a point and perhaps an
 * exponent. The plugin behind [Number Notation] finds each type by its
 * registered name and builds its terms by constructor position, so neither
 * may change. Digits run most significant first: [1011] is
 * [One (Zero (One (One End)))].
 *)
Module Literal. (* Literal *)

Module DEC. (* Literal.DEC *)

Module Unsigned. (* Literal.DEC.Unsigned *)

(* Literal.DEC.Unsigned.T *)
Inductive T : \Universe :=
  | End   : T
  | Zero  : T -> T
  | One   : T -> T
  | Two   : T -> T
  | Three : T -> T
  | Four  : T -> T
  | Five  : T -> T
  | Six   : T -> T
  | Seven : T -> T
  | Eight : T -> T
  | Nine  : T -> T.

#[export]
Abbreviation Unsigned := T.

(* The eliminator that [match ... per] takes, written out. *)
(* Literal.DEC.Unsigned.induction *)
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
      (nine : \forall (d : Unsigned), P d -> P (Unsigned.Nine d)) .
      fix go (d : Unsigned) : P d :=
        match d with
        | Unsigned.End      => base
        | Unsigned.Zero d'  => zero d' (go d')
        | Unsigned.One d'   => one d' (go d')
        | Unsigned.Two d'   => two d' (go d')
        | Unsigned.Three d' => three d' (go d')
        | Unsigned.Four d'  => four d' (go d')
        | Unsigned.Five d'  => five d' (go d')
        | Unsigned.Six d'   => six d' (go d')
        | Unsigned.Seven d' => seven d' (go d')
        | Unsigned.Eight d' => eight d' (go d')
        | Unsigned.Nine d'  => nine d' (go d')
        end.

(* The same digits in the same order: [007] and [7] differ. *)
(* Literal.DEC.Unsigned.equal_to *)
(* [Unsigned -> Unsigned -> \Bool] *)
Fixpoint equal_to (d1 : Unsigned) (d2 : Unsigned) : \Bool :=
  match d1, d2 with
  | Unsigned.End,       Unsigned.End       => true
  | Unsigned.Zero d1',  Unsigned.Zero d2'  => equal_to d1' d2'
  | Unsigned.One d1',   Unsigned.One d2'   => equal_to d1' d2'
  | Unsigned.Two d1',   Unsigned.Two d2'   => equal_to d1' d2'
  | Unsigned.Three d1', Unsigned.Three d2' => equal_to d1' d2'
  | Unsigned.Four d1',  Unsigned.Four d2'  => equal_to d1' d2'
  | Unsigned.Five d1',  Unsigned.Five d2'  => equal_to d1' d2'
  | Unsigned.Six d1',   Unsigned.Six d2'   => equal_to d1' d2'
  | Unsigned.Seven d1', Unsigned.Seven d2' => equal_to d1' d2'
  | Unsigned.Eight d1', Unsigned.Eight d2' => equal_to d1' d2'
  | Unsigned.Nine d1',  Unsigned.Nine d2'  => equal_to d1' d2'
  | _,                _                => false
  end.

Module hash. (* Literal.DEC.Unsigned.hash *)

Module absorb. (* Literal.DEC.Unsigned.hash.absorb *)

(* A [1], then the four bits of a digit, the most significant first. *)
(* Literal.DEC.Unsigned.hash.absorb.digit *)
(* [\forall {S : \Universe} {Code : \Universe},
 *    Hasher S Code -> \Bool -> \Bool -> \Bool -> \Bool -> S -> S]
 *)
Definition digit := \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code}
                    (b3 : \Bool) (b2 : \Bool) (b1 : \Bool) (b0 : \Bool) (s : S) .
  Hasher.absorb b0 (Hasher.absorb b1 (Hasher.absorb b2 (Hasher.absorb b3 (Hasher.absorb true s)))).

End absorb. (* Literal.DEC.Unsigned.hash.absorb *)

(* [d] read into a hasher: each digit, from the first, as a [1] and its four
 * bits, then a [0], so that the bits of one literal never begin those of
 * another.
 *)
(* Literal.DEC.Unsigned.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> Unsigned -> S -> S] *)
Fixpoint absorb {S : \Universe} {Code : \Universe} {H : Hasher S Code} (d : Unsigned) (s : S) : S :=
  match d with
  | Unsigned.End      => Hasher.absorb false s
  | Unsigned.Zero d'  => absorb d' (absorb.digit false false false false s)
  | Unsigned.One d'   => absorb d' (absorb.digit false false false true s)
  | Unsigned.Two d'   => absorb d' (absorb.digit false false true false s)
  | Unsigned.Three d' => absorb d' (absorb.digit false false true true s)
  | Unsigned.Four d'  => absorb d' (absorb.digit false true false false s)
  | Unsigned.Five d'  => absorb d' (absorb.digit false true false true s)
  | Unsigned.Six d'   => absorb d' (absorb.digit false true true false s)
  | Unsigned.Seven d' => absorb d' (absorb.digit false true true true s)
  | Unsigned.Eight d' => absorb d' (absorb.digit true false false false s)
  | Unsigned.Nine d'  => absorb d' (absorb.digit true false false true s)
  end.

End hash. (* Literal.DEC.Unsigned.hash *)

Module Law. (* Literal.DEC.Unsigned.Law *)

Module equality. (* Literal.DEC.Unsigned.Law.equality *)

(* Literal.DEC.Unsigned.Law.equality.reflection *)
Theorem reflection
  : \forall (d1 : Unsigned) (d2 : Unsigned), equal_to d1 d2 = true \Biconditional d1 = d2.
Proof.
  intros d1 d2.
  divide et impera.
  - extro &d2.
    match &d1 with
    | | d1' by IH | d1' by IH | d1' by IH | d1' by IH | d1' by IH
    | d1' by IH | d1' by IH | d1' by IH | d1' by IH | d1' by IH
    end per Unsigned.induction.
    + intros d2 e.
      match &d2 with
      | | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2'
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
    + intros d2 e.
      match &d2 with
      | | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2'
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
    + intros d2 e.
      match &d2 with
      | | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2'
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
    + intros d2 e.
      match &d2 with
      | | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2'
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
    + intros d2 e.
      match &d2 with
      | | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2'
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
    + intros d2 e.
      match &d2 with
      | | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2'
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
    + intros d2 e.
      match &d2 with
      | | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2'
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
    + intros d2 e.
      match &d2 with
      | | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2'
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
    + intros d2 e.
      match &d2 with
      | | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2'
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
    + intros d2 e.
      match &d2 with
      | | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2'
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
    + intros d2 e.
      match &d2 with
      | | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2' | d2'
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
  - intro e.
    leibniz (symm &e) in |- *.
    rm &e.
    match &d1 with
    | | d1' by IH | d1' by IH | d1' by IH | d1' by IH | d1' by IH
    | d1' by IH | d1' by IH | d1' by IH | d1' by IH | d1' by IH
    end per Unsigned.induction; simpl.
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
Qed.

End equality. (* Literal.DEC.Unsigned.Law.equality *)

End Law. (* Literal.DEC.Unsigned.Law *)

#[export]
Instance Unsigned_comparable
  : Comparable T :=
  {| Setoid.Decidable.equal_to := equal_to
   ; Setoid.Decidable.reflection := Literal.DEC.Unsigned.Law.equality.reflection |}.

#[export]
Instance Unsigned_hash
  : Hash T :=
  {| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

End Unsigned. (* Literal.DEC.Unsigned *)

#[export]
Abbreviation Unsigned := Unsigned.T.

Module Signed. (* Literal.DEC.Signed *)

(* Literal.DEC.Signed.T *)
Inductive T : \Universe :=
  | Positive : Unsigned -> T
  | Negative : Unsigned -> T.

#[export]
Abbreviation Signed := T.

(* The same sign and the same digits. *)
(* Literal.DEC.Signed.equal_to *)
(* [Signed -> Signed -> \Bool] *)
Definition equal_to := \fun (s1 : Signed) (s2 : Signed) .
  match s1, s2 with
  | Signed.Positive d1, Signed.Positive d2 => Unsigned.equal_to d1 d2
  | Signed.Negative d1, Signed.Negative d2 => Unsigned.equal_to d1 d2
  | _,                  _                  => false
  end.

Module hash. (* Literal.DEC.Signed.hash *)

(* [z] read into a hasher: [0] for [Positive] or [1] for [Negative], then
 * the digits by [Unsigned.hash.absorb].
 *)
(* Literal.DEC.Signed.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> Signed -> S -> S] *)
Definition absorb
  := \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} (z : Signed) (s : S) .
  match z with
  | Signed.Positive d => Unsigned.hash.absorb d (Hasher.absorb false s)
  | Signed.Negative d => Unsigned.hash.absorb d (Hasher.absorb true s)
  end.

End hash. (* Literal.DEC.Signed.hash *)

Module Law. (* Literal.DEC.Signed.Law *)

Module equality. (* Literal.DEC.Signed.Law.equality *)

(* Literal.DEC.Signed.Law.equality.reflection *)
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

End equality. (* Literal.DEC.Signed.Law.equality *)

End Law. (* Literal.DEC.Signed.Law *)

#[export]
Instance Signed_comparable
  : Comparable T :=
  {| Setoid.Decidable.equal_to := equal_to
   ; Setoid.Decidable.reflection := Literal.DEC.Signed.Law.equality.reflection |}.

#[export]
Instance Signed_hash
  : Hash T :=
  {| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

End Signed. (* Literal.DEC.Signed *)

#[export]
Abbreviation Signed := Signed.T.

(* [1.5] is [Point 1 5], [1.5e3] is [PointExponent 1 5 3]. *)
Module Fractional. (* Literal.DEC.Fractional *)

(* Literal.DEC.Fractional.T *)
Inductive T : \Universe :=
  | Point         : Signed -> Unsigned -> T
  | PointExponent : Signed -> Unsigned -> Signed -> T.

#[export]
Abbreviation Fractional := T.

(* The same form, and the same parts in it. *)
(* Literal.DEC.Fractional.equal_to *)
(* [Fractional -> Fractional -> \Bool] *)
Definition equal_to := \fun (f1 : Fractional) (f2 : Fractional) .
  match f1, f2 with
  | Fractional.Point s1 d1, Fractional.Point s2 d2 =>
      (Signed.equal_to s1 s2 \and Unsigned.equal_to d1 d2)
  | Fractional.PointExponent s1 d1 x1, Fractional.PointExponent s2 d2 x2 =>
      (Signed.equal_to s1 s2 \and (Unsigned.equal_to d1 d2 \and Signed.equal_to x1 x2))
  | _, _ => false
  end.

Module hash. (* Literal.DEC.Fractional.hash *)

(* [f] read into a hasher: [0] for [Point] or [1] for [PointExponent], then
 * its parts in order.
 *)
(* Literal.DEC.Fractional.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> Fractional -> S -> S] *)
Definition absorb
  := \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} (f : Fractional) (s : S) .
  match f with
  | Fractional.Point z d =>
      Unsigned.hash.absorb d (Signed.hash.absorb z (Hasher.absorb false s))
  | Fractional.PointExponent z d x =>
      Signed.hash.absorb x (Unsigned.hash.absorb d (Signed.hash.absorb z (Hasher.absorb true s)))
  end.

End hash. (* Literal.DEC.Fractional.hash *)

Module Law. (* Literal.DEC.Fractional.Law *)

Module equality. (* Literal.DEC.Fractional.Law.equality *)

(* Literal.DEC.Fractional.Law.equality.reflection *)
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
        -> (modus aequans (Signed.Law.equality.reflection &x1 &x2), &ex)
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
        -> (modus aequans (Signed.Law.equality.reflection &x1 &x1), (Identity.reflexivity &x1))
        in |- *.
      quod idem est.
Qed.

End equality. (* Literal.DEC.Fractional.Law.equality *)

End Law. (* Literal.DEC.Fractional.Law *)

#[export]
Instance Fractional_comparable
  : Comparable T :=
  {| Setoid.Decidable.equal_to := equal_to
   ; Setoid.Decidable.reflection := Literal.DEC.Fractional.Law.equality.reflection |}.

#[export]
Instance Fractional_hash
  : Hash T :=
  {| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

End Fractional. (* Literal.DEC.Fractional *)

#[export]
Abbreviation Fractional := Fractional.T.

End DEC. (* Literal.DEC *)

End Literal. (* Literal *)

#[export]
Existing Instance Literal.DEC.Unsigned.Unsigned_comparable.
#[export]
Existing Instance Literal.DEC.Unsigned.Unsigned_hash.
#[export]
Existing Instance Literal.DEC.Signed.Signed_comparable.
#[export]
Existing Instance Literal.DEC.Signed.Signed_hash.
#[export]
Existing Instance Literal.DEC.Fractional.Fractional_comparable.
#[export]
Existing Instance Literal.DEC.Fractional.Fractional_hash.

#[global]
Register Literal.DEC.Unsigned   as num.uint.type.
#[global]
Register Literal.DEC.Signed     as num.int.type.
#[global]
Register Literal.DEC.Fractional as num.decimal.type.
