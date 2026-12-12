(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.

#[local]
Unset Elimination Schemes.

Module Endian. (* Endian *)

(* The order in which the bytes of a word are laid out: [Little] puts the
 * least significant byte first, [Big] the most significant.
 *)
(* Endian.T *)
Inductive T : \Universe :=
  | Little : T
  | Big : T.

#[export]
Abbreviation Endian := T.

(* Endian.equal_to *)
(* [Endian -> Endian -> \Bool] *)
Definition equal_to := \fun (e1 : Endian) (e2 : Endian) .
  match e1, e2 with
  | Little, Little => true
  | Big,    Big    => true
  | _,      _      => false
  end.

Module hash. (* Endian.hash *)

(* [e] read into a hasher as one bit: [Little] as [false], [Big] as [true]. *)
(* Endian.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> Endian -> S -> S] *)
Definition absorb :=
  \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} (e : Endian) (s : S) .
  match e with
  | Little => Hasher.absorb false s
  | Big    => Hasher.absorb true s
  end.

End hash. (* Endian.hash *)

Module Law. (* Endian.Law *)

Module equality. (* Endian.Law.equality *)

(* Endian.Law.equality.reflection *)
Theorem reflection
  : \forall (e1 : Endian) (e2 : Endian), equal_to e1 e2 = true \Biconditional e1 = e2.
Proof.
  intros e1 e2.
  match &e1 with | | end; match &e2 with | | end; simpl.
  - divide et impera; intro e; quod idem est.
  - divide et impera; intro e; ex &e quodlibet.
  - divide et impera; intro e; ex &e quodlibet.
  - divide et impera; intro e; quod idem est.
Qed.

End equality. (* Endian.Law.equality *)

End Law. (* Endian.Law *)

#[export]
Instance Endian_comparable
  : Comparable T :=
  {| Setoid.Decidable.equal_to := equal_to
   ; Setoid.Decidable.reflection := Endian.Law.equality.reflection |}.

#[export]
Instance Endian_hash
  : Hash T :=
  {| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

End Endian. (* Endian *)

#[export]
Abbreviation Endian := Endian.T.

#[export]
Existing Instance Endian.Endian_comparable.
#[export]
Existing Instance Endian.Endian_hash.
