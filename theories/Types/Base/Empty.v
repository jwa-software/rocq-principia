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

Module Empty. (* Empty *)

(* The type with no element, the unit of [Coproduct]: [Empty] is to types
 * what [\Falsum] is to propositions.
 *)
(* Empty.T *)
Inductive T : \Universe := .

#[export]
Abbreviation Empty := T.

(* The type written as a word. *)
#[global]
Notation "\Empty" := T (only parsing)
  : principia_type_scope.

(* The eliminator that [match ... per] takes, written out: with no
 * constructor the [match] has no branch.
 *)
(* Empty.induction *)
(* [\forall (P : \Empty -> \Prop) (e : \Empty), P e] *)
Definition induction
  : \forall (P : \Empty -> \Prop) (e : \Empty), P e
  := \fun (P : \Empty -> \Prop) (e : \Empty) .
      match e with | end.

(* From nothing, anything: [Falsum.Law.elimination] for [\Universe]. *)
(* Empty.elimination *)
(* [\forall (A : \Universe), \Empty -> A] *)
Definition elimination := \fun (A : \Universe) (e : \Empty) .
  match e return A with | end.

(* There is no element to compare, so no answer is ever given. *)
(* Empty.equal_to *)
(* [\Empty -> \Empty -> \Bool] *)
Definition equal_to := \fun (e1 : \Empty) (e2 : \Empty) . elimination \Bool e1.

Module hash. (* Empty.hash *)

(* There is no element to read. *)
(* Empty.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> \Empty -> S -> S] *)
Definition absorb := \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} (e : \Empty) (s : S) .
  elimination S e.

End hash. (* Empty.hash *)

Module Law. (* Empty.Law *)

Module equality. (* Empty.Law.equality *)

(* Empty.Law.equality.reflection *)
Theorem reflection
  : \forall (e1 : \Empty) (e2 : \Empty), equal_to e1 e2 = true \Biconditional e1 = e2.
Proof.
  quod est absurdum.
Qed.

End equality. (* Empty.Law.equality *)

End Law. (* Empty.Law *)

#[export]
Instance Empty_comparable
  : Comparable T :=
  {| Setoid.Decidable.equal_to := equal_to
   ; Setoid.Decidable.reflection := Empty.Law.equality.reflection |}.

#[export]
Instance Empty_hash
  : Hash T :=
  {| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

End Empty. (* Empty *)

Export (notations) Empty.

#[export]
Abbreviation Empty := Empty.T.

#[export]
Existing Instance Empty.Empty_comparable.
#[export]
Existing Instance Empty.Empty_hash.
