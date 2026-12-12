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

Module Void. (* Void *)

(* The type with no element, the unit of [Coproduct]: [Void] is to types
 * what [\Falsum] is to propositions.
 *)
(* Void.T *)
Inductive T : \Universe := .

#[export]
Abbreviation Void := T.

(* The type written as a word. *)
#[global]
Notation "\Void" := T (only parsing)
  : principia_type_scope.

(* The eliminator that [match ... per] takes, written out: with no
 * constructor the [match] has no branch.
 *)
(* Void.induction *)
(* [\forall (P : \Void -> \Prop) (e : \Void), P e] *)
Definition induction
  : \forall (P : \Void -> \Prop) (e : \Void), P e
  := \fun (P : \Void -> \Prop) (e : \Void) .
      match e with | end.

(* From nothing, anything: [Falsum.Law.elimination] for [\Universe]. *)
(* Void.elimination *)
(* [\forall (A : \Universe), \Void -> A] *)
Definition elimination := \fun (A : \Universe) (e : \Void) .
  match e return A with | end.

(* There is no element to compare, so no answer is ever given. *)
(* Void.equal_to *)
(* [\Void -> \Void -> \Bool] *)
Definition equal_to := \fun (e1 : \Void) (e2 : \Void) . elimination \Bool e1.

Module hash. (* Void.hash *)

(* There is no element to read. *)
(* Void.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> \Void -> S -> S] *)
Definition absorb
  := \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} (e : \Void) (s : S) .
  elimination S e.

End hash. (* Void.hash *)

Module Law. (* Void.Law *)

Module equality. (* Void.Law.equality *)

(* Void.Law.equality.reflection *)
Theorem reflection
  : \forall (e1 : \Void) (e2 : \Void), equal_to e1 e2 = true \Biconditional e1 = e2.
Proof.
  quod est absurdum.
Qed.

End equality. (* Void.Law.equality *)

End Law. (* Void.Law *)

#[export]
Instance Void_comparable
  : Comparable T :=
  {| Setoid.Decidable.equal_to := equal_to
   ; Setoid.Decidable.reflection := Void.Law.equality.reflection |}.

#[export]
Instance Void_hash
  : Hash T :=
  {| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

End Void. (* Void *)

Export (notations) Void.

#[export]
Abbreviation Void := Void.T.

#[export]
Existing Instance Void.Void_comparable.
#[export]
Existing Instance Void.Void_hash.
