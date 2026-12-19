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

Module Unit. (* Unit *)

(* The type with exactly one element, the unit of [Product]: [Unit] is to
 * types what [\Verum] is to propositions.
 *)
(* Unit.T *)
Inductive T : \Universe :=
  | introduction : T.

#[export]
Abbreviation Unit := T.

(* The type written as a word. *)
#[global]
Notation "\Unit" := T (only parsing)
  : principia_type_scope.

(* Unit.induction *)
(* [\forall (P : \Unit -> \Prop), P Unit.introduction -> \forall (u : \Unit), P u] *)
Definition induction
  : \forall (P : \Unit -> \Prop), P Unit.introduction -> \forall (u : \Unit), P u
  := \fun (P : \Unit -> \Prop) (base : P Unit.introduction) (u : \Unit) .
      match u with
      | Unit.introduction => base
      end.

(* The one element is equal to itself, so the answer is always [true]. *)
(* Unit.equal_to *)
(* [\Unit -> \Unit -> \Bool] *)
Definition equal_to := \fun (u1 : \Unit) (u2 : \Unit) . true.

Module hash. (* Unit.hash *)

(* The one element carries nothing, so no bit is read. *)
(* Unit.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> \Unit -> S -> S] *)
Definition absorb
  := \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} (u : \Unit) .
    ((\identity) : S -> S).

End hash. (* Unit.hash *)

Module Law. (* Unit.Law *)

(* Every element is [Unit.introduction]. Rocq does not compute this for an
 * [Inductive], so it is proved.
 *)
(* Unit.Law.surjectivity *)
Theorem surjectivity : \forall (u : \Unit), u = Unit.introduction.
Proof.
  intros u. match u with end. quod idem est.
Qed.

Module equality. (* Unit.Law.equality *)

(* Unit.Law.equality.reflection *)
Theorem reflection
  : \forall (u1 : \Unit) (u2 : \Unit), equal_to u1 u2 = true \Biconditional u1 = u2.
Proof.
  intros u1 u2.
  match &u1 with | end; match &u2 with | end; unfold equal_to in |- *.
  divide et impera; intro e; quod idem est.
Qed.

End equality. (* Unit.Law.equality *)

End Law. (* Unit.Law *)

#[export]
Instance Unit_comparable
  : Comparable T :=
  {| Setoid.Decidable.equal_to := equal_to
   ; Setoid.Decidable.reflection := Unit.Law.equality.reflection |}.

#[export]
Instance Unit_hash
  : Hash T :=
  {| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

End Unit. (* Unit *)

Export (notations) Unit.

#[export]
Abbreviation Unit := Unit.T.

#[export]
Existing Instance Unit.Unit_comparable.
#[export]
Existing Instance Unit.Unit_hash.
