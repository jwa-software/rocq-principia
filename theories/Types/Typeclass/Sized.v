(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Tactic.EX_FALSO_QUODLIBET.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Former.Assert.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Number.Nat0.Fast.
From Principia Require Import Types.Typeclass.Not.

Module Sized. (* Sized *)

(* [C] is sized when [cardinality] counts the elements of every [C]. It
 * states no law: a law would tie the count to another operation, and so
 * belongs to the class of that operation.
 *)
(* Sized.T *)
Class T (C : \Universe) : \Universe :=
  { cardinality : C -> Nat0.Fast }.

#[global] Hint Mode T ! : typeclass_instances.

Abbreviation Sized := T.

Module test. (* Sized.test *)

(* Sized.test.empty *)
(* [\forall {C : \Universe} {S : Sized C}, C -> Bool] *)
Definition empty := fun {C : \Universe} {S : Sized C} (x : C) .
  match cardinality x with
  | Nat0.Fast.Zero       => true
  | Nat0.Fast.Positive _ => false
  end.

Module not. (* Sized.test.not *)

(* Sized.test.not.empty *)
(* [\forall {C : \Universe} {S : Sized C}, C -> Bool] *)
Definition empty := fun {C : \Universe} {S : Sized C} (x : C) . \not test.empty x.

End not. (* Sized.test.not *)

End test. (* Sized.test *)

Module Law. (* Sized.Law *)

Module emptiness. (* Sized.Law.emptiness *)

(* Sized.Law.emptiness.reflection *)
Theorem reflection
  : \forall {C : \Universe} {S : Sized C} (x : C),
      Assert (test.empty x) \Biconditional cardinality x = Nat0.Fast.Zero.
Proof.
  intros C S x.
  simpl test.empty in |- *.
  match (cardinality x) with | | p end |- c; divide et impera; simpl in |- *.
  - intro h.
    quod idem est.
  - intro e.
    ipso I.
  - intro h.
    ex h quodlibet.
  - quod est absurdum.
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Sized.Law.emptiness.reflection) :: known ().

End emptiness. (* Sized.Law.emptiness *)

Module inhabitation. (* Sized.Law.inhabitation *)

(* Sized.Law.inhabitation.reflection *)
Theorem reflection
  : \forall {C : \Universe} {S : Sized C} (x : C),
      Assert (test.not.empty x) \Biconditional \neg (cardinality x = Nat0.Fast.Zero).
Proof.
  intros C S x.
  simpl test.not.empty in |- *.
  let proof n := Assert.Law.negation (test.empty x).
  let proof c := Negation.Law.congruence (emptiness.reflection x).
  ipso (Biconditional.Law.transitivity n c).
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Sized.Law.inhabitation.reflection) :: known ().

End inhabitation. (* Sized.Law.inhabitation *)

End Law. (* Sized.Law *)

End Sized. (* Sized *)

Abbreviation Sized := Sized.T.

(* [\cardinality c] counts the elements of [c]; [(\cardinality)] is the operation by itself. *)
Notation "( \cardinality )" := Sized.cardinality
  : principia_type_scope.
Notation "\cardinality c" := (Sized.cardinality c)
  (at level 10, c at level 9)
  : principia_type_scope.
