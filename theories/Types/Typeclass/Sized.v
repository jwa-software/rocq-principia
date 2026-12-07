(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Tactic.EX_FALSO_QUODLIBET.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Former.Assert.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Number.Nat0.Fast.

Module Sized. (* Sized *)

(* [C] is sized when [cardinality] counts the elements of every [C]. It
 * states no law: a law would tie the count to another operation, and so
 * belongs to the class of that operation.
 *)
(* Sized.T *)
Class T (C : Type) : Type :=
  { cardinality : C -> Nat0.Fast }.

Abbreviation Sized := T.

Local Open Scope principia_bool_scope.

Module test. (* Sized.test *)

(* Sized.test.empty *)
(* [forall {C : Type} {S : Sized C}, C -> Bool] *)
Definition empty := fun {C : Type} {S : Sized C} (x : C) .
  match cardinality x with
  | Nat0.Fast.Zero       => true
  | Nat0.Fast.Positive _ => false
  end.

Module not. (* Sized.test.not *)

(* Sized.test.not.empty *)
(* [forall {C : Type} {S : Sized C}, C -> Bool] *)
Definition empty := fun {C : Type} {S : Sized C} (x : C) . ! test.empty x.

End not. (* Sized.test.not *)

End test. (* Sized.test *)

Module emptiness. (* Sized.emptiness *)

(* Sized.emptiness.reflection *)
Theorem reflection
  : forall {C : Type} {S : Sized C} (x : C),
      Assert (test.empty x) <-> cardinality x = Nat0.Fast.Zero.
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
  - intro e.
    ex e quodlibet.
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Sized.emptiness.reflection) :: known ().

End emptiness. (* Sized.emptiness *)

Module inhabitation. (* Sized.inhabitation *)

(* Sized.inhabitation.reflection *)
Theorem reflection
  : forall {C : Type} {S : Sized C} (x : C),
      Assert (test.not.empty x) <-> ~ (cardinality x = Nat0.Fast.Zero).
Proof.
  intros C S x.
  simpl test.not.empty in |- *.
  let proof n := Assert.negation (test.empty x).
  let proof c := Negation.congruence (emptiness.reflection x).
  ipso (Biconditional.transitivity n c).
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Sized.inhabitation.reflection) :: known ().

End inhabitation. (* Sized.inhabitation *)

End Sized. (* Sized *)

Abbreviation Sized := Sized.T.
