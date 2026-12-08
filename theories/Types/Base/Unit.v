(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Typeclass.Comparable.

Local Unset Elimination Schemes.

Module Unit. (* Unit *)

(* The type with exactly one element, the unit of [Product]: [Unit] is to
 * types what [Verum] is to propositions.
 *)
(* Unit.T *)
Inductive T : Type :=
  | introduction : T.

Abbreviation Unit := T.

(* Unit.induction *)
(* [forall (P : Unit -> Prop), P Unit.introduction -> forall (u : Unit), P u] *)
Definition induction
  : forall (P : Unit -> Prop), P Unit.introduction -> forall (u : Unit), P u
  := fun (P : Unit -> Prop) (base : P Unit.introduction) (u : Unit) .
      match u with
      | Unit.introduction => base
      end.

(* The one element is equal to itself, so the answer is always [true]. *)
(* Unit.equal_to *)
(* [Unit -> Unit -> Bool] *)
Definition equal_to := fun (u1 : Unit) (u2 : Unit) . true.

Module Law. (* Unit.Law *)

(* Every element is [Unit.introduction]. Rocq does not compute this for an
 * [Inductive], so it is proved.
 *)
(* Unit.Law.surjectivity *)
Theorem surjectivity : forall (u : Unit), u = Unit.introduction.
Proof.
  intros u. match u with end. quod idem est.
Qed.

Module equality. (* Unit.Law.equality *)

(* Unit.Law.equality.reflection *)
Theorem reflection
  : forall (u1 : Unit) (u2 : Unit), equal_to u1 u2 = true <-> u1 = u2.
Proof.
  intros u1 u2.
  match &u1 with | end; match &u2 with | end; simpl equal_to in |- *.
  divide et impera; intro e; quod idem est.
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Unit.Law.equality.reflection) :: known ().

End equality. (* Unit.Law.equality *)

End Law. (* Unit.Law *)

Instance Unit_comparable
  : Comparable T :=
  {| Comparable.equal_to := equal_to
   ; Comparable.reflection := Unit.Law.equality.reflection |}.

End Unit. (* Unit *)

Abbreviation Unit := Unit.T.

Existing Instance Unit.Unit_comparable.
