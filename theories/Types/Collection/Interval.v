(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Export Types.Collection.Interval.Endpoint.
From Principia Require Import Types.Former.Assert.
From Principia Require Import Types.Former.Extended.
From Principia Require Import Types.Typeclass.Container.
From Principia Require Import Types.Typeclass.Ordered.

Local Unset Elimination Schemes.

Local Open Scope principia_bool_scope.

Module Interval. (* Interval *)

(* The values between an [inferior] and a [superior] end, in the order [compare] decides. No
 * end holds [compare]: the type fixes the order that membership reads.
 *)
(* Interval.T *)
Inductive T {A : Type} (compare : A -> A -> Comparison) : Type :=
  | introduction : Interval.Endpoint A -> Interval.Endpoint A -> T compare.

Arguments introduction {A} compare inferior superior.

Abbreviation Interval := T.

(* The eliminator that [match ... per] takes, written out. *)
(* Interval.induction *)
Definition induction
  : forall (A : Type) (compare : A -> A -> Comparison) (P : Interval compare -> Prop),
      (forall (inferior : Interval.Endpoint A) (superior : Interval.Endpoint A),
        P (Interval.introduction compare inferior superior)) ->
      forall (i : Interval compare), P i
  := fun (A : Type) (compare : A -> A -> Comparison) (P : Interval compare -> Prop)
      (step :
        forall (inferior : Interval.Endpoint A) (superior : Interval.Endpoint A),
        P (Interval.introduction compare inferior superior))
      (i : Interval compare) .
      match i with
      | Interval.introduction _ inferior superior => step inferior superior
      end.

(* Interval.inferior *)
(* [forall {A : Type} {compare : A -> A -> Comparison}, Interval compare -> Interval.Endpoint A] *)
Definition inferior := fun {A : Type} {compare : A -> A -> Comparison} (i : Interval compare) .
  match i with
  | Interval.introduction _ b _ => b
  end.

(* Interval.superior *)
(* [forall {A : Type} {compare : A -> A -> Comparison}, Interval compare -> Interval.Endpoint A] *)
Definition superior := fun {A : Type} {compare : A -> A -> Comparison} (i : Interval compare) .
  match i with
  | Interval.introduction _ _ b => b
  end.

(* The point at which the inferior end of [i] lies, [-inf] or [+inf] included. *)
(* Interval.start *)
(* [forall {A : Type} {compare : A -> A -> Comparison}, Interval compare -> Extended A] *)
Definition start := fun {A : Type} {compare : A -> A -> Comparison} (i : Interval compare) .
  match inferior i with
  | Interval.Endpoint.Closed a => Finite a
  | Interval.Endpoint.Open   e => e
  end.

(* The point at which the superior end of [i] lies, [-inf] or [+inf] included. *)
(* Interval.finish *)
(* [forall {A : Type} {compare : A -> A -> Comparison}, Interval compare -> Extended A] *)
Definition finish := fun {A : Type} {compare : A -> A -> Comparison} (i : Interval compare) .
  match superior i with
  | Interval.Endpoint.Closed c => Finite c
  | Interval.Endpoint.Open   e => e
  end.

(* Both ends of [i] lie at values of [A], at neither [-inf] nor [+inf]. *)
(* Interval.Bounded *)
(* [forall {A : Type} {compare : A -> A -> Comparison}, Interval compare -> Prop] *)
Definition Bounded := fun {A : Type} {compare : A -> A -> Comparison} (i : Interval compare) .
  forsome (x : A) (y : A), start i = Finite x /\ finish i = Finite y.

(* [x] lies in [i]: both its inferior and its superior end admit [x]. *)
(* Interval.Contains *)
(* [forall {A : Type} {compare : A -> A -> Comparison}, A -> Interval compare -> Prop] *)
Definition Contains := fun {A : Type} {compare : A -> A -> Comparison} (x : A) (i : Interval compare) .
  Interval.Endpoint.Inferior compare (inferior i) x
  /\ Interval.Endpoint.Superior compare (superior i) x.

Module test. (* Interval.test *)

(* Whether [x] lies in [i]. *)
(* Interval.test.member *)
(* [forall {A : Type} {compare : A -> A -> Comparison}, A -> Interval compare -> Bool] *)
Definition member := fun {A : Type} {compare : A -> A -> Comparison} (x : A) (i : Interval compare) .
  Interval.Endpoint.test.inferior compare (inferior i) x
  && Interval.Endpoint.test.superior compare (superior i) x.

End test. (* Interval.test *)

Module Law. (* Interval.Law *)

Module membership. (* Interval.Law.membership *)

(* Interval.Law.membership.reflection *)
Theorem reflection
  : forall {A : Type} {compare : A -> A -> Comparison} (x : A) (i : Interval compare),
      Assert (test.member x i) <-> Contains x i.
Proof.
  intros A compare x i.
  simpl test.member, Contains in |- *.
  ipso
    (Biconditional.Law.transitivity
      (Assert.Law.conjunction
        (Interval.Endpoint.test.inferior &compare (inferior &i) &x)
        (Interval.Endpoint.test.superior &compare (superior &i) &x))
      (Conjunction.Law.congruence
        (Interval.Endpoint.Law.inferiority.reflection &compare (inferior &i) &x)
        (Interval.Endpoint.Law.superiority.reflection &compare (superior &i) &x))).
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Interval.Law.membership.reflection) :: known ().

End membership. (* Interval.Law.membership *)

End Law. (* Interval.Law *)

End Interval. (* Interval *)

Abbreviation Interval := Interval.T.

Instance Interval_container
  : forall {A : Type} {compare : A -> A -> Comparison}, Container (Interval compare) A :=
  fun (A : Type) (compare : A -> A -> Comparison) .
    ({| Container.Contains := @Interval.Contains A compare |}).
