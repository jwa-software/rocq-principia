(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Former.Assert.
From Principia Require Import Types.Typeclass.Container.
From Principia Require Import Types.Typeclass.Ordered.

Local Unset Elimination Schemes.

Local Open Scope principia_bool_scope.

Module Interval. (* Interval *)

(* An end of an interval: [Closed a] holds [a], [Open a] stops short of [a], and
 * [Unbounded] has no value. The field that holds an end gives its side.
 *)
Module Bound. (* Interval.Bound *)

(* Interval.Bound.T *)
Inductive T (A : Type) : Type :=
  | Closed    : A -> T A
  | Open      : A -> T A
  | Unbounded : T A.

Arguments Closed {A} a.
Arguments Open {A} a.
Arguments Unbounded {A}.

Abbreviation Bound := T.

(* The eliminator that [match ... per] takes, written out. *)
(* Interval.Bound.induction *)
Definition induction
  : forall (A : Type) (P : Bound A -> Prop),
      (forall (a : A), P (Bound.Closed a)) ->
      (forall (a : A), P (Bound.Open a)) ->
      P Bound.Unbounded ->
      forall (b : Bound A), P b
  := fun (A : Type) (P : Bound A -> Prop)
      (closed : forall (a : A), P (Bound.Closed a))
      (open : forall (a : A), P (Bound.Open a))
      (unbounded : P Bound.Unbounded)
      (b : Bound A) .
      match b with
      | Bound.Closed a  => closed a
      | Bound.Open a    => open a
      | Bound.Unbounded => unbounded
      end.

(* The inferior end [b] admits [x], in the order of [compare]: [x] is at least [a] for
 * [Closed a], greater than [a] for [Open a], and anything for [Unbounded].
 *)
(* Interval.Bound.Inferior *)
(* [forall {A : Type}, (A -> A -> Comparison) -> Bound A -> A -> Prop] *)
Definition Inferior := fun {A : Type} (compare : A -> A -> Comparison) (b : Bound A) (x : A) .
  match b with
  | Bound.Closed a  => ~ (compare a x = Comparison.Greater)
  | Bound.Open a    => compare a x = Comparison.Less
  | Bound.Unbounded => Verum
  end.

(* The superior end [b] admits [x], in the order of [compare]: [x] is at most [c] for
 * [Closed c], less than [c] for [Open c], and anything for [Unbounded].
 *)
(* Interval.Bound.Superior *)
(* [forall {A : Type}, (A -> A -> Comparison) -> Bound A -> A -> Prop] *)
Definition Superior := fun {A : Type} (compare : A -> A -> Comparison) (b : Bound A) (x : A) .
  match b with
  | Bound.Closed c  => ~ (compare x c = Comparison.Greater)
  | Bound.Open c    => compare x c = Comparison.Less
  | Bound.Unbounded => Verum
  end.

Module test. (* Interval.Bound.test *)

(* Whether the inferior end [b] admits [x]. *)
(* Interval.Bound.test.inferior *)
(* [forall {A : Type}, (A -> A -> Comparison) -> Bound A -> A -> Bool] *)
Definition inferior := fun {A : Type} (compare : A -> A -> Comparison) (b : Bound A) (x : A) .
  match b with
  | Bound.Closed a  => Ordered.less_than_or_equal_to compare a x
  | Bound.Open a    => Ordered.less_than compare a x
  | Bound.Unbounded => true
  end.

(* Whether the superior end [b] admits [x]. *)
(* Interval.Bound.test.superior *)
(* [forall {A : Type}, (A -> A -> Comparison) -> Bound A -> A -> Bool] *)
Definition superior := fun {A : Type} (compare : A -> A -> Comparison) (b : Bound A) (x : A) .
  match b with
  | Bound.Closed c  => Ordered.less_than_or_equal_to compare x c
  | Bound.Open c    => Ordered.less_than compare x c
  | Bound.Unbounded => true
  end.

End test. (* Interval.Bound.test *)

Module inferiority. (* Interval.Bound.inferiority *)

(* Interval.Bound.inferiority.reflection *)
Theorem reflection
  : forall {A : Type} (compare : A -> A -> Comparison) (b : Bound A) (x : A),
      Assert (test.inferior compare b x) <-> Inferior compare b x.
Proof.
  intros A compare b x.
  match &b with | Closed a | Open a | Unbounded end.
  - simpl test.inferior, Inferior, Ordered.less_than_or_equal_to in |- *.
    match (&compare &a &x) with | | | end; simpl in |- *; divide et impera; intro h.
    + simpl (~ _) in |- *.
      intro e.
      ex &e quodlibet.
    + ipso I.
    + simpl (~ _) in |- *.
      intro e.
      ex &e quodlibet.
    + ipso I.
    + ex &h quodlibet.
    + ipso (&h (refl Comparison.Greater)).
  - simpl test.inferior, Inferior, Ordered.less_than in |- *.
    match (&compare &a &x) with | | | end; simpl in |- *; divide et impera; intro h.
    + quod idem est.
    + ipso I.
    + ex &h quodlibet.
    + ex &h quodlibet.
    + ex &h quodlibet.
    + ex &h quodlibet.
  - simpl test.inferior, Inferior in |- *.
    simpl in |- *.
    ipso (Biconditional.reflexivity Verum).
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Interval.Bound.inferiority.reflection) :: known ().

Module closed. (* Interval.Bound.inferiority.closed *)

(* Interval.Bound.inferiority.closed.specification *)
Theorem specification
  : forall {A : Type}
      {compare : A -> A -> Comparison}
      {lt : A -> A -> Prop}
      {C : Ordered compare lt}
      (a : A) (x : A),
    Inferior compare (Bound.Closed a) x <-> Closure.Reflexive lt a x.
Proof.
  intros A compare lt C a x.
  simpl Inferior, Closure.Reflexive in |- *.
  match (&compare &a &x) with | | | end |- c.
  - divide et impera.
    + intro n.
      ipso (disjoin _, (modus aequans (Ordered.comparison.strict.specification &a &x), &c)).
    + intro h.
      simpl (~ _) in |- *.
      intro e.
      ex &e quodlibet.
  - divide et impera.
    + intro n.
      ipso (disjoin (modus aequans (Ordered.comparison.equality.specification &a &x), &c), _).
    + intro h.
      simpl (~ _) in |- *.
      intro e.
      ex &e quodlibet.
  - divide et impera.
    + intro n.
      ex (&n (refl Comparison.Greater)) quodlibet.
    + intro h.
      match &h with | e | l end.
      * leibniz &e, (Ordered.comparison.reflexivity &x) in &c.
        ex &c quodlibet.
      * modus aequans (Ordered.comparison.strict.specification &a &x), &l |- d.
        leibniz &c in &d.
        ex &d quodlibet.
Qed.

End closed. (* Interval.Bound.inferiority.closed *)

Module open. (* Interval.Bound.inferiority.open *)

(* Interval.Bound.inferiority.open.specification *)
Theorem specification
  : forall {A : Type}
      {compare : A -> A -> Comparison}
      {lt : A -> A -> Prop}
      {C : Ordered compare lt}
      (a : A) (x : A),
    Inferior compare (Bound.Open a) x <-> lt a x.
Proof.
  intros A compare lt C a x.
  simpl Inferior in |- *.
  ipso (Ordered.comparison.strict.specification &a &x).
Qed.

End open. (* Interval.Bound.inferiority.open *)

Module unbounded. (* Interval.Bound.inferiority.unbounded *)

(* Interval.Bound.inferiority.unbounded.universality *)
Theorem universality
  : forall {A : Type} (compare : A -> A -> Comparison) (x : A), Inferior compare Bound.Unbounded x.
Proof.
  intros A compare x.
  simpl Inferior in |- *.
  ipso I.
Qed.

End unbounded. (* Interval.Bound.inferiority.unbounded *)

End inferiority. (* Interval.Bound.inferiority *)

(* [Superior compare (Closed c) x] is [Inferior compare (Closed x) c], and so for [Open]. *)
Module superiority. (* Interval.Bound.superiority *)

(* Interval.Bound.superiority.reflection *)
Theorem reflection
  : forall {A : Type} (compare : A -> A -> Comparison) (b : Bound A) (x : A),
      Assert (test.superior compare b x) <-> Superior compare b x.
Proof.
  intros A compare b x.
  match &b with | Closed c | Open c | Unbounded end.
  - simpl test.superior, Superior in |- *.
    let proof r := inferiority.reflection &compare (Bound.Closed &x) &c.
    simpl test.inferior, Inferior in &r.
    ipso &r.
  - simpl test.superior, Superior in |- *.
    let proof r := inferiority.reflection &compare (Bound.Open &x) &c.
    simpl test.inferior, Inferior in &r.
    ipso &r.
  - simpl test.superior, Superior in |- *.
    simpl in |- *.
    ipso (Biconditional.reflexivity Verum).
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Interval.Bound.superiority.reflection) :: known ().

Module closed. (* Interval.Bound.superiority.closed *)

(* Interval.Bound.superiority.closed.specification *)
Theorem specification
  : forall {A : Type}
      {compare : A -> A -> Comparison}
      {lt : A -> A -> Prop}
      {C : Ordered compare lt}
      (c : A) (x : A),
    Superior compare (Bound.Closed c) x <-> Closure.Reflexive lt x c.
Proof.
  intros A compare lt C c x.
  simpl Superior in |- *.
  lemma facto : Inferior &compare (Bound.Closed &x) &c <-> Closure.Reflexive &lt &x &c.
  {
    ipso (inferiority.closed.specification &x &c).
  }
  simpl Inferior in &facto.
  ipso facto.
Qed.

End closed. (* Interval.Bound.superiority.closed *)

Module open. (* Interval.Bound.superiority.open *)

(* Interval.Bound.superiority.open.specification *)
Theorem specification
  : forall {A : Type}
      {compare : A -> A -> Comparison}
      {lt : A -> A -> Prop}
      {C : Ordered compare lt}
      (c : A) (x : A),
    Superior compare (Bound.Open c) x <-> lt x c.
Proof.
  intros A compare lt C c x.
  simpl Superior in |- *.
  ipso (Ordered.comparison.strict.specification &x &c).
Qed.

End open. (* Interval.Bound.superiority.open *)

Module unbounded. (* Interval.Bound.superiority.unbounded *)

(* Interval.Bound.superiority.unbounded.universality *)
Theorem universality
  : forall {A : Type} (compare : A -> A -> Comparison) (x : A), Superior compare Bound.Unbounded x.
Proof.
  intros A compare x.
  simpl Superior in |- *.
  ipso I.
Qed.

End unbounded. (* Interval.Bound.superiority.unbounded *)

End superiority. (* Interval.Bound.superiority *)

End Bound. (* Interval.Bound *)

Abbreviation Bound := Bound.T.

(* The values between an [inferior] and a [superior] end, in the order [compare] decides. No
 * end holds [compare]: the type fixes the order that membership reads.
 *)
(* Interval.T *)
Inductive T {A : Type} (compare : A -> A -> Comparison) : Type :=
  | introduction : Bound A -> Bound A -> T compare.

Arguments introduction {A} compare inferior superior.

Abbreviation Interval := T.

(* The eliminator that [match ... per] takes, written out. *)
(* Interval.induction *)
Definition induction
  : forall (A : Type) (compare : A -> A -> Comparison) (P : Interval compare -> Prop),
      (forall (inferior : Bound A) (superior : Bound A),
        P (Interval.introduction compare inferior superior)) ->
      forall (i : Interval compare), P i
  := fun (A : Type) (compare : A -> A -> Comparison) (P : Interval compare -> Prop)
      (step : forall (inferior : Bound A) (superior : Bound A),
        P (Interval.introduction compare inferior superior))
      (i : Interval compare) .
      match i with
      | Interval.introduction _ inferior superior => step inferior superior
      end.

(* Interval.inferior *)
(* [forall {A : Type} {compare : A -> A -> Comparison}, Interval compare -> Bound A] *)
Definition inferior := fun {A : Type} {compare : A -> A -> Comparison} (i : Interval compare) .
  match i with
  | Interval.introduction _ b _ => b
  end.

(* Interval.superior *)
(* [forall {A : Type} {compare : A -> A -> Comparison}, Interval compare -> Bound A] *)
Definition superior := fun {A : Type} {compare : A -> A -> Comparison} (i : Interval compare) .
  match i with
  | Interval.introduction _ _ b => b
  end.

(* [x] lies in [i]: both its inferior and its superior end admit [x]. *)
(* Interval.Contains *)
(* [forall {A : Type} {compare : A -> A -> Comparison}, A -> Interval compare -> Prop] *)
Definition Contains := fun {A : Type} {compare : A -> A -> Comparison} (x : A) (i : Interval compare) .
  Bound.Inferior compare (inferior i) x /\ Bound.Superior compare (superior i) x.

Module test. (* Interval.test *)

(* Whether [x] lies in [i]. *)
(* Interval.test.member *)
(* [forall {A : Type} {compare : A -> A -> Comparison}, A -> Interval compare -> Bool] *)
Definition member := fun {A : Type} {compare : A -> A -> Comparison} (x : A) (i : Interval compare) .
  Bound.test.inferior compare (inferior i) x && Bound.test.superior compare (superior i) x.

End test. (* Interval.test *)

Module membership. (* Interval.membership *)

(* Interval.membership.reflection *)
Theorem reflection
  : forall {A : Type} {compare : A -> A -> Comparison} (x : A) (i : Interval compare),
      Assert (test.member x i) <-> Contains x i.
Proof.
  intros A compare x i.
  simpl test.member, Contains in |- *.
  ipso
    (Biconditional.transitivity
      (Assert.conjunction
        (Bound.test.inferior &compare (inferior &i) &x) (Bound.test.superior &compare (superior &i) &x))
      (Conjunction.congruence
        (Bound.inferiority.reflection &compare (inferior &i) &x)
        (Bound.superiority.reflection &compare (superior &i) &x))).
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Interval.membership.reflection) :: known ().

End membership. (* Interval.membership *)

End Interval. (* Interval *)

Abbreviation Interval := Interval.T.

Instance Interval_container
  : forall {A : Type} {compare : A -> A -> Comparison}, Container (Interval compare) A :=
  fun (A : Type) (compare : A -> A -> Comparison) .
    ({| Container.Contains := @Interval.Contains A compare |}).
