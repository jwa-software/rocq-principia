(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Former.Assert.
From Principia Require Import Types.Former.Extended.
From Principia Require Import Types.Typeclass.Container.
From Principia Require Import Types.Typeclass.Ordered.

Local Unset Elimination Schemes.

Local Open Scope principia_bool_scope.

Module Interval. (* Interval *)

(* An end of an interval: [Closed a] holds the value [a], and [Open e] stops short of
 * the point [e], which may be [-inf] or [+inf]. The field that holds an end gives its
 * side.
 *)
Module Endpoint. (* Interval.Endpoint *)

(* Interval.Endpoint.T *)
Inductive T (A : Type) : Type :=
  | Closed : A -> T A
  | Open   : Extended A -> T A.

Arguments Closed {A} a.
Arguments Open   {A} e.

Abbreviation Endpoint := T.

(* The eliminator that [match ... per] takes, written out. *)
(* Interval.Endpoint.induction *)
(* [forall (A : Type) (P : Endpoint A -> Prop),
 *    (forall (a : A), P (Closed a)) -> (forall (e : Extended A), P (Open e)) ->
 *    forall (b : Endpoint A), P b]
 *)
Definition induction
  : forall (A : Type) (P : Endpoint A -> Prop),
      (forall (a : A), P (Endpoint.Closed a)) ->
      (forall (e : Extended A), P (Endpoint.Open e)) ->
      forall (b : Endpoint A), P b
  := fun (A : Type) (P : Endpoint A -> Prop)
      (closed : forall (a : A), P (Endpoint.Closed a))
      (open : forall (e : Extended A), P (Endpoint.Open e))
      (b : Endpoint A) .
      match b with
      | Endpoint.Closed a => closed a
      | Endpoint.Open e   => open e
      end.

(* The inferior end [b] admits [x], in the order of [compare]: [x] is at least [a] for
 * [Closed a], and [Finite x] is greater than [e] for [Open e].
 *)
(* Interval.Endpoint.Inferior *)
(* [forall {A : Type}, (A -> A -> Comparison) -> Endpoint A -> A -> Prop] *)
Definition Inferior := fun {A : Type} (compare : A -> A -> Comparison) (b : Endpoint A) (x : A) .
  match b with
  | Endpoint.Closed a => ~ (compare a x = Comparison.Greater)
  | Endpoint.Open e   => Extended.compare compare e (Finite x) = Comparison.Less
  end.

(* The superior end [b] admits [x], in the order of [compare]: [x] is at most [c] for
 * [Closed c], and [Finite x] is less than [e] for [Open e].
 *)
(* Interval.Endpoint.Superior *)
(* [forall {A : Type}, (A -> A -> Comparison) -> Endpoint A -> A -> Prop] *)
Definition Superior := fun {A : Type} (compare : A -> A -> Comparison) (b : Endpoint A) (x : A) .
  match b with
  | Endpoint.Closed c => ~ (compare x c = Comparison.Greater)
  | Endpoint.Open e   => Extended.compare compare (Finite x) e = Comparison.Less
  end.

Module test. (* Interval.Endpoint.test *)

(* Whether the inferior end [b] admits [x]. *)
(* Interval.Endpoint.test.inferior *)
(* [forall {A : Type}, (A -> A -> Comparison) -> Endpoint A -> A -> Bool] *)
Definition inferior := fun {A : Type} (compare : A -> A -> Comparison) (b : Endpoint A) (x : A) .
  match b with
  | Endpoint.Closed a => Ordered.less_than_or_equal_to compare a x
  | Endpoint.Open e   => Ordered.less_than (Extended.compare compare) e (Finite x)
  end.

(* Whether the superior end [b] admits [x]. *)
(* Interval.Endpoint.test.superior *)
(* [forall {A : Type}, (A -> A -> Comparison) -> Endpoint A -> A -> Bool] *)
Definition superior := fun {A : Type} (compare : A -> A -> Comparison) (b : Endpoint A) (x : A) .
  match b with
  | Endpoint.Closed c => Ordered.less_than_or_equal_to compare x c
  | Endpoint.Open e   => Ordered.less_than (Extended.compare compare) (Finite x) e
  end.

End test. (* Interval.Endpoint.test *)

Module Law. (* Interval.Endpoint.Law *)

Module inferiority. (* Interval.Endpoint.Law.inferiority *)

(* Interval.Endpoint.Law.inferiority.reflection *)
Theorem reflection
  : forall {A : Type} (compare : A -> A -> Comparison) (b : Endpoint A) (x : A),
      Assert (test.inferior compare b x) <-> Inferior compare b x.
Proof.
  intros A compare b x.
  match &b with | Closed a | Open e end.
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
    match (Extended.compare &compare &e (Finite &x)) with | | | end;
      simpl in |- *;
      divide et impera;
      intro h.
    + quod idem est.
    + ipso I.
    + ex &h quodlibet.
    + ex &h quodlibet.
    + ex &h quodlibet.
    + ex &h quodlibet.
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Interval.Endpoint.Law.inferiority.reflection) :: known ().

Module closed. (* Interval.Endpoint.Law.inferiority.closed *)

(* Interval.Endpoint.Law.inferiority.closed.specification *)
Theorem specification
  : forall {A : Type}
      {compare : A -> A -> Comparison}
      {lt : A -> A -> Prop}
      {C : Ordered compare lt}
      (a : A) (x : A),
    Inferior compare (Endpoint.Closed a) x <-> Closure.Reflexive lt a x.
Proof.
  intros A compare lt C a x.
  simpl Inferior, Closure.Reflexive in |- *.
  match (&compare &a &x) with | | | end |- c.
  - divide et impera.
    + intro n.
      ipso (disjoin _, (modus aequans (Ordered.Law.comparison.strict.specification &a &x), &c)).
    + intro h.
      simpl (~ _) in |- *.
      intro e.
      ex &e quodlibet.
  - divide et impera.
    + intro n.
      ipso (disjoin (modus aequans (Ordered.Law.comparison.equality.specification &a &x), &c), _).
    + intro h.
      simpl (~ _) in |- *.
      intro e.
      ex &e quodlibet.
  - divide et impera.
    + intro n.
      ex (&n (refl Comparison.Greater)) quodlibet.
    + intro h.
      match &h with | e | l end.
      * leibniz &e, (Ordered.Law.comparison.reflexivity &x) in &c.
        ex &c quodlibet.
      * modus aequans (Ordered.Law.comparison.strict.specification &a &x), &l |- d.
        leibniz &c in &d.
        ex &d quodlibet.
Qed.

End closed. (* Interval.Endpoint.Law.inferiority.closed *)

Module open. (* Interval.Endpoint.Law.inferiority.open *)

(* Interval.Endpoint.Law.inferiority.open.specification *)
Theorem specification
  : forall {A : Type}
      {compare : A -> A -> Comparison}
      {lt : A -> A -> Prop}
      {C : Ordered compare lt}
      (a : A) (x : A),
    Inferior compare (Endpoint.Open (Finite a)) x <-> lt a x.
Proof.
  intros A compare lt C a x.
  simpl Inferior, Extended.compare in |- *.
  ipso (Ordered.Law.comparison.strict.specification &a &x).
Qed.

End open. (* Interval.Endpoint.Law.inferiority.open *)

Module negative. (* Interval.Endpoint.Law.inferiority.negative *)

(* Interval.Endpoint.Law.inferiority.negative.universality *)
Theorem universality
  : forall {A : Type} (compare : A -> A -> Comparison) (x : A),
      Inferior compare (Endpoint.Open -inf) x.
Proof.
  intros A compare x.
  simpl Inferior, Extended.compare in |- *.
  quod idem est.
Qed.

End negative. (* Interval.Endpoint.Law.inferiority.negative *)

Module positive. (* Interval.Endpoint.Law.inferiority.positive *)

(* Interval.Endpoint.Law.inferiority.positive.exclusion *)
Theorem exclusion
  : forall {A : Type} (compare : A -> A -> Comparison) (x : A),
      ~ Inferior compare (Endpoint.Open +inf) x.
Proof.
  intros A compare x.
  simpl Inferior, Extended.compare, (~ _) in |- *.
  intro e.
  ex &e quodlibet.
Qed.

End positive. (* Interval.Endpoint.Law.inferiority.positive *)

End inferiority. (* Interval.Endpoint.Law.inferiority *)

(* [Superior compare (Closed c) x] is [Inferior compare (Closed x) c]. *)
Module superiority. (* Interval.Endpoint.Law.superiority *)

(* Interval.Endpoint.Law.superiority.reflection *)
Theorem reflection
  : forall {A : Type} (compare : A -> A -> Comparison) (b : Endpoint A) (x : A),
      Assert (test.superior compare b x) <-> Superior compare b x.
Proof.
  intros A compare b x.
  match &b with | Closed c | Open e end.
  - simpl test.superior, Superior in |- *.
    let proof r := inferiority.reflection &compare (Endpoint.Closed &x) &c.
    simpl test.inferior, Inferior in &r.
    ipso &r.
  - simpl test.superior, Superior, Ordered.less_than in |- *.
    match (Extended.compare &compare (Finite &x) &e) with | | | end;
      simpl in |- *;
      divide et impera;
      intro h.
    + quod idem est.
    + ipso I.
    + ex &h quodlibet.
    + ex &h quodlibet.
    + ex &h quodlibet.
    + ex &h quodlibet.
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Interval.Endpoint.Law.superiority.reflection) :: known ().

Module closed. (* Interval.Endpoint.Law.superiority.closed *)

(* Interval.Endpoint.Law.superiority.closed.specification *)
Theorem specification
  : forall {A : Type}
      {compare : A -> A -> Comparison}
      {lt : A -> A -> Prop}
      {C : Ordered compare lt}
      (c : A) (x : A),
    Superior compare (Endpoint.Closed c) x <-> Closure.Reflexive lt x c.
Proof.
  intros A compare lt C c x.
  simpl Superior in |- *.
  lemma facto : Inferior &compare (Endpoint.Closed &x) &c <-> Closure.Reflexive &lt &x &c.
  {
    ipso (inferiority.closed.specification &x &c).
  }
  simpl Inferior in &facto.
  ipso facto.
Qed.

End closed. (* Interval.Endpoint.Law.superiority.closed *)

Module open. (* Interval.Endpoint.Law.superiority.open *)

(* Interval.Endpoint.Law.superiority.open.specification *)
Theorem specification
  : forall {A : Type}
      {compare : A -> A -> Comparison}
      {lt : A -> A -> Prop}
      {C : Ordered compare lt}
      (c : A) (x : A),
    Superior compare (Endpoint.Open (Finite c)) x <-> lt x c.
Proof.
  intros A compare lt C c x.
  simpl Superior, Extended.compare in |- *.
  ipso (Ordered.Law.comparison.strict.specification &x &c).
Qed.

End open. (* Interval.Endpoint.Law.superiority.open *)

Module positive. (* Interval.Endpoint.Law.superiority.positive *)

(* Interval.Endpoint.Law.superiority.positive.universality *)
Theorem universality
  : forall {A : Type} (compare : A -> A -> Comparison) (x : A),
      Superior compare (Endpoint.Open +inf) x.
Proof.
  intros A compare x.
  simpl Superior, Extended.compare in |- *.
  quod idem est.
Qed.

End positive. (* Interval.Endpoint.Law.superiority.positive *)

Module negative. (* Interval.Endpoint.Law.superiority.negative *)

(* Interval.Endpoint.Law.superiority.negative.exclusion *)
Theorem exclusion
  : forall {A : Type} (compare : A -> A -> Comparison) (x : A),
      ~ Superior compare (Endpoint.Open -inf) x.
Proof.
  intros A compare x.
  simpl Superior, Extended.compare, (~ _) in |- *.
  intro e.
  ex &e quodlibet.
Qed.

End negative. (* Interval.Endpoint.Law.superiority.negative *)

End superiority. (* Interval.Endpoint.Law.superiority *)

End Law. (* Interval.Endpoint.Law *)

End Endpoint. (* Interval.Endpoint *)

Abbreviation Endpoint := Endpoint.T.

(* The values between an [inferior] and a [superior] end, in the order [compare] decides. No
 * end holds [compare]: the type fixes the order that membership reads.
 *)
(* Interval.T *)
Inductive T {A : Type} (compare : A -> A -> Comparison) : Type :=
  | introduction : Endpoint A -> Endpoint A -> T compare.

Arguments introduction {A} compare inferior superior.

Abbreviation Interval := T.

(* The eliminator that [match ... per] takes, written out. *)
(* Interval.induction *)
Definition induction
  : forall (A : Type) (compare : A -> A -> Comparison) (P : Interval compare -> Prop),
      (forall (inferior : Endpoint A) (superior : Endpoint A),
        P (Interval.introduction compare inferior superior)) ->
      forall (i : Interval compare), P i
  := fun (A : Type) (compare : A -> A -> Comparison) (P : Interval compare -> Prop)
      (step : forall (inferior : Endpoint A) (superior : Endpoint A),
        P (Interval.introduction compare inferior superior))
      (i : Interval compare) .
      match i with
      | Interval.introduction _ inferior superior => step inferior superior
      end.

(* Interval.inferior *)
(* [forall {A : Type} {compare : A -> A -> Comparison}, Interval compare -> Endpoint A] *)
Definition inferior := fun {A : Type} {compare : A -> A -> Comparison} (i : Interval compare) .
  match i with
  | Interval.introduction _ b _ => b
  end.

(* Interval.superior *)
(* [forall {A : Type} {compare : A -> A -> Comparison}, Interval compare -> Endpoint A] *)
Definition superior := fun {A : Type} {compare : A -> A -> Comparison} (i : Interval compare) .
  match i with
  | Interval.introduction _ _ b => b
  end.

(* [x] lies in [i]: both its inferior and its superior end admit [x]. *)
(* Interval.Contains *)
(* [forall {A : Type} {compare : A -> A -> Comparison}, A -> Interval compare -> Prop] *)
Definition Contains := fun {A : Type} {compare : A -> A -> Comparison} (x : A) (i : Interval compare) .
  Endpoint.Inferior compare (inferior i) x /\ Endpoint.Superior compare (superior i) x.

Module test. (* Interval.test *)

(* Whether [x] lies in [i]. *)
(* Interval.test.member *)
(* [forall {A : Type} {compare : A -> A -> Comparison}, A -> Interval compare -> Bool] *)
Definition member := fun {A : Type} {compare : A -> A -> Comparison} (x : A) (i : Interval compare) .
  Endpoint.test.inferior compare (inferior i) x && Endpoint.test.superior compare (superior i) x.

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
        (Endpoint.test.inferior &compare (inferior &i) &x)
        (Endpoint.test.superior &compare (superior &i) &x))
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
