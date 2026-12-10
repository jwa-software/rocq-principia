(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Former.Assert.
From Principia Require Import Types.Former.Extended.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Ordered.

Local Unset Elimination Schemes.

Module Interval. (* Interval *)

(* An end of an interval: [Closed a] holds the value [a], and [Open e] stops short of
 * the point [e], which may be [-inf] or [+inf]. The field that holds an end gives its
 * side.
 *)
Module Endpoint. (* Interval.Endpoint *)

(* Interval.Endpoint.T *)
Inductive T (A : \Universe) : \Universe :=
  | Closed : A -> T A
  | Open   : Extended A -> T A.

Arguments Closed {A} a.
Arguments Open   {A} e.

Abbreviation Endpoint := T.

(* The eliminator that [match ... per] takes, written out. *)
(* Interval.Endpoint.induction *)
(* [\forall (A : \Universe) (P : Endpoint A -> \Prop),
 *    (\forall (a : A), P (Closed a)) -> (\forall (e : Extended A), P (Open e)) ->
 *    \forall (b : Endpoint A), P b]
 *)
Definition induction
  : \forall (A : \Universe) (P : Endpoint A -> \Prop),
      (\forall (a : A), P (Endpoint.Closed a)) ->
      (\forall (e : Extended A), P (Endpoint.Open e)) ->
      \forall (b : Endpoint A), P b
  := fun (A : \Universe) (P : Endpoint A -> \Prop)
      (closed : \forall (a : A), P (Endpoint.Closed a))
      (open : \forall (e : Extended A), P (Endpoint.Open e))
      (b : Endpoint A) .
      match b with
      | Endpoint.Closed a => closed a
      | Endpoint.Open e   => open e
      end.

(* The inferior end [b] admits [x], in the order [lt]: [x] is not below [a] for [Closed a],
 * and [Finite x] is above [e] for [Open e].
 *)
(* Interval.Endpoint.Inferior *)
(* [\forall {A : \Universe}, (A -> A -> \Prop) -> Endpoint A -> A -> \Prop] *)
Definition Inferior := fun {A : \Universe} (lt : A -> A -> \Prop) (b : Endpoint A) (x : A) .
  match b with
  | Endpoint.Closed a => \neg (lt x a)
  | Endpoint.Open   e => Extended.LessThan lt e (Finite x)
  end.

(* The superior end [b] admits [x], in the order [lt]: [x] is not above [c] for [Closed c],
 * and [Finite x] is below [e] for [Open e].
 *)
(* Interval.Endpoint.Superior *)
(* [\forall {A : \Universe}, (A -> A -> \Prop) -> Endpoint A -> A -> \Prop] *)
Definition Superior := fun {A : \Universe} (lt : A -> A -> \Prop) (b : Endpoint A) (x : A) .
  match b with
  | Endpoint.Closed c => \neg (lt c x)
  | Endpoint.Open   e => Extended.LessThan lt (Finite x) e
  end.

Module test. (* Interval.Endpoint.test *)

(* Whether the inferior end [b] admits [x]. *)
(* Interval.Endpoint.test.inferior *)
(* [\forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop},
 *    Ordered lt -> Endpoint A -> A -> Bool]
 *)
Definition inferior
  := fun {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop} {O : Ordered lt}
      (b : Endpoint A) (x : A) .
  match b with
  | Endpoint.Closed a => (a \less_than_or_equal_to x)
  | Endpoint.Open   e => (e \less_than (Finite x))
  end.

(* Whether the superior end [b] admits [x]. *)
(* Interval.Endpoint.test.superior *)
(* [\forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop},
 *    Ordered lt -> Endpoint A -> A -> Bool]
 *)
Definition superior
  := fun {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop} {O : Ordered lt}
      (b : Endpoint A) (x : A) .
  match b with
  | Endpoint.Closed c => (x \less_than_or_equal_to c)
  | Endpoint.Open   e => ((Finite x) \less_than e)
  end.

End test. (* Interval.Endpoint.test *)

Module Law. (* Interval.Endpoint.Law *)

Module inferiority. (* Interval.Endpoint.Law.inferiority *)

(* Interval.Endpoint.Law.inferiority.reflection *)
Theorem reflection
  : \forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop} {O : Ordered lt}
      (b : Endpoint A) (x : A),
      Assert (test.inferior b x) \Biconditional Inferior lt b x.
Proof.
  intros A E lt O b x.
  match &b with | Closed a | Open e end.
  - simpl test.inferior, Inferior, (\less_than_or_equal_to) in |- *.
    match (&x \less_than &a) with | true | false end |- c;
      simpl in |- *;
      divide et impera.
    + quod est absurdum.
    + intro n.
      ex (&n (modus aequans (Ordered.reflection &x &a), &c)) quodlibet.
    + intros v l.
      let proof t := modus aequans (Ordered.reflection &x &a), &l.
      leibniz &c in &t.
      ex &t quodlibet.
    + intro n.
      ipso I.
  - simpl test.inferior, Inferior in |- *.
    let proof facto
      := Biconditional.Law.transitivity (Assert.Law.specification _)
          (Ordered.reflection &e (Finite &x)).
    ipso facto.
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Interval.Endpoint.Law.inferiority.reflection) :: known ().

Module closed. (* Interval.Endpoint.Law.inferiority.closed *)

(* Interval.Endpoint.Law.inferiority.closed.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop} {O : Ordered lt} (a : A) (x : A),
      Inferior lt (Endpoint.Closed a) x \Biconditional Closure.Reflexive lt a x.
Proof.
  intros A E lt O a x.
  simpl Inferior in |- *.
  divide et impera.
  - intro n.
    match (Ordered.trichotomy &a &x) : Disjunction with
    | introduction_left l | introduction_right rest
    end.
    + disj _, &l.
    + match &rest : Disjunction with | introduction_left e | introduction_right g end.
      * disj &e, _.
      * ex (&n &g) quodlibet.
  - intros h l.
    match &h : Disjunction with | introduction_left e | introduction_right g end.
    + leibniz &e in &l.
      ex (Ordered.irreflexivity &x &l) quodlibet.
    + ex (Ordered.irreflexivity &a (Ordered.transitivity &a &x &a &g &l)) quodlibet.
Qed.

End closed. (* Interval.Endpoint.Law.inferiority.closed *)

Module open. (* Interval.Endpoint.Law.inferiority.open *)

(* Interval.Endpoint.Law.inferiority.open.specification *)
Theorem specification
  : \forall {A : \Universe} (lt : A -> A -> \Prop) (a : A) (x : A),
      Inferior lt (Endpoint.Open (Finite a)) x \Biconditional lt a x.
Proof.
  intros A lt a x.
  simpl Inferior in |- *.
  ipso (Extended.Law.order.embedding &lt &a &x).
Qed.

End open. (* Interval.Endpoint.Law.inferiority.open *)

Module negative. (* Interval.Endpoint.Law.inferiority.negative *)

(* Interval.Endpoint.Law.inferiority.negative.universality *)
Theorem universality
  : \forall {A : \Universe} (lt : A -> A -> \Prop) (x : A),
      Inferior lt (Endpoint.Open -inf) x.
Proof.
  intros A lt x.
  simpl Inferior, Extended.LessThan in |- *.
  ipso I.
Qed.

End negative. (* Interval.Endpoint.Law.inferiority.negative *)

Module positive. (* Interval.Endpoint.Law.inferiority.positive *)

(* Interval.Endpoint.Law.inferiority.positive.exclusion *)
Theorem exclusion
  : \forall {A : \Universe} (lt : A -> A -> \Prop) (x : A),
      \neg Inferior lt (Endpoint.Open +inf) x.
Proof.
  intros A lt x.
  simpl Inferior, Extended.LessThan, (\neg _) in |- *.
  quod est absurdum.
Qed.

End positive. (* Interval.Endpoint.Law.inferiority.positive *)

End inferiority. (* Interval.Endpoint.Law.inferiority *)

(* [Superior lt (Closed c) x] is [Inferior lt (Closed x) c]. *)
Module superiority. (* Interval.Endpoint.Law.superiority *)

(* Interval.Endpoint.Law.superiority.reflection *)
Theorem reflection
  : \forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop} {O : Ordered lt}
      (b : Endpoint A) (x : A),
      Assert (test.superior b x) \Biconditional Superior lt b x.
Proof.
  intros A E lt O b x.
  match &b with | Closed c | Open e end.
  - simpl test.superior, Superior in |- *.
    let proof r := inferiority.reflection (Endpoint.Closed &x) &c.
    simpl test.inferior, Inferior in &r.
    ipso &r.
  - simpl test.superior, Superior in |- *.
    let proof facto
      := Biconditional.Law.transitivity (Assert.Law.specification _)
          (Ordered.reflection (Finite &x) &e).
    ipso facto.
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Interval.Endpoint.Law.superiority.reflection) :: known ().

Module closed. (* Interval.Endpoint.Law.superiority.closed *)

(* Interval.Endpoint.Law.superiority.closed.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop} {O : Ordered lt} (c : A) (x : A),
      Superior lt (Endpoint.Closed c) x \Biconditional Closure.Reflexive lt x c.
Proof.
  intros A E lt O c x.
  simpl Superior in |- *.
  lemma facto : Inferior &lt (Endpoint.Closed &x) &c \Biconditional Closure.Reflexive &lt &x &c.
  {
    ipso (inferiority.closed.specification &x &c).
  }
  simpl Inferior in facto.
  ipso facto.
Qed.

End closed. (* Interval.Endpoint.Law.superiority.closed *)

Module open. (* Interval.Endpoint.Law.superiority.open *)

(* Interval.Endpoint.Law.superiority.open.specification *)
Theorem specification
  : \forall {A : \Universe} (lt : A -> A -> \Prop) (c : A) (x : A),
      Superior lt (Endpoint.Open (Finite c)) x \Biconditional lt x c.
Proof.
  intros A lt c x.
  simpl Superior in |- *.
  ipso (Extended.Law.order.embedding &lt &x &c).
Qed.

End open. (* Interval.Endpoint.Law.superiority.open *)

Module positive. (* Interval.Endpoint.Law.superiority.positive *)

(* Interval.Endpoint.Law.superiority.positive.universality *)
Theorem universality
  : \forall {A : \Universe} (lt : A -> A -> \Prop) (x : A),
      Superior lt (Endpoint.Open +inf) x.
Proof.
  intros A lt x.
  simpl Superior, Extended.LessThan in |- *.
  ipso I.
Qed.

End positive. (* Interval.Endpoint.Law.superiority.positive *)

Module negative. (* Interval.Endpoint.Law.superiority.negative *)

(* Interval.Endpoint.Law.superiority.negative.exclusion *)
Theorem exclusion
  : \forall {A : \Universe} (lt : A -> A -> \Prop) (x : A),
      \neg Superior lt (Endpoint.Open -inf) x.
Proof.
  intros A lt x.
  simpl Superior, Extended.LessThan, (\neg _) in |- *.
  quod est absurdum.
Qed.

End negative. (* Interval.Endpoint.Law.superiority.negative *)

End superiority. (* Interval.Endpoint.Law.superiority *)

End Law. (* Interval.Endpoint.Law *)

End Endpoint. (* Interval.Endpoint *)

Abbreviation Endpoint := Endpoint.T.

End Interval. (* Interval *)
