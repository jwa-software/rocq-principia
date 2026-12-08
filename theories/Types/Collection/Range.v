(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Monoid.
From Principia Require Import Algebra.Semi.Group.
From Principia Require Import Core.All.
From Principia Require Import Relation.Accessible.
From Principia Require Import Relation.Induction.
From Principia Require Import Relation.WF.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Derived.Power.
From Principia Require Import Types.Former.Assert.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat.Fast.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Number.Nat0.Fast.
From Principia Require Import Types.Typeclass.Container.
From Principia Require Import Types.Typeclass.Iterable.
From Principia Require Import Types.Typeclass.Iterator.
From Principia Require Import Types.Typeclass.Ordered.

Local Unset Elimination Schemes.

Local Open Scope principia_bool_scope.

Module Range. (* Range *)

(* The values from [inferior] up to [superior], [superior] left out, one in every [stride]
 * [step]s. [steps a b] counts the [step]s from [a] to [b], and [compare] is the order that
 * membership reads; the type fixes all three, so two ranges of one type walk alike.
 *)
(* Range.T *)
Inductive T {A : Type} (step : A -> A) (steps : A -> A -> Nat0.Fast) (compare : A -> A -> Comparison)
  : Type :=
  | introduction : A -> A -> Nat.Fast -> T step steps compare.

Arguments introduction {A} step steps compare inferior superior stride.

Abbreviation Range := T.

(* The eliminator that [match ... per] takes, written out. *)
(* Range.induction *)
Definition induction
  : forall (A : Type) (step : A -> A) (steps : A -> A -> Nat0.Fast)
      (compare : A -> A -> Comparison) (P : Range step steps compare -> Prop),
      (forall (inferior : A) (superior : A) (stride : Nat.Fast),
        P (Range.introduction step steps compare inferior superior stride)) ->
      forall (r : Range step steps compare), P r
  := fun (A : Type) (step : A -> A) (steps : A -> A -> Nat0.Fast)
      (compare : A -> A -> Comparison) (P : Range step steps compare -> Prop)
      (form : forall (inferior : A) (superior : A) (stride : Nat.Fast),
        P (Range.introduction step steps compare inferior superior stride))
      (r : Range step steps compare) .
      match r with
      | Range.introduction _ _ _ inferior superior stride => form inferior superior stride
      end.

(* Range.inferior *)
(* [forall {A : Type} {step : A -> A} {steps : A -> A -> Nat0.Fast}
 *    {compare : A -> A -> Comparison}, Range step steps compare -> A]
 *)
Definition inferior :=
  fun {A : Type} {step : A -> A} {steps : A -> A -> Nat0.Fast} {compare : A -> A -> Comparison}
    (r : Range step steps compare) .
    match r with
    | Range.introduction _ _ _ a _ _ => a
    end.

(* Range.superior *)
(* [forall {A : Type} {step : A -> A} {steps : A -> A -> Nat0.Fast}
 *    {compare : A -> A -> Comparison}, Range step steps compare -> A]
 *)
Definition superior :=
  fun {A : Type} {step : A -> A} {steps : A -> A -> Nat0.Fast} {compare : A -> A -> Comparison}
    (r : Range step steps compare) .
    match r with
    | Range.introduction _ _ _ _ b _ => b
    end.

(* Range.stride *)
(* [forall {A : Type} {step : A -> A} {steps : A -> A -> Nat0.Fast}
 *    {compare : A -> A -> Comparison}, Range step steps compare -> Nat.Fast]
 *)
Definition stride :=
  fun {A : Type} {step : A -> A} {steps : A -> A -> Nat0.Fast} {compare : A -> A -> Comparison}
    (r : Range step steps compare) .
    match r with
    | Range.introduction _ _ _ _ _ s => s
    end.

(* [step] taken [n] times from [a]: the [n]-th power of [step] under composition, which
 * [Power.nat0.fast] builds on the bits of [n].
 *)
(* Range.advance *)
(* [forall {A : Type}, (A -> A) -> Nat0.Fast -> A -> A] *)
Definition advance := fun {A : Type} (step : A -> A) (n : Nat0.Fast) (a : A) .
  Power.nat0.fast (fun (f : A -> A) (g : A -> A) (x : A) . f (g x)) (fun (x : A) . x) n step a.

(* A state of the walk holds the element to give next, the [step]s left, and the stride:
 * [next] sees the state alone, so the stride rides along to tell it how far to go. No
 * [step] is left, and the walk ends; else it gives the element and goes a stride on.
 *)
(* Range.next *)
(* [forall {A : Type}, (A -> A) -> A \Product Nat0.Fast \Product Nat.Fast
 *    -> Option (A \Product (A \Product Nat0.Fast \Product Nat.Fast))]
 *)
Definition next := fun {A : Type} (step : A -> A) (s : A \Product Nat0.Fast \Product Nat.Fast) .
  match s with
  | ((a \product Nat0.Fast.Zero) \product _) => None
  | ((a \product (Nat0.Fast.Positive k)) \product d) =>
      Some (a \product
        (((advance step (Nat0.Fast.Positive d) a) \product
          (Nat0.Fast.sub.saturating (Nat0.Fast.Positive k) (Nat0.Fast.Positive d))) \product
        d))
  end.

(* The well-foundedness of the walk: each step spends at least one of the [step]s left, and
 * [Nat0.Fast]'s [<] is well founded. It ends in [Defined] so that a walk computes.
 *)
(* Range.wf *)
Theorem wf
  : forall {A : Type} (step : A -> A),
      WF (fun (s' : A \Product Nat0.Fast \Product Nat.Fast)
        (s : A \Product Nat0.Fast \Product Nat.Fast) .
            forsome (a : A), next step s = Some (a \product s')).
Proof.
  intros A step.
  lemma decrease
    : forall (s' : &A \Product Nat0.Fast \Product Nat.Fast)
        (s : &A \Product Nat0.Fast \Product Nat.Fast),
        (forsome (a : &A), next &step s = Some (a \product s')) ->
        (\pi_2 (\pi_1 s') < \pi_2 (\pi_1 s))%nat0_fast.
  {
    intros s' s h.
    match &h with | a e end.
    match &s with | p d end.
    match &p with | c k end.
    match &k with | | q end.
    - ex &e quodlibet.
    - simpl next in &e.
      let proof same := Option.Law.some.injectivity &e.
      congru \pi_2, &same |- later.
      simpl in &later.
      leibniz <- &later in |- *.
      simpl in |- *.
      mutatis mutandis in |- *.
      match (Ordered.Law.order.strict.trichotomy
              (Nat0.Positive (Nat.Fast.convert.into.nat &d))
              (Nat0.Positive (Nat.Fast.convert.into.nat &q)))
        with | below | rest end.
      + let proof whole :=
          Nat0.Law.subtraction.saturating.specification (Closure.Reflexive.Law.inclusion _ _ &below).
        simpl Nat0.LessThan in |- *.
        exists (Nat.Fast.convert.into.nat &d).
        ipso (trans (Nat0.Law.addition.commutativity _ _), &whole).
      + lemma short
          : (Nat0.Positive (Nat.Fast.convert.into.nat &q)
            <= Nat0.Positive (Nat.Fast.convert.into.nat &d))%n0.
        {
          match &rest with | equal | above end.
          - leibniz &equal in |- *.
            ipso (disjoin (refl _), _).
          - disj _, &above.
        }
        leibniz (Nat0.Law.subtraction.saturating.truncation &short) in |- *.
        simpl Nat0.LessThan in |- *.
        exists (Nat.Fast.convert.into.nat &q).
        quod idem est.
  }
  lemma reach
    : forall (b : Nat0.Fast),
        Accessible (<)%nat0_fast b ->
        forall (s : &A \Product Nat0.Fast \Product Nat.Fast),
          (\pi_2 (\pi_1 s) < b)%nat0_fast ->
          Accessible
            (fun (s' : &A \Product Nat0.Fast \Product Nat.Fast)
              (s : &A \Product Nat0.Fast \Product Nat.Fast) .
              forsome (a : &A), next &step s = Some (a \product s'))
            s.
  {
    lemma descent
      : Induction.Step (<)%nat0_fast
          (fun (b : Nat0.Fast) .
            forall (s : &A \Product Nat0.Fast \Product Nat.Fast),
              (\pi_2 (\pi_1 s) < b)%nat0_fast ->
              Accessible
                (fun (s' : &A \Product Nat0.Fast \Product Nat.Fast)
                  (s : &A \Product Nat0.Fast \Product Nat.Fast) .
                  forsome (a : &A), next &step s = Some (a \product s'))
                s).
    {
      intros b recurse s r.
      let proof facto := Accessible.introduction
        (fun (y : A \Product Nat0.Fast \Product Nat.Fast)
            (h : forsome (a : A), next step s = Some (a \product y)) .
          recurse (\pi_2 (\pi_1 s)) r y (decrease y s h)).
      ipso facto.
    }
    intros b a.
    ipso (Accessible.recursion &descent &b &a).
  }
  ipso {| WF.accessibility :=
            fun (s : A \Product Nat0.Fast \Product Nat.Fast) .
              Accessible.introduction
                (fun (y : A \Product Nat0.Fast \Product Nat.Fast)
                    (h : forsome (a : A), next step s = Some (a \product y)) .
                  reach (\pi_2 (\pi_1 s)) (WF.accessibility (\pi_2 (\pi_1 s))) y
                    (decrease y s h)) |}.
Defined.

(* The walk as an iterator. A [Definition], not an instance: an instance would make every
 * triple of this type iterate so.
 *)
(* Range.iterator *)
(* [forall {A : Type}, (A -> A) -> Iterator (A \Product Nat0.Fast \Product Nat.Fast) A] *)
Definition iterator := fun {A : Type} (step : A -> A) .
  ({| Iterator.next := next step ; Iterator.wf := wf step |}
    : Iterator (A \Product Nat0.Fast \Product Nat.Fast) A).

Module convert. (* Range.convert *)

Module into. (* Range.convert.into *)

(* The elements in the order the walk gives them. *)
(* Range.convert.into.list *)
(* [forall {A : Type} {step : A -> A} {steps : A -> A -> Nat0.Fast}
 *    {compare : A -> A -> Comparison}, Range step steps compare -> List A]
 *)
Definition list :=
  fun {A : Type} {step : A -> A} {steps : A -> A -> Nat0.Fast} {compare : A -> A -> Comparison}
    (r : Range step steps compare) .
    List.convert.from.iterator (I := iterator step)
      (((inferior r) \product (steps (inferior r) (superior r))) \product (stride r)).

End into. (* Range.convert.into *)

End convert. (* Range.convert *)

(* [x] is an element: [inferior] advanced by a multiple of [stride] below
 * [steps inferior superior].
 *)
(* Range.Contains *)
(* [forall {A : Type} {step : A -> A} {steps : A -> A -> Nat0.Fast}
 *    {compare : A -> A -> Comparison}, A -> Range step steps compare -> Prop]
 *)
Definition Contains :=
  fun {A : Type} {step : A -> A} {steps : A -> A -> Nat0.Fast} {compare : A -> A -> Comparison}
    (x : A) (r : Range step steps compare) .
    forsome (j : Nat0.Fast),
      (j * Nat0.Fast.Positive (stride r) < steps (inferior r) (superior r))%nat0_fast
      /\ x = advance step (j * Nat0.Fast.Positive (stride r))%nat0_fast (inferior r).

Module test. (* Range.test *)

(* Whether [x] is among the elements, each compared with [x] by [compare]. *)
(* Range.test.member *)
(* [forall {A : Type} {step : A -> A} {steps : A -> A -> Nat0.Fast}
 *    {compare : A -> A -> Comparison}, A -> Range step steps compare -> Bool]
 *)
Definition member :=
  fun {A : Type} {step : A -> A} {steps : A -> A -> Nat0.Fast} {compare : A -> A -> Comparison}
    (x : A) (r : Range step steps compare) .
    List.fold.right (fun (y : A) (b : Bool) . Ordered.equal_to compare x y || b) false
      (convert.into.list r).

End test. (* Range.test *)

(* A range starts its walk at [inferior], with all its [step]s left. *)
Instance Range_iterable
  : forall {A : Type} {step : A -> A} {steps : A -> A -> Nat0.Fast}
      {compare : A -> A -> Comparison}, Iterable (Range step steps compare) A :=
  fun (A : Type) (step : A -> A) (steps : A -> A -> Nat0.Fast) (compare : A -> A -> Comparison) .
    ({| Iterable.State := A \Product Nat0.Fast \Product Nat.Fast
      ; Iterable.seed :=
          fun (r : Range step steps compare) . (((inferior r) \product (steps (inferior r) (superior r))) \product (stride r))
      ; Iterable.iterator := iterator step |}).

Module Law. (* Range.Law *)

Module conversion. (* Range.Law.conversion *)

Module iterator. (* Range.Law.conversion.iterator *)

(* From the state [(c \product k) \product d] the walk gives [c] advanced by the multiples of
 * [d] below [k]. Each element spends [d] of the [k] steps, so the proof recurses on [k].
 *)
(* Range.Law.conversion.iterator.membership *)
Theorem membership
  : forall {A : Type} (step : A -> A) (x : A) (k : Nat0.Fast) (c : A) (d : Nat.Fast),
      List.Contains x (List.convert.from.iterator (I := iterator step) ((c \product k) \product d))
      <-> forsome (j : Nat0.Fast),
            (j * Nat0.Fast.Positive d < k)%nat0_fast
            /\ x = advance step (j * Nat0.Fast.Positive d)%nat0_fast c.
Proof.
  intros A step x bound.
  lemma composition
    : Monoid (fun (f : &A -> &A) (g : &A -> &A) (y : &A) . f (g y)) (fun (y : &A) . y).
  {
    let proof associative
      : Semi.Group (fun (f : &A -> &A) (g : &A -> &A) (y : &A) . f (g y))
      := @Semi.Group.Build_T (&A -> &A) (fun (f : &A -> &A) (g : &A -> &A) (y : &A) . f (g y)) _
          (fun (f : A -> A) (g : A -> A) (h : A -> A) . Identity.reflexivity _).
    ipso {| Monoid.semigroup := &associative
          ; Monoid.identity :=
              fun (f : A -> A) . conjoin (Identity.reflexivity f), (Identity.reflexivity f) |}.
  }
  lemma additivity
    : forall (m : Nat0.Fast) (n : Nat0.Fast) (a : &A),
        advance &step m (advance &step n a) = advance &step (m + n)%nat0_fast a.
  {
    lemma pointwise
      : forall (k : Nat0.Fast) (a : &A),
          advance &step k a
          = Power.nat0 (fun (f : &A -> &A) (g : &A -> &A) (y : &A) . f (g y)) (fun (y : &A) . y)
              (Nat0.Fast.convert.into.nat0 k) &step a.
    {
      intros k a.
      simpl advance in |- *.
      let proof facto := congru (fun (f : A -> A) . f a),
        (@Power.Law.nat0.fast.conversion (&A -> &A)
          (fun (f : &A -> &A) (g : &A -> &A) (y : &A) . f (g y)) (fun (y : &A) . y)
          (Monoid.semigroup (T := &composition)) &step &k).
      ipso facto.
    }
    intros m n a.
    leibniz
      (&pointwise &m (advance &step &n &a)),
      (&pointwise &n &a),
      (&pointwise (&m + &n)%nat0_fast &a),
      (Nat0.Fast.Law.conversion.addition &m &n)
      in |- *.
    let proof facto := congru (fun (f : A -> A) . f a),
      (@Power.Law.nat0.exponent.addition (&A -> &A)
        (fun (f : &A -> &A) (g : &A -> &A) (y : &A) . f (g y)) (fun (y : &A) . y)
        &composition &step
        (Nat0.Fast.convert.into.nat0 &m) (Nat0.Fast.convert.into.nat0 &n)).
    ipso facto.
  }
  lemma nothing : forall (a : Nat0), ~ (a < 0)%n0.
  {
    intro a.
    simpl (~ _) in |- *.
    intro h.
    simpl Nat0.LessThan in &h.
    match &h with | t e end.
    match &a with | | q end; ex &e quodlibet.
  }
  lemma positivity : forall (p : Nat.Fast), (0 < Nat0.Fast.Positive p)%nat0_fast.
  {
    intro p.
    simpl Nat0.Fast.LessThan in |- *.
    exists &p.
    quod idem est.
  }
  lemma unity : forall (t : Nat), (Nat0.Positive Nat.One <= Nat0.Positive t)%n0.
  {
    intro t.
    match &t with | One | Successor u end.
    - ipso (disjoin (refl _), _).
    - lemma below : (Nat0.Positive Nat.One < Nat0.Positive (Nat.Successor u))%n0.
      {
        simpl Nat0.LessThan in |- *.
        exists &u.
        quod idem est.
      }
      disj _, &below.
  }
  lemma decrease
    : forall (p : Nat.Fast) (d : Nat.Fast),
        (Nat0.Fast.sub.saturating (Nat0.Fast.Positive p) (Nat0.Fast.Positive d)
          < Nat0.Fast.Positive p)%nat0_fast.
  {
    intros p d.
    mutatis mutandis in |- *.
    match (Ordered.Law.order.strict.trichotomy
            (Nat0.Positive (Nat.Fast.convert.into.nat &d))
            (Nat0.Positive (Nat.Fast.convert.into.nat &p)))
      with | below | rest end.
    - let proof whole :=
        Nat0.Law.subtraction.saturating.specification (Closure.Reflexive.Law.inclusion _ _ &below).
      simpl Nat0.LessThan in |- *.
      exists (Nat.Fast.convert.into.nat &d).
      ipso (trans (Nat0.Law.addition.commutativity _ _), &whole).
    - lemma short
        : (Nat0.Positive (Nat.Fast.convert.into.nat &p)
          <= Nat0.Positive (Nat.Fast.convert.into.nat &d))%n0.
      {
        match &rest with | equal | above end.
        - leibniz &equal in |- *.
          ipso (disjoin (refl _), _).
        - disj _, &above.
      }
      leibniz (Nat0.Law.subtraction.saturating.truncation &short) in |- *.
      simpl Nat0.LessThan in |- *.
      exists (Nat.Fast.convert.into.nat &p).
      quod idem est.
  }
  lemma succession
    : forall (j : Nat0.Fast) (d : Nat.Fast),
        ((j + 1) * Nat0.Fast.Positive d
          = j * Nat0.Fast.Positive d + Nat0.Fast.Positive d)%nat0_fast.
  {
    intros j d.
    mutatis mutandis in |- *.
    leibniz
      (Nat0.Law.multiplication.right.distributivity.over.addition
        (Nat0.Positive (Nat.Fast.convert.into.nat &d)) (Nat0.Fast.convert.into.nat0 &j)
        (Nat0.Positive Nat.One)),
      (Nat0.Law.multiplication.left.identity (Nat0.Positive (Nat.Fast.convert.into.nat &d)))
      in |- *.
    quod idem est.
  }
  lemma shift
    : forall (a : Nat0.Fast) (p : Nat.Fast) (d : Nat.Fast),
        (a + Nat0.Fast.Positive d < Nat0.Fast.Positive p)%nat0_fast
        <-> (a < Nat0.Fast.sub.saturating (Nat0.Fast.Positive p) (Nat0.Fast.Positive d))%nat0_fast.
  {
    intros a p d.
    divide et impera.
    - intro h.
      mutatis mutandis in &h |- *.
      let proof under :=
        Nat0.Law.addition.right.order.extensivity (Nat0.Fast.convert.into.nat0 &a)
          (Nat0.Positive (Nat.Fast.convert.into.nat &d)).
      let proof inside := Closure.Reflexive.Law.left.absorption &under &h.
      let proof whole :=
        Nat0.Law.subtraction.saturating.specification (Closure.Reflexive.Law.inclusion _ _ &inside).
      leibniz <- &whole,
        (Nat0.Law.addition.commutativity (Nat0.Fast.convert.into.nat0 &a)
          (Nat0.Positive (Nat.Fast.convert.into.nat &d)))
        in &h.
      ipso (Nat0.Law.addition.order.strict.cancellation _ _ _ &h).
    - intro h.
      mutatis mutandis in &h |- *.
      match (Ordered.Law.order.strict.trichotomy
              (Nat0.Positive (Nat.Fast.convert.into.nat &d))
              (Nat0.Positive (Nat.Fast.convert.into.nat &p)))
        with | below | rest end.
      + let proof whole :=
          Nat0.Law.subtraction.saturating.specification (Closure.Reflexive.Law.inclusion _ _ &below).
        let proof raised :=
          Nat0.Law.addition.order.strict.monotonicity
            (Nat0.Positive (Nat.Fast.convert.into.nat &d)) _ _ &h.
        leibniz &whole,
          (Nat0.Law.addition.commutativity
            (Nat0.Positive (Nat.Fast.convert.into.nat &d)) (Nat0.Fast.convert.into.nat0 &a))
          in &raised.
        ipso &raised.
      + lemma short
          : (Nat0.Positive (Nat.Fast.convert.into.nat &p)
            <= Nat0.Positive (Nat.Fast.convert.into.nat &d))%n0.
        {
          match &rest with | equal | above end.
          - leibniz &equal in |- *.
            ipso (disjoin (refl _), _).
          - disj _, &above.
        }
        leibniz (Nat0.Law.subtraction.saturating.truncation &short) in &h.
        ex (&nothing _ &h) quodlibet.
  }
  lemma predecessor
    : forall (q : Nat.Fast),
        (Nat0.Fast.sub.saturating (Nat0.Fast.Positive q) 1 + 1 = Nat0.Fast.Positive q)%nat0_fast.
  {
    intro q.
    mutatis mutandis in |- *.
    let proof whole :=
      Nat0.Law.subtraction.saturating.specification (&unity (Nat.Fast.convert.into.nat &q)).
    ipso (trans (Nat0.Law.addition.commutativity _ _), &whole).
  }
  lemma descent
    : Induction.Step (<)%nat0_fast
        (fun (k : Nat0.Fast) .
          forall (c : &A) (d : Nat.Fast),
            List.Contains &x
              (List.convert.from.iterator (I := iterator &step) ((c \product k) \product d))
            <-> forsome (j : Nat0.Fast),
                  (j * Nat0.Fast.Positive d < k)%nat0_fast
                  /\ &x = advance &step (j * Nat0.Fast.Positive d)%nat0_fast c).
  {
    intros k recurse c d.
    match &k with | | p end.
    - leibniz
        (List.Law.conversion.iterator.exhaustion (I := iterator &step)
          ((&c \product Nat0.Fast.Zero) \product &d)
          (Identity.reflexivity _))
        in |- *.
      divide et impera.
      + quod est absurdum.
      + intro h.
        match &h with | j b end.
        match &b with | below _ end.
        mutatis mutandis in &below.
        ex (&nothing _ &below) quodlibet.
    - leibniz
        (List.Law.conversion.iterator.recurrence (I := iterator &step)
          ((&c \product (Nat0.Fast.Positive &p)) \product &d) &c
          (((advance &step (Nat0.Fast.Positive &d) &c) \product
            (Nat0.Fast.sub.saturating (Nat0.Fast.Positive &p) (Nat0.Fast.Positive &d))) \product &d)
          (Identity.reflexivity _))
        in |- *.
      let proof ih :=
        &recurse (Nat0.Fast.sub.saturating (Nat0.Fast.Positive &p) (Nat0.Fast.Positive &d))
          (&decrease &p &d) (advance &step (Nat0.Fast.Positive &d) &c) &d.
      simpl List.Contains in |- *.
      divide et impera.
      + intro h.
        match &h with | same | later end.
        * exists Nat0.Fast.Zero.
          ipso (conjoin (&positivity &p), &same).
        * let proof r := modus aequans &ih, &later.
          match &r with | j b end.
          match &b with | below e end.
          exists (&j + 1)%nat0_fast.
          divide et impera.
          --
            leibniz (&succession &j &d) in |- *.
            ipso (modus aequans (&shift (&j * Nat0.Fast.Positive &d)%nat0_fast &p &d), &below).
          --
            leibniz
              (&succession &j &d),
              <- (&additivity (&j * Nat0.Fast.Positive &d)%nat0_fast (Nat0.Fast.Positive &d) &c)
              in |- *.
            ipso &e.
      + intro h.
        match &h with | j b end.
        match &b with | below e end.
        match &j with | | q end.
        * disj &e, _.
        * lemma witness
            : forsome (j : Nat0.Fast),
                (j * Nat0.Fast.Positive d
                  < Nat0.Fast.sub.saturating
                      (Nat0.Fast.Positive p) (Nat0.Fast.Positive d))%nat0_fast
                /\ x = advance step (j * Nat0.Fast.Positive d)%nat0_fast
                        (advance step (Nat0.Fast.Positive d) c).
          {
            exists (Nat0.Fast.sub.saturating (Nat0.Fast.Positive &q) 1%nat0_fast).
            leibniz <- (&predecessor &q) in &below, &e.
            leibniz (&succession (Nat0.Fast.sub.saturating (Nat0.Fast.Positive &q) 1%nat0_fast) &d)
              in &below, &e.
            divide et impera.
            - ipso (modus aequans (&shift _ &p &d), &below).
            - leibniz
                (&additivity
                  (Nat0.Fast.sub.saturating (Nat0.Fast.Positive &q) 1%nat0_fast
                    * Nat0.Fast.Positive &d)%nat0_fast
                  (Nat0.Fast.Positive &d) &c)
                in |- *.
              ipso &e.
          }
          ipso (disjoin _, (modus aequans &ih, &witness)).
  }
  intros c d.
  ipso (Accessible.recursion &descent &bound (WF.accessibility &bound) &c &d).
Qed.

End iterator. (* Range.Law.conversion.iterator *)

Module list. (* Range.Law.conversion.list *)

(* Range.Law.conversion.list.membership *)
Theorem membership
  : forall {A : Type} {step : A -> A} {steps : A -> A -> Nat0.Fast}
      {compare : A -> A -> Comparison} (x : A) (r : Range step steps compare),
      List.Contains x (convert.into.list r) <-> Contains x r.
Proof.
  intros A step steps compare x r.
  match &r with | introduction a b d end.
  simpl convert.into.list, Contains, inferior, superior, stride in |- *.
  ipso (conversion.iterator.membership &step &x (&steps &a &b) &a &d).
Qed.

End list. (* Range.Law.conversion.list *)

End conversion. (* Range.Law.conversion *)

Module membership. (* Range.Law.membership *)

(* Range.Law.membership.reflection *)
Theorem reflection
  : forall {A : Type} {step : A -> A} {steps : A -> A -> Nat0.Fast}
      {compare : A -> A -> Comparison} (x : A) (r : Range step steps compare),
      (forall (y : A) (z : A), compare y z = Comparison.Equal <-> y = z) ->
      Assert (test.member x r) <-> Contains x r.
Proof.
  intros A step steps compare x r equality.
  lemma listed
    : forall (l : List &A),
        Assert (List.fold.right (fun (y : &A) (b : Bool) . Ordered.equal_to &compare &x y || b) false l)
        <-> List.Contains &x l.
  {
    intro l.
    match &l with | | y l' by IH end per List.induction.
    - simpl in |- *.
      divide et impera.
      + quod est absurdum.
      + intro h.
        ex &h quodlibet.
    - lemma head : Assert (Ordered.equal_to &compare &x &y) <-> &x = &y.
      {
        let proof q := &equality &x &y.
        simpl Ordered.equal_to in |- *.
        match (&compare &x &y) with | | | end |- c.
        - simpl in |- *.
          divide et impera.
          + quod est absurdum.
          + intro e.
            let proof w := modus aequans &q, &e.
            ex &w quodlibet.
        - simpl in |- *.
          divide et impera.
          + intro h.
            ipso (modus aequans &q, (refl Comparison.Equal)).
          + intro e.
            ipso I.
        - simpl in |- *.
          divide et impera.
          + quod est absurdum.
          + intro e.
            let proof w := modus aequans &q, &e.
            ex &w quodlibet.
      }
      simpl List.fold.right, List.Contains in |- *.
      ipso (Biconditional.Law.transitivity (Assert.Law.disjunction _ _) (Disjunction.Law.congruence &head &IH)).
  }
  simpl test.member in |- *.
  let proof facto := Biconditional.Law.transitivity
    (&listed (convert.into.list &r)) (conversion.list.membership &x &r).
  ipso facto.
Qed.

End membership. (* Range.Law.membership *)

Module iteration. (* Range.Law.iteration *)

(* Range.Law.iteration.specification *)
Theorem specification
  : forall {A : Type} {step : A -> A} {steps : A -> A -> Nat0.Fast}
      {compare : A -> A -> Comparison} (r : Range step steps compare),
      List.convert.from.iterator (Iterable.seed r) = convert.into.list r.
Proof.
  intros A step steps compare r.
  quod idem est.
Qed.

End iteration. (* Range.Law.iteration *)

End Law. (* Range.Law *)

(* The values from [inferior] up to [superior], [superior] included; [step], [steps], [compare]
 * and [stride] read as for [Range], and the walk is [Range]'s with one step more.
 *)
Module Inclusive. (* Range.Inclusive *)

(* Range.Inclusive.T *)
Inductive T {A : Type} (step : A -> A) (steps : A -> A -> Nat0.Fast) (compare : A -> A -> Comparison)
  : Type :=
  | introduction : A -> A -> Nat.Fast -> T step steps compare.

Arguments introduction {A} step steps compare inferior superior stride.

Abbreviation Inclusive := T.

(* The eliminator that [match ... per] takes, written out. *)
(* Range.Inclusive.induction *)
Definition induction
  : forall (A : Type) (step : A -> A) (steps : A -> A -> Nat0.Fast)
      (compare : A -> A -> Comparison) (P : Inclusive step steps compare -> Prop),
      (forall (inferior : A) (superior : A) (stride : Nat.Fast),
        P (Inclusive.introduction step steps compare inferior superior stride)) ->
      forall (r : Inclusive step steps compare), P r
  := fun (A : Type) (step : A -> A) (steps : A -> A -> Nat0.Fast)
      (compare : A -> A -> Comparison) (P : Inclusive step steps compare -> Prop)
      (form : forall (inferior : A) (superior : A) (stride : Nat.Fast),
        P (Inclusive.introduction step steps compare inferior superior stride))
      (r : Inclusive step steps compare) .
      match r with
      | Inclusive.introduction _ _ _ inferior superior stride => form inferior superior stride
      end.

(* Range.Inclusive.inferior *)
(* [forall {A : Type} {step : A -> A} {steps : A -> A -> Nat0.Fast}
 *    {compare : A -> A -> Comparison}, Inclusive step steps compare -> A]
 *)
Definition inferior :=
  fun {A : Type} {step : A -> A} {steps : A -> A -> Nat0.Fast} {compare : A -> A -> Comparison}
    (r : Inclusive step steps compare) .
    match r with
    | Inclusive.introduction _ _ _ a _ _ => a
    end.

(* Range.Inclusive.superior *)
(* [forall {A : Type} {step : A -> A} {steps : A -> A -> Nat0.Fast}
 *    {compare : A -> A -> Comparison}, Inclusive step steps compare -> A]
 *)
Definition superior :=
  fun {A : Type} {step : A -> A} {steps : A -> A -> Nat0.Fast} {compare : A -> A -> Comparison}
    (r : Inclusive step steps compare) .
    match r with
    | Inclusive.introduction _ _ _ _ b _ => b
    end.

(* Range.Inclusive.stride *)
(* [forall {A : Type} {step : A -> A} {steps : A -> A -> Nat0.Fast}
 *    {compare : A -> A -> Comparison}, Inclusive step steps compare -> Nat.Fast]
 *)
Definition stride :=
  fun {A : Type} {step : A -> A} {steps : A -> A -> Nat0.Fast} {compare : A -> A -> Comparison}
    (r : Inclusive step steps compare) .
    match r with
    | Inclusive.introduction _ _ _ _ _ s => s
    end.

Module convert. (* Range.Inclusive.convert *)

Module into. (* Range.Inclusive.convert.into *)

(* The elements in the order the walk gives them, [superior] the last when a stride
 * lands on it.
 *)
(* Range.Inclusive.convert.into.list *)
(* [forall {A : Type} {step : A -> A} {steps : A -> A -> Nat0.Fast}
 *    {compare : A -> A -> Comparison}, Inclusive step steps compare -> List A]
 *)
Definition list :=
  fun {A : Type} {step : A -> A} {steps : A -> A -> Nat0.Fast} {compare : A -> A -> Comparison}
    (r : Inclusive step steps compare) .
    List.convert.from.iterator (I := Range.iterator step)
      (((inferior r) \product (steps (inferior r) (superior r) + 1)%nat0_fast) \product (stride r)).

End into. (* Range.Inclusive.convert.into *)

End convert. (* Range.Inclusive.convert *)

(* [x] is an element: [inferior] advanced by a multiple of [stride] at most
 * [steps inferior superior].
 *)
(* Range.Inclusive.Contains *)
(* [forall {A : Type} {step : A -> A} {steps : A -> A -> Nat0.Fast}
 *    {compare : A -> A -> Comparison}, A -> Inclusive step steps compare -> Prop]
 *)
Definition Contains :=
  fun {A : Type} {step : A -> A} {steps : A -> A -> Nat0.Fast} {compare : A -> A -> Comparison}
    (x : A) (r : Inclusive step steps compare) .
    forsome (j : Nat0.Fast),
      (j * Nat0.Fast.Positive (stride r) <= steps (inferior r) (superior r))%nat0_fast
      /\ x = Range.advance step (j * Nat0.Fast.Positive (stride r))%nat0_fast (inferior r).

Module test. (* Range.Inclusive.test *)

(* Whether [x] is among the elements, each compared with [x] by [compare]. *)
(* Range.Inclusive.test.member *)
(* [forall {A : Type} {step : A -> A} {steps : A -> A -> Nat0.Fast}
 *    {compare : A -> A -> Comparison}, A -> Inclusive step steps compare -> Bool]
 *)
Definition member :=
  fun {A : Type} {step : A -> A} {steps : A -> A -> Nat0.Fast} {compare : A -> A -> Comparison}
    (x : A) (r : Inclusive step steps compare) .
    List.fold.right (fun (y : A) (b : Bool) . Ordered.equal_to compare x y || b) false
      (convert.into.list r).

End test. (* Range.Inclusive.test *)

(* An inclusive range takes one step more, so that [superior] is given too. *)
Instance Range_Inclusive_iterable
  : forall {A : Type} {step : A -> A} {steps : A -> A -> Nat0.Fast}
      {compare : A -> A -> Comparison}, Iterable (Inclusive step steps compare) A :=
  fun (A : Type) (step : A -> A) (steps : A -> A -> Nat0.Fast) (compare : A -> A -> Comparison) .
    ({| Iterable.State := A \Product Nat0.Fast \Product Nat.Fast
      ; Iterable.seed :=
          fun (r : Inclusive step steps compare) .
            (((inferior r) \product (steps (inferior r) (superior r) + 1)%nat0_fast) \product
              (stride r))
      ; Iterable.iterator := Range.iterator step |}).

Module Law. (* Range.Inclusive.Law *)

Module conversion. (* Range.Inclusive.Law.conversion *)

Module list. (* Range.Inclusive.Law.conversion.list *)

(* [Range]'s walk with one step more: below [steps + 1] is at most [steps]. *)
(* Range.Inclusive.Law.conversion.list.membership *)
Theorem membership
  : forall {A : Type} {step : A -> A} {steps : A -> A -> Nat0.Fast}
      {compare : A -> A -> Comparison} (x : A) (r : Inclusive step steps compare),
      List.Contains x (convert.into.list r) <-> Contains x r.
Proof.
  intros A step steps compare x r.
  match &r with | introduction a b d end.
  simpl convert.into.list, Contains, inferior, superior, stride in |- *.
  lemma discrete
    : forall (j : Nat0.Fast),
        (j * Nat0.Fast.Positive &d < &steps &a &b + 1)%nat0_fast
        <-> (j * Nat0.Fast.Positive &d <= &steps &a &b)%nat0_fast.
  {
    intro j.
    divide et impera.
    - intro h.
      mutatis mutandis in &h |- *.
      ipso (modus aequans (Nat0.Law.order.discreteness _ _), &h).
    - intro h.
      mutatis mutandis in &h |- *.
      ipso (modus aequans (Nat0.Law.order.discreteness _ _), &h).
  }
  let proof walk :=
    Range.Law.conversion.iterator.membership &step &x (&steps &a &b + 1)%nat0_fast &a &d.
  divide et impera.
  - intro h.
    match (modus aequans &walk, &h) with | j both end.
    match &both with | below e end.
    exists &j.
    ipso (conjoin (modus aequans (&discrete &j), &below), &e).
  - intro h.
    match &h with | j both end.
    match &both with | below e end.
    lemma witness
      : forsome (i : Nat0.Fast),
          (i * Nat0.Fast.Positive d < steps a b + 1)%nat0_fast
          /\ x = Range.advance step (i * Nat0.Fast.Positive d)%nat0_fast a.
    {
      exists &j.
      ipso (conjoin (modus aequans (&discrete &j), &below), &e).
    }
    ipso (modus aequans &walk, &witness).
Qed.

End list. (* Range.Inclusive.Law.conversion.list *)

End conversion. (* Range.Inclusive.Law.conversion *)

Module membership. (* Range.Inclusive.Law.membership *)

(* Range.Inclusive.Law.membership.reflection *)
Theorem reflection
  : forall {A : Type} {step : A -> A} {steps : A -> A -> Nat0.Fast}
      {compare : A -> A -> Comparison} (x : A) (r : Inclusive step steps compare),
      (forall (y : A) (z : A), compare y z = Comparison.Equal <-> y = z) ->
      Assert (test.member x r) <-> Contains x r.
Proof.
  intros A step steps compare x r equality.
  lemma listed
    : forall (l : List &A),
        Assert (List.fold.right (fun (y : &A) (b : Bool) . Ordered.equal_to &compare &x y || b) false l)
        <-> List.Contains &x l.
  {
    intro l.
    match &l with | | y l' by IH end per List.induction.
    - simpl in |- *.
      divide et impera.
      + quod est absurdum.
      + intro h.
        ex &h quodlibet.
    - lemma head : Assert (Ordered.equal_to &compare &x &y) <-> &x = &y.
      {
        let proof q := &equality &x &y.
        simpl Ordered.equal_to in |- *.
        match (&compare &x &y) with | | | end |- c.
        - simpl in |- *.
          divide et impera.
          + quod est absurdum.
          + intro e.
            let proof w := modus aequans &q, &e.
            ex &w quodlibet.
        - simpl in |- *.
          divide et impera.
          + intro h.
            ipso (modus aequans &q, (refl Comparison.Equal)).
          + intro e.
            ipso I.
        - simpl in |- *.
          divide et impera.
          + quod est absurdum.
          + intro e.
            let proof w := modus aequans &q, &e.
            ex &w quodlibet.
      }
      simpl List.fold.right, List.Contains in |- *.
      ipso (Biconditional.Law.transitivity (Assert.Law.disjunction _ _) (Disjunction.Law.congruence &head &IH)).
  }
  simpl test.member in |- *.
  let proof facto := Biconditional.Law.transitivity
    (&listed (convert.into.list &r)) (conversion.list.membership &x &r).
  ipso facto.
Qed.

End membership. (* Range.Inclusive.Law.membership *)

Module iteration. (* Range.Inclusive.Law.iteration *)

(* Range.Inclusive.Law.iteration.specification *)
Theorem specification
  : forall {A : Type} {step : A -> A} {steps : A -> A -> Nat0.Fast}
      {compare : A -> A -> Comparison} (r : Inclusive step steps compare),
      List.convert.from.iterator (Iterable.seed r) = convert.into.list r.
Proof.
  intros A step steps compare r.
  quod idem est.
Qed.

End iteration. (* Range.Inclusive.Law.iteration *)

End Law. (* Range.Inclusive.Law *)

End Inclusive. (* Range.Inclusive *)

Abbreviation Inclusive := Inclusive.T.

End Range. (* Range *)

Abbreviation Range := Range.T.

Instance Range_container
  : forall {A : Type} {step : A -> A} {steps : A -> A -> Nat0.Fast}
      {compare : A -> A -> Comparison}, Container (Range step steps compare) A :=
  fun (A : Type) (step : A -> A) (steps : A -> A -> Nat0.Fast) (compare : A -> A -> Comparison) .
    ({| Container.Contains := @Range.Contains A step steps compare |}).

Instance Range_Inclusive_container
  : forall {A : Type} {step : A -> A} {steps : A -> A -> Nat0.Fast}
      {compare : A -> A -> Comparison}, Container (Range.Inclusive step steps compare) A :=
  fun (A : Type) (step : A -> A) (steps : A -> A -> Nat0.Fast) (compare : A -> A -> Comparison) .
    ({| Container.Contains := @Range.Inclusive.Contains A step steps compare |}).

Existing Instance Range.Range_iterable.

Existing Instance Range.Inclusive.Range_Inclusive_iterable.
