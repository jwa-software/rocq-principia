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
From Principia Require Import Types.Typeclass.Add.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Into.
From Principia Require Import Types.Typeclass.Iterable.
From Principia Require Import Types.Typeclass.Iterator.
From Principia Require Import Types.Typeclass.Membership.
From Principia Require Import Types.Typeclass.Mul.
From Principia Require Import Types.Typeclass.Or.
From Principia Require Import Types.Typeclass.Ordered.

#[local]
Unset Elimination Schemes.

Module Range. (* Range *)

(* The values from [inferior] up to [superior], [superior] left out, one in every [stride]
 * [step]s. [steps a b] counts the [step]s from [a] to [b]; the type fixes both, so two
 * ranges of one type walk alike.
 *)
(* Range.T *)
Inductive T {A : \Universe} {E : Comparable A} (step : A -> A) (steps : A -> A -> \Nat0.Fast) :
  \Universe :=
  | introduction : A -> A -> \Nat.Fast -> T step steps.

#[global]
Arguments introduction {A} {E} step steps inferior superior stride.

#[export]
Abbreviation Range := T.

(* The eliminator that [match ... by] takes, written out. *)
(* Range.induction *)
Definition induction
  : \forall (A : \Universe) (E : Comparable A) (step : A -> A) (steps : A -> A -> \Nat0.Fast)
      (P : Range step steps -> \Prop),
      (\forall (inferior : A) (superior : A) (stride : \Nat.Fast),
        P (Range.introduction step steps inferior superior stride)) ->
      \forall (r : Range step steps), P r
  := \fun (A : \Universe) (E : Comparable A) (step : A -> A) (steps : A -> A -> \Nat0.Fast)
      (P : Range step steps -> \Prop)
      (form : \forall (inferior : A) (superior : A) (stride : \Nat.Fast),
        P (Range.introduction step steps inferior superior stride))
      (r : Range step steps) .
      match r with
      | Range.introduction _ _ inferior superior stride => form inferior superior stride
      end.

(* Range.inferior *)
(* [\forall {A : \Universe} {E : Comparable A} {step : A -> A} {steps : A -> A -> \Nat0.Fast},
 *    Range step steps -> A]
 *)
Definition inferior :=
  \fun {A : \Universe} {E : Comparable A} {step : A -> A} {steps : A -> A -> \Nat0.Fast}
    (r : Range step steps) .
    match r with
    | Range.introduction _ _ a _ _ => a
    end.

(* Range.superior *)
(* [\forall {A : \Universe} {E : Comparable A} {step : A -> A} {steps : A -> A -> \Nat0.Fast},
 *    Range step steps -> A]
 *)
Definition superior :=
  \fun {A : \Universe} {E : Comparable A} {step : A -> A} {steps : A -> A -> \Nat0.Fast}
    (r : Range step steps) .
    match r with
    | Range.introduction _ _ _ b _ => b
    end.

(* Range.stride *)
(* [\forall {A : \Universe} {E : Comparable A} {step : A -> A} {steps : A -> A -> \Nat0.Fast},
 *    Range step steps -> \Nat.Fast]
 *)
Definition stride :=
  \fun {A : \Universe} {E : Comparable A} {step : A -> A} {steps : A -> A -> \Nat0.Fast}
    (r : Range step steps) .
    match r with
    | Range.introduction _ _ _ _ s => s
    end.

(* [step] taken [n] times from [a]: the [n]-th power of [step] under composition, which
 * [Power.nat0.fast] builds on the bits of [n].
 *)
(* Range.advance *)
(* [\forall {A : \Universe}, (A -> A) -> \Nat0.Fast -> A -> A] *)
Definition advance := \fun {A : \Universe} (step : A -> A) (n : \Nat0.Fast) (a : A) .
  Power.nat0.fast (\compose) (\identity) n step a.

(* A state of the walk holds the element it stands at, the [step]s left, and the stride: [next]
 * sees the state alone, so the stride rides along to tell it how far to go. With no [step] left
 * the walk stands at no element.
 *)
(* Range.curr *)
(* [\forall {A : \Universe}, A \Product \Nat0.Fast \Product \Nat.Fast -> Option A] *)
Definition curr := \fun {A : \Universe} (s : A \Product \Nat0.Fast \Product \Nat.Fast) .
  match s with
  | ((_ \product Nat0.Fast.Zero) \product _)         => None
  | ((a \product (Nat0.Fast.Positive _)) \product _) => Some a
  end.

(* The state a stride on, one [step] spent; with no [step] left the state stays. *)
(* Range.next *)
(* [\forall {A : \Universe}, (A -> A) -> A \Product \Nat0.Fast \Product \Nat.Fast
 *    -> A \Product \Nat0.Fast \Product \Nat.Fast]
 *)
Definition next :=
  \fun {A : \Universe} (step : A -> A) (s : A \Product \Nat0.Fast \Product \Nat.Fast) .
  match s with
  | ((a \product Nat0.Fast.Zero) \product d) => ((a \product Nat0.Fast.Zero) \product d)
  | ((a \product (Nat0.Fast.Positive k)) \product d) =>
      (((advance step (d \into \Nat0.Fast) a) \product
        (Nat0.Fast.sub.saturating (k \into \Nat0.Fast) (d \into \Nat0.Fast))) \product
      d)
  end.

(* The well-foundedness of the walk: each step from a state that stands at an element spends at
 * least one of the [step]s left, and [Nat0.Fast]'s [<] is well founded. It ends in [Defined] so
 * that a walk computes.
 *)
(* Range.wf *)
Theorem wf
  : \forall {A : \Universe} (step : A -> A),
      WF (\fun (s' : A \Product \Nat0.Fast \Product \Nat.Fast)
        (s : A \Product \Nat0.Fast \Product \Nat.Fast) .
            \forsome (a : A), curr s = Some a \Conjunction next step s = s').
Proof.
  intros A step.
  lemma decrease
    : \forall (s' : A \Product \Nat0.Fast \Product \Nat.Fast)
        (s : A \Product \Nat0.Fast \Product \Nat.Fast),
        (\forsome (a : A), curr s = Some a \Conjunction next step s = s') ->
        (\pi_2 (\pi_1 s') < \pi_2 (\pi_1 s))%nat0_fast.
  {
    intros s' s h.
    match h with | a e end.
    match e with | found moved end.
    match s with | p d end.
    match p with | c k end.
    match k with | | q end.
    - ex found quodlibet.
    - unfold next in moved.
      leibniz (symm moved) in |- *.
      simpl.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
      match (Ordered.trichotomy
              (d \into \Nat0.Fast \into \Nat0)
              (q \into \Nat0.Fast \into \Nat0))
        with | below | rest end.
      + let proof whole
          :=
            Nat0.Law.subtraction.saturating.specification
              (Closure.Reflexive.Law.inclusion _ _ below).
        unfold Nat0.Proposition.LessThan in |- *.
        exists (d \into \Nat).
        ipso (trans (Nat0.Law.addition.commutativity _ _), whole).
      + lemma short
          : ((q \into \Nat0.Fast \into \Nat0) <= (d \into \Nat0.Fast \into \Nat0))%n0.
        {
          match rest with | equal | above end.
          - leibniz equal in |- *.
            ipso (Closure.Reflexive.Same (refl _)).
          - ipso (Closure.Reflexive.Step above).
        }
        leibniz (Nat0.Law.subtraction.saturating.truncation short) in |- *.
        unfold Nat0.Proposition.LessThan in |- *.
        exists (q \into \Nat).
        quod idem est.
  }
  lemma reach
    : \forall (b : \Nat0.Fast),
        Accessible (<)%nat0_fast b ->
        \forall (s : A \Product \Nat0.Fast \Product \Nat.Fast),
          (\pi_2 (\pi_1 s) < b)%nat0_fast ->
          Accessible
            (\fun (s' : A \Product \Nat0.Fast \Product \Nat.Fast)
              (s : A \Product \Nat0.Fast \Product \Nat.Fast) .
              \forsome (a : A), curr s = Some a \Conjunction next step s = s')
            s.
  {
    lemma descent
      : Induction.Step (<)%nat0_fast
          (\fun (b : \Nat0.Fast) .
            \forall (s : A \Product \Nat0.Fast \Product \Nat.Fast),
              (\pi_2 (\pi_1 s) < b)%nat0_fast ->
              Accessible
                (\fun (s' : A \Product \Nat0.Fast \Product \Nat.Fast)
                  (s : A \Product \Nat0.Fast \Product \Nat.Fast) .
                  \forsome (a : A), curr s = Some a \Conjunction next step s = s')
                s).
    {
      intros b recurse s r.
      let proof facto := Accessible.introduction
        (\fun (y : A \Product \Nat0.Fast \Product \Nat.Fast)
            (h : \forsome (a : A), curr s = Some a \Conjunction next step s = y) .
          recurse (\pi_2 (\pi_1 s)) r y (decrease y s h)).
      ipso facto.
    }
    intros b a.
    ipso (Accessible.recursion descent b a).
  }
  ipso {| WF.accessibility :=
            \fun (s : A \Product \Nat0.Fast \Product \Nat.Fast) .
              Accessible.introduction
                (\fun (y : A \Product \Nat0.Fast \Product \Nat.Fast)
                    (h : \forsome (a : A), curr s = Some a \Conjunction next step s = y) .
                  reach (\pi_2 (\pi_1 s)) (WF.accessibility (\pi_2 (\pi_1 s))) y
                    (decrease y s h)) |}.
Defined.

(* The walk as an iterator. A [Definition], not an instance: an instance would make every
 * triple of this type iterate so.
 *)
(* Range.iterator *)
(* [\forall {A : \Universe}, (A -> A) -> Iterator (A \Product \Nat0.Fast \Product \Nat.Fast) A] *)
Definition iterator := \fun {A : \Universe} (step : A -> A) .
  ({| Iterator.curr := @curr A ; Iterator.next := next step ; Iterator.wf := wf step |}
    : Iterator (A \Product \Nat0.Fast \Product \Nat.Fast) A).

(* The elements in the order the walk gives them. *)
#[export]
Instance Range_into_list
  : \forall {A : \Universe} {E : Comparable A} {step : A -> A} {steps : A -> A -> \Nat0.Fast},
      Range step steps \Into \List[A] :=
  \fun (A : \Universe) (E : Comparable A) (step : A -> A) (steps : A -> A -> \Nat0.Fast) .
    ({| Into.into :=
        \fun (r : Range step steps) .
          List.collect (I := iterator step)
            (((inferior r) \product (steps (inferior r) (superior r))) \product (stride r)) |}).

Module Proposition. (* Range.Proposition *)

(* [x] is an element: [inferior] advanced by a multiple of [stride] below
 * [steps inferior superior].
 *)
(* Range.Proposition.BelongsTo *)
(* [\forall {A : \Universe} {E : Comparable A} {step : A -> A} {steps : A -> A -> \Nat0.Fast},
 *    A -> Range step steps -> \Prop]
 *)
Definition BelongsTo :=
  \fun {A : \Universe} {E : Comparable A} {step : A -> A} {steps : A -> A -> \Nat0.Fast}
      (x : A) (r : Range step steps) .
    \forsome (j : \Nat0.Fast),
                  (j \mul (stride r \into \Nat0.Fast) < steps (inferior r) (superior r))%nat0_fast
                  \Conjunction x = advance step (j \mul (stride r \into \Nat0.Fast)) (inferior r).

#[global]
Arguments BelongsTo : simpl never.

End Proposition. (* Range.Proposition *)

(* Whether [x] is among the elements, each tested against [x] by [Comparable]. *)
(* Range.belongs_to *)
(* [\forall {A : \Universe} {E : Comparable A} {step : A -> A} {steps : A -> A -> \Nat0.Fast},
 *    A -> Range step steps -> \Bool]
 *)
Definition belongs_to :=
  \fun {A : \Universe} {E : Comparable A} {step : A -> A} {steps : A -> A -> \Nat0.Fast}
    (x : A) (r : Range step steps) .
    List.fold.right (\fun (y : A) (b : \Bool) . (x == y) \or b) false (r \into \List[A]).

#[export]
Instance Range_membership
  : \forall {A : \Universe} {E : Comparable A} {step : A -> A} {steps : A -> A -> \Nat0.Fast},
      Membership (Range step steps) A :=
  \fun (A : \Universe) (E : Comparable A) (step : A -> A) (steps : A -> A -> \Nat0.Fast) .
    ({| Membership.belongs_to := @belongs_to A E step steps |}).

(* A range starts its walk at [inferior], with all its [step]s left. *)
#[export]
Instance Range_iterable
  : \forall {A : \Universe} {E : Comparable A} {step : A -> A} {steps : A -> A -> \Nat0.Fast},
      Iterable (Range step steps) A :=
  \fun (A : \Universe) (E : Comparable A) (step : A -> A) (steps : A -> A -> \Nat0.Fast) .
    ({| Iterable.State := A \Product \Nat0.Fast \Product \Nat.Fast
      ; Iterable.seed :=
          \fun (r : Range step steps) .
            (((inferior r) \product (steps (inferior r) (superior r))) \product (stride r))
      ; Iterable.iterator := iterator step |}).

Module Law. (* Range.Law *)

Module collecting. (* Range.Law.collecting *)

(* From the state [(c \product k) \product d] the walk gives [c] advanced by the multiples of
 * [d] below [k]. Each element spends [d] of the [k] steps, so the proof recurses on [k].
 *)
(* Range.Law.collecting.membership *)
Theorem membership
  : \forall {A : \Universe} (step : A -> A) (x : A) (k : \Nat0.Fast) (c : A) (d : \Nat.Fast),
      List.Proposition.BelongsTo x (List.collect (I := iterator step) ((c \product k) \product d))
      \Biconditional \forsome (j : \Nat0.Fast),
            (j \mul (d \into \Nat0.Fast) < k)%nat0_fast
            \Conjunction x = advance step (j \mul (d \into \Nat0.Fast)) c.
Proof.
  intros A step x bound.
  lemma additivity
    : \forall (m : \Nat0.Fast) (n : \Nat0.Fast) (a : A),
        advance step m (advance step n a) = advance step (m \add n) a.
  {
    lemma pointwise
      : \forall (k : \Nat0.Fast) (a : A),
          advance step k a
          = Power.nat0 (\compose) (\identity)
              (k \into \Nat0) step a.
    {
      intros k a.
      unfold advance in |- *.
      let proof facto := congru (\fun (f : A -> A) . f a),
        (Power.Law.nat0.fast.conversion (op := (\compose)) (e := (\identity)) step k).
      ipso facto.
    }
    intros m n a.
    leibniz
      -> (pointwise m (advance step n a)),
      -> (pointwise n a),
      -> (pointwise (m \add n) a),
      -> (Nat0.Fast.Law.conversion.addition m n)
      in |- *.
    let proof facto := congru (\fun (f : A -> A) . f a),
      (Power.Law.nat0.exponent.addition (op := (\compose)) (e := (\identity)) step
        (m \into \Nat0) (n \into \Nat0)).
    ipso facto.
  }
  lemma nothing : \forall (a : \Nat0), \neg (a < 0)%n0.
  {
    intro a.
    intro h.
    unfold Nat0.Proposition.LessThan in h.
    match h with | t e end.
    match a with | | q end; ex e quodlibet.
  }
  lemma positivity : \forall (p : \Nat.Fast), (0 < (p \into \Nat0.Fast))%nat0_fast.
  {
    intro p.
    unfold Nat0.Fast.Proposition.LessThan in |- *.
    exists p.
    quod idem est.
  }
  lemma unity : \forall (t : \Nat), (1 <= (t \into \Nat0))%n0.
  {
    intro t.
    match t with | One | Successor u end.
    - ipso (Closure.Reflexive.Same (refl _)).
    - lemma below : (1 < ((Nat.Successor u) \into \Nat0))%n0.
      {
        unfold Nat0.Proposition.LessThan in |- *.
        exists u.
        quod idem est.
      }
      ipso (Closure.Reflexive.Step below).
  }
  lemma decrease
    : \forall (p : \Nat.Fast) (d : \Nat.Fast),
        (Nat0.Fast.sub.saturating (p \into \Nat0.Fast) (d \into \Nat0.Fast)
          < (p \into \Nat0.Fast))%nat0_fast.
  {
    intros p d.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    match (Ordered.trichotomy
            (d \into \Nat0.Fast \into \Nat0)
            (p \into \Nat0.Fast \into \Nat0))
      with | below | rest end.
    - let proof whole
        :=
          Nat0.Law.subtraction.saturating.specification
            (Closure.Reflexive.Law.inclusion _ _ below).
      unfold Nat0.Proposition.LessThan in |- *.
      exists (d \into \Nat).
      ipso (trans (Nat0.Law.addition.commutativity _ _), whole).
    - lemma short
        : ((p \into \Nat0.Fast \into \Nat0) <= (d \into \Nat0.Fast \into \Nat0))%n0.
      {
        match rest with | equal | above end.
        - leibniz equal in |- *.
          ipso (Closure.Reflexive.Same (refl _)).
        - ipso (Closure.Reflexive.Step above).
      }
      leibniz (Nat0.Law.subtraction.saturating.truncation short) in |- *.
      unfold Nat0.Proposition.LessThan in |- *.
      exists (p \into \Nat).
      quod idem est.
  }
  lemma succession
    : \forall (j : \Nat0.Fast) (d : \Nat.Fast),
        ((j \add 1) \mul (d \into \Nat0.Fast)
          = j \mul (d \into \Nat0.Fast) \add (d \into \Nat0.Fast))%nat0_fast.
  {
    intros j d.
    mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
    leibniz
      -> (Nat0.Law.multiplication.right.distributivity.over.addition
        (d \into \Nat0.Fast \into \Nat0) (j \into \Nat0)
        1%n0),
      -> (Nat0.Law.multiplication.left.identity (d \into \Nat0.Fast \into \Nat0))
      in |- *.
    quod idem est.
  }
  lemma shift
    : \forall (a : \Nat0.Fast) (p : \Nat.Fast) (d : \Nat.Fast),
        (a \add (d \into \Nat0.Fast) < (p \into \Nat0.Fast))%nat0_fast
        \Biconditional
          (a < Nat0.Fast.sub.saturating (p \into \Nat0.Fast) (d \into \Nat0.Fast))%nat0_fast.
  {
    intros a p d.
    divide et impera.
    - intro h.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in h |- *.
      let proof under
        := Nat0.Law.addition.right.order.extensivity (a \into \Nat0)
          (d \into \Nat0.Fast \into \Nat0).
      let proof inside := Closure.Reflexive.Law.left.absorption under h.
      let proof whole
        :=
          Nat0.Law.subtraction.saturating.specification
            (Closure.Reflexive.Law.inclusion _ _ inside).
      leibniz?
        whole,
        (Nat0.Law.addition.commutativity (a \into \Nat0)
          (d \into \Nat0.Fast \into \Nat0))
        in h.
      ipso (Nat0.Law.addition.order.strict.cancellation _ _ _ h).
    - intro h.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in h |- *.
      match (Ordered.trichotomy
              (d \into \Nat0.Fast \into \Nat0)
              (p \into \Nat0.Fast \into \Nat0))
        with | below | rest end.
      + let proof whole
          :=
            Nat0.Law.subtraction.saturating.specification
              (Closure.Reflexive.Law.inclusion _ _ below).
        let proof raised
          := Nat0.Law.addition.order.strict.monotonicity
            (d \into \Nat0.Fast \into \Nat0) _ _ h.
        leibniz
          -> whole,
          -> (Nat0.Law.addition.commutativity
            (d \into \Nat0.Fast \into \Nat0) (a \into \Nat0))
          in raised.
        ipso raised.
      + lemma short
          : ((p \into \Nat0.Fast \into \Nat0) <= (d \into \Nat0.Fast \into \Nat0))%n0.
        {
          match rest with | equal | above end.
          - leibniz equal in |- *.
            ipso (Closure.Reflexive.Same (refl _)).
          - ipso (Closure.Reflexive.Step above).
        }
        leibniz (Nat0.Law.subtraction.saturating.truncation short) in h.
        ex (nothing _ h) quodlibet.
  }
  lemma predecessor
    : \forall (q : \Nat.Fast),
        (Nat0.Fast.sub.saturating ((q \into \Nat0.Fast)) 1 \add 1 = (q \into \Nat0.Fast))%nat0_fast.
  {
    intro q.
    mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
    let proof whole
      := Nat0.Law.subtraction.saturating.specification (unity (q \into \Nat)).
    ipso (trans (Nat0.Law.addition.commutativity _ _), whole).
  }
  lemma descent
    : Induction.Step (<)%nat0_fast
        (\fun (k : \Nat0.Fast) .
          \forall (c : A) (d : \Nat.Fast),
            List.Proposition.BelongsTo x (List.collect (I := iterator step) ((c \product k) \product d))
            \Biconditional \forsome (j : \Nat0.Fast),
                  (j \mul (d \into \Nat0.Fast) < k)%nat0_fast
                  \Conjunction x = advance step (j \mul (d \into \Nat0.Fast)) c).
  {
    intros k recurse c d.
    match k with | | p end.
    - leibniz
        (List.Law.collecting.exhaustion (I := iterator step)
          ((c \product Nat0.Fast.Zero) \product d)
          (Identity.reflexivity _))
        in |- *.
      divide et impera.
      + quod est absurdum.
      + intro h.
        match h with | j b end.
        match b with | below _ end.
        mutatis mutandis (\Nat0.Fast -> \Nat0) in below.
        ex (nothing _ below) quodlibet.
    - let proof walked
        : List.collect (I := iterator step) ((c \product (Nat0.Fast.Positive p)) \product d)
          = (c :: List.collect (I := iterator step)
              (((advance step (d \into \Nat0.Fast) c) \product
                (Nat0.Fast.sub.saturating (p \into \Nat0.Fast) (d \into \Nat0.Fast)))
                \product d))%list
        := List.Law.collecting.recurrence (I := iterator step)
            ((c \product (Nat0.Fast.Positive p)) \product d) c (Identity.reflexivity _).
      leibniz walked in |- *.
      let proof ih
        := recurse (Nat0.Fast.sub.saturating (p \into \Nat0.Fast) (d \into \Nat0.Fast))
          (decrease p d) (advance step (d \into \Nat0.Fast) c) d.
      leibniz
        (List.Law.membership.case.recurrence x c
          (List.collect (I := iterator step)
            (((advance step (d \into \Nat0.Fast) c) \product
              (Nat0.Fast.sub.saturating (p \into \Nat0.Fast) (d \into \Nat0.Fast))) \product d)))
        in |- *.
      divide et impera.
      + intro h.
        match h with | same | later end.
        * exists Nat0.Fast.Zero.
          ipso ((positivity p) \conj same).
        * let proof r := modus aequans ih, later.
          match r with | j b end.
          match b with | below e end.
          exists (j \add 1)%nat0_fast.
          divide et impera.
          --
            leibniz (succession j d) in |- *.
            ipso (modus aequans (shift (j \mul (d \into \Nat0.Fast)) p d), below).
          --
            leibniz?
              (succession j d),
              (additivity (j \mul (d \into \Nat0.Fast)) (d \into \Nat0.Fast) c)
              in |- *.
            ipso e.
      + intro h.
        match h with | j b end.
        match b with | below e end.
        match j with | | q end.
        * disj e, _.
        * lemma witness
            : \forsome (j : \Nat0.Fast),
                (j \mul (d \into \Nat0.Fast)
                  < Nat0.Fast.sub.saturating
                      (p \into \Nat0.Fast) (d \into \Nat0.Fast))%nat0_fast
                \Conjunction x = advance step (j \mul (d \into \Nat0.Fast))
                                  (advance step (d \into \Nat0.Fast) c).
          {
            exists (Nat0.Fast.sub.saturating (q \into \Nat0.Fast) 1%nat0_fast).
            leibniz (symm (Nat0.Fast.Law.conversion.from.nat.fast.computation q)) in below, e.
            leibniz (symm (predecessor q)) in below, e.
            leibniz (succession (Nat0.Fast.sub.saturating (q \into \Nat0.Fast) 1%nat0_fast) d)
              in below, e.
            divide et impera.
            - ipso (modus aequans (shift _ p d), below).
            - leibniz
                (additivity
                  (Nat0.Fast.sub.saturating (q \into \Nat0.Fast) 1%nat0_fast
                    \mul (d \into \Nat0.Fast))%nat0_fast
                  (d \into \Nat0.Fast) c)
                in |- *.
              ipso e.
          }
          ipso (_ \disj (modus aequans ih, witness)).
  }
  intros c d.
  ipso (Accessible.recursion descent bound (WF.accessibility bound) c d).
Qed.

End collecting. (* Range.Law.collecting *)

Module conversion. (* Range.Law.conversion *)

Module list. (* Range.Law.conversion.list *)

(* Range.Law.conversion.list.membership *)
Theorem membership
  : \forall {A : \Universe} {E : Comparable A} {step : A -> A} {steps : A -> A -> \Nat0.Fast}
      (x : A) (r : Range step steps),
      List.Proposition.BelongsTo x (r \into \List[A]) \Biconditional Proposition.BelongsTo x r.
Proof.
  intros A E step steps x r.
  match r with | introduction a b d end.
  ipso (collecting.membership step x (steps a b) a d).
Qed.

End list. (* Range.Law.conversion.list *)

End conversion. (* Range.Law.conversion *)

Module membership. (* Range.Law.membership *)

(* Range.Law.membership.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {step : A -> A} {steps : A -> A -> \Nat0.Fast}
      (x : A) (r : Range step steps),
      Proposition.BelongsTo x r
      \Biconditional (\forsome (j : \Nat0.Fast),
        (j \mul (stride r \into \Nat0.Fast) < steps (inferior r) (superior r))%nat0_fast
        \Conjunction x = advance step (j \mul (stride r \into \Nat0.Fast)) (inferior r)).
Proof.
  intros A E step steps x r.
  ipso (Biconditional.Law.reflexivity _).
Qed.

(* Range.Law.membership.reflection *)
Theorem reflection
  : \forall {A : \Universe} {E : Comparable A} {step : A -> A} {steps : A -> A -> \Nat0.Fast}
      (x : A) (r : Range step steps),
      Assert (x \belongs_to r) \Biconditional Proposition.BelongsTo x r.
Proof.
  intros A E step steps x r.
  lemma listed
    : \forall (l : \List[A]),
        Assert (List.fold.right (\fun (y : A) (b : \Bool) . (x == y) \or b) false l)
        \Biconditional List.Proposition.BelongsTo x l.
  {
    intro l.
    match l with | | y l' by IH end by List.induction.
    - simpl.
      divide et impera.
      + quod est absurdum.
      + intro h.
        ex h quodlibet.
    - lemma head : Assert (x == y) \Biconditional x = y.
      {
        let proof facto
          :=
            Biconditional.Law.transitivity (Assert.Law.specification _)
              (Setoid.Decidable.reflection x y).
        ipso facto.
      }
      leibniz
        (List.Law.folding.right.case.recurrence (\fun (z : A) (b : \Bool) . (x == z) \or b) false y l')
        in |- *.
      ipso
        (Biconditional.Law.transitivity (Assert.Law.disjunction _ _)
          (Disjunction.Law.congruence head IH)).
  }
  unfold (_ \belongs_to _) in |- *.
  simpl.
  apply \delta-reduction belongs_to to |- *.
  apply \beta-reduction to |- *.
  let proof facto := Biconditional.Law.transitivity
    (listed (r \into \List[A])) (conversion.list.membership x r).
  ipso facto.
Qed.

End membership. (* Range.Law.membership *)

Module iteration. (* Range.Law.iteration *)

(* Range.Law.iteration.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {step : A -> A} {steps : A -> A -> \Nat0.Fast}
      (r : Range step steps),
      List.collect (Iterable.seed r) = r \into \List[A].
Proof.
  intros A E step steps r.
  quod idem est.
Qed.

End iteration. (* Range.Law.iteration *)

End Law. (* Range.Law *)

(* The values from [inferior] up to [superior], [superior] included; [step], [steps] and
 * [stride] read as for [Range], and the walk is [Range]'s with one step more.
 *)
Module Inclusive. (* Range.Inclusive *)

(* Range.Inclusive.T *)
Inductive T {A : \Universe} {E : Comparable A} (step : A -> A) (steps : A -> A -> \Nat0.Fast) :
  \Universe :=
  | introduction : A -> A -> \Nat.Fast -> T step steps.

#[global]
Arguments introduction {A} {E} step steps inferior superior stride.

#[export]
Abbreviation Inclusive := T.

(* The eliminator that [match ... by] takes, written out. *)
(* Range.Inclusive.induction *)
Definition induction
  : \forall (A : \Universe) (E : Comparable A) (step : A -> A) (steps : A -> A -> \Nat0.Fast)
      (P : Inclusive step steps -> \Prop),
      (\forall (inferior : A) (superior : A) (stride : \Nat.Fast),
        P (Inclusive.introduction step steps inferior superior stride)) ->
      \forall (r : Inclusive step steps), P r
  := \fun (A : \Universe) (E : Comparable A) (step : A -> A) (steps : A -> A -> \Nat0.Fast)
      (P : Inclusive step steps -> \Prop)
      (form : \forall (inferior : A) (superior : A) (stride : \Nat.Fast),
        P (Inclusive.introduction step steps inferior superior stride))
      (r : Inclusive step steps) .
      match r with
      | Inclusive.introduction _ _ inferior superior stride => form inferior superior stride
      end.

(* Range.Inclusive.inferior *)
(* [\forall {A : \Universe} {E : Comparable A} {step : A -> A} {steps : A -> A -> \Nat0.Fast},
 *    Inclusive step steps -> A]
 *)
Definition inferior :=
  \fun {A : \Universe} {E : Comparable A} {step : A -> A} {steps : A -> A -> \Nat0.Fast}
    (r : Inclusive step steps) .
    match r with
    | Inclusive.introduction _ _ a _ _ => a
    end.

(* Range.Inclusive.superior *)
(* [\forall {A : \Universe} {E : Comparable A} {step : A -> A} {steps : A -> A -> \Nat0.Fast},
 *    Inclusive step steps -> A]
 *)
Definition superior :=
  \fun {A : \Universe} {E : Comparable A} {step : A -> A} {steps : A -> A -> \Nat0.Fast}
    (r : Inclusive step steps) .
    match r with
    | Inclusive.introduction _ _ _ b _ => b
    end.

(* Range.Inclusive.stride *)
(* [\forall {A : \Universe} {E : Comparable A} {step : A -> A} {steps : A -> A -> \Nat0.Fast},
 *    Inclusive step steps -> \Nat.Fast]
 *)
Definition stride :=
  \fun {A : \Universe} {E : Comparable A} {step : A -> A} {steps : A -> A -> \Nat0.Fast}
    (r : Inclusive step steps) .
    match r with
    | Inclusive.introduction _ _ _ _ s => s
    end.

(* The elements in the order the walk gives them, [superior] the last when a stride
 * lands on it.
 *)
#[export]
Instance Range_Inclusive_into_list
  : \forall {A : \Universe} {E : Comparable A} {step : A -> A} {steps : A -> A -> \Nat0.Fast},
      Inclusive step steps \Into \List[A] :=
  \fun (A : \Universe) (E : Comparable A) (step : A -> A) (steps : A -> A -> \Nat0.Fast) .
    ({| Into.into :=
        \fun (r : Inclusive step steps) .
          List.collect (I := Range.iterator step)
            (((inferior r) \product (steps (inferior r) (superior r) \add 1)%nat0_fast)
              \product (stride r)) |}).

Module Proposition. (* Range.Inclusive.Proposition *)

(* [x] is an element: [inferior] advanced by a multiple of [stride] at most
 * [steps inferior superior].
 *)
(* Range.Inclusive.Proposition.BelongsTo *)
(* [\forall {A : \Universe} {E : Comparable A} {step : A -> A} {steps : A -> A -> \Nat0.Fast},
 *    A -> Inclusive step steps -> \Prop]
 *)
Definition BelongsTo :=
  \fun {A : \Universe} {E : Comparable A} {step : A -> A} {steps : A -> A -> \Nat0.Fast}
      (x : A) (r : Inclusive step steps) .
    \forsome (j : \Nat0.Fast),
                  (j \mul (stride r \into \Nat0.Fast) <= steps (inferior r) (superior r))%nat0_fast
                  \Conjunction x = Range.advance step (j \mul (stride r \into \Nat0.Fast)) (inferior r).

#[global]
Arguments BelongsTo : simpl never.

End Proposition. (* Range.Inclusive.Proposition *)

(* Whether [x] is among the elements, each tested against [x] by [Comparable]. *)
(* Range.Inclusive.belongs_to *)
(* [\forall {A : \Universe} {E : Comparable A} {step : A -> A} {steps : A -> A -> \Nat0.Fast},
 *    A -> Inclusive step steps -> \Bool]
 *)
Definition belongs_to :=
  \fun {A : \Universe} {E : Comparable A} {step : A -> A} {steps : A -> A -> \Nat0.Fast}
    (x : A) (r : Inclusive step steps) .
    List.fold.right (\fun (y : A) (b : \Bool) . (x == y) \or b) false (r \into \List[A]).

#[export]
Instance Range_Inclusive_membership
  : \forall {A : \Universe} {E : Comparable A} {step : A -> A} {steps : A -> A -> \Nat0.Fast},
      Membership (Inclusive step steps) A :=
  \fun (A : \Universe) (E : Comparable A) (step : A -> A) (steps : A -> A -> \Nat0.Fast) .
    ({| Membership.belongs_to := @belongs_to A E step steps |}).

(* An inclusive range takes one step more, so that [superior] is given too. *)
#[export]
Instance Range_Inclusive_iterable
  : \forall {A : \Universe} {E : Comparable A} {step : A -> A} {steps : A -> A -> \Nat0.Fast},
      Iterable (Inclusive step steps) A :=
  \fun (A : \Universe) (E : Comparable A) (step : A -> A) (steps : A -> A -> \Nat0.Fast) .
    ({| Iterable.State := A \Product \Nat0.Fast \Product \Nat.Fast
      ; Iterable.seed :=
          \fun (r : Inclusive step steps) .
            (((inferior r) \product (steps (inferior r) (superior r) \add 1)%nat0_fast) \product
              (stride r))
      ; Iterable.iterator := Range.iterator step |}).

Module Law. (* Range.Inclusive.Law *)

Module conversion. (* Range.Inclusive.Law.conversion *)

Module list. (* Range.Inclusive.Law.conversion.list *)

(* [Range]'s walk with one step more: below [steps \add 1] is at most [steps]. *)
(* Range.Inclusive.Law.conversion.list.membership *)
Theorem membership
  : \forall {A : \Universe} {E : Comparable A} {step : A -> A} {steps : A -> A -> \Nat0.Fast}
      (x : A) (r : Inclusive step steps),
      List.Proposition.BelongsTo x (r \into \List[A]) \Biconditional Proposition.BelongsTo x r.
Proof.
  intros A E step steps x r.
  match r with | introduction a b d end.
  lemma discrete
    : \forall (j : \Nat0.Fast),
        (j \mul (d \into \Nat0.Fast) < steps a b \add 1)%nat0_fast
        \Biconditional (j \mul (d \into \Nat0.Fast) <= steps a b)%nat0_fast.
  {
    intro j.
    divide et impera;
      intro h;
      mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in h |- *;
      ipso (modus aequans (Nat0.Law.order.discreteness _ _), h).
  }
  let proof walk
    := Range.Law.collecting.membership step x (steps a b \add 1)%nat0_fast a d.
  divide et impera.
  - intro h.
    match (modus aequans walk, h) with | j both end.
    match both with | below e end.
    lemma witness
      : \forsome (i : \Nat0.Fast),
          (i \mul (d \into \Nat0.Fast) <= steps a b)%nat0_fast
          \Conjunction x = Range.advance step (i \mul (d \into \Nat0.Fast)) a.
    {
      exists j.
      ipso ((modus aequans (discrete j), below) \conj e).
    }
    ipso witness.
  - intro h.
    match h with | j both end.
    match both with | below e end.
    lemma witness
      : \forsome (i : \Nat0.Fast),
          (i \mul (d \into \Nat0.Fast) < steps a b \add 1)%nat0_fast
          \Conjunction x = Range.advance step (i \mul (d \into \Nat0.Fast)) a.
    {
      exists j.
      ipso ((modus aequans (discrete j), below) \conj e).
    }
    ipso (modus aequans walk, witness).
Qed.

End list. (* Range.Inclusive.Law.conversion.list *)

End conversion. (* Range.Inclusive.Law.conversion *)

Module membership. (* Range.Inclusive.Law.membership *)

(* Range.Inclusive.Law.membership.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {step : A -> A} {steps : A -> A -> \Nat0.Fast}
      (x : A) (r : Inclusive step steps),
      Proposition.BelongsTo x r
      \Biconditional (\forsome (j : \Nat0.Fast),
        (j \mul (stride r \into \Nat0.Fast) <= steps (inferior r) (superior r))%nat0_fast
        \Conjunction x = Range.advance step (j \mul (stride r \into \Nat0.Fast)) (inferior r)).
Proof.
  intros A E step steps x r.
  ipso (Biconditional.Law.reflexivity _).
Qed.

(* Range.Inclusive.Law.membership.reflection *)
Theorem reflection
  : \forall {A : \Universe} {E : Comparable A} {step : A -> A} {steps : A -> A -> \Nat0.Fast}
      (x : A) (r : Inclusive step steps),
      Assert (x \belongs_to r) \Biconditional Proposition.BelongsTo x r.
Proof.
  intros A E step steps x r.
  lemma listed
    : \forall (l : \List[A]),
        Assert (List.fold.right (\fun (y : A) (b : \Bool) . (x == y) \or b) false l)
        \Biconditional List.Proposition.BelongsTo x l.
  {
    intro l.
    match l with | | y l' by IH end by List.induction.
    - simpl.
      divide et impera.
      + quod est absurdum.
      + intro h.
        ex h quodlibet.
    - lemma head : Assert (x == y) \Biconditional x = y.
      {
        let proof facto
          :=
            Biconditional.Law.transitivity (Assert.Law.specification _)
              (Setoid.Decidable.reflection x y).
        ipso facto.
      }
      leibniz
        (List.Law.folding.right.case.recurrence (\fun (z : A) (b : \Bool) . (x == z) \or b) false y l')
        in |- *.
      ipso
        (Biconditional.Law.transitivity (Assert.Law.disjunction _ _)
          (Disjunction.Law.congruence head IH)).
  }
  unfold (_ \belongs_to _) in |- *.
  simpl.
  apply \delta-reduction belongs_to to |- *.
  apply \beta-reduction to |- *.
  let proof facto := Biconditional.Law.transitivity
    (listed (r \into \List[A])) (conversion.list.membership x r).
  ipso facto.
Qed.

End membership. (* Range.Inclusive.Law.membership *)

Module iteration. (* Range.Inclusive.Law.iteration *)

(* Range.Inclusive.Law.iteration.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {step : A -> A} {steps : A -> A -> \Nat0.Fast}
      (r : Inclusive step steps),
      List.collect (Iterable.seed r) = r \into \List[A].
Proof.
  intros A E step steps r.
  quod idem est.
Qed.

End iteration. (* Range.Inclusive.Law.iteration *)

End Law. (* Range.Inclusive.Law *)

End Inclusive. (* Range.Inclusive *)

#[export]
Abbreviation Inclusive := Inclusive.T.

End Range. (* Range *)

#[export]
Abbreviation Range := Range.T.

#[export]
Existing Instance Range.Range_membership.

#[export]
Existing Instance Range.Inclusive.Range_Inclusive_membership.

#[export]
Existing Instance Range.Range_iterable.

#[export]
Existing Instance Range.Range_into_list.

#[export]
Existing Instance Range.Inclusive.Range_Inclusive_into_list.

#[export]
Existing Instance Range.Inclusive.Range_Inclusive_iterable.
