(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Tactic.SIMPL.
From Principia Require Import Tactic.UNFOLD.
From Principia Require Import Relation.Accessible.
From Principia Require Import Relation.Induced.
From Principia Require Import Relation.Induction.

Module WF. (* WF *)

(* Let [A] be a type and [R : A -> A -> \Prop] a binary relation on [A].
 * For any [x : A], an element [y : A] is called a predecessor of [x]
 * under [R] if [R y x] holds.
 *
 * [WF R] is the proposition that [R] is well-founded.
 * A binary relation [R] is well-founded if and only if every element
 * [x : A] is accessible under [R].
 *
 * For example, the strict order [<] on the natural numbers is
 * well-founded. Every descending chain must terminate.
 * Following the chain [0 < 1 < 2 < 3] from right to left gives
 * the descent [0 <- 1 <- 2 <- 3], also written [3 -> 2 -> 1 -> 0].
 * On the integers, however, [<] admits an infinite descending chain,
 * such as [0 -> -1 -> -2 -> -3 -> ...].
 *
 * Given an instance [W : WF R], the application [WF.accessibility x]
 * returns a proof of [Accessible R x] for any [x : A].
 *)
(* WF.T *)
Class T {A : \Universe} (R : A -> A -> \Prop) : \Prop :=
  { accessibility : \forall (x : A), Accessible R x }.

#[global]
Hint Mode T ! - : typeclass_instances.

#[export]
Abbreviation WF := T.

(* Let [A] be a type, [R : A -> A -> \Prop] a binary relation on [A],
 * and [F : A -> \Universe] a family of types indexed by [A].
 *
 * Let [W : WF R] be an instance witnessing that [R] is well-founded.
 * For any [x : A], the application [WF.accessibility x] provides
 * a proof of [Accessible R x].
 *
 * Let [step : Induction.Step R F] be an induction step.
 * For any [x : A], [step] constructs a value of type [F x] given
 * a function that supplies a value of type [F y] for any [y : A]
 * and any proof [r : R y x].
 *
 * The application [WF.recursion step] returns a dependent function
 * that constructs a value of type [F x] for every [x : A].
 *
 * The proof of accessibility required by [Accessible.recursion] is
 * supplied by [WF.accessibility x]. Thus, the following equation holds.
 *
 *   [WF.recursion step x
 *    = Accessible.recursion step x (WF.accessibility x)]
 *)
(* WF.recursion *)
(* Type:
 *   [\forall {A : \Universe} {R : A -> A -> \Prop}
 *      {F : A -> \Universe} {W : WF R},
 *      Induction.Step R F ->
 *      (\forall (x : A), F x)]
 *
 * Schematic representation:
 *   [\forall {A : \Universe@{i}} {R : A -> A -> \Prop}
 *      {F : A -> \Universe@{j}} {W : WF R},
 *      (\forall (x : A), (\forall (y : A), R y x -> F y) -> F x) ->
 *      (\forall (x : A), F x)]
 *)
Definition recursion :=
  \fun {A : \Universe} {R : A -> A -> \Prop} {F : A -> \Universe} {W : WF R}
    (step : Induction.Step R F) (x : A) .
    (Accessible.recursion step x (WF.accessibility x)).

Module induced. (* WF.induced *)

(* Let [A] and [B] be types, [R : B -> B -> \Prop] a binary relation
 * on [B], and [f : A -> B] a function from [A] to [B].
 *
 * Suppose that [b : B] is accessible under [R].
 * For any [x : A], if [R (f x) b] holds, then [x] is accessible
 * under [Induced R f].
 *
 * Given a proof [a : Accessible R b] and a proof [r : R (f x) b],
 * the application [WF.induced.accessibility a x r] returns a proof
 * of [Accessible (Induced R f) x].
 *
 * The proof ends with [Defined] so that [Accessible.recursion] can
 * compute with it.
 *)
(* WF.induced.accessibility *)
Definition accessibility
  : \forall {A : \Universe} {B : \Universe} {R : B -> B -> \Prop} {f : A -> B} {b : B},
      (Accessible R b) ->
      (\forall (x : A), R (f x) b -> Accessible (Induced R f) x).
Proof.
  intros A B R f b a.
  lemma descent
    : Induction.Step R
        (\fun (c : B) . \forall (x : A), R (f x) c -> Accessible (Induced R f) x).
  {
    intros c recurse x r.
    let proof facto := Accessible.introduction
      (\fun (y : A) (s : Induced R f y x) . recurse (f x) r y (Induced.Law.elimination s)).
    ipso facto.
  }
  ipso (Accessible.recursion descent b a).
Defined.

(* Let [A] and [B] be types, [R : B -> B -> \Prop] a binary relation
 * on [B], and [f : A -> B] a function from [A] to [B].
 *
 * If [R] is well-founded on [B], then [Induced R f] is well-founded
 * on [A].
 *
 * For any [x : A], [f x] is accessible under [R].
 * For every [y : A] such that [Induced R f y x] holds, we have
 * [R (f y) (f x)]. By [WF.induced.accessibility], each such [y] is
 * accessible under [Induced R f], and hence so is [x].
 *
 * Given an instance [W : WF R], the application
 * [WF.induced.preservation R f W] returns a proof of [WF (Induced R f)].
 *)
(* WF.induced.preservation *)
Theorem preservation
  : \forall {A : \Universe} {B : \Universe} (R : B -> B -> \Prop) (f : A -> B),
      WF R -> WF (Induced R f).
Proof.
  intros A B R f W.
  ipso {| WF.accessibility :=
            \fun (x : A) .
              Accessible.introduction
                (\fun (y : A) (s : Induced R f y x) .
                    WF.induced.accessibility
                      (WF.accessibility (f x)) y (Induced.Law.elimination s)) |}.
Defined.

End induced. (* WF.induced *)

Module Law. (* WF.Law *)

Module recursion. (* WF.Law.recursion *)

(* Let [A] be a type, [R : A -> A -> \Prop] a binary relation on [A],
 * and [F : A -> \Universe] a family of types indexed by [A].
 *
 * Let [W : WF R] be an instance witnessing that [R] is well-founded,
 * and let [step : Induction.Step R F] be an induction step satisfying
 * [Induction.Step.Proposition.Extensional step].
 *
 * For any [x : A], the induction hypothesis at [x] is a dependent
 * function of type [\forall (y : A), R y x -> F y].
 * For any [y : A] and any proof [r : R y x], this function returns
 * [WF.recursion step y], a value of type [F y].
 *
 * By [Accessible.Law.recursion.independence], the recursive result
 * at [y] is independent of the choice of proof of [Accessible R y].
 *
 * The value of [WF.recursion step x] is equal to the result of applying
 * [step] to [x] and this induction hypothesis.
 * Thus, the following recursion equation holds.
 *
 *   [WF.recursion step x
 *    = step x (\fun (y : A) (r : R y x) . WF.recursion step y)]
 *)
(* WF.Law.recursion.computation *)
Theorem computation
  : \forall {A : \Universe} {R : A -> A -> \Prop} {F : A -> \Universe} {W : WF R}
      {step : Induction.Step R F},
      Induction.Step.Proposition.Extensional step ->
      \forall (x : A),
        WF.recursion step x
      = step x (\fun (y : A) (r : R y x) . WF.recursion step y).
Proof.
  intros A R F W step extensional x.
  unfold WF.recursion in |- *.
  leibniz (Accessible.Law.recursion.computation step x (WF.accessibility x)) in |- *.
  lemma pointwise
    : \forall (y : A) (r : R y x),
        Accessible.recursion step y (Accessible.descend (WF.accessibility x) r)
        = Accessible.recursion step y (WF.accessibility y).
  {
    intros y r.
    let proof facto := Accessible.Law.recursion.independence
      extensional
      y
      (Accessible.descend (WF.accessibility x) r)
      (WF.accessibility y).
    ipso facto.
  }
  ipso (extensional x _ _ pointwise).
Qed.

End recursion. (* WF.Law.recursion *)

End Law. (* WF.Law *)

End WF. (* WF *)

#[export]
Abbreviation WF := WF.T.
