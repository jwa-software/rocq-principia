(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Tactic.SIMPL.
From Principia Require Import Tactic.UNFOLD.
From Principia Require Import Relation.Induction.

#[local]
Unset Elimination Schemes.

Module Accessible. (* Accessible *)

(* Let [A] be a type and [R : A -> A -> \Prop] a binary relation on [A].
 * For any [x : A], an element [y : A] is called a predecessor of [x]
 * under [R] if [R y x] holds.
 *
 * For example, let [R] be the strict order [<] on the natural numbers.
 * In the chain [0 < 1 < 2 < 3], [2] is a predecessor of [3], and [3]
 * is a successor of [2].
 *
 * [Accessible R] is an inductively defined predicate on [A].
 * The application [Accessible R x] returns the proposition that [x]
 * is accessible under [R].
 *
 * An element with no predecessors is accessible.
 * More generally, to prove [Accessible R x], it suffices to prove
 * [Accessible R y] for every predecessor [y] of [x].
 *)
(* Accessible.T *)
Inductive T {A : \Universe} (R : A -> A -> \Prop) (x : A) : \Prop :=
  | introduction
    : (\forall (y : A), R y x -> T R y) -> T R x.

#[global]
Arguments Accessible.introduction {A} {R} {x} descend.

#[export]
Abbreviation Accessible := T.

(* Let [A] be a type and [R : A -> A -> \Prop] a binary relation on [A].
 *
 * For any [x : A] and [y : A], suppose that [a : Accessible R x] is
 * a proof that [x] is accessible under [R], and [r : R y x] is a proof
 * that [R y x] holds.
 *
 * The application [Accessible.descend a r] returns a proof of [Accessible R y].
 *
 * For example, let [R] be the strict order [<] on the natural numbers.
 * One possible descent is [3 -> 2 -> 1 -> 0]. At each step, we descend
 * from the current element to one of its predecessors.
 *)
(* Accessible.descend *)
(* [\forall {A : \Universe} {R : A -> A -> \Prop} {x : A} {y : A},
 *    Accessible R x ->
 *    R y x ->
 *    Accessible R y]
 *)
Definition descend :=
  \fun {A : \Universe} {R : A -> A -> \Prop} {x : A} {y : A} (a : Accessible R x) (r : R y x) .
    match a with
    | Accessible.introduction step => step y r
    end.

(* Let [A] be a type, [R : A -> A -> \Prop] a binary relation on [A],
 * and [F : A -> \Universe] a family of types indexed by [A].
 *
 * Let [step : Induction.Step R F] be an induction step.
 * For any [z : A], [step] constructs a value of type [F z] given
 * a function that supplies a value of type [F y] for any [y : A]
 * and any proof [r : R y z].
 *
 * Given [x : A] and a proof [a : Accessible R x], the application
 * [Accessible.recursion step x a] returns a value of type [F x].
 *
 * The local function [go] takes an element [z : A] and recurses
 * structurally on the proof [b : Accessible R z]. In the initial
 * call [go x a], [z] is [x] and [b] is [a].
 *
 * In this initial call, when [step] requests a value of type [F y]
 * with a proof [r : R y x], [Accessible.descend a r] supplies the proof of
 * [Accessible R y] needed for the recursive call [go y (Accessible.descend a r)].
 *)
(* Accessible.recursion *)
(* Type:
 *   [\forall {A : \Universe} {R : A -> A -> \Prop} {F : A -> \Universe},
 *      Induction.Step R F ->
 *      (\forall (x : A), Accessible R x -> F x)]
 *
 * Schematic representation:
 *   [\forall {A : \Universe@{i}} {R : A -> A -> \Prop} {F : A -> \Universe@{j}},
 *      (\forall (z : A), (\forall (y : A), R y z -> F y) -> F z) ->
 *      (\forall (x : A), Accessible R x -> F x)]
 *)
Definition recursion :=
  \fun {A : \Universe} {R : A -> A -> \Prop} {F : A -> \Universe}
    (step : Induction.Step R F) (x : A) (a : Accessible R x) .
    let fix go (z : A) (b : Accessible R z) {struct b} : F z :=
      step z (\fun (y : A) (r : R y z) . go y (Accessible.descend b r))
    in go x a.

Module Law. (* Accessible.Law *)

Module recursion. (* Accessible.Law.recursion *)

(* Let [step : Induction.Step R F] be an induction step, and let
 * [a : Accessible R x] be a proof that [x : A] is accessible under [R].
 *
 * The induction hypothesis at [x] is a dependent function of type
 * [\forall (y : A), R y x -> F y].
 * For any [y : A] and any proof [r : R y x], this function returns
 * [Accessible.recursion step y (Accessible.descend a r)], a value of type [F y].
 *
 * The value of [Accessible.recursion step x a] is equal to the result of applying
 * [step] to [x] and this induction hypothesis.
 * Thus, the following recursion equation holds.
 *
 *   [Accessible.recursion step x a
 *    = step x (\fun (y : A) (r : R y x) . Accessible.recursion step y (Accessible.descend a r))]
 *)
(* Accessible.Law.recursion.computation *)
Theorem computation
  : \forall {A : \Universe} {R : A -> A -> \Prop} {F : A -> \Universe}
      (step : Induction.Step R F) (x : A) (a : Accessible R x),
      Accessible.recursion step x a
      = step x (\fun (y : A) (r : R y x) . Accessible.recursion step y (Accessible.descend a r)).
Proof.
  intros A R F step x a.
  match a with | f end.
  quod idem est.
Qed.

(* Let [step : Induction.Step R F] be an induction step satisfying
 * [Induction.Step.Proposition.Extensional step].
 *
 * For any [x : A], suppose that [a : Accessible R x] and
 * [b : Accessible R x] are two proofs that [x] is accessible under [R].
 *
 * The result of [Accessible.recursion] is independent of the choice of proof
 * of accessibility. That is, [Accessible.recursion step x a = Accessible.recursion step x b].
 *)
(* Accessible.Law.recursion.independence *)
Theorem independence
  : \forall {A : \Universe} {R : A -> A -> \Prop} {F : A -> \Universe} {step : Induction.Step R F}, Induction.Step.Proposition.Extensional step ->
      \forall (x : A) (a : Accessible R x) (b : Accessible R x),
      Accessible.recursion step x a = Accessible.recursion step x b.
Proof.
  intros A R F step extensional x a b.
  let P := \fun (x : A) .
            \forall (a : Accessible R x) (b : Accessible R x),
              Accessible.recursion step x a = Accessible.recursion step x b.
  let proof recursor := Accessible.recursion (R := R) (F := P).

  (* [at 2] is the [P] in the conclusion, the one in the premise stays folded. *)
  unfold &P at 2 in recursor.

  lemma descent : Induction.Step R P.
  {
    rm a b x.
    unfold Induction.Step in |- *.
    intros x recurse.
    unfold &P in |- *.
    intros a b.
    leibniz (Accessible.Law.recursion.computation step x a) in |- *.
    leibniz (Accessible.Law.recursion.computation step x b) in |- *.
    let f := \fun (y : A) (r : R y x) .
      Accessible.recursion step y (Accessible.descend a r) in |- *.
    let g := \fun (y : A) (r : R y x) .
      Accessible.recursion step y (Accessible.descend b r) in |- *.
    let proof H := extensional x.
    let proof H' := H f g.

    lemma pointwise : \forall (y : A) (r : R y x), f y r = g y r.
    {
      intros y r.
      unfold &f, &g in |- *.
      let a' := Accessible.descend a r in |- *.
      let b' := Accessible.descend b r in |- *.
      let proof h := recurse y r.
      unfold &P in h.
      ipso (h a' b').
    }

    ipso (modus ponens H', pointwise).
  }

  ipso (recursor descent x a a b).
Qed.

End recursion. (* Accessible.Law.recursion *)

End Law. (* Accessible.Law *)

End Accessible. (* Accessible *)

#[export]
Abbreviation Accessible := Accessible.T.
