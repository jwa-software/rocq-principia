(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Tactic.SIMPL.
From Principia Require Import Tactic.UNFOLD.
From Principia Require Import Relation.Accessible.
From Principia Require Import Relation.Induced.
From Principia Require Import Relation.Induction.

(* [R y x] says that [y] is below [x]. *)

Module WF. (* WF *)

(* [R] is well founded when every point is accessible. *)
(* WF.T *)
Class T {A : \Universe} (R : A -> A -> \Prop) : \Prop :=
  { accessibility : \forall (x : A), Accessible R x }.

#[global]
Hint Mode T ! - : typeclass_instances.

#[export]
Abbreviation WF := T.

(* The function that [step] defines: its answer at [x] comes from [step] and
 * its answers below [x].
 *)
(* WF.recursion *)
(* [\forall {A : \Universe} {R : A -> A -> \Prop} {P : A -> \Universe} {W : WF R},
 *    Induction.Step R P -> (\forall (x : A), P x)]
 *)
Definition recursion :=
  \fun {A : \Universe} {R : A -> A -> \Prop} {P : A -> \Universe} {W : WF R}
    (step : Induction.Step R P) (x : A) .
    (Accessible.recursion step x (accessibility x)).

Module induced. (* WF.induced *)

(* If [f x] is accessible under [R], then [x] is accessible under
 * [Induced R f]. It ends in [Defined] so that it computes.
 *)
(* [\forall {A : \Universe} {B : \Universe} {R : B -> B -> \Prop} {f : A -> B} {b : B},
 *    (Accessible R b) ->
 *    (\forall (x : A), R (f x) b -> Accessible (Induced R f) x)]
 *)
(* WF.induced.accessibility *)
Theorem accessibility
  : \forall {A : \Universe} {B : \Universe} {R : B -> B -> \Prop} {f : A -> B} {b : B},
      (Accessible R b) ->
      (\forall (x : A), R (f x) b -> Accessible (Induced R f) x).
Proof.
  intros A B R f b a.
  lemma descent
    : Induction.Step &R
        (\fun (c : &B) . \forall (x : &A), &R (&f x) c -> Accessible (Induced &R &f) x).
  {
    intros c recurse x r.
    let proof facto := Accessible.introduction
      (\fun (y : A) (s : Induced R f y x) . recurse (f x) r y (Induced.Law.elimination s)).
    ipso facto.
  }
  ipso (Accessible.recursion &descent &b &a).
Defined.

(* If [R] is well founded, so is [Induced R f]. The class's field is written
 * [WF.accessibility], since [accessibility] here is the theorem above.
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
                    induced.accessibility (WF.accessibility (f x)) y
                                          (Induced.Law.elimination s)) |}.
Defined.

End induced. (* WF.induced *)

Module Law. (* WF.Law *)

Module recursion. (* WF.Law.recursion *)

(* WF.Law.recursion.computation *)
Theorem computation
  : \forall {A : \Universe} {R : A -> A -> \Prop} {P : A -> \Universe} {W : WF R}
      {step : Induction.Step R P},
      Induction.Step.Extensional step ->
      \forall (x : A),
        recursion step x
      = step x (\fun (y : A) (r : R y x) . recursion step y).
Proof.
  intros A R P W step extensional x.
  unfold recursion in |- *.
  leibniz (Accessible.Law.recursion.computation step x (accessibility x)) in |- *.
  lemma pointwise
    : \forall (y : &A) (r : &R y &x),
        Accessible.recursion &step y (Accessible.descend (accessibility &x) r)
        = Accessible.recursion &step y (accessibility y).
  {
    intros y r.
    let proof facto := Accessible.Law.recursion.independence
      extensional
      y
      (Accessible.descend (accessibility x) r)
      (accessibility y).
    ipso facto.
  }
  ipso (extensional &x _ _ &pointwise).
Qed.

End recursion. (* WF.Law.recursion *)

End Law. (* WF.Law *)

End WF. (* WF *)

#[export]
Abbreviation WF := WF.T.
