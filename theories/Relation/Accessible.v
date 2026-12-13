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

(* [x] is accessible when every [y] with [R y x] is accessible. *)
(* Accessible.T *)
Inductive T {A : \Universe} (R : A -> A -> \Prop) (x : A) : \Prop :=
  | introduction
    : (\forall (y : A), R y x -> T R y) -> T R x.

#[global]
Arguments Accessible.introduction {A} {R} {x} descend.

#[export]
Abbreviation Accessible := T.

(* If [x] is accessible and [R y x], then [y] is accessible. *)
(* Accessible.descend *)
(* [\forall {A : \Universe} {R : A -> A -> \Prop} {x : A} {y : A},
 *    Accessible R x -> R y x -> Accessible R y]
 *)
Definition descend :=
  \fun {A : \Universe} {R : A -> A -> \Prop} {x : A} {y : A}
    (a : Accessible R x) (r : R y x) .
    match a with
    | Accessible.introduction step => step y r
    end.

(* The function that [step] defines on the accessible points. *)
(* Accessible.recursion *)
(* [\forall {A : \Universe} {R : A -> A -> \Prop} {P : A -> \Universe},
 * Induction.Step R P -> (\forall (x : A), Accessible R x -> P x)]
 *)
Fixpoint recursion
  {A : \Universe} {R : A -> A -> \Prop} {P : A -> \Universe}
  (step : Induction.Step R P)
  (x : A)
  (a : Accessible R x)
  {struct a}
  : P x :=
  step x (\fun (y : A) (r : R y x) . recursion step y (descend a r)).

Module Law. (* Accessible.Law *)

Module recursion. (* Accessible.Law.recursion *)

(* [recursion] unfolds by one [step]. *)
(* Accessible.Law.recursion.computation *)
Theorem computation
  : \forall {A : \Universe} {R : A -> A -> \Prop} {P : A -> \Universe}
      (step : Induction.Step R P)
      (x : A)
      (a : Accessible R x),
      recursion step x a
    = step x (\fun (y : A) (r : R y x) . recursion step y (descend a r)).
Proof.
  intros A R P step x a.
  match a with | f end.
  quod idem est.
Qed.

(* With an extensional [step], the answer does not depend on the proof of
 * accessibility.
 *)
(* Accessible.Law.recursion.independence *)
Theorem independence
  : \forall {A : \Universe} {R : A -> A -> \Prop} {P : A -> \Universe} {step : Induction.Step R P},
      Induction.Step.Extensional step ->
      \forall (x : A) (a : Accessible R x) (b : Accessible R x),
      recursion step x a = recursion step x b.
Proof.
  intros A R _P step extensional x a b.
  let P := \fun (x : A) .
            \forall (a : Accessible R x) (b : Accessible R x),
              recursion step x a = recursion step x b.
  let proof recursor := recursion (R := R) (P := P).

  (* [at 2] is the [P] in the conclusion; the one in the premise stays
   * folded.
   *)
  unfold &P at 2 in recursor.

  lemma descent : Induction.Step R &P.
  {
    rm a b x.
    unfold Induction.Step in |- *.
    intros x recurse.
    unfold &P in |- *.
    intros a b.
    leibniz (recursion.computation step x a) in |- *.
    leibniz (recursion.computation step x b) in |- *.
    let f := \fun (y : A) (r : R y x) . recursion step y (descend a r) in |- *.
    let g := \fun (y : A) (r : R y x) . recursion step y (descend b r) in |- *.
    let proof H := extensional x.
    let proof H' := H f g.

    lemma pointwise : \forall (y : A) (r : R y x), f y r = g y r.
    {
      intros y r.
      unfold &f, &g in |- *.
      let a' := descend a r in |- *.
      let b' := descend b r in |- *.
      let proof h := recurse y r.
      unfold &P in h.
      ipso (h a' b').
    }

    ipso (modus ponens H', pointwise).
  }

  ipso (recursor &descent &x &a &a &b).
Qed.

End recursion. (* Accessible.Law.recursion *)

End Law. (* Accessible.Law *)

End Accessible. (* Accessible *)

#[export]
Abbreviation Accessible := Accessible.T.
