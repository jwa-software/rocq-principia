(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Induction. (* Induction *)

(* Let [A] be a type, [R : A -> A -> \Prop] a binary relation on [A],
 * and [F : A -> \Universe] a family of types indexed by [A].
 * The application [Step R F] returns the type of induction steps,
 * which is a dependent function type.
 * For any [x : A], an induction step constructs a value of type [F x]
 * under the assumption that a value of type [F y] is available for every
 * [y : A] such that [R y x] holds.
 *)
(* Induction.Step *)
(* Type:
 *   [\forall {A : \Universe}, (A -> A -> \Prop) -> (A -> \Universe) -> \Universe]
 *
 * Schematic representation:
 *   [\forall {A : \Universe@{i}},
 *      (A -> A -> \Prop) ->
 *      (A -> \Universe@{j}) ->
 *      (A -> (A -> (\Prop -> \Universe@{j})) -> \Universe@{j})]
 *)
Definition Step :=
  \fun {A : \Universe} (R : A -> A -> \Prop) (F : A -> \Universe) .
    (\forall (x : A), (\forall (y : A), R y x -> F y) -> F x).

Module Step. (* Induction.Step *)

Module Proposition. (* Induction.Step.Proposition *)

(* Let [A] be a type, [R : A -> A -> \Prop] a binary relation on [A],
 * [F : A -> \Universe] a family of types indexed by [A], and
 * [step : Step R F] an induction step.
 * The application [Step.Proposition.Extensional step] returns the proposition that
 * the result of [step] depends only on the values supplied by the
 * induction hypothesis.
 * For any [x : A] and any two induction hypotheses [f] and [g] at [x],
 * [step x f = step x g] whenever [f y r = g y r] for every [y : A]
 * and every proof [r : R y x].
 *)
(* Induction.Step.Proposition.Extensional *)
(* Type:
 *   [\forall {A : \Universe} {R : A -> A -> \Prop} {F : A -> \Universe},
 *      Step R F -> \Prop]
 *
 * Schematic representation:
 *   [\forall {A : \Universe@{i}} {R : A -> A -> \Prop} {F : A -> \Universe@{j}},
 *      Step R F ->
 *      (A ->
 *        (A -> (\Prop -> \Universe@{j})) ->
 *        (A -> (\Prop -> \Universe@{j})) ->
 *        (A -> (\Prop -> \Prop)) ->
 *        \Prop)]
 *)
Definition Extensional :=
  \fun {A : \Universe} {R : A -> A -> \Prop} {F : A -> \Universe} (step : Step R F) .
    (\forall (x : A)
      (f : \forall (y : A), R y x -> F y)
      (g : \forall (y : A), R y x -> F y),
      (\forall (y : A) (r : R y x), f y r = g y r) -> step x f = step x g).

End Proposition. (* Induction.Step.Proposition *)

End Step. (* Induction.Step *)

End Induction. (* Induction *)
