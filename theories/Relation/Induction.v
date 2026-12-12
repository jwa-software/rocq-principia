(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Induction. (* Induction *)

(* A step gives the answer at [x] once the answers at every [y] with [R y x]
 * are known.
 *)
(* Induction.Step *)
(* [\forall {A : \Universe}, (A -> A -> \Prop) -> (A -> \Universe) -> \Universe] *)
Definition Step :=
  \fun {A : \Universe} (R : A -> A -> \Prop) (P : A -> \Universe) .
    (\forall (x : A), (\forall (y : A), R y x -> P y) -> P x).

Module Step. (* Induction.Step *)

(* [step] is extensional when [step x f] and [step x g] are the same
 * whenever [f] and [g] agree on every input.
 *)
(* Induction.Step.Extensional *)
(* [\forall {A : \Universe} {R : A -> A -> \Prop} {P : A -> \Universe}, Step R P -> \Prop] *)
Definition Extensional :=
  \fun {A : \Universe} {R : A -> A -> \Prop} {P : A -> \Universe} (step : Step R P) .
    (\forall (x : A)
      (f : \forall (y : A), R y x -> P y)
      (g : \forall (y : A), R y x -> P y),
      (\forall (y : A) (r : R y x), f y r = g y r) -> step x f = step x g).

End Step. (* Induction.Step *)

End Induction. (* Induction *)
