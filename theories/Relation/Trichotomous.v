(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Trichotomous. (* Trichotomous *)

(* Trichotomous.T *)
Class T {A : \Universe} (R : A -> A -> \Prop) : \Prop :=
  { trichotomy
    : \forall (x : A) (y : A), R x y \Disjunction x = y \Disjunction R y x }.

#[global]
Hint Mode T ! - : typeclass_instances.

#[export]
Abbreviation Trichotomous := T.

End Trichotomous. (* Trichotomous *)

#[export]
Abbreviation Trichotomous := Trichotomous.T.
