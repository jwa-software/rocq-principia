(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Symmetric. (* Symmetric *)

(* Symmetric.T *)
Class T {A : \Universe} (R : A -> A -> \Prop) : \Prop :=
  { symmetry
    : \forall (x : A) (y : A), R x y -> R y x }.

#[global] Hint Mode T ! - : typeclass_instances.

Abbreviation Symmetric := T.

End Symmetric. (* Symmetric *)

Abbreviation Symmetric := Symmetric.T.
