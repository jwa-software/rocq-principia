(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Antisymmetric. (* Antisymmetric *)

(* Antisymmetric.T *)
Class T {A : \Universe} (R : A -> A -> \Prop) : \Prop :=
  { antisymmetry
    : \forall (x : A) (y : A), R x y -> R y x -> x = y }.

#[global]
Hint Mode T ! - : typeclass_instances.

#[export]
Abbreviation Antisymmetric := T.

End Antisymmetric. (* Antisymmetric *)

#[export]
Abbreviation Antisymmetric := Antisymmetric.T.
