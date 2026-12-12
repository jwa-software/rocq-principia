(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Total. (* Total *)

(* Total.T *)
Class T {A : \Universe} (R : A -> A -> \Prop) : \Prop :=
  { totality
    : \forall (x : A) (y : A), R x y \Disjunction R y x }.

#[global]
Hint Mode T ! - : typeclass_instances.

#[export]
Abbreviation Total := T.

End Total. (* Total *)

#[export]
Abbreviation Total := Total.T.
