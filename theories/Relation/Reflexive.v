(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Reflexive. (* Reflexive *)

(* Reflexive.T *)
Class T {A : \Universe} (R : A -> A -> \Prop) : \Prop :=
  { reflexivity
    : \forall (x : A), R x x }.

#[global]
Hint Mode T ! - : typeclass_instances.

#[export]
Abbreviation Reflexive := T.

End Reflexive. (* Reflexive *)

#[export]
Abbreviation Reflexive := Reflexive.T.
