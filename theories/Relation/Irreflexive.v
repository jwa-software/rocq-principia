(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Irreflexive. (* Irreflexive *)

(* Irreflexive.T *)
Class T {A : \Universe} (R : A -> A -> \Prop) : \Prop :=
  { irreflexivity
    : \forall (x : A), \neg R x x }.

#[global]
Hint Mode T ! - : typeclass_instances.

#[export]
Abbreviation Irreflexive := T.

End Irreflexive. (* Irreflexive *)

#[export]
Abbreviation Irreflexive := Irreflexive.T.
