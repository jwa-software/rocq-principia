(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Absorptive. (* Absorptive *)

(* Absorptive.T *)
Class T {A : \Universe} (meet : A -> A -> A) (join : A -> A -> A) : \Prop :=
  { absorptivity
    : \forall (a : A) (b : A), meet a (join a b) = a \Conjunction join a (meet a b) = a }.

#[global]
Hint Mode T ! - - : typeclass_instances.

#[export]
Abbreviation Absorptive := T.

End Absorptive. (* Absorptive *)

#[export]
Abbreviation Absorptive := Absorptive.T.
