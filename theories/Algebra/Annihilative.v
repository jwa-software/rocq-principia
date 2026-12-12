(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Annihilative. (* Annihilative *)

(* Annihilative.T *)
Class T {A : \Universe} (op : A -> A -> A) (zero : A) : \Prop :=
  { annihilativity
    : \forall (x : A), op zero x = zero \Conjunction op x zero = zero }.

#[global]
Hint Mode T ! - - : typeclass_instances.

#[export]
Abbreviation Annihilative := T.

End Annihilative. (* Annihilative *)

#[export]
Abbreviation Annihilative := Annihilative.T.
