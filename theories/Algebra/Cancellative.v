(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Cancellative. (* Cancellative *)

(* Cancellative.T *)
Class T {A : \Universe} (op : A -> A -> A) : \Prop :=
  { cancellativity
    : \forall (x : A) (y : A) (z : A),
      (op x y = op x z -> y = z) \Conjunction (op x y = op z y -> x = z) }.

#[global]
Hint Mode T ! - : typeclass_instances.

#[export]
Abbreviation Cancellative := T.

End Cancellative. (* Cancellative *)

#[export]
Abbreviation Cancellative := Cancellative.T.
