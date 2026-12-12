(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Transitive. (* Transitive *)

(* Transitive.T *)
Class T {A : \Universe} (R : A -> A -> \Prop) : \Prop :=
  { transitivity
    : \forall (x : A) (y : A) (z : A), R x y -> R y z -> R x z }.

#[global]
Hint Mode T ! - : typeclass_instances.

#[export]
Abbreviation Transitive := T.

End Transitive. (* Transitive *)

#[export]
Abbreviation Transitive := Transitive.T.

(* The law [euclid] joins two steps of one relation with. *)
#[global]
Ltac2 Set EUCLID.transitivity := fun () => Some constr:(@Transitive.transitivity).
