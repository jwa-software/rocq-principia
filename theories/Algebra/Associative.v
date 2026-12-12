(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Associative. (* Associative *)

(* Associative.T *)
Class T {A : \Universe} (op : A -> A -> A) : \Prop :=
  { associativity
    : \forall (x : A) (y : A) (z : A), op (op x y) z = op x (op y z) }.

#[global]
Hint Mode T ! - : typeclass_instances.

#[export]
Abbreviation Associative := T.

End Associative. (* Associative *)

#[export]
Abbreviation Associative := Associative.T.
