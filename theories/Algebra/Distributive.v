(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Distributive. (* Distributive *)

(* Distributive.T *)
Class T {A : \Universe} (mul : A -> A -> A) (add : A -> A -> A) : \Prop :=
  { distributivity
    : \forall (x : A) (y : A) (z : A),
        mul x (add y z) = add (mul x y) (mul x z)
        \Conjunction mul (add y z) x = add (mul y x) (mul z x) }.

#[global] Hint Mode T ! - - : typeclass_instances.

Abbreviation Distributive := T.

End Distributive. (* Distributive *)

Abbreviation Distributive := Distributive.T.
