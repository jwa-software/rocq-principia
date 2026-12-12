(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Idempotent. (* Idempotent *)

(* Idempotent.T *)
Class T {A : \Universe} (op : A -> A -> A) : \Prop :=
  { idempotence
    : \forall (x : A), op x x = x }.

#[global]
Hint Mode T ! - : typeclass_instances.

#[export]
Abbreviation Idempotent := T.

End Idempotent. (* Idempotent *)

#[export]
Abbreviation Idempotent := Idempotent.T.
