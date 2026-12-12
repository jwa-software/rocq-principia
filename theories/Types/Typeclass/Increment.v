(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Increment. (* Increment *)

(* An operation [increment] from a value of [A] to one of [B]. It states no law: each type states
 * its own.
 *)
(* Increment.T *)
Class T (A : \Universe) (B : \Universe) : \Universe :=
  { increment : A -> B }.

#[global]
Arguments increment : simpl never.

#[global]
Hint Mode T ! - : typeclass_instances.

#[export]
Abbreviation Increment := T.

End Increment. (* Increment *)

#[export]
Abbreviation Increment := Increment.T.

(* [\increment n] is one more than [n] in the type of [n]; [(\increment)] is the operation by
 *   itself.
 *)
#[global]
Notation "( \increment )" := Increment.increment
  : principia_type_scope.
#[global]
Notation "\increment n" := (Increment.increment n)
  : principia_type_scope.
