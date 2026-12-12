(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Negate. (* Negate *)

(* An operation [negate] from a value of [A] to one of [B]. It states no law: each type states its
 * own.
 *)
(* Negate.T *)
Class T (A : \Universe) (B : \Universe) : \Universe :=
  { negate : A -> B }.

#[global]
Arguments negate : simpl never.

#[global]
Hint Mode T ! - : typeclass_instances.

#[export]
Abbreviation Negate := T.

End Negate. (* Negate *)

#[export]
Abbreviation Negate := Negate.T.

(* [\negate x] and [- x] are the negation of [x]; [(\negate)] is the operation by itself. *)
#[global]
Notation "( \negate )" := Negate.negate
  : principia_type_scope.
#[global]
Notation "\negate x" := (Negate.negate x) (only parsing)
  : principia_type_scope.
#[global]
Notation "- x" := (Negate.negate x)
  : principia_type_scope.
