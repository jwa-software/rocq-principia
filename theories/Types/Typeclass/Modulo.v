(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Modulo. (* Modulo *)

(* An operation [modulo] from a value of [L] and one of [R] to one of [O]. It states no law: each
 * type states its own.
 *)
(* Modulo.T *)
Class T (L : \Universe) (R : \Universe) (O : \Universe) : \Universe :=
  { modulo : L -> R -> O }.

#[global]
Arguments modulo : simpl never.

#[global]
Hint Mode T ! ! - : typeclass_instances.

#[export]
Abbreviation Modulo := T.

End Modulo. (* Modulo *)

#[export]
Abbreviation Modulo := Modulo.T.

(* [m \modulo n] and [m %. n] are the remainder of [m] by [n]; [(\modulo)] is the operation by
 * itself.
 *)
#[global]
Notation "( \modulo )" := Modulo.modulo
  : principia_type_scope.
#[global]
Notation "m \modulo n" := (Modulo.modulo m n) (only parsing)
  : principia_type_scope.
#[global]
Notation "m %. n" := (Modulo.modulo m n)
  : principia_type_scope.
#[global]
Notation "( %. )" := Modulo.modulo (only parsing)
  : principia_type_scope.
