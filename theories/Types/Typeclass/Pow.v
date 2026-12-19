(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Pow. (* Pow *)

(* An operation [pow] from a value of [L] and one of [R] to one of [O]. It states no law: each
 * type states its own.
 *)
(* Pow.T *)
Class T (L : \Universe) (R : \Universe) (O : \Universe) : \Universe :=
  { pow : L -> R -> O }.

#[global]
Arguments pow : simpl never.

#[global]
Hint Mode T ! ! - : typeclass_instances.

#[export]
Abbreviation Pow := T.

End Pow. (* Pow *)

#[export]
Abbreviation Pow := Pow.T.

(* [m \pow n] and [m ^ n] are [m] to the power [n]; [(\pow)] is the operation by itself. *)
#[global]
Notation "( \pow )" := Pow.pow
  : principia_type_scope.
#[global]
Notation "m \pow n" := (Pow.pow m n) (only parsing)
  : principia_type_scope.
#[global]
Notation "m ^ n" := (Pow.pow m n)
  : principia_type_scope.
#[global]
Notation "( ^ )" := Pow.pow (only parsing)
  : principia_type_scope.
