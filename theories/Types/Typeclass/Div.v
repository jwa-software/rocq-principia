(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Div. (* Div *)

(* An operation [div] from a value of [L] and one of [R] to one of [O]. It states no law: each
 * type states its own.
 *)
(* Div.T *)
Class T (L : \Universe) (R : \Universe) (O : \Universe) : \Universe :=
  { div : L -> R -> O }.

#[global]
Arguments div : simpl never.

#[global]
Hint Mode T ! ! - : typeclass_instances.

#[export]
Abbreviation Div := T.

End Div. (* Div *)

#[export]
Abbreviation Div := Div.T.

(* [m \div n] and [m /. n] are the quotient of [m] by [n]; [(\div)] is the operation by itself. *)
#[global]
Notation "( \div )" := Div.div
  : principia_type_scope.
#[global]
Notation "m \div n" := (Div.div m n) (only parsing)
  : principia_type_scope.
#[global]
Notation "m /. n" := (Div.div m n)
  : principia_type_scope.
#[global]
Notation "( /. )" := Div.div (only parsing)
  : principia_type_scope.
