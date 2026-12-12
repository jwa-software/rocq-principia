(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Xnor. (* Xnor *)

(* An operation [xnor] from a value of [L] and one of [R] to one of [O]. It states no law: each type
 * states its own.
 *)
(* Xnor.T *)
Class T (L : \Universe) (R : \Universe) (O : \Universe) : \Universe :=
  { xnor : L -> R -> O }.

#[global]
Arguments xnor : simpl never.

#[global]
Hint Mode T ! ! - : typeclass_instances.

#[export]
Abbreviation Xnor := T.

End Xnor. (* Xnor *)

#[export]
Abbreviation Xnor := Xnor.T.

(* [a \xnor b] is the xnor of the type of [a] and [b]; [(\xnor)] is the operation by itself. *)
#[global]
Notation "( \xnor )" := Xnor.xnor
  : principia_type_scope.
#[global]
Notation "a \xnor b" := (Xnor.xnor a b)
  : principia_type_scope.
