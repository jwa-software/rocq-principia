(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Xor. (* Xor *)

(* An operation [xor] on the values of [A]. It states no law: the laws of a xor are those of
 * the classes of [Algebra] over [(\xor)].
 *)
(* Xor.T *)
Class T (A : \Universe) : \Universe :=
  { xor : A -> A -> A }.

Arguments xor : simpl never.

#[global] Hint Mode T ! : typeclass_instances.

Abbreviation Xor := T.

End Xor. (* Xor *)

Abbreviation Xor := Xor.T.

(* [a \xor b] is the xor of the type of [a] and [b]; [(\xor)] is the operation by itself. *)
Notation "( \xor )" := Xor.xor
  : principia_type_scope.
Notation "a \xor b" := (Xor.xor a b)
  : principia_type_scope.
