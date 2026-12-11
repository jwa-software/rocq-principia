(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Decrement. (* Decrement *)

(* An operation [decrement] on the values of [A]. It states no law: each type states its own. *)
(* Decrement.T *)
Class T (A : \Universe) : \Universe :=
  { decrement : A -> A }.

Arguments decrement : simpl never.

#[global] Hint Mode T ! : typeclass_instances.

Abbreviation Decrement := T.

End Decrement. (* Decrement *)

Abbreviation Decrement := Decrement.T.

(* [\decrement n] is one less than [n] in the type of [n]; [(\decrement)] is the operation by itself. *)
Notation "( \decrement )" := Decrement.decrement
  : principia_type_scope.
Notation "\decrement n" := (Decrement.decrement n)
  : principia_type_scope.
