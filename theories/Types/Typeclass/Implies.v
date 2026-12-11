(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Implies. (* Implies *)

(* An operation [implies] on the values of [A]. It states no law: each type states its own. *)
(* Implies.T *)
Class T (A : \Universe) : \Universe :=
  { implies : A -> A -> A }.

Arguments implies : simpl never.

#[global] Hint Mode T ! : typeclass_instances.

Abbreviation Implies := T.

End Implies. (* Implies *)

Abbreviation Implies := Implies.T.

(* [a \implies b] is the implication of the type of [a] and [b]; [(\implies)] is the operation
 * by itself.
 *)
Notation "( \implies )" := Implies.implies
  : principia_type_scope.
Notation "a \implies b" := (Implies.implies a b)
  : principia_type_scope.
