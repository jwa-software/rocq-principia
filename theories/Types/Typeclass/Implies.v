(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Implies. (* Implies *)

(* An operation [implies] from a value of [L] and one of [R] to one of [O]. It states no law: each
 * type states its own.
 *)
(* Implies.T *)
Class T (L : \Universe) (R : \Universe) (O : \Universe) : \Universe :=
  { implies : L -> R -> O }.

#[global]
Arguments implies : simpl never.

#[global]
Hint Mode T ! ! - : typeclass_instances.

#[export]
Abbreviation Implies := T.

End Implies. (* Implies *)

#[export]
Abbreviation Implies := Implies.T.

(* [a \implies b] is the implication of the type of [a] and [b]; [(\implies)] is the operation
 * by itself.
 *)
#[global]
Notation "( \implies )" := Implies.implies
  : principia_type_scope.
#[global]
Notation "a \implies b" := (Implies.implies a b)
  : principia_type_scope.
