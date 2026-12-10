(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module And. (* And *)

(* An operation [and] on the values of [A]. It states no law: the laws of an and are those of
 * the classes of [Algebra] over [(\and)].
 *)
(* And.T *)
Class T (A : \Universe) : \Universe :=
  { and : A -> A -> A }.

Arguments and : simpl never.

Abbreviation And := T.

End And. (* And *)

Abbreviation And := And.T.

(* The type of the operands chooses the instance, and a term whose type is not known yet is
 * refused.
 *)
#[global] Hint Mode And.T ! : typeclass_instances.

(* [a \and b] is the and of the type of [a] and [b]; [(\and)] is the operation by itself. *)
Notation "( \and )" := And.and
  : principia_type_scope.
Notation "a \and b" := (And.and a b)
  : principia_type_scope.
