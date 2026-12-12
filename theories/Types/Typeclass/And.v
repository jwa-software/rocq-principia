(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module And. (* And *)

(* An operation [and] from a value of [L] and one of [R] to one of [O]. It states no law: the laws
 * of an and are those of the classes of [Algebra] over [(\and)].
 *)
(* And.T *)
Class T (L : \Universe) (R : \Universe) (O : \Universe) : \Universe :=
  { and : L -> R -> O }.

#[global]
Arguments and : simpl never.

#[global]
Hint Mode T ! ! - : typeclass_instances.

#[export]
Abbreviation And := T.

End And. (* And *)

#[export]
Abbreviation And := And.T.

(* [a \and b] is the and of the type of [a] and [b]; [(\and)] is the operation by itself. *)
#[global]
Notation "( \and )" := And.and
  : principia_type_scope.
#[global]
Notation "a \and b" := (And.and a b)
  : principia_type_scope.
