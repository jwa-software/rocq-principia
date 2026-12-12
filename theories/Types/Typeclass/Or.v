(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Or. (* Or *)

(* An operation [or] from a value of [L] and one of [R] to one of [O]. It states no law: the laws of
 * an or are those of the classes of [Algebra] over [(\or)].
 *)
(* Or.T *)
Class T (L : \Universe) (R : \Universe) (O : \Universe) : \Universe :=
  { or : L -> R -> O }.

#[global]
Arguments or : simpl never.

#[global]
Hint Mode T ! ! - : typeclass_instances.

#[export]
Abbreviation Or := T.

End Or. (* Or *)

#[export]
Abbreviation Or := Or.T.

(* [a \or b] is the or of the type of [a] and [b]; [(\or)] is the operation by itself. *)
#[global]
Notation "( \or )" := Or.or
  : principia_type_scope.
#[global]
Notation "a \or b" := (Or.or a b)
  : principia_type_scope.
