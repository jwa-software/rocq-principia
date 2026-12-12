(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Not. (* Not *)

(* An operation [not] from a value of [A] to one of [B]. It states no law: the laws of a not are
 * those of the classes of [Algebra] over [(\not)].
 *)
(* Not.T *)
Class T (A : \Universe) (B : \Universe) : \Universe :=
  { not : A -> B }.

#[global]
Arguments not : simpl never.

#[global]
Hint Mode T ! - : typeclass_instances.

#[export]
Abbreviation Not := T.

End Not. (* Not *)

#[export]
Abbreviation Not := Not.T.

(* [\not b] is the not of the type of [b]; [(\not)] is the operation by itself. *)
#[global]
Notation "( \not )" := Not.not
  : principia_type_scope.
#[global]
Notation "\not b" := (Not.not b)
  : principia_type_scope.
