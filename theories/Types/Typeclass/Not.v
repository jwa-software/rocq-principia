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

Arguments not : simpl never.

#[global] Hint Mode T ! - : typeclass_instances.

Abbreviation Not := T.

End Not. (* Not *)

Abbreviation Not := Not.T.

(* [\not b] is the not of the type of [b]; [(\not)] is the operation by itself. *)
Notation "( \not )" := Not.not
  : principia_type_scope.
Notation "\not b" := (Not.not b)
  : principia_type_scope.
