(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Nimplies. (* Nimplies *)

(* An operation [nimplies] from a value of [L] and one of [R] to one of [O]. It states no law: each
 * type states its own.
 *)
(* Nimplies.T *)
Class T (L : \Universe) (R : \Universe) (O : \Universe) : \Universe :=
  { nimplies : L -> R -> O }.

Arguments nimplies : simpl never.

#[global] Hint Mode T ! ! - : typeclass_instances.

Abbreviation Nimplies := T.

End Nimplies. (* Nimplies *)

Abbreviation Nimplies := Nimplies.T.

(* [a \nimplies b] is the nonimplication of the type of [a] and [b]; [(\nimplies)] is the operation
 * by itself.
 *)
Notation "( \nimplies )" := Nimplies.nimplies
  : principia_type_scope.
Notation "a \nimplies b" := (Nimplies.nimplies a b)
  : principia_type_scope.
