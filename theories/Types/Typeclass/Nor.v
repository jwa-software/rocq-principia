(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Nor. (* Nor *)

(* An operation [nor] from a value of [L] and one of [R] to one of [O]. It states no law: each type
 * states its own.
 *)
(* Nor.T *)
Class T (L : \Universe) (R : \Universe) (O : \Universe) : \Universe :=
  { nor : L -> R -> O }.

Arguments nor : simpl never.

#[global] Hint Mode T ! ! - : typeclass_instances.

Abbreviation Nor := T.

End Nor. (* Nor *)

Abbreviation Nor := Nor.T.

(* [a \nor b] is the nor of the type of [a] and [b]; [(\nor)] is the operation by itself. *)
Notation "( \nor )" := Nor.nor
  : principia_type_scope.
Notation "a \nor b" := (Nor.nor a b)
  : principia_type_scope.
