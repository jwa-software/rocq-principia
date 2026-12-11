(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Nand. (* Nand *)

(* An operation [nand] on the values of [A]. It states no law: each type states its own. *)
(* Nand.T *)
Class T (A : \Universe) : \Universe :=
  { nand : A -> A -> A }.

Arguments nand : simpl never.

#[global] Hint Mode T ! : typeclass_instances.

Abbreviation Nand := T.

End Nand. (* Nand *)

Abbreviation Nand := Nand.T.

(* [a \nand b] is the nand of the type of [a] and [b]; [(\nand)] is the operation by itself. *)
Notation "( \nand )" := Nand.nand
  : principia_type_scope.
Notation "a \nand b" := (Nand.nand a b)
  : principia_type_scope.
