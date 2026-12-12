(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Nand. (* Nand *)

(* An operation [nand] from a value of [L] and one of [R] to one of [O]. It states no law: each type
 * states its own.
 *)
(* Nand.T *)
Class T (L : \Universe) (R : \Universe) (O : \Universe) : \Universe :=
  { nand : L -> R -> O }.

#[global]
Arguments nand : simpl never.

#[global]
Hint Mode T ! ! - : typeclass_instances.

#[export]
Abbreviation Nand := T.

End Nand. (* Nand *)

#[export]
Abbreviation Nand := Nand.T.

(* [a \nand b] is the nand of the type of [a] and [b]; [(\nand)] is the operation by itself. *)
#[global]
Notation "( \nand )" := Nand.nand
  : principia_type_scope.
#[global]
Notation "a \nand b" := (Nand.nand a b)
  : principia_type_scope.
