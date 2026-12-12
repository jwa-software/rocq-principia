(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Emptiable. (* Emptiable *)

(* [C] is emptiable when [empty] is the collection of [C] that holds no element. *)
(* Emptiable.T *)
Class T (C : \Universe) : \Universe :=
  { empty : C }.

#[global]
Hint Mode T ! : typeclass_instances.

#[export]
Abbreviation Emptiable := T.

End Emptiable. (* Emptiable *)

#[export]
Abbreviation Emptiable := Emptiable.T.

(* [\empty] is the empty collection of the type the context expects. *)
#[global]
Notation "\empty" := Emptiable.empty
  : principia_type_scope.
