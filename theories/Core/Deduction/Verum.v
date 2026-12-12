(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.Notations.

#[local]
Unset Elimination Schemes.

(* Verum is the true proposition, with [\verum] its one proof. [discriminate]
 * looks both of these up by registered name and reports
 * [not found in table: core.True.type] without them.
 *)
Module Verum. (* Verum *)

(* Verum.T *)
Inductive T : \Prop :=
  | introduction : T.

#[export]
Abbreviation Verum := T.

End Verum. (* Verum *)

#[export]
Abbreviation Verum := Verum.T.

#[global]
Register Verum as core.True.type.
#[global]
Register Verum.introduction as core.True.I.

(* [Verum] spelled as a word. *)
#[global]
Notation "\Verum" := Verum (only parsing)
  : principia_type_scope.

(* [\verum] : [\Verum], its one proof. *)
#[global]
Notation "\verum" := Verum.introduction
  : principia_type_scope.
