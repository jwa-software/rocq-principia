(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Types.Base.Bool.

Module Membership. (* Membership *)

(* [C] has a membership when [belongs_to a c] tells whether [a] belongs to [c]. It states no law:
 * a law would tie the test to another operation, and so belongs to the class of that operation.
 *)
(* Membership.T *)
Class T (C : \Universe) (A : \Universe) : \Universe :=
  { belongs_to : A -> C -> \Bool }.

#[global]
Arguments belongs_to : simpl never.

#[global]
Hint Mode T ! - : typeclass_instances.

#[export]
Abbreviation Membership := T.

End Membership. (* Membership *)

#[export]
Abbreviation Membership := Membership.T.

(* [(\belongs_to)] is the test by itself. *)
#[global]
Notation "( \belongs_to )" := Membership.belongs_to
  : principia_type_scope.

(* [a \belongs_to c] tells whether [a] belongs to [c]. *)
#[global]
Notation "a \belongs_to c" := (Membership.belongs_to a c)
  : principia_type_scope.
