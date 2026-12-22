(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Types.Base.Bool.

Module Inclusion. (* Inclusion *)

(* [C] has an inclusion when [included_in s t] tells whether what [s] holds is in [t]. It states
 * no law, since what a collection holds differs: elements, pairs, or counts.
 *)
(* Inclusion.T *)
Class T (C : \Universe) : \Universe :=
  { included_in : C -> C -> \Bool }.

#[global]
Arguments included_in : simpl never.

#[global]
Hint Mode T ! : typeclass_instances.

#[export]
Abbreviation Inclusion := T.

End Inclusion. (* Inclusion *)

#[export]
Abbreviation Inclusion := Inclusion.T.

(* [(\included_in)] is the test by itself. *)
#[global]
Notation "( \included_in )" := Inclusion.included_in
  : principia_type_scope.

(* [s \included_in t] tells whether what [s] holds is in [t]. *)
#[global]
Notation "s \included_in t" := (Inclusion.included_in s t)
  : principia_type_scope.
