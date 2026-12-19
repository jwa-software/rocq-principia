(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Inclusion. (* Inclusion *)

(* [C] has an inclusion when [IncludedIn s t] states that what [s] holds is in [t]. It states
 * no law, since what a collection holds differs: elements, pairs, or counts.
 *)
(* Inclusion.T *)
Class T (C : \Universe) : \Universe :=
  { IncludedIn : C -> C -> \Prop }.

#[global]
Hint Mode T ! : typeclass_instances.

#[export]
Abbreviation Inclusion := T.

End Inclusion. (* Inclusion *)

#[export]
Abbreviation Inclusion := Inclusion.T.

(* [(\included_in)] is the relation itself, and [(\includes)] the same relation with its
 * arguments exchanged.
 *)
#[global]
Notation "( \included_in )" := Inclusion.IncludedIn
  : principia_type_scope.
#[global]
Notation "( \includes )" := (\swap Inclusion.IncludedIn)
  : principia_type_scope.

(* [s \included_in t] and [t \includes s] are the same proposition written two ways, so no law
 * is stated for them; the first is the one printed.
 *)
#[global]
Notation "s \included_in t" := (Inclusion.IncludedIn s t)
  : principia_type_scope.

#[global]
Notation "t \includes s" := (Inclusion.IncludedIn s t) (only parsing)
  : principia_type_scope.
