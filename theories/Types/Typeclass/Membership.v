(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Membership. (* Membership *)

(* [C] has a membership when [BelongsTo a c] states that [a] belongs to [c]. It states no law: a law
 * would tie membership to another operation, and so belongs to the class of that operation.
 *)
(* Membership.T *)
Class T (C : \Universe) (A : \Universe) : \Universe :=
  { BelongsTo : A -> C -> \Prop }.

#[global]
Arguments BelongsTo : simpl never.

#[global]
Hint Mode T ! - : typeclass_instances.

#[export]
Abbreviation Membership := T.

End Membership. (* Membership *)

#[export]
Abbreviation Membership := Membership.T.

(* [(\in)] is membership itself, and [(\ni)] the same relation with its arguments exchanged. *)
#[global]
Notation "( \in )" := Membership.BelongsTo
  : principia_type_scope.
#[global]
Notation "( \ni )" := (\swap Membership.BelongsTo)
  : principia_type_scope.

(* [a \in c] and [c \ni a] are the same proposition written two ways, so no law is stated for
 * them; the first is the one printed.
 *)
#[global]
Notation "a \in c" := (Membership.BelongsTo a c).

#[global]
Notation "c \ni a" := (Membership.BelongsTo a c) (only parsing).

#[global]
Notation "a \notin c" := (~ (Membership.BelongsTo a c)).

#[global]
Notation "c \notni a" := (~ (Membership.BelongsTo a c)) (only parsing).
#[global]
Notation "( \notin )" := (fun a c . ~ (Membership.BelongsTo a c)) (only parsing).
#[global]
Notation "( \notni )" := (fun c a . ~ (Membership.BelongsTo a c)) (only parsing).
