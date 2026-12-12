(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.Deduction.Conditional.
From Principia Require Import Core.Notations.
From Principia Require Import Tactic.All.

#[local]
Unset Elimination Schemes.

(* Falsum is the false proposition: no constructor, so no proof.
 * [discriminate] looks this up by registered name and reports
 * [not found in table: core.False.type] without it.
 *)

Inductive Falsum : \Prop := .

#[global]
Register Falsum as core.False.type.

(* [Falsum] spelled as a word. *)
#[global]
Notation "\Falsum" := Falsum (only parsing)
  : principia_type_scope.

Module Falsum. (* Falsum *)

(* The eliminator that [match ... per] takes, written out. With no ctor the
 * [match] has no branch, and that is the whole proof.
 *)
(* Falsum.induction *)
(* [\forall (P : \Falsum -> \Prop) (f : \Falsum), P f] *)
Definition induction
  : \forall (P : \Falsum -> \Prop) (f : \Falsum), P f
  := \fun (P : \Falsum -> \Prop) (f : \Falsum) .
      match f with end.

Module Law. (* Falsum.Law *)

(* Ex falso: a proof of [\Falsum] proves anything, since there is no case to
 * handle.
 *)
(* Falsum.Law.elimination *)
Theorem elimination : \forall (A : \Prop), \Falsum -> A.
Proof.
  quod est absurdum.
Qed.

End Law. (* Falsum.Law *)

End Falsum. (* Falsum *)

(* [discriminate] closes its goal with the eliminator of the false
 * proposition, which it finds by this registration.
 *)
#[global]
Register Scheme Falsum.induction as ind_dep for Falsum.
