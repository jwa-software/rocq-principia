(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.Deduction.Conditional.
From Principia Require Import Core.Notations.

#[local]
Unset Elimination Schemes.

Module Exists. (* Exists *)

(* [P] is a predicate, not a binder: [forsome x, p] is [Exists (fun x . p)],
 * so the [x] is bound by the [fun] and [Exists] never binds anything.
 *)
(* Exists.T *)
Inductive T (A : \Universe) (P : A -> \Prop) : \Prop :=
  | introduction : \forall (x : A), P x -> T A P.

#[global]
Arguments Exists.T {A} P.
#[global]
Arguments Exists.introduction {A} {P} x _.

#[export]
Abbreviation Exists := T.

(* The [..] is what lets one [forsome] carry several binders, nesting into
 * one [Exists] each. The comma matches the kernel's [forall x, p].
 *)
#[global]
Notation "'forsome' x .. y , p" := (Exists (fun x . .. (Exists (fun y . p)) ..))
  : principia_type_scope.

(* [forsome] spelled as a word. *)
#[global]
Notation "\forsome x .. y , p" := (Exists (fun x . .. (Exists (fun y . p)) ..)) (only parsing)
  : principia_type_scope.

(* A witness, then a proof of [P] at it. [false] cannot be the witness here:
 * the second argument would have to prove [false = true].
 *
 *   Exists.introduction true (Identity.reflexivity true)
 *                       ^^^^  ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
 *                       |     proof
 *                       witness
 *
 * has type [\forsome (b : Bool), b = true].
 *)

End Exists. (* Exists *)

#[export]
Abbreviation Exists := Exists.T.

(* Makes [\forsome], declared in [Module Exists], usable in every file that
 * imports this one.
 *)
Export (notations) Exists.
