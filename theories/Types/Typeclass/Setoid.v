(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Relation.Reflexive.
From Principia Require Import Relation.Symmetric.
From Principia Require Import Relation.Transitive.

Module Setoid. (* Setoid *)

(* A setoid is a type together with an equivalence [R] on it. *)
(* Setoid.T *)
Class T {A : \Universe} (R : A -> A -> \Prop) : \Prop :=
  { reflexivity  :: Reflexive  R
  ; symmetry     :: Symmetric  R
  ; transitivity :: Transitive R }.

#[global]
Hint Mode T ! - : typeclass_instances.

End Setoid. (* Setoid *)

#[export]
Abbreviation Setoid := Setoid.T.

#[export]
Existing Instance Setoid.reflexivity.
#[export]
Existing Instance Setoid.symmetry.
#[export]
Existing Instance Setoid.transitivity.

(* The instances for the two relations of [Core] sit here, since [Core] sees
 * no class.
 *)

#[export]
Instance Biconditional_setoid
  : Setoid Biconditional :=
  {| Setoid.reflexivity :=
      {| Reflexive.reflexivity := Biconditional.Law.reflexivity |}
   ; Setoid.symmetry :=
      {| Symmetric.symmetry := @Biconditional.Law.symmetry |}
   ; Setoid.transitivity :=
      {| Transitive.transitivity := @Biconditional.Law.transitivity |} |}.

#[export]
Instance Identity_setoid
  : \forall (A : \Universe), Setoid (@Identity A) :=
  \fun (A : \Universe) .
    ({| Setoid.reflexivity :=
          {| Reflexive.reflexivity := @Identity.reflexivity A |}
      ; Setoid.symmetry :=
          {| Symmetric.symmetry := @Identity.symmetry A |}
      ; Setoid.transitivity :=
          {| Transitive.transitivity := @Identity.transitivity A |} |}).
