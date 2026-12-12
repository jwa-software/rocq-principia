(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Relation.Reflexive.
From Principia Require Import Relation.Symmetric.
From Principia Require Import Relation.Transitive.

Module Equivalence. (* Equivalence *)

(* Equivalence.T *)
Class T {A : \Universe} (R : A -> A -> \Prop) : \Prop :=
  { reflexivity  :: Reflexive  R
  ; symmetry     :: Symmetric  R
  ; transitivity :: Transitive R }.

#[global]
Hint Mode T ! - : typeclass_instances.

#[export]
Abbreviation Equivalence := T.

End Equivalence. (* Equivalence *)

#[export]
Abbreviation Equivalence := Equivalence.T.

#[export]
Existing Instance Equivalence.reflexivity.
#[export]
Existing Instance Equivalence.symmetry.
#[export]
Existing Instance Equivalence.transitivity.

(* The instances for the two relations of [Core] sit here, since [Core] sees
 * no class.
 *)

#[export]
Instance Biconditional_equivalence
  : Equivalence Biconditional :=
  {| Equivalence.reflexivity :=
      {| Reflexive.reflexivity := Biconditional.Law.reflexivity |}
   ; Equivalence.symmetry :=
      {| Symmetric.symmetry := @Biconditional.Law.symmetry |}
   ; Equivalence.transitivity :=
      {| Transitive.transitivity := @Biconditional.Law.transitivity |} |}.

#[export]
Instance Identity_equivalence
  : \forall (A : \Universe), Equivalence (@Identity A) :=
  \fun (A : \Universe) .
    ({| Equivalence.reflexivity :=
          {| Reflexive.reflexivity := @Identity.reflexivity A |}
      ; Equivalence.symmetry :=
          {| Symmetric.symmetry := @Identity.symmetry A |}
      ; Equivalence.transitivity :=
          {| Transitive.transitivity := @Identity.transitivity A |} |}).
