(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Axioms.All.
From Principia Require Import Core.All.
From Principia Require Import Relation.Lattice.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Or.
From principia_test Require Import Refusal.

Example axioms_all_delivers_excluded_middle
  : forall (P : Prop), P \/ ~ P
  := Classical.excluded.middle.

Example axioms_all_delivers_negation_double_elimination
  : forall (A : Prop), ~ ~ A -> A
  := @Classical.Law.negation.double.elimination.

Example axioms_all_delivers_peirce
  : forall (A : Prop) (B : Prop), ((A -> B) -> A) -> A
  := @Classical.Law.Peirce.

Example axioms_all_delivers_de_morgan_conjunction
  : forall (A : Prop) (B : Prop), ~ (A /\ B) -> ~ A \/ ~ B
  := @Classical.Law.De.Morgan.conjunction.

Example axioms_all_delivers_de_morgan_universal
  : forall (A : Type) (P : A -> Prop), ~ (forall (x : A), P x) -> forsome (x : A), ~ P x
  := Classical.Law.De.Morgan.universal.

Example axioms_all_delivers_contraposition_converse
  : forall (A : Prop) (B : Prop), (~ B -> ~ A) -> A -> B
  := @Classical.Law.contraposition.converse.

Example axioms_all_delivers_conditional_disjunction
  : forall (A : Prop) (B : Prop), (A -> B) <-> ~ A \/ B
  := @Classical.Law.conditional.disjunction.

Example axioms_all_delivers_completeness_bool
  : Lattice.Complete Bool.Proposition.PrecedesOrEqualTo (\and) (\or)
  := Classical.Law.completeness.bool.

Example axioms_all_delivers_completeness_bool_infimum
  : forall (S : Bool -> Prop), forsome (m : Bool), Lattice.Proposition.Infimum S m
  := Lattice.Complete.infimum (T := Classical.Law.completeness.bool).

Example axioms_all_delivers_completeness_nat0_divisibility
  : Lattice.Complete Nat0.Proposition.Divides Nat0.gcd Nat0.lcm
  := Classical.Law.completeness.nat0.divisibility.

Example axioms_all_delivers_completeness_nat0_divisibility_knaster_tarski
  : forall (f : Nat0 -> Nat0),
      Lattice.Proposition.Monotone (L := Nat0.Law.lattice.divisibility) f
      -> forsome (x : Nat0),
          Lattice.Proposition.Fixed (L := Nat0.Law.lattice.divisibility) f x
          /\ (forall (y : Nat0),
                Lattice.Proposition.Fixed (L := Nat0.Law.lattice.divisibility) f y -> Nat0.Proposition.Divides x y)
  :=
    Lattice.Complete.Law.Knaster.Tarski.minimum (C := Classical.Law.completeness.nat0.divisibility).

Example axioms_all_delivers_dne
  : forall (A : Prop), ~ ~ A -> A.
Proof.
  intros A nna.
  ipso (dne &nna).
Qed.

Example axioms_all_delivers_dne_turnstile
  : forall (A : Prop), ~ ~ A -> A.
Proof.
  intros A nna.
  dne &nna |- facto.
  ipso facto.
Qed.

Example axioms_all_delivers_dne_in_hypothesis
  : forall (A : Prop), ~ ~ A -> A.
Proof.
  intros A nna.
  dne in &nna.
  ipso &nna.
Qed.

Example axioms_all_delivers_dne_in_goal
  : forall (A : Prop), ~ ~ A -> A.
Proof.
  intros A nna.
  dne in |- *.
  ipso &nna.
Qed.

Example axioms_all_delivers_dne_in_refusing_a_single_negation
  : forall (A : Prop), ~ A -> ~ A.
Proof.
  intros A na.
  refuses "dne: expects ~ ~ A" dne in &na.
  ipso &na.
Qed.
