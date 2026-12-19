(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.Deduction.All.
From Principia Require Import Core.Identity.

Example core_deduction_all_delivers
  : forall (A : Prop) (B : Prop) (T : Type) (Q : T -> Prop),
      A /\ B -> B \/ A -> A _\/_ B -> ~ A -> (A <-> B) -> A -/> B
      -> (forsome t, Q t) -> Falsum -> Verum
  := fun (A : Prop) (B : Prop) (T : Type) (Q : T -> Prop)
      (_ : A /\ B) (_ : B \/ A) (_ : A _\/_ B)
      (_ : ~ A) (_ : A <-> B) (_ : A -/> B)
      (_ : forsome t, Q t)
      (_ : Falsum) . \verum.

Example core_deduction_all_delivers_junction_names
  : forall (A : Prop) (B : Prop),
      (A \Conjunction B) = (A /\ B) /\ (A \Sejunction B) = (A _\/_ B)
      /\ (A \Disjunction B) = (A \/ B) /\ (A \Abjunction B) = (A -/> B)
  := fun (A : Prop) (B : Prop) .
    Identity.reflexivity _ \conj Identity.reflexivity _
      \conj Identity.reflexivity _ \conj Identity.reflexivity _.

Example core_deduction_all_delivers_negation_names
  : forall (A : Prop) (B : Prop),
      (\Negation A) = (~ A) /\ (\Negation A /\ B) = (~ A /\ B)
      /\ (\Negation \Negation A) = (~ ~ A)
      /\ (\neg A) = (~ A) /\ (\neg A /\ B) = (~ A /\ B) /\ (\neg \neg A) = (~ ~ A)
  := fun (A : Prop) (B : Prop) .
    Identity.reflexivity _ \conj Identity.reflexivity _ \conj Identity.reflexivity _
      \conj Identity.reflexivity _ \conj Identity.reflexivity _ \conj Identity.reflexivity _.

Example core_deduction_all_delivers_biconditional_name
  : forall (A : Prop) (B : Prop),
      (A \Biconditional B) = (A <-> B)
      /\ (A /\ B \Biconditional \neg A) = (A /\ B <-> ~ A)
  := fun (A : Prop) (B : Prop) .
    Identity.reflexivity _ \conj Identity.reflexivity _.

Fail Example core_deduction_all_refuses_biconditional_of_a_type
  : Type -> Prop
  := fun (A : Type) . A \Biconditional A.

Example core_deduction_all_delivers_biconditional_proof
  : forall (A : Prop) (B : Prop) (f : A -> B) (g : B -> A),
      (f \iff g) = Biconditional.introduction f g
  := fun (A : Prop) (B : Prop) (f : A -> B) (g : B -> A) . Identity.reflexivity _.

Example core_deduction_all_delivers_junction_proofs
  : forall (A : Prop) (B : Prop) (C : Prop) (a : A) (b : B) (c : C) (na : ~ A) (nb : ~ B),
      (a \conj b \conj c) = Conjunction.introduction a (Conjunction.introduction b c)
      /\ (a \disj _ : A \/ B) = Disjunction.introduction_left a
      /\ (_ \disj b : A \/ B) = Disjunction.introduction_right b
      /\ (a \conj b \disj _ : (A /\ B) \/ C)
           = Disjunction.introduction_left (Conjunction.introduction a b)
      /\ (a \sej nb : A _\/_ B) = Sejunction.introduction_left a nb
      /\ (na \sej b : A _\/_ B) = Sejunction.introduction_right na b
      /\ (a \abj nb) = Abjunction.introduction a nb
  := fun (A : Prop) (B : Prop) (C : Prop) (a : A) (b : B) (c : C) (na : ~ A) (nb : ~ B) .
    Identity.reflexivity _ \conj Identity.reflexivity _ \conj Identity.reflexivity _
      \conj Identity.reflexivity _ \conj Identity.reflexivity _ \conj Identity.reflexivity _
      \conj Identity.reflexivity _.

Example core_deduction_all_delivers_falsum_induction
  : forall (P : Falsum -> Prop) (f : Falsum), P f
  := Falsum.induction.

Example core_deduction_all_delivers_connective_sections
  : forall (A : Prop) (B : Prop),
      (((/\) A B = (A /\ B)) /\ ((\Conjunction) A B = (A \Conjunction B)))
      /\ (((\/) A B = (A \/ B)) /\ ((\Disjunction) A B = (A \Disjunction B)))
      /\ (((_\/_) A B = (A _\/_ B)) /\ ((\Sejunction) A B = (A \Sejunction B)))
      /\ (((-/>) A B = (A -/> B)) /\ ((\Abjunction) A B = (A \Abjunction B)))
      /\ (((<->) A B = (A <-> B)) /\ ((\Biconditional) A B = (A \Biconditional B)))
      /\ (((~) A = (~ A)) /\ ((\Negation) A = (\Negation A)) /\ ((\neg) A = (\neg A)))
  := fun (A : Prop) (B : Prop) .
       (Identity.reflexivity _ \conj Identity.reflexivity _)
       \conj (Identity.reflexivity _ \conj Identity.reflexivity _)
       \conj (Identity.reflexivity _ \conj Identity.reflexivity _)
       \conj (Identity.reflexivity _ \conj Identity.reflexivity _)
       \conj (Identity.reflexivity _ \conj Identity.reflexivity _)
       \conj (Identity.reflexivity _ \conj Identity.reflexivity _ \conj Identity.reflexivity _).

Example core_deduction_all_delivers_proof_sections
  : forall (A : Prop) (B : Prop),
      (A -> B -> A /\ B) /\ (A -> ~ B -> A -/> B) /\ ((A -> B) -> (B -> A) -> (A <-> B))
  := fun (A : Prop) (B : Prop) . (\conj) \conj (\abj) \conj (\iff).
