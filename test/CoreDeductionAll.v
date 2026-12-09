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
      (_ : Falsum) . I.

Example core_deduction_all_delivers_junction_names
  : forall (A : Prop) (B : Prop),
      (A \Conjunction B) = (A /\ B) /\ (A \Sejunction B) = (A _\/_ B)
      /\ (A \Disjunction B) = (A \/ B) /\ (A \Abjunction B) = (A -/> B)
  := fun (A : Prop) (B : Prop) .
    Identity.reflexivity _ \conj Identity.reflexivity _
      \conj Identity.reflexivity _ \conj Identity.reflexivity _.

Example core_deduction_all_delivers_negation_names
  : forall (A : Prop) (B : Prop),
      (\not A) = (~ A) /\ (\Negation A) = (~ A)
      /\ (\not A /\ B) = (~ A /\ B) /\ (\not \not A) = (~ ~ A)
  := fun (A : Prop) (B : Prop) .
    Identity.reflexivity _ \conj Identity.reflexivity _
      \conj Identity.reflexivity _ \conj Identity.reflexivity _.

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
