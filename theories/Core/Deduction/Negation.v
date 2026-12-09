(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.Deduction.Biconditional.
From Principia Require Import Core.Deduction.Conditional.
From Principia Require Import Core.Deduction.Conjunction.
From Principia Require Import Core.Deduction.Disjunction.
From Principia Require Import Core.Deduction.Exists.
From Principia Require Import Core.Deduction.Falsum.
From Principia Require Import Core.Notations.
From Principia Require Import Tactic.All.

(* Negation: a proof of [A] leads to [Falsum]. *)
(* Negation *)
(* [Prop -> Prop] *)
Definition Negation := fun (A : Prop) . A -> Falsum.

Notation "~ A" := (Negation A)
  : principia_type_scope.

(* [~ A] spelled as a word. *)
Notation "\not A" := (Negation A) (only parsing)
  : principia_type_scope.

(* [~ A] spelled by name. *)
Notation "\Negation A" := (Negation A) (only parsing)
  : principia_type_scope.

Module Negation. (* Negation *)

Module Law. (* Negation.Law *)

Module De. (* Negation.Law.De *)

Module Morgan. (* Negation.Law.De.Morgan *)

(* De Morgan: the negation of a disjunction is the conjunction of the
 * negations, in both directions.
 *)
(* Negation.Law.De.Morgan.disjunction *)
Theorem disjunction
  : forall (A : Prop) (B : Prop), ~ (A \/ B) <-> ~ A /\ ~ B.
Proof.
  intros A B.
  simpl (~ _) in |- *.
  divide et impera.
  - intro h.
    divide et impera.
    + intro a.
      ipso (h (a \disj _)).
    + intro b.
      ipso (h (_ \disj b)).
  - intro h.
    match h with | not_a not_b end.
    intro ab.
    match ab with | a | b end.
    + ipso (not_a a).
    + ipso (not_b b).
Qed.

(* De Morgan for a conjunction holds in this direction only: from
 * [~ (A /\ B)] alone there is no telling which of [A] and [B] fails, so the
 * converse is not constructive.
 *)
(* Negation.Law.De.Morgan.conjunction *)
Theorem conjunction
  : forall {A : Prop} {B : Prop}, ~ A \/ ~ B -> ~ (A /\ B).
Proof.
  intros A B.
  simpl (~ _) in |- *.
  intro h.
  intro ab.
  match ab with | a b end.
  match h with | not_a | not_b end.
  - ipso (not_a a).
  - ipso (not_b b).
Qed.

(* De Morgan for [forsome], the disjunction over every [x]: no [x] satisfies
 * [P] exactly when each [x] fails it, in both directions.
 *)
(* Negation.Law.De.Morgan.existential *)
Theorem existential
  : forall (A : Type) (P : A -> Prop), ~ (forsome (x : A), P x) <-> forall (x : A), ~ P x.
Proof.
  intros A P.
  simpl (~ _) in |- *.
  divide et impera.
  - intro h.
    intro x.
    intro p.
    ipso (h (Exists.introduction x p)).
  - intro h.
    intro e.
    match e with | x p end.
    ipso (h x p).
Qed.

End Morgan. (* Negation.Law.De.Morgan *)

End De. (* Negation.Law.De *)

(* [left] and [right] say which side of the connective the second premise
 * speaks of, the first premise being the whole connective either way.
 *)
Module elimination. (* Negation.Law.elimination *)

Module left. (* Negation.Law.elimination.left *)

(* Negation.Law.elimination.left.disjunction *)
Theorem disjunction
  : forall {A : Prop} {B : Prop}, A \/ B -> ~ A -> B.
Proof.
  intro A.
  intro B.
  intro h.

  (* [|- (A -> Falsum) -> B] *)
  simpl (~ _) in |- *.

  (* The context gains [not_a : A -> Falsum]: [|- B] *)
  intro not_a.

  match h with | a | b end.
  - let proof f := not_a a.
    ex f quodlibet.
  - ipso b.
Qed.

End left. (* Negation.Law.elimination.left *)

Module right. (* Negation.Law.elimination.right *)

(* Negation.Law.elimination.right.disjunction *)
Theorem disjunction
  : forall {A : Prop} {B : Prop}, A \/ B -> ~ B -> A.
Proof.
  intro A.
  intro B.
  intro h.

  (* [|- (B -> Falsum) -> A] *)
  simpl (~ _) in |- *.

  intro not_b.

  match h with | a | b end.
  - ipso a.
  - let proof f := not_b b.
    ex f quodlibet.
Qed.

End right. (* Negation.Law.elimination.right *)

End elimination. (* Negation.Law.elimination *)

Module exclusion. (* Negation.Law.exclusion *)

Module left. (* Negation.Law.exclusion.left *)

(* Negation.Law.exclusion.left.conjunction *)
Theorem conjunction
  : forall {A : Prop} {B : Prop}, ~ (A /\ B) -> A -> ~ B.
Proof.
  intro A.
  intro B.

  (* [|- (A /\ B -> Falsum) -> A -> B -> Falsum] *)
  simpl (~ _) in |- *.

  intro h.
  intro a.
  intro b.

  ipso (h (a \conj b)).
Qed.

End left. (* Negation.Law.exclusion.left *)

Module right. (* Negation.Law.exclusion.right *)

(* Negation.Law.exclusion.right.conjunction *)
Theorem conjunction
  : forall {A : Prop} {B : Prop}, ~ (A /\ B) -> B -> ~ A.
Proof.
  intro A.
  intro B.

  (* [|- (A /\ B -> Falsum) -> B -> A -> Falsum] *)
  simpl (~ _) in |- *.

  intro h.
  intro b.
  intro a.

  ipso (h (a \conj b)).
Qed.

End right. (* Negation.Law.exclusion.right *)

End exclusion. (* Negation.Law.exclusion *)

Module double. (* Negation.Law.double *)

(* Negation.Law.double.introduction *)
Theorem introduction : forall {A : Prop}, A -> ~ ~ A.
Proof.
  intro A.
  intro a.
  simpl (~ _) in |- *.
  intro not_a.
  ipso (not_a a).
Qed.

End double. (* Negation.Law.double *)

Module triple. (* Negation.Law.triple *)

(* Negation.Law.triple.reduction *)
Theorem reduction : forall {A : Prop}, ~ ~ ~ A -> ~ A.
Proof.
  intro A.
  simpl (~ _) in |- *.
  intro not_not_not_a.
  intro a.
  (* not_a                         : A -> Falsum          (= ~ A)
   * a                             : A
   * not_a a                       : Falsum               (body)
   * fun (not_a : ~ A) . not_a a   : (A -> Falsum) -> Falsum
   *                               = ~ (A -> Falsum)
   *                               = ~ (~ A)
   *                               = ~ ~ A
   *
   * [let proof] keeps the type alone, [not_not_a : ~ ~ A].
   * [let] works here too, but keeps the body as well, [not_not_a := fun (not_a : ~ A) . not_a a : ~ ~ A].
   *)
  let proof not_not_a
    : ~ ~ A
    := fun (not_a : ~ A) . not_a a.
  ipso (not_not_not_a not_not_a).
Qed.

End triple. (* Negation.Law.triple *)

(* Negation.Law.contraposition *)
Theorem contraposition
  : forall {A : Prop} {B : Prop}, (A -> B) -> ~ B -> ~ A.
Proof.
  intros A B.

  (* [|- (A -> B) -> (B -> Falsum) -> (A -> Falsum)] *)
  simpl (~ _) in |- *.

  (* The context gains [ab : A -> B]: [|- (B -> Falsum) -> A -> Falsum] *)
  intro ab.
  (* The context gains [not_b : B -> Falsum]: [|- A -> Falsum] *)
  intro not_b.
  (* The context gains [a : A]: [|- Falsum] *)
  intro a.

  (* The context gains [b : B] *)
  let proof b := ab a.
  (* The context gains [facto : Falsum] *)
  let proof facto := not_b b.

  ipso facto.
Qed.

(* Negation.Law.congruence *)
Theorem congruence
  : forall {A1 : Prop} {A2 : Prop}, (A1 <-> A2) -> (~ A1 <-> ~ A2).
Proof.
  intros A1 A2.
  intro ea.

  (* [a12 : A1 -> A2]
   * [a21 : A2 -> A1].
   *)
  match ea with | a12 a21 end.

  (* [|- (A1 -> Falsum) <-> (A2 -> Falsum)] *)
  simpl (~ _) in |- *.

  (* [Biconditional] has one ctor with two fields,
   * so the goal splits into two goals:
   * [|- (A1 -> Falsum) -> (A2 -> Falsum)]
   * [|- (A2 -> Falsum) -> (A1 -> Falsum)].
   *)
  divide et impera.

  - intro not_a1.
    intro a2.

    (* The context gains [a1 : A1] *)
    let proof a1 := a21 a2.
    (* The context gains [facto : Falsum] *)
    let proof facto := not_a1 a1.

    ipso facto.

  - intro not_a2.
    intro a1.

    (* The context gains [a2 : A2] *)
    let proof a2 := a12 a1.
    (* The context gains [facto : Falsum] *)
    let proof facto := not_a2 a2.

    ipso facto.
Qed.

End Law. (* Negation.Law *)

End Negation. (* Negation *)
