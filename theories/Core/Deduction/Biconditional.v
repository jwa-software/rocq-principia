(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.Deduction.Conditional.
From Principia Require Import Core.Notations.
From Principia Require Import Tactic.All.

#[local]
Unset Elimination Schemes.

Module Biconditional. (* Biconditional *)

(* Biconditional.T *)
Inductive T (P : \Prop) (Q : \Prop) : \Prop :=
  | introduction : (P -> Q) -> (Q -> P) -> T P Q.

#[global]
Arguments Biconditional.introduction {P} {Q} forward backward.

#[export]
Abbreviation Biconditional := T.

#[global]
Notation "P <-> Q" := (Biconditional P Q)
  : principia_type_scope.

(* [P <-> Q] spelled by name. *)
#[global]
Notation "P \Biconditional Q" := (Biconditional P Q) (only parsing)
  : principia_type_scope.
#[global]
Notation "( <-> )" := Biconditional (only parsing)
  : principia_type_scope.
#[global]
Notation "( \Biconditional )" := Biconditional (only parsing)
  : principia_type_scope.

(* [f \iff g] : [P \Biconditional Q], from [f : P -> Q] and [g : Q -> P]. *)
#[global]
Notation "f \iff g" := (Biconditional.introduction f g)
  : principia_type_scope.
#[global]
Notation "( \iff )" := Biconditional.introduction (only parsing)
  : principia_type_scope.

Module Law. (* Biconditional.Law *)

(* Biconditional.Law.reflexivity *)
Theorem reflexivity : \forall (P : \Prop), P \Biconditional P.
Proof.
  intro P.
  divide et impera; intro p; ipso p.
Qed.

(* Biconditional.Law.symmetry *)
Theorem symmetry
  : \forall {P : \Prop} {Q : \Prop}, (P \Biconditional Q) -> (Q \Biconditional P).
Proof.
  intros P Q.
  intro h.
  match h with | pq qp end.
  divide et impera; ut supra.
Qed.

(* Biconditional.Law.transitivity *)
Theorem transitivity
  : \forall {P : \Prop} {Q : \Prop} {R : \Prop},
      (P \Biconditional Q) -> (Q \Biconditional R) -> (P \Biconditional R).
Proof.
  intros P Q R.
  intro hpq.
  intro hqr.
  match hpq with | pq qp end.
  match hqr with | qr rq end.
  divide et impera.
  - intro p.
    let proof q := pq p.
    let proof facto := qr q.
    ipso facto.
  - intro r.
    let proof q := rq r.
    let proof facto := qp q.
    ipso facto.
Qed.

Module forward. (* Biconditional.Law.forward *)

(* Biconditional.Law.forward.elimination *)
Theorem elimination
  : \forall {P : \Prop} {Q : \Prop}, (P \Biconditional Q) -> P -> Q.
Proof.
  intros P Q.
  intro e.
  match e with | pq qp end.
  ipso pq.
Qed.

End forward. (* Biconditional.Law.forward *)

Module backward. (* Biconditional.Law.backward *)

(* Biconditional.Law.backward.elimination *)
Theorem elimination
  : \forall {P : \Prop} {Q : \Prop}, (P \Biconditional Q) -> Q -> P.
Proof.
  intros P Q.
  intro e.
  match e with | pq qp end.
  ipso qp.
Qed.

End backward. (* Biconditional.Law.backward *)

(* Biconditional.Law.congruence *)
Theorem congruence
  : \forall {P1 : \Prop} {P2 : \Prop} {Q1 : \Prop} {Q2 : \Prop},
      (P1 \Biconditional P2) -> (Q1 \Biconditional Q2)
        -> ((P1 \Biconditional Q1) \Biconditional (P2 \Biconditional Q2)).
Proof.
  intros P1 P2 Q1 Q2.
  intro a.
  intro b.
  match a with | p12 p21 end.
  match b with | q12 q21 end.
  divide et impera; intro e; match e with | pq qp end; divide et impera.
  +
    intro p2.
    let proof p1 := p21 p2.
    let proof q1 := pq p1.
    let proof facto := q12 q1.
    ipso facto.
  +
    intro q2.
    let proof q1 := q21 q2.
    let proof p1 := qp q1.
    let proof facto := p12 p1.
    ipso facto.
  +
    intro p1.
    let proof p2 := p12 p1.
    let proof q2 := pq p2.
    let proof facto := q21 q2.
    ipso facto.
  +
    intro q1.
    let proof q2 := q12 q1.
    let proof p2 := qp q2.
    let proof facto := p21 p2.
    ipso facto.
Qed.

End Law. (* Biconditional.Law *)

(* [Biconditional.Law.exclusion.sejunction] is stated in
 * [Core.Deduction.Sejunction], the lowest file that knows both connectives, in
 * a second module of this name.
 *)

End Biconditional. (* Biconditional *)

#[export]
Abbreviation Biconditional := Biconditional.T.

(* Makes [<->], declared in [Module Biconditional], usable in every file that
 * imports this one.
 *)
Export (notations) Biconditional.

(* The congruence of [->] belongs to [Conditional], but its statement needs
 * [\Biconditional], so it can be stated only here. A second module of that name
 * carries it, and a file that imports this one reads
 * [Conditional.Law.congruence].
 *)
Module Conditional. (* Conditional *)

Module Law. (* Conditional.Law *)

(* Conditional.Law.congruence *)
Theorem congruence
  : \forall {P1 : \Prop} {P2 : \Prop} {Q1 : \Prop} {Q2 : \Prop},
      (P1 \Biconditional P2) -> (Q1 \Biconditional Q2) -> ((P1 -> Q1) \Biconditional (P2 -> Q2)).
Proof.
  intros P1 P2 Q1 Q2.
  intro a.
  intro b.
  match a with | p12 p21 end.
  match b with | q12 q21 end.
  divide et impera; intro f.
  - intro p2.
    let proof p1 := p21 p2.
    let proof q1 := f p1.
    let proof facto := q12 q1.
    ipso facto.
  - intro p1.
    let proof p2 := p12 p1.
    let proof q2 := f p2.
    let proof facto := q21 q2.
    ipso facto.
Qed.

End Law. (* Conditional.Law *)

End Conditional. (* Conditional *)
