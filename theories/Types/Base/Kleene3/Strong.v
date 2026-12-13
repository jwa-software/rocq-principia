(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Absorptive.
From Principia Require Import Algebra.Commutative.
From Principia Require Import Algebra.Idempotent.
From Principia Require Import Algebra.Monoid.
From Principia Require Import Algebra.Semi.Group.
From Principia Require Import Core.All.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Kleene3.
From Principia Require Import Types.Base.Kleene3.Logic.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Implies.
From Principia Require Import Types.Typeclass.Not.
From Principia Require Import Types.Typeclass.Or.
From Principia Require Import Types.Typeclass.Ordered.

Module Kleene3. (* Kleene3 *)

#[local]
Open Scope principia_kleene3_scope.
#[local]
Open Scope principia_list_scope.

(* Kleene's strong logic: a known argument decides, so [and] takes the lesser
 * of its arguments in the truth order and [or] the greater.
 *)
Module Strong <: Kleene3.Logic. (* Kleene3.Strong *)

(* Kleene3.Strong.and *)
(* [Kleene3 -> Kleene3 -> Kleene3] *)
Definition and := \fun (v1 : Kleene3) (v2 : Kleene3) .
  match v1 with
  | Kleene3.true    => v2
  | Kleene3.unknown =>
      match v2 with
      | Kleene3.true    => Kleene3.unknown
      | Kleene3.unknown => Kleene3.unknown
      | Kleene3.false   => Kleene3.false
      end
  | Kleene3.false   => Kleene3.false
  end.

#[export]
Instance Kleene3_and
  : And Kleene3 Kleene3 Kleene3 :=
  {| And.and := and |}.

(* Kleene3.Strong.or *)
(* [Kleene3 -> Kleene3 -> Kleene3] *)
Definition or := \fun (v1 : Kleene3) (v2 : Kleene3) .
  match v1 with
  | Kleene3.true    => Kleene3.true
  | Kleene3.unknown =>
      match v2 with
      | Kleene3.true    => Kleene3.true
      | Kleene3.unknown => Kleene3.unknown
      | Kleene3.false   => Kleene3.unknown
      end
  | Kleene3.false   => v2
  end.

#[export]
Instance Kleene3_or
  : Or Kleene3 Kleene3 Kleene3 :=
  {| Or.or := or |}.

(* The orders once more, so that one scope writes a whole formula. *)
#[global]
Notation "v1 < v2" := (Kleene3.TruthPrecedes v1 v2) (only parsing)
  : principia_kleene3_strong_scope.
#[global]
Notation "v1 <= v2" := (Kleene3.TruthPrecedesOrEqualTo v1 v2) (only parsing)
  : principia_kleene3_strong_scope.
#[global]
Notation "v1 > v2" := (Kleene3.TruthPrecedes v2 v1) (only parsing)
  : principia_kleene3_strong_scope.
#[global]
Notation "v1 >= v2" := (Kleene3.TruthPrecedesOrEqualTo v2 v1) (only parsing)
  : principia_kleene3_strong_scope.
#[global]
Notation "v1 [= v2" := (Kleene3.InformationPrecedesOrEqualTo v1 v2) (only parsing)
  : principia_kleene3_strong_scope.

#[local]
Open Scope principia_kleene3_strong_scope.

(* Kleene's implication, [(\not v1) \or v2]: [unknown \implies unknown] is
 * [unknown], not [true], since neither side is known.
 *)
(* Kleene3.Strong.implies *)
(* [Kleene3 -> Kleene3 -> Kleene3] *)
Definition implies := \fun (v1 : Kleene3) (v2 : Kleene3) . (\not v1) \or v2.

#[export]
Instance Kleene3_implies
  : Implies Kleene3 Kleene3 Kleene3 :=
  {| Implies.implies := implies |}.

(* The [\and] of the values of a list, [true] for the empty list. *)
(* Kleene3.Strong.all *)
(* [\List[Kleene3] -> Kleene3] *)
Definition all := \fun (l : \List[Kleene3]) .
  List.fold.map (\and) Kleene3.true (\fun (v : Kleene3) . v) l.

(* The [\or] of the values of a list, [false] for the empty list. *)
(* Kleene3.Strong.any *)
(* [\List[Kleene3] -> Kleene3] *)
Definition any := \fun (l : \List[Kleene3]) .
  List.fold.map (\or) Kleene3.false (\fun (v : Kleene3) . v) l.

Module Law. (* Kleene3.Strong.Law *)

Module not. (* Kleene3.Strong.Law.not *)

Module De. (* Kleene3.Strong.Law.not.De *)

Module Morgan. (* Kleene3.Strong.Law.not.De.Morgan *)

(* Kleene3.Strong.Law.not.De.Morgan.and *)
Theorem and
  : \forall (v1 : Kleene3) (v2 : Kleene3), \not (v1 \and v2) = (\not v1) \or (\not v2).
Proof.
  intros v1 v2.
  match v1 with | true | unknown | false end;
    match v2 with | true | unknown | false end;
    quod idem est.
Qed.

(* Kleene3.Strong.Law.not.De.Morgan.or *)
Theorem or
  : \forall (v1 : Kleene3) (v2 : Kleene3), \not (v1 \or v2) = (\not v1) \and (\not v2).
Proof.
  intros v1 v2.
  match v1 with | true | unknown | false end;
    match v2 with | true | unknown | false end;
    quod idem est.
Qed.

End Morgan. (* Kleene3.Strong.Law.not.De.Morgan *)

End De. (* Kleene3.Strong.Law.not.De *)

(* [v1 \and (\not v1)] can only be either [false] or [unknown], and [v2 \or (\not v2)]
 * can only be either [true] or [unknown]; therefore the first is never
 * above the second in the truth order.
 *)
(* Kleene3.Strong.Law.not.normality *)
Theorem normality
  : \forall (v1 : Kleene3) (v2 : Kleene3), (v1 \and (\not v1)) <= (v2 \or (\not v2)).
Proof.
  intros v1 v2.
  match &v1 with | true | unknown | false end;
    match &v2 with | true | unknown | false end;
    unfold (_ <= _) in |- *;
    unfold (\not _), (_ \or _), (_ \and _) in |- *;
    try [ipso (_ \disj \verum) | ipso ((refl Kleene3.unknown) \disj _)].
Qed.

End not. (* Kleene3.Strong.Law.not *)

Module and. (* Kleene3.Strong.Law.and *)

(* Kleene3.Strong.Law.and.associativity *)
Theorem associativity
  : \forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      (v1 \and v2) \and v3 = v1 \and (v2 \and v3).
Proof.
  intros v1 v2 v3.
  match v1 with | true | unknown | false end;
    match v2 with | true | unknown | false end;
    match v3 with | true | unknown | false end; quod idem est.
Qed.

(* Kleene3.Strong.Law.and.commutativity *)
Theorem commutativity
  : \forall (v1 : Kleene3) (v2 : Kleene3), v1 \and v2 = v2 \and v1.
Proof.
  intros v1 v2.
  match v1 with | true | unknown | false end;
    match v2 with | true | unknown | false end;
    quod idem est.
Qed.

(* Kleene3.Strong.Law.and.identity *)
Theorem identity
  : \forall (v : Kleene3), (Kleene3.true \and v = v) \Conjunction (v \and Kleene3.true = v).
Proof.
  intros v.
  divide et impera.
  - quod idem est.
  - leibniz (and.commutativity v Kleene3.true) in |- *.
    quod idem est.
Qed.

(* Kleene3.Strong.Law.and.idempotence *)
Theorem idempotence : \forall (v : Kleene3), v \and v = v.
Proof.
  intros v.
  match v with | true | unknown | false end; quod idem est.
Qed.

(* Kleene3.Strong.Law.and.absorption *)
Theorem absorption
  : \forall (v1 : Kleene3) (v2 : Kleene3), v1 \and (v1 \or v2) = v1.
Proof.
  intros v1 v2.
  match v1 with | true | unknown | false end;
    match v2 with | true | unknown | false end;
    quod idem est.
Qed.

Module left. (* Kleene3.Strong.Law.and.left *)

Module distributivity. (* Kleene3.Strong.Law.and.left.distributivity *)

Module over. (* Kleene3.Strong.Law.and.left.distributivity.over *)

(* Kleene3.Strong.Law.and.left.distributivity.over.or *)
Theorem or
  : \forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      v1 \and (v2 \or v3) = (v1 \and v2) \or (v1 \and v3).
Proof.
  intros v1 v2 v3.
  match v1 with | true | unknown | false end;
    match v2 with | true | unknown | false end;
    match v3 with | true | unknown | false end; quod idem est.
Qed.

End over. (* Kleene3.Strong.Law.and.left.distributivity.over *)

End distributivity. (* Kleene3.Strong.Law.and.left.distributivity *)

End left. (* Kleene3.Strong.Law.and.left *)

Module right. (* Kleene3.Strong.Law.and.right *)

Module distributivity. (* Kleene3.Strong.Law.and.right.distributivity *)

Module over. (* Kleene3.Strong.Law.and.right.distributivity.over *)

(* Kleene3.Strong.Law.and.right.distributivity.over.or *)
Theorem or
  : \forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      (v2 \or v3) \and v1 = (v2 \and v1) \or (v3 \and v1).
Proof.
  intros v1 v2 v3.
  match v1 with | true | unknown | false end;
    match v2 with | true | unknown | false end;
    match v3 with | true | unknown | false end; quod idem est.
Qed.

End over. (* Kleene3.Strong.Law.and.right.distributivity.over *)

End distributivity. (* Kleene3.Strong.Law.and.right.distributivity *)

End right. (* Kleene3.Strong.Law.and.right *)

Module distributivity. (* Kleene3.Strong.Law.and.distributivity *)

Module over. (* Kleene3.Strong.Law.and.distributivity.over *)

(* Kleene3.Strong.Law.and.distributivity.over.or *)
Theorem or
  : \forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      (v1 \and (v2 \or v3) = (v1 \and v2) \or (v1 \and v3))
    \Conjunction ((v2 \or v3) \and v1 = (v2 \and v1) \or (v3 \and v1)).
Proof.
  intros v1 v2 v3.
  divide et impera.
  - ipso (and.left.distributivity.over.or  v1 v2 v3).
  - ipso (and.right.distributivity.over.or v1 v2 v3).
Qed.

End over. (* Kleene3.Strong.Law.and.distributivity.over *)

End distributivity. (* Kleene3.Strong.Law.and.distributivity *)

(* Kleene3.Strong.Law.and.minimum *)
Theorem minimum
  : \forall (v1 : Kleene3) (v2 : Kleene3), v1 \and v2 = \min v1 v2.
Proof.
  intros v1 v2.
  match &v1 with | true | unknown | false end;
    match &v2 with | true | unknown | false end;
    quod idem est.
Qed.

Module truth. (* Kleene3.Strong.Law.and.truth *)

(* [true \and v2] and [false \and v2] reduce by themselves, so only [unknown]
 * is split on [v2].
 *)
(* Kleene3.Strong.Law.and.truth.specification *)
Theorem specification
  : \forall (v1 : Kleene3) (v2 : Kleene3),
      v1 \and v2 = Kleene3.true \Biconditional v1 = Kleene3.true \Conjunction v2 = Kleene3.true.
Proof.
  intros v1 v2.
  match v1 with | true | unknown | false end.
  - unfold (_ \and _) in |- *.
    divide et impera.
    + intro e.
      ipso ((refl Kleene3.true) \conj &e).
    + intro h.
      match &h : Conjunction with | introduction _ e end.
      ipso &e.
  - match v2 with | true | unknown | false end; unfold (_ \and _) in |- *; divide et impera.
    + quod est absurdum.
    + intro h.
      match h : Conjunction with | introduction e _ end.
      ex e quodlibet.
    + quod est absurdum.
    + intro h.
      match h : Conjunction with | introduction e _ end.
      ex e quodlibet.
    + quod est absurdum.
    + intro h.
      match h : Conjunction with | introduction e _ end.
      ex e quodlibet.
  - unfold (_ \and _) in |- *.
    divide et impera.
    + quod est absurdum.
    + intro h.
      match h : Conjunction with | introduction e _ end.
      ex e quodlibet.
Qed.

End truth. (* Kleene3.Strong.Law.and.truth *)

Module falsity. (* Kleene3.Strong.Law.and.falsity *)

(* Kleene3.Strong.Law.and.falsity.specification *)
Theorem specification
  : \forall (v1 : Kleene3) (v2 : Kleene3),
      v1 \and v2 = Kleene3.false \Biconditional v1 = Kleene3.false \Disjunction v2 = Kleene3.false.
Proof.
  intros v1 v2.
  match &v1 with | true | unknown | false end.
  - unfold (_ \and _) in |- *.
    divide et impera.
    + intro e.
      disj _, &e.
    + intro h.
      match &h : Disjunction with | introduction_left e | introduction_right e end.
      * ex &e quodlibet.
      * ipso &e.
  - match &v2 with | true | unknown | false end; unfold (_ \and _) in |- *; divide et impera.
    + quod est absurdum.
    + intro h.
      match &h : Disjunction with | introduction_left e | introduction_right e end;
        ex &e quodlibet.
    + quod est absurdum.
    + intro h.
      match &h : Disjunction with | introduction_left e | introduction_right e end;
        ex &e quodlibet.
    + intro e.
      ipso (_ \disj (refl Kleene3.false)).
    + intro h.
      quod idem est.
  - unfold (_ \and _) in |- *.
    divide et impera.
    + intro e.
      ipso ((refl Kleene3.false) \disj _).
    + intro h.
      quod idem est.
Qed.

End falsity. (* Kleene3.Strong.Law.and.falsity *)

End and. (* Kleene3.Strong.Law.and *)

Module or. (* Kleene3.Strong.Law.or *)

(* Kleene3.Strong.Law.or.associativity *)
Theorem associativity
  : \forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      (v1 \or v2) \or v3 = v1 \or (v2 \or v3).
Proof.
  intros v1 v2 v3.
  match v1 with | true | unknown | false end;
    match v2 with | true | unknown | false end;
    match v3 with | true | unknown | false end; quod idem est.
Qed.

(* Kleene3.Strong.Law.or.commutativity *)
Theorem commutativity
  : \forall (v1 : Kleene3) (v2 : Kleene3), v1 \or v2 = v2 \or v1.
Proof.
  intros v1 v2.
  match v1 with | true | unknown | false end;
    match v2 with | true | unknown | false end;
    quod idem est.
Qed.

(* Kleene3.Strong.Law.or.identity *)
Theorem identity
  : \forall (v : Kleene3), (Kleene3.false \or v = v) \Conjunction (v \or Kleene3.false = v).
Proof.
  intros v.
  divide et impera.
  - quod idem est.
  - leibniz (or.commutativity v Kleene3.false) in |- *.
    quod idem est.
Qed.

(* Kleene3.Strong.Law.or.idempotence *)
Theorem idempotence : \forall (v : Kleene3), v \or v = v.
Proof.
  intros v.
  match v with | true | unknown | false end; quod idem est.
Qed.

(* Kleene3.Strong.Law.or.absorption *)
Theorem absorption
  : \forall (v1 : Kleene3) (v2 : Kleene3), v1 \or (v1 \and v2) = v1.
Proof.
  intros v1 v2.
  match v1 with | true | unknown | false end;
    match v2 with | true | unknown | false end;
    quod idem est.
Qed.

Module left. (* Kleene3.Strong.Law.or.left *)

Module distributivity. (* Kleene3.Strong.Law.or.left.distributivity *)

Module over. (* Kleene3.Strong.Law.or.left.distributivity.over *)

(* Kleene3.Strong.Law.or.left.distributivity.over.and *)
Theorem and
  : \forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      v1 \or (v2 \and v3) = (v1 \or v2) \and (v1 \or v3).
Proof.
  intros v1 v2 v3.
  match v1 with | true | unknown | false end;
    match v2 with | true | unknown | false end;
    match v3 with | true | unknown | false end; quod idem est.
Qed.

End over. (* Kleene3.Strong.Law.or.left.distributivity.over *)

End distributivity. (* Kleene3.Strong.Law.or.left.distributivity *)

End left. (* Kleene3.Strong.Law.or.left *)

Module right. (* Kleene3.Strong.Law.or.right *)

Module distributivity. (* Kleene3.Strong.Law.or.right.distributivity *)

Module over. (* Kleene3.Strong.Law.or.right.distributivity.over *)

(* Kleene3.Strong.Law.or.right.distributivity.over.and *)
Theorem and
  : \forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      (v2 \and v3) \or v1 = (v2 \or v1) \and (v3 \or v1).
Proof.
  intros v1 v2 v3.
  match v1 with | true | unknown | false end;
    match v2 with | true | unknown | false end;
    match v3 with | true | unknown | false end; quod idem est.
Qed.

End over. (* Kleene3.Strong.Law.or.right.distributivity.over *)

End distributivity. (* Kleene3.Strong.Law.or.right.distributivity *)

End right. (* Kleene3.Strong.Law.or.right *)

Module distributivity. (* Kleene3.Strong.Law.or.distributivity *)

Module over. (* Kleene3.Strong.Law.or.distributivity.over *)

(* Kleene3.Strong.Law.or.distributivity.over.and *)
Theorem and
  : \forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      (v1 \or (v2 \and v3) = (v1 \or v2) \and (v1 \or v3))
    \Conjunction ((v2 \and v3) \or v1 = (v2 \or v1) \and (v3 \or v1)).
Proof.
  intros v1 v2 v3.
  divide et impera.
  - ipso (or.left.distributivity.over.and  v1 v2 v3).
  - ipso (or.right.distributivity.over.and v1 v2 v3).
Qed.

End over. (* Kleene3.Strong.Law.or.distributivity.over *)

End distributivity. (* Kleene3.Strong.Law.or.distributivity *)

(* Kleene3.Strong.Law.or.maximum *)
Theorem maximum
  : \forall (v1 : Kleene3) (v2 : Kleene3), v1 \or v2 = \max v1 v2.
Proof.
  intros v1 v2.
  match &v1 with | true | unknown | false end;
    match &v2 with | true | unknown | false end;
    quod idem est.
Qed.

Module truth. (* Kleene3.Strong.Law.or.truth *)

(* [true \or v2] and [false \or v2] reduce by themselves, so only [unknown]
 * is split on [v2].
 *)
(* Kleene3.Strong.Law.or.truth.specification *)
Theorem specification
  : \forall (v1 : Kleene3) (v2 : Kleene3),
      v1 \or v2 = Kleene3.true \Biconditional v1 = Kleene3.true \Disjunction v2 = Kleene3.true.
Proof.
  intros v1 v2.
  match &v1 with | true | unknown | false end.
  - unfold (_ \or _) in |- *.
    divide et impera.
    + intro e.
      ipso ((refl Kleene3.true) \disj _).
    + intro h.
      quod idem est.
  - match &v2 with | true | unknown | false end; unfold (_ \or _) in |- *; divide et impera.
    + intro e.
      ipso (_ \disj (refl Kleene3.true)).
    + intro h.
      quod idem est.
    + quod est absurdum.
    + intro h.
      match &h : Disjunction with | introduction_left e | introduction_right e end;
        ex &e quodlibet.
    + quod est absurdum.
    + intro h.
      match &h : Disjunction with | introduction_left e | introduction_right e end;
        ex &e quodlibet.
  - unfold (_ \or _) in |- *.
    divide et impera.
    + intro e.
      disj _, &e.
    + intro h.
      match &h : Disjunction with | introduction_left e | introduction_right e end.
      * ex &e quodlibet.
      * ipso &e.
Qed.

End truth. (* Kleene3.Strong.Law.or.truth *)

Module falsity. (* Kleene3.Strong.Law.or.falsity *)

(* Kleene3.Strong.Law.or.falsity.specification *)
Theorem specification
  : \forall (v1 : Kleene3) (v2 : Kleene3),
      v1 \or v2 = Kleene3.false \Biconditional v1 = Kleene3.false \Conjunction v2 = Kleene3.false.
Proof.
  intros v1 v2.
  match &v1 with | true | unknown | false end.
  - unfold (_ \or _) in |- *.
    divide et impera.
    + quod est absurdum.
    + intro h.
      match &h : Conjunction with | introduction e _ end.
      ex &e quodlibet.
  - match &v2 with | true | unknown | false end; unfold (_ \or _) in |- *; divide et impera.
    + quod est absurdum.
    + intro h.
      match &h : Conjunction with | introduction e _ end.
      ex &e quodlibet.
    + quod est absurdum.
    + intro h.
      match &h : Conjunction with | introduction e _ end.
      ex &e quodlibet.
    + quod est absurdum.
    + intro h.
      match &h : Conjunction with | introduction e _ end.
      ex &e quodlibet.
  - unfold (_ \or _) in |- *.
    divide et impera.
    + intro e.
      ipso ((refl Kleene3.false) \conj &e).
    + intro h.
      match &h : Conjunction with | introduction _ e end.
      ipso &e.
Qed.

End falsity. (* Kleene3.Strong.Law.or.falsity *)

End or. (* Kleene3.Strong.Law.or *)

(* Each of [\and] and [\or] absorbs the other. *)
(* Kleene3.Strong.Law.absorptivity *)
Theorem absorptivity
  : \forall (v1 : Kleene3) (v2 : Kleene3), v1 \and (v1 \or v2) = v1
    \Conjunction v1 \or (v1 \and v2) = v1.
Proof.
  intros v1 v2.
  divide et impera.
  - ipso (and.absorption v1 v2).
  - ipso (or.absorption v1 v2).
Qed.

Module implication. (* Kleene3.Strong.Law.implication *)

(* Kleene3.Strong.Law.implication.contraposition *)
Theorem contraposition
  : \forall (v1 : Kleene3) (v2 : Kleene3), v1 \implies v2 = (\not v2) \implies (\not v1).
Proof.
  intros v1 v2.
  match v1 with | true | unknown | false end;
    match v2 with | true | unknown | false end;
    quod idem est.
Qed.

End implication. (* Kleene3.Strong.Law.implication *)

Module conversion. (* Kleene3.Strong.Law.conversion *)

(* Kleene3.Strong.Law.conversion.and *)
Theorem and
  : \forall (b1 : \Bool) (b2 : \Bool),
      Kleene3.convert.from.bool (b1 \and b2)
      = Kleene3.convert.from.bool b1 \and Kleene3.convert.from.bool b2.
Proof.
  intros b1 b2.
  match b1 with | true | false end; match b2 with | true | false end; quod idem est.
Qed.

(* Kleene3.Strong.Law.conversion.or *)
Theorem or
  : \forall (b1 : \Bool) (b2 : \Bool),
      Kleene3.convert.from.bool (b1 \or b2)
      = Kleene3.convert.from.bool b1 \or Kleene3.convert.from.bool b2.
Proof.
  intros b1 b2.
  match b1 with | true | false end; match b2 with | true | false end; quod idem est.
Qed.

(* Kleene3.Strong.Law.conversion.implication *)
Theorem implication
  : \forall (b1 : \Bool) (b2 : \Bool),
      Kleene3.convert.from.bool ((\not b1) \or b2)
      = (Kleene3.convert.from.bool b1) \implies (Kleene3.convert.from.bool b2).
Proof.
  intros b1 b2.
  match b1 with | true | false end; match b2 with | true | false end; quod idem est.
Qed.

End conversion. (* Kleene3.Strong.Law.conversion *)

Module testing. (* Kleene3.Strong.Law.testing *)

Module truth. (* Kleene3.Strong.Law.testing.truth *)

(* Kleene3.Strong.Law.testing.truth.and *)
Theorem and
  : \forall (v1 : Kleene3) (v2 : Kleene3),
      Kleene3.test.true (v1 \and v2) = (Kleene3.test.true v1) \and (Kleene3.test.true v2).
Proof.
  intros v1 v2.
  match &v1 with | true | unknown | false end;
    match &v2 with | true | unknown | false end;
    quod idem est.
Qed.

(* Kleene3.Strong.Law.testing.truth.or *)
Theorem or
  : \forall (v1 : Kleene3) (v2 : Kleene3),
      Kleene3.test.true (v1 \or v2) = (Kleene3.test.true v1) \or (Kleene3.test.true v2).
Proof.
  intros v1 v2.
  match &v1 with | true | unknown | false end;
    match &v2 with | true | unknown | false end;
    quod idem est.
Qed.

End truth. (* Kleene3.Strong.Law.testing.truth *)

Module falsity. (* Kleene3.Strong.Law.testing.falsity *)

(* Kleene3.Strong.Law.testing.falsity.and *)
Theorem and
  : \forall (v1 : Kleene3) (v2 : Kleene3),
      Kleene3.test.not.false (v1 \and v2)
      = (Kleene3.test.not.false v1) \and (Kleene3.test.not.false v2).
Proof.
  intros v1 v2.
  match &v1 with | true | unknown | false end;
    match &v2 with | true | unknown | false end;
    quod idem est.
Qed.

(* Kleene3.Strong.Law.testing.falsity.or *)
Theorem or
  : \forall (v1 : Kleene3) (v2 : Kleene3),
      Kleene3.test.not.false (v1 \or v2)
      = (Kleene3.test.not.false v1) \or (Kleene3.test.not.false v2).
Proof.
  intros v1 v2.
  match &v1 with | true | unknown | false end;
    match &v2 with | true | unknown | false end;
    quod idem est.
Qed.

End falsity. (* Kleene3.Strong.Law.testing.falsity *)

End testing. (* Kleene3.Strong.Law.testing *)

Module information. (* Kleene3.Strong.Law.information *)

Module monotonicity. (* Kleene3.Strong.Law.information.monotonicity *)

(* Kleene3.Strong.Law.information.monotonicity.and *)
Theorem and
  : \forall {v1 : Kleene3} {v1' : Kleene3} {v2 : Kleene3} {v2' : Kleene3},
      v1 [= v1' -> v2 [= v2' -> (v1 \and v2) [= (v1' \and v2').
Proof.
  intros v1 v1' v2 v2' h1 h2.
  unfold (_ [= _) in &h1, &h2 |- *.
  match &h1 : Disjunction with | introduction_left a1 | introduction_right e1 end;
    match &h2 : Disjunction with | introduction_left a2 | introduction_right e2 end.
  - leibniz
      -> &a1,
      -> &a2
      in |- *.
    unfold (_ \and _) in |- *.
    ipso ((refl Kleene3.unknown) \disj _).
  - leibniz
      -> &a1,
      -> &e2
      in |- *.
    match &v2' with | true | unknown | false end.
    + unfold (_ \and _) in |- *.
      ipso ((refl Kleene3.unknown) \disj _).
    + unfold (_ \and _) in |- *.
      ipso ((refl Kleene3.unknown) \disj _).
    + match &v1' with | true | unknown | false end; unfold (_ \and _) in |- *;
        ipso (_ \disj (refl Kleene3.false)).
  - leibniz
      -> &e1,
      -> &a2
      in |- *.
    match &v1' with | true | unknown | false end.
    + unfold (_ \and _) in |- *.
      ipso ((refl Kleene3.unknown) \disj _).
    + unfold (_ \and _) in |- *.
      ipso ((refl Kleene3.unknown) \disj _).
    + unfold (_ \and _) in |- *.
      ipso (_ \disj (refl Kleene3.false)).
  - leibniz
      -> &e1,
      -> &e2
      in |- *.
    ipso (_ \disj (refl (&v1' \and &v2'))).
Qed.

(* Kleene3.Strong.Law.information.monotonicity.or *)
Theorem or
  : \forall {v1 : Kleene3} {v1' : Kleene3} {v2 : Kleene3} {v2' : Kleene3},
      v1 [= v1' -> v2 [= v2' -> (v1 \or v2) [= (v1' \or v2').
Proof.
  intros v1 v1' v2 v2' h1 h2.
  unfold (_ [= _) in &h1, &h2 |- *.
  match &h1 : Disjunction with | introduction_left a1 | introduction_right e1 end;
    match &h2 : Disjunction with | introduction_left a2 | introduction_right e2 end.
  - leibniz
      -> &a1,
      -> &a2
      in |- *.
    unfold (_ \or _) in |- *.
    ipso ((refl Kleene3.unknown) \disj _).
  - leibniz
      -> &a1,
      -> &e2
      in |- *.
    match &v2' with | true | unknown | false end.
    + match &v1' with | true | unknown | false end; unfold (_ \or _) in |- *;
        ipso (_ \disj (refl Kleene3.true)).
    + unfold (_ \or _) in |- *.
      ipso ((refl Kleene3.unknown) \disj _).
    + unfold (_ \or _) in |- *.
      ipso ((refl Kleene3.unknown) \disj _).
  - leibniz
      -> &e1,
      -> &a2
      in |- *.
    match &v1' with | true | unknown | false end.
    + unfold (_ \or _) in |- *.
      ipso (_ \disj (refl Kleene3.true)).
    + unfold (_ \or _) in |- *.
      ipso ((refl Kleene3.unknown) \disj _).
    + unfold (_ \or _) in |- *.
      ipso ((refl Kleene3.unknown) \disj _).
  - leibniz
      -> &e1,
      -> &e2
      in |- *.
    ipso (_ \disj (refl (&v1' \or &v2'))).
Qed.

(* Kleene3.Strong.Law.information.monotonicity.implication *)
Theorem implication
  : \forall {v1 : Kleene3} {v1' : Kleene3} {v2 : Kleene3} {v2' : Kleene3},
      v1 [= v1' -> v2 [= v2' -> (v1 \implies v2) [= (v1' \implies v2').
Proof.
  intros v1 v1' v2 v2' h1 h2.
  ipso
    (information.monotonicity.or (Kleene3.Law.information.monotonicity.not &h1) &h2).
Qed.

End monotonicity. (* Kleene3.Strong.Law.information.monotonicity *)

End information. (* Kleene3.Strong.Law.information *)

Module all. (* Kleene3.Strong.Law.all *)

Module case. (* Kleene3.Strong.Law.all.case *)

(* Kleene3.Strong.Law.all.case.base *)
Theorem base : all [] = Kleene3.true.
Proof.
  quod idem est.
Qed.

(* Kleene3.Strong.Law.all.case.recurrence *)
Theorem recurrence : \forall (v : Kleene3) (l : \List[Kleene3]), all (v :: l) = v \and all l.
Proof.
  intros v l.
  ipso (List.Law.folding.map.case.recurrence (\and) Kleene3.true (\fun (w : Kleene3) . w) &v &l).
Qed.

End case. (* Kleene3.Strong.Law.all.case *)

Module truth. (* Kleene3.Strong.Law.all.truth *)

(* Kleene3.Strong.Law.all.truth.specification *)
Theorem specification
  : \forall (l : \List[Kleene3]),
      all l = Kleene3.true \Biconditional List.All (\fun (v : Kleene3) . v = Kleene3.true) l.
Proof.
  intros l.
  match &l with | Nil | Cons v (l' by IH) end per List.induction.
  - divide et impera; intro h.
    + ipso \verum.
    + quod idem est.
  - leibniz (all.case.recurrence &v &l') in |- *.
    let proof c := and.truth.specification &v (all &l').
    divide et impera.
    + intro e.
      match (modus aequans &c, &e) : Conjunction with | introduction a b end.
      ipso (&a \conj (modus aequans &IH, &b)).
    + intro h.
      match &h : Conjunction with | introduction a b end.
      ipso (modus aequans &c, (&a \conj (modus aequans &IH, &b))).
Qed.

End truth. (* Kleene3.Strong.Law.all.truth *)

Module falsity. (* Kleene3.Strong.Law.all.falsity *)

(* A [false] decides the [and] of a list, whatever the other values are. *)
(* Kleene3.Strong.Law.all.falsity.specification *)
Theorem specification
  : \forall (l : \List[Kleene3]),
      all l = Kleene3.false \Biconditional List.Any (\fun (v : Kleene3) . v = Kleene3.false) l.
Proof.
  intros l.
  match &l with | Nil | Cons v (l' by IH) end per List.induction.
  - divide et impera; intro h.
    + ex &h quodlibet.
    + ex &h quodlibet.
  - leibniz (all.case.recurrence &v &l') in |- *.
    let proof c := and.falsity.specification &v (all &l').
    divide et impera.
    + intro e.
      match (modus aequans &c, &e) : Disjunction with
      | introduction_left a | introduction_right b
      end.
      * disj &a, _.
      * ipso (_ \disj (modus aequans &IH, &b)).
    + intro h.
      match &h : Disjunction with | introduction_left a | introduction_right b end.
      * ipso (modus aequans &c, (&a \disj _)).
      * ipso (modus aequans &c, (_ \disj (modus aequans &IH, &b))).
Qed.

End falsity. (* Kleene3.Strong.Law.all.falsity *)

Module distributivity. (* Kleene3.Strong.Law.all.distributivity *)

Module over. (* Kleene3.Strong.Law.all.distributivity.over *)

(* Kleene3.Strong.Law.all.distributivity.over.concatenation *)
Theorem concatenation
  : \forall (l1 : \List[Kleene3]) (l2 : \List[Kleene3]), all (l1 ++ l2) = all l1 \and all l2.
Proof.
  intros l1 l2.
  let proof m
    : Monoid and Kleene3.true
    := {| Monoid.semi_group
      := {| Semi.Group.associativity := {| Associative.associativity := and.associativity |} |}
     ; Monoid.identity  := and.identity |}.
  ipso (List.Law.folding.map.concatenation (M := &m) (\fun (v : Kleene3) . v) &l1 &l2).
Qed.

End over. (* Kleene3.Strong.Law.all.distributivity.over *)

End distributivity. (* Kleene3.Strong.Law.all.distributivity *)

Module De. (* Kleene3.Strong.Law.all.De *)

(* Kleene3.Strong.Law.all.De.Morgan *)
Theorem Morgan : \forall (l : \List[Kleene3]), \not (all l) = any ((\not) \map l).
Proof.
  intros l.
  match &l with | Nil | Cons v (l' by IH) end per List.induction.
  - quod idem est.
  - leibniz (all.case.recurrence &v &l') in |- *.
    let proof c := not.De.Morgan.and &v (all &l').
    leibniz &IH in &c.
    apply \delta-reduction (_ \map _), List.List_functor to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    apply \beta-reduction to |- *.
    leibniz (List.Law.mapping.case.recurrence (\not) &v &l') in |- *.
    apply \delta-reduction any to |- *.
    apply \beta-reduction to |- *.
    leibniz
      (List.Law.folding.map.case.recurrence (\or) Kleene3.false (\fun (v : Kleene3) . v) (\not &v)
        (List.map (\not) &l'))
      in |- *.
    ipso &c.
Qed.

End De. (* Kleene3.Strong.Law.all.De *)

(* Kleene3.Strong.Law.all.conversion *)
Theorem conversion
  : \forall (l : \List[\Bool]),
      Kleene3.convert.from.bool (List.fold.map (\and) Bool.true (\fun (b : \Bool) . b) l)
      = all (Kleene3.convert.from.bool \map l).
Proof.
  intros l.
  match &l with | Nil | Cons b (l' by IH) end per List.induction.
  - quod idem est.
  - leibniz (List.Law.folding.map.case.recurrence (\and) Bool.true (\fun (b : \Bool) . b) &b &l') in |- *.
    let proof c
      := conversion.and &b (List.fold.map (\and) Bool.true (\fun (b : \Bool) . b) &l').
    leibniz &IH in &c.
    apply \delta-reduction (_ \map _), List.List_functor to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    apply \beta-reduction to |- *.
    leibniz (List.Law.mapping.case.recurrence Kleene3.convert.from.bool &b &l') in |- *.
    leibniz (all.case.recurrence (Kleene3.convert.from.bool &b) (List.map Kleene3.convert.from.bool &l')) in |- *.
    ipso &c.
Qed.

Module information. (* Kleene3.Strong.Law.all.information *)

(* Kleene3.Strong.Law.all.information.monotonicity *)
Theorem monotonicity
  : \forall {X : \Universe} (f : X -> Kleene3) (g : X -> Kleene3) (l : \List[X]),
      List.All (\fun (x : X) . f x [= g x) l -> all (f \map l) [= all (g \map l).
Proof.
  intros X f g l.
  match &l with | Nil | Cons x (l' by IH) end per List.induction.
  - intro h.
    ipso (Kleene3.Law.information.reflexivity Kleene3.true).
  - intro h.
    match &h : Conjunction with | introduction a b end.
    apply \delta-reduction (_ \map _), List.List_functor to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    apply \beta-reduction to |- *.
    leibniz
      -> (List.Law.mapping.case.recurrence &f &x &l'),
      -> (List.Law.mapping.case.recurrence &g &x &l')
      in |- *.
    leibniz
      -> (all.case.recurrence (&f &x) (List.map &f &l')),
      -> (all.case.recurrence (&g &x) (List.map &g &l'))
      in |- *.
    ipso (information.monotonicity.and &a (&IH &b)).
Qed.

End information. (* Kleene3.Strong.Law.all.information *)

End all. (* Kleene3.Strong.Law.all *)

Module any. (* Kleene3.Strong.Law.any *)

Module case. (* Kleene3.Strong.Law.any.case *)

(* Kleene3.Strong.Law.any.case.base *)
Theorem base : any [] = Kleene3.false.
Proof.
  quod idem est.
Qed.

(* Kleene3.Strong.Law.any.case.recurrence *)
Theorem recurrence : \forall (v : Kleene3) (l : \List[Kleene3]), any (v :: l) = v \or any l.
Proof.
  intros v l.
  ipso (List.Law.folding.map.case.recurrence (\or) Kleene3.false (\fun (w : Kleene3) . w) &v &l).
Qed.

End case. (* Kleene3.Strong.Law.any.case *)

Module truth. (* Kleene3.Strong.Law.any.truth *)

(* A [true] decides the [or] of a list, whatever the other values are. *)
(* Kleene3.Strong.Law.any.truth.specification *)
Theorem specification
  : \forall (l : \List[Kleene3]),
      any l = Kleene3.true \Biconditional List.Any (\fun (v : Kleene3) . v = Kleene3.true) l.
Proof.
  intros l.
  match &l with | Nil | Cons v (l' by IH) end per List.induction.
  - divide et impera; intro h.
    + ex &h quodlibet.
    + ex &h quodlibet.
  - leibniz (any.case.recurrence &v &l') in |- *.
    let proof c := or.truth.specification &v (any &l').
    divide et impera.
    + intro e.
      match (modus aequans &c, &e) : Disjunction with
      | introduction_left a | introduction_right b
      end.
      * disj &a, _.
      * ipso (_ \disj (modus aequans &IH, &b)).
    + intro h.
      match &h : Disjunction with | introduction_left a | introduction_right b end.
      * ipso (modus aequans &c, (&a \disj _)).
      * ipso (modus aequans &c, (_ \disj (modus aequans &IH, &b))).
Qed.

End truth. (* Kleene3.Strong.Law.any.truth *)

Module falsity. (* Kleene3.Strong.Law.any.falsity *)

(* Kleene3.Strong.Law.any.falsity.specification *)
Theorem specification
  : \forall (l : \List[Kleene3]),
      any l = Kleene3.false \Biconditional List.All (\fun (v : Kleene3) . v = Kleene3.false) l.
Proof.
  intros l.
  match &l with | Nil | Cons v (l' by IH) end per List.induction.
  - divide et impera; intro h.
    + ipso \verum.
    + quod idem est.
  - leibniz (any.case.recurrence &v &l') in |- *.
    let proof c := or.falsity.specification &v (any &l').
    divide et impera.
    + intro e.
      match (modus aequans &c, &e) : Conjunction with | introduction a b end.
      ipso (&a \conj (modus aequans &IH, &b)).
    + intro h.
      match &h : Conjunction with | introduction a b end.
      ipso (modus aequans &c, (&a \conj (modus aequans &IH, &b))).
Qed.

End falsity. (* Kleene3.Strong.Law.any.falsity *)

Module distributivity. (* Kleene3.Strong.Law.any.distributivity *)

Module over. (* Kleene3.Strong.Law.any.distributivity.over *)

(* Kleene3.Strong.Law.any.distributivity.over.concatenation *)
Theorem concatenation
  : \forall (l1 : \List[Kleene3]) (l2 : \List[Kleene3]), any (l1 ++ l2) = any l1 \or any l2.
Proof.
  intros l1 l2.
  let proof m
    : Monoid or Kleene3.false
    := {| Monoid.semi_group
      := {| Semi.Group.associativity := {| Associative.associativity := or.associativity |} |}
     ; Monoid.identity  := or.identity |}.
  ipso (List.Law.folding.map.concatenation (M := &m) (\fun (v : Kleene3) . v) &l1 &l2).
Qed.

End over. (* Kleene3.Strong.Law.any.distributivity.over *)

End distributivity. (* Kleene3.Strong.Law.any.distributivity *)

Module De. (* Kleene3.Strong.Law.any.De *)

(* Kleene3.Strong.Law.any.De.Morgan *)
Theorem Morgan : \forall (l : \List[Kleene3]), \not (any l) = all ((\not) \map l).
Proof.
  intros l.
  match &l with | Nil | Cons v (l' by IH) end per List.induction.
  - quod idem est.
  - leibniz (any.case.recurrence &v &l') in |- *.
    let proof c := not.De.Morgan.or &v (any &l').
    leibniz &IH in &c.
    apply \delta-reduction (_ \map _), List.List_functor to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    apply \beta-reduction to |- *.
    leibniz (List.Law.mapping.case.recurrence (\not) &v &l') in |- *.
    leibniz (all.case.recurrence (\not &v) (List.map (\not) &l')) in |- *.
    ipso &c.
Qed.

End De. (* Kleene3.Strong.Law.any.De *)

(* Kleene3.Strong.Law.any.conversion *)
Theorem conversion
  : \forall (l : \List[\Bool]),
      Kleene3.convert.from.bool (List.fold.map (\or) Bool.false (\fun (b : \Bool) . b) l)
      = any (Kleene3.convert.from.bool \map l).
Proof.
  intros l.
  match &l with | Nil | Cons b (l' by IH) end per List.induction.
  - quod idem est.
  - leibniz (List.Law.folding.map.case.recurrence (\or) Bool.false (\fun (b : \Bool) . b) &b &l') in |- *.
    let proof c
      := conversion.or &b (List.fold.map (\or) Bool.false (\fun (b : \Bool) . b) &l').
    leibniz &IH in &c.
    apply \delta-reduction (_ \map _), List.List_functor to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    apply \beta-reduction to |- *.
    leibniz (List.Law.mapping.case.recurrence Kleene3.convert.from.bool &b &l') in |- *.
    leibniz (any.case.recurrence (Kleene3.convert.from.bool &b) (List.map Kleene3.convert.from.bool &l')) in |- *.
    ipso &c.
Qed.

Module information. (* Kleene3.Strong.Law.any.information *)

(* Kleene3.Strong.Law.any.information.monotonicity *)
Theorem monotonicity
  : \forall {X : \Universe} (f : X -> Kleene3) (g : X -> Kleene3) (l : \List[X]),
      List.All (\fun (x : X) . f x [= g x) l -> any (f \map l) [= any (g \map l).
Proof.
  intros X f g l.
  match &l with | Nil | Cons x (l' by IH) end per List.induction.
  - intro h.
    ipso (Kleene3.Law.information.reflexivity Kleene3.false).
  - intro h.
    match &h : Conjunction with | introduction a b end.
    apply \delta-reduction (_ \map _), List.List_functor to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    apply \beta-reduction to |- *.
    leibniz
      -> (List.Law.mapping.case.recurrence &f &x &l'),
      -> (List.Law.mapping.case.recurrence &g &x &l')
      in |- *.
    leibniz
      -> (any.case.recurrence (&f &x) (List.map &f &l')),
      -> (any.case.recurrence (&g &x) (List.map &g &l'))
      in |- *.
    ipso (information.monotonicity.or &a (&IH &b)).
Qed.

End information. (* Kleene3.Strong.Law.any.information *)

End any. (* Kleene3.Strong.Law.any *)

End Law. (* Kleene3.Strong.Law *)

End Strong. (* Kleene3.Strong *)

End Kleene3. (* Kleene3 *)

#[export]
Existing Instance Kleene3.Strong.Kleene3_and.
#[export]
Existing Instance Kleene3.Strong.Kleene3_or.
#[export]
Existing Instance Kleene3.Strong.Kleene3_implies.

Export (notations) Kleene3.Strong.

#[export]
Instance Kleene3_strong_and_monoid
  : Monoid (\and) Kleene3.true :=
  {| Monoid.semi_group      :=
      {| Semi.Group.associativity
        := {| Associative.associativity := Kleene3.Strong.Law.and.associativity |} |}
   ; Monoid.identity       := Kleene3.Strong.Law.and.identity |}.

#[export]
Instance Kleene3_strong_or_monoid
  : Monoid (\or) Kleene3.false :=
  {| Monoid.semi_group      :=
      {| Semi.Group.associativity
        := {| Associative.associativity := Kleene3.Strong.Law.or.associativity |} |}
   ; Monoid.identity       := Kleene3.Strong.Law.or.identity |}.

#[export]
Instance Kleene3_strong_and_commutative
  : Commutative (A := Kleene3) (\and) :=
  {| Commutative.commutativity := Kleene3.Strong.Law.and.commutativity |}.

#[export]
Instance Kleene3_strong_or_commutative
  : Commutative (A := Kleene3) (\or) :=
  {| Commutative.commutativity := Kleene3.Strong.Law.or.commutativity |}.

#[export]
Instance Kleene3_strong_and_idempotent
  : Idempotent (A := Kleene3) (\and) :=
  {| Idempotent.idempotence := Kleene3.Strong.Law.and.idempotence |}.

#[export]
Instance Kleene3_strong_or_idempotent
  : Idempotent (A := Kleene3) (\or) :=
  {| Idempotent.idempotence := Kleene3.Strong.Law.or.idempotence |}.

#[export]
Instance Kleene3_strong_and_or_absorptive
  : Absorptive (A := Kleene3) (\and) (\or) :=
  {| Absorptive.absorptivity := Kleene3.Strong.Law.absorptivity |}.
