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
From Principia Require Import Types.Typeclass.Ordered.

Module Kleene3. (* Kleene3 *)

Local Open Scope principia_kleene3_scope.
Local Open Scope principia_list_scope.

(* Kleene's strong logic: a known argument decides, so [and] takes the lesser
 * of its arguments in the truth order and [or] the greater.
 *)
Module Strong <: Kleene3.Logic. (* Kleene3.Strong *)

(* Kleene3.Strong.and *)
(* [Kleene3 -> Kleene3 -> Kleene3] *)
Definition and := fun (v1 : Kleene3) (v2 : Kleene3) .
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

Notation "v1 && v2" := (and v1 v2) (only parsing)
  : principia_kleene3_strong_scope.

(* Kleene3.Strong.or *)
(* [Kleene3 -> Kleene3 -> Kleene3] *)
Definition or := fun (v1 : Kleene3) (v2 : Kleene3) .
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

Notation "v1 || v2" := (or v1 v2) (only parsing)
  : principia_kleene3_strong_scope.

(* [!] and the orders once more, so that one scope writes a whole formula. *)
Notation "! v" := (Kleene3.negate v) (only parsing)
  : principia_kleene3_strong_scope.
Notation "v1 < v2" := (Kleene3.TruthLessThan v1 v2) (only parsing)
  : principia_kleene3_strong_scope.
Notation "v1 <= v2" := (Kleene3.TruthLessThanOrEqualTo v1 v2) (only parsing)
  : principia_kleene3_strong_scope.
Notation "v1 > v2" := (Kleene3.TruthLessThan v2 v1) (only parsing)
  : principia_kleene3_strong_scope.
Notation "v1 >= v2" := (Kleene3.TruthLessThanOrEqualTo v2 v1) (only parsing)
  : principia_kleene3_strong_scope.
Notation "v1 [= v2" := (Kleene3.InformationLessThanOrEqualTo v1 v2) (only parsing)
  : principia_kleene3_strong_scope.

Local Open Scope principia_kleene3_strong_scope.

(* Kleene's implication, [! v1 || v2]: [implies unknown unknown] is
 * [unknown], not [true], since neither side is known.
 *)
(* Kleene3.Strong.implies *)
(* [Kleene3 -> Kleene3 -> Kleene3] *)
Definition implies := fun (v1 : Kleene3) (v2 : Kleene3) . ! v1 || v2.

(* The conjunction of the values of a list, [true] for the empty list. *)
(* Kleene3.Strong.all *)
(* [List Kleene3 -> Kleene3] *)
Definition all := fun (l : List Kleene3) .
  List.summation and Kleene3.true (fun (v : Kleene3) . v) l.

(* The disjunction of the values of a list, [false] for the empty list. *)
(* Kleene3.Strong.any *)
(* [List Kleene3 -> Kleene3] *)
Definition any := fun (l : List Kleene3) .
  List.summation or Kleene3.false (fun (v : Kleene3) . v) l.

Module Law. (* Kleene3.Strong.Law *)

Module negation. (* Kleene3.Strong.Law.negation *)

Module De. (* Kleene3.Strong.Law.negation.De *)

Module Morgan. (* Kleene3.Strong.Law.negation.De.Morgan *)

(* Kleene3.Strong.Law.negation.De.Morgan.conjunction *)
Theorem conjunction
  : forall (v1 : Kleene3) (v2 : Kleene3), ! (v1 && v2) = ! v1 || ! v2.
Proof.
  intros v1 v2.
  match v1 with | true | unknown | false end;
    match v2 with | true | unknown | false end;
    quod idem est.
Qed.

(* Kleene3.Strong.Law.negation.De.Morgan.disjunction *)
Theorem disjunction
  : forall (v1 : Kleene3) (v2 : Kleene3), ! (v1 || v2) = ! v1 && ! v2.
Proof.
  intros v1 v2.
  match v1 with | true | unknown | false end;
    match v2 with | true | unknown | false end;
    quod idem est.
Qed.

End Morgan. (* Kleene3.Strong.Law.negation.De.Morgan *)

End De. (* Kleene3.Strong.Law.negation.De *)

(* [v1 && ! v1] can only be either [false] or [unknown], and [v2 || ! v2]
 * can only be either [true] or [unknown]; therefore the first is never
 * above the second in the truth order.
 *)
(* Kleene3.Strong.Law.negation.normality *)
Theorem normality : forall (v1 : Kleene3) (v2 : Kleene3), v1 && ! v1 <= v2 || ! v2.
Proof.
  intros v1 v2.
  match &v1 with | true | unknown | false end;
    match &v2 with | true | unknown | false end;
    simpl (_ <= _) in |- *;
    simpl in |- *;
    try [ipso (disjoin _, I) | ipso (disjoin (refl Kleene3.unknown), _)].
Qed.

End negation. (* Kleene3.Strong.Law.negation *)

Module conjunction. (* Kleene3.Strong.Law.conjunction *)

(* Kleene3.Strong.Law.conjunction.associativity *)
Theorem associativity
  : forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      (v1 && v2) && v3 = v1 && (v2 && v3).
Proof.
  intros v1 v2 v3.
  match v1 with | true | unknown | false end;
    match v2 with | true | unknown | false end;
    match v3 with | true | unknown | false end; quod idem est.
Qed.

(* Kleene3.Strong.Law.conjunction.commutativity *)
Theorem commutativity
  : forall (v1 : Kleene3) (v2 : Kleene3), v1 && v2 = v2 && v1.
Proof.
  intros v1 v2.
  match v1 with | true | unknown | false end;
    match v2 with | true | unknown | false end;
    quod idem est.
Qed.

(* Kleene3.Strong.Law.conjunction.identity *)
Theorem identity
  : forall (v : Kleene3), (Kleene3.true && v = v) /\ (v && Kleene3.true = v).
Proof.
  intros v.
  divide et impera.
  - quod idem est.
  - leibniz (conjunction.commutativity v Kleene3.true) in |- *.
    quod idem est.
Qed.

(* Kleene3.Strong.Law.conjunction.idempotence *)
Theorem idempotence : forall (v : Kleene3), v && v = v.
Proof.
  intros v.
  match v with | true | unknown | false end; quod idem est.
Qed.

(* Kleene3.Strong.Law.conjunction.absorption *)
Theorem absorption
  : forall (v1 : Kleene3) (v2 : Kleene3), v1 && (v1 || v2) = v1.
Proof.
  intros v1 v2.
  match v1 with | true | unknown | false end;
    match v2 with | true | unknown | false end;
    quod idem est.
Qed.

Module left. (* Kleene3.Strong.Law.conjunction.left *)

Module distributivity. (* Kleene3.Strong.Law.conjunction.left.distributivity *)

Module over. (* Kleene3.Strong.Law.conjunction.left.distributivity.over *)

(* Kleene3.Strong.Law.conjunction.left.distributivity.over.disjunction *)
Theorem disjunction
  : forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      v1 && (v2 || v3) = (v1 && v2) || (v1 && v3).
Proof.
  intros v1 v2 v3.
  match v1 with | true | unknown | false end;
    match v2 with | true | unknown | false end;
    match v3 with | true | unknown | false end; quod idem est.
Qed.

End over. (* Kleene3.Strong.Law.conjunction.left.distributivity.over *)

End distributivity. (* Kleene3.Strong.Law.conjunction.left.distributivity *)

End left. (* Kleene3.Strong.Law.conjunction.left *)

Module right. (* Kleene3.Strong.Law.conjunction.right *)

Module distributivity. (* Kleene3.Strong.Law.conjunction.right.distributivity *)

Module over. (* Kleene3.Strong.Law.conjunction.right.distributivity.over *)

(* Kleene3.Strong.Law.conjunction.right.distributivity.over.disjunction *)
Theorem disjunction
  : forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      (v2 || v3) && v1 = (v2 && v1) || (v3 && v1).
Proof.
  intros v1 v2 v3.
  match v1 with | true | unknown | false end;
    match v2 with | true | unknown | false end;
    match v3 with | true | unknown | false end; quod idem est.
Qed.

End over. (* Kleene3.Strong.Law.conjunction.right.distributivity.over *)

End distributivity. (* Kleene3.Strong.Law.conjunction.right.distributivity *)

End right. (* Kleene3.Strong.Law.conjunction.right *)

Module distributivity. (* Kleene3.Strong.Law.conjunction.distributivity *)

Module over. (* Kleene3.Strong.Law.conjunction.distributivity.over *)

(* Kleene3.Strong.Law.conjunction.distributivity.over.disjunction *)
Theorem disjunction
  : forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      (v1 && (v2 || v3) = (v1 && v2) || (v1 && v3))
    /\ ((v2 || v3) && v1 = (v2 && v1) || (v3 && v1)).
Proof.
  intros v1 v2 v3.
  divide et impera.
  - ipso (conjunction.left.distributivity.over.disjunction  v1 v2 v3).
  - ipso (conjunction.right.distributivity.over.disjunction v1 v2 v3).
Qed.

End over. (* Kleene3.Strong.Law.conjunction.distributivity.over *)

End distributivity. (* Kleene3.Strong.Law.conjunction.distributivity *)

(* Kleene3.Strong.Law.conjunction.minimum *)
Theorem minimum
  : forall (v1 : Kleene3) (v2 : Kleene3), v1 && v2 = Ordered.min v1 v2.
Proof.
  intros v1 v2.
  match &v1 with | true | unknown | false end;
    match &v2 with | true | unknown | false end;
    quod idem est.
Qed.

Module truth. (* Kleene3.Strong.Law.conjunction.truth *)

(* [true && v2] and [false && v2] reduce by themselves, so only [unknown]
 * is split on [v2].
 *)
(* Kleene3.Strong.Law.conjunction.truth.specification *)
Theorem specification
  : forall (v1 : Kleene3) (v2 : Kleene3),
      v1 && v2 = Kleene3.true <-> v1 = Kleene3.true /\ v2 = Kleene3.true.
Proof.
  intros v1 v2.
  match v1 with | true | unknown | false end.
  - simpl in |- *.
    divide et impera.
    + intro e.
      ipso (conjoin (refl Kleene3.true), &e).
    + intro h.
      match &h : Conjunction with | introduction _ e end.
      ipso &e.
  - match v2 with | true | unknown | false end; simpl in |- *; divide et impera.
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
  - simpl in |- *.
    divide et impera.
    + quod est absurdum.
    + intro h.
      match h : Conjunction with | introduction e _ end.
      ex e quodlibet.
Qed.

End truth. (* Kleene3.Strong.Law.conjunction.truth *)

Module falsity. (* Kleene3.Strong.Law.conjunction.falsity *)

(* Kleene3.Strong.Law.conjunction.falsity.specification *)
Theorem specification
  : forall (v1 : Kleene3) (v2 : Kleene3),
      v1 && v2 = Kleene3.false <-> v1 = Kleene3.false \/ v2 = Kleene3.false.
Proof.
  intros v1 v2.
  match &v1 with | true | unknown | false end.
  - simpl in |- *.
    divide et impera.
    + intro e.
      disj _, &e.
    + intro h.
      match &h : Disjunction with | introduction_left e | introduction_right e end.
      * ex &e quodlibet.
      * ipso &e.
  - match &v2 with | true | unknown | false end; simpl in |- *; divide et impera.
    + quod est absurdum.
    + intro h.
      match &h : Disjunction with | introduction_left e | introduction_right e end;
        ex &e quodlibet.
    + quod est absurdum.
    + intro h.
      match &h : Disjunction with | introduction_left e | introduction_right e end;
        ex &e quodlibet.
    + intro e.
      ipso (disjoin _, (refl Kleene3.false)).
    + intro h.
      quod idem est.
  - simpl in |- *.
    divide et impera.
    + intro e.
      ipso (disjoin (refl Kleene3.false), _).
    + intro h.
      quod idem est.
Qed.

End falsity. (* Kleene3.Strong.Law.conjunction.falsity *)

End conjunction. (* Kleene3.Strong.Law.conjunction *)

Module disjunction. (* Kleene3.Strong.Law.disjunction *)

(* Kleene3.Strong.Law.disjunction.associativity *)
Theorem associativity
  : forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      (v1 || v2) || v3 = v1 || (v2 || v3).
Proof.
  intros v1 v2 v3.
  match v1 with | true | unknown | false end;
    match v2 with | true | unknown | false end;
    match v3 with | true | unknown | false end; quod idem est.
Qed.

(* Kleene3.Strong.Law.disjunction.commutativity *)
Theorem commutativity
  : forall (v1 : Kleene3) (v2 : Kleene3), v1 || v2 = v2 || v1.
Proof.
  intros v1 v2.
  match v1 with | true | unknown | false end;
    match v2 with | true | unknown | false end;
    quod idem est.
Qed.

(* Kleene3.Strong.Law.disjunction.identity *)
Theorem identity
  : forall (v : Kleene3), (Kleene3.false || v = v) /\ (v || Kleene3.false = v).
Proof.
  intros v.
  divide et impera.
  - quod idem est.
  - leibniz (disjunction.commutativity v Kleene3.false) in |- *.
    quod idem est.
Qed.

(* Kleene3.Strong.Law.disjunction.idempotence *)
Theorem idempotence : forall (v : Kleene3), v || v = v.
Proof.
  intros v.
  match v with | true | unknown | false end; quod idem est.
Qed.

(* Kleene3.Strong.Law.disjunction.absorption *)
Theorem absorption
  : forall (v1 : Kleene3) (v2 : Kleene3), v1 || (v1 && v2) = v1.
Proof.
  intros v1 v2.
  match v1 with | true | unknown | false end;
    match v2 with | true | unknown | false end;
    quod idem est.
Qed.

Module left. (* Kleene3.Strong.Law.disjunction.left *)

Module distributivity. (* Kleene3.Strong.Law.disjunction.left.distributivity *)

Module over. (* Kleene3.Strong.Law.disjunction.left.distributivity.over *)

(* Kleene3.Strong.Law.disjunction.left.distributivity.over.conjunction *)
Theorem conjunction
  : forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      v1 || (v2 && v3) = (v1 || v2) && (v1 || v3).
Proof.
  intros v1 v2 v3.
  match v1 with | true | unknown | false end;
    match v2 with | true | unknown | false end;
    match v3 with | true | unknown | false end; quod idem est.
Qed.

End over. (* Kleene3.Strong.Law.disjunction.left.distributivity.over *)

End distributivity. (* Kleene3.Strong.Law.disjunction.left.distributivity *)

End left. (* Kleene3.Strong.Law.disjunction.left *)

Module right. (* Kleene3.Strong.Law.disjunction.right *)

Module distributivity. (* Kleene3.Strong.Law.disjunction.right.distributivity *)

Module over. (* Kleene3.Strong.Law.disjunction.right.distributivity.over *)

(* Kleene3.Strong.Law.disjunction.right.distributivity.over.conjunction *)
Theorem conjunction
  : forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      (v2 && v3) || v1 = (v2 || v1) && (v3 || v1).
Proof.
  intros v1 v2 v3.
  match v1 with | true | unknown | false end;
    match v2 with | true | unknown | false end;
    match v3 with | true | unknown | false end; quod idem est.
Qed.

End over. (* Kleene3.Strong.Law.disjunction.right.distributivity.over *)

End distributivity. (* Kleene3.Strong.Law.disjunction.right.distributivity *)

End right. (* Kleene3.Strong.Law.disjunction.right *)

Module distributivity. (* Kleene3.Strong.Law.disjunction.distributivity *)

Module over. (* Kleene3.Strong.Law.disjunction.distributivity.over *)

(* Kleene3.Strong.Law.disjunction.distributivity.over.conjunction *)
Theorem conjunction
  : forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      (v1 || (v2 && v3) = (v1 || v2) && (v1 || v3))
    /\ ((v2 && v3) || v1 = (v2 || v1) && (v3 || v1)).
Proof.
  intros v1 v2 v3.
  divide et impera.
  - ipso (disjunction.left.distributivity.over.conjunction  v1 v2 v3).
  - ipso (disjunction.right.distributivity.over.conjunction v1 v2 v3).
Qed.

End over. (* Kleene3.Strong.Law.disjunction.distributivity.over *)

End distributivity. (* Kleene3.Strong.Law.disjunction.distributivity *)

(* Kleene3.Strong.Law.disjunction.maximum *)
Theorem maximum
  : forall (v1 : Kleene3) (v2 : Kleene3), v1 || v2 = Ordered.max v1 v2.
Proof.
  intros v1 v2.
  match &v1 with | true | unknown | false end;
    match &v2 with | true | unknown | false end;
    quod idem est.
Qed.

Module truth. (* Kleene3.Strong.Law.disjunction.truth *)

(* [true || v2] and [false || v2] reduce by themselves, so only [unknown]
 * is split on [v2].
 *)
(* Kleene3.Strong.Law.disjunction.truth.specification *)
Theorem specification
  : forall (v1 : Kleene3) (v2 : Kleene3),
      v1 || v2 = Kleene3.true <-> v1 = Kleene3.true \/ v2 = Kleene3.true.
Proof.
  intros v1 v2.
  match &v1 with | true | unknown | false end.
  - simpl in |- *.
    divide et impera.
    + intro e.
      ipso (disjoin (refl Kleene3.true), _).
    + intro h.
      quod idem est.
  - match &v2 with | true | unknown | false end; simpl in |- *; divide et impera.
    + intro e.
      ipso (disjoin _, (refl Kleene3.true)).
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
  - simpl in |- *.
    divide et impera.
    + intro e.
      disj _, &e.
    + intro h.
      match &h : Disjunction with | introduction_left e | introduction_right e end.
      * ex &e quodlibet.
      * ipso &e.
Qed.

End truth. (* Kleene3.Strong.Law.disjunction.truth *)

Module falsity. (* Kleene3.Strong.Law.disjunction.falsity *)

(* Kleene3.Strong.Law.disjunction.falsity.specification *)
Theorem specification
  : forall (v1 : Kleene3) (v2 : Kleene3),
      v1 || v2 = Kleene3.false <-> v1 = Kleene3.false /\ v2 = Kleene3.false.
Proof.
  intros v1 v2.
  match &v1 with | true | unknown | false end.
  - simpl in |- *.
    divide et impera.
    + quod est absurdum.
    + intro h.
      match &h : Conjunction with | introduction e _ end.
      ex &e quodlibet.
  - match &v2 with | true | unknown | false end; simpl in |- *; divide et impera.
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
  - simpl in |- *.
    divide et impera.
    + intro e.
      ipso (conjoin (refl Kleene3.false), &e).
    + intro h.
      match &h : Conjunction with | introduction _ e end.
      ipso &e.
Qed.

End falsity. (* Kleene3.Strong.Law.disjunction.falsity *)

End disjunction. (* Kleene3.Strong.Law.disjunction *)

(* Each of [&&] and [||] absorbs the other. *)
(* Kleene3.Strong.Law.absorptivity *)
Theorem absorptivity
  : forall (v1 : Kleene3) (v2 : Kleene3), v1 && (v1 || v2) = v1 /\ v1 || (v1 && v2) = v1.
Proof.
  intros v1 v2.
  divide et impera.
  - ipso (conjunction.absorption v1 v2).
  - ipso (disjunction.absorption v1 v2).
Qed.

Module implication. (* Kleene3.Strong.Law.implication *)

(* Kleene3.Strong.Law.implication.contraposition *)
Theorem contraposition
  : forall (v1 : Kleene3) (v2 : Kleene3), implies v1 v2 = implies (! v2) (! v1).
Proof.
  intros v1 v2.
  simpl implies in |- *.
  match v1 with | true | unknown | false end;
    match v2 with | true | unknown | false end;
    quod idem est.
Qed.

End implication. (* Kleene3.Strong.Law.implication *)

Module conversion. (* Kleene3.Strong.Law.conversion *)

(* Kleene3.Strong.Law.conversion.conjunction *)
Theorem conjunction
  : forall (b1 : Bool) (b2 : Bool),
      Kleene3.convert.from.bool (Bool.and b1 b2)
      = Kleene3.convert.from.bool b1 && Kleene3.convert.from.bool b2.
Proof.
  intros b1 b2.
  match b1 with | true | false end; match b2 with | true | false end; quod idem est.
Qed.

(* Kleene3.Strong.Law.conversion.disjunction *)
Theorem disjunction
  : forall (b1 : Bool) (b2 : Bool),
      Kleene3.convert.from.bool (Bool.or b1 b2)
      = Kleene3.convert.from.bool b1 || Kleene3.convert.from.bool b2.
Proof.
  intros b1 b2.
  match b1 with | true | false end; match b2 with | true | false end; quod idem est.
Qed.

(* Kleene3.Strong.Law.conversion.implication *)
Theorem implication
  : forall (b1 : Bool) (b2 : Bool),
      Kleene3.convert.from.bool (Bool.or (Bool.negate b1) b2)
      = implies (Kleene3.convert.from.bool b1) (Kleene3.convert.from.bool b2).
Proof.
  intros b1 b2.
  simpl implies in |- *.
  match b1 with | true | false end; match b2 with | true | false end; quod idem est.
Qed.

End conversion. (* Kleene3.Strong.Law.conversion *)

Module testing. (* Kleene3.Strong.Law.testing *)

Module truth. (* Kleene3.Strong.Law.testing.truth *)

(* Kleene3.Strong.Law.testing.truth.conjunction *)
Theorem conjunction
  : forall (v1 : Kleene3) (v2 : Kleene3),
      Kleene3.test.true (v1 && v2) = Bool.and (Kleene3.test.true v1) (Kleene3.test.true v2).
Proof.
  intros v1 v2.
  match &v1 with | true | unknown | false end;
    match &v2 with | true | unknown | false end;
    quod idem est.
Qed.

(* Kleene3.Strong.Law.testing.truth.disjunction *)
Theorem disjunction
  : forall (v1 : Kleene3) (v2 : Kleene3),
      Kleene3.test.true (v1 || v2) = Bool.or (Kleene3.test.true v1) (Kleene3.test.true v2).
Proof.
  intros v1 v2.
  match &v1 with | true | unknown | false end;
    match &v2 with | true | unknown | false end;
    quod idem est.
Qed.

End truth. (* Kleene3.Strong.Law.testing.truth *)

Module falsity. (* Kleene3.Strong.Law.testing.falsity *)

(* Kleene3.Strong.Law.testing.falsity.conjunction *)
Theorem conjunction
  : forall (v1 : Kleene3) (v2 : Kleene3),
      Kleene3.test.not.false (v1 && v2)
      = Bool.and (Kleene3.test.not.false v1) (Kleene3.test.not.false v2).
Proof.
  intros v1 v2.
  match &v1 with | true | unknown | false end;
    match &v2 with | true | unknown | false end;
    quod idem est.
Qed.

(* Kleene3.Strong.Law.testing.falsity.disjunction *)
Theorem disjunction
  : forall (v1 : Kleene3) (v2 : Kleene3),
      Kleene3.test.not.false (v1 || v2)
      = Bool.or (Kleene3.test.not.false v1) (Kleene3.test.not.false v2).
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

(* Kleene3.Strong.Law.information.monotonicity.conjunction *)
Theorem conjunction
  : forall {v1 : Kleene3} {v1' : Kleene3} {v2 : Kleene3} {v2' : Kleene3},
      v1 [= v1' -> v2 [= v2' -> v1 && v2 [= v1' && v2'.
Proof.
  intros v1 v1' v2 v2' h1 h2.
  simpl (_ [= _) in &h1, &h2 |- *.
  match &h1 : Disjunction with | introduction_left a1 | introduction_right e1 end;
    match &h2 : Disjunction with | introduction_left a2 | introduction_right e2 end.
  - leibniz &a1, &a2 in |- *.
    simpl in |- *.
    ipso (disjoin (refl Kleene3.unknown), _).
  - leibniz &a1, &e2 in |- *.
    match &v2' with | true | unknown | false end.
    + simpl in |- *.
      ipso (disjoin (refl Kleene3.unknown), _).
    + simpl in |- *.
      ipso (disjoin (refl Kleene3.unknown), _).
    + match &v1' with | true | unknown | false end; simpl in |- *;
        ipso (disjoin _, (refl Kleene3.false)).
  - leibniz &e1, &a2 in |- *.
    match &v1' with | true | unknown | false end.
    + simpl in |- *.
      ipso (disjoin (refl Kleene3.unknown), _).
    + simpl in |- *.
      ipso (disjoin (refl Kleene3.unknown), _).
    + simpl in |- *.
      ipso (disjoin _, (refl Kleene3.false)).
  - leibniz &e1, &e2 in |- *.
    ipso (disjoin _, (refl (&v1' && &v2'))).
Qed.

(* Kleene3.Strong.Law.information.monotonicity.disjunction *)
Theorem disjunction
  : forall {v1 : Kleene3} {v1' : Kleene3} {v2 : Kleene3} {v2' : Kleene3},
      v1 [= v1' -> v2 [= v2' -> v1 || v2 [= v1' || v2'.
Proof.
  intros v1 v1' v2 v2' h1 h2.
  simpl (_ [= _) in &h1, &h2 |- *.
  match &h1 : Disjunction with | introduction_left a1 | introduction_right e1 end;
    match &h2 : Disjunction with | introduction_left a2 | introduction_right e2 end.
  - leibniz &a1, &a2 in |- *.
    simpl in |- *.
    ipso (disjoin (refl Kleene3.unknown), _).
  - leibniz &a1, &e2 in |- *.
    match &v2' with | true | unknown | false end.
    + match &v1' with | true | unknown | false end; simpl in |- *;
        ipso (disjoin _, (refl Kleene3.true)).
    + simpl in |- *.
      ipso (disjoin (refl Kleene3.unknown), _).
    + simpl in |- *.
      ipso (disjoin (refl Kleene3.unknown), _).
  - leibniz &e1, &a2 in |- *.
    match &v1' with | true | unknown | false end.
    + simpl in |- *.
      ipso (disjoin _, (refl Kleene3.true)).
    + simpl in |- *.
      ipso (disjoin (refl Kleene3.unknown), _).
    + simpl in |- *.
      ipso (disjoin (refl Kleene3.unknown), _).
  - leibniz &e1, &e2 in |- *.
    ipso (disjoin _, (refl (&v1' || &v2'))).
Qed.

(* Kleene3.Strong.Law.information.monotonicity.implication *)
Theorem implication
  : forall {v1 : Kleene3} {v1' : Kleene3} {v2 : Kleene3} {v2' : Kleene3},
      v1 [= v1' -> v2 [= v2' -> implies v1 v2 [= implies v1' v2'.
Proof.
  intros v1 v1' v2 v2' h1 h2.
  simpl implies in |- *.
  ipso
    (information.monotonicity.disjunction (Kleene3.Law.information.monotonicity.negation &h1) &h2).
Qed.

End monotonicity. (* Kleene3.Strong.Law.information.monotonicity *)

End information. (* Kleene3.Strong.Law.information *)

Module all. (* Kleene3.Strong.Law.all *)

Module truth. (* Kleene3.Strong.Law.all.truth *)

(* Kleene3.Strong.Law.all.truth.specification *)
Theorem specification
  : forall (l : List Kleene3),
      all l = Kleene3.true <-> List.All (fun (v : Kleene3) . v = Kleene3.true) l.
Proof.
  intros l.
  match &l with | Nil | Cons v (l' by IH) end per List.induction.
  - divide et impera; intro h.
    + ipso I.
    + quod idem est.
  - let proof c := conjunction.truth.specification &v (all &l').
    divide et impera.
    + intro e.
      match (modus aequans &c, &e) : Conjunction with | introduction a b end.
      ipso (conjoin &a, (modus aequans &IH, &b)).
    + intro h.
      match &h : Conjunction with | introduction a b end.
      ipso (modus aequans &c, (conjoin &a, (modus aequans &IH, &b))).
Qed.

End truth. (* Kleene3.Strong.Law.all.truth *)

Module falsity. (* Kleene3.Strong.Law.all.falsity *)

(* A [false] decides the conjunction of a list, whatever the other values are. *)
(* Kleene3.Strong.Law.all.falsity.specification *)
Theorem specification
  : forall (l : List Kleene3),
      all l = Kleene3.false <-> List.Any (fun (v : Kleene3) . v = Kleene3.false) l.
Proof.
  intros l.
  match &l with | Nil | Cons v (l' by IH) end per List.induction.
  - divide et impera; intro h.
    + ex &h quodlibet.
    + ex &h quodlibet.
  - let proof c := conjunction.falsity.specification &v (all &l').
    divide et impera.
    + intro e.
      match (modus aequans &c, &e) : Disjunction with
      | introduction_left a | introduction_right b
      end.
      * disj &a, _.
      * ipso (disjoin _, (modus aequans &IH, &b)).
    + intro h.
      match &h : Disjunction with | introduction_left a | introduction_right b end.
      * ipso (modus aequans &c, (disjoin &a, _)).
      * ipso (modus aequans &c, (disjoin _, (modus aequans &IH, &b))).
Qed.

End falsity. (* Kleene3.Strong.Law.all.falsity *)

Module distributivity. (* Kleene3.Strong.Law.all.distributivity *)

Module over. (* Kleene3.Strong.Law.all.distributivity.over *)

(* Kleene3.Strong.Law.all.distributivity.over.concatenation *)
Theorem concatenation
  : forall (l1 : List Kleene3) (l2 : List Kleene3), all (l1 ++ l2) = all l1 && all l2.
Proof.
  intros l1 l2.
  let proof m
    : Monoid and Kleene3.true
    := {| Monoid.semigroup := {| Semi.Group.associativity := {| Associative.associativity := conjunction.associativity |} |}
     ; Monoid.identity  := conjunction.identity |}.
  ipso (List.Law.summation.concatenation (M := &m) (fun (v : Kleene3) . v) &l1 &l2).
Qed.

End over. (* Kleene3.Strong.Law.all.distributivity.over *)

End distributivity. (* Kleene3.Strong.Law.all.distributivity *)

Module De. (* Kleene3.Strong.Law.all.De *)

(* Kleene3.Strong.Law.all.De.Morgan *)
Theorem Morgan : forall (l : List Kleene3), ! (all l) = any (List.map Kleene3.negate l).
Proof.
  intros l.
  match &l with | Nil | Cons v (l' by IH) end per List.induction.
  - quod idem est.
  - let proof c := negation.De.Morgan.conjunction &v (all &l').
    leibniz &IH in &c.
    ipso &c.
Qed.

End De. (* Kleene3.Strong.Law.all.De *)

(* Kleene3.Strong.Law.all.conversion *)
Theorem conversion
  : forall (l : List Bool),
      Kleene3.convert.from.bool (List.summation Bool.and Bool.true (fun (b : Bool) . b) l)
      = all (List.map Kleene3.convert.from.bool l).
Proof.
  intros l.
  match &l with | Nil | Cons b (l' by IH) end per List.induction.
  - quod idem est.
  - let proof c
      := conversion.conjunction &b (List.summation Bool.and Bool.true (fun (b : Bool) . b) &l').
    leibniz &IH in &c.
    ipso &c.
Qed.

Module information. (* Kleene3.Strong.Law.all.information *)

(* Kleene3.Strong.Law.all.information.monotonicity *)
Theorem monotonicity
  : forall {X : Type} (f : X -> Kleene3) (g : X -> Kleene3) (l : List X),
      List.All (fun (x : X) . f x [= g x) l -> all (List.map f l) [= all (List.map g l).
Proof.
  intros X f g l.
  match &l with | Nil | Cons x (l' by IH) end per List.induction.
  - intro h.
    ipso (Kleene3.Law.information.reflexivity Kleene3.true).
  - intro h.
    match &h : Conjunction with | introduction a b end.
    ipso (information.monotonicity.conjunction &a (&IH &b)).
Qed.

End information. (* Kleene3.Strong.Law.all.information *)

End all. (* Kleene3.Strong.Law.all *)

Module any. (* Kleene3.Strong.Law.any *)

Module truth. (* Kleene3.Strong.Law.any.truth *)

(* A [true] decides the disjunction of a list, whatever the other values are. *)
(* Kleene3.Strong.Law.any.truth.specification *)
Theorem specification
  : forall (l : List Kleene3),
      any l = Kleene3.true <-> List.Any (fun (v : Kleene3) . v = Kleene3.true) l.
Proof.
  intros l.
  match &l with | Nil | Cons v (l' by IH) end per List.induction.
  - divide et impera; intro h.
    + ex &h quodlibet.
    + ex &h quodlibet.
  - let proof c := disjunction.truth.specification &v (any &l').
    divide et impera.
    + intro e.
      match (modus aequans &c, &e) : Disjunction with
      | introduction_left a | introduction_right b
      end.
      * disj &a, _.
      * ipso (disjoin _, (modus aequans &IH, &b)).
    + intro h.
      match &h : Disjunction with | introduction_left a | introduction_right b end.
      * ipso (modus aequans &c, (disjoin &a, _)).
      * ipso (modus aequans &c, (disjoin _, (modus aequans &IH, &b))).
Qed.

End truth. (* Kleene3.Strong.Law.any.truth *)

Module falsity. (* Kleene3.Strong.Law.any.falsity *)

(* Kleene3.Strong.Law.any.falsity.specification *)
Theorem specification
  : forall (l : List Kleene3),
      any l = Kleene3.false <-> List.All (fun (v : Kleene3) . v = Kleene3.false) l.
Proof.
  intros l.
  match &l with | Nil | Cons v (l' by IH) end per List.induction.
  - divide et impera; intro h.
    + ipso I.
    + quod idem est.
  - let proof c := disjunction.falsity.specification &v (any &l').
    divide et impera.
    + intro e.
      match (modus aequans &c, &e) : Conjunction with | introduction a b end.
      ipso (conjoin &a, (modus aequans &IH, &b)).
    + intro h.
      match &h : Conjunction with | introduction a b end.
      ipso (modus aequans &c, (conjoin &a, (modus aequans &IH, &b))).
Qed.

End falsity. (* Kleene3.Strong.Law.any.falsity *)

Module distributivity. (* Kleene3.Strong.Law.any.distributivity *)

Module over. (* Kleene3.Strong.Law.any.distributivity.over *)

(* Kleene3.Strong.Law.any.distributivity.over.concatenation *)
Theorem concatenation
  : forall (l1 : List Kleene3) (l2 : List Kleene3), any (l1 ++ l2) = any l1 || any l2.
Proof.
  intros l1 l2.
  let proof m
    : Monoid or Kleene3.false
    := {| Monoid.semigroup := {| Semi.Group.associativity := {| Associative.associativity := disjunction.associativity |} |}
     ; Monoid.identity  := disjunction.identity |}.
  ipso (List.Law.summation.concatenation (M := &m) (fun (v : Kleene3) . v) &l1 &l2).
Qed.

End over. (* Kleene3.Strong.Law.any.distributivity.over *)

End distributivity. (* Kleene3.Strong.Law.any.distributivity *)

Module De. (* Kleene3.Strong.Law.any.De *)

(* Kleene3.Strong.Law.any.De.Morgan *)
Theorem Morgan : forall (l : List Kleene3), ! (any l) = all (List.map Kleene3.negate l).
Proof.
  intros l.
  match &l with | Nil | Cons v (l' by IH) end per List.induction.
  - quod idem est.
  - let proof c := negation.De.Morgan.disjunction &v (any &l').
    leibniz &IH in &c.
    ipso &c.
Qed.

End De. (* Kleene3.Strong.Law.any.De *)

(* Kleene3.Strong.Law.any.conversion *)
Theorem conversion
  : forall (l : List Bool),
      Kleene3.convert.from.bool (List.summation Bool.or Bool.false (fun (b : Bool) . b) l)
      = any (List.map Kleene3.convert.from.bool l).
Proof.
  intros l.
  match &l with | Nil | Cons b (l' by IH) end per List.induction.
  - quod idem est.
  - let proof c
      := conversion.disjunction &b (List.summation Bool.or Bool.false (fun (b : Bool) . b) &l').
    leibniz &IH in &c.
    ipso &c.
Qed.

Module information. (* Kleene3.Strong.Law.any.information *)

(* Kleene3.Strong.Law.any.information.monotonicity *)
Theorem monotonicity
  : forall {X : Type} (f : X -> Kleene3) (g : X -> Kleene3) (l : List X),
      List.All (fun (x : X) . f x [= g x) l -> any (List.map f l) [= any (List.map g l).
Proof.
  intros X f g l.
  match &l with | Nil | Cons x (l' by IH) end per List.induction.
  - intro h.
    ipso (Kleene3.Law.information.reflexivity Kleene3.false).
  - intro h.
    match &h : Conjunction with | introduction a b end.
    ipso (information.monotonicity.disjunction &a (&IH &b)).
Qed.

End information. (* Kleene3.Strong.Law.any.information *)

End any. (* Kleene3.Strong.Law.any *)

End Law. (* Kleene3.Strong.Law *)

End Strong. (* Kleene3.Strong *)

End Kleene3. (* Kleene3 *)

Export (notations) Kleene3.Strong.

Instance Kleene3_strong_and_monoid
  : Monoid Kleene3.Strong.and Kleene3.true :=
  {| Monoid.semigroup      :=
      {| Semi.Group.associativity := {| Associative.associativity := Kleene3.Strong.Law.conjunction.associativity |} |}
   ; Monoid.identity       := Kleene3.Strong.Law.conjunction.identity |}.

Instance Kleene3_strong_or_monoid
  : Monoid Kleene3.Strong.or Kleene3.false :=
  {| Monoid.semigroup      :=
      {| Semi.Group.associativity := {| Associative.associativity := Kleene3.Strong.Law.disjunction.associativity |} |}
   ; Monoid.identity       := Kleene3.Strong.Law.disjunction.identity |}.

Instance Kleene3_strong_and_commutative
  : Commutative Kleene3.Strong.and :=
  {| Commutative.commutativity := Kleene3.Strong.Law.conjunction.commutativity |}.

Instance Kleene3_strong_or_commutative
  : Commutative Kleene3.Strong.or :=
  {| Commutative.commutativity := Kleene3.Strong.Law.disjunction.commutativity |}.

Instance Kleene3_strong_and_idempotent
  : Idempotent Kleene3.Strong.and :=
  {| Idempotent.idempotence := Kleene3.Strong.Law.conjunction.idempotence |}.

Instance Kleene3_strong_or_idempotent
  : Idempotent Kleene3.Strong.or :=
  {| Idempotent.idempotence := Kleene3.Strong.Law.disjunction.idempotence |}.

Instance Kleene3_strong_and_or_absorptive
  : Absorptive Kleene3.Strong.and Kleene3.Strong.or :=
  {| Absorptive.absorptivity := Kleene3.Strong.Law.absorptivity |}.
