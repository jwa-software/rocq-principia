(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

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

Module negation. (* Kleene3.Strong.negation *)

Module De. (* Kleene3.Strong.negation.De *)

Module Morgan. (* Kleene3.Strong.negation.De.Morgan *)

(* Kleene3.Strong.negation.De.Morgan.conjunction *)
Theorem conjunction
  : forall (v1 : Kleene3) (v2 : Kleene3), ! (v1 && v2) = ! v1 || ! v2.
Proof.
  intros v1 v2.
  match v1 with | | | end; match v2 with | | | end; quod idem est.
Qed.

(* Kleene3.Strong.negation.De.Morgan.disjunction *)
Theorem disjunction
  : forall (v1 : Kleene3) (v2 : Kleene3), ! (v1 || v2) = ! v1 && ! v2.
Proof.
  intros v1 v2.
  match v1 with | | | end; match v2 with | | | end; quod idem est.
Qed.

End Morgan. (* Kleene3.Strong.negation.De.Morgan *)

End De. (* Kleene3.Strong.negation.De *)

(* [v1 && ! v1] can only be either [false] or [unknown], and [v2 || ! v2]
 * can only be either [true] or [unknown]; therefore the first is never
 * above the second in the truth order.
 *)
(* Kleene3.Strong.negation.Kleene *)
Theorem Kleene : forall (v1 : Kleene3) (v2 : Kleene3), v1 && ! v1 <= v2 || ! v2.
Proof.
  intros v1 v2.
  match &v1 with | | | end; match &v2 with | | | end; simpl (_ <= _) in |- *;
    simpl in |- *;
    try [ipso (disjoin _, I) | ipso (disjoin (refl Kleene3.unknown), _)].
Qed.

End negation. (* Kleene3.Strong.negation *)

Module conjunction. (* Kleene3.Strong.conjunction *)

(* Kleene3.Strong.conjunction.associativity *)
Theorem associativity
  : forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      (v1 && v2) && v3 = v1 && (v2 && v3).
Proof.
  intros v1 v2 v3.
  match v1 with | | | end; match v2 with | | | end; match v3 with | | | end; quod idem est.
Qed.

(* Kleene3.Strong.conjunction.commutativity *)
Theorem commutativity
  : forall (v1 : Kleene3) (v2 : Kleene3), v1 && v2 = v2 && v1.
Proof.
  intros v1 v2.
  match v1 with | | | end; match v2 with | | | end; quod idem est.
Qed.

(* Kleene3.Strong.conjunction.identity *)
Theorem identity
  : forall (v : Kleene3), (Kleene3.true && v = v) /\ (v && Kleene3.true = v).
Proof.
  intros v.
  divide et impera.
  - quod idem est.
  - leibniz (conjunction.commutativity v Kleene3.true) in |- *.
    quod idem est.
Qed.

(* Kleene3.Strong.conjunction.idempotence *)
Theorem idempotence : forall (v : Kleene3), v && v = v.
Proof.
  intros v.
  match v with | | | end; quod idem est.
Qed.

(* Kleene3.Strong.conjunction.absorption *)
Theorem absorption
  : forall (v1 : Kleene3) (v2 : Kleene3), v1 && (v1 || v2) = v1.
Proof.
  intros v1 v2.
  match v1 with | | | end; match v2 with | | | end; quod idem est.
Qed.

Module left. (* Kleene3.Strong.conjunction.left *)

Module distributivity. (* Kleene3.Strong.conjunction.left.distributivity *)

Module over. (* Kleene3.Strong.conjunction.left.distributivity.over *)

(* Kleene3.Strong.conjunction.left.distributivity.over.disjunction *)
Theorem disjunction
  : forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      v1 && (v2 || v3) = (v1 && v2) || (v1 && v3).
Proof.
  intros v1 v2 v3.
  match v1 with | | | end; match v2 with | | | end; match v3 with | | | end; quod idem est.
Qed.

End over. (* Kleene3.Strong.conjunction.left.distributivity.over *)

End distributivity. (* Kleene3.Strong.conjunction.left.distributivity *)

End left. (* Kleene3.Strong.conjunction.left *)

Module right. (* Kleene3.Strong.conjunction.right *)

Module distributivity. (* Kleene3.Strong.conjunction.right.distributivity *)

Module over. (* Kleene3.Strong.conjunction.right.distributivity.over *)

(* Kleene3.Strong.conjunction.right.distributivity.over.disjunction *)
Theorem disjunction
  : forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      (v2 || v3) && v1 = (v2 && v1) || (v3 && v1).
Proof.
  intros v1 v2 v3.
  match v1 with | | | end; match v2 with | | | end; match v3 with | | | end; quod idem est.
Qed.

End over. (* Kleene3.Strong.conjunction.right.distributivity.over *)

End distributivity. (* Kleene3.Strong.conjunction.right.distributivity *)

End right. (* Kleene3.Strong.conjunction.right *)

Module distributivity. (* Kleene3.Strong.conjunction.distributivity *)

Module over. (* Kleene3.Strong.conjunction.distributivity.over *)

(* Kleene3.Strong.conjunction.distributivity.over.disjunction *)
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

End over. (* Kleene3.Strong.conjunction.distributivity.over *)

End distributivity. (* Kleene3.Strong.conjunction.distributivity *)

(* Kleene3.Strong.conjunction.minimum *)
Theorem minimum
  : forall (v1 : Kleene3) (v2 : Kleene3), v1 && v2 = Ordered.min Kleene3.compare v1 v2.
Proof.
  intros v1 v2.
  simpl Ordered.min in |- *.
  match &v1 with | | | end; match &v2 with | | | end; quod idem est.
Qed.

Module truth. (* Kleene3.Strong.conjunction.truth *)

(* [true && v2] and [false && v2] reduce by themselves, so only [unknown]
 * is split on [v2].
 *)
(* Kleene3.Strong.conjunction.truth.specification *)
Theorem specification
  : forall (v1 : Kleene3) (v2 : Kleene3),
      v1 && v2 = Kleene3.true <-> v1 = Kleene3.true /\ v2 = Kleene3.true.
Proof.
  intros v1 v2.
  match v1 with | | | end.
  - simpl in |- *.
    divide et impera.
    + intro e.
      ipso (conjoin (refl Kleene3.true), &e).
    + intro h.
      match &h with | _ e end.
      ipso &e.
  - match v2 with | | | end; simpl in |- *; divide et impera.
    + intro e.
      ex e quodlibet.
    + intro h.
      match h with | e _ end.
      ex e quodlibet.
    + intro e.
      ex e quodlibet.
    + intro h.
      match h with | e _ end.
      ex e quodlibet.
    + intro e.
      ex e quodlibet.
    + intro h.
      match h with | e _ end.
      ex e quodlibet.
  - simpl in |- *.
    divide et impera.
    + intro e.
      ex e quodlibet.
    + intro h.
      match h with | e _ end.
      ex e quodlibet.
Qed.

End truth. (* Kleene3.Strong.conjunction.truth *)

Module falsity. (* Kleene3.Strong.conjunction.falsity *)

(* Kleene3.Strong.conjunction.falsity.specification *)
Theorem specification
  : forall (v1 : Kleene3) (v2 : Kleene3),
      v1 && v2 = Kleene3.false <-> v1 = Kleene3.false \/ v2 = Kleene3.false.
Proof.
  intros v1 v2.
  match &v1 with | | | end.
  - simpl in |- *.
    divide et impera.
    + intro e.
      ipso (disjoin _, &e).
    + intro h.
      match &h with | e | e end.
      * ex &e quodlibet.
      * ipso &e.
  - match &v2 with | | | end; simpl in |- *; divide et impera.
    + intro e.
      ex &e quodlibet.
    + intro h.
      match &h with | e | e end; ex &e quodlibet.
    + intro e.
      ex &e quodlibet.
    + intro h.
      match &h with | e | e end; ex &e quodlibet.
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

End falsity. (* Kleene3.Strong.conjunction.falsity *)

End conjunction. (* Kleene3.Strong.conjunction *)

Module disjunction. (* Kleene3.Strong.disjunction *)

(* Kleene3.Strong.disjunction.associativity *)
Theorem associativity
  : forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      (v1 || v2) || v3 = v1 || (v2 || v3).
Proof.
  intros v1 v2 v3.
  match v1 with | | | end; match v2 with | | | end; match v3 with | | | end; quod idem est.
Qed.

(* Kleene3.Strong.disjunction.commutativity *)
Theorem commutativity
  : forall (v1 : Kleene3) (v2 : Kleene3), v1 || v2 = v2 || v1.
Proof.
  intros v1 v2.
  match v1 with | | | end; match v2 with | | | end; quod idem est.
Qed.

(* Kleene3.Strong.disjunction.identity *)
Theorem identity
  : forall (v : Kleene3), (Kleene3.false || v = v) /\ (v || Kleene3.false = v).
Proof.
  intros v.
  divide et impera.
  - quod idem est.
  - leibniz (disjunction.commutativity v Kleene3.false) in |- *.
    quod idem est.
Qed.

(* Kleene3.Strong.disjunction.idempotence *)
Theorem idempotence : forall (v : Kleene3), v || v = v.
Proof.
  intros v.
  match v with | | | end; quod idem est.
Qed.

(* Kleene3.Strong.disjunction.absorption *)
Theorem absorption
  : forall (v1 : Kleene3) (v2 : Kleene3), v1 || (v1 && v2) = v1.
Proof.
  intros v1 v2.
  match v1 with | | | end; match v2 with | | | end; quod idem est.
Qed.

Module left. (* Kleene3.Strong.disjunction.left *)

Module distributivity. (* Kleene3.Strong.disjunction.left.distributivity *)

Module over. (* Kleene3.Strong.disjunction.left.distributivity.over *)

(* Kleene3.Strong.disjunction.left.distributivity.over.conjunction *)
Theorem conjunction
  : forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      v1 || (v2 && v3) = (v1 || v2) && (v1 || v3).
Proof.
  intros v1 v2 v3.
  match v1 with | | | end; match v2 with | | | end; match v3 with | | | end; quod idem est.
Qed.

End over. (* Kleene3.Strong.disjunction.left.distributivity.over *)

End distributivity. (* Kleene3.Strong.disjunction.left.distributivity *)

End left. (* Kleene3.Strong.disjunction.left *)

Module right. (* Kleene3.Strong.disjunction.right *)

Module distributivity. (* Kleene3.Strong.disjunction.right.distributivity *)

Module over. (* Kleene3.Strong.disjunction.right.distributivity.over *)

(* Kleene3.Strong.disjunction.right.distributivity.over.conjunction *)
Theorem conjunction
  : forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      (v2 && v3) || v1 = (v2 || v1) && (v3 || v1).
Proof.
  intros v1 v2 v3.
  match v1 with | | | end; match v2 with | | | end; match v3 with | | | end; quod idem est.
Qed.

End over. (* Kleene3.Strong.disjunction.right.distributivity.over *)

End distributivity. (* Kleene3.Strong.disjunction.right.distributivity *)

End right. (* Kleene3.Strong.disjunction.right *)

Module distributivity. (* Kleene3.Strong.disjunction.distributivity *)

Module over. (* Kleene3.Strong.disjunction.distributivity.over *)

(* Kleene3.Strong.disjunction.distributivity.over.conjunction *)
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

End over. (* Kleene3.Strong.disjunction.distributivity.over *)

End distributivity. (* Kleene3.Strong.disjunction.distributivity *)

(* Kleene3.Strong.disjunction.maximum *)
Theorem maximum
  : forall (v1 : Kleene3) (v2 : Kleene3), v1 || v2 = Ordered.max Kleene3.compare v1 v2.
Proof.
  intros v1 v2.
  simpl Ordered.max in |- *.
  match &v1 with | | | end; match &v2 with | | | end; quod idem est.
Qed.

Module truth. (* Kleene3.Strong.disjunction.truth *)

(* [true || v2] and [false || v2] reduce by themselves, so only [unknown]
 * is split on [v2].
 *)
(* Kleene3.Strong.disjunction.truth.specification *)
Theorem specification
  : forall (v1 : Kleene3) (v2 : Kleene3),
      v1 || v2 = Kleene3.true <-> v1 = Kleene3.true \/ v2 = Kleene3.true.
Proof.
  intros v1 v2.
  match &v1 with | | | end.
  - simpl in |- *.
    divide et impera.
    + intro e.
      ipso (disjoin (refl Kleene3.true), _).
    + intro h.
      quod idem est.
  - match &v2 with | | | end; simpl in |- *; divide et impera.
    + intro e.
      ipso (disjoin _, (refl Kleene3.true)).
    + intro h.
      quod idem est.
    + intro e.
      ex &e quodlibet.
    + intro h.
      match &h with | e | e end; ex &e quodlibet.
    + intro e.
      ex &e quodlibet.
    + intro h.
      match &h with | e | e end; ex &e quodlibet.
  - simpl in |- *.
    divide et impera.
    + intro e.
      ipso (disjoin _, &e).
    + intro h.
      match &h with | e | e end.
      * ex &e quodlibet.
      * ipso &e.
Qed.

End truth. (* Kleene3.Strong.disjunction.truth *)

Module falsity. (* Kleene3.Strong.disjunction.falsity *)

(* Kleene3.Strong.disjunction.falsity.specification *)
Theorem specification
  : forall (v1 : Kleene3) (v2 : Kleene3),
      v1 || v2 = Kleene3.false <-> v1 = Kleene3.false /\ v2 = Kleene3.false.
Proof.
  intros v1 v2.
  match &v1 with | | | end.
  - simpl in |- *.
    divide et impera.
    + intro e.
      ex &e quodlibet.
    + intro h.
      match &h with | e _ end.
      ex &e quodlibet.
  - match &v2 with | | | end; simpl in |- *; divide et impera.
    + intro e.
      ex &e quodlibet.
    + intro h.
      match &h with | e _ end.
      ex &e quodlibet.
    + intro e.
      ex &e quodlibet.
    + intro h.
      match &h with | e _ end.
      ex &e quodlibet.
    + intro e.
      ex &e quodlibet.
    + intro h.
      match &h with | e _ end.
      ex &e quodlibet.
  - simpl in |- *.
    divide et impera.
    + intro e.
      ipso (conjoin (refl Kleene3.false), &e).
    + intro h.
      match &h with | _ e end.
      ipso &e.
Qed.

End falsity. (* Kleene3.Strong.disjunction.falsity *)

End disjunction. (* Kleene3.Strong.disjunction *)

Module implication. (* Kleene3.Strong.implication *)

(* Kleene3.Strong.implication.contraposition *)
Theorem contraposition
  : forall (v1 : Kleene3) (v2 : Kleene3), implies v1 v2 = implies (! v2) (! v1).
Proof.
  intros v1 v2.
  simpl implies in |- *.
  match v1 with | | | end; match v2 with | | | end; quod idem est.
Qed.

End implication. (* Kleene3.Strong.implication *)

Module conversion. (* Kleene3.Strong.conversion *)

(* Kleene3.Strong.conversion.conjunction *)
Theorem conjunction
  : forall (b1 : Bool) (b2 : Bool),
      Kleene3.convert.from.bool (Bool.and b1 b2)
      = Kleene3.convert.from.bool b1 && Kleene3.convert.from.bool b2.
Proof.
  intros b1 b2.
  match b1 with | | end; match b2 with | | end; quod idem est.
Qed.

(* Kleene3.Strong.conversion.disjunction *)
Theorem disjunction
  : forall (b1 : Bool) (b2 : Bool),
      Kleene3.convert.from.bool (Bool.or b1 b2)
      = Kleene3.convert.from.bool b1 || Kleene3.convert.from.bool b2.
Proof.
  intros b1 b2.
  match b1 with | | end; match b2 with | | end; quod idem est.
Qed.

(* Kleene3.Strong.conversion.implication *)
Theorem implication
  : forall (b1 : Bool) (b2 : Bool),
      Kleene3.convert.from.bool (Bool.or (Bool.negate b1) b2)
      = implies (Kleene3.convert.from.bool b1) (Kleene3.convert.from.bool b2).
Proof.
  intros b1 b2.
  simpl implies in |- *.
  match b1 with | | end; match b2 with | | end; quod idem est.
Qed.

End conversion. (* Kleene3.Strong.conversion *)

Module testing. (* Kleene3.Strong.testing *)

Module truth. (* Kleene3.Strong.testing.truth *)

(* Kleene3.Strong.testing.truth.conjunction *)
Theorem conjunction
  : forall (v1 : Kleene3) (v2 : Kleene3),
      Kleene3.test.true (v1 && v2) = Bool.and (Kleene3.test.true v1) (Kleene3.test.true v2).
Proof.
  intros v1 v2.
  match &v1 with | | | end; match &v2 with | | | end; quod idem est.
Qed.

(* Kleene3.Strong.testing.truth.disjunction *)
Theorem disjunction
  : forall (v1 : Kleene3) (v2 : Kleene3),
      Kleene3.test.true (v1 || v2) = Bool.or (Kleene3.test.true v1) (Kleene3.test.true v2).
Proof.
  intros v1 v2.
  match &v1 with | | | end; match &v2 with | | | end; quod idem est.
Qed.

End truth. (* Kleene3.Strong.testing.truth *)

Module falsity. (* Kleene3.Strong.testing.falsity *)

(* Kleene3.Strong.testing.falsity.conjunction *)
Theorem conjunction
  : forall (v1 : Kleene3) (v2 : Kleene3),
      Kleene3.test.not.false (v1 && v2)
      = Bool.and (Kleene3.test.not.false v1) (Kleene3.test.not.false v2).
Proof.
  intros v1 v2.
  match &v1 with | | | end; match &v2 with | | | end; quod idem est.
Qed.

(* Kleene3.Strong.testing.falsity.disjunction *)
Theorem disjunction
  : forall (v1 : Kleene3) (v2 : Kleene3),
      Kleene3.test.not.false (v1 || v2)
      = Bool.or (Kleene3.test.not.false v1) (Kleene3.test.not.false v2).
Proof.
  intros v1 v2.
  match &v1 with | | | end; match &v2 with | | | end; quod idem est.
Qed.

End falsity. (* Kleene3.Strong.testing.falsity *)

End testing. (* Kleene3.Strong.testing *)

Module information. (* Kleene3.Strong.information *)

Module monotonicity. (* Kleene3.Strong.information.monotonicity *)

(* Kleene3.Strong.information.monotonicity.conjunction *)
Theorem conjunction
  : forall {v1 : Kleene3} {v1' : Kleene3} {v2 : Kleene3} {v2' : Kleene3},
      v1 [= v1' -> v2 [= v2' -> v1 && v2 [= v1' && v2'.
Proof.
  intros v1 v1' v2 v2' h1 h2.
  simpl (_ [= _) in &h1, &h2 |- *.
  match &h1 with | a1 | e1 end; match &h2 with | a2 | e2 end.
  - leibniz &a1, &a2 in |- *.
    simpl in |- *.
    ipso (disjoin (refl Kleene3.unknown), _).
  - leibniz &a1, &e2 in |- *.
    match &v2' with | | | end.
    + simpl in |- *.
      ipso (disjoin (refl Kleene3.unknown), _).
    + simpl in |- *.
      ipso (disjoin (refl Kleene3.unknown), _).
    + match &v1' with | | | end; simpl in |- *; ipso (disjoin _, (refl Kleene3.false)).
  - leibniz &e1, &a2 in |- *.
    match &v1' with | | | end.
    + simpl in |- *.
      ipso (disjoin (refl Kleene3.unknown), _).
    + simpl in |- *.
      ipso (disjoin (refl Kleene3.unknown), _).
    + simpl in |- *.
      ipso (disjoin _, (refl Kleene3.false)).
  - leibniz &e1, &e2 in |- *.
    ipso (disjoin _, (refl (&v1' && &v2'))).
Qed.

(* Kleene3.Strong.information.monotonicity.disjunction *)
Theorem disjunction
  : forall {v1 : Kleene3} {v1' : Kleene3} {v2 : Kleene3} {v2' : Kleene3},
      v1 [= v1' -> v2 [= v2' -> v1 || v2 [= v1' || v2'.
Proof.
  intros v1 v1' v2 v2' h1 h2.
  simpl (_ [= _) in &h1, &h2 |- *.
  match &h1 with | a1 | e1 end; match &h2 with | a2 | e2 end.
  - leibniz &a1, &a2 in |- *.
    simpl in |- *.
    ipso (disjoin (refl Kleene3.unknown), _).
  - leibniz &a1, &e2 in |- *.
    match &v2' with | | | end.
    + match &v1' with | | | end; simpl in |- *; ipso (disjoin _, (refl Kleene3.true)).
    + simpl in |- *.
      ipso (disjoin (refl Kleene3.unknown), _).
    + simpl in |- *.
      ipso (disjoin (refl Kleene3.unknown), _).
  - leibniz &e1, &a2 in |- *.
    match &v1' with | | | end.
    + simpl in |- *.
      ipso (disjoin _, (refl Kleene3.true)).
    + simpl in |- *.
      ipso (disjoin (refl Kleene3.unknown), _).
    + simpl in |- *.
      ipso (disjoin (refl Kleene3.unknown), _).
  - leibniz &e1, &e2 in |- *.
    ipso (disjoin _, (refl (&v1' || &v2'))).
Qed.

(* Kleene3.Strong.information.monotonicity.implication *)
Theorem implication
  : forall {v1 : Kleene3} {v1' : Kleene3} {v2 : Kleene3} {v2' : Kleene3},
      v1 [= v1' -> v2 [= v2' -> implies v1 v2 [= implies v1' v2'.
Proof.
  intros v1 v1' v2 v2' h1 h2.
  simpl implies in |- *.
  ipso
    (information.monotonicity.disjunction (Kleene3.information.monotonicity.negation &h1) &h2).
Qed.

End monotonicity. (* Kleene3.Strong.information.monotonicity *)

End information. (* Kleene3.Strong.information *)

Module all. (* Kleene3.Strong.all *)

Module truth. (* Kleene3.Strong.all.truth *)

(* Kleene3.Strong.all.truth.specification *)
Theorem specification
  : forall (l : List Kleene3),
      all l = Kleene3.true <-> List.All (fun (v : Kleene3) . v = Kleene3.true) l.
Proof.
  intros l.
  match &l with | | v l' by IH end per List.induction.
  - divide et impera; intro h.
    + ipso I.
    + quod idem est.
  - let proof c := conjunction.truth.specification &v (all &l').
    divide et impera.
    + intro e.
      match (modus aequans &c, &e) with | a b end.
      ipso (conjoin &a, (modus aequans &IH, &b)).
    + intro h.
      match &h with | a b end.
      ipso (modus aequans &c, (conjoin &a, (modus aequans &IH, &b))).
Qed.

End truth. (* Kleene3.Strong.all.truth *)

Module falsity. (* Kleene3.Strong.all.falsity *)

(* A [false] decides the conjunction of a list, whatever the other values are. *)
(* Kleene3.Strong.all.falsity.specification *)
Theorem specification
  : forall (l : List Kleene3),
      all l = Kleene3.false <-> List.Any (fun (v : Kleene3) . v = Kleene3.false) l.
Proof.
  intros l.
  match &l with | | v l' by IH end per List.induction.
  - divide et impera; intro h.
    + ex &h quodlibet.
    + ex &h quodlibet.
  - let proof c := conjunction.falsity.specification &v (all &l').
    divide et impera.
    + intro e.
      match (modus aequans &c, &e) with | a | b end.
      * ipso (disjoin &a, _).
      * ipso (disjoin _, (modus aequans &IH, &b)).
    + intro h.
      match &h with | a | b end.
      * ipso (modus aequans &c, (disjoin &a, _)).
      * ipso (modus aequans &c, (disjoin _, (modus aequans &IH, &b))).
Qed.

End falsity. (* Kleene3.Strong.all.falsity *)

Module distributivity. (* Kleene3.Strong.all.distributivity *)

Module over. (* Kleene3.Strong.all.distributivity.over *)

(* Kleene3.Strong.all.distributivity.over.concatenation *)
Theorem concatenation
  : forall (l1 : List Kleene3) (l2 : List Kleene3), all (l1 ++ l2) = all l1 && all l2.
Proof.
  intros l1 l2.
  let proof m : Monoid and Kleene3.true :=
    {| Monoid.semigroup := {| Semi.Group.associativity := conjunction.associativity |}
     ; Monoid.identity  := conjunction.identity |}.
  ipso (List.summation.concatenation (M := &m) (fun (v : Kleene3) . v) &l1 &l2).
Qed.

End over. (* Kleene3.Strong.all.distributivity.over *)

End distributivity. (* Kleene3.Strong.all.distributivity *)

Module De. (* Kleene3.Strong.all.De *)

(* Kleene3.Strong.all.De.Morgan *)
Theorem Morgan : forall (l : List Kleene3), ! (all l) = any (List.map Kleene3.negate l).
Proof.
  intros l.
  match &l with | | v l' by IH end per List.induction.
  - quod idem est.
  - let proof c := negation.De.Morgan.conjunction &v (all &l').
    leibniz &IH in &c.
    ipso &c.
Qed.

End De. (* Kleene3.Strong.all.De *)

(* Kleene3.Strong.all.conversion *)
Theorem conversion
  : forall (l : List Bool),
      Kleene3.convert.from.bool (List.summation Bool.and Bool.true (fun (b : Bool) . b) l)
      = all (List.map Kleene3.convert.from.bool l).
Proof.
  intros l.
  match &l with | | b l' by IH end per List.induction.
  - quod idem est.
  - let proof c :=
      conversion.conjunction &b (List.summation Bool.and Bool.true (fun (b : Bool) . b) &l').
    leibniz &IH in &c.
    ipso &c.
Qed.

Module information. (* Kleene3.Strong.all.information *)

(* Kleene3.Strong.all.information.monotonicity *)
Theorem monotonicity
  : forall {X : Type} (f : X -> Kleene3) (g : X -> Kleene3) (l : List X),
      List.All (fun (x : X) . f x [= g x) l -> all (List.map f l) [= all (List.map g l).
Proof.
  intros X f g l.
  match &l with | | x l' by IH end per List.induction.
  - intro h.
    ipso (Kleene3.information.reflexivity Kleene3.true).
  - intro h.
    match &h with | a b end.
    ipso (information.monotonicity.conjunction &a (&IH &b)).
Qed.

End information. (* Kleene3.Strong.all.information *)

End all. (* Kleene3.Strong.all *)

Module any. (* Kleene3.Strong.any *)

Module truth. (* Kleene3.Strong.any.truth *)

(* A [true] decides the disjunction of a list, whatever the other values are. *)
(* Kleene3.Strong.any.truth.specification *)
Theorem specification
  : forall (l : List Kleene3),
      any l = Kleene3.true <-> List.Any (fun (v : Kleene3) . v = Kleene3.true) l.
Proof.
  intros l.
  match &l with | | v l' by IH end per List.induction.
  - divide et impera; intro h.
    + ex &h quodlibet.
    + ex &h quodlibet.
  - let proof c := disjunction.truth.specification &v (any &l').
    divide et impera.
    + intro e.
      match (modus aequans &c, &e) with | a | b end.
      * ipso (disjoin &a, _).
      * ipso (disjoin _, (modus aequans &IH, &b)).
    + intro h.
      match &h with | a | b end.
      * ipso (modus aequans &c, (disjoin &a, _)).
      * ipso (modus aequans &c, (disjoin _, (modus aequans &IH, &b))).
Qed.

End truth. (* Kleene3.Strong.any.truth *)

Module falsity. (* Kleene3.Strong.any.falsity *)

(* Kleene3.Strong.any.falsity.specification *)
Theorem specification
  : forall (l : List Kleene3),
      any l = Kleene3.false <-> List.All (fun (v : Kleene3) . v = Kleene3.false) l.
Proof.
  intros l.
  match &l with | | v l' by IH end per List.induction.
  - divide et impera; intro h.
    + ipso I.
    + quod idem est.
  - let proof c := disjunction.falsity.specification &v (any &l').
    divide et impera.
    + intro e.
      match (modus aequans &c, &e) with | a b end.
      ipso (conjoin &a, (modus aequans &IH, &b)).
    + intro h.
      match &h with | a b end.
      ipso (modus aequans &c, (conjoin &a, (modus aequans &IH, &b))).
Qed.

End falsity. (* Kleene3.Strong.any.falsity *)

Module distributivity. (* Kleene3.Strong.any.distributivity *)

Module over. (* Kleene3.Strong.any.distributivity.over *)

(* Kleene3.Strong.any.distributivity.over.concatenation *)
Theorem concatenation
  : forall (l1 : List Kleene3) (l2 : List Kleene3), any (l1 ++ l2) = any l1 || any l2.
Proof.
  intros l1 l2.
  let proof m : Monoid or Kleene3.false :=
    {| Monoid.semigroup := {| Semi.Group.associativity := disjunction.associativity |}
     ; Monoid.identity  := disjunction.identity |}.
  ipso (List.summation.concatenation (M := &m) (fun (v : Kleene3) . v) &l1 &l2).
Qed.

End over. (* Kleene3.Strong.any.distributivity.over *)

End distributivity. (* Kleene3.Strong.any.distributivity *)

Module De. (* Kleene3.Strong.any.De *)

(* Kleene3.Strong.any.De.Morgan *)
Theorem Morgan : forall (l : List Kleene3), ! (any l) = all (List.map Kleene3.negate l).
Proof.
  intros l.
  match &l with | | v l' by IH end per List.induction.
  - quod idem est.
  - let proof c := negation.De.Morgan.disjunction &v (any &l').
    leibniz &IH in &c.
    ipso &c.
Qed.

End De. (* Kleene3.Strong.any.De *)

(* Kleene3.Strong.any.conversion *)
Theorem conversion
  : forall (l : List Bool),
      Kleene3.convert.from.bool (List.summation Bool.or Bool.false (fun (b : Bool) . b) l)
      = any (List.map Kleene3.convert.from.bool l).
Proof.
  intros l.
  match &l with | | b l' by IH end per List.induction.
  - quod idem est.
  - let proof c :=
      conversion.disjunction &b (List.summation Bool.or Bool.false (fun (b : Bool) . b) &l').
    leibniz &IH in &c.
    ipso &c.
Qed.

Module information. (* Kleene3.Strong.any.information *)

(* Kleene3.Strong.any.information.monotonicity *)
Theorem monotonicity
  : forall {X : Type} (f : X -> Kleene3) (g : X -> Kleene3) (l : List X),
      List.All (fun (x : X) . f x [= g x) l -> any (List.map f l) [= any (List.map g l).
Proof.
  intros X f g l.
  match &l with | | x l' by IH end per List.induction.
  - intro h.
    ipso (Kleene3.information.reflexivity Kleene3.false).
  - intro h.
    match &h with | a b end.
    ipso (information.monotonicity.disjunction &a (&IH &b)).
Qed.

End information. (* Kleene3.Strong.any.information *)

End any. (* Kleene3.Strong.any *)

End Strong. (* Kleene3.Strong *)

End Kleene3. (* Kleene3 *)

Export (notations) Kleene3.Strong.

Instance Kleene3_strong_and_monoid
  : Monoid Kleene3.Strong.and Kleene3.true :=
  {| Monoid.semigroup      :=
      {| Semi.Group.associativity := Kleene3.Strong.conjunction.associativity |}
   ; Monoid.identity       := Kleene3.Strong.conjunction.identity |}.

Instance Kleene3_strong_or_monoid
  : Monoid Kleene3.Strong.or Kleene3.false :=
  {| Monoid.semigroup      :=
      {| Semi.Group.associativity := Kleene3.Strong.disjunction.associativity |}
   ; Monoid.identity       := Kleene3.Strong.disjunction.identity |}.

Instance Kleene3_strong_and_commutative
  : Commutative Kleene3.Strong.and :=
  {| Commutative.commutativity := Kleene3.Strong.conjunction.commutativity |}.

Instance Kleene3_strong_or_commutative
  : Commutative Kleene3.Strong.or :=
  {| Commutative.commutativity := Kleene3.Strong.disjunction.commutativity |}.

Instance Kleene3_strong_and_idempotent
  : Idempotent Kleene3.Strong.and :=
  {| Idempotent.idempotence := Kleene3.Strong.conjunction.idempotence |}.

Instance Kleene3_strong_or_idempotent
  : Idempotent Kleene3.Strong.or :=
  {| Idempotent.idempotence := Kleene3.Strong.disjunction.idempotence |}.
