(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Commutative.
From Principia Require Import Algebra.Idempotent.
From Principia Require Import Algebra.Monoid.
From Principia Require Import Algebra.Semi.Group.
From Principia Require Import Core.All.
From Principia Require Import Relation.Lattice.
From Principia Require Import Relation.Order.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Ordered.

Local Unset Elimination Schemes.

(* Kleene's strong three-valued logic. *)
Module Kleene3. (* Kleene3 *)

(* The constructors in the truth order, from the greatest to the least:
 * [and] takes the lesser of its arguments and [or] the greater.
 *)
(* Kleene3.T *)
Inductive T : Type :=
  | true    : T
  | unknown : T
  | false   : T.

Abbreviation Kleene3 := T.

(* Kleene3.negate *)
(* [Kleene3 -> Kleene3] *)
Definition negate := fun (v : Kleene3) .
  match v with
  | true    => false
  | unknown => unknown
  | false   => true
  end.

Notation "! v" := (negate v) (only parsing)
  : principia_kleene3_scope.

(* Kleene3.and *)
(* [Kleene3 -> Kleene3 -> Kleene3] *)
Definition and := fun (v1 : Kleene3) (v2 : Kleene3) .
  match v1 with
  | true    => v2
  | unknown =>
      match v2 with
      | true    => unknown
      | unknown => unknown
      | false   => false
      end
  | false   => false
  end.

Notation "v1 && v2" := (and v1 v2) (only parsing)
  : principia_kleene3_scope.

(* Kleene3.or *)
(* [Kleene3 -> Kleene3 -> Kleene3] *)
Definition or := fun (v1 : Kleene3) (v2 : Kleene3) .
  match v1 with
  | true    => true
  | unknown =>
      match v2 with
      | true    => true
      | unknown => unknown
      | false   => unknown
      end
  | false   => v2
  end.

Notation "v1 || v2" := (or v1 v2) (only parsing)
  : principia_kleene3_scope.

Local Open Scope principia_kleene3_scope.

(* Kleene's implication, [! v1 || v2]: [implies unknown unknown] is
 * [unknown], not [true], since neither side is known.
 *)
(* Kleene3.implies *)
(* [Kleene3 -> Kleene3 -> Kleene3] *)
Definition implies := fun (v1 : Kleene3) (v2 : Kleene3) . ! v1 || v2.

Module convert. (* Kleene3.convert *)

Module into. (* Kleene3.convert.into *)

(* The decision, when the value is known: the partial inverse of
 * [convert.from.bool].
 *)
(* Kleene3.convert.into.bool *)
(* [Kleene3 -> Option Bool] *)
Definition bool := fun (v : Kleene3) .
  match v with
  | true    => Some Bool.true
  | unknown => None
  | false   => Some Bool.false
  end.

End into. (* Kleene3.convert.into *)

Module from. (* Kleene3.convert.from *)

(* The known values, [Bool.true] to [true] and [Bool.false] to [false]. *)
(* Kleene3.convert.from.bool *)
(* [Bool -> Kleene3] *)
Definition bool := fun (b : Bool) .
  match b with
  | Bool.true  => true
  | Bool.false => false
  end.

End from. (* Kleene3.convert.from *)

End convert. (* Kleene3.convert *)

(* The constructors are qualified here, since past [test.true] a bare [true]
 * in a pattern would bind a variable.
 *)
Module test. (* Kleene3.test *)

(* Kleene3.test.true *)
(* [Kleene3 -> Bool] *)
Definition true := fun (v : Kleene3) .
  match v with
  | Kleene3.true    => Bool.true
  | Kleene3.unknown => Bool.false
  | Kleene3.false   => Bool.false
  end.

Module not. (* Kleene3.test.not *)

(* Kleene3.test.not.false *)
(* [Kleene3 -> Bool] *)
Definition false := fun (v : Kleene3) .
  match v with
  | Kleene3.true    => Bool.true
  | Kleene3.unknown => Bool.true
  | Kleene3.false   => Bool.false
  end.

End not. (* Kleene3.test.not *)

End test. (* Kleene3.test *)

(* The truth order, [false] below [unknown] below [true], read as the answer
 * of a three-way comparison.
 *)
(* Kleene3.compare *)
(* [Kleene3 -> Kleene3 -> Comparison] *)
Definition compare := fun (v1 : Kleene3) (v2 : Kleene3) .
  match v1 with
  | true    =>
      match v2 with
      | true    => Comparison.Equal
      | unknown => Comparison.Greater
      | false   => Comparison.Greater
      end
  | unknown =>
      match v2 with
      | true    => Comparison.Less
      | unknown => Comparison.Equal
      | false   => Comparison.Greater
      end
  | false   =>
      match v2 with
      | true    => Comparison.Less
      | unknown => Comparison.Less
      | false   => Comparison.Equal
      end
  end.

(* [Kleene3 -> Kleene3 -> Bool] *)
Abbreviation equal_to := (Ordered.equal_to compare).

(* [Kleene3 -> Kleene3 -> Bool] *)
Abbreviation less_than_or_equal_to := (Ordered.less_than_or_equal_to compare).

(* [Kleene3 -> Kleene3 -> Bool] *)
Abbreviation less_than := (Ordered.less_than compare).

(* [Kleene3 -> Kleene3 -> Bool] *)
Abbreviation greater_than_or_equal_to := (Ordered.greater_than_or_equal_to compare).

(* [Kleene3 -> Kleene3 -> Bool] *)
Abbreviation greater_than := (Ordered.greater_than compare).

(* [Kleene3 -> Kleene3 -> Kleene3] *)
Abbreviation min := (Ordered.min compare).

(* [Kleene3 -> Kleene3 -> Kleene3] *)
Abbreviation max := (Ordered.max compare).

(* The strict truth order, [false < unknown < true]. *)
(* Kleene3.TruthLessThan *)
(* [Kleene3 -> Kleene3 -> Prop] *)
Definition TruthLessThan := fun (v1 : Kleene3) (v2 : Kleene3) .
  match v1 with
  | true    => Falsum
  | unknown =>
      match v2 with
      | true    => Verum
      | unknown => Falsum
      | false   => Falsum
      end
  | false   =>
      match v2 with
      | true    => Verum
      | unknown => Verum
      | false   => Falsum
      end
  end.

Notation "v1 < v2" := (TruthLessThan v1 v2) (only parsing)
  : principia_kleene3_scope.

(* The truth order, [false <= unknown <= true]. *)
(* Kleene3.TruthLessThanOrEqualTo *)
(* [Kleene3 -> Kleene3 -> Prop] *)
Definition TruthLessThanOrEqualTo := Closure.Reflexive TruthLessThan.

Notation "v1 <= v2" := (TruthLessThanOrEqualTo v1 v2) (only parsing)
  : principia_kleene3_scope.

Notation "v1 > v2" := (TruthLessThan v2 v1) (only parsing)
  : principia_kleene3_scope.
Notation "v1 >= v2" := (TruthLessThanOrEqualTo v2 v1) (only parsing)
  : principia_kleene3_scope.

Notation "'(<)'" := TruthLessThan (only parsing)
  : principia_kleene3_scope.
Notation "'(<=)'" := TruthLessThanOrEqualTo (only parsing)
  : principia_kleene3_scope.

(* The information order: [unknown] lies below the two known values, which
 * are not comparable, so the order is not total.
 *)
(* Kleene3.InformationLessThanOrEqualTo *)
(* [Kleene3 -> Kleene3 -> Prop] *)
Definition InformationLessThanOrEqualTo := fun (v1 : Kleene3) (v2 : Kleene3) .
  v1 = unknown \/ v1 = v2.

Notation "v1 [= v2" := (InformationLessThanOrEqualTo v1 v2) (only parsing)
  : principia_kleene3_scope.

Module negation. (* Kleene3.negation *)

(* Kleene3.negation.involution *)
Theorem involution : forall (v : Kleene3), ! ! v = v.
Proof.
  intros v.
  match v with | | | end; quod idem est.
Qed.

Module De. (* Kleene3.negation.De *)

Module Morgan. (* Kleene3.negation.De.Morgan *)

(* Kleene3.negation.De.Morgan.conjunction *)
Theorem conjunction
  : forall (v1 : Kleene3) (v2 : Kleene3), ! (v1 && v2) = ! v1 || ! v2.
Proof.
  intros v1 v2.
  match v1 with | | | end; match v2 with | | | end; quod idem est.
Qed.

(* Kleene3.negation.De.Morgan.disjunction *)
Theorem disjunction
  : forall (v1 : Kleene3) (v2 : Kleene3), ! (v1 || v2) = ! v1 && ! v2.
Proof.
  intros v1 v2.
  match v1 with | | | end; match v2 with | | | end; quod idem est.
Qed.

End Morgan. (* Kleene3.negation.De.Morgan *)

End De. (* Kleene3.negation.De *)

(* [v1 && ! v1] can only be either [false] or [unknown], and [v2 || ! v2]
 * can only be either [true] or [unknown]; therefore the first is never
 * above the second in the truth order.
 *)
(* Kleene3.negation.Kleene *)
Theorem Kleene : forall (v1 : Kleene3) (v2 : Kleene3), v1 && ! v1 <= v2 || ! v2.
Proof.
  intros v1 v2.
  match &v1 with | | | end; match &v2 with | | | end; simpl (_ <= _) in |- *;
    simpl in |- *.
  - ipso (disjoin _, I).
  - ipso (disjoin _, I).
  - ipso (disjoin _, I).
  - ipso (disjoin _, I).
  - ipso (disjoin (refl unknown), _).
  - ipso (disjoin _, I).
  - ipso (disjoin _, I).
  - ipso (disjoin _, I).
  - ipso (disjoin _, I).
Qed.

Module truth. (* Kleene3.negation.truth *)

(* Kleene3.negation.truth.specification *)
Theorem specification : forall (v : Kleene3), ! v = true <-> v = false.
Proof.
  intros v.
  match &v with | | | end; simpl in |- *; divide et impera; intro e.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - quod idem est.
  - quod idem est.
Qed.

End truth. (* Kleene3.negation.truth *)

Module falsity. (* Kleene3.negation.falsity *)

(* Kleene3.negation.falsity.specification *)
Theorem specification : forall (v : Kleene3), ! v = false <-> v = true.
Proof.
  intros v.
  match &v with | | | end; simpl in |- *; divide et impera; intro e.
  - quod idem est.
  - quod idem est.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - ex &e quodlibet.
Qed.

End falsity. (* Kleene3.negation.falsity *)

Module unknown. (* Kleene3.negation.unknown *)

(* Kleene3.negation.unknown.specification *)
Theorem specification : forall (v : Kleene3), ! v = unknown <-> v = unknown.
Proof.
  intros v.
  match &v with | | | end; simpl in |- *; divide et impera; intro e.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - quod idem est.
  - quod idem est.
  - ex &e quodlibet.
  - ex &e quodlibet.
Qed.

End unknown. (* Kleene3.negation.unknown *)

End negation. (* Kleene3.negation *)

Module conjunction. (* Kleene3.conjunction *)

(* Kleene3.conjunction.associativity *)
Theorem associativity
  : forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      (v1 && v2) && v3 = v1 && (v2 && v3).
Proof.
  intros v1 v2 v3.
  match v1 with | | | end;
    match v2 with | | | end;
    match v3 with | | | end;
    quod idem est.
Qed.

(* Kleene3.conjunction.commutativity *)
Theorem commutativity
  : forall (v1 : Kleene3) (v2 : Kleene3), v1 && v2 = v2 && v1.
Proof.
  intros v1 v2.
  match v1 with | | | end; match v2 with | | | end; quod idem est.
Qed.

(* Kleene3.conjunction.identity *)
Theorem identity
  : forall (v : Kleene3), (true && v = v) /\ (v && true = v).
Proof.
  intros v.
  divide et impera.
  - quod idem est.
  - leibniz (conjunction.commutativity v true) in |- *.
    quod idem est.
Qed.

(* Kleene3.conjunction.idempotence *)
Theorem idempotence : forall (v : Kleene3), v && v = v.
Proof.
  intros v.
  match v with | | | end; quod idem est.
Qed.

(* Kleene3.conjunction.absorption *)
Theorem absorption
  : forall (v1 : Kleene3) (v2 : Kleene3), v1 && (v1 || v2) = v1.
Proof.
  intros v1 v2.
  match v1 with | | | end; match v2 with | | | end; quod idem est.
Qed.

Module left. (* Kleene3.conjunction.left *)

Module distributivity. (* Kleene3.conjunction.left.distributivity *)

Module over. (* Kleene3.conjunction.left.distributivity.over *)

(* Kleene3.conjunction.left.distributivity.over.disjunction *)
Theorem disjunction
  : forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      v1 && (v2 || v3) = (v1 && v2) || (v1 && v3).
Proof.
  intros v1 v2 v3.
  match v1 with | | | end;
    match v2 with | | | end;
    match v3 with | | | end;
    quod idem est.
Qed.

End over. (* Kleene3.conjunction.left.distributivity.over *)

End distributivity. (* Kleene3.conjunction.left.distributivity *)

End left. (* Kleene3.conjunction.left *)

Module right. (* Kleene3.conjunction.right *)

Module distributivity. (* Kleene3.conjunction.right.distributivity *)

Module over. (* Kleene3.conjunction.right.distributivity.over *)

(* Kleene3.conjunction.right.distributivity.over.disjunction *)
Theorem disjunction
  : forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      (v2 || v3) && v1 = (v2 && v1) || (v3 && v1).
Proof.
  intros v1 v2 v3.
  match v1 with | | | end;
    match v2 with | | | end;
    match v3 with | | | end;
    quod idem est.
Qed.

End over. (* Kleene3.conjunction.right.distributivity.over *)

End distributivity. (* Kleene3.conjunction.right.distributivity *)

End right. (* Kleene3.conjunction.right *)

Module distributivity. (* Kleene3.conjunction.distributivity *)

Module over. (* Kleene3.conjunction.distributivity.over *)

(* Kleene3.conjunction.distributivity.over.disjunction *)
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

End over. (* Kleene3.conjunction.distributivity.over *)

End distributivity. (* Kleene3.conjunction.distributivity *)

(* Kleene3.conjunction.minimum *)
Theorem minimum
  : forall (v1 : Kleene3) (v2 : Kleene3), v1 && v2 = Ordered.min compare v1 v2.
Proof.
  intros v1 v2.
  simpl Ordered.min in |- *.
  match &v1 with | | | end; match &v2 with | | | end; quod idem est.
Qed.

Module truth. (* Kleene3.conjunction.truth *)

(* [true && v2] and [false && v2] reduce by themselves, so only [unknown]
 * is split on [v2].
 *)
(* Kleene3.conjunction.truth.specification *)
Theorem specification
  : forall (v1 : Kleene3) (v2 : Kleene3), v1 && v2 = true <-> v1 = true /\ v2 = true.
Proof.
  intros v1 v2.
  match &v1 with | | | end.
  - simpl in |- *.
    divide et impera.
    + intro e.
      ipso (conjoin (refl true), &e).
    + intro h.
      match &h with | _ e end.
      ipso &e.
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
      ex &e quodlibet.
    + intro h.
      match &h with | e _ end.
      ex &e quodlibet.
Qed.

End truth. (* Kleene3.conjunction.truth *)

Module falsity. (* Kleene3.conjunction.falsity *)

(* Kleene3.conjunction.falsity.specification *)
Theorem specification
  : forall (v1 : Kleene3) (v2 : Kleene3), v1 && v2 = false <-> v1 = false \/ v2 = false.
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
      ipso (disjoin _, (refl false)).
    + intro h.
      quod idem est.
  - simpl in |- *.
    divide et impera.
    + intro e.
      ipso (disjoin (refl false), _).
    + intro h.
      quod idem est.
Qed.

End falsity. (* Kleene3.conjunction.falsity *)

End conjunction. (* Kleene3.conjunction *)

Module disjunction. (* Kleene3.disjunction *)

(* Kleene3.disjunction.associativity *)
Theorem associativity
  : forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      (v1 || v2) || v3 = v1 || (v2 || v3).
Proof.
  intros v1 v2 v3.
  match v1 with | | | end;
    match v2 with | | | end;
    match v3 with | | | end;
    quod idem est.
Qed.

(* Kleene3.disjunction.commutativity *)
Theorem commutativity
  : forall (v1 : Kleene3) (v2 : Kleene3), v1 || v2 = v2 || v1.
Proof.
  intros v1 v2.
  match v1 with | | | end; match v2 with | | | end; quod idem est.
Qed.

(* Kleene3.disjunction.identity *)
Theorem identity
  : forall (v : Kleene3), (false || v = v) /\ (v || false = v).
Proof.
  intros v.
  divide et impera.
  - quod idem est.
  - leibniz (disjunction.commutativity v false) in |- *.
    quod idem est.
Qed.

(* Kleene3.disjunction.idempotence *)
Theorem idempotence : forall (v : Kleene3), v || v = v.
Proof.
  intros v.
  match v with | | | end; quod idem est.
Qed.

(* Kleene3.disjunction.absorption *)
Theorem absorption
  : forall (v1 : Kleene3) (v2 : Kleene3), v1 || (v1 && v2) = v1.
Proof.
  intros v1 v2.
  match v1 with | | | end; match v2 with | | | end; quod idem est.
Qed.

Module left. (* Kleene3.disjunction.left *)

Module distributivity. (* Kleene3.disjunction.left.distributivity *)

Module over. (* Kleene3.disjunction.left.distributivity.over *)

(* Kleene3.disjunction.left.distributivity.over.conjunction *)
Theorem conjunction
  : forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      v1 || (v2 && v3) = (v1 || v2) && (v1 || v3).
Proof.
  intros v1 v2 v3.
  match v1 with | | | end;
    match v2 with | | | end;
    match v3 with | | | end;
    quod idem est.
Qed.

End over. (* Kleene3.disjunction.left.distributivity.over *)

End distributivity. (* Kleene3.disjunction.left.distributivity *)

End left. (* Kleene3.disjunction.left *)

Module right. (* Kleene3.disjunction.right *)

Module distributivity. (* Kleene3.disjunction.right.distributivity *)

Module over. (* Kleene3.disjunction.right.distributivity.over *)

(* Kleene3.disjunction.right.distributivity.over.conjunction *)
Theorem conjunction
  : forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      (v2 && v3) || v1 = (v2 || v1) && (v3 || v1).
Proof.
  intros v1 v2 v3.
  match v1 with | | | end;
    match v2 with | | | end;
    match v3 with | | | end;
    quod idem est.
Qed.

End over. (* Kleene3.disjunction.right.distributivity.over *)

End distributivity. (* Kleene3.disjunction.right.distributivity *)

End right. (* Kleene3.disjunction.right *)

Module distributivity. (* Kleene3.disjunction.distributivity *)

Module over. (* Kleene3.disjunction.distributivity.over *)

(* Kleene3.disjunction.distributivity.over.conjunction *)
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

End over. (* Kleene3.disjunction.distributivity.over *)

End distributivity. (* Kleene3.disjunction.distributivity *)

(* Kleene3.disjunction.maximum *)
Theorem maximum
  : forall (v1 : Kleene3) (v2 : Kleene3), v1 || v2 = Ordered.max compare v1 v2.
Proof.
  intros v1 v2.
  simpl Ordered.max in |- *.
  match &v1 with | | | end; match &v2 with | | | end; quod idem est.
Qed.

Module truth. (* Kleene3.disjunction.truth *)

(* [true || v2] and [false || v2] reduce by themselves, so only [unknown]
 * is split on [v2].
 *)
(* Kleene3.disjunction.truth.specification *)
Theorem specification
  : forall (v1 : Kleene3) (v2 : Kleene3), v1 || v2 = true <-> v1 = true \/ v2 = true.
Proof.
  intros v1 v2.
  match &v1 with | | | end.
  - simpl in |- *.
    divide et impera.
    + intro e.
      ipso (disjoin (refl true), _).
    + intro h.
      quod idem est.
  - match &v2 with | | | end; simpl in |- *; divide et impera.
    + intro e.
      ipso (disjoin _, (refl true)).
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

End truth. (* Kleene3.disjunction.truth *)

Module falsity. (* Kleene3.disjunction.falsity *)

(* Kleene3.disjunction.falsity.specification *)
Theorem specification
  : forall (v1 : Kleene3) (v2 : Kleene3), v1 || v2 = false <-> v1 = false /\ v2 = false.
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
      ipso (conjoin (refl false), &e).
    + intro h.
      match &h with | _ e end.
      ipso &e.
Qed.

End falsity. (* Kleene3.disjunction.falsity *)

End disjunction. (* Kleene3.disjunction *)

Module implication. (* Kleene3.implication *)

(* Kleene3.implication.contraposition *)
Theorem contraposition
  : forall (v1 : Kleene3) (v2 : Kleene3), implies v1 v2 = implies (! v2) (! v1).
Proof.
  intros v1 v2.
  simpl implies in |- *.
  match v1 with | | | end; match v2 with | | | end; quod idem est.
Qed.

End implication. (* Kleene3.implication *)

Module conversion. (* Kleene3.conversion *)

(* Kleene3.conversion.injectivity *)
Theorem injectivity : forall {b1 : Bool} {b2 : Bool}, convert.from.bool b1 = convert.from.bool b2 -> b1 = b2.
Proof.
  intros b1 b2 e.
  match b1 with | | end; match b2 with | | end.
  - quod idem est.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - quod idem est.
Qed.

(* Kleene3.conversion.exclusion *)
Theorem exclusion : forall (b : Bool), ~ (convert.from.bool b = unknown).
Proof.
  intros b.
  simpl (~ _) in |- *.
  intro e.
  match b with | | end; ex &e quodlibet.
Qed.

(* Kleene3.conversion.negation *)
Theorem negation : forall (b : Bool), convert.from.bool (Bool.negate b) = ! convert.from.bool b.
Proof.
  intros b.
  match b with | | end; quod idem est.
Qed.

(* Kleene3.conversion.conjunction *)
Theorem conjunction
  : forall (b1 : Bool) (b2 : Bool),
      convert.from.bool (Bool.and b1 b2) = convert.from.bool b1 && convert.from.bool b2.
Proof.
  intros b1 b2.
  match b1 with | | end; match b2 with | | end; quod idem est.
Qed.

(* Kleene3.conversion.disjunction *)
Theorem disjunction
  : forall (b1 : Bool) (b2 : Bool),
      convert.from.bool (Bool.or b1 b2) = convert.from.bool b1 || convert.from.bool b2.
Proof.
  intros b1 b2.
  match b1 with | | end; match b2 with | | end; quod idem est.
Qed.

(* Kleene3.conversion.implication *)
Theorem implication
  : forall (b1 : Bool) (b2 : Bool),
      convert.from.bool (Bool.or (Bool.negate b1) b2) = implies (convert.from.bool b1) (convert.from.bool b2).
Proof.
  intros b1 b2.
  simpl implies in |- *.
  match b1 with | | end; match b2 with | | end; quod idem est.
Qed.

Module truth. (* Kleene3.conversion.truth *)

(* Kleene3.conversion.truth.specification *)
Theorem specification : forall (b : Bool), convert.from.bool b = true <-> b = Bool.true.
Proof.
  intros b.
  match &b with | | end; simpl in |- *; divide et impera; intro e.
  - quod idem est.
  - quod idem est.
  - ex &e quodlibet.
  - ex &e quodlibet.
Qed.

End truth. (* Kleene3.conversion.truth *)

Module falsity. (* Kleene3.conversion.falsity *)

(* Kleene3.conversion.falsity.specification *)
Theorem specification : forall (b : Bool), convert.from.bool b = false <-> b = Bool.false.
Proof.
  intros b.
  match &b with | | end; simpl in |- *; divide et impera; intro e.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - quod idem est.
  - quod idem est.
Qed.

End falsity. (* Kleene3.conversion.falsity *)

(* Kleene3.conversion.retraction *)
Theorem retraction : forall (b : Bool), convert.into.bool (convert.from.bool b) = Some b.
Proof.
  intros b.
  match &b with | | end; quod idem est.
Qed.

(* A known [v] gives its decision, which [convert.from.bool] puts back; the
 * other way is [retraction].
 *)
(* Kleene3.conversion.inversion *)
Theorem inversion
  : forall (v : Kleene3) (b : Bool), convert.into.bool v = Some b <-> v = convert.from.bool b.
Proof.
  intros v b.
  divide et impera.
  - intro e.
    match &v with | | | end.
    + simpl in &e.
      leibniz <- (Option.some.injectivity &e) in |- *.
      quod idem est.
    + ex &e quodlibet.
    + simpl in &e.
      leibniz <- (Option.some.injectivity &e) in |- *.
      quod idem est.
  - intro e.
    leibniz &e in |- *.
    ipso (conversion.retraction &b).
Qed.

Module unknown. (* Kleene3.conversion.unknown *)

(* Kleene3.conversion.unknown.specification *)
Theorem specification : forall (v : Kleene3), convert.into.bool v = None <-> v = unknown.
Proof.
  intros v.
  match &v with | | | end; simpl in |- *; divide et impera; intro e.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - quod idem est.
  - quod idem est.
  - ex &e quodlibet.
  - ex &e quodlibet.
Qed.

End unknown. (* Kleene3.conversion.unknown *)

End conversion. (* Kleene3.conversion *)

Module testing. (* Kleene3.testing *)

Module truth. (* Kleene3.testing.truth *)

(* Kleene3.testing.truth.specification *)
Theorem specification : forall (v : Kleene3), test.true v = Bool.true <-> v = true.
Proof.
  intros v.
  match &v with | | | end; simpl in |- *; divide et impera; intro e.
  - quod idem est.
  - quod idem est.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - ex &e quodlibet.
Qed.

(* Kleene3.testing.truth.conversion *)
Theorem conversion : forall (b : Bool), test.true (convert.from.bool b) = b.
Proof.
  intros b.
  match &b with | | end; quod idem est.
Qed.

(* Kleene3.testing.truth.conjunction *)
Theorem conjunction
  : forall (v1 : Kleene3) (v2 : Kleene3),
      test.true (v1 && v2) = Bool.and (test.true v1) (test.true v2).
Proof.
  intros v1 v2.
  match &v1 with | | | end; match &v2 with | | | end; quod idem est.
Qed.

(* Kleene3.testing.truth.disjunction *)
Theorem disjunction
  : forall (v1 : Kleene3) (v2 : Kleene3),
      test.true (v1 || v2) = Bool.or (test.true v1) (test.true v2).
Proof.
  intros v1 v2.
  match &v1 with | | | end; match &v2 with | | | end; quod idem est.
Qed.

(* Kleene3.testing.truth.negation *)
Theorem negation : forall (v : Kleene3), test.true (! v) = Bool.negate (test.not.false v).
Proof.
  intros v.
  match &v with | | | end; quod idem est.
Qed.

End truth. (* Kleene3.testing.truth *)

Module falsity. (* Kleene3.testing.falsity *)

(* Kleene3.testing.falsity.specification *)
Theorem specification : forall (v : Kleene3), test.not.false v = Bool.false <-> v = false.
Proof.
  intros v.
  match &v with | | | end; simpl in |- *; divide et impera; intro e.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - quod idem est.
  - quod idem est.
Qed.

(* Kleene3.testing.falsity.conversion *)
Theorem conversion : forall (b : Bool), test.not.false (convert.from.bool b) = b.
Proof.
  intros b.
  match &b with | | end; quod idem est.
Qed.

(* Kleene3.testing.falsity.conjunction *)
Theorem conjunction
  : forall (v1 : Kleene3) (v2 : Kleene3),
      test.not.false (v1 && v2) = Bool.and (test.not.false v1) (test.not.false v2).
Proof.
  intros v1 v2.
  match &v1 with | | | end; match &v2 with | | | end; quod idem est.
Qed.

(* Kleene3.testing.falsity.disjunction *)
Theorem disjunction
  : forall (v1 : Kleene3) (v2 : Kleene3),
      test.not.false (v1 || v2) = Bool.or (test.not.false v1) (test.not.false v2).
Proof.
  intros v1 v2.
  match &v1 with | | | end; match &v2 with | | | end; quod idem est.
Qed.

(* Kleene3.testing.falsity.negation *)
Theorem negation : forall (v : Kleene3), test.not.false (! v) = Bool.negate (test.true v).
Proof.
  intros v.
  match &v with | | | end; quod idem est.
Qed.

End falsity. (* Kleene3.testing.falsity *)

(* Kleene3.testing.weakening *)
Theorem weakening : forall (v : Kleene3), test.true v = Bool.true -> test.not.false v = Bool.true.
Proof.
  intros v e.
  match &v with | | | end.
  - quod idem est.
  - quod idem est.
  - ex &e quodlibet.
Qed.

(* Kleene3.testing.absorption *)
Theorem absorption
  : forall (v : Kleene3), Bool.and (test.not.false v) (test.true v) = test.true v.
Proof.
  intros v.
  match &v with | | | end; quod idem est.
Qed.

End testing. (* Kleene3.testing *)

Module truth. (* Kleene3.truth *)

Module strict. (* Kleene3.truth.strict *)

(* Kleene3.truth.strict.transitivity *)
Theorem transitivity
  : forall {v1 : Kleene3} {v2 : Kleene3} {v3 : Kleene3}, v1 < v2 -> v2 < v3 -> v1 < v3.
Proof.
  intros v1 v2 v3 h1 h2.
  match &v2 with | | | end.
  - ex &h2 quodlibet.
  - match &v1 with | | | end.
    + ex &h1 quodlibet.
    + ex &h1 quodlibet.
    + match &v3 with | | | end.
      * simpl in |- *.
        ipso I.
      * ex &h2 quodlibet.
      * ex &h2 quodlibet.
  - match &v1 with | | | end; ex &h1 quodlibet.
Qed.

End strict. (* Kleene3.truth.strict *)

(* Kleene3.truth.bottom *)
Theorem bottom : forall (v : Kleene3), false <= v.
Proof.
  intros v.
  simpl TruthLessThanOrEqualTo, Closure.Reflexive in |- *.
  match &v with | | | end; simpl in |- *.
  - ipso (disjoin _, I).
  - ipso (disjoin _, I).
  - ipso (disjoin (refl false), _).
Qed.

(* Kleene3.truth.top *)
Theorem top : forall (v : Kleene3), v <= true.
Proof.
  intros v.
  simpl TruthLessThanOrEqualTo, Closure.Reflexive in |- *.
  match &v with | | | end; simpl in |- *.
  - ipso (disjoin (refl true), _).
  - ipso (disjoin _, I).
  - ipso (disjoin _, I).
Qed.

End truth. (* Kleene3.truth *)

Module comparison. (* Kleene3.comparison *)

(* Nine cases in three shapes: [compare] answers [Equal] on the diagonal, [Less]
 * on the three pairs [TruthLessThan] holds of, and [Greater] on the other three.
 *)
(* Kleene3.comparison.specification *)
Theorem specification
  : forall (v1 : Kleene3) (v2 : Kleene3),
      (compare v1 v2 = Comparison.Less <-> v1 < v2) /\ (compare v1 v2 = Comparison.Equal <-> v1 = v2).
Proof.
  intros v1 v2.
  match &v1 with | | | end; match &v2 with | | | end; simpl in |- *;
    divide et impera; divide et impera; intro h.
  (* true, true *)
  - ex &h quodlibet.
  - ex &h quodlibet.
  - quod idem est.
  - quod idem est.
  (* true, unknown *)
  - ex &h quodlibet.
  - ex &h quodlibet.
  - ex &h quodlibet.
  - ex &h quodlibet.
  (* true, false *)
  - ex &h quodlibet.
  - ex &h quodlibet.
  - ex &h quodlibet.
  - ex &h quodlibet.
  (* unknown, true *)
  - ipso I.
  - quod idem est.
  - ex &h quodlibet.
  - ex &h quodlibet.
  (* unknown, unknown *)
  - ex &h quodlibet.
  - ex &h quodlibet.
  - quod idem est.
  - quod idem est.
  (* unknown, false *)
  - ex &h quodlibet.
  - ex &h quodlibet.
  - ex &h quodlibet.
  - ex &h quodlibet.
  (* false, true *)
  - ipso I.
  - quod idem est.
  - ex &h quodlibet.
  - ex &h quodlibet.
  (* false, unknown *)
  - ipso I.
  - quod idem est.
  - ex &h quodlibet.
  - ex &h quodlibet.
  (* false, false *)
  - ex &h quodlibet.
  - ex &h quodlibet.
  - quod idem est.
  - quod idem est.
Qed.

(* Kleene3.comparison.antisymmetry *)
Theorem antisymmetry
  : forall (v1 : Kleene3) (v2 : Kleene3), compare v1 v2 = Comparison.transpose (compare v2 v1).
Proof.
  intros v1 v2.
  match &v1 with | | | end; match &v2 with | | | end; quod idem est.
Qed.

End comparison. (* Kleene3.comparison *)

Instance Kleene3_ordered
  : Ordered compare (<) :=
  {| Ordered.transitivity := @truth.strict.transitivity
   ; Ordered.specification := comparison.specification
   ; Ordered.antisymmetry := comparison.antisymmetry |}.

Module information. (* Kleene3.information *)

(* Kleene3.information.reflexivity *)
Theorem reflexivity : forall (v : Kleene3), v [= v.
Proof.
  intros v.
  simpl (_ [= _) in |- *.
  ipso (disjoin _, (refl &v)).
Qed.

(* Kleene3.information.antisymmetry *)
Theorem antisymmetry : forall {v1 : Kleene3} {v2 : Kleene3}, v1 [= v2 -> v2 [= v1 -> v1 = v2.
Proof.
  intros v1 v2 h1 h2.
  simpl (_ [= _) in &h1, &h2.
  match &h1 with | a1 | e1 end.
  - match &h2 with | a2 | e2 end.
    + leibniz &a1, &a2 in |- *.
      quod idem est.
    + ipso &e2.
  - ipso &e1.
Qed.

(* Kleene3.information.transitivity *)
Theorem transitivity
  : forall {v1 : Kleene3} {v2 : Kleene3} {v3 : Kleene3}, v1 [= v2 -> v2 [= v3 -> v1 [= v3.
Proof.
  intros v1 v2 v3 h1 h2.
  simpl (_ [= _) in &h1, &h2 |- *.
  match &h1 with | a1 | e1 end.
  - ipso (disjoin &a1, _).
  - leibniz &e1 in |- *.
    ipso &h2.
Qed.

(* Kleene3.information.bottom *)
Theorem bottom : forall (v : Kleene3), unknown [= v.
Proof.
  intros v.
  simpl (_ [= _) in |- *.
  ipso (disjoin (refl unknown), _).
Qed.

(* Kleene3.information.incomparability *)
Theorem incomparability : ~ (true [= false) /\ ~ (false [= true).
Proof.
  divide et impera; simpl (~ _) in |- *; intro h; simpl (_ [= _) in &h;
    match &h with | e | e end; ex &e quodlibet.
Qed.

Module monotonicity. (* Kleene3.information.monotonicity *)

(* Kleene3.information.monotonicity.negation *)
Theorem negation : forall {v1 : Kleene3} {v2 : Kleene3}, v1 [= v2 -> ! v1 [= ! v2.
Proof.
  intros v1 v2 h.
  simpl (_ [= _) in &h |- *.
  match &h with | a | e end.
  - leibniz &a in |- *.
    simpl in |- *.
    ipso (disjoin (refl unknown), _).
  - leibniz &e in |- *.
    ipso (disjoin _, (refl (! &v2))).
Qed.

(* Kleene3.information.monotonicity.conjunction *)
Theorem conjunction
  : forall {v1 : Kleene3} {v1' : Kleene3} {v2 : Kleene3} {v2' : Kleene3},
      v1 [= v1' -> v2 [= v2' -> v1 && v2 [= v1' && v2'.
Proof.
  intros v1 v1' v2 v2' h1 h2.
  simpl (_ [= _) in &h1, &h2 |- *.
  match &h1 with | a1 | e1 end; match &h2 with | a2 | e2 end.
  - leibniz &a1, &a2 in |- *.
    simpl in |- *.
    ipso (disjoin (refl unknown), _).
  - leibniz &a1, &e2 in |- *.
    match &v2' with | | | end.
    + simpl in |- *.
      ipso (disjoin (refl unknown), _).
    + simpl in |- *.
      ipso (disjoin (refl unknown), _).
    + match &v1' with | | | end; simpl in |- *; ipso (disjoin _, (refl false)).
  - leibniz &e1, &a2 in |- *.
    match &v1' with | | | end.
    + simpl in |- *.
      ipso (disjoin (refl unknown), _).
    + simpl in |- *.
      ipso (disjoin (refl unknown), _).
    + simpl in |- *.
      ipso (disjoin _, (refl false)).
  - leibniz &e1, &e2 in |- *.
    ipso (disjoin _, (refl (&v1' && &v2'))).
Qed.

(* Kleene3.information.monotonicity.disjunction *)
Theorem disjunction
  : forall {v1 : Kleene3} {v1' : Kleene3} {v2 : Kleene3} {v2' : Kleene3},
      v1 [= v1' -> v2 [= v2' -> v1 || v2 [= v1' || v2'.
Proof.
  intros v1 v1' v2 v2' h1 h2.
  simpl (_ [= _) in &h1, &h2 |- *.
  match &h1 with | a1 | e1 end; match &h2 with | a2 | e2 end.
  - leibniz &a1, &a2 in |- *.
    simpl in |- *.
    ipso (disjoin (refl unknown), _).
  - leibniz &a1, &e2 in |- *.
    match &v2' with | | | end.
    + match &v1' with | | | end; simpl in |- *; ipso (disjoin _, (refl true)).
    + simpl in |- *.
      ipso (disjoin (refl unknown), _).
    + simpl in |- *.
      ipso (disjoin (refl unknown), _).
  - leibniz &e1, &a2 in |- *.
    match &v1' with | | | end.
    + simpl in |- *.
      ipso (disjoin _, (refl true)).
    + simpl in |- *.
      ipso (disjoin (refl unknown), _).
    + simpl in |- *.
      ipso (disjoin (refl unknown), _).
  - leibniz &e1, &e2 in |- *.
    ipso (disjoin _, (refl (&v1' || &v2'))).
Qed.

(* Kleene3.information.monotonicity.implication *)
Theorem implication
  : forall {v1 : Kleene3} {v1' : Kleene3} {v2 : Kleene3} {v2' : Kleene3},
      v1 [= v1' -> v2 [= v2' -> implies v1 v2 [= implies v1' v2'.
Proof.
  intros v1 v1' v2 v2' h1 h2.
  simpl implies in |- *.
  ipso
    (information.monotonicity.disjunction (information.monotonicity.negation &h1) &h2).
Qed.

End monotonicity. (* Kleene3.information.monotonicity *)

End information. (* Kleene3.information *)

End Kleene3. (* Kleene3 *)

Abbreviation Kleene3 := Kleene3.T.

Export (notations) Kleene3.

Existing Instance Kleene3.Kleene3_ordered.

Instance Kleene3_and_monoid
  : Monoid Kleene3.and Kleene3.true :=
  {| Monoid.semigroup      :=
      {| Semi.Group.associativity := Kleene3.conjunction.associativity |}
   ; Monoid.identity       := Kleene3.conjunction.identity |}.

Instance Kleene3_or_monoid
  : Monoid Kleene3.or Kleene3.false :=
  {| Monoid.semigroup      :=
      {| Semi.Group.associativity := Kleene3.disjunction.associativity |}
   ; Monoid.identity       := Kleene3.disjunction.identity |}.

Instance Kleene3_and_commutative
  : Commutative Kleene3.and :=
  {| Commutative.commutativity := Kleene3.conjunction.commutativity |}.

Instance Kleene3_or_commutative
  : Commutative Kleene3.or :=
  {| Commutative.commutativity := Kleene3.disjunction.commutativity |}.

Instance Kleene3_and_idempotent
  : Idempotent Kleene3.and :=
  {| Idempotent.idempotence := Kleene3.conjunction.idempotence |}.

Instance Kleene3_or_idempotent
  : Idempotent Kleene3.or :=
  {| Idempotent.idempotence := Kleene3.disjunction.idempotence |}.

Instance Kleene3_information_partial_order
  : Order.Partial Kleene3.InformationLessThanOrEqualTo :=
  {| Order.Partial.pre :=
      {| Order.Pre.reflexivity :=
          {| Reflexive.reflexivity := Kleene3.information.reflexivity |}
      ; Order.Pre.transitivity :=
          {| Transitive.transitivity := @Kleene3.information.transitivity |} |}
  ; Order.Partial.antisymmetry :=
      {| Antisymmetric.antisymmetry := @Kleene3.information.antisymmetry |} |}.

(* In the truth order [false] is below every value, and every value is below [true]. *)
#[export] Instance Kleene3_min_max_bounded_lattice
  : Lattice.Bounded (Closure.Reflexive Kleene3.TruthLessThan) Kleene3.min Kleene3.max
      Kleene3.false Kleene3.true :=
  {| Lattice.Bounded.below :=
      {| Lattice.Bounded.Below.lattice := Ordered_min_max_lattice
      ; Lattice.Bounded.Below.bottom := Kleene3.truth.bottom |}
  ; Lattice.Bounded.above :=
      {| Lattice.Bounded.Above.lattice := Ordered_min_max_lattice
      ; Lattice.Bounded.Above.top := Kleene3.truth.top |} |}.
