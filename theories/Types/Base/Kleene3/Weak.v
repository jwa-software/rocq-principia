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
From Principia Require Import Types.Base.Kleene3.Strong.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Implies.
From Principia Require Import Types.Typeclass.Not.
From Principia Require Import Types.Typeclass.Or.

Module Kleene3. (* Kleene3 *)

#[local]
Open Scope principia_kleene3_scope.
#[local]
Open Scope principia_list_scope.

(* Kleene's weak logic: an [unknown] argument makes the result [unknown],
 * whatever the other argument is.
 *)
Module Weak <: Kleene3.Logic. (* Kleene3.Weak *)

(* Kleene3.Weak.and *)
(* [Kleene3 -> Kleene3 -> Kleene3] *)
Definition and := \fun (v1 : Kleene3) (v2 : Kleene3) .
  match v1 with
  | Kleene3.true    => v2
  | Kleene3.unknown => Kleene3.unknown
  | Kleene3.false   =>
      match v2 with
      | Kleene3.true    => Kleene3.false
      | Kleene3.unknown => Kleene3.unknown
      | Kleene3.false   => Kleene3.false
      end
  end.

#[global]
Notation "v1 \and v2" := (and v1 v2)
  : principia_kleene3_weak_scope.

(* Kleene3.Weak.or *)
(* [Kleene3 -> Kleene3 -> Kleene3] *)
Definition or := \fun (v1 : Kleene3) (v2 : Kleene3) .
  match v1 with
  | Kleene3.true    =>
      match v2 with
      | Kleene3.true    => Kleene3.true
      | Kleene3.unknown => Kleene3.unknown
      | Kleene3.false   => Kleene3.true
      end
  | Kleene3.unknown => Kleene3.unknown
  | Kleene3.false   => v2
  end.

#[global]
Notation "v1 \or v2" := (or v1 v2)
  : principia_kleene3_weak_scope.

(* The orders once more, so that one scope writes a whole formula. *)
#[global]
Notation "v1 < v2" := (Kleene3.TruthPrecedes v1 v2) (only parsing)
  : principia_kleene3_weak_scope.
#[global]
Notation "v1 <= v2" := (Kleene3.TruthPrecedesOrEqualTo v1 v2) (only parsing)
  : principia_kleene3_weak_scope.
#[global]
Notation "v1 > v2" := (Kleene3.TruthPrecedes v2 v1) (only parsing)
  : principia_kleene3_weak_scope.
#[global]
Notation "v1 >= v2" := (Kleene3.TruthPrecedesOrEqualTo v2 v1) (only parsing)
  : principia_kleene3_weak_scope.
#[global]
Notation "v1 [= v2" := (Kleene3.InformationPrecedesOrEqualTo v1 v2) (only parsing)
  : principia_kleene3_weak_scope.

(* The implication [(\not v1) \or v2] of this logic. *)
(* Kleene3.Weak.implies *)
(* [Kleene3 -> Kleene3 -> Kleene3] *)
Definition implies := \fun (v1 : Kleene3) (v2 : Kleene3) . ((\not v1) \or v2)%k3_weak.

#[global]
Notation "v1 \implies v2" := (implies v1 v2)
  : principia_kleene3_weak_scope.

(* The [and] of the values of a list, [true] for the empty list. *)
(* Kleene3.Weak.all *)
(* [\List[Kleene3] -> Kleene3] *)
Definition all := \fun (l : \List[Kleene3]) .
  List.fold.map and Kleene3.true (\fun (v : Kleene3) . v) l.

(* The [or] of the values of a list, [false] for the empty list. *)
(* Kleene3.Weak.any *)
(* [\List[Kleene3] -> Kleene3] *)
Definition any := \fun (l : \List[Kleene3]) .
  List.fold.map or Kleene3.false (\fun (v : Kleene3) . v) l.

Module Law. (* Kleene3.Weak.Law *)

Module not. (* Kleene3.Weak.Law.not *)

Module De. (* Kleene3.Weak.Law.not.De *)

Module Morgan. (* Kleene3.Weak.Law.not.De.Morgan *)

(* Kleene3.Weak.Law.not.De.Morgan.and *)
Theorem and
  : \forall (v1 : Kleene3) (v2 : Kleene3), (\not (v1 \and v2) = (\not v1) \or (\not v2))%k3_weak.
Proof.
  intros v1 v2.
  match &v1 with | | | end; match &v2 with | | | end; quod idem est.
Qed.

(* Kleene3.Weak.Law.not.De.Morgan.or *)
Theorem or
  : \forall (v1 : Kleene3) (v2 : Kleene3), (\not (v1 \or v2) = (\not v1) \and (\not v2))%k3_weak.
Proof.
  intros v1 v2.
  match &v1 with | | | end; match &v2 with | | | end; quod idem est.
Qed.

End Morgan. (* Kleene3.Weak.Law.not.De.Morgan *)

End De. (* Kleene3.Weak.Law.not.De *)

(* [v1 \and (\not v1)] is [false] or [unknown], and [v2 \or (\not v2)] is [true] or
 * [unknown], so the first is never above the second in the truth order.
 *)
(* Kleene3.Weak.Law.not.normality *)
Theorem normality : \forall (v1 : Kleene3) (v2 : Kleene3),
  ((v1 \and (\not v1)) <= (v2 \or (\not v2)))%k3_weak.
Proof.
  intros v1 v2.
  match &v1 with | | | end; match &v2 with | | | end; unfold (_ <= _) in |- *;
    simpl; try [ipso (_ \disj \verum) | ipso ((refl Kleene3.unknown) \disj _)].
Qed.

End not. (* Kleene3.Weak.Law.not *)

Module and. (* Kleene3.Weak.Law.and *)

(* Kleene3.Weak.Law.and.associativity *)
Theorem associativity
  : \forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      ((v1 \and v2) \and v3 = v1 \and (v2 \and v3))%k3_weak.
Proof.
  intros v1 v2 v3.
  match &v1 with | | | end; match &v2 with | | | end; match &v3 with | | | end;
    quod idem est.
Qed.

(* Kleene3.Weak.Law.and.commutativity *)
Theorem commutativity
  : \forall (v1 : Kleene3) (v2 : Kleene3), (v1 \and v2 = v2 \and v1)%k3_weak.
Proof.
  intros v1 v2.
  match &v1 with | | | end; match &v2 with | | | end; quod idem est.
Qed.

(* Kleene3.Weak.Law.and.identity *)
Theorem identity
  : \forall (v : Kleene3),
    ((Kleene3.true \and v = v) \Conjunction (v \and Kleene3.true = v))%k3_weak.
Proof.
  intros v.
  match &v with | | | end; divide et impera; quod idem est.
Qed.

(* Kleene3.Weak.Law.and.idempotence *)
Theorem idempotence : \forall (v : Kleene3), (v \and v = v)%k3_weak.
Proof.
  intros v.
  match &v with | | | end; quod idem est.
Qed.

(* [unknown] decides an [and], where in [Kleene3.Strong] [false] does. *)
(* Kleene3.Weak.Law.and.annihilativity *)
Theorem annihilativity
  : \forall (v : Kleene3),
      ((Kleene3.unknown \and v = Kleene3.unknown)
        \Conjunction (v \and Kleene3.unknown = Kleene3.unknown))%k3_weak.
Proof.
  intros v.
  match &v with | | | end; divide et impera; quod idem est.
Qed.

Module left. (* Kleene3.Weak.Law.and.left *)

Module distributivity. (* Kleene3.Weak.Law.and.left.distributivity *)

Module over. (* Kleene3.Weak.Law.and.left.distributivity.over *)

(* Kleene3.Weak.Law.and.left.distributivity.over.or *)
Theorem or
  : \forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      (v1 \and (v2 \or v3) = (v1 \and v2) \or (v1 \and v3))%k3_weak.
Proof.
  intros v1 v2 v3.
  match &v1 with | | | end; match &v2 with | | | end; match &v3 with | | | end;
    quod idem est.
Qed.

End over. (* Kleene3.Weak.Law.and.left.distributivity.over *)

End distributivity. (* Kleene3.Weak.Law.and.left.distributivity *)

End left. (* Kleene3.Weak.Law.and.left *)

Module right. (* Kleene3.Weak.Law.and.right *)

Module distributivity. (* Kleene3.Weak.Law.and.right.distributivity *)

Module over. (* Kleene3.Weak.Law.and.right.distributivity.over *)

(* Kleene3.Weak.Law.and.right.distributivity.over.or *)
Theorem or
  : \forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      ((v2 \or v3) \and v1 = (v2 \and v1) \or (v3 \and v1))%k3_weak.
Proof.
  intros v1 v2 v3.
  match &v1 with | | | end; match &v2 with | | | end; match &v3 with | | | end;
    quod idem est.
Qed.

End over. (* Kleene3.Weak.Law.and.right.distributivity.over *)

End distributivity. (* Kleene3.Weak.Law.and.right.distributivity *)

End right. (* Kleene3.Weak.Law.and.right *)

Module distributivity. (* Kleene3.Weak.Law.and.distributivity *)

Module over. (* Kleene3.Weak.Law.and.distributivity.over *)

(* Kleene3.Weak.Law.and.distributivity.over.or *)
Theorem or
  : \forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      ((v1 \and (v2 \or v3) = (v1 \and v2) \or (v1 \and v3))
    \Conjunction ((v2 \or v3) \and v1 = (v2 \and v1) \or (v3 \and v1)))%k3_weak.
Proof.
  intros v1 v2 v3.
  divide et impera.
  - ipso (and.left.distributivity.over.or  v1 v2 v3).
  - ipso (and.right.distributivity.over.or v1 v2 v3).
Qed.

End over. (* Kleene3.Weak.Law.and.distributivity.over *)

End distributivity. (* Kleene3.Weak.Law.and.distributivity *)

Module truth. (* Kleene3.Weak.Law.and.truth *)

(* Kleene3.Weak.Law.and.truth.specification *)
Theorem specification
  : \forall (v1 : Kleene3) (v2 : Kleene3),
      (v1 \and v2)%k3_weak = Kleene3.true
        \Biconditional v1 = Kleene3.true \Conjunction v2 = Kleene3.true.
Proof.
  intros v1 v2.
  divide et impera.
  - intro e.
    match &v1 with | | | end; match &v2 with | | | end;
      try [ex &e quodlibet | ipso ((refl Kleene3.true) \conj (refl Kleene3.true))].
  - intro h.
    match &h with | e1 e2 end.
    leibniz
      -> &e1,
      -> &e2
      in |- *.
    quod idem est.
Qed.

End truth. (* Kleene3.Weak.Law.and.truth *)

Module unknown. (* Kleene3.Weak.Law.and.unknown *)

(* Kleene3.Weak.Law.and.unknown.specification *)
Theorem specification
  : \forall (v1 : Kleene3) (v2 : Kleene3),
      (v1 \and v2)%k3_weak = Kleene3.unknown
        \Biconditional v1 = Kleene3.unknown \Disjunction v2 = Kleene3.unknown.
Proof.
  intros v1 v2.
  divide et impera.
  - intro e.
    match &v1 with | | | end.
    + match &v2 with | | | end;
        try [ex &e quodlibet | ipso (_ \disj (refl Kleene3.unknown))].
    + ipso ((refl Kleene3.unknown) \disj _).
    + match &v2 with | | | end;
        try [ex &e quodlibet | ipso (_ \disj (refl Kleene3.unknown))].
  - intro h.
    match &h with | e | e end; leibniz &e in |- *.
    + quod idem est.
    + match &v1 with | | | end; quod idem est.
Qed.

End unknown. (* Kleene3.Weak.Law.and.unknown *)

End and. (* Kleene3.Weak.Law.and *)

Module or. (* Kleene3.Weak.Law.or *)

(* Kleene3.Weak.Law.or.associativity *)
Theorem associativity
  : \forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      ((v1 \or v2) \or v3 = v1 \or (v2 \or v3))%k3_weak.
Proof.
  intros v1 v2 v3.
  match &v1 with | | | end; match &v2 with | | | end; match &v3 with | | | end;
    quod idem est.
Qed.

(* Kleene3.Weak.Law.or.commutativity *)
Theorem commutativity
  : \forall (v1 : Kleene3) (v2 : Kleene3), (v1 \or v2 = v2 \or v1)%k3_weak.
Proof.
  intros v1 v2.
  match &v1 with | | | end; match &v2 with | | | end; quod idem est.
Qed.

(* Kleene3.Weak.Law.or.identity *)
Theorem identity
  : \forall (v : Kleene3),
    ((Kleene3.false \or v = v) \Conjunction (v \or Kleene3.false = v))%k3_weak.
Proof.
  intros v.
  match &v with | | | end; divide et impera; quod idem est.
Qed.

(* Kleene3.Weak.Law.or.idempotence *)
Theorem idempotence : \forall (v : Kleene3), (v \or v = v)%k3_weak.
Proof.
  intros v.
  match &v with | | | end; quod idem est.
Qed.

(* [unknown] decides an [or], where in [Kleene3.Strong] [true] does. *)
(* Kleene3.Weak.Law.or.annihilativity *)
Theorem annihilativity
  : \forall (v : Kleene3),
      ((Kleene3.unknown \or v = Kleene3.unknown)
        \Conjunction (v \or Kleene3.unknown = Kleene3.unknown))%k3_weak.
Proof.
  intros v.
  match &v with | | | end; divide et impera; quod idem est.
Qed.

Module left. (* Kleene3.Weak.Law.or.left *)

Module distributivity. (* Kleene3.Weak.Law.or.left.distributivity *)

Module over. (* Kleene3.Weak.Law.or.left.distributivity.over *)

(* Kleene3.Weak.Law.or.left.distributivity.over.and *)
Theorem and
  : \forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      (v1 \or (v2 \and v3) = (v1 \or v2) \and (v1 \or v3))%k3_weak.
Proof.
  intros v1 v2 v3.
  match &v1 with | | | end; match &v2 with | | | end; match &v3 with | | | end;
    quod idem est.
Qed.

End over. (* Kleene3.Weak.Law.or.left.distributivity.over *)

End distributivity. (* Kleene3.Weak.Law.or.left.distributivity *)

End left. (* Kleene3.Weak.Law.or.left *)

Module right. (* Kleene3.Weak.Law.or.right *)

Module distributivity. (* Kleene3.Weak.Law.or.right.distributivity *)

Module over. (* Kleene3.Weak.Law.or.right.distributivity.over *)

(* Kleene3.Weak.Law.or.right.distributivity.over.and *)
Theorem and
  : \forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      ((v2 \and v3) \or v1 = (v2 \or v1) \and (v3 \or v1))%k3_weak.
Proof.
  intros v1 v2 v3.
  match &v1 with | | | end; match &v2 with | | | end; match &v3 with | | | end;
    quod idem est.
Qed.

End over. (* Kleene3.Weak.Law.or.right.distributivity.over *)

End distributivity. (* Kleene3.Weak.Law.or.right.distributivity *)

End right. (* Kleene3.Weak.Law.or.right *)

Module distributivity. (* Kleene3.Weak.Law.or.distributivity *)

Module over. (* Kleene3.Weak.Law.or.distributivity.over *)

(* Kleene3.Weak.Law.or.distributivity.over.and *)
Theorem and
  : \forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      ((v1 \or (v2 \and v3) = (v1 \or v2) \and (v1 \or v3))
    \Conjunction ((v2 \and v3) \or v1 = (v2 \or v1) \and (v3 \or v1)))%k3_weak.
Proof.
  intros v1 v2 v3.
  divide et impera.
  - ipso (or.left.distributivity.over.and  v1 v2 v3).
  - ipso (or.right.distributivity.over.and v1 v2 v3).
Qed.

End over. (* Kleene3.Weak.Law.or.distributivity.over *)

End distributivity. (* Kleene3.Weak.Law.or.distributivity *)

Module falsity. (* Kleene3.Weak.Law.or.falsity *)

(* Kleene3.Weak.Law.or.falsity.specification *)
Theorem specification
  : \forall (v1 : Kleene3) (v2 : Kleene3),
      (v1 \or v2)%k3_weak = Kleene3.false
        \Biconditional v1 = Kleene3.false \Conjunction v2 = Kleene3.false.
Proof.
  intros v1 v2.
  divide et impera.
  - intro e.
    match &v1 with | | | end; match &v2 with | | | end;
      try [ex &e quodlibet | ipso ((refl Kleene3.false) \conj (refl Kleene3.false))].
  - intro h.
    match &h with | e1 e2 end.
    leibniz
      -> &e1,
      -> &e2
      in |- *.
    quod idem est.
Qed.

End falsity. (* Kleene3.Weak.Law.or.falsity *)

Module unknown. (* Kleene3.Weak.Law.or.unknown *)

(* Kleene3.Weak.Law.or.unknown.specification *)
Theorem specification
  : \forall (v1 : Kleene3) (v2 : Kleene3),
      (v1 \or v2)%k3_weak = Kleene3.unknown
        \Biconditional v1 = Kleene3.unknown \Disjunction v2 = Kleene3.unknown.
Proof.
  intros v1 v2.
  divide et impera.
  - intro e.
    match &v1 with | | | end.
    + match &v2 with | | | end;
        try [ex &e quodlibet | ipso (_ \disj (refl Kleene3.unknown))].
    + ipso ((refl Kleene3.unknown) \disj _).
    + match &v2 with | | | end;
        try [ex &e quodlibet | ipso (_ \disj (refl Kleene3.unknown))].
  - intro h.
    match &h with | e | e end; leibniz &e in |- *.
    + quod idem est.
    + match &v1 with | | | end; quod idem est.
Qed.

End unknown. (* Kleene3.Weak.Law.or.unknown *)

End or. (* Kleene3.Weak.Law.or *)

Module implication. (* Kleene3.Weak.Law.implication *)

(* Kleene3.Weak.Law.implication.contraposition *)
Theorem contraposition
  : \forall (v1 : Kleene3) (v2 : Kleene3), (v1 \implies v2 = (\not v2) \implies (\not v1))%k3_weak.
Proof.
  intros v1 v2.
  match &v1 with | | | end; match &v2 with | | | end; quod idem est.
Qed.

End implication. (* Kleene3.Weak.Law.implication *)

Module conversion. (* Kleene3.Weak.Law.conversion *)

(* Kleene3.Weak.Law.conversion.and *)
Theorem and
  : \forall (b1 : \Bool) (b2 : \Bool),
      Kleene3.convert.from.bool (b1 \and b2)
      = (Kleene3.convert.from.bool b1 \and Kleene3.convert.from.bool b2)%k3_weak.
Proof.
  intros b1 b2.
  match &b1 with | | end; match &b2 with | | end; quod idem est.
Qed.

(* Kleene3.Weak.Law.conversion.or *)
Theorem or
  : \forall (b1 : \Bool) (b2 : \Bool),
      Kleene3.convert.from.bool (b1 \or b2)
      = (Kleene3.convert.from.bool b1 \or Kleene3.convert.from.bool b2)%k3_weak.
Proof.
  intros b1 b2.
  match &b1 with | | end; match &b2 with | | end; quod idem est.
Qed.

(* Kleene3.Weak.Law.conversion.implication *)
Theorem implication
  : \forall (b1 : \Bool) (b2 : \Bool),
      Kleene3.convert.from.bool ((\not b1) \or b2)
      = ((Kleene3.convert.from.bool b1) \implies (Kleene3.convert.from.bool b2))%k3_weak.
Proof.
  intros b1 b2.
  match &b1 with | | end; match &b2 with | | end; quod idem est.
Qed.

End conversion. (* Kleene3.Weak.Law.conversion *)

Module testing. (* Kleene3.Weak.Law.testing *)

Module truth. (* Kleene3.Weak.Law.testing.truth *)

(* Kleene3.Weak.Law.testing.truth.and *)
Theorem and
  : \forall (v1 : Kleene3) (v2 : Kleene3),
      Kleene3.test.true (v1 \and v2)%k3_weak = (Kleene3.test.true v1) \and (Kleene3.test.true v2).
Proof.
  intros v1 v2.
  match &v1 with | | | end; match &v2 with | | | end; quod idem est.
Qed.

End truth. (* Kleene3.Weak.Law.testing.truth *)

Module falsity. (* Kleene3.Weak.Law.testing.falsity *)

(* Kleene3.Weak.Law.testing.falsity.or *)
Theorem or
  : \forall (v1 : Kleene3) (v2 : Kleene3),
      Kleene3.test.not.false (v1 \or v2)%k3_weak
      = (Kleene3.test.not.false v1) \or (Kleene3.test.not.false v2).
Proof.
  intros v1 v2.
  match &v1 with | | | end; match &v2 with | | | end; quod idem est.
Qed.

End falsity. (* Kleene3.Weak.Law.testing.falsity *)

End testing. (* Kleene3.Weak.Law.testing *)

Module information. (* Kleene3.Weak.Law.information *)

Module monotonicity. (* Kleene3.Weak.Law.information.monotonicity *)

(* Kleene3.Weak.Law.information.monotonicity.and *)
Theorem and
  : \forall {v1 : Kleene3} {v1' : Kleene3} {v2 : Kleene3} {v2' : Kleene3},
      v1 [= v1' -> v2 [= v2' -> ((v1 \and v2) [= (v1' \and v2'))%k3_weak.
Proof.
  intros v1 v1' v2 v2' h1 h2.
  unfold (_ [= _) in &h1, &h2 |- *.
  match &h1 with | a1 | e1 end; match &h2 with | a2 | e2 end.
  - leibniz &a1 in |- *.
    ipso ((refl Kleene3.unknown) \disj _).
  - leibniz &a1 in |- *.
    ipso ((refl Kleene3.unknown) \disj _).
  - leibniz &a2 in |- *.
    match &v1 with | | | end; ipso ((refl Kleene3.unknown) \disj _).
  - leibniz
      -> &e1,
      -> &e2
      in |- *.
    ipso (_ \disj (refl (&v1' \and &v2')%k3_weak)).
Qed.

(* Kleene3.Weak.Law.information.monotonicity.or *)
Theorem or
  : \forall {v1 : Kleene3} {v1' : Kleene3} {v2 : Kleene3} {v2' : Kleene3},
      v1 [= v1' -> v2 [= v2' -> ((v1 \or v2) [= (v1' \or v2'))%k3_weak.
Proof.
  intros v1 v1' v2 v2' h1 h2.
  unfold (_ [= _) in &h1, &h2 |- *.
  match &h1 with | a1 | e1 end; match &h2 with | a2 | e2 end.
  - leibniz &a1 in |- *.
    ipso ((refl Kleene3.unknown) \disj _).
  - leibniz &a1 in |- *.
    ipso ((refl Kleene3.unknown) \disj _).
  - leibniz &a2 in |- *.
    match &v1 with | | | end; ipso ((refl Kleene3.unknown) \disj _).
  - leibniz
      -> &e1,
      -> &e2
      in |- *.
    ipso (_ \disj (refl (&v1' \or &v2')%k3_weak)).
Qed.

(* Kleene3.Weak.Law.information.monotonicity.implication *)
Theorem implication
  : \forall {v1 : Kleene3} {v1' : Kleene3} {v2 : Kleene3} {v2' : Kleene3},
      v1 [= v1' -> v2 [= v2' -> ((v1 \implies v2) [= (v1' \implies v2'))%k3_weak.
Proof.
  intros v1 v1' v2 v2' h1 h2.
  unfold implies in |- *.
  ipso
    (information.monotonicity.or (Kleene3.Law.information.monotonicity.not &h1) &h2).
Qed.

End monotonicity. (* Kleene3.Weak.Law.information.monotonicity *)

(* The weak result carries no more information than the strong one: where the
 * two differ, the weak one is [unknown].
 *)
Module approximation. (* Kleene3.Weak.Law.information.approximation *)

(* Kleene3.Weak.Law.information.approximation.and *)
Theorem and
  : \forall (v1 : Kleene3) (v2 : Kleene3), (v1 \and v2)%k3_weak [= (v1 \and v2).
Proof.
  intros v1 v2.
  unfold (_ [= _) in |- *.
  match &v1 with | | | end; match &v2 with | | | end;
    try [ipso ((refl Kleene3.unknown) \disj _) | ipso (_ \disj (refl _))].
Qed.

(* Kleene3.Weak.Law.information.approximation.or *)
Theorem or
  : \forall (v1 : Kleene3) (v2 : Kleene3), (v1 \or v2)%k3_weak [= (v1 \or v2).
Proof.
  intros v1 v2.
  unfold (_ [= _) in |- *.
  match &v1 with | | | end; match &v2 with | | | end;
    try [ipso ((refl Kleene3.unknown) \disj _) | ipso (_ \disj (refl _))].
Qed.

(* Kleene3.Weak.Law.information.approximation.implication *)
Theorem implication
  : \forall (v1 : Kleene3) (v2 : Kleene3), (v1 \implies v2)%k3_weak [= (v1 \implies v2).
Proof.
  intros v1 v2.
  unfold (_ [= _) in |- *.
  match &v1 with | | | end; match &v2 with | | | end;
    try [ipso ((refl Kleene3.unknown) \disj _) | ipso (_ \disj (refl _))].
Qed.

End approximation. (* Kleene3.Weak.Law.information.approximation *)

End information. (* Kleene3.Weak.Law.information *)

Module all. (* Kleene3.Weak.Law.all *)

Module case. (* Kleene3.Weak.Law.all.case *)

(* Kleene3.Weak.Law.all.case.base *)
Theorem base : all [] = Kleene3.true.
Proof.
  quod idem est.
Qed.

(* Kleene3.Weak.Law.all.case.recurrence *)
Theorem recurrence : \forall (v : Kleene3) (l : \List[Kleene3]), all (v :: l) = (v \and all l)%k3_weak.
Proof.
  intros v l.
  ipso (List.Law.folding.map.case.recurrence Kleene3.Weak.and Kleene3.true (\fun (w : Kleene3) . w) &v &l).
Qed.

End case. (* Kleene3.Weak.Law.all.case *)

Module truth. (* Kleene3.Weak.Law.all.truth *)

(* Kleene3.Weak.Law.all.truth.specification *)
Theorem specification
  : \forall (l : \List[Kleene3]),
      all l = Kleene3.true \Biconditional List.All (\fun (v : Kleene3) . v = Kleene3.true) l.
Proof.
  intros l.
  match &l with | | v l' by IH end per List.induction.
  - divide et impera; intro h.
    + ipso \verum.
    + quod idem est.
  - leibniz (all.case.recurrence &v &l') in |- *.
    let proof c := and.truth.specification &v (all &l').
    divide et impera.
    + intro e.
      match (modus aequans &c, &e) with | a b end.
      ipso (&a \conj (modus aequans &IH, &b)).
    + intro h.
      match &h with | a b end.
      ipso (modus aequans &c, (&a \conj (modus aequans &IH, &b))).
Qed.

End truth. (* Kleene3.Weak.Law.all.truth *)

Module unknown. (* Kleene3.Weak.Law.all.unknown *)

(* An [unknown] decides the [and] of a list, whatever the other values are. *)
(* Kleene3.Weak.Law.all.unknown.specification *)
Theorem specification
  : \forall (l : \List[Kleene3]),
      all l = Kleene3.unknown \Biconditional List.Any (\fun (v : Kleene3) . v = Kleene3.unknown) l.
Proof.
  intros l.
  match &l with | | v l' by IH end per List.induction.
  - divide et impera; intro h.
    + ex &h quodlibet.
    + ex &h quodlibet.
  - leibniz (all.case.recurrence &v &l') in |- *.
    let proof c := and.unknown.specification &v (all &l').
    divide et impera.
    + intro e.
      match (modus aequans &c, &e) with | a | b end.
      * disj &a, _.
      * ipso (_ \disj (modus aequans &IH, &b)).
    + intro h.
      match &h with | a | b end.
      * ipso (modus aequans &c, (&a \disj _)).
      * ipso (modus aequans &c, (_ \disj (modus aequans &IH, &b))).
Qed.

End unknown. (* Kleene3.Weak.Law.all.unknown *)

Module distributivity. (* Kleene3.Weak.Law.all.distributivity *)

Module over. (* Kleene3.Weak.Law.all.distributivity.over *)

(* Kleene3.Weak.Law.all.distributivity.over.concatenation *)
Theorem concatenation
  : \forall (l1 : \List[Kleene3]) (l2 : \List[Kleene3]),
    all (l1 ++ l2) = (all l1 \and all l2)%k3_weak.
Proof.
  intros l1 l2.
  let proof m
    : Monoid and Kleene3.true
    := {| Monoid.semi_group
      := {| Semi.Group.associativity := {| Associative.associativity := and.associativity |} |}
     ; Monoid.identity  := and.identity |}.
  ipso (List.Law.folding.map.concatenation (M := &m) (\fun (v : Kleene3) . v) &l1 &l2).
Qed.

End over. (* Kleene3.Weak.Law.all.distributivity.over *)

End distributivity. (* Kleene3.Weak.Law.all.distributivity *)

Module De. (* Kleene3.Weak.Law.all.De *)

(* Kleene3.Weak.Law.all.De.Morgan *)
Theorem Morgan : \forall (l : \List[Kleene3]), \not (all l) = any ((\not) \map l).
Proof.
  intros l.
  match &l with | | v l' by IH end per List.induction.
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
      (List.Law.folding.map.case.recurrence Kleene3.Weak.or Kleene3.false (\fun (v : Kleene3) . v) (\not &v)
        (List.map (\not) &l'))
      in |- *.
    ipso &c.
Qed.

End De. (* Kleene3.Weak.Law.all.De *)

(* Kleene3.Weak.Law.all.conversion *)
Theorem conversion
  : \forall (l : \List[\Bool]),
      Kleene3.convert.from.bool (List.fold.map (\and) Bool.true (\fun (b : \Bool) . b) l)
      = all (Kleene3.convert.from.bool \map l).
Proof.
  intros l.
  match &l with | | b l' by IH end per List.induction.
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

Module information. (* Kleene3.Weak.Law.all.information *)

(* Kleene3.Weak.Law.all.information.monotonicity *)
Theorem monotonicity
  : \forall {X : \Universe} (f : X -> Kleene3) (g : X -> Kleene3) (l : \List[X]),
      List.All (\fun (x : X) . f x [= g x) l -> all (f \map l) [= all (g \map l).
Proof.
  intros X f g l.
  match &l with | | x l' by IH end per List.induction.
  - intro h.
    ipso (Kleene3.Law.information.reflexivity Kleene3.true).
  - intro h.
    match &h with | a b end.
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

End information. (* Kleene3.Weak.Law.all.information *)

End all. (* Kleene3.Weak.Law.all *)

Module any. (* Kleene3.Weak.Law.any *)

Module case. (* Kleene3.Weak.Law.any.case *)

(* Kleene3.Weak.Law.any.case.base *)
Theorem base : any [] = Kleene3.false.
Proof.
  quod idem est.
Qed.

(* Kleene3.Weak.Law.any.case.recurrence *)
Theorem recurrence : \forall (v : Kleene3) (l : \List[Kleene3]), any (v :: l) = (v \or any l)%k3_weak.
Proof.
  intros v l.
  ipso (List.Law.folding.map.case.recurrence Kleene3.Weak.or Kleene3.false (\fun (w : Kleene3) . w) &v &l).
Qed.

End case. (* Kleene3.Weak.Law.any.case *)

Module falsity. (* Kleene3.Weak.Law.any.falsity *)

(* Kleene3.Weak.Law.any.falsity.specification *)
Theorem specification
  : \forall (l : \List[Kleene3]),
      any l = Kleene3.false \Biconditional List.All (\fun (v : Kleene3) . v = Kleene3.false) l.
Proof.
  intros l.
  match &l with | | v l' by IH end per List.induction.
  - divide et impera; intro h.
    + ipso \verum.
    + quod idem est.
  - leibniz (any.case.recurrence &v &l') in |- *.
    let proof c := or.falsity.specification &v (any &l').
    divide et impera.
    + intro e.
      match (modus aequans &c, &e) with | a b end.
      ipso (&a \conj (modus aequans &IH, &b)).
    + intro h.
      match &h with | a b end.
      ipso (modus aequans &c, (&a \conj (modus aequans &IH, &b))).
Qed.

End falsity. (* Kleene3.Weak.Law.any.falsity *)

Module unknown. (* Kleene3.Weak.Law.any.unknown *)

(* An [unknown] decides the [or] of a list, whatever the other values are. *)
(* Kleene3.Weak.Law.any.unknown.specification *)
Theorem specification
  : \forall (l : \List[Kleene3]),
      any l = Kleene3.unknown \Biconditional List.Any (\fun (v : Kleene3) . v = Kleene3.unknown) l.
Proof.
  intros l.
  match &l with | | v l' by IH end per List.induction.
  - divide et impera; intro h.
    + ex &h quodlibet.
    + ex &h quodlibet.
  - leibniz (any.case.recurrence &v &l') in |- *.
    let proof c := or.unknown.specification &v (any &l').
    divide et impera.
    + intro e.
      match (modus aequans &c, &e) with | a | b end.
      * disj &a, _.
      * ipso (_ \disj (modus aequans &IH, &b)).
    + intro h.
      match &h with | a | b end.
      * ipso (modus aequans &c, (&a \disj _)).
      * ipso (modus aequans &c, (_ \disj (modus aequans &IH, &b))).
Qed.

End unknown. (* Kleene3.Weak.Law.any.unknown *)

Module distributivity. (* Kleene3.Weak.Law.any.distributivity *)

Module over. (* Kleene3.Weak.Law.any.distributivity.over *)

(* Kleene3.Weak.Law.any.distributivity.over.concatenation *)
Theorem concatenation
  : \forall (l1 : \List[Kleene3]) (l2 : \List[Kleene3]),
    any (l1 ++ l2) = (any l1 \or any l2)%k3_weak.
Proof.
  intros l1 l2.
  let proof m
    : Monoid or Kleene3.false
    := {| Monoid.semi_group
      := {| Semi.Group.associativity := {| Associative.associativity := or.associativity |} |}
     ; Monoid.identity  := or.identity |}.
  ipso (List.Law.folding.map.concatenation (M := &m) (\fun (v : Kleene3) . v) &l1 &l2).
Qed.

End over. (* Kleene3.Weak.Law.any.distributivity.over *)

End distributivity. (* Kleene3.Weak.Law.any.distributivity *)

Module De. (* Kleene3.Weak.Law.any.De *)

(* Kleene3.Weak.Law.any.De.Morgan *)
Theorem Morgan : \forall (l : \List[Kleene3]), \not (any l) = all ((\not) \map l).
Proof.
  intros l.
  match &l with | | v l' by IH end per List.induction.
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

End De. (* Kleene3.Weak.Law.any.De *)

(* Kleene3.Weak.Law.any.conversion *)
Theorem conversion
  : \forall (l : \List[\Bool]),
      Kleene3.convert.from.bool (List.fold.map (\or) Bool.false (\fun (b : \Bool) . b) l)
      = any (Kleene3.convert.from.bool \map l).
Proof.
  intros l.
  match &l with | | b l' by IH end per List.induction.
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

Module information. (* Kleene3.Weak.Law.any.information *)

(* Kleene3.Weak.Law.any.information.monotonicity *)
Theorem monotonicity
  : \forall {X : \Universe} (f : X -> Kleene3) (g : X -> Kleene3) (l : \List[X]),
      List.All (\fun (x : X) . f x [= g x) l -> any (f \map l) [= any (g \map l).
Proof.
  intros X f g l.
  match &l with | | x l' by IH end per List.induction.
  - intro h.
    ipso (Kleene3.Law.information.reflexivity Kleene3.false).
  - intro h.
    match &h with | a b end.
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

End information. (* Kleene3.Weak.Law.any.information *)

End any. (* Kleene3.Weak.Law.any *)

End Law. (* Kleene3.Weak.Law *)

End Weak. (* Kleene3.Weak *)

End Kleene3. (* Kleene3 *)

Export (notations) Kleene3.Weak.

#[export]
Instance Kleene3_weak_and_monoid
  : Monoid Kleene3.Weak.and Kleene3.true :=
  {| Monoid.semi_group      :=
      {| Semi.Group.associativity
        := {| Associative.associativity := Kleene3.Weak.Law.and.associativity |} |}
   ; Monoid.identity       := Kleene3.Weak.Law.and.identity |}.

#[export]
Instance Kleene3_weak_or_monoid
  : Monoid Kleene3.Weak.or Kleene3.false :=
  {| Monoid.semi_group      :=
      {| Semi.Group.associativity
        := {| Associative.associativity := Kleene3.Weak.Law.or.associativity |} |}
   ; Monoid.identity       := Kleene3.Weak.Law.or.identity |}.

#[export]
Instance Kleene3_weak_and_commutative
  : Commutative Kleene3.Weak.and :=
  {| Commutative.commutativity := Kleene3.Weak.Law.and.commutativity |}.

#[export]
Instance Kleene3_weak_or_commutative
  : Commutative Kleene3.Weak.or :=
  {| Commutative.commutativity := Kleene3.Weak.Law.or.commutativity |}.

#[export]
Instance Kleene3_weak_and_idempotent
  : Idempotent Kleene3.Weak.and :=
  {| Idempotent.idempotence := Kleene3.Weak.Law.and.idempotence |}.

#[export]
Instance Kleene3_weak_or_idempotent
  : Idempotent Kleene3.Weak.or :=
  {| Idempotent.idempotence := Kleene3.Weak.Law.or.idempotence |}.
