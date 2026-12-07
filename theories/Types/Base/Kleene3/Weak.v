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
From Principia Require Import Types.Base.Kleene3.Strong.

Module Kleene3. (* Kleene3 *)

Local Open Scope principia_kleene3_scope.

(* Kleene's weak logic: an [unknown] argument makes the result [unknown],
 * whatever the other argument is.
 *)
Module Weak <: Kleene3.Connectives. (* Kleene3.Weak *)

(* Kleene3.Weak.and *)
(* [Kleene3 -> Kleene3 -> Kleene3] *)
Definition and := fun (v1 : Kleene3) (v2 : Kleene3) .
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

Notation "v1 && v2" := (and v1 v2) (only parsing)
  : principia_kleene3_weak_scope.

(* Kleene3.Weak.or *)
(* [Kleene3 -> Kleene3 -> Kleene3] *)
Definition or := fun (v1 : Kleene3) (v2 : Kleene3) .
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

Notation "v1 || v2" := (or v1 v2) (only parsing)
  : principia_kleene3_weak_scope.

(* [!] and the orders once more, so that one scope writes a whole formula. *)
Notation "! v" := (Kleene3.negate v) (only parsing)
  : principia_kleene3_weak_scope.
Notation "v1 < v2" := (Kleene3.TruthLessThan v1 v2) (only parsing)
  : principia_kleene3_weak_scope.
Notation "v1 <= v2" := (Kleene3.TruthLessThanOrEqualTo v1 v2) (only parsing)
  : principia_kleene3_weak_scope.
Notation "v1 > v2" := (Kleene3.TruthLessThan v2 v1) (only parsing)
  : principia_kleene3_weak_scope.
Notation "v1 >= v2" := (Kleene3.TruthLessThanOrEqualTo v2 v1) (only parsing)
  : principia_kleene3_weak_scope.
Notation "v1 [= v2" := (Kleene3.InformationLessThanOrEqualTo v1 v2) (only parsing)
  : principia_kleene3_weak_scope.

Local Open Scope principia_kleene3_weak_scope.

(* The implication [! v1 || v2] of this logic. *)
(* Kleene3.Weak.implies *)
(* [Kleene3 -> Kleene3 -> Kleene3] *)
Definition implies := fun (v1 : Kleene3) (v2 : Kleene3) . ! v1 || v2.

Module negation. (* Kleene3.Weak.negation *)

Module De. (* Kleene3.Weak.negation.De *)

Module Morgan. (* Kleene3.Weak.negation.De.Morgan *)

(* Kleene3.Weak.negation.De.Morgan.conjunction *)
Theorem conjunction
  : forall (v1 : Kleene3) (v2 : Kleene3), ! (v1 && v2) = ! v1 || ! v2.
Proof.
  intros v1 v2.
  match &v1 with | | | end; match &v2 with | | | end; quod idem est.
Qed.

(* Kleene3.Weak.negation.De.Morgan.disjunction *)
Theorem disjunction
  : forall (v1 : Kleene3) (v2 : Kleene3), ! (v1 || v2) = ! v1 && ! v2.
Proof.
  intros v1 v2.
  match &v1 with | | | end; match &v2 with | | | end; quod idem est.
Qed.

End Morgan. (* Kleene3.Weak.negation.De.Morgan *)

End De. (* Kleene3.Weak.negation.De *)

(* [v1 && ! v1] is [false] or [unknown], and [v2 || ! v2] is [true] or
 * [unknown], so the first is never above the second in the truth order.
 *)
(* Kleene3.Weak.negation.Kleene *)
Theorem Kleene : forall (v1 : Kleene3) (v2 : Kleene3), v1 && ! v1 <= v2 || ! v2.
Proof.
  intros v1 v2.
  match &v1 with | | | end; match &v2 with | | | end; simpl (_ <= _) in |- *;
    simpl in |- *; try [ipso (disjoin _, I) | ipso (disjoin (refl Kleene3.unknown), _)].
Qed.

End negation. (* Kleene3.Weak.negation *)

Module conjunction. (* Kleene3.Weak.conjunction *)

(* Kleene3.Weak.conjunction.associativity *)
Theorem associativity
  : forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      (v1 && v2) && v3 = v1 && (v2 && v3).
Proof.
  intros v1 v2 v3.
  match &v1 with | | | end; match &v2 with | | | end; match &v3 with | | | end;
    quod idem est.
Qed.

(* Kleene3.Weak.conjunction.commutativity *)
Theorem commutativity
  : forall (v1 : Kleene3) (v2 : Kleene3), v1 && v2 = v2 && v1.
Proof.
  intros v1 v2.
  match &v1 with | | | end; match &v2 with | | | end; quod idem est.
Qed.

(* Kleene3.Weak.conjunction.identity *)
Theorem identity
  : forall (v : Kleene3), (Kleene3.true && v = v) /\ (v && Kleene3.true = v).
Proof.
  intros v.
  match &v with | | | end; divide et impera; quod idem est.
Qed.

(* Kleene3.Weak.conjunction.idempotence *)
Theorem idempotence : forall (v : Kleene3), v && v = v.
Proof.
  intros v.
  match &v with | | | end; quod idem est.
Qed.

(* [unknown] decides a conjunction, where in [Kleene3.Strong] [false] does. *)
(* Kleene3.Weak.conjunction.annihilation *)
Theorem annihilation
  : forall (v : Kleene3),
      (Kleene3.unknown && v = Kleene3.unknown) /\ (v && Kleene3.unknown = Kleene3.unknown).
Proof.
  intros v.
  match &v with | | | end; divide et impera; quod idem est.
Qed.

Module left. (* Kleene3.Weak.conjunction.left *)

Module distributivity. (* Kleene3.Weak.conjunction.left.distributivity *)

Module over. (* Kleene3.Weak.conjunction.left.distributivity.over *)

(* Kleene3.Weak.conjunction.left.distributivity.over.disjunction *)
Theorem disjunction
  : forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      v1 && (v2 || v3) = (v1 && v2) || (v1 && v3).
Proof.
  intros v1 v2 v3.
  match &v1 with | | | end; match &v2 with | | | end; match &v3 with | | | end;
    quod idem est.
Qed.

End over. (* Kleene3.Weak.conjunction.left.distributivity.over *)

End distributivity. (* Kleene3.Weak.conjunction.left.distributivity *)

End left. (* Kleene3.Weak.conjunction.left *)

Module right. (* Kleene3.Weak.conjunction.right *)

Module distributivity. (* Kleene3.Weak.conjunction.right.distributivity *)

Module over. (* Kleene3.Weak.conjunction.right.distributivity.over *)

(* Kleene3.Weak.conjunction.right.distributivity.over.disjunction *)
Theorem disjunction
  : forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      (v2 || v3) && v1 = (v2 && v1) || (v3 && v1).
Proof.
  intros v1 v2 v3.
  match &v1 with | | | end; match &v2 with | | | end; match &v3 with | | | end;
    quod idem est.
Qed.

End over. (* Kleene3.Weak.conjunction.right.distributivity.over *)

End distributivity. (* Kleene3.Weak.conjunction.right.distributivity *)

End right. (* Kleene3.Weak.conjunction.right *)

Module distributivity. (* Kleene3.Weak.conjunction.distributivity *)

Module over. (* Kleene3.Weak.conjunction.distributivity.over *)

(* Kleene3.Weak.conjunction.distributivity.over.disjunction *)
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

End over. (* Kleene3.Weak.conjunction.distributivity.over *)

End distributivity. (* Kleene3.Weak.conjunction.distributivity *)

Module truth. (* Kleene3.Weak.conjunction.truth *)

(* Kleene3.Weak.conjunction.truth.specification *)
Theorem specification
  : forall (v1 : Kleene3) (v2 : Kleene3),
      v1 && v2 = Kleene3.true <-> v1 = Kleene3.true /\ v2 = Kleene3.true.
Proof.
  intros v1 v2.
  divide et impera.
  - intro e.
    match &v1 with | | | end; match &v2 with | | | end;
      try [ex &e quodlibet | ipso (conjoin (refl Kleene3.true), (refl Kleene3.true))].
  - intro h.
    match &h with | e1 e2 end.
    leibniz &e1, &e2 in |- *.
    quod idem est.
Qed.

End truth. (* Kleene3.Weak.conjunction.truth *)

Module unknown. (* Kleene3.Weak.conjunction.unknown *)

(* Kleene3.Weak.conjunction.unknown.specification *)
Theorem specification
  : forall (v1 : Kleene3) (v2 : Kleene3),
      v1 && v2 = Kleene3.unknown <-> v1 = Kleene3.unknown \/ v2 = Kleene3.unknown.
Proof.
  intros v1 v2.
  divide et impera.
  - intro e.
    match &v1 with | | | end.
    + match &v2 with | | | end;
        try [ex &e quodlibet | ipso (disjoin _, (refl Kleene3.unknown))].
    + ipso (disjoin (refl Kleene3.unknown), _).
    + match &v2 with | | | end;
        try [ex &e quodlibet | ipso (disjoin _, (refl Kleene3.unknown))].
  - intro h.
    match &h with | e | e end; leibniz &e in |- *.
    + quod idem est.
    + match &v1 with | | | end; quod idem est.
Qed.

End unknown. (* Kleene3.Weak.conjunction.unknown *)

End conjunction. (* Kleene3.Weak.conjunction *)

Module disjunction. (* Kleene3.Weak.disjunction *)

(* Kleene3.Weak.disjunction.associativity *)
Theorem associativity
  : forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      (v1 || v2) || v3 = v1 || (v2 || v3).
Proof.
  intros v1 v2 v3.
  match &v1 with | | | end; match &v2 with | | | end; match &v3 with | | | end;
    quod idem est.
Qed.

(* Kleene3.Weak.disjunction.commutativity *)
Theorem commutativity
  : forall (v1 : Kleene3) (v2 : Kleene3), v1 || v2 = v2 || v1.
Proof.
  intros v1 v2.
  match &v1 with | | | end; match &v2 with | | | end; quod idem est.
Qed.

(* Kleene3.Weak.disjunction.identity *)
Theorem identity
  : forall (v : Kleene3), (Kleene3.false || v = v) /\ (v || Kleene3.false = v).
Proof.
  intros v.
  match &v with | | | end; divide et impera; quod idem est.
Qed.

(* Kleene3.Weak.disjunction.idempotence *)
Theorem idempotence : forall (v : Kleene3), v || v = v.
Proof.
  intros v.
  match &v with | | | end; quod idem est.
Qed.

(* [unknown] decides a disjunction, where in [Kleene3.Strong] [true] does. *)
(* Kleene3.Weak.disjunction.annihilation *)
Theorem annihilation
  : forall (v : Kleene3),
      (Kleene3.unknown || v = Kleene3.unknown) /\ (v || Kleene3.unknown = Kleene3.unknown).
Proof.
  intros v.
  match &v with | | | end; divide et impera; quod idem est.
Qed.

Module left. (* Kleene3.Weak.disjunction.left *)

Module distributivity. (* Kleene3.Weak.disjunction.left.distributivity *)

Module over. (* Kleene3.Weak.disjunction.left.distributivity.over *)

(* Kleene3.Weak.disjunction.left.distributivity.over.conjunction *)
Theorem conjunction
  : forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      v1 || (v2 && v3) = (v1 || v2) && (v1 || v3).
Proof.
  intros v1 v2 v3.
  match &v1 with | | | end; match &v2 with | | | end; match &v3 with | | | end;
    quod idem est.
Qed.

End over. (* Kleene3.Weak.disjunction.left.distributivity.over *)

End distributivity. (* Kleene3.Weak.disjunction.left.distributivity *)

End left. (* Kleene3.Weak.disjunction.left *)

Module right. (* Kleene3.Weak.disjunction.right *)

Module distributivity. (* Kleene3.Weak.disjunction.right.distributivity *)

Module over. (* Kleene3.Weak.disjunction.right.distributivity.over *)

(* Kleene3.Weak.disjunction.right.distributivity.over.conjunction *)
Theorem conjunction
  : forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      (v2 && v3) || v1 = (v2 || v1) && (v3 || v1).
Proof.
  intros v1 v2 v3.
  match &v1 with | | | end; match &v2 with | | | end; match &v3 with | | | end;
    quod idem est.
Qed.

End over. (* Kleene3.Weak.disjunction.right.distributivity.over *)

End distributivity. (* Kleene3.Weak.disjunction.right.distributivity *)

End right. (* Kleene3.Weak.disjunction.right *)

Module distributivity. (* Kleene3.Weak.disjunction.distributivity *)

Module over. (* Kleene3.Weak.disjunction.distributivity.over *)

(* Kleene3.Weak.disjunction.distributivity.over.conjunction *)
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

End over. (* Kleene3.Weak.disjunction.distributivity.over *)

End distributivity. (* Kleene3.Weak.disjunction.distributivity *)

Module falsity. (* Kleene3.Weak.disjunction.falsity *)

(* Kleene3.Weak.disjunction.falsity.specification *)
Theorem specification
  : forall (v1 : Kleene3) (v2 : Kleene3),
      v1 || v2 = Kleene3.false <-> v1 = Kleene3.false /\ v2 = Kleene3.false.
Proof.
  intros v1 v2.
  divide et impera.
  - intro e.
    match &v1 with | | | end; match &v2 with | | | end;
      try [ex &e quodlibet | ipso (conjoin (refl Kleene3.false), (refl Kleene3.false))].
  - intro h.
    match &h with | e1 e2 end.
    leibniz &e1, &e2 in |- *.
    quod idem est.
Qed.

End falsity. (* Kleene3.Weak.disjunction.falsity *)

Module unknown. (* Kleene3.Weak.disjunction.unknown *)

(* Kleene3.Weak.disjunction.unknown.specification *)
Theorem specification
  : forall (v1 : Kleene3) (v2 : Kleene3),
      v1 || v2 = Kleene3.unknown <-> v1 = Kleene3.unknown \/ v2 = Kleene3.unknown.
Proof.
  intros v1 v2.
  divide et impera.
  - intro e.
    match &v1 with | | | end.
    + match &v2 with | | | end;
        try [ex &e quodlibet | ipso (disjoin _, (refl Kleene3.unknown))].
    + ipso (disjoin (refl Kleene3.unknown), _).
    + match &v2 with | | | end;
        try [ex &e quodlibet | ipso (disjoin _, (refl Kleene3.unknown))].
  - intro h.
    match &h with | e | e end; leibniz &e in |- *.
    + quod idem est.
    + match &v1 with | | | end; quod idem est.
Qed.

End unknown. (* Kleene3.Weak.disjunction.unknown *)

End disjunction. (* Kleene3.Weak.disjunction *)

Module implication. (* Kleene3.Weak.implication *)

(* Kleene3.Weak.implication.contraposition *)
Theorem contraposition
  : forall (v1 : Kleene3) (v2 : Kleene3), implies v1 v2 = implies (! v2) (! v1).
Proof.
  intros v1 v2.
  match &v1 with | | | end; match &v2 with | | | end; quod idem est.
Qed.

End implication. (* Kleene3.Weak.implication *)

Module conversion. (* Kleene3.Weak.conversion *)

(* Kleene3.Weak.conversion.conjunction *)
Theorem conjunction
  : forall (b1 : Bool) (b2 : Bool),
      Kleene3.convert.from.bool (Bool.and b1 b2)
      = Kleene3.convert.from.bool b1 && Kleene3.convert.from.bool b2.
Proof.
  intros b1 b2.
  match &b1 with | | end; match &b2 with | | end; quod idem est.
Qed.

(* Kleene3.Weak.conversion.disjunction *)
Theorem disjunction
  : forall (b1 : Bool) (b2 : Bool),
      Kleene3.convert.from.bool (Bool.or b1 b2)
      = Kleene3.convert.from.bool b1 || Kleene3.convert.from.bool b2.
Proof.
  intros b1 b2.
  match &b1 with | | end; match &b2 with | | end; quod idem est.
Qed.

(* Kleene3.Weak.conversion.implication *)
Theorem implication
  : forall (b1 : Bool) (b2 : Bool),
      Kleene3.convert.from.bool (Bool.or (Bool.negate b1) b2)
      = implies (Kleene3.convert.from.bool b1) (Kleene3.convert.from.bool b2).
Proof.
  intros b1 b2.
  match &b1 with | | end; match &b2 with | | end; quod idem est.
Qed.

End conversion. (* Kleene3.Weak.conversion *)

Module testing. (* Kleene3.Weak.testing *)

Module truth. (* Kleene3.Weak.testing.truth *)

(* Kleene3.Weak.testing.truth.conjunction *)
Theorem conjunction
  : forall (v1 : Kleene3) (v2 : Kleene3),
      Kleene3.test.true (v1 && v2) = Bool.and (Kleene3.test.true v1) (Kleene3.test.true v2).
Proof.
  intros v1 v2.
  match &v1 with | | | end; match &v2 with | | | end; quod idem est.
Qed.

End truth. (* Kleene3.Weak.testing.truth *)

Module falsity. (* Kleene3.Weak.testing.falsity *)

(* Kleene3.Weak.testing.falsity.disjunction *)
Theorem disjunction
  : forall (v1 : Kleene3) (v2 : Kleene3),
      Kleene3.test.not.false (v1 || v2)
      = Bool.or (Kleene3.test.not.false v1) (Kleene3.test.not.false v2).
Proof.
  intros v1 v2.
  match &v1 with | | | end; match &v2 with | | | end; quod idem est.
Qed.

End falsity. (* Kleene3.Weak.testing.falsity *)

End testing. (* Kleene3.Weak.testing *)

Module information. (* Kleene3.Weak.information *)

Module monotonicity. (* Kleene3.Weak.information.monotonicity *)

(* Kleene3.Weak.information.monotonicity.conjunction *)
Theorem conjunction
  : forall {v1 : Kleene3} {v1' : Kleene3} {v2 : Kleene3} {v2' : Kleene3},
      v1 [= v1' -> v2 [= v2' -> v1 && v2 [= v1' && v2'.
Proof.
  intros v1 v1' v2 v2' h1 h2.
  simpl (_ [= _) in &h1, &h2 |- *.
  match &h1 with | a1 | e1 end; match &h2 with | a2 | e2 end.
  - leibniz &a1 in |- *.
    ipso (disjoin (refl Kleene3.unknown), _).
  - leibniz &a1 in |- *.
    ipso (disjoin (refl Kleene3.unknown), _).
  - leibniz &a2 in |- *.
    match &v1 with | | | end; ipso (disjoin (refl Kleene3.unknown), _).
  - leibniz &e1, &e2 in |- *.
    ipso (disjoin _, (refl (&v1' && &v2'))).
Qed.

(* Kleene3.Weak.information.monotonicity.disjunction *)
Theorem disjunction
  : forall {v1 : Kleene3} {v1' : Kleene3} {v2 : Kleene3} {v2' : Kleene3},
      v1 [= v1' -> v2 [= v2' -> v1 || v2 [= v1' || v2'.
Proof.
  intros v1 v1' v2 v2' h1 h2.
  simpl (_ [= _) in &h1, &h2 |- *.
  match &h1 with | a1 | e1 end; match &h2 with | a2 | e2 end.
  - leibniz &a1 in |- *.
    ipso (disjoin (refl Kleene3.unknown), _).
  - leibniz &a1 in |- *.
    ipso (disjoin (refl Kleene3.unknown), _).
  - leibniz &a2 in |- *.
    match &v1 with | | | end; ipso (disjoin (refl Kleene3.unknown), _).
  - leibniz &e1, &e2 in |- *.
    ipso (disjoin _, (refl (&v1' || &v2'))).
Qed.

(* Kleene3.Weak.information.monotonicity.implication *)
Theorem implication
  : forall {v1 : Kleene3} {v1' : Kleene3} {v2 : Kleene3} {v2' : Kleene3},
      v1 [= v1' -> v2 [= v2' -> implies v1 v2 [= implies v1' v2'.
Proof.
  intros v1 v1' v2 v2' h1 h2.
  simpl implies in |- *.
  ipso
    (information.monotonicity.disjunction (Kleene3.information.monotonicity.negation &h1) &h2).
Qed.

End monotonicity. (* Kleene3.Weak.information.monotonicity *)

(* The weak result carries no more information than the strong one: where the
 * two differ, the weak one is [unknown].
 *)
Module approximation. (* Kleene3.Weak.information.approximation *)

(* Kleene3.Weak.information.approximation.conjunction *)
Theorem conjunction
  : forall (v1 : Kleene3) (v2 : Kleene3), v1 && v2 [= Kleene3.Strong.and v1 v2.
Proof.
  intros v1 v2.
  simpl (_ [= _) in |- *.
  match &v1 with | | | end; match &v2 with | | | end;
    try [ipso (disjoin (refl Kleene3.unknown), _) | ipso (disjoin _, (refl _))].
Qed.

(* Kleene3.Weak.information.approximation.disjunction *)
Theorem disjunction
  : forall (v1 : Kleene3) (v2 : Kleene3), v1 || v2 [= Kleene3.Strong.or v1 v2.
Proof.
  intros v1 v2.
  simpl (_ [= _) in |- *.
  match &v1 with | | | end; match &v2 with | | | end;
    try [ipso (disjoin (refl Kleene3.unknown), _) | ipso (disjoin _, (refl _))].
Qed.

(* Kleene3.Weak.information.approximation.implication *)
Theorem implication
  : forall (v1 : Kleene3) (v2 : Kleene3), implies v1 v2 [= Kleene3.Strong.implies v1 v2.
Proof.
  intros v1 v2.
  simpl (_ [= _) in |- *.
  match &v1 with | | | end; match &v2 with | | | end;
    try [ipso (disjoin (refl Kleene3.unknown), _) | ipso (disjoin _, (refl _))].
Qed.

End approximation. (* Kleene3.Weak.information.approximation *)

End information. (* Kleene3.Weak.information *)

End Weak. (* Kleene3.Weak *)

End Kleene3. (* Kleene3 *)

Export (notations) Kleene3.Weak.

Instance Kleene3_weak_and_monoid
  : Monoid Kleene3.Weak.and Kleene3.true :=
  {| Monoid.semigroup      :=
      {| Semi.Group.associativity := Kleene3.Weak.conjunction.associativity |}
   ; Monoid.identity       := Kleene3.Weak.conjunction.identity |}.

Instance Kleene3_weak_or_monoid
  : Monoid Kleene3.Weak.or Kleene3.false :=
  {| Monoid.semigroup      :=
      {| Semi.Group.associativity := Kleene3.Weak.disjunction.associativity |}
   ; Monoid.identity       := Kleene3.Weak.disjunction.identity |}.

Instance Kleene3_weak_and_commutative
  : Commutative Kleene3.Weak.and :=
  {| Commutative.commutativity := Kleene3.Weak.conjunction.commutativity |}.

Instance Kleene3_weak_or_commutative
  : Commutative Kleene3.Weak.or :=
  {| Commutative.commutativity := Kleene3.Weak.disjunction.commutativity |}.

Instance Kleene3_weak_and_idempotent
  : Idempotent Kleene3.Weak.and :=
  {| Idempotent.idempotence := Kleene3.Weak.conjunction.idempotence |}.

Instance Kleene3_weak_or_idempotent
  : Idempotent Kleene3.Weak.or :=
  {| Idempotent.idempotence := Kleene3.Weak.disjunction.idempotence |}.
