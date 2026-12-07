(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Commutative.
From Principia Require Import Algebra.Idempotent.
From Principia Require Import Algebra.Semi.Group.
From Principia Require Import Core.All.
From Principia Require Import Tactic.EX_FALSO_QUODLIBET.
From Principia Require Export Relation.Closure.
From Principia Require Import Relation.Lattice.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Typeclass.Comparable.

Module Ordered. (* Ordered *)

(* A three-way [compare] that decides the strict order [lt]: [Comparison.Less] is [lt m n],
 * [Comparison.Equal] is [m = n], and [Comparison.Greater], by [antisymmetry], is [lt n m].
 *)
(* Ordered.T *)
Class T {A : Type} (compare : A -> A -> Comparison) (lt : A -> A -> Prop) : Prop :=
  { transitivity
    : forall (l : A) (m : A) (n : A),
      lt l m -> lt m n -> lt l n
  ; specification
    : forall (m : A) (n : A),
      (compare m n = Comparison.Less <-> lt m n) /\ (compare m n = Comparison.Equal <-> m = n)
  ; antisymmetry
    : forall (m : A) (n : A),
      compare m n = Comparison.transpose (compare n m) }.

Abbreviation Ordered := T.

(* Ordered.equal_to *)
(* [forall {A : Type}, (A -> A -> Comparison) -> A -> A -> Bool] *)
Definition equal_to := fun {A : Type} (compare : A -> A -> Comparison) (m : A) (n : A) .
  match compare m n with
  | Comparison.Less    => false
  | Comparison.Equal   => true
  | Comparison.Greater => false
  end.

(* Ordered.less_than_or_equal_to *)
(* [forall {A : Type}, (A -> A -> Comparison) -> A -> A -> Bool] *)
Definition less_than_or_equal_to := fun {A : Type} (compare : A -> A -> Comparison) (m : A) (n : A) .
  match compare m n with
  | Comparison.Less    => true
  | Comparison.Equal   => true
  | Comparison.Greater => false
  end.

(* Ordered.less_than *)
(* [forall {A : Type}, (A -> A -> Comparison) -> A -> A -> Bool] *)
Definition less_than := fun {A : Type} (compare : A -> A -> Comparison) (m : A) (n : A) .
  match compare m n with
  | Comparison.Less    => true
  | Comparison.Equal   => false
  | Comparison.Greater => false
  end.

(* Ordered.greater_than_or_equal_to *)
(* [forall {A : Type}, (A -> A -> Comparison) -> A -> A -> Bool] *)
Definition greater_than_or_equal_to :=
  fun {A : Type} (compare : A -> A -> Comparison) (m : A) (n : A) .
  match compare m n with
  | Comparison.Less    => false
  | Comparison.Equal   => true
  | Comparison.Greater => true
  end.

(* Ordered.greater_than *)
(* [forall {A : Type}, (A -> A -> Comparison) -> A -> A -> Bool] *)
Definition greater_than := fun {A : Type} (compare : A -> A -> Comparison) (m : A) (n : A) .
  match compare m n with
  | Comparison.Less    => false
  | Comparison.Equal   => false
  | Comparison.Greater => true
  end.

(* Ordered.min *)
(* [forall {A : Type}, (A -> A -> Comparison) -> A -> A -> A] *)
Definition min := fun {A : Type} (compare : A -> A -> Comparison) (m : A) (n : A) .
  match compare m n with
  | Comparison.Less    => m
  | Comparison.Equal   => m
  | Comparison.Greater => n
  end.

(* Ordered.max *)
(* [forall {A : Type}, (A -> A -> Comparison) -> A -> A -> A] *)
Definition max := fun {A : Type} (compare : A -> A -> Comparison) (m : A) (n : A) .
  match compare m n with
  | Comparison.Less    => n
  | Comparison.Equal   => m
  | Comparison.Greater => m
  end.

Module comparison. (* Ordered.comparison *)

(* Ordered.comparison.reflexivity *)
Theorem reflexivity
  : forall {A : Type}
      {compare : A -> A -> Comparison}
      {lt : A -> A -> Prop}
      {C : Ordered compare lt}
      (n : A),
    compare n n = Comparison.Equal.
Proof.
  intros A compare lt C n.
  match (Ordered.specification n n) with | _ s end.
  ipso (modus aequans s, (refl n)).
Qed.

Module strict. (* Ordered.comparison.strict *)

(* Ordered.comparison.strict.specification *)
Theorem specification
  : forall {A : Type}
      {compare : A -> A -> Comparison}
      {lt : A -> A -> Prop}
      {C : Ordered compare lt}
      (m : A) (n : A),
    compare m n = Comparison.Less <-> lt m n.
Proof.
  intros A compare lt C m n.
  match (Ordered.specification m n) with | s _ end.
  ipso s.
Qed.

Module transposition. (* Ordered.comparison.strict.transposition *)

(* [Comparison.Greater] is [Comparison.Less] read from the other side. *)
(* Ordered.comparison.strict.transposition.specification *)
Theorem specification
  : forall {A : Type}
      {compare : A -> A -> Comparison}
      {lt : A -> A -> Prop}
      {C : Ordered compare lt}
      (m : A) (n : A),
    compare m n = Comparison.Greater <-> lt n m.
Proof.
  intros A compare lt C m n.
  leibniz (Ordered.antisymmetry m n) in |- *.
  divide et impera.
  - intro e.
    match (compare n m) with | | | end |- c.
    + match (Ordered.specification n m) with | s _ end.
      ipso (modus aequans s, c).
    + ex e quodlibet.
    + ex e quodlibet.
  - intro h.
    match (Ordered.specification n m) with | s _ end.
    modus aequans s, h |- e.
    leibniz e in |- *.
    quod idem est.
Qed.

End transposition. (* Ordered.comparison.strict.transposition *)

End strict. (* Ordered.comparison.strict *)

Module equality. (* Ordered.comparison.equality *)

(* Ordered.comparison.equality.specification *)
Theorem specification
  : forall {A : Type}
      {compare : A -> A -> Comparison}
      {lt : A -> A -> Prop}
      {C : Ordered compare lt}
      (m : A) (n : A),
    compare m n = Comparison.Equal <-> m = n.
Proof.
  intros A compare lt C m n.
  match (Ordered.specification m n) with | _ s end.
  ipso s.
Qed.

(* Ordered.comparison.equality.reflection *)
Theorem reflection
  : forall {A : Type}
      {compare : A -> A -> Comparison}
      {lt : A -> A -> Prop}
      {C : Ordered compare lt}
      (m : A) (n : A),
    equal_to compare m n = true <-> m = n.
Proof.
  intros A compare lt C m n.
  simpl equal_to in |- *.
  divide et impera.
  - intro e.
    match (compare m n) with | | | end |- c; try? [ex e quodlibet].
    match (Ordered.specification m n) with | _ s end.
    ipso (modus aequans s, c).
  - intro h.
    match (Ordered.specification m n) with | _ s end.
    leibniz (modus aequans s, h) in |- *.
    quod idem est.
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Ordered.comparison.equality.reflection) :: known ().

(* Ordered.comparison.equality.refutation *)
Theorem refutation
  : forall {A : Type}
      {compare : A -> A -> Comparison}
      {lt : A -> A -> Prop}
      {C : Ordered compare lt}
      (m : A) (n : A),
    equal_to compare m n = false <-> ~ (m = n).
Proof.
  intros A compare lt C m n.
  simpl equal_to in |- *.
  match (compare &m &n) with | | | end |- c.
  - divide et impera.
    + intro e.
      simpl (~ _) in |- *.
      intro same.
      leibniz &same, (comparison.reflexivity &n) in &c.
      ex &c quodlibet.
    + intro h.
      quod idem est.
  - divide et impera.
    + intro e.
      ex &e quodlibet.
    + intro h.
      match (Ordered.specification &m &n) with | _ s end.
      ex (&h (modus aequans &s, &c)) quodlibet.
  - divide et impera.
    + intro e.
      simpl (~ _) in |- *.
      intro same.
      leibniz &same, (comparison.reflexivity &n) in &c.
      ex &c quodlibet.
    + intro h.
      quod idem est.
Qed.

End equality. (* Ordered.comparison.equality *)

End comparison. (* Ordered.comparison *)

Module order. (* Ordered.order *)

Module strict. (* Ordered.order.strict *)

(* Ordered.order.strict.irreflexivity *)
Theorem irreflexivity
  : forall {A : Type}
      {compare : A -> A -> Comparison}
      {lt : A -> A -> Prop}
      {C : Ordered compare lt}
      (n : A),
    ~ (lt n n).
Proof.
  intros A compare lt C n.
  simpl (~ _) in |- *.
  intro h.
  modus aequans (comparison.strict.specification n n), h |- c.
  leibniz (comparison.reflexivity n) in c.
  ex c quodlibet.
Qed.

(* Ordered.order.strict.trichotomy *)
Theorem trichotomy
  : forall {A : Type}
      {compare : A -> A -> Comparison}
      {lt : A -> A -> Prop}
      {C : Ordered compare lt}
      (m : A) (n : A),
    lt m n \/ m = n \/ lt n m.
Proof.
  intros A compare lt C m n.
  match (compare m n) with | | | end |- c.
  - match (Ordered.specification m n) with | s _ end.
    modus aequans s, c |- h.
    ipso (disjoin h, _).
  - match (Ordered.specification m n) with | _ s end.
    modus aequans s, c |- h.
    ipso (disjoin _, (disjoin h, _)).
  - modus aequans (comparison.strict.transposition.specification m n), c |- h.
    ipso (disjoin _, (disjoin _, h)).
Qed.

(* Ordered.order.strict.reflection *)
Theorem reflection
  : forall {A : Type}
      {compare : A -> A -> Comparison}
      {lt : A -> A -> Prop}
      {C : Ordered compare lt}
      (m : A) (n : A),
    Ordered.less_than compare m n = true <-> lt m n.
Proof.
  intros A compare lt C m n.
  simpl Ordered.less_than in |- *.
  match (compare &m &n) with | | | end |- c.
  - divide et impera.
    + intro e.
      ipso (modus aequans (comparison.strict.specification &m &n), &c).
    + intro h.
      quod idem est.
  - divide et impera.
    + intro e.
      ex &e quodlibet.
    + intro h.
      let proof same := modus aequans (comparison.equality.specification &m &n), &c.
      leibniz &same in &h.
      ex (order.strict.irreflexivity &n &h) quodlibet.
  - divide et impera.
    + intro e.
      ex &e quodlibet.
    + intro h.
      let proof reversed :=
        modus aequans (comparison.strict.transposition.specification &m &n), &c.
      ex (order.strict.irreflexivity &m (Ordered.transitivity &m &n &m &h &reversed)) quodlibet.
Qed.

(* Ordered.order.strict.refutation *)
Theorem refutation
  : forall {A : Type}
      {compare : A -> A -> Comparison}
      {lt : A -> A -> Prop}
      {C : Ordered compare lt}
      (m : A) (n : A),
    Ordered.less_than compare m n = false <-> Closure.Reflexive lt n m.
Proof.
  intros A compare lt C m n.
  simpl Ordered.less_than, Closure.Reflexive in |- *.
  match (compare &m &n) with | | | end |- c.
  - divide et impera.
    + intro e.
      ex &e quodlibet.
    + intro h.
      let proof smaller := modus aequans (comparison.strict.specification &m &n), &c.
      match &h with | same | greater end.
      * leibniz &same in &smaller.
        ex (order.strict.irreflexivity &m &smaller) quodlibet.
      * ex (order.strict.irreflexivity &m (Ordered.transitivity &m &n &m &smaller &greater))
          quodlibet.
  - divide et impera.
    + intro e.
      let proof same := modus aequans (comparison.equality.specification &m &n), &c.
      ipso (disjoin (symm &same), _).
    + intro h.
      quod idem est.
  - divide et impera.
    + intro e.
      ipso (disjoin _, (modus aequans (comparison.strict.transposition.specification &m &n), &c)).
    + intro h.
      quod idem est.
Qed.

(* [m] is less than [n] exactly when [n] is not less than or equal to [m]. *)
(* Ordered.order.strict.complement *)
Theorem complement
  : forall {A : Type}
      {compare : A -> A -> Comparison}
      {lt : A -> A -> Prop}
      {C : Ordered compare lt}
      (m : A) (n : A),
    Ordered.less_than compare m n = Bool.negate (less_than_or_equal_to compare n m).
Proof.
  intros A compare lt C m n.
  simpl Ordered.less_than, less_than_or_equal_to in |- *.
  leibniz (Ordered.antisymmetry &n &m) in |- *.
  match (compare &m &n) with | | | end; quod idem est.
Qed.

(* Ordered.order.strict.transposition *)
Theorem transposition
  : forall {A : Type}
      {compare : A -> A -> Comparison}
      {lt : A -> A -> Prop}
      {C : Ordered compare lt}
      (m : A) (n : A),
    greater_than compare m n = Ordered.less_than compare n m.
Proof.
  intros A compare lt C m n.
  simpl greater_than, Ordered.less_than in |- *.
  leibniz (Ordered.antisymmetry &n &m) in |- *.
  match (compare &m &n) with | | | end; quod idem est.
Qed.

End strict. (* Ordered.order.strict *)

(* Ordered.order.reflection *)
Theorem reflection
  : forall {A : Type}
      {compare : A -> A -> Comparison}
      {lt : A -> A -> Prop}
      {C : Ordered compare lt}
      (m : A) (n : A),
    less_than_or_equal_to compare m n = true <-> Closure.Reflexive lt m n.
Proof.
  intros A compare lt C m n.
  simpl less_than_or_equal_to in |- *.
  simpl Closure.Reflexive in |- *.
  match (compare m n) with | | | end |- c.
  - divide et impera.
    + intro e.
      match (Ordered.specification m n) with | s _ end.
      ipso (disjoin _, (modus aequans s, c)).
    + intro h.
      quod idem est.
  - divide et impera.
    + intro e.
      match (Ordered.specification m n) with | _ s end.
      ipso (disjoin (modus aequans s, c), _).
    + intro h.
      quod idem est.
  - divide et impera.
    + intro e.
      ex e quodlibet.
    + intro h.
      match h with | e | lt1 end.
      * match (Ordered.specification m n) with | _ s end.
        modus aequans s, e |- e'.
        leibniz e' in c.
        ex c quodlibet.
      * match (Ordered.specification m n) with | s _ end.
        modus aequans s, lt1 |- e.
        leibniz e in c.
        ex c quodlibet.
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Ordered.order.reflection) :: known ().

(* Ordered.order.refutation *)
Theorem refutation
  : forall {A : Type}
      {compare : A -> A -> Comparison}
      {lt : A -> A -> Prop}
      {C : Ordered compare lt}
      (m : A) (n : A),
    less_than_or_equal_to compare m n = false <-> lt n m.
Proof.
  intros A compare lt C m n.
  simpl less_than_or_equal_to in |- *.
  match (compare &m &n) with | | | end |- c.
  - divide et impera.
    + intro e.
      ex &e quodlibet.
    + intro h.
      let proof smaller := modus aequans (comparison.strict.specification &m &n), &c.
      ex (order.strict.irreflexivity &m (Ordered.transitivity &m &n &m &smaller &h)) quodlibet.
  - divide et impera.
    + intro e.
      ex &e quodlibet.
    + intro h.
      let proof same := modus aequans (comparison.equality.specification &m &n), &c.
      leibniz &same in &h.
      ex (order.strict.irreflexivity &n &h) quodlibet.
  - divide et impera.
    + intro e.
      ipso (modus aequans (comparison.strict.transposition.specification &m &n), &c).
    + intro h.
      quod idem est.
Qed.

(* Ordered.order.transposition *)
Theorem transposition
  : forall {A : Type}
      {compare : A -> A -> Comparison}
      {lt : A -> A -> Prop}
      {C : Ordered compare lt}
      (m : A) (n : A),
    greater_than_or_equal_to compare m n = less_than_or_equal_to compare n m.
Proof.
  intros A compare lt C m n.
  simpl greater_than_or_equal_to, less_than_or_equal_to in |- *.
  leibniz (Ordered.antisymmetry &n &m) in |- *.
  match (compare &m &n) with | | | end; quod idem est.
Qed.

End order. (* Ordered.order *)

(* [lt] is a strict total order. Declared ahead of [minimum] and [maximum],
 * whose proofs need them; the [<=] of [lt] is then an [Order.Total] by
 * [Closure_Reflexive_total_order].
 *)

Section Strict.

Context
  {A : Type}
  {compare : A -> A -> Comparison}
  {lt : A -> A -> Prop}
  {C : Ordered compare lt}.

#[export] Instance Ordered_strict_partial_order
  : Order.Partial.Strict lt :=
  {| Order.Partial.Strict.irreflexivity :=
      {| Irreflexive.irreflexivity := order.strict.irreflexivity |}
   ; Order.Partial.Strict.transitivity  :=
      {| Transitive.transitivity   := Ordered.transitivity |} |}.

#[export] Instance Ordered_strict_total_order
  : Order.Total.Strict lt :=
  {| Order.Total.Strict.partial    := Ordered_strict_partial_order
   ; Order.Total.Strict.trichotomy :=
      {| Trichotomous.trichotomy := order.strict.trichotomy |} |}.

End Strict.

Module minimum. (* Ordered.minimum *)

(* Ordered.minimum.specification *)
Theorem specification
  : forall {A : Type}
      {compare : A -> A -> Comparison}
      {lt : A -> A -> Prop}
      {C : Ordered compare lt}
      (m : A) (n : A),
    min compare m n = m <-> Closure.Reflexive lt m n.
Proof.
  intros A compare lt C m n.
  simpl min in |- *.
  simpl Closure.Reflexive in |- *.
  divide et impera.
  - intro e.
    match (compare m n) with | | | end |- c.
    + match (Ordered.specification m n) with | s _ end.
      ipso (disjoin _, (modus aequans s, c)).
    + match (Ordered.specification m n) with | _ s end.
      ipso (disjoin (modus aequans s, c), _).
    + ipso (disjoin (symm e), _).
  - intro h.
    match (compare m n) with | | | end |- c; try? [quod idem est].
    match h with | e | lt1 end.
    + ipso e.
    + match (Ordered.specification m n) with | s _ end.
      modus aequans s, lt1 |- e.
      leibniz e in c.
      ex c quodlibet.
Qed.

Module left. (* Ordered.minimum.left *)

(* Ordered.minimum.left.projection *)
Lemma projection
  : forall {A : Type}
      {compare : A -> A -> Comparison}
      {lt : A -> A -> Prop}
      {C : Ordered compare lt}
      (l : A) (r : A),
    Closure.Reflexive lt (min compare l r) l.
Proof.
  intros A compare lt C l r.
  simpl min in |- *.
  simpl Closure.Reflexive in |- *.
  match (compare l r) with | | | end |- c; try? [ipso (disjoin (refl l), _)].
  ipso (disjoin _, (modus aequans
                      (comparison.strict.transposition.specification l r), c)).
Qed.

End left. (* Ordered.minimum.left *)

Module right. (* Ordered.minimum.right *)

(* Ordered.minimum.right.projection *)
Lemma projection
  : forall {A : Type}
      {compare : A -> A -> Comparison}
      {lt : A -> A -> Prop}
      {C : Ordered compare lt}
      (l : A) (r : A),
    Closure.Reflexive lt (min compare l r) r.
Proof.
  intros A compare lt C l r.
  simpl min in |- *.
  simpl Closure.Reflexive in |- *.
  match (compare l r) with | | | end |- c.
  - match (Ordered.specification l r) with | s _ end.
    ipso (disjoin _, (modus aequans s, c)).
  - match (Ordered.specification l r) with | _ s end.
    ipso (disjoin (modus aequans s, c), _).
  - ipso (disjoin (refl r), _).
Qed.

End right. (* Ordered.minimum.right *)

(* Ordered.minimum.universality *)
Theorem universality
  : forall {A : Type}
      {compare : A -> A -> Comparison}
      {lt : A -> A -> Prop}
      {C : Ordered compare lt}
      (k : A) (m : A) (n : A),
    Closure.Reflexive lt k m -> Closure.Reflexive lt k n -> Closure.Reflexive lt k (min compare m n).
Proof.
  intros A c lt C k m n h1 h2.
  simpl min in |- *.
  match (c m n) with | | | end; ut supra.
Qed.

(* Ordered.minimum.commutativity *)
Theorem commutativity
  : forall {A : Type}
      {compare : A -> A -> Comparison}
      {lt : A -> A -> Prop}
      {C : Ordered compare lt}
      (m : A) (n : A),
    min compare m n = min compare n m.
Proof.
  intros A c lt C m n.
  let proof facto := Closure.Reflexive.antisymmetry (min c m n) (min c n m)
    (minimum.universality
      (min c m n) n m
      (minimum.right.projection m n) (minimum.left.projection m n))
    (minimum.universality
      (min c n m) m n
      (minimum.right.projection n m) (minimum.left.projection n m)).
  ipso facto.
Qed.

(* Ordered.minimum.associativity *)
Theorem associativity
  : forall {A : Type}
      {compare : A -> A -> Comparison}
      {lt : A -> A -> Prop}
      {C : Ordered compare lt}
      (l : A) (m : A) (n : A),
    min compare (min compare l m) n = min compare l (min compare m n).
Proof.
  intros A c lt C l m n.
  lemma forth : Closure.Reflexive &lt (min &c (min &c &l &m) &n) (min &c &l (min &c &m &n)).
  {
    let proof below_l := euclid min c (min c l m) n
      <= min c l m   per minimum.left.projection (min c l m) n
      <= l           per minimum.left.projection l m.
    let proof below_m := euclid min c (min c l m) n
      <= min c l m   per minimum.left.projection (min c l m) n
      <= m           per minimum.right.projection l m.
    let proof facto := minimum.universality
      (min c (min c l m) n) l (min c m n)
      &below_l
      (minimum.universality
        (min c (min c l m) n) m n
        &below_m
        (minimum.right.projection (min c l m) n)).
    ipso facto.
  }
  lemma back : Closure.Reflexive &lt (min &c &l (min &c &m &n)) (min &c (min &c &l &m) &n).
  {
    let proof below_m := euclid min c l (min c m n)
      <= min c m n   per minimum.right.projection l (min c m n)
      <= m           per minimum.left.projection m n.
    let proof below_n := euclid min c l (min c m n)
      <= min c m n   per minimum.right.projection l (min c m n)
      <= n           per minimum.right.projection m n.
    let proof facto := minimum.universality
      (min c l (min c m n))
      (min c l m)
      n
      (minimum.universality
        (min c l (min c m n)) l m
        (minimum.left.projection l (min c m n))
        &below_m)
      &below_n.
    ipso facto.
  }
  let proof facto := Closure.Reflexive.antisymmetry
    (min c (min c l m) n)
    (min c l (min c m n))
    &forth &back.
  ipso facto.
Qed.

(* Ordered.minimum.idempotence *)
Theorem idempotence
  : forall {A : Type}
      {compare : A -> A -> Comparison}
      {lt : A -> A -> Prop}
      {C : Ordered compare lt}
      (n : A),
    min compare n n = n.
Proof.
  intros A c lt C n.
  simpl min in |- *.
  leibniz (comparison.reflexivity n) in |- *.
  quod idem est.
Qed.

End minimum. (* Ordered.minimum *)

Module maximum. (* Ordered.maximum *)

(* Ordered.maximum.specification *)
Theorem specification
  : forall {A : Type}
      {compare : A -> A -> Comparison}
      {lt : A -> A -> Prop}
      {C : Ordered compare lt}
      (m : A) (n : A),
    max compare m n = m <-> Closure.Reflexive lt n m.
Proof.
  intros A compare lt C m n.
  simpl max in |- *.
  simpl Closure.Reflexive in |- *.
  divide et impera.
  - intro e.
    match (compare m n) with | | | end |- c.
    + ipso (disjoin e, _).
    + match (Ordered.specification m n) with | _ s end.
      modus aequans s, c |- e'.
      ipso (disjoin (symm e'), _).
    + ipso (disjoin _, (modus aequans
                          (comparison.strict.transposition.specification m n), c)).
  - intro h.
    match (compare m n) with | | | end |- c; try? [quod idem est].
    match h with | e | gt end.
    + ipso e.
    + modus aequans (comparison.strict.transposition.specification m n), &gt |- e.
      leibniz e in c.
      ex c quodlibet.
Qed.

Module right. (* Ordered.maximum.right *)

(* Ordered.maximum.right.injection *)
Lemma injection
  : forall {A : Type}
      {compare : A -> A -> Comparison}
      {lt : A -> A -> Prop}
      {C : Ordered compare lt}
      (l : A) (r : A),
    Closure.Reflexive lt r (max compare l r).
Proof.
  intros A compare lt C l r.
  simpl max in |- *.
  simpl Closure.Reflexive in |- *.
  match (compare l r) with | | | end |- c.
  - ipso (disjoin (refl r), _).
  - match (Ordered.specification l r) with | _ s end.
    modus aequans s, c |- e.
    ipso (disjoin (symm e), _).
  - ipso (disjoin _, (modus aequans
                        (comparison.strict.transposition.specification l r), c)).
Qed.

End right. (* Ordered.maximum.right *)

(* Ordered.maximum.universality *)
Theorem universality
  : forall {A : Type}
      {compare : A -> A -> Comparison}
      {lt : A -> A -> Prop}
      {C : Ordered compare lt}
      (k : A)
      (m : A) (n : A),
    Closure.Reflexive lt m k -> Closure.Reflexive lt n k -> Closure.Reflexive lt (max compare m n) k.
Proof.
  intros A c lt C k m n h1 h2.
  simpl max in |- *.
  match (c m n) with | | | end; ut supra.
Qed.

Module left. (* Ordered.maximum.left *)

(* Ordered.maximum.left.injection *)
Lemma injection
  : forall {A : Type}
      {compare : A -> A -> Comparison}
      {lt : A -> A -> Prop}
      {C : Ordered compare lt}
      (l : A) (r : A),
    Closure.Reflexive lt l (max compare l r).
Proof.
  intros A compare lt C l r.
  simpl max in |- *.
  simpl Closure.Reflexive in |- *.
  match (compare l r) with | | | end |- c; try? [ipso (disjoin (refl l), _)].
  match (Ordered.specification l r) with | s _ end.
  ipso (disjoin _, (modus aequans s, c)).
Qed.

Module distributivity. (* Ordered.maximum.left.distributivity *)

(* By the two cases [b <= c] and [c <= b], where [max b c] is below [c] or below [b]. *)
(* Ordered.maximum.left.distributivity.minimum *)
Local Lemma minimum
  : forall {A : Type}
      {compare : A -> A -> Comparison}
      {lt : A -> A -> Prop}
      {C : Ordered compare lt}
      (a : A) (b : A) (c : A),
    min compare a (max compare b c) = max compare (min compare a b) (min compare a c).
Proof.
  intros A compare lt C a b c.
  lemma forth
    : Closure.Reflexive &lt (min &compare &a (max &compare &b &c))
        (max &compare (min &compare &a &b) (min &compare &a &c)).
  {
    match (Closure.Reflexive.totality &b &c) with | bc | cb end.
    - let proof top : Closure.Reflexive &lt (max &compare &b &c) &c :=
        maximum.universality &c &b &c &bc (Closure.Reflexive.reflexivity &c).
      let proof narrowed := euclid min &compare &a (max &compare &b &c)
        <= max &compare &b &c   per minimum.right.projection &a (max &compare &b &c)
        <= &c                   per &top.
      let proof below : Closure.Reflexive &lt (min &compare &a (max &compare &b &c)) (min &compare &a &c) :=
        minimum.universality (min &compare &a (max &compare &b &c)) &a &c
          (minimum.left.projection &a (max &compare &b &c)) &narrowed.
      euclid min &compare &a (max &compare &b &c)
        <= min &compare &a &c   per &below
        <= max &compare (min &compare &a &b) (min &compare &a &c)
             per maximum.right.injection (min &compare &a &b) (min &compare &a &c).
    - let proof top : Closure.Reflexive &lt (max &compare &b &c) &b :=
        maximum.universality &b &b &c (Closure.Reflexive.reflexivity &b) &cb.
      let proof narrowed := euclid min &compare &a (max &compare &b &c)
        <= max &compare &b &c   per minimum.right.projection &a (max &compare &b &c)
        <= &b                   per &top.
      let proof below : Closure.Reflexive &lt (min &compare &a (max &compare &b &c)) (min &compare &a &b) :=
        minimum.universality (min &compare &a (max &compare &b &c)) &a &b
          (minimum.left.projection &a (max &compare &b &c)) &narrowed.
      euclid min &compare &a (max &compare &b &c)
        <= min &compare &a &b   per &below
        <= max &compare (min &compare &a &b) (min &compare &a &c)
             per maximum.left.injection (min &compare &a &b) (min &compare &a &c).
  }
  lemma back
    : Closure.Reflexive &lt (max &compare (min &compare &a &b) (min &compare &a &c))
        (min &compare &a (max &compare &b &c)).
  {
    let proof within_b := euclid min &compare &a &b
      <= &b                   per minimum.right.projection &a &b
      <= max &compare &b &c   per maximum.left.injection &b &c.
    let proof within_c := euclid min &compare &a &c
      <= &c                   per minimum.right.projection &a &c
      <= max &compare &b &c   per maximum.right.injection &b &c.
    ipso
      (maximum.universality (min &compare &a (max &compare &b &c)) (min &compare &a &b) (min &compare &a &c)
        (minimum.universality (min &compare &a &b) &a (max &compare &b &c)
          (minimum.left.projection &a &b) &within_b)
        (minimum.universality (min &compare &a &c) &a (max &compare &b &c)
          (minimum.left.projection &a &c) &within_c)).
  }
  ipso (Closure.Reflexive.antisymmetry _ _ &forth &back).
Qed.

End distributivity. (* Ordered.maximum.left.distributivity *)

End left. (* Ordered.maximum.left *)

(* Ordered.maximum.commutativity *)
Theorem commutativity
  : forall {A : Type}
      {compare : A -> A -> Comparison}
      {lt : A -> A -> Prop}
      {C : Ordered compare lt}
      (m : A) (n : A),
    max compare m n = max compare n m.
Proof.
  intros A c lt C m n.
  let proof facto := Closure.Reflexive.antisymmetry (max c m n) (max c n m)
    (maximum.universality
      (max c n m) m n
      (maximum.right.injection n m) (maximum.left.injection n m))
    (maximum.universality
      (max c m n) n m
      (maximum.right.injection m n) (maximum.left.injection m n)).
  ipso facto.
Qed.

(* Ordered.maximum.associativity *)
Theorem associativity
  : forall {A : Type}
      {compare : A -> A -> Comparison}
      {lt : A -> A -> Prop}
      {C : Ordered compare lt}
      (l : A) (m : A) (n : A),
    max compare (max compare l m) n = max compare l (max compare m n).
Proof.
  intros A c lt C l m n.
  lemma forth : Closure.Reflexive &lt (max &c (max &c &l &m) &n) (max &c &l (max &c &m &n)).
  {
    let proof above_m := euclid m
      <= max c m n             per maximum.left.injection m n
      <= max c l (max c m n)   per maximum.right.injection l (max c m n).
    let proof above_n := euclid n
      <= max c m n             per maximum.right.injection m n
      <= max c l (max c m n)   per maximum.right.injection l (max c m n).
    let proof facto := maximum.universality
      (max c l (max c m n))
      (max c l m)
      n
      (maximum.universality
        (max c l (max c m n)) l m
        (maximum.left.injection l (max c m n))
        &above_m)
      &above_n.
    ipso facto.
  }
  lemma back : Closure.Reflexive &lt (max &c &l (max &c &m &n)) (max &c (max &c &l &m) &n).
  {
    let proof above_l := euclid l
      <= max c l m             per maximum.left.injection l m
      <= max c (max c l m) n   per maximum.left.injection (max c l m) n.
    let proof above_m := euclid m
      <= max c l m             per maximum.right.injection l m
      <= max c (max c l m) n   per maximum.left.injection (max c l m) n.
    let proof facto := maximum.universality
      (max c (max c l m) n)
      l (max c m n)
      &above_l
      (maximum.universality
        (max c (max c l m) n) m n
        &above_m
        (maximum.right.injection (max c l m) n)).
    ipso facto.
  }
  let proof facto := Closure.Reflexive.antisymmetry
    (max c (max c l m) n)
    (max c l (max c m n))
    &forth &back.
  ipso facto.
Qed.

(* Ordered.maximum.idempotence *)
Theorem idempotence
  : forall {A : Type}
      {compare : A -> A -> Comparison}
      {lt : A -> A -> Prop}
      {C : Ordered compare lt}
      (n : A),
    max compare n n = n.
Proof.
  intros A c lt C n.
  simpl max in |- *.
  leibniz (comparison.reflexivity n) in |- *.
  quod idem est.
Qed.

End maximum. (* Ordered.maximum *)

End Ordered. (* Ordered *)

Abbreviation Ordered := Ordered.T.

#[export] Existing Instance Ordered.Ordered_strict_partial_order.
#[export] Existing Instance Ordered.Ordered_strict_total_order.

Section Orders.

Context
  {A : Type}
  {compare : A -> A -> Comparison}
  {lt : A -> A -> Prop}
  {C : Ordered compare lt}.

(* An ordered type tells its values apart by [Ordered.equal_to]. *)
#[export] Instance Ordered_comparable
  : Comparable A :=
  {| Comparable.equal_to := Ordered.equal_to compare
   ; Comparable.reflection := Ordered.comparison.equality.reflection |}.

(* [min] and [max] of every ordered type, such as [Nat0.min], which is
 * [Ordered.min Nat0.compare].
 *)
#[export] Instance Ordered_min_idempotent
  : Idempotent (Ordered.min compare) :=
  {| Idempotent.idempotence := Ordered.minimum.idempotence |}.

#[export] Instance Ordered_max_idempotent
  : Idempotent (Ordered.max compare) :=
  {| Idempotent.idempotence := Ordered.maximum.idempotence |}.

#[export] Instance Ordered_min_semigroup
  : Semi.Group (Ordered.min compare) :=
  {| Semi.Group.associativity := Ordered.minimum.associativity |}.

#[export] Instance Ordered_max_semigroup
  : Semi.Group (Ordered.max compare) :=
  {| Semi.Group.associativity := Ordered.maximum.associativity |}.

#[export] Instance Ordered_min_commutative
  : Commutative (Ordered.min compare) :=
  {| Commutative.commutativity := Ordered.minimum.commutativity |}.

#[export] Instance Ordered_max_commutative
  : Commutative (Ordered.max compare) :=
  {| Commutative.commutativity := Ordered.maximum.commutativity |}.

(* Under the [<=] of [lt], [min] is the greatest lower bound and [max] the least upper bound. *)
#[export] Instance Ordered_min_max_lattice
  : Lattice (Closure.Reflexive lt) (Ordered.min compare) (Ordered.max compare) :=
  {| Lattice.pre := Order.Partial.pre
  ; Lattice.infimum :=
      fun (a : A) (b : A) (c : A) .
        Biconditional.introduction
          (fun (h : Closure.Reflexive lt c (Ordered.min compare a b)) .
            conjoin
              (Closure.Reflexive.transitivity c (Ordered.min compare a b) a h
                (Ordered.minimum.left.projection a b)),
              (Closure.Reflexive.transitivity c (Ordered.min compare a b) b h
                (Ordered.minimum.right.projection a b)))
          (Biconditional.backward.elimination
            (Conjunction.currying _ _ _) (Ordered.minimum.universality c a b))
  ; Lattice.supremum :=
      fun (a : A) (b : A) (c : A) .
        Biconditional.introduction
          (fun (h : Closure.Reflexive lt (Ordered.max compare a b) c) .
            conjoin
              (Closure.Reflexive.transitivity a (Ordered.max compare a b) c
                (Ordered.maximum.left.injection a b) h),
              (Closure.Reflexive.transitivity b (Ordered.max compare a b) c
                (Ordered.maximum.right.injection a b) h))
          (Biconditional.backward.elimination
            (Conjunction.currying _ _ _) (Ordered.maximum.universality c a b)) |}.

(* The [min] of every ordered type distributes over its [max]. *)
#[export] Instance Ordered_min_max_distributive_lattice
  : Lattice.Distributive (Closure.Reflexive lt) (Ordered.min compare) (Ordered.max compare) :=
  {| Lattice.Distributive.lattice := Ordered_min_max_lattice
  ; Lattice.Distributive.distributivity :=
      fun (a : A) (b : A) (c : A) .
        Identity.Leibniz
          (fun (d : A) . Lattice.Equivalent (Ordered.min compare a (Ordered.max compare b c)) d)
          (Ordered.maximum.left.distributivity.minimum a b c)
          (Lattice.equivalence.reflexivity (Ordered.min compare a (Ordered.max compare b c))) |}.

End Orders.
