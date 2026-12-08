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

(* A strict total order [lt] on a type whose values [Comparable] tells apart, decided by
 * [less_than].
 *)
(* Ordered.T *)
Class T {A : Type} {E : Comparable A} (lt : A -> A -> Prop) : Type :=
  { less_than
    : A -> A -> Bool
  ; reflection
    : forall (m : A) (n : A),
      less_than m n = true <-> lt m n
  ; irreflexivity
    : forall (n : A),
      ~ (lt n n)
  ; transitivity
    : forall (l : A) (m : A) (n : A),
      lt l m -> lt m n -> lt l n
  ; trichotomy
    : forall (m : A) (n : A),
      lt m n \/ m = n \/ lt n m }.

Arguments less_than : simpl never.

Abbreviation Ordered := T.

(* [Comparison.Equal] where [Comparable] finds the values equal; otherwise [less_than]
 * decides between the other two.
 *)
(* Ordered.compare *)
(* [forall {A : Type} {E : Comparable A} {lt : A -> A -> Prop},
 *   Ordered lt -> A -> A -> Comparison]
 *)
Definition compare
  := fun {A : Type} {E : Comparable A} {lt : A -> A -> Prop} {O : Ordered lt} (m : A) (n : A) .
  match Comparable.equal_to m n with
  | true  => Comparison.Equal
  | false =>
      match Ordered.less_than m n with
      | true  => Comparison.Less
      | false => Comparison.Greater
      end
  end.

(* Ordered.less_than_or_equal_to *)
(* [forall {A : Type} {E : Comparable A} {lt : A -> A -> Prop}, Ordered lt -> A -> A -> Bool] *)
Definition less_than_or_equal_to
  := fun {A : Type} {E : Comparable A} {lt : A -> A -> Prop} {O : Ordered lt} (m : A) (n : A) .
  Bool.negate (Ordered.less_than n m).

(* Ordered.greater_than *)
(* [forall {A : Type} {E : Comparable A} {lt : A -> A -> Prop}, Ordered lt -> A -> A -> Bool] *)
Definition greater_than
  := fun {A : Type} {E : Comparable A} {lt : A -> A -> Prop} {O : Ordered lt} (m : A) (n : A) .
  Ordered.less_than n m.

(* Ordered.greater_than_or_equal_to *)
(* [forall {A : Type} {E : Comparable A} {lt : A -> A -> Prop}, Ordered lt -> A -> A -> Bool] *)
Definition greater_than_or_equal_to
  := fun {A : Type} {E : Comparable A} {lt : A -> A -> Prop} {O : Ordered lt} (m : A) (n : A) .
  less_than_or_equal_to n m.

(* Ordered.min *)
(* [forall {A : Type} {E : Comparable A} {lt : A -> A -> Prop}, Ordered lt -> A -> A -> A] *)
Definition min
  := fun {A : Type} {E : Comparable A} {lt : A -> A -> Prop} {O : Ordered lt} (m : A) (n : A) .
  match Ordered.less_than n m with
  | true  => n
  | false => m
  end.

(* Ordered.max *)
(* [forall {A : Type} {E : Comparable A} {lt : A -> A -> Prop}, Ordered lt -> A -> A -> A] *)
Definition max
  := fun {A : Type} {E : Comparable A} {lt : A -> A -> Prop} {O : Ordered lt} (m : A) (n : A) .
  match Ordered.less_than m n with
  | true  => n
  | false => m
  end.

Module Law1. (* Ordered.Law *)

Module comparison. (* Ordered.Law.comparison *)

(* Ordered.Law.comparison.specification *)
Theorem specification
  : forall {A : Type}
      {E : Comparable A}
      {lt : A -> A -> Prop}
      {O : Ordered lt}
      (m : A) (n : A),
    (compare m n = Comparison.Less <-> lt m n) /\ (compare m n = Comparison.Equal <-> m = n).
Proof.
  intros A E lt O m n.
  simpl compare in |- *.
  match (Comparable.equal_to &m &n) with | | end |- c.
  - let proof same := modus aequans (Comparable.reflection &m &n), &c.
    divide et impera; divide et impera.
    + quod est absurdum.
    + intro h.
      leibniz &same in &h.
      ex (Ordered.irreflexivity &n &h) quodlibet.
    + intro e.
      ipso &same.
    + intro e.
      quod idem est.
  - let proof distinct := modus aequans (Comparable.Law.equality.refutation &m &n), &c.
    match (Ordered.less_than &m &n) with | | end |- d.
    + divide et impera; divide et impera.
      * intro e.
        ipso (modus aequans (Ordered.reflection &m &n), &d).
      * intro h.
        quod idem est.
      * quod est absurdum.
      * intro e.
        ex (&distinct &e) quodlibet.
    + divide et impera; divide et impera.
      * quod est absurdum.
      * intro h.
        let proof t := modus aequans (Ordered.reflection &m &n), &h.
        leibniz &t in &d.
        ex &d quodlibet.
      * quod est absurdum.
      * intro e.
        ex (&distinct &e) quodlibet.
Qed.

(* Ordered.Law.comparison.reflexivity *)
Theorem reflexivity
  : forall {A : Type}
      {E : Comparable A}
      {lt : A -> A -> Prop}
      {O : Ordered lt}
      (n : A),
    compare n n = Comparison.Equal.
Proof.
  intros A E lt O n.
  match (comparison.specification &n &n) with | _ s end.
  ipso (modus aequans &s, (refl &n)).
Qed.

(* [compare n m] is [compare m n] read from the other side. *)
(* Ordered.Law.comparison.antisymmetry *)
Theorem antisymmetry
  : forall {A : Type}
      {E : Comparable A}
      {lt : A -> A -> Prop}
      {O : Ordered lt}
      (m : A) (n : A),
    compare m n = Comparison.transpose (compare n m).
Proof.
  intros A E lt O m n.
  match (compare &n &m) with | | | end |- c.
  - match (comparison.specification &n &m) with | s _ end.
    let proof h := modus aequans &s, &c.
    match (compare &m &n) with | | | end |- d.
    + match (comparison.specification &m &n) with | s' _ end.
      let proof g := modus aequans &s', &d.
      ex (Ordered.irreflexivity &m (Ordered.transitivity &m &n &m &g &h)) quodlibet.
    + match (comparison.specification &m &n) with | _ e end.
      let proof same := modus aequans &e, &d.
      leibniz &same in &h.
      ex (Ordered.irreflexivity &n &h) quodlibet.
    + quod idem est.
  - match (comparison.specification &n &m) with | _ e end.
    let proof same := modus aequans &e, &c.
    leibniz &same in |- *.
    leibniz (comparison.reflexivity &m) in |- *.
    quod idem est.
  - match (Ordered.trichotomy &m &n) with | less | rest end.
    + match (comparison.specification &m &n) with | s _ end.
      leibniz (modus aequans &s, &less) in |- *.
      quod idem est.
    + match &rest with | same | greater end.
      * leibniz &same in &c.
        leibniz (comparison.reflexivity &n) in &c.
        ex &c quodlibet.
      * match (comparison.specification &n &m) with | s _ end.
        let proof t := modus aequans &s, &greater.
        leibniz &t in &c.
        ex &c quodlibet.
Qed.

Module strict. (* Ordered.Law.comparison.strict *)

(* Ordered.Law.comparison.strict.specification *)
Theorem specification
  : forall {A : Type}
      {E : Comparable A}
      {lt : A -> A -> Prop}
      {O : Ordered lt}
      (m : A) (n : A),
    compare m n = Comparison.Less <-> lt m n.
Proof.
  intros A E lt O m n.
  match (comparison.specification &m &n) with | s _ end.
  ipso &s.
Qed.

(* Ordered.Law.comparison.strict.transitivity *)
Theorem transitivity
  : forall {A : Type}
      {E : Comparable A}
      {lt : A -> A -> Prop}
      {O : Ordered lt}
      (l : A) (m : A) (n : A),
    compare l m = Comparison.Less -> compare m n = Comparison.Less -> compare l n = Comparison.Less.
Proof.
  intros A E lt O l m n lm mn.
  let proof lm' := modus aequans (comparison.strict.specification &l &m), &lm.
  let proof mn' := modus aequans (comparison.strict.specification &m &n), &mn.
  ipso (modus aequans (comparison.strict.specification &l &n), (Ordered.transitivity &l &m &n &lm' &mn')).
Qed.

Module transposition. (* Ordered.Law.comparison.strict.transposition *)

(* [Comparison.Greater] is [Comparison.Less] read from the other side. *)
(* Ordered.Law.comparison.strict.transposition.specification *)
Theorem specification
  : forall {A : Type}
      {E : Comparable A}
      {lt : A -> A -> Prop}
      {O : Ordered lt}
      (m : A) (n : A),
    compare m n = Comparison.Greater <-> lt n m.
Proof.
  intros A E lt O m n.
  leibniz (comparison.antisymmetry m n) in |- *.
  divide et impera.
  - intro e.
    match (compare n m) with | | | end |- c.
    + match (comparison.specification n m) with | s _ end.
      ipso (modus aequans s, c).
    + ex e quodlibet.
    + ex e quodlibet.
  - intro h.
    match (comparison.specification n m) with | s _ end.
    modus aequans s, h |- e.
    leibniz e in |- *.
    quod idem est.
Qed.

End transposition. (* Ordered.Law.comparison.strict.transposition *)

End strict. (* Ordered.Law.comparison.strict *)

Module equality. (* Ordered.Law.comparison.equality *)

(* Ordered.Law.comparison.equality.specification *)
Theorem specification
  : forall {A : Type}
      {E : Comparable A}
      {lt : A -> A -> Prop}
      {O : Ordered lt}
      (m : A) (n : A),
    compare m n = Comparison.Equal <-> m = n.
Proof.
  intros A E lt O m n.
  match (comparison.specification &m &n) with | _ s end.
  ipso &s.
Qed.

End equality. (* Ordered.Law.comparison.equality *)

(* An order embedding [f], [lt m n] exactly when [f m] is below [f n], keeps the answer of
 * [compare].
 *)
(* Ordered.Law.comparison.embedding *)
Theorem embedding
  : forall {A : Type}
      {EA : Comparable A}
      {ltA : A -> A -> Prop}
      {OA : Ordered ltA}
      {B : Type}
      {EB : Comparable B}
      {ltB : B -> B -> Prop}
      {OB : Ordered ltB}
      (f : A -> B),
    (forall (m : A) (n : A), ltA m n <-> ltB (f m) (f n)) ->
    forall (m : A) (n : A), compare m n = compare (f m) (f n).
Proof.
  intros A EA ltA OA B EB ltB OB f h m n.
  match (compare &m &n) with | Less | Equal | Greater end |- c.
  - let proof l := modus aequans (comparison.strict.specification &m &n), &c.
    let proof l' := modus aequans (&h &m &n), &l.
    ipso (modus aequans (comparison.strict.specification (&f &m) (&f &n)), &l').
  - leibniz (modus aequans (comparison.equality.specification &m &n), &c) in |- *.
    ipso (comparison.reflexivity (&f &n)).
  - let proof g := modus aequans (comparison.strict.transposition.specification &m &n), &c.
    let proof g' := modus aequans (&h &n &m), &g.
    ipso (modus aequans (comparison.strict.transposition.specification (&f &m) (&f &n)), &g').
Qed.

End comparison. (* Ordered.Law.comparison *)

Module order. (* Ordered.Law.order *)

Module strict. (* Ordered.Law.order.strict *)

(* Ordered.Law.order.strict.refutation *)
Theorem refutation
  : forall {A : Type}
      {E : Comparable A}
      {lt : A -> A -> Prop}
      {O : Ordered lt}
      (m : A) (n : A),
    Ordered.less_than m n = false <-> Closure.Reflexive lt n m.
Proof.
  intros A E lt O m n.
  simpl Closure.Reflexive in |- *.
  divide et impera.
  - intro f.
    match (Ordered.trichotomy &m &n) with | less | rest end.
    + let proof t := modus aequans (Ordered.reflection &m &n), &less.
      leibniz &t in &f.
      ex &f quodlibet.
    + match &rest with | same | greater end.
      * ipso (disjoin (symm &same), _).
      * ipso (disjoin _, &greater).
  - intro h.
    match (Ordered.less_than &m &n) with | | end |- t.
    + let proof less := modus aequans (Ordered.reflection &m &n), &t.
      match &h with | same | greater end.
      * leibniz &same in &less.
        ex (Ordered.irreflexivity &m &less) quodlibet.
      * ex (Ordered.irreflexivity &m (Ordered.transitivity &m &n &m &less &greater)) quodlibet.
    + quod idem est.
Qed.

(* [m] is less than [n] exactly when [n] is not less than or equal to [m]. *)
(* Ordered.Law.order.strict.complement *)
Theorem complement
  : forall {A : Type}
      {E : Comparable A}
      {lt : A -> A -> Prop}
      {O : Ordered lt}
      (m : A) (n : A),
    Ordered.less_than m n = Bool.negate (less_than_or_equal_to n m).
Proof.
  intros A E lt O m n.
  simpl less_than_or_equal_to in |- *.
  match (Ordered.less_than &m &n) with | | end; quod idem est.
Qed.

(* Ordered.Law.order.strict.transposition *)
Theorem transposition
  : forall {A : Type}
      {E : Comparable A}
      {lt : A -> A -> Prop}
      {O : Ordered lt}
      (m : A) (n : A),
    greater_than m n = Ordered.less_than n m.
Proof.
  intros A E lt O m n.
  simpl greater_than in |- *.
  quod idem est.
Qed.

(* An order embedding [f], [lt m n] exactly when [f m] is below [f n], keeps the answer of
 * [less_than].
 *)
(* Ordered.Law.order.strict.embedding *)
Theorem embedding
  : forall {A : Type}
      {EA : Comparable A}
      {ltA : A -> A -> Prop}
      {OA : Ordered ltA}
      {B : Type}
      {EB : Comparable B}
      {ltB : B -> B -> Prop}
      {OB : Ordered ltB}
      (f : A -> B),
    (forall (m : A) (n : A), ltA m n <-> ltB (f m) (f n)) ->
    forall (m : A) (n : A), Ordered.less_than m n = Ordered.less_than (f m) (f n).
Proof.
  intros A EA ltA OA B EB ltB OB f h m n.
  match (Ordered.less_than &m &n) with | true | false end |- c.
  - let proof l := modus aequans (&h &m &n), (modus aequans (Ordered.reflection &m &n), &c).
    ipso (modus aequans (Ordered.reflection (&f &m) (&f &n)), &l).
  - match (Ordered.less_than (&f &m) (&f &n)) with | true | false end |- d; try? [quod idem est].
    let proof l
      := modus aequans (&h &m &n), (modus aequans (Ordered.reflection (&f &m) (&f &n)), &d).
    let proof t := modus aequans (Ordered.reflection &m &n), &l.
    leibniz &c in &t.
    ex &t quodlibet.
Qed.

End strict. (* Ordered.Law.order.strict *)

(* Ordered.Law.order.reflection *)
Theorem reflection
  : forall {A : Type}
      {E : Comparable A}
      {lt : A -> A -> Prop}
      {O : Ordered lt}
      (m : A) (n : A),
    less_than_or_equal_to m n = true <-> Closure.Reflexive lt m n.
Proof.
  intros A E lt O m n.
  simpl less_than_or_equal_to in |- *.
  let proof r := order.strict.refutation &n &m.
  match (Ordered.less_than &n &m) with | | end.
  - divide et impera.
    + quod est absurdum.
    + intro h.
      let proof f := modus aequans &r, &h.
      ex &f quodlibet.
  - divide et impera.
    + intro e.
      ipso (modus aequans &r, (refl Bool.false)).
    + intro h.
      quod idem est.
Qed.

(* Ordered.Law.order.refutation *)
Theorem refutation
  : forall {A : Type}
      {E : Comparable A}
      {lt : A -> A -> Prop}
      {O : Ordered lt}
      (m : A) (n : A),
    less_than_or_equal_to m n = false <-> lt n m.
Proof.
  intros A E lt O m n.
  simpl less_than_or_equal_to in |- *.
  let proof r := Ordered.reflection &n &m.
  match (Ordered.less_than &n &m) with | | end.
  - divide et impera.
    + intro e.
      ipso (modus aequans &r, (refl Bool.true)).
    + intro h.
      quod idem est.
  - divide et impera.
    + quod est absurdum.
    + intro h.
      let proof t := modus aequans &r, &h.
      ex &t quodlibet.
Qed.

(* Ordered.Law.order.transposition *)
Theorem transposition
  : forall {A : Type}
      {E : Comparable A}
      {lt : A -> A -> Prop}
      {O : Ordered lt}
      (m : A) (n : A),
    greater_than_or_equal_to m n = less_than_or_equal_to n m.
Proof.
  intros A E lt O m n.
  simpl greater_than_or_equal_to in |- *.
  quod idem est.
Qed.

End order. (* Ordered.Law.order *)

End Law1. (* Ordered.Law *)
Import Law1.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Comparable.reflection) :: known ().

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Ordered.Law1.order.reflection) :: known ().

(* [lt] is a strict total order. Declared ahead of [minimum] and [maximum],
 * whose proofs need them; the [<=] of [lt] is then an [Order.Total] by
 * [Closure_Reflexive_total_order].
 *)

Section Strict.

Context
  {A : Type}
  {E : Comparable A}
  {lt : A -> A -> Prop}
  {O : Ordered lt}.

#[export] Instance Ordered_strict_partial_order
  : Order.Partial.Strict lt :=
  {| Order.Partial.Strict.irreflexivity :=
      {| Irreflexive.irreflexivity := Ordered.irreflexivity |}
   ; Order.Partial.Strict.transitivity  :=
      {| Transitive.transitivity   := Ordered.transitivity |} |}.

#[export] Instance Ordered_strict_total_order
  : Order.Total.Strict lt :=
  {| Order.Total.Strict.partial    := Ordered_strict_partial_order
   ; Order.Total.Strict.trichotomy :=
      {| Trichotomous.trichotomy := Ordered.trichotomy |} |}.

End Strict.

Module Law2. (* Ordered.Law *)

Module minimum. (* Ordered.Law.minimum *)

(* Ordered.Law.minimum.specification *)
Theorem specification
  : forall {A : Type}
      {E : Comparable A}
      {lt : A -> A -> Prop}
      {O : Ordered lt}
      (m : A) (n : A),
    min m n = m <-> Closure.Reflexive lt m n.
Proof.
  intros A E lt O m n.
  simpl min in |- *.
  match (Ordered.less_than &n &m) with | | end |- c.
  - let proof less := modus aequans (Ordered.reflection &n &m), &c.
    divide et impera.
    + intro e.
      simpl Closure.Reflexive in |- *.
      ipso (disjoin (symm &e), _).
    + intro h.
      simpl Closure.Reflexive in &h.
      match &h with | same | greater end.
      * ipso (symm &same).
      * ex (Ordered.irreflexivity &n (Ordered.transitivity &n &m &n &less &greater)) quodlibet.
  - divide et impera.
    + intro e.
      ipso (modus aequans (order.strict.refutation &n &m), &c).
    + intro h.
      quod idem est.
Qed.

Module left. (* Ordered.Law.minimum.left *)

(* Ordered.Law.minimum.left.projection *)
Lemma projection
  : forall {A : Type}
      {E : Comparable A}
      {lt : A -> A -> Prop}
      {O : Ordered lt}
      (l : A) (r : A),
    Closure.Reflexive lt (min l r) l.
Proof.
  intros A E lt O l r.
  simpl min in |- *.
  simpl Closure.Reflexive in |- *.
  match (Ordered.less_than &r &l) with | | end |- c.
  - ipso (disjoin _, (modus aequans (Ordered.reflection &r &l), &c)).
  - ipso (disjoin (refl &l), _).
Qed.

End left. (* Ordered.Law.minimum.left *)

Module right. (* Ordered.Law.minimum.right *)

(* Ordered.Law.minimum.right.projection *)
Lemma projection
  : forall {A : Type}
      {E : Comparable A}
      {lt : A -> A -> Prop}
      {O : Ordered lt}
      (l : A) (r : A),
    Closure.Reflexive lt (min l r) r.
Proof.
  intros A E lt O l r.
  simpl min in |- *.
  match (Ordered.less_than &r &l) with | | end |- c.
  - simpl Closure.Reflexive in |- *.
    ipso (disjoin (refl &r), _).
  - ipso (modus aequans (order.strict.refutation &r &l), &c).
Qed.

End right. (* Ordered.Law.minimum.right *)

(* Ordered.Law.minimum.universality *)
Theorem universality
  : forall {A : Type}
      {E : Comparable A}
      {lt : A -> A -> Prop}
      {O : Ordered lt}
      (k : A) (m : A) (n : A),
    Closure.Reflexive lt k m -> Closure.Reflexive lt k n -> Closure.Reflexive lt k (min m n).
Proof.
  intros A E lt O k m n h1 h2.
  simpl min in |- *.
  match (Ordered.less_than &n &m) with | | end; ut supra.
Qed.

(* Ordered.Law.minimum.commutativity *)
Theorem commutativity
  : forall {A : Type}
      {E : Comparable A}
      {lt : A -> A -> Prop}
      {O : Ordered lt}
      (m : A) (n : A),
    min m n = min n m.
Proof.
  intros A E lt O m n.
  let proof facto := Closure.Reflexive.Law.antisymmetry (min m n) (min n m)
    (minimum.universality
      (min m n) n m
      (minimum.right.projection m n) (minimum.left.projection m n))
    (minimum.universality
      (min n m) m n
      (minimum.right.projection n m) (minimum.left.projection n m)).
  ipso facto.
Qed.

(* Ordered.Law.minimum.associativity *)
Theorem associativity
  : forall {A : Type}
      {E : Comparable A}
      {lt : A -> A -> Prop}
      {O : Ordered lt}
      (l : A) (m : A) (n : A),
    min (min l m) n = min l (min m n).
Proof.
  intros A E lt O l m n.
  lemma forth : Closure.Reflexive &lt (min (min &l &m) &n) (min &l (min &m &n)).
  {
    let proof below_l := euclid min (min l m) n
      <= min l m   per minimum.left.projection (min l m) n
      <= l         per minimum.left.projection l m.
    let proof below_m := euclid min (min l m) n
      <= min l m   per minimum.left.projection (min l m) n
      <= m         per minimum.right.projection l m.
    let proof facto := minimum.universality
      (min (min l m) n) l (min m n)
      &below_l
      (minimum.universality
        (min (min l m) n) m n
        &below_m
        (minimum.right.projection (min l m) n)).
    ipso facto.
  }
  lemma back : Closure.Reflexive &lt (min &l (min &m &n)) (min (min &l &m) &n).
  {
    let proof below_m := euclid min l (min m n)
      <= min m n   per minimum.right.projection l (min m n)
      <= m         per minimum.left.projection m n.
    let proof below_n := euclid min l (min m n)
      <= min m n   per minimum.right.projection l (min m n)
      <= n         per minimum.right.projection m n.
    let proof facto := minimum.universality
      (min l (min m n))
      (min l m)
      n
      (minimum.universality
        (min l (min m n)) l m
        (minimum.left.projection l (min m n))
        &below_m)
      &below_n.
    ipso facto.
  }
  let proof facto := Closure.Reflexive.Law.antisymmetry
    (min (min l m) n)
    (min l (min m n))
    &forth &back.
  ipso facto.
Qed.

(* Ordered.Law.minimum.idempotence *)
Theorem idempotence
  : forall {A : Type}
      {E : Comparable A}
      {lt : A -> A -> Prop}
      {O : Ordered lt}
      (n : A),
    min n n = n.
Proof.
  intros A E lt O n.
  simpl min in |- *.
  match (Ordered.less_than &n &n) with | | end; quod idem est.
Qed.

(* An order embedding [f] carries [min] over. *)
(* Ordered.Law.minimum.embedding *)
Theorem embedding
  : forall {A : Type}
      {EA : Comparable A}
      {ltA : A -> A -> Prop}
      {OA : Ordered ltA}
      {B : Type}
      {EB : Comparable B}
      {ltB : B -> B -> Prop}
      {OB : Ordered ltB}
      (f : A -> B),
    (forall (m : A) (n : A), ltA m n <-> ltB (f m) (f n)) ->
    forall (m : A) (n : A), f (min m n) = min (f m) (f n).
Proof.
  intros A EA ltA OA B EB ltB OB f h m n.
  simpl min in |- *.
  leibniz (order.strict.embedding &f &h &n &m) in |- *.
  match (Ordered.less_than (&f &n) (&f &m)) with | true | false end; quod idem est.
Qed.

End minimum. (* Ordered.Law.minimum *)

Module maximum. (* Ordered.Law.maximum *)

(* Ordered.Law.maximum.specification *)
Theorem specification
  : forall {A : Type}
      {E : Comparable A}
      {lt : A -> A -> Prop}
      {O : Ordered lt}
      (m : A) (n : A),
    max m n = m <-> Closure.Reflexive lt n m.
Proof.
  intros A E lt O m n.
  simpl max in |- *.
  match (Ordered.less_than &m &n) with | | end |- c.
  - let proof less := modus aequans (Ordered.reflection &m &n), &c.
    divide et impera.
    + intro e.
      simpl Closure.Reflexive in |- *.
      ipso (disjoin &e, _).
    + intro h.
      simpl Closure.Reflexive in &h.
      match &h with | same | greater end.
      * ipso &same.
      * ex (Ordered.irreflexivity &m (Ordered.transitivity &m &n &m &less &greater)) quodlibet.
  - divide et impera.
    + intro e.
      ipso (modus aequans (order.strict.refutation &m &n), &c).
    + intro h.
      quod idem est.
Qed.

Module right. (* Ordered.Law.maximum.right *)

(* Ordered.Law.maximum.right.injection *)
Lemma injection
  : forall {A : Type}
      {E : Comparable A}
      {lt : A -> A -> Prop}
      {O : Ordered lt}
      (l : A) (r : A),
    Closure.Reflexive lt r (max l r).
Proof.
  intros A E lt O l r.
  simpl max in |- *.
  match (Ordered.less_than &l &r) with | | end |- c.
  - simpl Closure.Reflexive in |- *.
    ipso (disjoin (refl &r), _).
  - ipso (modus aequans (order.strict.refutation &l &r), &c).
Qed.

End right. (* Ordered.Law.maximum.right *)

(* Ordered.Law.maximum.universality *)
Theorem universality
  : forall {A : Type}
      {E : Comparable A}
      {lt : A -> A -> Prop}
      {O : Ordered lt}
      (k : A)
      (m : A) (n : A),
    Closure.Reflexive lt m k -> Closure.Reflexive lt n k -> Closure.Reflexive lt (max m n) k.
Proof.
  intros A E lt O k m n h1 h2.
  simpl max in |- *.
  match (Ordered.less_than &m &n) with | | end; ut supra.
Qed.

Module left. (* Ordered.Law.maximum.left *)

(* Ordered.Law.maximum.left.injection *)
Lemma injection
  : forall {A : Type}
      {E : Comparable A}
      {lt : A -> A -> Prop}
      {O : Ordered lt}
      (l : A) (r : A),
    Closure.Reflexive lt l (max l r).
Proof.
  intros A E lt O l r.
  simpl max in |- *.
  simpl Closure.Reflexive in |- *.
  match (Ordered.less_than &l &r) with | | end |- c.
  - ipso (disjoin _, (modus aequans (Ordered.reflection &l &r), &c)).
  - ipso (disjoin (refl &l), _).
Qed.

Module distributivity. (* Ordered.Law.maximum.left.distributivity *)

(* By the two cases [b <= c] and [c <= b], where [max b c] is below [c] or below [b]. *)
(* Ordered.Law.maximum.left.distributivity.minimum *)
Local Lemma minimum
  : forall {A : Type}
      {E : Comparable A}
      {lt : A -> A -> Prop}
      {O : Ordered lt}
      (a : A) (b : A) (c : A),
    min a (max b c) = max (min a b) (min a c).
Proof.
  intros A E lt O a b c.
  lemma forth
    : Closure.Reflexive &lt (min &a (max &b &c)) (max (min &a &b) (min &a &c)).
  {
    match (Closure.Reflexive.Law.totality &b &c) with | bc | cb end.
    - let proof top : Closure.Reflexive &lt (max &b &c) &c :=
        maximum.universality &c &b &c &bc (Closure.Reflexive.Law.reflexivity &c).
      let proof narrowed := euclid min &a (max &b &c)
        <= max &b &c   per minimum.right.projection &a (max &b &c)
        <= &c          per &top.
      let proof below : Closure.Reflexive &lt (min &a (max &b &c)) (min &a &c) :=
        minimum.universality (min &a (max &b &c)) &a &c
          (minimum.left.projection &a (max &b &c)) &narrowed.
      euclid min &a (max &b &c)
        <= min &a &c                       per &below
        <= max (min &a &b) (min &a &c)
            per maximum.right.injection (min &a &b) (min &a &c).
    - let proof top : Closure.Reflexive &lt (max &b &c) &b :=
        maximum.universality &b &b &c (Closure.Reflexive.Law.reflexivity &b) &cb.
      let proof narrowed := euclid min &a (max &b &c)
        <= max &b &c   per minimum.right.projection &a (max &b &c)
        <= &b          per &top.
      let proof below : Closure.Reflexive &lt (min &a (max &b &c)) (min &a &b) :=
        minimum.universality (min &a (max &b &c)) &a &b
          (minimum.left.projection &a (max &b &c)) &narrowed.
      euclid min &a (max &b &c)
        <= min &a &b                       per &below
        <= max (min &a &b) (min &a &c)
            per maximum.left.injection (min &a &b) (min &a &c).
  }
  lemma back
    : Closure.Reflexive &lt (max (min &a &b) (min &a &c)) (min &a (max &b &c)).
  {
    let proof within_b := euclid min &a &b
      <= &b          per minimum.right.projection &a &b
      <= max &b &c   per maximum.left.injection &b &c.
    let proof within_c := euclid min &a &c
      <= &c          per minimum.right.projection &a &c
      <= max &b &c   per maximum.right.injection &b &c.
    ipso
      (maximum.universality (min &a (max &b &c)) (min &a &b) (min &a &c)
        (minimum.universality (min &a &b) &a (max &b &c)
          (minimum.left.projection &a &b) &within_b)
        (minimum.universality (min &a &c) &a (max &b &c)
          (minimum.left.projection &a &c) &within_c)).
  }
  ipso (Closure.Reflexive.Law.antisymmetry _ _ &forth &back).
Qed.

End distributivity. (* Ordered.Law.maximum.left.distributivity *)

End left. (* Ordered.Law.maximum.left *)

(* Ordered.Law.maximum.commutativity *)
Theorem commutativity
  : forall {A : Type}
      {E : Comparable A}
      {lt : A -> A -> Prop}
      {O : Ordered lt}
      (m : A) (n : A),
    max m n = max n m.
Proof.
  intros A E lt O m n.
  let proof facto := Closure.Reflexive.Law.antisymmetry (max m n) (max n m)
    (maximum.universality
      (max n m) m n
      (maximum.right.injection n m) (maximum.left.injection n m))
    (maximum.universality
      (max m n) n m
      (maximum.right.injection m n) (maximum.left.injection m n)).
  ipso facto.
Qed.

(* Ordered.Law.maximum.associativity *)
Theorem associativity
  : forall {A : Type}
      {E : Comparable A}
      {lt : A -> A -> Prop}
      {O : Ordered lt}
      (l : A) (m : A) (n : A),
    max (max l m) n = max l (max m n).
Proof.
  intros A E lt O l m n.
  lemma forth : Closure.Reflexive &lt (max (max &l &m) &n) (max &l (max &m &n)).
  {
    let proof above_m := euclid m
      <= max m n             per maximum.left.injection m n
      <= max l (max m n)     per maximum.right.injection l (max m n).
    let proof above_n := euclid n
      <= max m n             per maximum.right.injection m n
      <= max l (max m n)     per maximum.right.injection l (max m n).
    let proof facto := maximum.universality
      (max l (max m n))
      (max l m)
      n
      (maximum.universality
        (max l (max m n)) l m
        (maximum.left.injection l (max m n))
        &above_m)
      &above_n.
    ipso facto.
  }
  lemma back : Closure.Reflexive &lt (max &l (max &m &n)) (max (max &l &m) &n).
  {
    let proof above_l := euclid l
      <= max l m             per maximum.left.injection l m
      <= max (max l m) n     per maximum.left.injection (max l m) n.
    let proof above_m := euclid m
      <= max l m             per maximum.right.injection l m
      <= max (max l m) n     per maximum.left.injection (max l m) n.
    let proof facto := maximum.universality
      (max (max l m) n)
      l (max m n)
      &above_l
      (maximum.universality
        (max (max l m) n) m n
        &above_m
        (maximum.right.injection (max l m) n)).
    ipso facto.
  }
  let proof facto := Closure.Reflexive.Law.antisymmetry
    (max (max l m) n)
    (max l (max m n))
    &forth &back.
  ipso facto.
Qed.

(* Ordered.Law.maximum.idempotence *)
Theorem idempotence
  : forall {A : Type}
      {E : Comparable A}
      {lt : A -> A -> Prop}
      {O : Ordered lt}
      (n : A),
    max n n = n.
Proof.
  intros A E lt O n.
  simpl max in |- *.
  match (Ordered.less_than &n &n) with | | end; quod idem est.
Qed.

(* An order embedding [f] carries [max] over. *)
(* Ordered.Law.maximum.embedding *)
Theorem embedding
  : forall {A : Type}
      {EA : Comparable A}
      {ltA : A -> A -> Prop}
      {OA : Ordered ltA}
      {B : Type}
      {EB : Comparable B}
      {ltB : B -> B -> Prop}
      {OB : Ordered ltB}
      (f : A -> B),
    (forall (m : A) (n : A), ltA m n <-> ltB (f m) (f n)) ->
    forall (m : A) (n : A), f (max m n) = max (f m) (f n).
Proof.
  intros A EA ltA OA B EB ltB OB f h m n.
  simpl max in |- *.
  leibniz (order.strict.embedding &f &h &m &n) in |- *.
  match (Ordered.less_than (&f &m) (&f &n)) with | true | false end; quod idem est.
Qed.

End maximum. (* Ordered.Law.maximum *)

End Law2. (* Ordered.Law *)
Import Law2.

Module Law := Law1 <+ Law2. (* Ordered.Law *)

(* The tests a type with a three-way [compare] of its own reads off it, and the instances it
 * builds from that [compare] and its laws. The tests are those [Ordered] derives from
 * [less_than], so that over an order built here they are the same terms.
 *)
Module comparison. (* Ordered.comparison *)

(* Ordered.comparison.equal_to *)
(* [forall {A : Type}, (A -> A -> Comparison) -> A -> A -> Bool] *)
Definition equal_to := fun {A : Type} (compare : A -> A -> Comparison) (m : A) (n : A) .
  match compare m n with
  | Comparison.Less    => false
  | Comparison.Equal   => true
  | Comparison.Greater => false
  end.

(* Ordered.comparison.less_than *)
(* [forall {A : Type}, (A -> A -> Comparison) -> A -> A -> Bool] *)
Definition less_than := fun {A : Type} (compare : A -> A -> Comparison) (m : A) (n : A) .
  match compare m n with
  | Comparison.Less    => true
  | Comparison.Equal   => false
  | Comparison.Greater => false
  end.

(* Ordered.comparison.less_than_or_equal_to *)
(* [forall {A : Type}, (A -> A -> Comparison) -> A -> A -> Bool] *)
Definition less_than_or_equal_to :=
  fun {A : Type} (compare : A -> A -> Comparison) (m : A) (n : A) .
  Bool.negate (less_than compare n m).

(* Ordered.comparison.greater_than *)
(* [forall {A : Type}, (A -> A -> Comparison) -> A -> A -> Bool] *)
Definition greater_than := fun {A : Type} (compare : A -> A -> Comparison) (m : A) (n : A) .
  less_than compare n m.

(* Ordered.comparison.greater_than_or_equal_to *)
(* [forall {A : Type}, (A -> A -> Comparison) -> A -> A -> Bool] *)
Definition greater_than_or_equal_to :=
  fun {A : Type} (compare : A -> A -> Comparison) (m : A) (n : A) .
  less_than_or_equal_to compare n m.

(* Ordered.comparison.min *)
(* [forall {A : Type}, (A -> A -> Comparison) -> A -> A -> A] *)
Definition min := fun {A : Type} (compare : A -> A -> Comparison) (m : A) (n : A) .
  match less_than compare n m with
  | true  => n
  | false => m
  end.

(* Ordered.comparison.max *)
(* [forall {A : Type}, (A -> A -> Comparison) -> A -> A -> A] *)
Definition max := fun {A : Type} (compare : A -> A -> Comparison) (m : A) (n : A) .
  match less_than compare m n with
  | true  => n
  | false => m
  end.

(* Ordered.comparison.equality_reflection *)
Local Lemma equality_reflection
  : forall {A : Type}
      {compare : A -> A -> Comparison}
      {lt : A -> A -> Prop},
    (forall (m : A) (n : A),
      (compare m n = Comparison.Less <-> lt m n) /\ (compare m n = Comparison.Equal <-> m = n)) ->
    forall (m : A) (n : A), equal_to compare m n = true <-> m = n.
Proof.
  intros A compare lt specification m n.
  simpl equal_to in |- *.
  match (&specification &m &n) with | _ s end.
  match (&compare &m &n) with | | | end.
  - divide et impera.
    + quod est absurdum.
    + intro h.
      let proof t := modus aequans &s, &h.
      ex &t quodlibet.
  - divide et impera.
    + intro e.
      ipso (modus aequans &s, (refl Comparison.Equal)).
    + intro h.
      quod idem est.
  - divide et impera.
    + quod est absurdum.
    + intro h.
      let proof t := modus aequans &s, &h.
      ex &t quodlibet.
Qed.

(* Ordered.comparison.less_reflection *)
Local Lemma less_reflection
  : forall {A : Type}
      {compare : A -> A -> Comparison}
      {lt : A -> A -> Prop},
    (forall (m : A) (n : A),
      (compare m n = Comparison.Less <-> lt m n) /\ (compare m n = Comparison.Equal <-> m = n)) ->
    forall (m : A) (n : A), less_than compare m n = true <-> lt m n.
Proof.
  intros A compare lt specification m n.
  simpl less_than in |- *.
  match (&specification &m &n) with | s _ end.
  match (&compare &m &n) with | | | end.
  - divide et impera.
    + intro e.
      ipso (modus aequans &s, (refl Comparison.Less)).
    + intro h.
      quod idem est.
  - divide et impera.
    + quod est absurdum.
    + intro h.
      let proof t := modus aequans &s, &h.
      ex &t quodlibet.
  - divide et impera.
    + quod est absurdum.
    + intro h.
      let proof t := modus aequans &s, &h.
      ex &t quodlibet.
Qed.

(* Ordered.comparison.irreflexivity *)
Local Lemma irreflexivity
  : forall {A : Type}
      {compare : A -> A -> Comparison}
      {lt : A -> A -> Prop},
    (forall (m : A) (n : A),
      (compare m n = Comparison.Less <-> lt m n) /\ (compare m n = Comparison.Equal <-> m = n)) ->
    forall (n : A), ~ (lt n n).
Proof.
  intros A compare lt specification n.
  simpl (~ _) in |- *.
  intro h.
  match (&specification &n &n) with | s e end.
  let proof less := modus aequans &s, &h.
  let proof equal := modus aequans &e, (refl &n).
  leibniz &equal in &less.
  ex &less quodlibet.
Qed.

(* Ordered.comparison.trichotomy *)
Local Lemma trichotomy
  : forall {A : Type}
      {compare : A -> A -> Comparison}
      {lt : A -> A -> Prop},
    (forall (m : A) (n : A),
      (compare m n = Comparison.Less <-> lt m n) /\ (compare m n = Comparison.Equal <-> m = n)) ->
    (forall (m : A) (n : A), compare m n = Comparison.transpose (compare n m)) ->
    forall (m : A) (n : A), lt m n \/ m = n \/ lt n m.
Proof.
  intros A compare lt specification antisymmetry m n.
  match (&specification &m &n) with | s e end.
  match (&specification &n &m) with | s' _ end.
  let proof a := &antisymmetry &n &m.
  match (&compare &m &n) with | | | end |- c.
  - ipso (disjoin (modus aequans &s, (refl Comparison.Less)), _).
  - ipso (disjoin _, (disjoin (modus aequans &e, (refl Comparison.Equal)), _)).
  - simpl Comparison.transpose in &a.
    ipso (disjoin _, (disjoin _, (modus aequans &s', &a))).
Qed.

(* The equality a [compare] of a type decides. *)
(* Ordered.comparison.comparable *)
(* [forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
 *   (forall (m : A) (n : A),
 *     (compare m n = Comparison.Less <-> lt m n) /\ (compare m n = Comparison.Equal <-> m = n)) ->
 *   Comparable A]
 *)
Definition comparable
  := fun {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      (specification
        : forall (m : A) (n : A),
          (compare m n = Comparison.Less <-> lt m n) /\ (compare m n = Comparison.Equal <-> m = n)) .
  ({| Comparable.equal_to := equal_to compare
    ; Comparable.reflection := equality_reflection specification |}).

(* The order a [compare] of a type decides, over any [Comparable] of the type. *)
(* Ordered.comparison.ordered *)
(* [forall {A : Type} {E : Comparable A} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
 *   (forall (l : A) (m : A) (n : A), lt l m -> lt m n -> lt l n) ->
 *   (forall (m : A) (n : A),
 *     (compare m n = Comparison.Less <-> lt m n) /\ (compare m n = Comparison.Equal <-> m = n)) ->
 *   (forall (m : A) (n : A), compare m n = Comparison.transpose (compare n m)) ->
 *   Ordered lt]
 *)
Definition ordered
  := fun {A : Type} {E : Comparable A} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      (transitivity : forall (l : A) (m : A) (n : A), lt l m -> lt m n -> lt l n)
      (specification
        : forall (m : A) (n : A),
          (compare m n = Comparison.Less <-> lt m n) /\ (compare m n = Comparison.Equal <-> m = n))
      (antisymmetry : forall (m : A) (n : A), compare m n = Comparison.transpose (compare n m)) .
  ({| Ordered.less_than := less_than compare
    ; Ordered.reflection := less_reflection specification
    ; Ordered.irreflexivity := irreflexivity specification
    ; Ordered.transitivity := transitivity
    ; Ordered.trichotomy := trichotomy specification antisymmetry |}).

(* An instance built here stays folded under [simpl], so goals keep [Comparable.equal_to] and
 * [Ordered.less_than] of the type.
 *)
Arguments comparable : simpl never.
Arguments ordered : simpl never.

End comparison. (* Ordered.comparison *)

End Ordered. (* Ordered *)

Abbreviation Ordered := Ordered.T.

#[export] Existing Instance Ordered.Ordered_strict_partial_order.
#[export] Existing Instance Ordered.Ordered_strict_total_order.

Section Orders.

Context
  {A : Type}
  {E : Comparable A}
  {lt : A -> A -> Prop}
  {O : Ordered lt}.

(* [min] and [max] of every ordered type. *)
#[export] Instance Ordered_min_idempotent
  : Idempotent Ordered.min :=
  {| Idempotent.idempotence := Ordered.Law.minimum.idempotence |}.

#[export] Instance Ordered_max_idempotent
  : Idempotent Ordered.max :=
  {| Idempotent.idempotence := Ordered.Law.maximum.idempotence |}.

#[export] Instance Ordered_min_semigroup
  : Semi.Group Ordered.min :=
  {| Semi.Group.associativity := Ordered.Law.minimum.associativity |}.

#[export] Instance Ordered_max_semigroup
  : Semi.Group Ordered.max :=
  {| Semi.Group.associativity := Ordered.Law.maximum.associativity |}.

#[export] Instance Ordered_min_commutative
  : Commutative Ordered.min :=
  {| Commutative.commutativity := Ordered.Law.minimum.commutativity |}.

#[export] Instance Ordered_max_commutative
  : Commutative Ordered.max :=
  {| Commutative.commutativity := Ordered.Law.maximum.commutativity |}.

(* Under the [<=] of [lt], [min] is the greatest lower bound and [max] the least upper bound. *)
#[export] Instance Ordered_min_max_lattice
  : Lattice (Closure.Reflexive lt) Ordered.min Ordered.max :=
  {| Lattice.pre := Order.Partial.pre
  ; Lattice.infimum :=
      fun (a : A) (b : A) (c : A) .
        Biconditional.introduction
          (fun (h : Closure.Reflexive lt c (Ordered.min a b)) .
            conjoin
              (Closure.Reflexive.Law.transitivity c (Ordered.min a b) a h
                (Ordered.Law.minimum.left.projection a b)),
              (Closure.Reflexive.Law.transitivity c (Ordered.min a b) b h
                (Ordered.Law.minimum.right.projection a b)))
          (Biconditional.Law.backward.elimination
            (Conjunction.Law.currying _ _ _) (Ordered.Law.minimum.universality c a b))
  ; Lattice.supremum :=
      fun (a : A) (b : A) (c : A) .
        Biconditional.introduction
          (fun (h : Closure.Reflexive lt (Ordered.max a b) c) .
            conjoin
              (Closure.Reflexive.Law.transitivity a (Ordered.max a b) c
                (Ordered.Law.maximum.left.injection a b) h),
              (Closure.Reflexive.Law.transitivity b (Ordered.max a b) c
                (Ordered.Law.maximum.right.injection a b) h))
          (Biconditional.Law.backward.elimination
            (Conjunction.Law.currying _ _ _) (Ordered.Law.maximum.universality c a b)) |}.

(* The [min] of every ordered type distributes over its [max]. *)
#[export] Instance Ordered_min_max_distributive_lattice
  : Lattice.Distributive (Closure.Reflexive lt) Ordered.min Ordered.max :=
  {| Lattice.Distributive.lattice := Ordered_min_max_lattice
  ; Lattice.Distributive.distributivity :=
      fun (a : A) (b : A) (c : A) .
        Identity.Leibniz
          (fun (d : A) . Lattice.Equivalent (Ordered.min a (Ordered.max b c)) d)
          (Ordered.Law.maximum.left.distributivity.minimum a b c)
          (Lattice.Law.equivalence.reflexivity (Ordered.min a (Ordered.max b c))) |}.

End Orders.
