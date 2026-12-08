(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Monoid.
From Principia Require Import Algebra.Semi.Group.
From Principia Require Import Algebra.Semi.Ring.
From Principia Require Import Core.All.
From Principia Require Import Relation.Equivalence.
From Principia Require Import Relation.Reflexive.
From Principia Require Import Relation.Symmetric.
From Principia Require Import Relation.Transitive.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Collection.Map.Sorted.
From Principia Require Import Types.Collection.Tree.
From Principia Require Import Types.Collection.Tree.Avl.
From Principia Require Import Types.Derived.Support.
From Principia Require Import Types.Former.Assert.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Container.
From Principia Require Import Types.Typeclass.Ordered.

Local Open Scope principia_container_scope.

Module Map. (* Map *)

Module Sorted. (* Map.Sorted *)

(* A map whose values are annotations in a semiring. A key the map does not
 * hold is annotated with [zero], so two maps can hold different keys and still
 * agree at every key ([Coincident]). The operations of the semiring are
 * arguments, bound as [plus], [zero], [times] and [one], since [add], [map]
 * and [sum] name operations of this module.
 *)
Module Annotated. (* Map.Sorted.Annotated *)

(* The value at [k], read as [zero] where [m] holds none. *)
(* Map.Sorted.Annotated.annotation *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {A : Type}, A -> K -> Sorted compare A -> A] *)
Definition annotation := fun {K : Type} {compare : K -> K -> Comparison} {A : Type}
                          (zero : A) (k : K) (m : Map.Sorted compare A) .
  match Map.Sorted.find k m with
  | None   => zero
  | Some a => a
  end.

(* The same annotation at every key. *)
(* Map.Sorted.Annotated.Coincident *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {A : Type},
 *   A -> Sorted compare A -> Sorted compare A -> Prop]
 *)
Definition Coincident := fun {K : Type} {compare : K -> K -> Comparison} {A : Type}
                          (zero : A) (m1 : Map.Sorted compare A) (m2 : Map.Sorted compare A) .
  forall (k : K), annotation zero k m1 = annotation zero k m2.

(* [a] at [k], [zero] elsewhere. *)
(* Map.Sorted.Annotated.singleton *)
(* [forall {K : Type} (compare : K -> K -> Comparison) {A : Type} {lt : K -> K -> Prop},
 *   Ordered compare lt -> K -> A -> Sorted compare A]
 *)
Definition singleton
  := fun {K : Type} (compare : K -> K -> Comparison) {A : Type} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (k : K) (a : A) .
  Map.Sorted.insert k a (Map.Sorted.empty compare).

(* [g] applied to every annotation. A key not held stays not held, so the
 * laws ask that [g zero] be the [zero] of the target.
 *)
(* Map.Sorted.Annotated.map *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {A : Type} {B : Type},
 *   (A -> B) -> Sorted compare A -> Sorted compare B]
 *)
Definition map := fun {K : Type} {compare : K -> K -> Comparison} {A : Type} {B : Type}
                   (g : A -> B) (m : Map.Sorted compare A) .
  Map.Sorted.map g m.

Module tree. (* Map.Sorted.Annotated.tree *)

(* [g] applied to each pair's key and value, the key kept, so the keys of a
 * tree and the proof of their order carry over unchanged.
 *)
(* Map.Sorted.Annotated.tree.revalue *)
(* [forall {K : Type} {V : Type} {W : Type}, (K -> V -> W) -> Product K V -> Product K W] *)
Definition revalue := fun {K : Type} {V : Type} {W : Type} (g : K -> V -> W) (q : Product K V) .
  Product.introduction (Product.first q) (g (Product.first q) (Product.second q)).

End tree. (* Map.Sorted.Annotated.tree *)

Module Law1. (* Map.Sorted.Annotated.Law *)

Module tree. (* Map.Sorted.Annotated.Law.tree *)

Import Map.Sorted.Annotated.tree.

Module revaluation. (* Map.Sorted.Annotated.Law.tree.revaluation *)

(* Map.Sorted.Annotated.Law.tree.revaluation.projection *)
Theorem projection
  : forall {K : Type} {V : Type} {W : Type} (g : K -> V -> W) (t : Tree.Avl (Product K V)),
      Tree.Avl.map Product.first (Tree.Avl.map (revalue g) t) = Tree.Avl.map Product.first t.
Proof.
  intros K V W g t.
  lemma same
    : forall (q : Product &K &V), Product.first (revalue &g q) = Product.first q.
  {
    intro q.
    match &q with | introduction a b end.
    quod idem est.
  }
  leibniz (Tree.Avl.Law.mapping.composition (revalue &g) Product.first &t) in |- *.
  let proof facto
    := Tree.Avl.Law.mapping.extensionality
        (fun (q : Product &K &V) . Product.first (revalue &g q)) Product.first &t &same.
  ipso facto.
Qed.

(* Map.Sorted.Annotated.Law.tree.revaluation.validity *)
Theorem validity
  : forall {K : Type} {V : Type} {W : Type} (compare : K -> K -> Comparison) (g : K -> V -> W)
      (t : Tree.Avl (Product K V)),
      Assert (Tree.Avl.test.valid compare (Tree.Avl.map Product.first t)) ->
      Assert (Tree.Avl.test.valid compare (Tree.Avl.map Product.first (Tree.Avl.map (revalue g) t))).
Proof.
  intros K V W compare g t p.
  leibniz (revaluation.projection &g &t) in |- *.
  ipso &p.
Qed.

(* Map.Sorted.Annotated.Law.tree.revaluation.search *)
Theorem search
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      {V : Type} {W : Type} (g : K -> V -> W) (k : K) (t : Tree.Avl (Product K V)),
      Map.Sorted.tree.find compare k (Tree.Avl.map (revalue g) t)
      = Option.map (g k) (Map.Sorted.tree.find compare k t).
Proof.
  intros K compare lt C V W g k t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) h end per Tree.Avl.induction;
    try? [quod idem est].
  match &b with | introduction bk bv end.
  simpl in |- *.
  match (&compare &k &bk) with | | | end |- c.
  - ipso &IHl.
  - let proof e := modus aequans (Ordered.Law.comparison.equality.specification &k &bk), &c.
    leibniz &e in |- *.
    quod idem est.
  - ipso &IHr.
Qed.

End revaluation. (* Map.Sorted.Annotated.Law.tree.revaluation *)

End tree. (* Map.Sorted.Annotated.Law.tree *)

End Law1. (* Map.Sorted.Annotated.Law *)
Import Law1.

(* Each annotation multiplied on the left by [f] at its key. The tree is
 * mapped in place: the keys do not change, so neither does the proof.
 *)
(* Map.Sorted.Annotated.scale *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {A : Type},
 *   (A -> A -> A) -> (K -> A) -> Sorted compare A -> Sorted compare A]
 *)
Definition scale := fun {K : Type} {compare : K -> K -> Comparison} {A : Type}
                     (times : A -> A -> A) (f : K -> A) (m : Map.Sorted compare A) .
  match m with
  | Map.Sorted.introduction t p =>
      Map.Sorted.introduction
        (Tree.Avl.map (tree.revalue (fun (k : K) (a : A) . times (f k) a)) t)
        (tree.revaluation.validity compare (fun (k : K) (a : A) . times (f k) a) t p)
  end.

(* The sum of the annotations, in the order of the keys. *)
(* Map.Sorted.Annotated.sum *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {A : Type},
 *   (A -> A -> A) -> A -> Sorted compare A -> A]
 *)
Definition sum := fun {K : Type} {compare : K -> K -> Comparison} {A : Type}
                   (plus : A -> A -> A) (zero : A) (m : Map.Sorted compare A) .
  Map.Sorted.fold (fun (acc : A) (_ : K) (a : A) . plus acc a) zero m.

(* [h k] receives [g k v] for each pair [(k, v)] of [m], added to what [init]
 * and the pairs before already put there.
 *)
(* Map.Sorted.Annotated.accumulate *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {A : Type}
 *   {K' : Type} {compare' : K' -> K' -> Comparison} {lt' : K' -> K' -> Prop},
 *   Ordered compare' lt' -> (A -> A -> A) -> A -> (K -> K') -> (K -> V -> A) ->
 *   Sorted compare V -> Sorted compare' A -> Sorted compare' A]
 *)
Definition accumulate
  := fun {K : Type} {compare : K -> K -> Comparison} {V : Type} {A : Type}
      {K' : Type} {compare' : K' -> K' -> Comparison} {lt' : K' -> K' -> Prop}
      {C' : Ordered compare' lt'}
      (plus : A -> A -> A) (zero : A) (h : K -> K') (g : K -> V -> A)
      (m : Map.Sorted compare V) (init : Map.Sorted compare' A) .
  Map.Sorted.fold
    (fun (acc : Map.Sorted compare' A) (k : K) (v : V) .
      Map.Sorted.insert (h k) (plus (annotation zero (h k) acc) (g k v)) acc)
    init m.

(* The pointwise sum: [m2] accumulated into [m1], each key at itself. *)
(* Map.Sorted.Annotated.add *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {A : Type} {lt : K -> K -> Prop},
 *   Ordered compare lt -> (A -> A -> A) -> A -> Sorted compare A -> Sorted compare A -> Sorted compare A]
 *)
Definition add
  := fun {K : Type} {compare : K -> K -> Comparison} {A : Type} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (plus : A -> A -> A) (zero : A)
      (m1 : Map.Sorted compare A) (m2 : Map.Sorted compare A) .
  accumulate plus zero (fun (k : K) . k) (fun (_ : K) (a : A) . a) m2 m1.

Module push. (* Map.Sorted.Annotated.push *)

(* The annotations summed along [h]: [h k] receives the sum over every key
 * [k] that [h] sends there.
 *)
(* Map.Sorted.Annotated.push.forward *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {A : Type}, (A -> A -> A) -> A ->
 *   forall {K' : Type} (compare' : K' -> K' -> Comparison) {lt' : K' -> K' -> Prop},
 *   Ordered compare' lt' -> (K -> K') -> Sorted compare A -> Sorted compare' A]
 *)
Definition forward
  := fun {K : Type} {compare : K -> K -> Comparison} {A : Type} (plus : A -> A -> A) (zero : A)
      {K' : Type} (compare' : K' -> K' -> Comparison) {lt' : K' -> K' -> Prop}
      {C' : Ordered compare' lt'} (h : K -> K') (m : Map.Sorted compare A) .
  accumulate plus zero h (fun (_ : K) (a : A) . a) m (Map.Sorted.empty compare').

End push. (* Map.Sorted.Annotated.push *)

(* The product of the annotations of every two keys [k1] and [k2], summed at
 * [h k1 k2].
 *)
(* Map.Sorted.Annotated.convolve *)
(* [forall {K1 : Type} {compare1 : K1 -> K1 -> Comparison} {K2 : Type}
 *   {compare2 : K2 -> K2 -> Comparison} {A : Type}, (A -> A -> A) -> A -> (A -> A -> A) ->
 *   forall {K' : Type} (compare' : K' -> K' -> Comparison) {lt' : K' -> K' -> Prop},
 *   Ordered compare' lt' -> (K1 -> K2 -> K') -> Sorted compare1 A -> Sorted compare2 A -> Sorted compare' A]
 *)
Definition convolve
  := fun {K1 : Type} {compare1 : K1 -> K1 -> Comparison} {K2 : Type}
      {compare2 : K2 -> K2 -> Comparison} {A : Type} (plus : A -> A -> A) (zero : A)
      (times : A -> A -> A) {K' : Type} (compare' : K' -> K' -> Comparison)
      {lt' : K' -> K' -> Prop} {C' : Ordered compare' lt'} (h : K1 -> K2 -> K')
      (m1 : Map.Sorted compare1 A) (m2 : Map.Sorted compare2 A) .
  Map.Sorted.fold
    (fun (acc : Map.Sorted compare' A) (k1 : K1) (a : A) .
      accumulate plus zero (h k1) (fun (_ : K2) (b : A) . times a b) m2 acc)
    (Map.Sorted.empty compare') m1.

(* The pairs whose value is not [zero], built again into a map in the order
 * of their keys. Two coinciding maps keep the same pairs, and one sorted
 * list always builds the same tree, so their normal forms are equal.
 *)
(* Map.Sorted.Annotated.normalize *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
 *   Ordered compare lt -> forall {A : Type},
 *   Comparable A -> A -> Sorted compare A -> Sorted compare A]
 *)
Definition normalize
  := fun {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      {A : Type} {D : Comparable A} (zero : A)
      (m : Map.Sorted compare A) .
  Map.Sorted.convert.from.list compare
    (List.filter (fun (p : Product K A) . Support.test zero (Product.second p))
      (Map.Sorted.convert.into.list m)).

Module test. (* Map.Sorted.Annotated.test *)

(* Whether two maps coincide, decided on their normal forms by the tests of
 * the keys and of the values.
 *)
(* Map.Sorted.Annotated.test.coincident *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
 *   Ordered compare lt -> forall {A : Type},
 *   Comparable A -> A -> Sorted compare A -> Sorted compare A -> Bool]
 *)
Definition coincident
  := fun {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      {A : Type} {D : Comparable A} (zero : A)
      (m1 : Map.Sorted compare A) (m2 : Map.Sorted compare A) .
  Map.Sorted.equal_to (Product.equal_to (Product.introduction (Ordered.equal_to compare) Comparable.equal_to))
    (normalize zero m1) (normalize zero m2).

End test. (* Map.Sorted.Annotated.test *)

Module Law2. (* Map.Sorted.Annotated.Law *)

Module annotation. (* Map.Sorted.Annotated.Law.annotation *)

(* Map.Sorted.Annotated.Law.annotation.emptiness *)
Theorem emptiness
  : forall {K : Type} (compare : K -> K -> Comparison) {A : Type} (zero : A) (k : K),
      annotation zero k (Map.Sorted.empty compare) = zero.
Proof.
  intros K compare A zero k.
  simpl annotation in |- *.
  leibniz (Map.Sorted.Law.emptiness &compare &A &k) in |- *.
  quod idem est.
Qed.

(* Map.Sorted.Annotated.Law.annotation.insertion *)
Theorem insertion
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      {A : Type} (zero : A) (k : K) (a : A) (u : K) (m : Map.Sorted compare A),
      annotation zero u (Map.Sorted.insert k a m)
      = Support.iverson (annotation zero u m) a (Ordered.equal_to compare k u).
Proof.
  intros K compare lt C A zero k a u m.
  match (Ordered.equal_to &compare &k &u) with | | end |- c.
  - let proof e := modus aequans (Ordered.Law.comparison.equality.reflection &k &u), &c.
    leibniz &e in |- *.
    simpl annotation in |- *.
    leibniz (Map.Sorted.Law.insertion.retrieval &u &a &m) in |- *.
    quod idem est.
  - let proof n := modus aequans (Ordered.Law.comparison.equality.refutation &k &u), &c.
    simpl annotation in |- *.
    leibniz
      (Map.Sorted.Law.insertion.independence &u &k &a &m
        (fun (e : &u = &k) . &n (Identity.symmetry e)))
      in |- *.
    quod idem est.
Qed.

(* The annotation at [u] as a sum over the pairs of [m]: only the pair whose
 * key is [u], if any, adds anything.
 *)
(* Map.Sorted.Annotated.Law.annotation.expansion *)
Theorem expansion
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      {A : Type} {plus : A -> A -> A} {zero : A} {M : Monoid plus zero}
      (u : K) (m : Map.Sorted compare A),
      annotation zero u m
      = List.summation plus zero
          (fun (p : Product K A) .
            Support.iverson zero (Product.second p) (Ordered.equal_to compare (Product.first p) u))
          (Map.Sorted.convert.into.list m).
Proof.
  intros K compare lt C A plus zero M u m.
  let proof s := Map.Sorted.Law.conversion.order &m.
  lemma ht
    : forall (p : Product &K &A),
        Ordered.equal_to &compare (Product.first p) &u = true <-> Product.first p = &u.
  {
    intro p.
    ipso (Ordered.Law.comparison.equality.reflection (Product.first p) &u).
  }
  simpl annotation in |- *.
  match (Map.Sorted.find &u &m) with | | v end |- f.
  - lemma none
      : forall (p : Product &K &A), (Map.Sorted.convert.into.list &m contains_member p)%list ->
          Ordered.equal_to &compare (Product.first p) &u = false.
    {
      intros p cp.
      match &p with | introduction k v end.
      simpl Product.first in |- *.
      match (Ordered.equal_to &compare &k &u) with | | end |- d; try? [quod idem est].
      let proof e := modus aequans (Ordered.Law.comparison.equality.reflection &k &u), &d.
      leibniz &e in &cp.
      let proof found := modus aequans (Map.Sorted.Law.conversion.retrieval &u &v &m), &cp.
      leibniz &f in &found.
      ex &found quodlibet.
    }
    let proof facto
      := Identity.symmetry
          (List.Law.summation.rejection
            (fun (p : Product &K &A) . Ordered.equal_to &compare (Product.first p) &u)
            Product.second (Map.Sorted.convert.into.list &m) &none).
    ipso facto.
  - let proof cp := modus aequans (Map.Sorted.Law.conversion.retrieval &u &v &m), &f.
    let proof facto
      := Identity.symmetry
          (List.Law.summation.selection Product.first &u
            (fun (p : Product &K &A) . Ordered.equal_to &compare (Product.first p) &u)
            Product.second (Map.Sorted.convert.into.list &m) (Product.introduction &u &v) &ht &s &cp
            (Identity.reflexivity &u)).
    ipso facto.
Qed.

End annotation. (* Map.Sorted.Annotated.Law.annotation *)

Module singleton. (* Map.Sorted.Annotated.Law.singleton *)

(* Map.Sorted.Annotated.Law.singleton.specification *)
Theorem specification
  : forall {K : Type} (compare : K -> K -> Comparison) {lt : K -> K -> Prop} {C : Ordered compare lt}
      {A : Type} (zero : A) (k : K) (a : A) (u : K),
      annotation zero u (singleton compare k a) = Support.iverson zero a (Ordered.equal_to compare k u).
Proof.
  intros K compare lt C A zero k a u.
  simpl singleton in |- *.
  leibniz (annotation.insertion &zero &k &a &u (Map.Sorted.empty &compare)) in |- *.
  leibniz (annotation.emptiness &compare &zero &u) in |- *.
  quod idem est.
Qed.

End singleton. (* Map.Sorted.Annotated.Law.singleton *)

Module membership. (* Map.Sorted.Annotated.Law.membership *)

(* Map.Sorted.Annotated.Law.membership.insertion *)
Theorem insertion
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      {A : Type} (j : K) (k : K) (a : A) (m : Map.Sorted compare A),
      j = k \/ Map.Sorted.test.member j m = true ->
      Map.Sorted.test.member j (Map.Sorted.insert k a m) = true.
Proof.
  intros K compare lt C A j k a m h.
  simpl Map.Sorted.test.member in |- *.
  match (Ordered.equal_to &compare &j &k) with | | end |- c.
  - let proof e := modus aequans (Ordered.Law.comparison.equality.reflection &j &k), &c.
    leibniz &e in |- *.
    leibniz (Map.Sorted.Law.insertion.retrieval &k &a &m) in |- *.
    quod idem est.
  - let proof n := modus aequans (Ordered.Law.comparison.equality.refutation &j &k), &c.
    leibniz (Map.Sorted.Law.insertion.independence &j &k &a &m &n) in |- *.
    match &h with | e | p end.
    + ex (&n &e) quodlibet.
    + simpl Map.Sorted.test.member in &p.
      ipso &p.
Qed.

(* Map.Sorted.Annotated.Law.membership.scaling *)
Theorem scaling
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      {A : Type} (times : A -> A -> A) (f : K -> A) (k : K) (m : Map.Sorted compare A),
      Map.Sorted.test.member k (scale times f m) = Map.Sorted.test.member k m.
Proof.
  intros K compare lt C A times f k m.
  match &m with | introduction t p end.
  simpl Map.Sorted.test.member, Map.Sorted.find, scale, Map.Sorted.convert.into.avl in |- *.
  leibniz
    (tree.revaluation.search (fun (k0 : &K) (a : &A) . &times (&f k0) a) &k &t)
    in |- *.
  match (Map.Sorted.tree.find &compare &k &t) with | | a end; quod idem est.
Qed.

(* Map.Sorted.Annotated.Law.membership.accumulation *)
Theorem accumulation
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {A : Type}
      {K' : Type} {compare' : K' -> K' -> Comparison} {lt' : K' -> K' -> Prop}
      {C' : Ordered compare' lt'} (plus : A -> A -> A) (zero : A) (h : K -> K') (g : K -> V -> A)
      (m : Map.Sorted compare V) (init : Map.Sorted compare' A)
      (u : K'),
      Map.Sorted.test.member u init = true
      \/ (forsome (p : Product K V),
            (Map.Sorted.convert.into.list m contains_member p)%list /\ h (Product.first p) = u) ->
      Map.Sorted.test.member u (accumulate plus zero h g m init) = true.
Proof.
  intros K compare V A K' compare' lt' C' plus zero h g m init u hu.
  lemma kept
    : forall (l : List (Product &K &V)) (acc : Map.Sorted &compare' &A),
        Map.Sorted.test.member &u acc = true ->
        Map.Sorted.test.member &u
          (List.fold.left
            (fun (acc0 : Map.Sorted &compare' &A) (p : Product &K &V) .
              Map.Sorted.insert (&h (Product.first p))
                (&plus (annotation &zero (&h (Product.first p)) acc0)
                  (&g (Product.first p) (Product.second p)))
                acc0)
            acc l)
        = true.
  {
    intro l.
    match &l with | | p l' by IH end per List.induction.
    - intros acc c.
      ipso &c.
    - intros acc c.
      let proof facto
        := &IH
            (Map.Sorted.insert (&h (Product.first &p))
              (&plus (annotation &zero (&h (Product.first &p)) acc)
                (&g (Product.first &p) (Product.second &p)))
              acc)
            (membership.insertion &u (&h (Product.first &p))
              (&plus (annotation &zero (&h (Product.first &p)) acc)
                (&g (Product.first &p) (Product.second &p)))
              acc (disjoin _, &c)).
      ipso facto.
  }
  lemma added
    : forall (l : List (Product &K &V)) (acc : Map.Sorted &compare' &A),
        (forsome (p : Product &K &V), (l contains_member p)%list /\ &h (Product.first p) = &u) ->
        Map.Sorted.test.member &u
          (List.fold.left
            (fun (acc0 : Map.Sorted &compare' &A) (p : Product &K &V) .
              Map.Sorted.insert (&h (Product.first p))
                (&plus (annotation &zero (&h (Product.first p)) acc0)
                  (&g (Product.first p) (Product.second p)))
                acc0)
            acc l)
        = true.
  {
    intro l.
    match &l with | | q l' by IH end per List.induction.
    - intros acc w.
      match &w with | p pw end.
      match &pw with | c _ end.
      ex &c quodlibet.
    - intros acc w.
      match &w with | p pw end.
      match &pw with | c e end.
      simpl in &c.
      match &c with | pq | pl end.
      + leibniz &pq in &e.
        let proof facto
          := &kept &l'
              (Map.Sorted.insert (&h (Product.first &q))
                (&plus (annotation &zero (&h (Product.first &q)) acc)
                  (&g (Product.first &q) (Product.second &q)))
                acc)
              (membership.insertion &u (&h (Product.first &q))
                (&plus (annotation &zero (&h (Product.first &q)) acc)
                  (&g (Product.first &q) (Product.second &q)))
                acc (disjoin (Identity.symmetry &e), _)).
        ipso facto.
      + lemma w'
          : forsome (p0 : Product &K &V), (&l' contains_member p0)%list /\ &h (Product.first p0) = &u.
        {
          exists &p.
          ipso (conjoin &pl, &e).
        }
        let proof facto
          := &IH
              (Map.Sorted.insert (&h (Product.first &q))
                (&plus (annotation &zero (&h (Product.first &q)) acc)
                  (&g (Product.first &q) (Product.second &q)))
                acc)
              &w'.
        ipso facto.
  }
  match &hu with | c | w end.
  - ipso (&kept (Map.Sorted.convert.into.list &m) &init &c).
  - ipso (&added (Map.Sorted.convert.into.list &m) &init &w).
Qed.

(* Map.Sorted.Annotated.Law.membership.addition *)
Theorem addition
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      {A : Type} (plus : A -> A -> A) (zero : A) (m1 : Map.Sorted compare A)
      (m2 : Map.Sorted compare A) (k : K),
      Map.Sorted.test.member k m1 = true \/ Map.Sorted.test.member k m2 = true ->
      Map.Sorted.test.member k (add plus zero m1 m2) = true.
Proof.
  intros K compare lt C A plus zero m1 m2 k h.
  match &h with | c1 | c2 end.
  - let proof facto
      := membership.accumulation &plus &zero (fun (j : &K) . j) (fun (_ : &K) (a : &A) . a)
          &m2 &m1 &k (disjoin &c1, _).
    ipso facto.
  - simpl Map.Sorted.test.member in &c2.
    match (Map.Sorted.find &k &m2) with | | v end |- f; try? [quod est absurdum].
    let proof cp := modus aequans (Map.Sorted.Law.conversion.retrieval &k &v &m2), &f.
    lemma w
      : forsome (p : Product &K &A),
          (Map.Sorted.convert.into.list &m2 contains_member p)%list
          /\ (fun (j : &K) . j) (Product.first p) = &k.
    {
      exists (Product.introduction &k &v).
      ipso (conjoin &cp, (Identity.reflexivity &k)).
    }
    let proof facto
      := membership.accumulation &plus &zero (fun (j : &K) . j) (fun (_ : &K) (a : &A) . a)
          &m2 &m1 &k (disjoin _, &w).
    ipso facto.
Qed.

End membership. (* Map.Sorted.Annotated.Law.membership *)

Module scaling. (* Map.Sorted.Annotated.Law.scaling *)

(* Map.Sorted.Annotated.Law.scaling.specification *)
Theorem specification
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      {A : Type} {plus : A -> A -> A} {zero : A} {times : A -> A -> A} {one : A}
      {S : Semi.Ring plus zero times one} (f : K -> A) (k : K) (m : Map.Sorted compare A),
      annotation zero k (scale times f m) = times (f k) (annotation zero k m).
Proof.
  intros K compare lt C A plus zero times one S f k m.
  match &m with | introduction t p end.
  simpl annotation, scale, Map.Sorted.find, Map.Sorted.convert.into.avl in |- *.
  leibniz
    (tree.revaluation.search (fun (k0 : &K) (a : &A) . &times (&f k0) a) &k &t)
    in |- *.
  match (Map.Sorted.tree.find &compare &k &t) with | | a end; try? [quod idem est].
  simpl in |- *.
  match (Semi.Ring.annihilation (&f &k)) with | _ r end.
  ipso &r.
Qed.

(* Map.Sorted.Annotated.Law.scaling.congruence *)
Theorem congruence
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      {A : Type} {plus : A -> A -> A} {zero : A} {times : A -> A -> A} {one : A}
      {S : Semi.Ring plus zero times one} (f : K -> A) (m1 : Map.Sorted compare A)
      (m2 : Map.Sorted compare A),
      Coincident zero m1 m2 -> Coincident zero (scale times f m1) (scale times f m2).
Proof.
  intros K compare lt C A plus zero times one S f m1 m2 h.
  simpl Coincident in &h |- *.
  intro k.
  leibniz (scaling.specification &f &k &m1), (scaling.specification &f &k &m2), (&h &k) in |- *.
  quod idem est.
Qed.

(* Map.Sorted.Annotated.Law.scaling.extensionality *)
Theorem extensionality
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      {A : Type} {plus : A -> A -> A} {zero : A} {times : A -> A -> A} {one : A}
      {S : Semi.Ring plus zero times one} (f : K -> A) (g : K -> A) (m : Map.Sorted compare A),
      (forall (k : K), f k = g k \/ annotation zero k m = zero) ->
      Coincident zero (scale times f m) (scale times g m).
Proof.
  intros K compare lt C A plus zero times one S f g m h.
  simpl Coincident in |- *.
  intro k.
  leibniz (scaling.specification &f &k &m), (scaling.specification &g &k &m) in |- *.
  match (&h &k) with | e | z end.
  - leibniz &e in |- *.
    quod idem est.
  - match (Semi.Ring.annihilation (&f &k)) with | _ zf end.
    match (Semi.Ring.annihilation (&g &k)) with | _ zg end.
    leibniz &z, &zf, &zg in |- *.
    quod idem est.
Qed.

(* Map.Sorted.Annotated.Law.scaling.conversion *)
Theorem conversion
  : forall {K : Type} {compare : K -> K -> Comparison} {A : Type} (times : A -> A -> A) (f : K -> A)
      (m : Map.Sorted compare A),
      Map.Sorted.convert.into.list (scale times f m)
      = List.map (tree.revalue (fun (k : K) (a : A) . times (f k) a))
          (Map.Sorted.convert.into.list m).
Proof.
  intros K compare A times f m.
  match &m with | introduction t p end.
  simpl Map.Sorted.convert.into.list, scale, Map.Sorted.convert.into.avl in |- *.
  leibniz
    (Tree.Avl.Law.mapping.commutation.conversion.tree
      (tree.revalue (fun (k : &K) (a : &A) . &times (&f k) a)) &t),
    (Tree.Binary.Law.conversion.mapping
      (tree.revalue (fun (k : &K) (a : &A) . &times (&f k) a)) (Tree.Avl.convert.into.tree &t))
    in |- *.
  quod idem est.
Qed.

End scaling. (* Map.Sorted.Annotated.Law.scaling *)

Module accumulation. (* Map.Sorted.Annotated.Law.accumulation *)

(* Map.Sorted.Annotated.Law.accumulation.specification *)
Theorem specification
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {A : Type}
      {K' : Type} {compare' : K' -> K' -> Comparison} {lt' : K' -> K' -> Prop}
      {C' : Ordered compare' lt'} {plus : A -> A -> A} {zero : A} {M : Monoid plus zero}
      (h : K -> K') (g : K -> V -> A) (m : Map.Sorted compare V) (init : Map.Sorted compare' A)
      (u : K'),
      annotation zero u (accumulate plus zero h g m init)
      = plus (annotation zero u init)
          (List.summation plus zero
            (fun (p : Product K V) .
              Support.iverson zero (g (Product.first p) (Product.second p))
                (Ordered.equal_to compare' (h (Product.first p)) u))
            (Map.Sorted.convert.into.list m)).
Proof.
  intros K compare V A K' compare' lt' C' plus zero M h g m init u.
  lemma step
    : forall (acc : Map.Sorted &compare' &A) (k : &K) (v : &V),
        annotation &zero &u
          (Map.Sorted.insert (&h k) (&plus (annotation &zero (&h k) acc) (&g k v)) acc)
        = &plus (annotation &zero &u acc)
            (Support.iverson &zero (&g k v) (Ordered.equal_to &compare' (&h k) &u)).
  {
    intros acc k v.
    leibniz
      (annotation.insertion &zero (&h k) (&plus (annotation &zero (&h k) acc) (&g k v)) &u acc)
      in |- *.
    match (Ordered.equal_to &compare' (&h k) &u) with | | end |- c.
    - let proof e := modus aequans (Ordered.Law.comparison.equality.reflection (&h k) &u), &c.
      simpl Support.iverson in |- *.
      leibniz &e in |- *.
      quod idem est.
    - simpl Support.iverson in |- *.
      match (Monoid.identity (annotation &zero &u acc)) with | _ r end.
      ipso &r.
  }
  lemma general
    : forall (l : List (Product &K &V)) (acc : Map.Sorted &compare' &A),
        annotation &zero &u
          (List.fold.left
            (fun (acc0 : Map.Sorted &compare' &A) (p : Product &K &V) .
              Map.Sorted.insert (&h (Product.first p))
                (&plus (annotation &zero (&h (Product.first p)) acc0)
                  (&g (Product.first p) (Product.second p)))
                acc0)
            acc l)
        = &plus (annotation &zero &u acc)
            (List.summation &plus &zero
              (fun (p : Product &K &V) .
                Support.iverson &zero (&g (Product.first p) (Product.second p))
                  (Ordered.equal_to &compare' (&h (Product.first p)) &u))
              l).
  {
    intro l.
    match &l with | | p l' by IH end per List.induction.
    - intro acc.
      simpl in |- *.
      match (Monoid.identity (annotation &zero &u acc)) with | _ r end.
      ipso &r.
    - intro acc.
      let proof i
        := &IH
            (Map.Sorted.insert (&h (Product.first &p))
              (&plus (annotation &zero (&h (Product.first &p)) acc)
                (&g (Product.first &p) (Product.second &p)))
              acc).
      leibniz (&step acc (Product.first &p) (Product.second &p)) in &i.
      ipso (Identity.transitivity &i (Semi.Group.associativity _ _ _)).
  }
  ipso (&general (Map.Sorted.convert.into.list &m) &init).
Qed.

(* In a list ordered by its keys, the head's key is below every later key. *)
(* Map.Sorted.Annotated.Law.accumulation.ordering *)
Local Lemma ordering
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} {V : Type} (p : Product K V) (l : List (Product K V))
      (q : Product K V),
      List.Sorted
        (fun (a : Product K V) (b : Product K V) .
          Ordered.less_than compare (Product.first a) (Product.first b))
        (p :: l)%list ->
      (l contains_member q)%list -> lt (Product.first p) (Product.first q).
Proof.
  intros K compare lt C V p l q s c.
  match &s with | a _ end.
  let proof r
    := modus aequans
        (List.Law.quantification.all.specification
          (fun (b : Product &K &V) .
            Ordered.less_than &compare (Product.first &p) (Product.first b) = true)
          &l),
        &a.
  let proof facto
    := modus aequans (Ordered.Law.order.strict.reflection (Product.first &p) (Product.first &q)),
        (&r &q &c).
  ipso facto.
Qed.

(* A key below the head's key of a list ordered by its keys is no key of it. *)
(* Map.Sorted.Annotated.Law.accumulation.absence *)
Local Lemma absence
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} {V : Type} (k : K) (p : Product K V) (l : List (Product K V)),
      List.Sorted
        (fun (a : Product K V) (b : Product K V) .
          Ordered.less_than compare (Product.first a) (Product.first b))
        (p :: l)%list ->
      lt k (Product.first p) ->
      forall (w : V), ~ ((p :: l)%list contains_member Product.introduction k w)%list.
Proof.
  intros K compare lt C V k p l s below w.
  simpl (~ _) in |- *.
  intro c.
  match &c with | same | later end.
  - leibniz <- &same in &below.
    ex (Ordered.Law.order.strict.irreflexivity &k &below) quodlibet.
  - let proof above := accumulation.ordering &p &l (Product.introduction &k &w) &s &later.
    ex
      (Ordered.Law.order.strict.irreflexivity &k
        (Ordered.transitivity &k (Product.first &p) &k &below &above))
      quodlibet.
Qed.

(* A pair whose value [f] sends to [zero] adds nothing to the sum. *)
(* Map.Sorted.Annotated.Law.accumulation.dropping *)
Local Lemma dropping
  : forall {X : Type} {A : Type} {plus : A -> A -> A} {zero : A} {M : Monoid plus zero}
      (f : X -> A) (x : X) (l : List X),
      f x = zero -> List.summation plus zero f (x :: l)%list = List.summation plus zero f l.
Proof.
  intros X A plus zero M f x l e.
  lemma step
    : List.summation &plus &zero &f (&x :: &l)%list
      = &plus (&f &x) (List.summation &plus &zero &f &l).
  {
    quod idem est.
  }
  leibniz &step, &e in |- *.
  match (Monoid.identity (List.summation &plus &zero &f &l)) with | left _ end.
  ipso &left.
Qed.

(* Two lists ordered by their keys, that agree on every key they share and hold
 * [zeroV] at every key only one of them holds, have the same sum under an [f]
 * that sends [zeroV] to [zero]; walked together, key by key.
 *)
(* Map.Sorted.Annotated.Law.accumulation.merging *)
Local Lemma merging
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} {V : Type} (zeroV : V) {A : Type} {plus : A -> A -> A} {zero : A}
      {M : Monoid plus zero} (f : Product K V -> A) (l1 : List (Product K V))
      (l2 : List (Product K V)),
      (forall (k : K), f (Product.introduction k zeroV) = zero) ->
      List.Sorted
        (fun (a : Product K V) (b : Product K V) .
          Ordered.less_than compare (Product.first a) (Product.first b))
        l1 ->
      List.Sorted
        (fun (a : Product K V) (b : Product K V) .
          Ordered.less_than compare (Product.first a) (Product.first b))
        l2 ->
      (forall (k : K) (v1 : V) (v2 : V),
        (l1 contains_member Product.introduction k v1)%list ->
        (l2 contains_member Product.introduction k v2)%list -> v1 = v2) ->
      (forall (k : K) (v : V),
        (l1 contains_member Product.introduction k v)%list ->
        (forall (w : V), ~ (l2 contains_member Product.introduction k w)%list) -> v = zeroV) ->
      (forall (k : K) (v : V),
        (l2 contains_member Product.introduction k v)%list ->
        (forall (w : V), ~ (l1 contains_member Product.introduction k w)%list) -> v = zeroV) ->
      List.summation plus zero f l1 = List.summation plus zero f l2.
Proof.
  intros K compare lt C V zeroV A plus zero M f l1.
  match &l1 with | | p1 l1' by IH1 end per List.induction.
  - intro l2.
    match &l2 with | | p2 l2' by IH2 end per List.induction.
    + intros z s1 s2 h1 h2 h3.
      quod idem est.
    + intros z s1 s2 h1 h2 h3.
      match &p2 with | introduction k2 v2 end.
      lemma none
        : forall (w : &V),
            ~ (@List.Nil (Product &K &V) contains_member Product.introduction &k2 w)%list.
      {
        intro w.
        simpl (~ _) in |- *.
        intro c.
        ex &c quodlibet.
      }
      let proof v0 := &h3 &k2 &v2 (disjoin (refl _), _) &none.
      leibniz &v0 in |- *.
      leibniz (accumulation.dropping &f (Product.introduction &k2 &zeroV) &l2' (&z &k2)) in |- *.
      match &s2 with | _ s2' end.
      lemma h1'
        : forall (k : &K) (a : &V) (b : &V),
            (@List.Nil (Product &K &V) contains_member Product.introduction k a)%list ->
            (&l2' contains_member Product.introduction k b)%list -> a = b.
      {
        intros k a b ca.
        ex &ca quodlibet.
      }
      lemma h2'
        : forall (k : &K) (v : &V),
            (@List.Nil (Product &K &V) contains_member Product.introduction k v)%list ->
            (forall (w : &V), ~ (&l2' contains_member Product.introduction k w)%list) ->
            v = &zeroV.
      {
        intros k v ca.
        ex &ca quodlibet.
      }
      lemma h3'
        : forall (k : &K) (v : &V),
            (&l2' contains_member Product.introduction k v)%list ->
            (forall (w : &V),
              ~ (@List.Nil (Product &K &V) contains_member Product.introduction k w)%list) ->
            v = &zeroV.
      {
        intros k v cb n.
        ipso (&h3 k v (disjoin _, &cb) &n).
      }
      ipso (&IH2 &z &s1 &s2' &h1' &h2' &h3').
  - intro l2.
    match &p1 with | introduction k1 v1 end.
    match &l2 with | | p2 l2' by IH2 end per List.induction.
    + intros z s1 s2 h1 h2 h3.
      lemma none
        : forall (w : &V),
            ~ (@List.Nil (Product &K &V) contains_member Product.introduction &k1 w)%list.
      {
        intro w.
        simpl (~ _) in |- *.
        intro c.
        ex &c quodlibet.
      }
      let proof v0 := &h2 &k1 &v1 (disjoin (refl _), _) &none.
      leibniz &v0 in |- *.
      leibniz (accumulation.dropping &f (Product.introduction &k1 &zeroV) &l1' (&z &k1)) in |- *.
      match &s1 with | _ s1' end.
      lemma h1'
        : forall (k : &K) (a : &V) (b : &V),
            (&l1' contains_member Product.introduction k a)%list ->
            (@List.Nil (Product &K &V) contains_member Product.introduction k b)%list -> a = b.
      {
        intros k a b ca cb.
        ex &cb quodlibet.
      }
      lemma h2'
        : forall (k : &K) (v : &V),
            (&l1' contains_member Product.introduction k v)%list ->
            (forall (w : &V),
              ~ (@List.Nil (Product &K &V) contains_member Product.introduction k w)%list) ->
            v = &zeroV.
      {
        intros k v ca n.
        ipso (&h2 k v (disjoin _, &ca) &n).
      }
      lemma h3'
        : forall (k : &K) (v : &V),
            (@List.Nil (Product &K &V) contains_member Product.introduction k v)%list ->
            (forall (w : &V), ~ (&l1' contains_member Product.introduction k w)%list) ->
            v = &zeroV.
      {
        intros k v cb.
        ex &cb quodlibet.
      }
      ipso (&IH1 List.Nil &z &s1' &s2 &h1' &h2' &h3').
    + intros z s1 s2 h1 h2 h3.
      match &p2 with | introduction k2 v2 end.
      let proof s1c := &s1.
      match &s1c with | _ s1' end.
      let proof s2c := &s2.
      match &s2c with | _ s2' end.
      match (&compare &k1 &k2) with | | | end |- c.
      * let proof below := modus aequans (Ordered.Law.comparison.strict.specification &k1 &k2), &c.
        let proof miss
          := accumulation.absence &k1 (Product.introduction &k2 &v2) &l2' &s2 &below.
        let proof v0 := &h2 &k1 &v1 (disjoin (refl _), _) &miss.
        leibniz &v0 in |- *.
        leibniz (accumulation.dropping &f (Product.introduction &k1 &zeroV) &l1' (&z &k1)) in |- *.
        lemma h1'
          : forall (k : &K) (a : &V) (b : &V),
              (&l1' contains_member Product.introduction k a)%list ->
              ((Product.introduction &k2 &v2 :: &l2')%list
                contains_member Product.introduction k b)%list ->
              a = b.
        {
          intros k a b ca cb.
          ipso (&h1 k a b (disjoin _, &ca) &cb).
        }
        lemma h2'
          : forall (k : &K) (v : &V),
              (&l1' contains_member Product.introduction k v)%list ->
              (forall (w : &V),
                ~ ((Product.introduction &k2 &v2 :: &l2')%list
                    contains_member Product.introduction k w)%list) ->
              v = &zeroV.
        {
          intros k v ca n.
          ipso (&h2 k v (disjoin _, &ca) &n).
        }
        lemma h3'
          : forall (k : &K) (v : &V),
              ((Product.introduction &k2 &v2 :: &l2')%list
                contains_member Product.introduction k v)%list ->
              (forall (w : &V), ~ (&l1' contains_member Product.introduction k w)%list) ->
              v = &zeroV.
        {
          intros k v cb n.
          lemma n'
            : forall (w : &V),
                ~ ((Product.introduction &k1 &v1 :: &l1')%list
                    contains_member Product.introduction k w)%list.
          {
            intro w.
            simpl (~ _) in |- *.
            intro ca.
            match &ca with | same | later end.
            - match (Product.Law.introduction.injectivity &same) with | kk _ end.
              leibniz &kk in &cb.
              ex (&miss &v &cb) quodlibet.
            - ex (&n &w &later) quodlibet.
          }
          ipso (&h3 k v &cb &n').
        }
        let proof facto
          := &IH1 (Product.introduction &k2 &v2 :: &l2')%list &z &s1' &s2 &h1' &h2' &h3'.
        ipso facto.
      * let proof same := modus aequans (Ordered.Law.comparison.equality.specification &k1 &k2), &c.
        leibniz <- &same in &s2, &h1, &h2, &h3 |- *.
        let proof vv := &h1 &k1 &v1 &v2 (disjoin (refl _), _) (disjoin (refl _), _).
        leibniz <- &vv in &s2, &h1, &h2, &h3 |- *.
        lemma step1
          : List.summation &plus &zero &f (Product.introduction &k1 &v1 :: &l1')%list
            = &plus (&f (Product.introduction &k1 &v1)) (List.summation &plus &zero &f &l1').
        {
          quod idem est.
        }
        lemma step2
          : List.summation &plus &zero &f (Product.introduction &k1 &v1 :: &l2')%list
            = &plus (&f (Product.introduction &k1 &v1)) (List.summation &plus &zero &f &l2').
        {
          quod idem est.
        }
        leibniz &step1, &step2 in |- *.
        lemma h1'
          : forall (k : &K) (a : &V) (b : &V),
              (&l1' contains_member Product.introduction k a)%list ->
              (&l2' contains_member Product.introduction k b)%list -> a = b.
        {
          intros k a b ca cb.
          ipso (&h1 k a b (disjoin _, &ca) (disjoin _, &cb)).
        }
        lemma h2'
          : forall (k : &K) (v : &V),
              (&l1' contains_member Product.introduction k v)%list ->
              (forall (w : &V), ~ (&l2' contains_member Product.introduction k w)%list) ->
              v = &zeroV.
        {
          intros k v ca n.
          lemma n'
            : forall (w : &V),
                ~ ((Product.introduction &k1 &v1 :: &l2')%list
                    contains_member Product.introduction k w)%list.
          {
            intro w.
            simpl (~ _) in |- *.
            intro cb.
            match &cb with | same' | later end.
            - match (Product.Law.introduction.injectivity &same') with | kk _ end.
              let proof above
                := accumulation.ordering (Product.introduction &k1 &v1) &l1'
                    (Product.introduction k &v) &s1 &ca.
              leibniz &kk in &above.
              ex (Ordered.Law.order.strict.irreflexivity &k1 &above) quodlibet.
            - ex (&n &w &later) quodlibet.
          }
          ipso (&h2 k v (disjoin _, &ca) &n').
        }
        lemma h3'
          : forall (k : &K) (v : &V),
              (&l2' contains_member Product.introduction k v)%list ->
              (forall (w : &V), ~ (&l1' contains_member Product.introduction k w)%list) ->
              v = &zeroV.
        {
          intros k v cb n.
          lemma n'
            : forall (w : &V),
                ~ ((Product.introduction &k1 &v1 :: &l1')%list
                    contains_member Product.introduction k w)%list.
          {
            intro w.
            simpl (~ _) in |- *.
            intro ca.
            match &ca with | same' | later end.
            - match (Product.Law.introduction.injectivity &same') with | kk _ end.
              let proof above
                := accumulation.ordering (Product.introduction &k1 &v1) &l2'
                    (Product.introduction k &v) &s2 &cb.
              leibniz &kk in &above.
              ex (Ordered.Law.order.strict.irreflexivity &k1 &above) quodlibet.
            - ex (&n &w &later) quodlibet.
          }
          ipso (&h3 k v (disjoin _, &cb) &n').
        }
        leibniz (&IH1 &l2' &z &s1' &s2' &h1' &h2' &h3') in |- *.
        quod idem est.
      * let proof above
          := modus aequans (Ordered.Law.comparison.strict.transposition.specification &k1 &k2), &c.
        let proof miss
          := accumulation.absence &k2 (Product.introduction &k1 &v1) &l1' &s1 &above.
        let proof v0 := &h3 &k2 &v2 (disjoin (refl _), _) &miss.
        leibniz &v0 in |- *.
        leibniz (accumulation.dropping &f (Product.introduction &k2 &zeroV) &l2' (&z &k2)) in |- *.
        lemma h1'
          : forall (k : &K) (a : &V) (b : &V),
              ((Product.introduction &k1 &v1 :: &l1')%list
                contains_member Product.introduction k a)%list ->
              (&l2' contains_member Product.introduction k b)%list -> a = b.
        {
          intros k a b ca cb.
          ipso (&h1 k a b &ca (disjoin _, &cb)).
        }
        lemma h2'
          : forall (k : &K) (v : &V),
              ((Product.introduction &k1 &v1 :: &l1')%list
                contains_member Product.introduction k v)%list ->
              (forall (w : &V), ~ (&l2' contains_member Product.introduction k w)%list) ->
              v = &zeroV.
        {
          intros k v ca n.
          lemma n'
            : forall (w : &V),
                ~ ((Product.introduction &k2 &v2 :: &l2')%list
                    contains_member Product.introduction k w)%list.
          {
            intro w.
            simpl (~ _) in |- *.
            intro cb.
            match &cb with | same | later end.
            - match (Product.Law.introduction.injectivity &same) with | kk _ end.
              leibniz &kk in &ca.
              ex (&miss &v &ca) quodlibet.
            - ex (&n &w &later) quodlibet.
          }
          ipso (&h2 k v &ca &n').
        }
        lemma h3'
          : forall (k : &K) (v : &V),
              (&l2' contains_member Product.introduction k v)%list ->
              (forall (w : &V),
                ~ ((Product.introduction &k1 &v1 :: &l1')%list
                    contains_member Product.introduction k w)%list) ->
              v = &zeroV.
        {
          intros k v cb n.
          ipso (&h3 k v (disjoin _, &cb) &n).
        }
        ipso (&IH2 &z &s1 &s2' &h1' &h2' &h3').
Qed.

(* A key at a pair of the map's list is annotated with the pair's value. *)
(* Map.Sorted.Annotated.Law.accumulation.retrieval *)
Local Lemma retrieval
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} {V : Type} (zeroV : V) (m : Map.Sorted compare V) (k : K) (v : V),
      (Map.Sorted.convert.into.list m contains_member Product.introduction k v)%list ->
      annotation zeroV k m = v.
Proof.
  intros K compare lt C V zeroV m k v c.
  simpl annotation in |- *.
  leibniz (modus aequans (Map.Sorted.Law.conversion.retrieval &k &v &m), &c) in |- *.
  quod idem est.
Qed.

(* A key at no pair of the map's list is annotated [zeroV]. *)
(* Map.Sorted.Annotated.Law.accumulation.vacancy *)
Local Lemma vacancy
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} {V : Type} (zeroV : V) (m : Map.Sorted compare V) (k : K),
      (forall (w : V),
        ~ (Map.Sorted.convert.into.list m contains_member Product.introduction k w)%list) ->
      annotation zeroV k m = zeroV.
Proof.
  intros K compare lt C V zeroV m k n.
  simpl annotation in |- *.
  match (Map.Sorted.find &k &m) with | | w end |- f; try? [quod idem est].
  ex (&n &w (modus aequans (Map.Sorted.Law.conversion.retrieval &k &w &m), &f)) quodlibet.
Qed.

(* Pairing each key of a sorted list with a value keeps the list sorted by its
 * keys.
 *)
(* Map.Sorted.Annotated.Law.accumulation.pairing *)
Local Lemma pairing
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} (a : K -> V) (L : List K),
      List.Sorted (Ordered.less_than compare) L ->
      List.Sorted
        (fun (p : Product K V) (q : Product K V) .
          Ordered.less_than compare (Product.first p) (Product.first q))
        (List.map (fun (k : K) . Product.introduction k (a k)) L).
Proof.
  intros K compare V a L.
  lemma all
    : forall (x : &K) (l : List &K),
        List.All (fun (b : &K) . Ordered.less_than &compare x b = true) l ->
        List.All
          (fun (q : Product &K &V) . Ordered.less_than &compare x (Product.first q) = true)
          (List.map (fun (k : &K) . Product.introduction k (&a k)) l).
  {
    intros x l.
    match &l with | | y l' by IH end per List.induction.
    - intro h.
      ipso I.
    - intro h.
      match &h with | hy hl end.
      ipso (conjoin &hy, (&IH &hl)).
  }
  match &L with | | x L' by IH end per List.induction.
  - intro s.
    ipso I.
  - intro s.
    match &s with | hx sL' end.
    ipso (conjoin (&all &x &L' &hx), (&IH &sL')).
Qed.

(* Coinciding maps have one sum over their lists of pairs under an [f] that sends
 * [zeroV] to [zero].
 *)
(* Map.Sorted.Annotated.Law.accumulation.coincidence *)
Local Lemma coincidence
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} {V : Type} (zeroV : V) {A : Type} {plus : A -> A -> A} {zero : A}
      {M : Monoid plus zero} (f : Product K V -> A) (m1 : Map.Sorted compare V)
      (m2 : Map.Sorted compare V),
      (forall (k : K), f (Product.introduction k zeroV) = zero) ->
      Coincident zeroV m1 m2 ->
      List.summation plus zero f (Map.Sorted.convert.into.list m1)
      = List.summation plus zero f (Map.Sorted.convert.into.list m2).
Proof.
  intros K compare lt C V zeroV A plus zero M f m1 m2 z e.
  simpl Coincident in &e.
  let proof value := accumulation.retrieval &zeroV.
  let proof vacancy := accumulation.vacancy &zeroV.
  lemma h1
    : forall (k : &K) (a : &V) (b : &V),
        (Map.Sorted.convert.into.list &m1 contains_member Product.introduction k a)%list ->
        (Map.Sorted.convert.into.list &m2 contains_member Product.introduction k b)%list -> a = b.
  {
    intros k a b ca cb.
    leibniz <- (&value &m1 k a &ca), <- (&value &m2 k b &cb) in |- *.
    ipso (&e k).
  }
  lemma h2
    : forall (k : &K) (v : &V),
        (Map.Sorted.convert.into.list &m1 contains_member Product.introduction k v)%list ->
        (forall (w : &V),
          ~ (Map.Sorted.convert.into.list &m2 contains_member Product.introduction k w)%list) ->
        v = &zeroV.
  {
    intros k v ca n.
    leibniz <- (&value &m1 k v &ca), (&e k) in |- *.
    ipso (&vacancy &m2 k &n).
  }
  lemma h3
    : forall (k : &K) (v : &V),
        (Map.Sorted.convert.into.list &m2 contains_member Product.introduction k v)%list ->
        (forall (w : &V),
          ~ (Map.Sorted.convert.into.list &m1 contains_member Product.introduction k w)%list) ->
        v = &zeroV.
  {
    intros k v cb n.
    leibniz <- (&value &m2 k v &cb), <- (&e k) in |- *.
    ipso (&vacancy &m1 k &n).
  }
  let proof facto
    := accumulation.merging &zeroV &f (Map.Sorted.convert.into.list &m1)
        (Map.Sorted.convert.into.list &m2) &z (Map.Sorted.Law.conversion.order &m1)
        (Map.Sorted.Law.conversion.order &m2) &h1 &h2 &h3.
  ipso facto.
Qed.

(* [accumulate] respects [Coincident] where [g] sends [zeroV] to [zero]. *)
(* Map.Sorted.Annotated.Law.accumulation.congruence *)
Theorem congruence
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} {V : Type} (zeroV : V)
      {A : Type} {plus : A -> A -> A} {zero : A} {M : Monoid plus zero}
      {K' : Type} {compare' : K' -> K' -> Comparison} {lt' : K' -> K' -> Prop}
      {C' : Ordered compare' lt'}
      (h : K -> K') (g : K -> V -> A)
      (m1 : Map.Sorted compare V) (m2 : Map.Sorted compare V) (init : Map.Sorted compare' A),
      (forall (k : K), g k zeroV = zero) ->
      Coincident zeroV m1 m2 ->
      Coincident zero (accumulate plus zero h g m1 init) (accumulate plus zero h g m2 init).
Proof.
  intros K compare lt C V zeroV A plus zero M K' compare' lt' C' h g m1 m2 init z e.
  simpl Coincident in |- *.
  intro u.
  leibniz
    (accumulation.specification &h &g &m1 &init &u), (accumulation.specification &h &g &m2 &init &u)
    in |- *.
  lemma z'
    : forall (k : &K),
        (fun (p : Product &K &V) .
          Support.iverson &zero (&g (Product.first p) (Product.second p))
            (Ordered.equal_to &compare' (&h (Product.first p)) &u))
          (Product.introduction k &zeroV)
        = &zero.
  {
    intro k.
    lemma reduced
      : Support.iverson &zero (&g k &zeroV) (Ordered.equal_to &compare' (&h k) &u) = &zero.
    {
      leibniz (&z k) in |- *.
      match (Ordered.equal_to &compare' (&h k) &u) with | | end; quod idem est.
    }
    ipso &reduced.
  }
  leibniz
    (accumulation.coincidence &zeroV
      (fun (p : Product &K &V) .
        Support.iverson &zero (&g (Product.first p) (Product.second p))
          (Ordered.equal_to &compare' (&h (Product.first p)) &u))
      &m1 &m2 &z' &e)
    in |- *.
  quod idem est.
Qed.

End accumulation. (* Map.Sorted.Annotated.Law.accumulation *)

Module addition. (* Map.Sorted.Annotated.Law.addition *)

(* Map.Sorted.Annotated.Law.addition.specification *)
Theorem specification
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      {A : Type} {plus : A -> A -> A} {zero : A} {M : Monoid plus zero}
      (m1 : Map.Sorted compare A) (m2 : Map.Sorted compare A) (u : K),
      annotation zero u (add plus zero m1 m2) = plus (annotation zero u m1) (annotation zero u m2).
Proof.
  intros K compare lt C A plus zero M m1 m2 u.
  leibniz (annotation.expansion (plus := &plus) &u &m2) in |- *.
  let proof facto
    := accumulation.specification (plus := &plus)
        (fun (k : &K) . k) (fun (_ : &K) (a : &A) . a) &m2 &m1 &u.
  ipso facto.
Qed.

(* Map.Sorted.Annotated.Law.addition.congruence *)
Theorem congruence
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      {A : Type} {plus : A -> A -> A} {zero : A} {M : Monoid plus zero}
      (m1 : Map.Sorted compare A) (m1' : Map.Sorted compare A) (m2 : Map.Sorted compare A)
      (m2' : Map.Sorted compare A),
      Coincident zero m1 m1' -> Coincident zero m2 m2' ->
      Coincident zero (add plus zero m1 m2) (add plus zero m1' m2').
Proof.
  intros K compare lt C A plus zero M m1 m1' m2 m2' h1 h2.
  simpl Coincident in &h1, &h2 |- *.
  intro k.
  leibniz
    (addition.specification &m1 &m2 &k), (addition.specification &m1' &m2' &k), (&h1 &k), (&h2 &k)
    in |- *.
  quod idem est.
Qed.

(* A key of [m1] is among the keys of [add plus zero m1 m2]. *)
(* Map.Sorted.Annotated.Law.addition.left_inclusion *)
Local Lemma left_inclusion
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} {A : Type} (plus : A -> A -> A) (zero : A)
      (m1 : Map.Sorted compare A) (m2 : Map.Sorted compare A) (k : K),
      Map.Sorted.test.member k m1 = true ->
      (Map.Sorted.keys (add plus zero m1 m2) contains_member k)%list.
Proof.
  intros K compare lt C A plus zero m1 m2 k c.
  let proof facto
    := modus aequans (Map.Sorted.Law.keys.membership &k (add &plus &zero &m1 &m2)),
        (membership.addition &plus &zero &m1 &m2 &k (disjoin &c, _)).
  ipso facto.
Qed.

(* A key of [m2] is among the keys of [add plus zero m1 m2]. *)
(* Map.Sorted.Annotated.Law.addition.right_inclusion *)
Local Lemma right_inclusion
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} {A : Type} (plus : A -> A -> A) (zero : A)
      (m1 : Map.Sorted compare A) (m2 : Map.Sorted compare A) (k : K),
      Map.Sorted.test.member k m2 = true ->
      (Map.Sorted.keys (add plus zero m1 m2) contains_member k)%list.
Proof.
  intros K compare lt C A plus zero m1 m2 k c.
  let proof facto
    := modus aequans (Map.Sorted.Law.keys.membership &k (add &plus &zero &m1 &m2)),
        (membership.addition &plus &zero &m1 &m2 &k (disjoin _, &c)).
  ipso facto.
Qed.

End addition. (* Map.Sorted.Annotated.Law.addition *)

Module sum. (* Map.Sorted.Annotated.Law.sum *)

(* Map.Sorted.Annotated.Law.sum.expansion *)
Theorem expansion
  : forall {K : Type} {compare : K -> K -> Comparison} {A : Type} {plus : A -> A -> A} {zero : A}
      {M : Monoid plus zero} (m : Map.Sorted compare A),
      sum plus zero m = List.summation plus zero Product.second (Map.Sorted.convert.into.list m).
Proof.
  intros K compare A plus zero M m.
  match (Monoid.identity (List.summation &plus &zero Product.second (Map.Sorted.convert.into.list &m)))
    with | z _ end.
  let proof facto
    := Identity.transitivity
        (List.Law.summation.folding Product.second (Map.Sorted.convert.into.list &m) &zero) &z.
  ipso facto.
Qed.

(* The sum over any sorted list of keys that holds every key of [m]: a key
 * that [m] does not hold adds [zero].
 *)
(* Map.Sorted.Annotated.Law.sum.representation *)
Theorem representation
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      {A : Type} {plus : A -> A -> A} {zero : A} {M : Monoid plus zero}
      (m : Map.Sorted compare A) (L : List K),
      List.Sorted (Ordered.less_than compare) L ->
      (forall (k : K), Map.Sorted.test.member k m = true -> (L contains_member k)%list) ->
      sum plus zero m = List.summation plus zero (fun (k : K) . annotation zero k m) L.
Proof.
  intros K compare lt C A plus zero M m L sL hL.
  lemma origin
    : forall (k : &K) (b : &A),
        (List.map (fun (j : &K) . Product.introduction j (annotation &zero j &m)) &L
          contains_member Product.introduction k b)%list ->
        b = annotation &zero k &m.
  {
    intros k b cb.
    modus aequans
      (List.Law.mapping.membership.specification
        (fun (j : &K) . Product.introduction j (annotation &zero j &m))
        (Product.introduction k b) &L), &cb |- d.
    match &d with | introduction j h end.
    match &h with | _ e end.
    match (Product.Law.introduction.injectivity &e) with | kj bj end.
    leibniz &bj, <- &kj in |- *.
    quod idem est.
  }
  lemma h1
    : forall (k : &K) (a : &A) (b : &A),
        (Map.Sorted.convert.into.list &m contains_member Product.introduction k a)%list ->
        (List.map (fun (j : &K) . Product.introduction j (annotation &zero j &m)) &L
          contains_member Product.introduction k b)%list ->
        a = b.
  {
    intros k a b ca cb.
    leibniz (&origin k b &cb) in |- *.
    ipso (symm (accumulation.retrieval &zero &m k a &ca)).
  }
  lemma h2
    : forall (k : &K) (a : &A),
        (Map.Sorted.convert.into.list &m contains_member Product.introduction k a)%list ->
        (forall (w : &A),
          ~ (List.map (fun (j : &K) . Product.introduction j (annotation &zero j &m)) &L
              contains_member Product.introduction k w)%list) ->
        a = &zero.
  {
    intros k a ca n.
    lemma present : Map.Sorted.test.member k &m = true.
    {
      simpl Map.Sorted.test.member in |- *.
      leibniz (modus aequans (Map.Sorted.Law.conversion.retrieval k a &m), &ca) in |- *.
      quod idem est.
    }
    let proof mapped
      := List.Law.mapping.preservation.membership
          (fun (j : &K) . Product.introduction j (annotation &zero j &m)) k &L (&hL k &present).
    ex (&n (annotation &zero k &m) &mapped) quodlibet.
  }
  lemma h3
    : forall (k : &K) (b : &A),
        (List.map (fun (j : &K) . Product.introduction j (annotation &zero j &m)) &L
          contains_member Product.introduction k b)%list ->
        (forall (w : &A),
          ~ (Map.Sorted.convert.into.list &m contains_member Product.introduction k w)%list) ->
        b = &zero.
  {
    intros k b cb n.
    leibniz (&origin k b &cb) in |- *.
    ipso (accumulation.vacancy &zero &m k &n).
  }
  let proof facto
    := Identity.transitivity
        (sum.expansion &m)
        (Identity.transitivity
          (accumulation.merging &zero Product.second (Map.Sorted.convert.into.list &m)
            (List.map (fun (j : &K) . Product.introduction j (annotation &zero j &m)) &L)
            (fun (k : &K) . Identity.reflexivity &zero) (Map.Sorted.Law.conversion.order &m)
            (accumulation.pairing (fun (j : &K) . annotation &zero j &m) &L &sL) &h1 &h2 &h3)
          (List.Law.summation.mapping &plus &zero Product.second
            (fun (j : &K) . Product.introduction j (annotation &zero j &m)) &L)).
  ipso facto.
Qed.

(* Map.Sorted.Annotated.Law.sum.emptiness *)
Theorem emptiness
  : forall {K : Type} (compare : K -> K -> Comparison) {A : Type} (plus : A -> A -> A) (zero : A),
      sum plus zero (Map.Sorted.empty compare) = zero.
Proof.
  intros K compare A plus zero.
  quod idem est.
Qed.

(* Map.Sorted.Annotated.Law.sum.values *)
Theorem values
  : forall {K : Type} {compare : K -> K -> Comparison} {A : Type} {plus : A -> A -> A} {zero : A}
      {M : Monoid plus zero} (m : Map.Sorted compare A),
      sum plus zero m = List.summation plus zero (fun (a : A) . a) (Map.Sorted.values m).
Proof.
  intros K compare A plus zero M m.
  let proof facto
    := Identity.transitivity
        (sum.expansion &m)
        (Identity.symmetry
          (List.Law.summation.mapping &plus &zero (fun (a : &A) . a) Product.second
            (Map.Sorted.convert.into.list &m))).
  ipso facto.
Qed.

(* Map.Sorted.Annotated.Law.sum.scaling *)
Theorem scaling
  : forall {K : Type} {compare : K -> K -> Comparison} {A : Type} {plus : A -> A -> A} {zero : A}
      {M : Monoid plus zero} (times : A -> A -> A) (f : K -> A) (m : Map.Sorted compare A),
      sum plus zero (scale times f m)
      = List.summation plus zero (fun (p : Product K A) . times (f (Product.first p)) (Product.second p))
          (Map.Sorted.convert.into.list m).
Proof.
  intros K compare A plus zero M times f m.
  leibniz (sum.expansion (scale &times &f &m)) in |- *.
  leibniz (scaling.conversion &times &f &m) in |- *.
  let proof facto
    := List.Law.summation.mapping &plus &zero Product.second
        (tree.revalue (fun (k : &K) (a : &A) . &times (&f k) a)) (Map.Sorted.convert.into.list &m).
  ipso facto.
Qed.

(* The two lists of pairs differ only by pairs that hold [zero]. *)
(* Map.Sorted.Annotated.Law.sum.congruence *)
Theorem congruence
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      {A : Type} {plus : A -> A -> A} {zero : A} {M : Monoid plus zero}
      (m1 : Map.Sorted compare A) (m2 : Map.Sorted compare A),
      Coincident zero m1 m2 -> sum plus zero m1 = sum plus zero m2.
Proof.
  intros K compare lt C A plus zero M m1 m2 h.
  leibniz (sum.expansion &m1), (sum.expansion &m2) in |- *.
  let proof facto
    := accumulation.coincidence &zero Product.second &m1 &m2
        (fun (k : &K) . Identity.reflexivity &zero) &h.
  ipso facto.
Qed.

(* Map.Sorted.Annotated.Law.sum.additivity *)
Theorem additivity
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      {A : Type} {plus : A -> A -> A} {zero : A} {M : Monoid.Abelian plus zero}
      (m1 : Map.Sorted compare A) (m2 : Map.Sorted compare A),
      sum plus zero (add plus zero m1 m2) = plus (sum plus zero m1) (sum plus zero m2).
Proof.
  intros K compare lt C A plus zero M m1 m2.
  let proof sL := Map.Sorted.Law.keys.order (add &plus &zero &m1 &m2).
  let proof in1 := addition.left_inclusion &plus &zero &m1 &m2.
  let proof in2 := addition.right_inclusion &plus &zero &m1 &m2.
  lemma in3
    : forall (k : &K), Map.Sorted.test.member k (add &plus &zero &m1 &m2) = true ->
        (Map.Sorted.keys (add &plus &zero &m1 &m2) contains_member k)%list.
  {
    intros k c.
    let proof facto
      := modus aequans (Map.Sorted.Law.keys.membership k (add &plus &zero &m1 &m2)), &c.
    ipso facto.
  }
  lemma pointwise
    : forall (k : &K), (Map.Sorted.keys (add &plus &zero &m1 &m2) contains_member k)%list ->
        annotation &zero k (add &plus &zero &m1 &m2)
        = &plus (annotation &zero k &m1) (annotation &zero k &m2).
  {
    intros k _.
    ipso (addition.specification &m1 &m2 k).
  }
  leibniz
    (sum.representation &m1 (Map.Sorted.keys (add &plus &zero &m1 &m2)) &sL &in1),
    (sum.representation &m2 (Map.Sorted.keys (add &plus &zero &m1 &m2)) &sL &in2)
    in |- *.
  let proof facto
    := Identity.transitivity
        (sum.representation (add &plus &zero &m1 &m2) (Map.Sorted.keys (add &plus &zero &m1 &m2))
          &sL &in3)
        (Identity.transitivity
          (List.Law.summation.extensionality &plus &zero
            (fun (k : &K) . annotation &zero k (add &plus &zero &m1 &m2))
            (fun (k : &K) . &plus (annotation &zero k &m1) (annotation &zero k &m2))
            (Map.Sorted.keys (add &plus &zero &m1 &m2)) &pointwise)
          (List.Law.summation.additivity (fun (k : &K) . annotation &zero k &m1)
            (fun (k : &K) . annotation &zero k &m2) (Map.Sorted.keys (add &plus &zero &m1 &m2)))).
  ipso facto.
Qed.

(* Map.Sorted.Annotated.Law.sum.homogeneity *)
Theorem homogeneity
  : forall {K : Type} {compare : K -> K -> Comparison} {A : Type} {plus : A -> A -> A} {zero : A}
      {times : A -> A -> A} {one : A} {S : Semi.Ring plus zero times one} (a : A)
      (m : Map.Sorted compare A),
      sum plus zero (scale times (fun (_ : K) . a) m) = times a (sum plus zero m).
Proof.
  intros K compare A plus zero times one S a m.
  leibniz (sum.expansion (plus := &plus) &m) in |- *.
  let proof facto
    := Identity.transitivity
        (sum.scaling (plus := &plus) &times (fun (_ : &K) . &a) &m)
        (List.Law.summation.homogeneity.left &a Product.second (Map.Sorted.convert.into.list &m)).
  ipso facto.
Qed.

(* Map.Sorted.Annotated.Law.sum.splitting *)
Theorem splitting
  : forall {K : Type} {compare : K -> K -> Comparison} {A : Type} {plus : A -> A -> A} {zero : A}
      {times : A -> A -> A} {one : A} {S : Semi.Ring plus zero times one} (p : K -> Bool)
      (m : Map.Sorted compare A),
      sum plus zero m
      = plus (sum plus zero (scale times (fun (k : K) . Support.iverson zero one (p k)) m))
          (sum plus zero
            (scale times (fun (k : K) . Support.iverson zero one (Bool.negate (p k))) m)).
Proof.
  intros K compare A plus zero times one S p m.
  lemma point
    : forall (q : Product &K &A),
        (Map.Sorted.convert.into.list &m contains_member q)%list ->
        Product.second q
        = &plus (&times (Support.iverson &zero &one (&p (Product.first q))) (Product.second q))
            (&times (Support.iverson &zero &one (Bool.negate (&p (Product.first q))))
              (Product.second q)).
  {
    intros q _.
    match (&p (Product.first q)) with | | end.
    - simpl Support.iverson, Bool.negate in |- *.
      match (Monoid.identity (op := &times) (Product.second q)) with | o _ end.
      match (Semi.Ring.annihilation (Product.second q)) with | z _ end.
      leibniz &o, &z in |- *.
      match (Monoid.identity (op := &plus) (Product.second q)) with | _ r end.
      ipso &r.
    - simpl Support.iverson, Bool.negate in |- *.
      match (Monoid.identity (op := &times) (Product.second q)) with | o _ end.
      match (Semi.Ring.annihilation (Product.second q)) with | z _ end.
      leibniz &o, &z in |- *.
      match (Monoid.identity (op := &plus) (Product.second q)) with | l0 _ end.
      ipso &l0.
  }
  leibniz
    (sum.scaling (plus := &plus) &times (fun (k : &K) . Support.iverson &zero &one (&p k)) &m),
    (sum.scaling (plus := &plus) &times
      (fun (k : &K) . Support.iverson &zero &one (Bool.negate (&p k))) &m)
    in |- *.
  let proof facto
    := Identity.transitivity
        (sum.expansion (plus := &plus) &m)
        (Identity.transitivity
          (List.Law.summation.extensionality &plus &zero Product.second
            (fun (q : Product &K &A) .
              &plus (&times (Support.iverson &zero &one (&p (Product.first q))) (Product.second q))
                (&times (Support.iverson &zero &one (Bool.negate (&p (Product.first q))))
                  (Product.second q)))
            (Map.Sorted.convert.into.list &m) &point)
          (List.Law.summation.additivity
            (fun (q : Product &K &A) .
              &times (Support.iverson &zero &one (&p (Product.first q))) (Product.second q))
            (fun (q : Product &K &A) .
              &times (Support.iverson &zero &one (Bool.negate (&p (Product.first q))))
                (Product.second q))
            (Map.Sorted.convert.into.list &m))).
  ipso facto.
Qed.

(* One insertion of the kind [accumulate] makes adds [w], weighted by [f u],
 * to the weighted sum.
 *)
(* Map.Sorted.Annotated.Law.sum.insertion *)
Theorem insertion
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      {A : Type} {plus : A -> A -> A} {zero : A} {times : A -> A -> A} {one : A}
      {S : Semi.Ring plus zero times one} (f : K -> A) (u : K) (w : A) (acc : Map.Sorted compare A),
      sum plus zero (scale times f (Map.Sorted.insert u (plus (annotation zero u acc) w) acc))
      = plus (sum plus zero (scale times f acc)) (times (f u) w).
Proof.
  intros K compare lt C A plus zero times one S f u w acc.
  let proof sL
    := Map.Sorted.Law.keys.order (Map.Sorted.insert &u (&plus (annotation &zero &u &acc) &w) &acc).
  lemma inN
    : forall (k : &K),
        Map.Sorted.test.member k
          (scale &times &f (Map.Sorted.insert &u (&plus (annotation &zero &u &acc) &w) &acc))
        = true ->
        (Map.Sorted.keys (Map.Sorted.insert &u (&plus (annotation &zero &u &acc) &w) &acc)
          contains_member k)%list.
  {
    intros k c.
    leibniz
      (membership.scaling &times &f k
        (Map.Sorted.insert &u (&plus (annotation &zero &u &acc) &w) &acc))
      in &c.
    let proof facto
      := modus aequans
          (Map.Sorted.Law.keys.membership k
            (Map.Sorted.insert &u (&plus (annotation &zero &u &acc) &w) &acc)),
          &c.
    ipso facto.
  }
  lemma inacc
    : forall (k : &K), Map.Sorted.test.member k (scale &times &f &acc) = true ->
        (Map.Sorted.keys (Map.Sorted.insert &u (&plus (annotation &zero &u &acc) &w) &acc)
          contains_member k)%list.
  {
    intros k c.
    leibniz (membership.scaling &times &f k &acc) in &c.
    let proof facto
      := modus aequans
          (Map.Sorted.Law.keys.membership k
            (Map.Sorted.insert &u (&plus (annotation &zero &u &acc) &w) &acc)),
          (membership.insertion k &u (&plus (annotation &zero &u &acc) &w) &acc (disjoin _, &c)).
    ipso facto.
  }
  lemma inu
    : (Map.Sorted.keys (Map.Sorted.insert &u (&plus (annotation &zero &u &acc) &w) &acc)
        contains_member &u)%list.
  {
    let proof facto
      := modus aequans
          (Map.Sorted.Law.keys.membership &u
            (Map.Sorted.insert &u (&plus (annotation &zero &u &acc) &w) &acc)),
          (membership.insertion &u &u (&plus (annotation &zero &u &acc) &w) &acc
            (disjoin (Identity.reflexivity &u), _)).
    ipso facto.
  }
  lemma point
    : forall (k : &K),
        (Map.Sorted.keys (Map.Sorted.insert &u (&plus (annotation &zero &u &acc) &w) &acc)
          contains_member k)%list ->
        annotation &zero k
          (scale &times &f (Map.Sorted.insert &u (&plus (annotation &zero &u &acc) &w) &acc))
        = &plus (annotation &zero k (scale &times &f &acc))
            (Support.iverson &zero (&times (&f k) &w) (Ordered.equal_to &compare &u k)).
  {
    intros k _.
    leibniz
      (scaling.specification (plus := &plus) &f k
        (Map.Sorted.insert &u (&plus (annotation &zero &u &acc) &w) &acc)),
      (scaling.specification (plus := &plus) &f k &acc)
      in |- *.
    leibniz (annotation.insertion &zero &u (&plus (annotation &zero &u &acc) &w) k &acc) in |- *.
    match (Ordered.equal_to &compare &u k) with | | end |- c.
    - let proof e := modus aequans (Ordered.Law.comparison.equality.reflection &u k), &c.
      simpl Support.iverson in |- *.
      leibniz &e in |- *.
      match (Semi.Ring.distributivity (&f k) (annotation &zero k &acc) &w) with | d _ end.
      ipso &d.
    - simpl Support.iverson in |- *.
      match (Monoid.identity (op := &plus) (&times (&f k) (annotation &zero k &acc))) with
        | _ r end.
      ipso &r.
  }
  lemma ht : forall (k : &K), Ordered.equal_to &compare &u k = true <-> k = &u.
  {
    intro k.
    let proof r := Ordered.Law.comparison.equality.reflection &u k.
    divide et impera.
    - intro d.
      ipso (modus aequans &r, &d).
    - intro e.
      ipso (modus aequans &r, &e).
  }
  lemma sel
    : List.summation &plus &zero
        (fun (k : &K) . Support.iverson &zero (&times (&f k) &w) (Ordered.equal_to &compare &u k))
        (Map.Sorted.keys (Map.Sorted.insert &u (&plus (annotation &zero &u &acc) &w) &acc))
      = &times (&f &u) &w.
  {
    let proof facto
      := List.Law.summation.selection (plus := &plus) (fun (j : &K) . j) &u
          (fun (k : &K) . Ordered.equal_to &compare &u k) (fun (k : &K) . &times (&f k) &w)
          (Map.Sorted.keys (Map.Sorted.insert &u (&plus (annotation &zero &u &acc) &w) &acc))
          &u &ht &sL &inu (Identity.reflexivity &u).
    ipso facto.
  }
  leibniz
    (sum.representation (scale &times &f &acc)
      (Map.Sorted.keys (Map.Sorted.insert &u (&plus (annotation &zero &u &acc) &w) &acc))
      &sL &inacc)
    in |- *.
  leibniz <- &sel in |- *.
  let proof facto
    := Identity.transitivity
        (sum.representation
          (scale &times &f (Map.Sorted.insert &u (&plus (annotation &zero &u &acc) &w) &acc))
          (Map.Sorted.keys (Map.Sorted.insert &u (&plus (annotation &zero &u &acc) &w) &acc))
          &sL &inN)
        (Identity.transitivity
          (List.Law.summation.extensionality &plus &zero
            (fun (k : &K) .
              annotation &zero k
                (scale &times &f (Map.Sorted.insert &u (&plus (annotation &zero &u &acc) &w) &acc)))
            (fun (k : &K) .
              &plus (annotation &zero k (scale &times &f &acc))
                (Support.iverson &zero (&times (&f k) &w) (Ordered.equal_to &compare &u k)))
            (Map.Sorted.keys (Map.Sorted.insert &u (&plus (annotation &zero &u &acc) &w) &acc))
            &point)
          (List.Law.summation.additivity
            (fun (k : &K) . annotation &zero k (scale &times &f &acc))
            (fun (k : &K) .
              Support.iverson &zero (&times (&f k) &w) (Ordered.equal_to &compare &u k))
            (Map.Sorted.keys (Map.Sorted.insert &u (&plus (annotation &zero &u &acc) &w) &acc)))).
  ipso facto.
Qed.

(* The weighted sum after [accumulate]: each pair adds its [g k v], weighted
 * by [f] at the key it went to.
 *)
(* Map.Sorted.Annotated.Law.sum.weighting *)
Theorem weighting
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {A : Type}
      {K' : Type} {compare' : K' -> K' -> Comparison} {lt' : K' -> K' -> Prop}
      {C' : Ordered compare' lt'} {plus : A -> A -> A} {zero : A} {times : A -> A -> A} {one : A}
      {S : Semi.Ring plus zero times one} (f : K' -> A) (h : K -> K') (g : K -> V -> A)
      (m : Map.Sorted compare V) (init : Map.Sorted compare' A),
      sum plus zero (scale times f (accumulate plus zero h g m init))
      = plus (sum plus zero (scale times f init))
          (List.summation plus zero
            (fun (p : Product K V) .
              times (f (h (Product.first p))) (g (Product.first p) (Product.second p)))
            (Map.Sorted.convert.into.list m)).
Proof.
  intros K compare V A K' compare' lt' C' plus zero times one S f h g m init.
  lemma general
    : forall (l : List (Product &K &V)) (acc : Map.Sorted &compare' &A),
        sum &plus &zero
          (scale &times &f
            (List.fold.left
              (fun (acc0 : Map.Sorted &compare' &A) (p : Product &K &V) .
                Map.Sorted.insert (&h (Product.first p))
                  (&plus (annotation &zero (&h (Product.first p)) acc0)
                    (&g (Product.first p) (Product.second p)))
                  acc0)
              acc l))
        = &plus (sum &plus &zero (scale &times &f acc))
            (List.summation &plus &zero
              (fun (p : Product &K &V) .
                &times (&f (&h (Product.first p))) (&g (Product.first p) (Product.second p)))
              l).
  {
    intro l.
    match &l with | | p l' by IH end per List.induction.
    - intro acc.
      match (Monoid.identity (op := &plus) (sum &plus &zero (scale &times &f acc))) with
        | _ r end.
      ipso &r.
    - intro acc.
      let proof i
        := &IH
            (Map.Sorted.insert (&h (Product.first &p))
              (&plus (annotation &zero (&h (Product.first &p)) acc)
                (&g (Product.first &p) (Product.second &p)))
              acc).
      leibniz
        (sum.insertion (plus := &plus) &f (&h (Product.first &p))
          (&g (Product.first &p) (Product.second &p)) acc)
        in &i.
      let proof facto := Identity.transitivity &i (Semi.Group.associativity (op := &plus) _ _ _).
      ipso facto.
  }
  ipso (&general (Map.Sorted.convert.into.list &m) &init).
Qed.

(* Scaling every annotation by [one] leaves the sum unchanged. *)
(* Map.Sorted.Annotated.Law.sum.neutrality *)
Local Lemma neutrality
  : forall {K : Type} {compare : K -> K -> Comparison} {A : Type} {plus : A -> A -> A} {zero : A}
      {times : A -> A -> A} {one : A} {S : Semi.Ring plus zero times one}
      (m : Map.Sorted compare A),
      sum plus zero (scale times (fun (_ : K) . one) m) = sum plus zero m.
Proof.
  intros K compare A plus zero times one S m.
  leibniz (sum.homogeneity &one &m) in |- *.
  match (Monoid.identity (op := &times) (sum &plus &zero &m)) with | o _ end.
  ipso &o.
Qed.

(* Map.Sorted.Annotated.Law.sum.invariance *)
Theorem invariance
  : forall {K : Type} {compare : K -> K -> Comparison} {A : Type}
      {K' : Type} {compare' : K' -> K' -> Comparison} {lt' : K' -> K' -> Prop}
      {C' : Ordered compare' lt'} {plus : A -> A -> A} {zero : A} {times : A -> A -> A} {one : A}
      {S : Semi.Ring plus zero times one} (h : K -> K') (m : Map.Sorted compare A),
      sum plus zero (push.forward plus zero compare' h m) = sum plus zero m.
Proof.
  intros K compare A K' compare' lt' C' plus zero times one S h m.
  leibniz
    <- (sum.neutrality (push.forward &plus &zero &compare' &h &m)),
    <- (sum.neutrality &m)
    in |- *.
  simpl push.forward in |- *.
  leibniz
    (sum.weighting (plus := &plus) (fun (_ : &K') . &one) &h (fun (_ : &K) (a : &A) . a) &m
      (Map.Sorted.empty &compare'))
    in |- *.
  match
    (Monoid.identity (op := &plus)
      (List.summation &plus &zero
        (fun (p : Product &K &A) . &times &one (Product.second p))
        (Map.Sorted.convert.into.list &m)))
    with | z _ end.
  let proof facto
    := Identity.transitivity &z
        (Identity.symmetry (sum.scaling (plus := &plus) &times (fun (_ : &K) . &one) &m)).
  ipso facto.
Qed.

(* Map.Sorted.Annotated.Law.sum.multiplicativity *)
Theorem multiplicativity
  : forall {K1 : Type} {compare1 : K1 -> K1 -> Comparison} {K2 : Type}
      {compare2 : K2 -> K2 -> Comparison} {A : Type}
      {K' : Type} {compare' : K' -> K' -> Comparison} {lt' : K' -> K' -> Prop}
      {C' : Ordered compare' lt'} {plus : A -> A -> A} {zero : A} {times : A -> A -> A} {one : A}
      {S : Semi.Ring plus zero times one} (h : K1 -> K2 -> K') (m1 : Map.Sorted compare1 A)
      (m2 : Map.Sorted compare2 A),
      sum plus zero (convolve plus zero times compare' h m1 m2)
      = times (sum plus zero m1) (sum plus zero m2).
Proof.
  intros K1 compare1 K2 compare2 A K' compare' lt' C' plus zero times one S h m1 m2.
  lemma inner
    : forall (a : &A),
        List.summation &plus &zero
          (fun (p : Product &K2 &A) . &times &one (&times a (Product.second p)))
          (Map.Sorted.convert.into.list &m2)
        = &times a (sum &plus &zero &m2).
  {
    intro a.
    lemma unit
      : forall (p : Product &K2 &A), (Map.Sorted.convert.into.list &m2 contains_member p)%list ->
          &times &one (&times a (Product.second p))
          = (fun (q : Product &K2 &A) . &times a (Product.second q)) p.
    {
      intros p _.
      match (Monoid.identity (op := &times) (&times a (Product.second p))) with | o _ end.
      ipso &o.
    }
    leibniz (sum.expansion (plus := &plus) &m2) in |- *.
    let proof facto
      := Identity.transitivity
          (List.Law.summation.extensionality &plus &zero
            (fun (p : Product &K2 &A) . &times &one (&times a (Product.second p)))
            (fun (q : Product &K2 &A) . &times a (Product.second q))
            (Map.Sorted.convert.into.list &m2) &unit)
          (List.Law.summation.homogeneity.left a Product.second (Map.Sorted.convert.into.list &m2)).
    ipso facto.
  }
  lemma step
    : forall (k1 : &K1) (a : &A) (acc : Map.Sorted &compare' &A),
        sum &plus &zero
          (accumulate &plus &zero (&h k1) (fun (_ : &K2) (b : &A) . &times a b) &m2 acc)
        = &plus (sum &plus &zero acc) (&times a (sum &plus &zero &m2)).
  {
    intros k1 a acc.
    leibniz
      <- (sum.neutrality
          (accumulate &plus &zero (&h k1) (fun (_ : &K2) (b : &A) . &times a b) &m2 acc)),
      <- (sum.neutrality acc)
      in |- *.
    leibniz
      (sum.weighting (plus := &plus) (fun (_ : &K') . &one) (&h k1)
        (fun (_ : &K2) (b : &A) . &times a b) &m2 acc)
      in |- *.
    let proof facto
      := congru (&plus (sum &plus &zero (scale &times (fun (_ : &K') . &one) acc))), (&inner a).
    ipso facto.
  }
  lemma general
    : forall (l : List (Product &K1 &A)) (acc : Map.Sorted &compare' &A),
        sum &plus &zero
          (List.fold.left
            (fun (acc0 : Map.Sorted &compare' &A) (p : Product &K1 &A) .
              accumulate &plus &zero (&h (Product.first p))
                (fun (_ : &K2) (b : &A) . &times (Product.second p) b) &m2 acc0)
            acc l)
        = &plus (sum &plus &zero acc)
            (List.summation &plus &zero
              (fun (p : Product &K1 &A) . &times (Product.second p) (sum &plus &zero &m2)) l).
  {
    intro l.
    match &l with | | p l' by IH end per List.induction.
    - intro acc.
      match (Monoid.identity (op := &plus) (sum &plus &zero acc)) with | _ r end.
      ipso &r.
    - intro acc.
      let proof i
        := &IH
            (accumulate &plus &zero (&h (Product.first &p))
              (fun (_ : &K2) (b : &A) . &times (Product.second &p) b) &m2 acc).
      leibniz (&step (Product.first &p) (Product.second &p) acc) in &i.
      let proof facto := Identity.transitivity &i (Semi.Group.associativity (op := &plus) _ _ _).
      ipso facto.
  }
  lemma whole
    : sum &plus &zero (convolve &plus &zero &times &compare' &h &m1 &m2)
      = &plus &zero
          (List.summation &plus &zero
            (fun (p : Product &K1 &A) . &times (Product.second p) (sum &plus &zero &m2))
            (Map.Sorted.convert.into.list &m1)).
  {
    let proof facto := &general (Map.Sorted.convert.into.list &m1) (Map.Sorted.empty &compare').
    ipso facto.
  }
  leibniz &whole in |- *.
  match
    (Monoid.identity (op := &plus)
      (List.summation &plus &zero
        (fun (p : Product &K1 &A) . &times (Product.second p) (sum &plus &zero &m2))
        (Map.Sorted.convert.into.list &m1)))
    with | z _ end.
  leibniz &z in |- *.
  leibniz
    (List.Law.summation.homogeneity.right (sum &plus &zero &m2) Product.second
      (Map.Sorted.convert.into.list &m1))
    in |- *.
  leibniz <- (sum.expansion (plus := &plus) &m1) in |- *.
  quod idem est.
Qed.

Module weighting. (* Map.Sorted.Annotated.Law.sum.weighting *)

(* The weighted sum after [convolve]: every two pairs add the product of
 * their annotations, weighted by [f] at the key they went to.
 *)
(* Map.Sorted.Annotated.Law.sum.weighting.convolution *)
Theorem convolution
  : forall {K1 : Type} {compare1 : K1 -> K1 -> Comparison} {K2 : Type}
      {compare2 : K2 -> K2 -> Comparison} {A : Type}
      {K' : Type} {compare' : K' -> K' -> Comparison} {lt' : K' -> K' -> Prop}
      {C' : Ordered compare' lt'} {plus : A -> A -> A} {zero : A} {times : A -> A -> A} {one : A}
      {S : Semi.Ring plus zero times one} (f : K' -> A) (h : K1 -> K2 -> K')
      (m1 : Map.Sorted compare1 A) (m2 : Map.Sorted compare2 A),
      sum plus zero (scale times f (convolve plus zero times compare' h m1 m2))
      = List.summation plus zero
          (fun (p1 : Product K1 A) .
            List.summation plus zero
              (fun (p2 : Product K2 A) .
                times (f (h (Product.first p1) (Product.first p2)))
                  (times (Product.second p1) (Product.second p2)))
              (Map.Sorted.convert.into.list m2))
          (Map.Sorted.convert.into.list m1).
Proof.
  intros K1 compare1 K2 compare2 A K' compare' lt' C' plus zero times one S f h m1 m2.
  lemma general
    : forall (l : List (Product &K1 &A)) (acc : Map.Sorted &compare' &A),
        sum &plus &zero
          (scale &times &f
            (List.fold.left
              (fun (acc0 : Map.Sorted &compare' &A) (p : Product &K1 &A) .
                accumulate &plus &zero (&h (Product.first p))
                  (fun (_ : &K2) (b : &A) . &times (Product.second p) b) &m2 acc0)
              acc l))
        = &plus (sum &plus &zero (scale &times &f acc))
            (List.summation &plus &zero
              (fun (p1 : Product &K1 &A) .
                List.summation &plus &zero
                  (fun (p2 : Product &K2 &A) .
                    &times (&f (&h (Product.first p1) (Product.first p2)))
                      (&times (Product.second p1) (Product.second p2)))
                  (Map.Sorted.convert.into.list &m2))
              l).
  {
    intro l.
    match &l with | | p l' by IH end per List.induction.
    - intro acc.
      match (Monoid.identity (op := &plus) (sum &plus &zero (scale &times &f &acc))) with | _ r end.
      ipso &r.
    - intro acc.
      let proof i
        := &IH
            (accumulate &plus &zero (&h (Product.first &p))
              (fun (_ : &K2) (b : &A) . &times (Product.second &p) b) &m2 &acc).
      leibniz
        (sum.weighting (plus := &plus) &f (&h (Product.first &p))
          (fun (_ : &K2) (b : &A) . &times (Product.second &p) b) &m2 &acc)
        in &i.
      let proof facto := Identity.transitivity &i (Semi.Group.associativity (op := &plus) _ _ _).
      ipso facto.
  }
  lemma whole
    : sum &plus &zero (scale &times &f (convolve &plus &zero &times &compare' &h &m1 &m2))
      = &plus &zero
          (List.summation &plus &zero
            (fun (p1 : Product &K1 &A) .
              List.summation &plus &zero
                (fun (p2 : Product &K2 &A) .
                  &times (&f (&h (Product.first p1) (Product.first p2)))
                    (&times (Product.second p1) (Product.second p2)))
                (Map.Sorted.convert.into.list &m2))
            (Map.Sorted.convert.into.list &m1)).
  {
    let proof facto := &general (Map.Sorted.convert.into.list &m1) (Map.Sorted.empty &compare').
    ipso facto.
  }
  leibniz &whole in |- *.
  match
    (Monoid.identity (op := &plus)
      (List.summation &plus &zero
        (fun (p1 : Product &K1 &A) .
          List.summation &plus &zero
            (fun (p2 : Product &K2 &A) .
              &times (&f (&h (Product.first p1) (Product.first p2)))
                (&times (Product.second p1) (Product.second p2)))
            (Map.Sorted.convert.into.list &m2))
        (Map.Sorted.convert.into.list &m1)))
    with | z _ end.
  ipso &z.
Qed.

End weighting. (* Map.Sorted.Annotated.Law.sum.weighting *)

(* A relation that [plus] keeps holds between two sums when it holds between
 * the annotations at every key.
 *)
(* Map.Sorted.Annotated.Law.sum.monotonicity *)
Theorem monotonicity
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      {A : Type} {plus : A -> A -> A} {zero : A} {M : Monoid plus zero} (R : A -> A -> Prop)
      (m1 : Map.Sorted compare A) (m2 : Map.Sorted compare A),
      R zero zero ->
      (forall (a : A) (b : A) (c : A) (d : A), R a c -> R b d -> R (plus a b) (plus c d)) ->
      (forall (k : K), R (annotation zero k m1) (annotation zero k m2)) ->
      R (sum plus zero m1) (sum plus zero m2).
Proof.
  intros K compare lt C A plus zero M R m1 m2 base step h.
  let proof sL := Map.Sorted.Law.keys.order (add &plus &zero &m1 &m2).
  let proof in1 := addition.left_inclusion &plus &zero &m1 &m2.
  let proof in2 := addition.right_inclusion &plus &zero &m1 &m2.
  lemma pointwise
    : forall (L : List &K),
        &R (List.summation &plus &zero (fun (k : &K) . annotation &zero k &m1) L)
          (List.summation &plus &zero (fun (k : &K) . annotation &zero k &m2) L).
  {
    intro L.
    match &L with | | k L' by IH end per List.induction.
    - simpl List.summation in |- *.
      ipso &base.
    - simpl List.summation in |- *.
      let proof facto := &step (annotation &zero &k &m1)
        (List.summation &plus &zero (fun (j : &K) . annotation &zero j &m1) &L')
        (annotation &zero &k &m2)
        (List.summation &plus &zero (fun (j : &K) . annotation &zero j &m2) &L')
        (&h &k) &IH.
      ipso facto.
  }
  leibniz
    (sum.representation &m1 (Map.Sorted.keys (add &plus &zero &m1 &m2)) &sL &in1),
    (sum.representation &m2 (Map.Sorted.keys (add &plus &zero &m1 &m2)) &sL &in2)
    in |- *.
  ipso (&pointwise (Map.Sorted.keys (add &plus &zero &m1 &m2))).
Qed.

(* Under a reflexive relation that [plus] keeps and that puts [zero] below
 * every value, each annotation is below the sum.
 *)
(* Map.Sorted.Annotated.Law.sum.bound *)
Theorem bound
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      {A : Type} {plus : A -> A -> A} {zero : A} {M : Monoid plus zero} (R : A -> A -> Prop)
      (m : Map.Sorted compare A) (k : K),
      (forall (a : A), R a a) ->
      (forall (a : A), R zero a) ->
      (forall (a : A) (b : A) (c : A) (d : A), R a c -> R b d -> R (plus a b) (plus c d)) ->
      R (annotation zero k m) (sum plus zero m).
Proof.
  intros K compare lt C A plus zero M R m k reflexive bottom step.
  lemma bounded
    : forall (L : List &K), (L contains_member &k)%list ->
        &R (annotation &zero &k &m)
          (List.summation &plus &zero (fun (j : &K) . annotation &zero j &m) L).
  {
    intro L.
    match &L with | | j L' by IH end per List.induction.
    - intro c.
      ex &c quodlibet.
    - intro c.
      simpl Container.Contains, List.List_container, List.Contains in &c.
      simpl List.summation in |- *.
      match &c with | e | c' end.
      + leibniz <- &e in |- *.
        let proof s := &step (annotation &zero &k &m) &zero (annotation &zero &k &m)
                         (List.summation &plus &zero (fun (i : &K) . annotation &zero i &m) &L')
                         (&reflexive (annotation &zero &k &m))
                         (&bottom
                           (List.summation &plus &zero (fun (i : &K) . annotation &zero i &m) &L')).
        match (Monoid.identity (annotation &zero &k &m)) with | _ r end.
        leibniz &r in &s.
        ipso &s.
      + let proof s := &step &zero (annotation &zero &k &m) (annotation &zero &j &m)
                         (List.summation &plus &zero (fun (i : &K) . annotation &zero i &m) &L')
                         (&bottom (annotation &zero &j &m)) (&IH &c').
        match (Monoid.identity (annotation &zero &k &m)) with | l _ end.
        leibniz &l in &s.
        ipso &s.
  }
  lemma listed
    : forall (j : &K), Map.Sorted.test.member j &m = true ->
        (Map.Sorted.keys &m contains_member j)%list.
  {
    intros j c.
    ipso (modus aequans (Map.Sorted.Law.keys.membership j &m), &c).
  }
  leibniz (sum.representation &m (Map.Sorted.keys &m) (Map.Sorted.Law.keys.order &m) &listed) in |- *.
  match (Bool.Law.dichotomy (Map.Sorted.test.member &k &m)) with | present | absent end.
  - ipso (&bounded (Map.Sorted.keys &m) (&listed &k &present)).
  - lemma vanishing : annotation &zero &k &m = &zero.
    {
      simpl Map.Sorted.test.member in &absent.
      simpl annotation in |- *.
      match (Map.Sorted.find &k &m) with | | a end; try [quod idem est | quod est absurdum].
    }
    leibniz &vanishing in |- *.
    let proof facto := &bottom
      (List.summation &plus &zero (fun (j : &K) . annotation &zero j &m)
        (Map.Sorted.keys &m)).
    ipso facto.
Qed.

End sum. (* Map.Sorted.Annotated.Law.sum *)

Module mapping. (* Map.Sorted.Annotated.Law.mapping *)

(* Map.Sorted.Annotated.Law.mapping.specification *)
Theorem specification
  : forall {K : Type} {compare : K -> K -> Comparison} {A : Type} {B : Type} (zero : A) (zero' : B)
      (g : A -> B) (k : K) (m : Map.Sorted compare A),
      g zero = zero' -> annotation zero' k (map g m) = g (annotation zero k m).
Proof.
  intros K compare A B zero zero' g k m e.
  simpl annotation, map in |- *.
  leibniz (Map.Sorted.Law.mapping.search &g &k &m) in |- *.
  match (Map.Sorted.find &k &m) with | | a end; try? [quod idem est].
  simpl in |- *.
  ipso &e.
Qed.

(* Map.Sorted.Annotated.Law.mapping.congruence *)
Theorem congruence
  : forall {K : Type} {compare : K -> K -> Comparison} {A : Type} {B : Type} (zero : A) (zero' : B)
      (g : A -> B) (m1 : Map.Sorted compare A) (m2 : Map.Sorted compare A),
      g zero = zero' -> Coincident zero m1 m2 -> Coincident zero' (map g m1) (map g m2).
Proof.
  intros K compare A B zero zero' g m1 m2 e h.
  simpl Coincident in &h |- *.
  intro k.
  euclid annotation &zero' &k (map &g &m1)
    = &g (annotation &zero &k &m1)        per mapping.specification &zero &zero' &g &k &m1 &e
    = &g (annotation &zero &k &m2)        per &h &k
    = annotation &zero' &k (map &g &m2)   per mapping.specification &zero &zero' &g &k &m2 &e.
Qed.

(* Map.Sorted.Annotated.Law.mapping.homomorphism *)
Theorem homomorphism
  : forall {K : Type} {compare : K -> K -> Comparison} {A : Type} {B : Type}
      {plus : A -> A -> A} {zero : A} {times : A -> A -> A} {one : A}
      {S : Semi.Ring plus zero times one}
      {plus' : B -> B -> B} {zero' : B} {times' : B -> B -> B} {one' : B}
      {S' : Semi.Ring plus' zero' times' one'} (f : A -> B) (m : Map.Sorted compare A),
      Semi.Ring.Homomorphism plus zero times one plus' zero' times' one' f ->
      sum plus' zero' (map f m) = f (sum plus zero m).
Proof.
  intros K compare A B plus zero times one S plus' zero' times' one' S' f m H.
  match &H with | ha _ end.
  leibniz
    (sum.values (plus := &plus') (map &f &m)), (sum.values (plus := &plus) &m)
    in |- *.
  simpl map in |- *.
  leibniz (Map.Sorted.Law.mapping.values &f &m) in |- *.
  leibniz (List.Law.summation.mapping &plus' &zero' (fun (b : &B) . b) &f (Map.Sorted.values &m)) in |- *.
  let proof facto
    := Identity.symmetry
        (List.Law.summation.homomorphism &plus &zero &plus' &zero' &f (fun (a : &A) . a) (Map.Sorted.values &m)
          &ha).
  ipso facto.
Qed.

End mapping. (* Map.Sorted.Annotated.Law.mapping *)

Module pushing. (* Map.Sorted.Annotated.Law.pushing *)

Module forward. (* Map.Sorted.Annotated.Law.pushing.forward *)

(* Map.Sorted.Annotated.Law.pushing.forward.specification *)
Theorem specification
  : forall {K : Type} {compare : K -> K -> Comparison} {A : Type}
      {K' : Type} {compare' : K' -> K' -> Comparison} {lt' : K' -> K' -> Prop}
      {C' : Ordered compare' lt'} {plus : A -> A -> A} {zero : A} {times : A -> A -> A} {one : A}
      {S : Semi.Ring plus zero times one} (h : K -> K') (m : Map.Sorted compare A) (u : K'),
      annotation zero u (push.forward plus zero compare' h m)
      = sum plus zero
          (scale times (fun (k : K) . Support.iverson zero one (Ordered.equal_to compare' (h k) u)) m).
Proof.
  intros K compare A K' compare' lt' C' plus zero times one S h m u.
  lemma point
    : forall (p : Product &K &A), (Map.Sorted.convert.into.list &m contains_member p)%list ->
        Support.iverson &zero (Product.second p) (Ordered.equal_to &compare' (&h (Product.first p)) &u)
        = &times (Support.iverson &zero &one (Ordered.equal_to &compare' (&h (Product.first p)) &u))
            (Product.second p).
  {
    intros p _.
    match (Ordered.equal_to &compare' (&h (Product.first p)) &u) with | | end.
    - simpl Support.iverson in |- *.
      match (Monoid.identity (op := &times) (Product.second p)) with | o _ end.
      ipso &o.
    - simpl Support.iverson in |- *.
      match (Semi.Ring.annihilation (Product.second p)) with | z _ end.
      ipso &z.
  }
  lemma e
    : annotation &zero &u (push.forward &plus &zero &compare' &h &m)
      = List.summation &plus &zero
          (fun (p : Product &K &A) .
            Support.iverson &zero (Product.second p) (Ordered.equal_to &compare' (&h (Product.first p)) &u))
          (Map.Sorted.convert.into.list &m).
  {
    simpl push.forward in |- *.
    leibniz
      (accumulation.specification (plus := &plus) &h (fun (_ : &K) (a : &A) . a) &m
        (Map.Sorted.empty &compare') &u)
      in |- *.
    leibniz (annotation.emptiness &compare' &zero &u) in |- *.
    match
      (Monoid.identity (op := &plus)
        (List.summation &plus &zero
          (fun (p : Product &K &A) .
            Support.iverson &zero (Product.second p)
              (Ordered.equal_to &compare' (&h (Product.first p)) &u))
          (Map.Sorted.convert.into.list &m)))
      with | z _ end.
    ipso &z.
  }
  leibniz &e in |- *.
  let proof facto
    := Identity.transitivity
        (List.Law.summation.extensionality &plus &zero
          (fun (p : Product &K &A) .
            Support.iverson &zero (Product.second p) (Ordered.equal_to &compare' (&h (Product.first p)) &u))
          (fun (p : Product &K &A) .
            &times
              (Support.iverson &zero &one (Ordered.equal_to &compare' (&h (Product.first p)) &u))
              (Product.second p))
          (Map.Sorted.convert.into.list &m) &point)
        (Identity.symmetry
          (sum.scaling (plus := &plus) &times
            (fun (k : &K) . Support.iverson &zero &one (Ordered.equal_to &compare' (&h k) &u)) &m)).
  ipso facto.
Qed.

(* [push.forward] is an [accumulate] that keeps each value as it is. *)
(* Map.Sorted.Annotated.Law.pushing.forward.congruence *)
Theorem congruence
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      {A : Type} {K' : Type} {compare' : K' -> K' -> Comparison} {lt' : K' -> K' -> Prop}
      {C' : Ordered compare' lt'} {plus : A -> A -> A} {zero : A} {M : Monoid plus zero}
      (h : K -> K') (m1 : Map.Sorted compare A) (m2 : Map.Sorted compare A),
      Coincident zero m1 m2 ->
      Coincident zero (push.forward plus zero compare' h m1) (push.forward plus zero compare' h m2).
Proof.
  intros K compare lt C A K' compare' lt' C' plus zero M h m1 m2 c.
  let proof facto
    := accumulation.congruence &zero &h (fun (_ : &K) (a : &A) . a) &m1 &m2
        (Map.Sorted.empty &compare') (fun (k : &K) . Identity.reflexivity &zero) &c.
  ipso facto.
Qed.

(* Map.Sorted.Annotated.Law.pushing.forward.composition *)
Theorem composition
  : forall {K : Type} {compare : K -> K -> Comparison} {A : Type}
      {K1 : Type} {compare1 : K1 -> K1 -> Comparison} {lt1 : K1 -> K1 -> Prop}
      {C1 : Ordered compare1 lt1} {K2 : Type} {compare2 : K2 -> K2 -> Comparison}
      {lt2 : K2 -> K2 -> Prop} {C2 : Ordered compare2 lt2}
      {plus : A -> A -> A} {zero : A} {times : A -> A -> A} {one : A}
      {S : Semi.Ring plus zero times one} (h1 : K -> K1) (h2 : K1 -> K2) (m : Map.Sorted compare A),
      Coincident zero
        (push.forward plus zero compare2 h2 (push.forward plus zero compare1 h1 m))
        (push.forward plus zero compare2 (fun (k : K) . h2 (h1 k)) m).
Proof.
  intros K compare A K1 compare1 lt1 C1 K2 compare2 lt2 C2 plus zero times one S h1 h2 m.
  simpl Coincident in |- *.
  intro w.
  leibniz
    (pushing.forward.specification (times := &times) &h2 (push.forward &plus &zero &compare1 &h1 &m) &w),
    (pushing.forward.specification (times := &times) (fun (k : &K) . &h2 (&h1 k)) &m &w)
    in |- *.
  simpl push.forward in |- *.
  leibniz
    (sum.weighting (plus := &plus)
      (fun (k1 : &K1) . Support.iverson &zero &one (Ordered.equal_to &compare2 (&h2 k1) &w)) &h1
      (fun (_ : &K) (a : &A) . a) &m (Map.Sorted.empty &compare1))
    in |- *.
  match
    (Monoid.identity (op := &plus)
      (List.summation &plus &zero
        (fun (p : Product &K &A) .
          &times (Support.iverson &zero &one (Ordered.equal_to &compare2 (&h2 (&h1 (Product.first p))) &w))
            (Product.second p))
        (Map.Sorted.convert.into.list &m)))
    with | z _ end.
  let proof facto
    := Identity.transitivity &z
        (Identity.symmetry
          (sum.scaling (plus := &plus) &times
            (fun (k : &K) .
              Support.iverson &zero &one (Ordered.equal_to &compare2 (&h2 (&h1 k)) &w))
            &m)).
  ipso facto.
Qed.

(* Map.Sorted.Annotated.Law.pushing.forward.extensionality *)
Theorem extensionality
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      {A : Type} {K' : Type} {compare' : K' -> K' -> Comparison} {lt' : K' -> K' -> Prop}
      {C' : Ordered compare' lt'} {plus : A -> A -> A} {zero : A} {times : A -> A -> A} {one : A}
      {S : Semi.Ring plus zero times one} (h1 : K -> K') (h2 : K -> K') (m : Map.Sorted compare A),
      (forall (k : K), h1 k = h2 k \/ annotation zero k m = zero) ->
      Coincident zero (push.forward plus zero compare' h1 m) (push.forward plus zero compare' h2 m).
Proof.
  intros K compare lt C A K' compare' lt' C' plus zero times one S h1 h2 m h.
  simpl Coincident in |- *.
  intro u.
  lemma weights
    : forall (k : &K),
        Support.iverson &zero &one (Ordered.equal_to &compare' (&h1 k) &u)
        = Support.iverson &zero &one (Ordered.equal_to &compare' (&h2 k) &u)
        \/ annotation &zero k &m = &zero.
  {
    intro k.
    match (&h k) with | e | z end.
    - leibniz &e in |- *.
      ipso (disjoin (refl _), _).
    - ipso (disjoin _, &z).
  }
  leibniz
    (pushing.forward.specification (times := &times) &h1 &m &u),
    (pushing.forward.specification (times := &times) &h2 &m &u)
    in |- *.
  let proof facto
    := sum.congruence _ _
        (scaling.extensionality
          (fun (k : &K) . Support.iverson &zero &one (Ordered.equal_to &compare' (&h1 k) &u))
          (fun (k : &K) . Support.iverson &zero &one (Ordered.equal_to &compare' (&h2 k) &u))
          &m &weights).
  ipso facto.
Qed.

(* A relation that [plus] keeps holds between two maps pushed forward when it
 * holds between their annotations at every key.
 *)
(* Map.Sorted.Annotated.Law.pushing.forward.monotonicity *)
Theorem monotonicity
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      {A : Type} {K' : Type} {compare' : K' -> K' -> Comparison} {lt' : K' -> K' -> Prop}
      {C' : Ordered compare' lt'} {plus : A -> A -> A} {zero : A} {times : A -> A -> A} {one : A}
      {S : Semi.Ring plus zero times one} (R : A -> A -> Prop) (h : K -> K')
      (m1 : Map.Sorted compare A) (m2 : Map.Sorted compare A) (u : K'),
      R zero zero ->
      (forall (a : A) (b : A) (c : A) (d : A), R a c -> R b d -> R (plus a b) (plus c d)) ->
      (forall (k : K), R (annotation zero k m1) (annotation zero k m2)) ->
      R (annotation zero u (push.forward plus zero compare' h m1))
        (annotation zero u (push.forward plus zero compare' h m2)).
Proof.
  intros K compare lt C A K' compare' lt' C' plus zero times one S R h m1 m2 u base step below.
  lemma weighted
    : forall (k : &K),
        &R
          (annotation &zero k
            (scale &times
              (fun (j : &K) . Support.iverson &zero &one (Ordered.equal_to &compare' (&h j) &u))
              &m1))
          (annotation &zero k
            (scale &times
              (fun (j : &K) . Support.iverson &zero &one (Ordered.equal_to &compare' (&h j) &u))
              &m2)).
  {
    intro k.
    leibniz
      (scaling.specification
        (fun (j : &K) . Support.iverson &zero &one (Ordered.equal_to &compare' (&h j) &u)) &k &m1),
      (scaling.specification
        (fun (j : &K) . Support.iverson &zero &one (Ordered.equal_to &compare' (&h j) &u)) &k &m2)
      in |- *.
    simpl in |- *.
    match (Ordered.equal_to &compare' (&h &k) &u) with | | end.
    - simpl Support.iverson in |- *.
      match (Monoid.identity (op := &times) (annotation &zero &k &m1)) with | o1 _ end.
      match (Monoid.identity (op := &times) (annotation &zero &k &m2)) with | o2 _ end.
      leibniz &o1, &o2 in |- *.
      ipso (&below &k).
    - simpl Support.iverson in |- *.
      match (Semi.Ring.annihilation (annotation &zero &k &m1)) with | z1 _ end.
      match (Semi.Ring.annihilation (annotation &zero &k &m2)) with | z2 _ end.
      leibniz &z1, &z2 in |- *.
      ipso &base.
  }
  leibniz
    (pushing.forward.specification (times := &times) &h &m1 &u),
    (pushing.forward.specification (times := &times) &h &m2 &u)
    in |- *.
  ipso (sum.monotonicity &R _ _ &base &step &weighted).
Qed.

(* Where [g] takes [h k] back to [k] at every key whose annotation is not
 * [zero], the annotation at [u] comes from the key [g u] alone.
 *)
(* Map.Sorted.Annotated.Law.pushing.forward.inversion *)
Theorem inversion
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      {A : Type} {K' : Type} {compare' : K' -> K' -> Comparison} {lt' : K' -> K' -> Prop}
      {C' : Ordered compare' lt'} {plus : A -> A -> A} {zero : A} {times : A -> A -> A} {one : A}
      {S : Semi.Ring plus zero times one} (h : K -> K') (g : K' -> K) (m : Map.Sorted compare A)
      (u : K'),
      (forall (k : K), g (h k) = k \/ annotation zero k m = zero) ->
      annotation zero u (push.forward plus zero compare' h m)
      = Support.iverson zero (annotation zero (g u) m) (Ordered.equal_to compare' (h (g u)) u).
Proof.
  intros K compare lt C A K' compare' lt' C' plus zero times one S h g m u inverse.
  lemma weights
    : forall (k : &K),
        Support.iverson &zero &one (Ordered.equal_to &compare' (&h k) &u)
        = Support.iverson &zero
            (Support.iverson &zero &one (Ordered.equal_to &compare' (&h (&g &u)) &u))
            (Ordered.equal_to &compare k (&g &u))
        \/ annotation &zero k &m = &zero.
  {
    intro k.
    match (&inverse &k) with | e | z end.
    - match (Ordered.equal_to &compare &k (&g &u)) with | | end |- d.
      + let proof ek := modus aequans (Ordered.Law.comparison.equality.reflection &k (&g &u)), &d.
        leibniz &ek in |- *.
        ipso (disjoin (refl _), _).
      + match (Ordered.equal_to &compare' (&h &k) &u) with | | end |- d'.
        * let proof hk := modus aequans (Ordered.Law.comparison.equality.reflection (&h &k) &u), &d'.
          leibniz &hk in &e.
          match (Ordered.Law.comparison.equality.reflection &k (&g &u)) with | _ back end.
          let proof t := &back (Identity.symmetry &e).
          leibniz &d in &t.
          ex &t quodlibet.
        * ipso (disjoin (refl _), _).
    - ipso (disjoin _, &z).
  }
  lemma moved
    : sum &plus &zero
        (scale &times
          (fun (k : &K) . Support.iverson &zero &one (Ordered.equal_to &compare' (&h k) &u)) &m)
      = sum &plus &zero
          (scale &times
            (fun (k : &K) .
              Support.iverson &zero
                (Support.iverson &zero &one (Ordered.equal_to &compare' (&h (&g &u)) &u))
                (Ordered.equal_to &compare k (&g &u)))
            &m).
  {
    let proof facto
      := sum.congruence _ _
          (scaling.extensionality
            (fun (k : &K) . Support.iverson &zero &one (Ordered.equal_to &compare' (&h k) &u))
            (fun (k : &K) .
              Support.iverson &zero
                (Support.iverson &zero &one (Ordered.equal_to &compare' (&h (&g &u)) &u))
                (Ordered.equal_to &compare k (&g &u)))
            &m &weights).
    ipso facto.
  }
  lemma point
    : forall (p : Product &K &A), (Map.Sorted.convert.into.list &m contains_member p)%list ->
        &times
          (Support.iverson &zero
            (Support.iverson &zero &one (Ordered.equal_to &compare' (&h (&g &u)) &u))
            (Ordered.equal_to &compare (Product.first p) (&g &u)))
          (Product.second p)
        = &times (Support.iverson &zero &one (Ordered.equal_to &compare' (&h (&g &u)) &u))
            (Support.iverson &zero (Product.second p)
              (Ordered.equal_to &compare (Product.first p) (&g &u))).
  {
    intros p _.
    match (Ordered.equal_to &compare (Product.first &p) (&g &u)) with | | end; try? [quod idem est].
    match (Semi.Ring.annihilation (Product.second &p)) with | zl _ end.
    match
      (Semi.Ring.annihilation
        (Support.iverson &zero &one (Ordered.equal_to &compare' (&h (&g &u)) &u)))
      with | _ zr end.
    ipso (Identity.transitivity &zl (Identity.symmetry &zr)).
  }
  lemma selection
    : sum &plus &zero
        (scale &times
          (fun (k : &K) .
            Support.iverson &zero
              (Support.iverson &zero &one (Ordered.equal_to &compare' (&h (&g &u)) &u))
              (Ordered.equal_to &compare k (&g &u)))
          &m)
      = &times (Support.iverson &zero &one (Ordered.equal_to &compare' (&h (&g &u)) &u))
          (annotation &zero (&g &u) &m).
  {
    leibniz
      (sum.scaling (plus := &plus) &times
        (fun (k : &K) .
          Support.iverson &zero
            (Support.iverson &zero &one (Ordered.equal_to &compare' (&h (&g &u)) &u))
            (Ordered.equal_to &compare k (&g &u)))
        &m),
      (annotation.expansion (plus := &plus) (&g &u) &m)
      in |- *.
    leibniz
      <- (List.Law.summation.homogeneity.left
           (Support.iverson &zero &one (Ordered.equal_to &compare' (&h (&g &u)) &u))
           (fun (p : Product &K &A) .
             Support.iverson &zero (Product.second p)
               (Ordered.equal_to &compare (Product.first p) (&g &u)))
           (Map.Sorted.convert.into.list &m))
      in |- *.
    let proof facto
      := List.Law.summation.extensionality &plus &zero
          (fun (p : Product &K &A) .
            &times
              (Support.iverson &zero
                (Support.iverson &zero &one (Ordered.equal_to &compare' (&h (&g &u)) &u))
                (Ordered.equal_to &compare (Product.first p) (&g &u)))
              (Product.second p))
          (fun (p : Product &K &A) .
            &times (Support.iverson &zero &one (Ordered.equal_to &compare' (&h (&g &u)) &u))
              (Support.iverson &zero (Product.second p)
                (Ordered.equal_to &compare (Product.first p) (&g &u))))
          (Map.Sorted.convert.into.list &m) &point.
    ipso facto.
  }
  leibniz (pushing.forward.specification (times := &times) &h &m &u), &moved, &selection in |- *.
  match (Ordered.equal_to &compare' (&h (&g &u)) &u) with | | end.
  - match (Monoid.identity (op := &times) (annotation &zero (&g &u) &m)) with | o _ end.
    ipso &o.
  - match (Semi.Ring.annihilation (annotation &zero (&g &u) &m)) with | z _ end.
    ipso &z.
Qed.

End forward. (* Map.Sorted.Annotated.Law.pushing.forward *)

End pushing. (* Map.Sorted.Annotated.Law.pushing *)

Module convolution. (* Map.Sorted.Annotated.Law.convolution *)

(* The annotation from [m1] stands on the left of each product, so the
 * specification needs no [Commutative times]; the two sums are swapped
 * instead, which [plus] allows.
 *)
(* Map.Sorted.Annotated.Law.convolution.specification *)
Theorem specification
  : forall {K1 : Type} {compare1 : K1 -> K1 -> Comparison} {K2 : Type}
      {compare2 : K2 -> K2 -> Comparison} {A : Type}
      {K' : Type} {compare' : K' -> K' -> Comparison} {lt' : K' -> K' -> Prop}
      {C' : Ordered compare' lt'} {plus : A -> A -> A} {zero : A} {times : A -> A -> A} {one : A}
      {S : Semi.Ring plus zero times one} (h : K1 -> K2 -> K') (m1 : Map.Sorted compare1 A)
      (m2 : Map.Sorted compare2 A) (u : K'),
      annotation zero u (convolve plus zero times compare' h m1 m2)
      = sum plus zero
          (scale times
            (fun (k2 : K2) .
              annotation zero u (push.forward plus zero compare' (fun (k1 : K1) . h k1 k2) m1))
            m2).
Proof.
  intros K1 compare1 K2 compare2 A K' compare' lt' C' plus zero times one S h m1 m2 u.
  lemma general
    : forall (l : List (Product &K1 &A)) (acc : Map.Sorted &compare' &A),
        annotation &zero &u
          (List.fold.left
            (fun (acc0 : Map.Sorted &compare' &A) (p : Product &K1 &A) .
              accumulate &plus &zero (&h (Product.first p))
                (fun (_ : &K2) (b : &A) . &times (Product.second p) b) &m2 acc0)
            acc l)
        = &plus (annotation &zero &u acc)
            (List.summation &plus &zero
              (fun (p1 : Product &K1 &A) .
                List.summation &plus &zero
                  (fun (p2 : Product &K2 &A) .
                    Support.iverson &zero (&times (Product.second p1) (Product.second p2))
                      (Ordered.equal_to &compare' (&h (Product.first p1) (Product.first p2)) &u))
                  (Map.Sorted.convert.into.list &m2))
              l).
  {
    intro l.
    match &l with | | p l' by IH end per List.induction.
    - intro acc.
      match (Monoid.identity (op := &plus) (annotation &zero &u acc)) with | _ r end.
      ipso &r.
    - intro acc.
      let proof i
        := &IH
            (accumulate &plus &zero (&h (Product.first &p))
              (fun (_ : &K2) (b : &A) . &times (Product.second &p) b) &m2 acc).
      leibniz
        (accumulation.specification (plus := &plus) (&h (Product.first &p))
          (fun (_ : &K2) (b : &A) . &times (Product.second &p) b) &m2 acc &u)
        in &i.
      let proof facto := Identity.transitivity &i (Semi.Group.associativity (op := &plus) _ _ _).
      ipso facto.
  }
  lemma lhs
    : annotation &zero &u (convolve &plus &zero &times &compare' &h &m1 &m2)
      = List.summation &plus &zero
          (fun (p1 : Product &K1 &A) .
            List.summation &plus &zero
              (fun (p2 : Product &K2 &A) .
                Support.iverson &zero (&times (Product.second p1) (Product.second p2))
                  (Ordered.equal_to &compare' (&h (Product.first p1) (Product.first p2)) &u))
              (Map.Sorted.convert.into.list &m2))
          (Map.Sorted.convert.into.list &m1).
  {
    let proof g := &general (Map.Sorted.convert.into.list &m1) (Map.Sorted.empty &compare').
    leibniz (annotation.emptiness &compare' &zero &u) in &g.
    match
      (Monoid.identity (op := &plus)
        (List.summation &plus &zero
          (fun (p1 : Product &K1 &A) .
            List.summation &plus &zero
              (fun (p2 : Product &K2 &A) .
                Support.iverson &zero (&times (Product.second p1) (Product.second p2))
                  (Ordered.equal_to &compare' (&h (Product.first p1) (Product.first p2)) &u))
              (Map.Sorted.convert.into.list &m2))
          (Map.Sorted.convert.into.list &m1)))
      with | z _ end.
    ipso (Identity.transitivity &g &z).
  }
  lemma cell
    : forall (a1 : &A) (b2 : &A) (b : Bool),
        &times (&times (Support.iverson &zero &one b) a1) b2
        = Support.iverson &zero (&times a1 b2) b.
  {
    intros a1 b2 b.
    match &b with | | end.
    - simpl Support.iverson in |- *.
      match (Monoid.identity (op := &times) a1) with | o _ end.
      leibniz &o in |- *.
      quod idem est.
    - simpl Support.iverson in |- *.
      match (Semi.Ring.annihilation a1) with | z _ end.
      leibniz &z in |- *.
      match (Semi.Ring.annihilation b2) with | z' _ end.
      ipso &z'.
  }
  lemma inner
    : forall (k2 : &K2),
        annotation &zero &u (push.forward &plus &zero &compare' (fun (k1 : &K1) . &h k1 k2) &m1)
        = List.summation &plus &zero
            (fun (p1 : Product &K1 &A) .
              &times (Support.iverson &zero &one (Ordered.equal_to &compare' (&h (Product.first p1) k2) &u))
                (Product.second p1))
            (Map.Sorted.convert.into.list &m1).
  {
    intro k2.
    let proof facto
      := Identity.transitivity
          (pushing.forward.specification (times := &times) (fun (k1 : &K1) . &h k1 k2) &m1 &u)
          (sum.scaling (plus := &plus) &times
            (fun (k1 : &K1) .
              Support.iverson &zero &one (Ordered.equal_to &compare' ((fun (k0 : &K1) . &h k0 k2) k1) &u))
            &m1).
    ipso facto.
  }
  lemma point
    : forall (p2 : Product &K2 &A), (Map.Sorted.convert.into.list &m2 contains_member p2)%list ->
        &times
          (annotation &zero &u
            (push.forward &plus &zero &compare' (fun (k1 : &K1) . &h k1 (Product.first p2)) &m1))
          (Product.second p2)
        = List.summation &plus &zero
            (fun (p1 : Product &K1 &A) .
              Support.iverson &zero (&times (Product.second p1) (Product.second p2))
                (Ordered.equal_to &compare' (&h (Product.first p1) (Product.first p2)) &u))
            (Map.Sorted.convert.into.list &m1).
  {
    intros p2 _.
    leibniz (&inner (Product.first p2)) in |- *.
    leibniz
      <- (List.Law.summation.homogeneity.right (Product.second p2)
          (fun (p1 : Product &K1 &A) .
            &times
              (Support.iverson &zero &one
                (Ordered.equal_to &compare' (&h (Product.first p1) (Product.first p2)) &u))
              (Product.second p1))
          (Map.Sorted.convert.into.list &m1))
      in |- *.
    lemma each
      : forall (p1 : Product &K1 &A), (Map.Sorted.convert.into.list &m1 contains_member p1)%list ->
          &times
            (&times
              (Support.iverson &zero &one
                (Ordered.equal_to &compare' (&h (Product.first p1) (Product.first p2)) &u))
              (Product.second p1))
            (Product.second p2)
          = Support.iverson &zero (&times (Product.second p1) (Product.second p2))
              (Ordered.equal_to &compare' (&h (Product.first p1) (Product.first p2)) &u).
    {
      intros p1 _.
      let proof facto
        := &cell (Product.second p1) (Product.second p2)
            (Ordered.equal_to &compare' (&h (Product.first p1) (Product.first p2)) &u).
      ipso facto.
    }
    let proof facto
      := List.Law.summation.extensionality &plus &zero
          (fun (p1 : Product &K1 &A) .
            &times
              (&times
                (Support.iverson &zero &one
                  (Ordered.equal_to &compare' (&h (Product.first p1) (Product.first p2)) &u))
                (Product.second p1))
              (Product.second p2))
          (fun (p1 : Product &K1 &A) .
            Support.iverson &zero (&times (Product.second p1) (Product.second p2))
              (Ordered.equal_to &compare' (&h (Product.first p1) (Product.first p2)) &u))
          (Map.Sorted.convert.into.list &m1) &each.
    ipso facto.
  }
  leibniz &lhs in |- *.
  leibniz
    (sum.scaling (plus := &plus) &times
      (fun (k2 : &K2) .
        annotation &zero &u (push.forward &plus &zero &compare' (fun (k1 : &K1) . &h k1 k2) &m1))
      &m2)
    in |- *.
  let proof facto
    := Identity.transitivity
        (List.Law.summation.interchange
          (fun (p1 : Product &K1 &A) (p2 : Product &K2 &A) .
            Support.iverson &zero (&times (Product.second p1) (Product.second p2))
              (Ordered.equal_to &compare' (&h (Product.first p1) (Product.first p2)) &u))
          (Map.Sorted.convert.into.list &m1) (Map.Sorted.convert.into.list &m2))
        (Identity.symmetry
          (List.Law.summation.extensionality &plus &zero
            (fun (p2 : Product &K2 &A) .
              &times
                (annotation &zero &u
                  (push.forward &plus &zero &compare' (fun (k1 : &K1) . &h k1 (Product.first p2)) &m1))
                (Product.second p2))
            (fun (p2 : Product &K2 &A) .
              List.summation &plus &zero
                (fun (p1 : Product &K1 &A) .
                  Support.iverson &zero (&times (Product.second p1) (Product.second p2))
                    (Ordered.equal_to &compare' (&h (Product.first p1) (Product.first p2)) &u))
                (Map.Sorted.convert.into.list &m1))
            (Map.Sorted.convert.into.list &m2) &point)).
  ipso facto.
Qed.

(* Map.Sorted.Annotated.Law.convolution.congruence *)
Theorem congruence
  : forall {K1 : Type} {compare1 : K1 -> K1 -> Comparison} {lt1 : K1 -> K1 -> Prop}
      {C1 : Ordered compare1 lt1} {K2 : Type} {compare2 : K2 -> K2 -> Comparison}
      {lt2 : K2 -> K2 -> Prop} {C2 : Ordered compare2 lt2} {A : Type}
      {K' : Type} {compare' : K' -> K' -> Comparison} {lt' : K' -> K' -> Prop}
      {C' : Ordered compare' lt'} {plus : A -> A -> A} {zero : A} {times : A -> A -> A} {one : A}
      {S : Semi.Ring plus zero times one} (h : K1 -> K2 -> K') (m1 : Map.Sorted compare1 A)
      (m1' : Map.Sorted compare1 A) (m2 : Map.Sorted compare2 A) (m2' : Map.Sorted compare2 A),
      Coincident zero m1 m1' -> Coincident zero m2 m2' ->
      Coincident zero (convolve plus zero times compare' h m1 m2)
        (convolve plus zero times compare' h m1' m2').
Proof.
  intros K1 compare1 lt1 C1 K2 compare2 lt2 C2 A K' compare' lt' C' plus zero times one S h m1 m1' m2 m2' c1 c2.
  simpl Coincident in |- *.
  intro u.
  leibniz
    (convolution.specification (one := &one) &h &m1 &m2 &u),
    (convolution.specification (one := &one) &h &m1' &m2' &u)
    in |- *.
  lemma same
    : forall (p : Product &K2 &A), (Map.Sorted.convert.into.list &m2' contains_member p)%list ->
        &times
          (annotation &zero &u
            (push.forward &plus &zero &compare' (fun (k1 : &K1) . &h k1 (Product.first p)) &m1))
          (Product.second p)
        = &times
            (annotation &zero &u
              (push.forward &plus &zero &compare' (fun (k1 : &K1) . &h k1 (Product.first p)) &m1'))
            (Product.second p).
  {
    intros p _.
    leibniz
      (pushing.forward.congruence (fun (k1 : &K1) . &h k1 (Product.first p)) &m1 &m1' &c1 &u)
      in |- *.
    quod idem est.
  }
  let proof facto
    := Identity.transitivity
        (sum.congruence
          (scale &times
            (fun (k2 : &K2) .
              annotation &zero &u
                (push.forward &plus &zero &compare' (fun (k1 : &K1) . &h k1 k2) &m1))
            &m2)
          (scale &times
            (fun (k2 : &K2) .
              annotation &zero &u
                (push.forward &plus &zero &compare' (fun (k1 : &K1) . &h k1 k2) &m1))
            &m2')
          (scaling.congruence
            (fun (k2 : &K2) .
              annotation &zero &u
                (push.forward &plus &zero &compare' (fun (k1 : &K1) . &h k1 k2) &m1))
            &m2 &m2' &c2))
        (Identity.transitivity
          (sum.scaling (plus := &plus) &times
            (fun (k2 : &K2) .
              annotation &zero &u
                (push.forward &plus &zero &compare' (fun (k1 : &K1) . &h k1 k2) &m1))
            &m2')
          (Identity.transitivity
            (List.Law.summation.extensionality &plus &zero
              (fun (p : Product &K2 &A) .
                &times
                  (annotation &zero &u
                    (push.forward &plus &zero &compare' (fun (k1 : &K1) . &h k1 (Product.first p)) &m1))
                  (Product.second p))
              (fun (p : Product &K2 &A) .
                &times
                  (annotation &zero &u
                    (push.forward &plus &zero &compare' (fun (k1 : &K1) . &h k1 (Product.first p)) &m1'))
                  (Product.second p))
              (Map.Sorted.convert.into.list &m2') &same)
            (Identity.symmetry
              (sum.scaling (plus := &plus) &times
                (fun (k2 : &K2) .
                  annotation &zero &u
                    (push.forward &plus &zero &compare' (fun (k1 : &K1) . &h k1 k2) &m1'))
                &m2')))).
  ipso facto.
Qed.

End convolution. (* Map.Sorted.Annotated.Law.convolution *)

Module normalization. (* Map.Sorted.Annotated.Law.normalization *)

(* The pairs [normalize] keeps are those whose value is the annotation and is
 * not [zero].
 *)
(* Map.Sorted.Annotated.Law.normalization.membership *)
Theorem membership
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      {A : Type} {D : Comparable A} (zero : A)
      (m : Map.Sorted compare A) (k : K) (v : A),
      (List.filter (fun (p : Product K A) . Support.test zero (Product.second p))
        (Map.Sorted.convert.into.list m)
        contains_member Product.introduction k v)%list
      <-> annotation zero k m = v /\ Support.test zero v = true.
Proof.
  intros K compare lt C A D zero m k v.
  let proof f
    := List.Law.filtering.specification
        (fun (p : Product &K &A) . Support.test &zero (Product.second p))
        (Product.introduction &k &v) (Map.Sorted.convert.into.list &m).
  let proof r := Map.Sorted.Law.conversion.retrieval &k &v &m.
  divide et impera.
  - intro c.
    match (modus aequans &f, &c) with | inl t end.
    let proof found := modus aequans &r, &inl.
    divide et impera.
    + simpl annotation in |- *.
      leibniz &found in |- *.
      quod idem est.
    + ipso &t.
  - intro w.
    match &w with | a t end.
    simpl annotation in &a.
    match (Map.Sorted.find &k &m) with | | v' end |- g.
    + let proof z : &zero = &v := &a.
      leibniz <- &z in &t.
      leibniz
        (modus aequans (Support.Law.testing.refutation &zero &zero), (Identity.reflexivity &zero))
        in &t.
      ex &t quodlibet.
    + let proof z : &v' = &v := &a.
      leibniz &z in &g.
      lemma both
        : (Map.Sorted.convert.into.list &m contains_member Product.introduction &k &v)%list
          /\ (fun (p : Product &K &A) . Support.test &zero (Product.second p))
               (Product.introduction &k &v)
             = true.
      {
        let proof facto
          := conjoin (modus aequans (Map.Sorted.Law.conversion.retrieval &k &v &m), &g), &t.
        ipso facto.
      }
      ipso (modus aequans &f, &both).
Qed.

(* Map.Sorted.Annotated.Law.normalization.presence *)
Theorem presence
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      {A : Type} {D : Comparable A} (zero : A)
      (m : Map.Sorted compare A) (k : K),
      Support.test zero (annotation zero k m) = true ->
      Map.Sorted.find k (normalize zero m) = Some (annotation zero k m).
Proof.
  intros K compare lt C A D zero m k t.
  let proof s
    := List.Law.sortedness.filtering
        (fun (p : Product &K &A) (q : Product &K &A) .
          Ordered.less_than &compare (Product.first p) (Product.first q))
        (fun (p : Product &K &A) . Support.test &zero (Product.second p))
        (Map.Sorted.convert.into.list &m) (Map.Sorted.Law.conversion.order &m).
  let proof c
    := modus aequans (normalization.membership &zero &m &k (annotation &zero &k &m)),
        (conjoin (Identity.reflexivity (annotation &zero &k &m)), &t).
  let proof facto
    := Map.Sorted.Law.insertion.iteration.presence
        &k (annotation &zero &k &m) (Map.Sorted.empty &compare)
        (List.filter (fun (p : Product &K &A) . Support.test &zero (Product.second p))
          (Map.Sorted.convert.into.list &m))
        &s &c.
  ipso facto.
Qed.

(* Map.Sorted.Annotated.Law.normalization.absence *)
Theorem absence
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      {A : Type} {D : Comparable A} (zero : A)
      (m : Map.Sorted compare A) (k : K),
      Support.test zero (annotation zero k m) = false ->
      Map.Sorted.find k (normalize zero m) = None.
Proof.
  intros K compare lt C A D zero m k t.
  lemma none
    : forall (v : &A),
        ~ (List.filter (fun (p : Product &K &A) . Support.test &zero (Product.second p))
            (Map.Sorted.convert.into.list &m)
            contains_member Product.introduction &k v)%list.
  {
    intro v.
    simpl (~ _) in |- *.
    intro c.
    match (modus aequans (normalization.membership &zero &m &k v), &c) with | a tv end.
    leibniz &a, &tv in &t.
    ex &t quodlibet.
  }
  let proof facto
    := Identity.transitivity
        (Map.Sorted.Law.insertion.iteration.absence &k (Map.Sorted.empty &compare)
          (List.filter (fun (p : Product &K &A) . Support.test &zero (Product.second p))
            (Map.Sorted.convert.into.list &m))
          &none)
        (Map.Sorted.Law.emptiness &compare &A &k).
  ipso facto.
Qed.

(* Map.Sorted.Annotated.Law.normalization.coincidence *)
Theorem coincidence
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      {A : Type} {D : Comparable A} (zero : A)
      (m : Map.Sorted compare A),
      Coincident zero (normalize zero m) m.
Proof.
  intros K compare lt C A D zero m.
  simpl Coincident in |- *.
  intro k.
  match (Support.test &zero (annotation &zero &k &m)) with | | end |- t.
  - simpl annotation at 1 in |- *.
    leibniz (normalization.presence &zero &m &k &t) in |- *.
    quod idem est.
  - simpl annotation at 1 in |- *.
    leibniz (normalization.absence &zero &m &k &t) in |- *.
    let proof facto
      := Identity.symmetry
          (modus aequans (Support.Law.testing.refutation &zero (annotation &zero &k &m)), &t).
    ipso facto.
Qed.

(* Map.Sorted.Annotated.Law.normalization.support *)
Theorem support
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      {A : Type} {D : Comparable A} (zero : A)
      (m : Map.Sorted compare A) (k : K),
      Map.Sorted.test.member k (normalize zero m) = Support.test zero (annotation zero k m).
Proof.
  intros K compare lt C A D zero m k.
  match (Support.test &zero (annotation &zero &k &m)) with | | end |- t.
  - simpl Map.Sorted.test.member in |- *.
    leibniz (normalization.presence &zero &m &k &t) in |- *.
    quod idem est.
  - simpl Map.Sorted.test.member in |- *.
    leibniz (normalization.absence &zero &m &k &t) in |- *.
    quod idem est.
Qed.

(* The two maps keep the same pairs, each list sorted strictly by key, so the
 * lists are equal by [List.Law.sortedness.uniqueness], and so are the maps built
 * from them.
 *)
(* Map.Sorted.Annotated.Law.normalization.canonicity *)
Theorem canonicity
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      {A : Type} {D : Comparable A} (zero : A)
      (m1 : Map.Sorted compare A) (m2 : Map.Sorted compare A),
      Coincident zero m1 m2 -> normalize zero m1 = normalize zero m2.
Proof.
  intros K compare lt C A D zero m1 m2 h.
  simpl Coincident in &h.
  lemma same
    : forall (p : Product &K &A),
        (List.filter (fun (q : Product &K &A) . Support.test &zero (Product.second q))
          (Map.Sorted.convert.into.list &m1)
          contains_member p)%list
        <-> (List.filter (fun (q : Product &K &A) . Support.test &zero (Product.second q))
              (Map.Sorted.convert.into.list &m2)
              contains_member p)%list.
  {
    intro p.
    match &p with | introduction k v end.
    let proof r1 := normalization.membership &zero &m1 &k &v.
    let proof r2 := normalization.membership &zero &m2 &k &v.
    divide et impera.
    - intro c.
      match (modus aequans &r1, &c) with | a t end.
      leibniz (&h &k) in &a.
      ipso (modus aequans &r2, (conjoin &a, &t)).
    - intro c.
      match (modus aequans &r2, &c) with | a t end.
      leibniz <- (&h &k) in &a.
      ipso (modus aequans &r1, (conjoin &a, &t)).
  }
  lemma irreflexive
    : forall (p : Product &K &A), Ordered.less_than &compare (Product.first p) (Product.first p) = false.
  {
    intro p.
    lemma le : Closure.Reflexive &lt (Product.first p) (Product.first p).
    {
      simpl Closure.Reflexive in |- *.
      ipso (disjoin (Identity.reflexivity (Product.first p)), _).
    }
    let proof facto
      := modus aequans
          (Ordered.Law.order.strict.refutation (Product.first p) (Product.first p)), &le.
    ipso facto.
  }
  lemma transitive
    : forall (p : Product &K &A) (q : Product &K &A) (r : Product &K &A),
        Ordered.less_than &compare (Product.first p) (Product.first q) = true ->
        Ordered.less_than &compare (Product.first q) (Product.first r) = true ->
        Ordered.less_than &compare (Product.first p) (Product.first r) = true.
  {
    intros p q r pq qr.
    let proof pq' := modus aequans (Ordered.Law.order.strict.reflection (Product.first p) (Product.first q)), &pq.
    let proof qr' := modus aequans (Ordered.Law.order.strict.reflection (Product.first q) (Product.first r)), &qr.
    let proof facto
      := modus aequans (Ordered.Law.order.strict.reflection (Product.first p) (Product.first r)),
          (Ordered.transitivity (Product.first p) (Product.first q) (Product.first r) &pq' &qr').
    ipso facto.
  }
  let proof lists
    := List.Law.sortedness.uniqueness
        (fun (p : Product &K &A) (q : Product &K &A) .
          Ordered.less_than &compare (Product.first p) (Product.first q))
        &irreflexive &transitive
        (List.filter (fun (q : Product &K &A) . Support.test &zero (Product.second q))
          (Map.Sorted.convert.into.list &m1))
        (List.filter (fun (q : Product &K &A) . Support.test &zero (Product.second q))
          (Map.Sorted.convert.into.list &m2))
        (List.Law.sortedness.filtering
          (fun (p : Product &K &A) (q : Product &K &A) .
            Ordered.less_than &compare (Product.first p) (Product.first q))
          (fun (q : Product &K &A) . Support.test &zero (Product.second q))
          (Map.Sorted.convert.into.list &m1) (Map.Sorted.Law.conversion.order &m1))
        (List.Law.sortedness.filtering
          (fun (p : Product &K &A) (q : Product &K &A) .
            Ordered.less_than &compare (Product.first p) (Product.first q))
          (fun (q : Product &K &A) . Support.test &zero (Product.second q))
          (Map.Sorted.convert.into.list &m2) (Map.Sorted.Law.conversion.order &m2))
        &same.
  ipso (congru (Map.Sorted.convert.from.list &compare), &lists).
Qed.

(* Map.Sorted.Annotated.Law.normalization.idempotence *)
Theorem idempotence
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      {A : Type} {D : Comparable A} (zero : A)
      (m : Map.Sorted compare A),
      normalize zero (normalize zero m) = normalize zero m.
Proof.
  intros K compare lt C A D zero m.
  let proof facto
    := normalization.canonicity &zero (normalize &zero &m) &m (normalization.coincidence &zero &m).
  ipso facto.
Qed.

End normalization. (* Map.Sorted.Annotated.Law.normalization *)

Module coincidence. (* Map.Sorted.Annotated.Law.coincidence *)

(* Map.Sorted.Annotated.Law.coincidence.reflexivity *)
Theorem reflexivity
  : forall {K : Type} {compare : K -> K -> Comparison} {A : Type} (zero : A)
      (m : Map.Sorted compare A),
      Coincident zero m m.
Proof.
  intros K compare A zero m.
  simpl Coincident in |- *.
  intro k.
  quod idem est.
Qed.

(* Map.Sorted.Annotated.Law.coincidence.symmetry *)
Theorem symmetry
  : forall {K : Type} {compare : K -> K -> Comparison} {A : Type} (zero : A)
      (m1 : Map.Sorted compare A) (m2 : Map.Sorted compare A),
      Coincident zero m1 m2 -> Coincident zero m2 m1.
Proof.
  intros K compare A zero m1 m2 h.
  simpl Coincident in &h |- *.
  intro k.
  ipso (&h &k).
Qed.

(* Map.Sorted.Annotated.Law.coincidence.transitivity *)
Theorem transitivity
  : forall {K : Type} {compare : K -> K -> Comparison} {A : Type} (zero : A)
      (m1 : Map.Sorted compare A) (m2 : Map.Sorted compare A) (m3 : Map.Sorted compare A),
      Coincident zero m1 m2 -> Coincident zero m2 m3 -> Coincident zero m1 m3.
Proof.
  intros K compare A zero m1 m2 m3 h12 h23.
  simpl Coincident in &h12, &h23 |- *.
  intro k.
  ipso (Identity.transitivity (&h12 &k) (&h23 &k)).
Qed.

(* Map.Sorted.Annotated.Law.coincidence.reflection *)
Theorem reflection
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      {A : Type} {D : Comparable A} (zero : A)
      (m1 : Map.Sorted compare A) (m2 : Map.Sorted compare A),
      test.coincident zero m1 m2 = true <-> Coincident zero m1 m2.
Proof.
  intros K compare lt C A D zero m1 m2.
  simpl test.coincident in |- *.
  let proof r
    := Map.Sorted.Law.equality.reflection (normalize &zero &m1) (normalize &zero &m2).
  divide et impera.
  - intro t.
    let proof e := modus aequans &r, &t.
    let proof c1
      := coincidence.symmetry &zero (normalize &zero &m1) &m1 (normalization.coincidence &zero &m1).
    leibniz &e in &c1.
    let proof facto
      := coincidence.transitivity &zero &m1 (normalize &zero &m2) &m2 &c1
          (normalization.coincidence &zero &m2).
    ipso facto.
  - intro c.
    ipso (modus aequans &r, (normalization.canonicity &zero &m1 &m2 &c)).
Qed.

End coincidence. (* Map.Sorted.Annotated.Law.coincidence *)

End Law2. (* Map.Sorted.Annotated.Law *)
Import Law2.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Map.Sorted.Annotated.Law2.coincidence.reflection) :: known ().

Module Law := Law1 <+ Law2. (* Map.Sorted.Annotated.Law *)

End Annotated. (* Map.Sorted.Annotated *)

End Sorted. (* Map.Sorted *)

End Map. (* Map *)

Instance Map_Sorted_Annotated_Coincident_equivalence
  : forall {K : Type} {compare : K -> K -> Comparison} {A : Type} (zero : A),
      Equivalence (@Map.Sorted.Annotated.Coincident K compare A zero) :=
  fun {K : Type} {compare : K -> K -> Comparison} {A : Type} (zero : A) .
    ({| Equivalence.reflexivity :=
          {| Reflexive.reflexivity := Map.Sorted.Annotated.Law.coincidence.reflexivity zero |}
      ; Equivalence.symmetry :=
          {| Symmetric.symmetry := Map.Sorted.Annotated.Law.coincidence.symmetry zero |}
      ; Equivalence.transitivity :=
          {| Transitive.transitivity := Map.Sorted.Annotated.Law.coincidence.transitivity zero |} |}).
