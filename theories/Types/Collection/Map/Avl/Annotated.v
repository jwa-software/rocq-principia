(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Monoid.
From Principia Require Import Algebra.Projection.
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
From Principia Require Import Types.Collection.Map.Avl.
From Principia Require Import Types.Collection.Tree.
From Principia Require Import Types.Collection.Tree.Avl.
From Principia Require Import Types.Derived.Support.
From Principia Require Import Types.Former.Assert.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Container.
From Principia Require Import Types.Typeclass.Emptiable.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Into.
From Principia Require Import Types.Typeclass.Not.
From Principia Require Import Types.Typeclass.Ordered.

Module Map. (* Map *)

Module Avl. (* Map.Avl *)

(* A map whose values are annotations in a semiring; a key the map does not hold is annotated
 * with [zero]. The semiring's operations are the arguments [plus], [zero], [times] and [one].
 *)
Module Annotated. (* Map.Avl.Annotated *)

(* The value at [k], read as [zero] where [m] holds none. *)
(* Map.Avl.Annotated.annotation *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> \forall {A : \Universe}, A -> K -> Avl K A -> A]
 *)
Definition annotation
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {A : \Universe}
      (zero : A) (k : K) (m : Map.Avl K A) .
  match Map.Avl.find k m with
  | None   => zero
  | Some a => a
  end.

(* The same annotation at every key. *)
(* Map.Avl.Annotated.Coincident *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> \forall {A : \Universe}, A -> Avl K A -> Avl K A -> \Prop]
 *)
Definition Coincident
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {A : \Universe}
      (zero : A) (m1 : Map.Avl K A) (m2 : Map.Avl K A) .
  \forall (k : K), annotation zero k m1 = annotation zero k m2.

(* [a] at [k], [zero] elsewhere. *)
(* Map.Avl.Annotated.singleton *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> \forall {A : \Universe}, K -> A -> Avl K A]
 *)
Definition singleton
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {A : \Universe}
    (k : K)
      (a : A) .
  Map.Avl.insert (k \product a) \empty.

(* [g] applied to every annotation; the laws ask that [g] send [zero] to [zero]. *)
(* Map.Avl.Annotated.map *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> \forall {A : \Universe} {B : \Universe}, (A -> B) -> Avl K A -> Avl K B]
 *)
Definition map
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {A : \Universe}
    {B : \Universe}
      (g : A -> B) (m : Map.Avl K A) .
  Map.Avl.map g m.

Module tree. (* Map.Avl.Annotated.tree *)

(* The pair [q] with its value replaced by [g] of its key and value. *)
(* Map.Avl.Annotated.tree.revalue *)
(* [\forall {K : \Universe} {V : \Universe} {W : \Universe}, (K -> V -> W) -> K \Product V -> K
 *   \Product W]
 *)
Definition revalue := \fun {K : \Universe} {V : \Universe} {W : \Universe} (g : K -> V -> W)
  (q : K \Product V) .
  ((\pi_1 q) \product (g (\pi_1 q) (\pi_2 q))).

End tree. (* Map.Avl.Annotated.tree *)

Module Law1. (* Map.Avl.Annotated.Law *)

Module tree. (* Map.Avl.Annotated.Law.tree *)

Import Map.Avl.Annotated.tree.

Module revaluation. (* Map.Avl.Annotated.Law.tree.revaluation *)

(* Map.Avl.Annotated.Law.tree.revaluation.projection *)
Theorem projection
  : \forall {K : \Universe} {V : \Universe} {W : \Universe} (g : K -> V -> W)
    (t : Tree.Avl (K \Product V)),
      Tree.Avl.map \pi_1 (Tree.Avl.map (revalue g) t) = Tree.Avl.map \pi_1 t.
Proof.
  intros K V W g t.
  lemma same
    : \forall (q : &K \Product &V), \pi_1 (revalue &g q) = \pi_1 q.
  {
    intro q.
    match &q with | introduction a b end.
    quod idem est.
  }
  leibniz (Tree.Avl.Law.mapping.composition (revalue &g) \pi_1 &t) in |- *.
  let proof facto
    := Tree.Avl.Law.mapping.extensionality
        (\fun (q : &K \Product &V) . \pi_1 (revalue &g q)) \pi_1 &t &same.
  ipso facto.
Qed.

(* Map.Avl.Annotated.Law.tree.revaluation.validity *)
Theorem validity
  : \forall {K : \Universe} {V : \Universe} {W : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : K -> V -> W)
      (t : Tree.Avl (K \Product V)),
      Assert (Tree.Avl.test.valid (Tree.Avl.map \pi_1 t)) ->
      Assert (Tree.Avl.test.valid (Tree.Avl.map \pi_1 (Tree.Avl.map (revalue g) t))).
Proof.
  intros K V W E R O g t p.
  leibniz (revaluation.projection &g &t) in |- *.
  ipso &p.
Qed.

(* Map.Avl.Annotated.Law.tree.revaluation.search *)
Theorem search
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {W : \Universe} (g : K -> V -> W) (k : K) (t : Tree.Avl (K \Product V)),
      Map.Avl.tree.find k (Tree.Avl.map (revalue g) t)
      = (g k) \map (Map.Avl.tree.find k t).
Proof.
  intros K E R O V W g k t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) h end by Tree.Avl.induction;
    try? [quod idem est].
  match &b with | introduction bk bv end.
  simpl.
  match (&k <=> &bk) with | Less | Equal | Greater end |- c.
  - ipso &IHl.
  - let proof e := modus aequans (Ordered.Law.comparison.equality.specification &k &bk), &c.
    leibniz &e in |- *.
    quod idem est.
  - ipso &IHr.
Qed.

End revaluation. (* Map.Avl.Annotated.Law.tree.revaluation *)

End tree. (* Map.Avl.Annotated.Law.tree *)

End Law1. (* Map.Avl.Annotated.Law *)
Import Law1.

(* Each annotation multiplied on the left by [f] at its key. *)
(* Map.Avl.Annotated.scale *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> \forall {A : \Universe}, (A -> A -> A) -> (K -> A) -> Avl K A -> Avl K A]
 *)
Definition scale
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {A : \Universe}
      (times : A -> A -> A) (f : K -> A) (m : Map.Avl K A) .
  match m with
  | Map.Avl.introduction t p =>
      Map.Avl.introduction
        (Tree.Avl.map (tree.revalue (\fun (k : K) (a : A) . times (f k) a)) t)
        (tree.revaluation.validity (\fun (k : K) (a : A) . times (f k) a) t p)
  end.

(* The sum of the annotations, in the order of the keys. *)
(* Map.Avl.Annotated.sum *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> \forall {A : \Universe}, (A -> A -> A) -> A -> Avl K A -> A]
 *)
Definition sum
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {A : \Universe}
      (plus : A -> A -> A) (zero : A) (m : Map.Avl K A) .
  Map.Avl.fold (\fun (acc : A) (_ : K) (a : A) . plus acc a) zero m.

(* [init] with [g k v] added at [h k] for each pair [k \product v] of [m]. *)
(* Map.Avl.Annotated.accumulate *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
 *   {A : \Universe}
 *   {K' : \Universe} {E' : Comparable K'} {R' : K' -> K' -> \Prop},
 *   Ordered R' -> (A -> A -> A) -> A -> (K -> K') -> (K -> V -> A) ->
 *   Avl K V -> Avl K' A -> Avl K' A]
 *)
Definition accumulate
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
    {A : \Universe}
      {K' : \Universe} {E' : Comparable K'} {R' : K' -> K' -> \Prop} {O' : Ordered R'}
      (plus : A -> A -> A) (zero : A) (h : K -> K') (g : K -> V -> A)
      (m : Map.Avl K V) (init : Map.Avl K' A) .
  Map.Avl.fold
    (\fun (acc : Map.Avl K' A) (k : K) (v : V) .
      Map.Avl.insert ((h k) \product (plus (annotation zero (h k) acc) (g k v))) acc)
    init m.

(* The pointwise sum of [m1] and [m2]. *)
(* Map.Avl.Annotated.add *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> \forall {A : \Universe}, (A -> A -> A) -> A -> Avl K A -> Avl K A -> Avl K A]
 *)
Definition add
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {A : \Universe}
      (plus : A -> A -> A) (zero : A)
      (m1 : Map.Avl K A) (m2 : Map.Avl K A) .
  accumulate plus zero (\fun (k : K) . k) (\right) m2 m1.

Module push. (* Map.Avl.Annotated.push *)

(* The annotations summed along [h]: [h k] receives the sum over every key
 * [k] that [h] sends there.
 *)
(* Map.Avl.Annotated.push.forward *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> \forall {A : \Universe}, (A -> A -> A) -> A ->
 *   \forall {K' : \Universe} {E' : Comparable K'} {R' : K' -> K' -> \Prop},
 *   Ordered R' -> (K -> K') -> Avl K A -> Avl K' A]
 *)
Definition forward
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {A : \Universe}
      (plus : A -> A -> A) (zero : A)
      {K' : \Universe} {E' : Comparable K'} {R' : K' -> K' -> \Prop} {O' : Ordered R'} (h : K -> K')
      (m : Map.Avl K A) .
  accumulate plus zero h (\right) m \empty.

End push. (* Map.Avl.Annotated.push *)

(* The product of the annotations of every two keys [k1] and [k2], summed at
 * [h k1 k2].
 *)
(* Map.Avl.Annotated.convolve *)
(* [\forall {K1 : \Universe} {E1 : Comparable K1} {R1 : K1 -> K1 -> \Prop} {O1 : Ordered R1}
 *   {K2 : \Universe}
 *   {E2 : Comparable K2} {R2 : K2 -> K2 -> \Prop},
 *   Ordered R2 -> \forall {A : \Universe}, (A -> A -> A) -> A -> (A -> A -> A) ->
 *   \forall {K' : \Universe} {E' : Comparable K'} {R' : K' -> K' -> \Prop},
 *   Ordered R' -> (K1 -> K2 -> K') -> Avl K1 A -> Avl K2 A -> Avl K' A]
 *)
Definition convolve
  := \fun {K1 : \Universe} {E1 : Comparable K1} {R1 : K1 -> K1 -> \Prop} {O1 : Ordered R1}
    {K2 : \Universe}
      {E2 : Comparable K2} {R2 : K2 -> K2 -> \Prop} {O2 : Ordered R2} {A : \Universe}
      (plus : A -> A -> A) (zero : A)
      (times : A -> A -> A) {K' : \Universe} {E' : Comparable K'} {R' : K' -> K' -> \Prop}
      {O' : Ordered R'}
      (h : K1 -> K2 -> K')
      (m1 : Map.Avl K1 A) (m2 : Map.Avl K2 A) .
  Map.Avl.fold
    (\fun (acc : Map.Avl K' A) (k1 : K1) (a : A) .
      accumulate plus zero (h k1) (\fun (_ : K2) (b : A) . times a b) m2 acc)
    \empty m1.

(* The pairs of [m] whose value is not [zero]; two coinciding maps have one normal form. *)
(* Map.Avl.Annotated.normalize *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> \forall {A : \Universe},
 *   Comparable A -> A -> Avl K A -> Avl K A]
 *)
Definition normalize
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {A : \Universe} {D : Comparable A} (zero : A)
      (m : Map.Avl K A) .
  (List.filter (\fun (p : K \Product A) . Support.test zero (\pi_2 p))
    (m \into \List[K \Product A])) \into Map.Avl K A.

Module test. (* Map.Avl.Annotated.test *)

(* Whether two maps coincide, decided on their normal forms. *)
(* Map.Avl.Annotated.test.coincident *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> \forall {A : \Universe},
 *   Comparable A -> A -> Avl K A -> Avl K A -> \Bool]
 *)
Definition coincident
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {A : \Universe} {D : Comparable A} (zero : A)
      (m1 : Map.Avl K A) (m2 : Map.Avl K A) .
  (normalize zero m1) == (normalize zero m2).

End test. (* Map.Avl.Annotated.test *)

Module Law2. (* Map.Avl.Annotated.Law *)

Module empty. (* Map.Avl.Annotated.Law.empty *)

(* Map.Avl.Annotated.Law.empty.annotation *)
Theorem annotation
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {A : \Universe}
      (zero : A) (k : K),
      annotation zero k \empty = zero.
Proof.
  intros K E R O A zero k.
  unfold annotation in |- *.
  leibniz (Map.Avl.Law.empty.search &A &k) in |- *.
  quod idem est.
Qed.

(* Map.Avl.Annotated.Law.empty.sum *)
Theorem sum
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {A : \Universe}
      (plus : A -> A -> A) (zero : A),
      sum plus zero ((\empty : Map.Avl K _)) = zero.
Proof.
  intros K E R O A plus zero.
  quod idem est.
Qed.

End empty. (* Map.Avl.Annotated.Law.empty *)

Module annotation. (* Map.Avl.Annotated.Law.annotation *)

(* Map.Avl.Annotated.Law.annotation.insertion *)
Theorem insertion
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {A : \Universe} (zero : A) (k : K) (a : A) (u : K) (m : Map.Avl K A),
      annotation zero u (Map.Avl.insert (k \product a) m)
      = Support.iverson (annotation zero u m) a (k == u).
Proof.
  intros K E R O A zero k a u m.
  match (&k == &u) with | true | false end |- c.
  - let proof e := modus aequans (Setoid.Decidable.reflection &k &u), &c.
    leibniz &e in |- *.
    unfold annotation in |- *.
    leibniz (Map.Avl.Law.insertion.retrieval &u &a &m) in |- *.
    quod idem est.
  - let proof n := modus aequans (Setoid.Decidable.Law.equality.refutation &k &u), &c.
    unfold annotation in |- *.
    leibniz
      (Map.Avl.Law.insertion.independence &u &k &a &m
        (\fun (e : &u = &k) . &n (Identity.symmetry e)))
      in |- *.
    quod idem est.
Qed.

(* The annotation at [u] as a sum over the pairs of [m]: only the pair whose
 * key is [u], if any, adds anything.
 *)
(* Map.Avl.Annotated.Law.annotation.expansion *)
Theorem expansion
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {A : \Universe} {plus : A -> A -> A} {zero : A} {M : Monoid plus zero}
      (u : K) (m : Map.Avl K A),
      annotation zero u m
      = List.fold.map plus zero
          (\fun (p : K \Product A) .
            Support.iverson zero (\pi_2 p) ((\pi_1 p) == u))
          (m \into \List[K \Product A]).
Proof.
  intros K E R O A plus zero M u m.
  let proof s := Map.Avl.Law.conversion.order &m.
  lemma ht
    : \forall (p : &K \Product &A),
        ((\pi_1 p) == &u) = true \Biconditional \pi_1 p = &u.
  {
    intro p.
    ipso (Setoid.Decidable.reflection (\pi_1 p) &u).
  }
  unfold annotation in |- *.
  match (Map.Avl.find &u &m) with | | v end |- f.
  - lemma none
      : \forall (p : &K \Product &A), (p \in (&m \into \List[&K \Product &A]))%list ->
          ((\pi_1 p) == &u) = false.
    {
      intros p cp.
      match &p with | introduction k v end.
      unfold \pi_1 in |- *.
      match (&k == &u) with | true | false end |- d; try? [quod idem est].
      let proof e := modus aequans (Setoid.Decidable.reflection &k &u), &d.
      leibniz &e in &cp.
      let proof found := modus aequans (Map.Avl.Law.conversion.retrieval &u &v &m), &cp.
      leibniz &f in &found.
      ex &found quodlibet.
    }
    let proof facto
      := Identity.symmetry
          (List.Law.folding.map.rejection
            (\fun (p : &K \Product &A) . ((\pi_1 p) == &u))
            \pi_2 (&m \into \List[&K \Product &A]) &none).
    ipso facto.
  - let proof cp := modus aequans (Map.Avl.Law.conversion.retrieval &u &v &m), &f.
    let proof facto
      := Identity.symmetry
          (List.Law.folding.map.selection \pi_1 &u
            (\fun (p : &K \Product &A) . ((\pi_1 p) == &u))
            \pi_2 (&m \into \List[&K \Product &A]) (&u \product &v) &ht &s &cp
            (Identity.reflexivity &u)).
    ipso facto.
Qed.

End annotation. (* Map.Avl.Annotated.Law.annotation *)

Module singleton. (* Map.Avl.Annotated.Law.singleton *)

(* Map.Avl.Annotated.Law.singleton.specification *)
Theorem specification
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {A : \Universe} (zero : A) (k : K) (a : A) (u : K),
      annotation zero u (singleton k a) = Support.iverson zero a (k == u).
Proof.
  intros K E R O A zero k a u.
  unfold singleton in |- *.
  leibniz (annotation.insertion &zero &k &a &u \empty) in |- *.
  leibniz (empty.annotation &zero &u) in |- *.
  quod idem est.
Qed.

End singleton. (* Map.Avl.Annotated.Law.singleton *)

Module membership. (* Map.Avl.Annotated.Law.membership *)

(* Map.Avl.Annotated.Law.membership.insertion *)
Theorem insertion
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {A : \Universe} (j : K) (k : K) (a : A) (m : Map.Avl K A),
      j = k \Disjunction Map.Avl.test.member j m = true ->
      Map.Avl.test.member j (Map.Avl.insert (k \product a) m) = true.
Proof.
  intros K E R O A j k a m h.
  unfold Map.Avl.test.member in |- *.
  match (&j == &k) with | true | false end |- c.
  - let proof e := modus aequans (Setoid.Decidable.reflection &j &k), &c.
    leibniz &e in |- *.
    leibniz (Map.Avl.Law.insertion.retrieval &k &a &m) in |- *.
    quod idem est.
  - let proof n := modus aequans (Setoid.Decidable.Law.equality.refutation &j &k), &c.
    leibniz (Map.Avl.Law.insertion.independence &j &k &a &m &n) in |- *.
    match &h with | e | p end.
    + ex (&n &e) quodlibet.
    + unfold Map.Avl.test.member in &p.
      ipso &p.
Qed.

(* Map.Avl.Annotated.Law.membership.scaling *)
Theorem scaling
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {A : \Universe} (times : A -> A -> A) (f : K -> A) (k : K) (m : Map.Avl K A),
      Map.Avl.test.member k (scale times f m) = Map.Avl.test.member k m.
Proof.
  intros K E R O A times f k m.
  match &m with | introduction t p end.
  unfold Map.Avl.test.member, Map.Avl.find, scale in |- *.
  leibniz
    -> (Map.Avl.Law.conversion.into.avl.computation &t &p),
    -> (Map.Avl.Law.conversion.into.avl.computation
      (Tree.Avl.map (tree.revalue (\fun (k0 : &K) (a : &A) . &times (&f k0) a)) &t)
      (tree.revaluation.validity (\fun (k0 : &K) (a : &A) . &times (&f k0) a) &t &p))
    in |- *.
  leibniz
    (tree.revaluation.search (\fun (k0 : &K) (a : &A) . &times (&f k0) a) &k &t)
    in |- *.
  match (Map.Avl.tree.find &k &t) with | | a end; quod idem est.
Qed.

(* Map.Avl.Annotated.Law.membership.accumulation *)
Theorem accumulation
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      {A : \Universe}
      {K' : \Universe} {E' : Comparable K'} {R' : K' -> K' -> \Prop}
      {O' : Ordered R'} (plus : A -> A -> A) (zero : A) (h : K -> K') (g : K -> V -> A)
      (m : Map.Avl K V) (init : Map.Avl K' A)
      (u : K'),
      Map.Avl.test.member u init = true
      \Disjunction (\forsome (p : K \Product V),
                      (p \in (m \into \List[K \Product V]))%list \Conjunction h (\pi_1 p) = u) ->
      Map.Avl.test.member u (accumulate plus zero h g m init) = true.
Proof.
  intros K E R O V A K' E' R' O' plus zero h g m init u hu.
  lemma kept
    : \forall (l : \List[&K \Product &V]) (acc : Map.Avl &K' &A),
        Map.Avl.test.member &u acc = true ->
        Map.Avl.test.member &u
          (List.fold.left
            (\fun (acc0 : Map.Avl &K' &A) (p : &K \Product &V) .
              Map.Avl.insert ((&h (\pi_1 p)) \product (&plus (annotation &zero (&h (\pi_1 p)) acc0)
                  (&g (\pi_1 p) (\pi_2 p))))
                acc0)
            acc l)
        = true.
  {
    intro l.
    match &l with | | p l' by IH end by List.induction.
    - ut supra.
    - intros acc c.
      let proof facto
        := &IH
            (Map.Avl.insert ((&h (\pi_1 &p)) \product (&plus (annotation &zero (&h (\pi_1 &p)) acc)
                (&g (\pi_1 &p) (\pi_2 &p))))
              acc)
            (membership.insertion &u (&h (\pi_1 &p))
              (&plus (annotation &zero (&h (\pi_1 &p)) acc)
                (&g (\pi_1 &p) (\pi_2 &p)))
              acc (_ \disj &c)).
      ipso facto.
  }
  lemma added
    : \forall (l : \List[&K \Product &V]) (acc : Map.Avl &K' &A),
        (\forsome (p : &K \Product &V), (p \in l)%list \Conjunction &h (\pi_1 p) = &u) ->
        Map.Avl.test.member &u
          (List.fold.left
            (\fun (acc0 : Map.Avl &K' &A) (p : &K \Product &V) .
              Map.Avl.insert ((&h (\pi_1 p)) \product (&plus (annotation &zero (&h (\pi_1 p)) acc0)
                  (&g (\pi_1 p) (\pi_2 p))))
                acc0)
            acc l)
        = true.
  {
    intro l.
    match &l with | | q l' by IH end by List.induction.
    - intros acc w.
      match &w with | p pw end.
      match &pw with | c _ end.
      ex &c quodlibet.
    - intros acc w.
      match &w with | p pw end.
      match &pw with | c e end.
      simpl &c.
      match &c with | pq | pl end.
      + leibniz &pq in &e.
        let proof facto
          := &kept &l'
              (Map.Avl.insert ((&h (\pi_1 &q)) \product
                (&plus (annotation &zero (&h (\pi_1 &q)) acc)
                  (&g (\pi_1 &q) (\pi_2 &q))))
                acc)
              (membership.insertion &u (&h (\pi_1 &q))
                (&plus (annotation &zero (&h (\pi_1 &q)) acc)
                  (&g (\pi_1 &q) (\pi_2 &q)))
                acc ((Identity.symmetry &e) \disj _)).
        ipso facto.
      + lemma w'
          : \forsome (p0 : &K \Product &V), (p0 \in &l')%list \Conjunction &h (\pi_1 p0) = &u.
        {
          exists &p.
          conj &pl, &e.
        }
        let proof facto
          := &IH
              (Map.Avl.insert ((&h (\pi_1 &q)) \product
                (&plus (annotation &zero (&h (\pi_1 &q)) acc)
                  (&g (\pi_1 &q) (\pi_2 &q))))
                acc)
              &w'.
        ipso facto.
  }
  match &hu with | c | w end.
  - ipso (&kept (&m \into \List[&K \Product &V]) &init &c).
  - ipso (&added (&m \into \List[&K \Product &V]) &init &w).
Qed.

(* Map.Avl.Annotated.Law.membership.addition *)
Theorem addition
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {A : \Universe} (plus : A -> A -> A) (zero : A) (m1 : Map.Avl K A)
      (m2 : Map.Avl K A) (k : K),
      Map.Avl.test.member k m1 = true \Disjunction Map.Avl.test.member k m2 = true ->
      Map.Avl.test.member k (add plus zero m1 m2) = true.
Proof.
  intros K E R O A plus zero m1 m2 k h.
  match &h with | c1 | c2 end.
  - let proof facto
      := membership.accumulation &plus &zero (\fun (j : &K) . j) (\right)
          &m2 &m1 &k (&c1 \disj _).
    ipso facto.
  - unfold Map.Avl.test.member in &c2.
    match (Map.Avl.find &k &m2) with | | v end |- f; try? [quod est absurdum].
    let proof cp := modus aequans (Map.Avl.Law.conversion.retrieval &k &v &m2), &f.
    lemma w
      : \forsome (p : &K \Product &A),
          (p \in (&m2 \into \List[&K \Product &A]))%list
          \Conjunction (\fun (j : &K) . j) (\pi_1 p) = &k.
    {
      exists (&k \product &v).
      ipso (&cp \conj (Identity.reflexivity &k)).
    }
    let proof facto
      := membership.accumulation &plus &zero (\fun (j : &K) . j) (\right)
          &m2 &m1 &k (_ \disj &w).
    ipso facto.
Qed.

End membership. (* Map.Avl.Annotated.Law.membership *)

Module scaling. (* Map.Avl.Annotated.Law.scaling *)

(* Map.Avl.Annotated.Law.scaling.specification *)
Theorem specification
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {A : \Universe} {plus : A -> A -> A} {zero : A} {times : A -> A -> A} {one : A}
      {S : Semi.Ring plus zero times one} (f : K -> A) (k : K) (m : Map.Avl K A),
      annotation zero k (scale times f m) = times (f k) (annotation zero k m).
Proof.
  intros K E R O A plus zero times one S f k m.
  match &m with | introduction t p end.
  unfold annotation, scale, Map.Avl.find in |- *.
  leibniz
    -> (Map.Avl.Law.conversion.into.avl.computation &t &p),
    -> (Map.Avl.Law.conversion.into.avl.computation
      (Tree.Avl.map (tree.revalue (\fun (k0 : &K) (a : &A) . &times (&f k0) a)) &t)
      (tree.revaluation.validity (\fun (k0 : &K) (a : &A) . &times (&f k0) a) &t &p))
    in |- *.
  leibniz
    (tree.revaluation.search (\fun (k0 : &K) (a : &A) . &times (&f k0) a) &k &t)
    in |- *.
  match (Map.Avl.tree.find &k &t) with | | a end; try? [quod idem est].
  simpl.
  match (Annihilative.annihilativity (&f &k)) with | _ r end.
  ipso &r.
Qed.

(* Map.Avl.Annotated.Law.scaling.congruence *)
Theorem congruence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {A : \Universe} {plus : A -> A -> A} {zero : A} {times : A -> A -> A} {one : A}
      {S : Semi.Ring plus zero times one} (f : K -> A) (m1 : Map.Avl K A)
      (m2 : Map.Avl K A),
      Coincident zero m1 m2 -> Coincident zero (scale times f m1) (scale times f m2).
Proof.
  intros K E R O A plus zero times one S f m1 m2 h.
  unfold Coincident in &h |- *.
  intro k.
  leibniz
    -> (scaling.specification &f &k &m1),
    -> (scaling.specification &f &k &m2),
    -> (&h &k)
    in |- *.
  quod idem est.
Qed.

(* Map.Avl.Annotated.Law.scaling.extensionality *)
Theorem extensionality
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {A : \Universe} {plus : A -> A -> A} {zero : A} {times : A -> A -> A} {one : A}
      {S : Semi.Ring plus zero times one} (f : K -> A) (g : K -> A) (m : Map.Avl K A),
      (\forall (k : K), f k = g k \Disjunction annotation zero k m = zero) ->
      Coincident zero (scale times f m) (scale times g m).
Proof.
  intros K E R O A plus zero times one S f g m h.
  unfold Coincident in |- *.
  intro k.
  leibniz
    -> (scaling.specification &f &k &m),
    -> (scaling.specification &g &k &m)
    in |- *.
  match (&h &k) with | e | z end.
  - leibniz &e in |- *.
    quod idem est.
  - match (Annihilative.annihilativity (&f &k)) with | _ zf end.
    match (Annihilative.annihilativity (&g &k)) with | _ zg end.
    leibniz
      -> &z,
      -> &zf,
      -> &zg
      in |- *.
    quod idem est.
Qed.

(* Map.Avl.Annotated.Law.scaling.conversion *)
Theorem conversion
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {A : \Universe}
      (times : A -> A -> A) (f : K -> A)
      (m : Map.Avl K A),
      (scale times f m) \into \List[K \Product A]
      = (tree.revalue (\fun (k : K) (a : A) . times (f k) a))
          \map (m \into \List[K \Product A]).
Proof.
  intros K E R O A times f m.
  match &m with | introduction t p end.
  unfold scale in |- *.
  leibniz
    -> (Map.Avl.Law.conversion.into.list.computation
      (Map.Avl.introduction
        (Tree.Avl.map (tree.revalue (\fun (k : &K) (a : &A) . &times (&f k) a)) &t)
        (tree.revaluation.validity (\fun (k : &K) (a : &A) . &times (&f k) a) &t &p))),
    -> (Map.Avl.Law.conversion.into.list.computation (Map.Avl.introduction &t &p)),
    -> (Map.Avl.Law.conversion.into.avl.computation &t &p),
    -> (Map.Avl.Law.conversion.into.avl.computation
      (Tree.Avl.map (tree.revalue (\fun (k : &K) (a : &A) . &times (&f k) a)) &t)
      (tree.revaluation.validity (\fun (k : &K) (a : &A) . &times (&f k) a) &t &p))
    in |- *.
  leibniz
    -> (Tree.Avl.Law.mapping.commutation.conversion.tree
      (tree.revalue (\fun (k : &K) (a : &A) . &times (&f k) a)) &t),
    -> (Tree.Binary.Law.conversion.mapping
      (tree.revalue (\fun (k : &K) (a : &A) . &times (&f k) a)) (&t \into Tree.Binary (&K \Product &A)))
    in |- *.
  quod idem est.
Qed.

End scaling. (* Map.Avl.Annotated.Law.scaling *)

Module accumulation. (* Map.Avl.Annotated.Law.accumulation *)

(* Map.Avl.Annotated.Law.accumulation.specification *)
Theorem specification
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      {A : \Universe}
      {K' : \Universe} {E' : Comparable K'} {R' : K' -> K' -> \Prop}
      {O' : Ordered R'} {plus : A -> A -> A} {zero : A} {M : Monoid plus zero}
      (h : K -> K') (g : K -> V -> A) (m : Map.Avl K V) (init : Map.Avl K' A)
      (u : K'),
      annotation zero u (accumulate plus zero h g m init)
      = plus (annotation zero u init)
          (List.fold.map plus zero
            (\fun (p : K \Product V) .
              Support.iverson zero (g (\pi_1 p) (\pi_2 p))
                ((h (\pi_1 p)) == u))
            (m \into \List[K \Product V])).
Proof.
  intros K E R O V A K' E' R' O' plus zero M h g m init u.
  lemma step
    : \forall (acc : Map.Avl &K' &A) (k : &K) (v : &V),
        annotation &zero &u
          (Map.Avl.insert ((&h k) \product (&plus (annotation &zero (&h k) acc) (&g k v))) acc)
        = &plus (annotation &zero &u acc)
            (Support.iverson &zero (&g k v) ((&h k) == &u)).
  {
    intros acc k v.
    leibniz
      (annotation.insertion &zero (&h k) (&plus (annotation &zero (&h k) acc) (&g k v)) &u acc)
      in |- *.
    match ((&h k) == &u) with | true | false end |- c.
    - let proof e := modus aequans (Setoid.Decidable.reflection (&h k) &u), &c.
      simpl.
      leibniz &e in |- *.
      quod idem est.
    - apply \delta-reduction Support.iverson to |- *.
      apply \beta-reduction to |- *.
      apply \iota-reduction to |- *.
      match (Monoid.identity (annotation &zero &u acc)) with | _ r end.
      ipso &r.
  }
  lemma general
    : \forall (l : \List[&K \Product &V]) (acc : Map.Avl &K' &A),
        annotation &zero &u
          (List.fold.left
            (\fun (acc0 : Map.Avl &K' &A) (p : &K \Product &V) .
              Map.Avl.insert ((&h (\pi_1 p)) \product (&plus (annotation &zero (&h (\pi_1 p)) acc0)
                  (&g (\pi_1 p) (\pi_2 p))))
                acc0)
            acc l)
        = &plus (annotation &zero &u acc)
            (List.fold.map &plus &zero
              (\fun (p : &K \Product &V) .
                Support.iverson &zero (&g (\pi_1 p) (\pi_2 p))
                  ((&h (\pi_1 p)) == &u))
              l).
  {
    intro l.
    match &l with | | p l' by IH end by List.induction.
    - intro acc.
      simpl.
      match (Monoid.identity (annotation &zero &u acc)) with | _ r end.
      ipso &r.
    - intro acc.
      let proof i
        := &IH
            (Map.Avl.insert ((&h (\pi_1 &p)) \product (&plus (annotation &zero (&h (\pi_1 &p)) acc)
                (&g (\pi_1 &p) (\pi_2 &p))))
              acc).
      leibniz (&step acc (\pi_1 &p) (\pi_2 &p)) in &i.
      leibniz
        (List.Law.folding.map.case.recurrence &plus &zero
          (\fun (p : &K \Product &V) .
            Support.iverson &zero (&g (\pi_1 p) (\pi_2 p)) ((&h (\pi_1 p)) == &u))
          &p &l')
        in |- *.
      ipso (Identity.transitivity &i (Associative.associativity _ _ _)).
  }
  ipso (&general (&m \into \List[&K \Product &V]) &init).
Qed.

(* In a list ordered by its keys, the head's key is below every later key. *)
(* Map.Avl.Annotated.Law.accumulation.ordering *)
#[local]
Lemma ordering
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} {V : \Universe} (p : K \Product V) (l : \List[K \Product V])
      (q : K \Product V),
      List.Sorted
        (\fun (a : K \Product V) (b : K \Product V) .
          ((\pi_1 a) \precedes (\pi_1 b)))
        (p :: l)%list ->
      (q \in l)%list -> R (\pi_1 p) (\pi_1 q).
Proof.
  intros K E R O V p l q s c.
  match &s with | a _ end.
  let proof r
    := modus aequans
        (List.Law.quantification.all.specification
          (\fun (b : &K \Product &V) .
            ((\pi_1 &p) \precedes (\pi_1 b)) = true)
          &l),
        &a.
  let proof facto
    := modus aequans (Ordered.reflection (\pi_1 &p) (\pi_1 &q)),
        (&r &q &c).
  ipso facto.
Qed.

(* A key below the head's key of a list ordered by its keys is no key of it. *)
(* Map.Avl.Annotated.Law.accumulation.absence *)
#[local]
Lemma absence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} {V : \Universe} (k : K) (p : K \Product V) (l : \List[K \Product V]),
      List.Sorted
        (\fun (a : K \Product V) (b : K \Product V) .
          ((\pi_1 a) \precedes (\pi_1 b)))
        (p :: l)%list ->
      R k (\pi_1 p) ->
      \forall (w : V), \neg ((k \product w) \in (p :: l)%list)%list.
Proof.
  intros K E R O V k p l s below w.
  intro c.
  match &c with | same | later end.
  - leibniz (symm &same) in &below.
    ex (Ordered.irreflexivity &k &below) quodlibet.
  - let proof above := accumulation.ordering &p &l (&k \product &w) &s &later.
    ex
      (Ordered.irreflexivity &k
        (Ordered.transitivity &k (\pi_1 &p) &k &below &above))
      quodlibet.
Qed.

(* A pair whose value [f] sends to [zero] adds nothing to the sum. *)
(* Map.Avl.Annotated.Law.accumulation.dropping *)
#[local]
Lemma dropping
  : \forall {X : \Universe} {A : \Universe} {plus : A -> A -> A} {zero : A} {M : Monoid plus zero}
      (f : X -> A) (x : X) (l : \List[X]),
      f x = zero -> List.fold.map plus zero f (x :: l)%list = List.fold.map plus zero f l.
Proof.
  intros X A plus zero M f x l e.
  lemma step
    : List.fold.map &plus &zero &f (&x :: &l)%list
      = &plus (&f &x) (List.fold.map &plus &zero &f &l).
  {
    ipso (List.Law.folding.map.case.recurrence &plus &zero &f &x &l).
  }
  leibniz
    -> &step,
    -> &e
    in |- *.
  match (Monoid.identity (List.fold.map &plus &zero &f &l)) with | left _ end.
  ipso &left.
Qed.

(* Two lists ordered by their keys, that agree on every key they share and hold
 * [zeroV] at every key only one of them holds, have the same sum under an [f]
 * that sends [zeroV] to [zero].
 *)
(* Map.Avl.Annotated.Law.accumulation.merging *)
#[local]
Lemma merging
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} {V : \Universe} (zeroV : V) {A : \Universe} {plus : A -> A -> A} {zero : A}
      {M : Monoid plus zero} (f : K \Product V -> A) (l1 : \List[K \Product V])
      (l2 : \List[K \Product V]),
      (\forall (k : K), f (k \product zeroV) = zero) ->
      List.Sorted
        (\fun (a : K \Product V) (b : K \Product V) .
          ((\pi_1 a) \precedes (\pi_1 b)))
        l1 ->
      List.Sorted
        (\fun (a : K \Product V) (b : K \Product V) .
          ((\pi_1 a) \precedes (\pi_1 b)))
        l2 ->
      (\forall (k : K) (v1 : V) (v2 : V),
        ((k \product v1) \in l1)%list ->
        ((k \product v2) \in l2)%list -> v1 = v2) ->
      (\forall (k : K) (v : V),
        ((k \product v) \in l1)%list ->
        (\forall (w : V), \neg ((k \product w) \in l2)%list) -> v = zeroV) ->
      (\forall (k : K) (v : V),
        ((k \product v) \in l2)%list ->
        (\forall (w : V), \neg ((k \product w) \in l1)%list) -> v = zeroV) ->
      List.fold.map plus zero f l1 = List.fold.map plus zero f l2.
Proof.
  intros K E R O V zeroV A plus zero M f l1.
  match &l1 with | | p1 l1' by IH1 end by List.induction.
  - intro l2.
    match &l2 with | | p2 l2' by IH2 end by List.induction.
    + intros z s1 s2 h1 h2 h3.
      quod idem est.
    + intros z s1 s2 h1 h2 h3.
      match &p2 with | introduction k2 v2 end.
      lemma none
        : \forall (w : &V),
            \neg ((&k2 \product w) \in @List.Nil (&K \Product &V))%list.
      {
        quod est absurdum.
      }
      let proof v0 := &h3 &k2 &v2 ((refl _) \disj _) &none.
      leibniz &v0 in |- *.
      leibniz (accumulation.dropping &f (&k2 \product &zeroV) &l2' (&z &k2)) in |- *.
      match &s2 with | _ s2' end.
      lemma h1'
        : \forall (k : &K) (a : &V) (b : &V),
            ((k \product a) \in @List.Nil (&K \Product &V))%list ->
            ((k \product b) \in &l2')%list -> a = b.
      {
        quod est absurdum.
      }
      lemma h2'
        : \forall (k : &K) (v : &V),
            ((k \product v) \in @List.Nil (&K \Product &V))%list ->
            (\forall (w : &V), \neg ((k \product w) \in &l2')%list) ->
            v = &zeroV.
      {
        quod est absurdum.
      }
      lemma h3'
        : \forall (k : &K) (v : &V),
            ((k \product v) \in &l2')%list ->
            (\forall (w : &V),
              \neg ((k \product w) \in @List.Nil (&K \Product &V))%list) ->
            v = &zeroV.
      {
        intros k v cb n.
        ipso (&h3 k v (_ \disj &cb) &n).
      }
      ipso (&IH2 &z &s1 &s2' &h1' &h2' &h3').
  - intro l2.
    match &p1 with | introduction k1 v1 end.
    match &l2 with | | p2 l2' by IH2 end by List.induction.
    + intros z s1 s2 h1 h2 h3.
      lemma none
        : \forall (w : &V),
            \neg ((&k1 \product w) \in @List.Nil (&K \Product &V))%list.
      {
        quod est absurdum.
      }
      let proof v0 := &h2 &k1 &v1 ((refl _) \disj _) &none.
      leibniz &v0 in |- *.
      leibniz (accumulation.dropping &f (&k1 \product &zeroV) &l1' (&z &k1)) in |- *.
      match &s1 with | _ s1' end.
      lemma h1'
        : \forall (k : &K) (a : &V) (b : &V),
            ((k \product a) \in &l1')%list ->
            ((k \product b) \in @List.Nil (&K \Product &V))%list -> a = b.
      {
        quod est absurdum.
      }
      lemma h2'
        : \forall (k : &K) (v : &V),
            ((k \product v) \in &l1')%list ->
            (\forall (w : &V),
              \neg ((k \product w) \in @List.Nil (&K \Product &V))%list) ->
            v = &zeroV.
      {
        intros k v ca n.
        ipso (&h2 k v (_ \disj &ca) &n).
      }
      lemma h3'
        : \forall (k : &K) (v : &V),
            ((k \product v) \in @List.Nil (&K \Product &V))%list ->
            (\forall (w : &V), \neg ((k \product w) \in &l1')%list) ->
            v = &zeroV.
      {
        quod est absurdum.
      }
      ipso (&IH1 List.Nil &z &s1' &s2 &h1' &h2' &h3').
    + intros z s1 s2 h1 h2 h3.
      match &p2 with | introduction k2 v2 end.
      let proof s1c := &s1.
      match &s1c with | _ s1' end.
      let proof s2c := &s2.
      match &s2c with | _ s2' end.
      match (&k1 <=> &k2) with | Less | Equal | Greater end |- c.
      * let proof below := modus aequans (Ordered.Law.comparison.strict.specification &k1 &k2), &c.
        let proof miss
          := accumulation.absence &k1 (&k2 \product &v2) &l2' &s2 &below.
        let proof v0 := &h2 &k1 &v1 ((refl _) \disj _) &miss.
        leibniz &v0 in |- *.
        leibniz (accumulation.dropping &f (&k1 \product &zeroV) &l1' (&z &k1)) in |- *.
        lemma h1'
          : \forall (k : &K) (a : &V) (b : &V),
              ((k \product a) \in &l1')%list ->
              ((k \product b) \in ((&k2 \product &v2) :: &l2')%list)%list ->
              a = b.
        {
          intros k a b ca cb.
          ipso (&h1 k a b (_ \disj &ca) &cb).
        }
        lemma h2'
          : \forall (k : &K) (v : &V),
              ((k \product v) \in &l1')%list ->
              (\forall (w : &V),
                \neg ((k \product w)
                  \in ((&k2 \product &v2) :: &l2')%list)%list) ->
              v = &zeroV.
        {
          intros k v ca n.
          ipso (&h2 k v (_ \disj &ca) &n).
        }
        lemma h3'
          : \forall (k : &K) (v : &V),
              ((k \product v) \in ((&k2 \product &v2) :: &l2')%list)%list ->
              (\forall (w : &V), \neg ((k \product w) \in &l1')%list) ->
              v = &zeroV.
        {
          intros k v cb n.
          lemma n'
            : \forall (w : &V),
                \neg ((k \product w) \in ((&k1 \product &v1) :: &l1')%list)%list.
          {
            intro w.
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
          := &IH1 ((&k2 \product &v2) :: &l2')%list &z &s1' &s2 &h1' &h2' &h3'.
        ipso facto.
      * let proof same := modus aequans (Ordered.Law.comparison.equality.specification &k1 &k2), &c.
        leibniz (symm &same) in &s2, &h1, &h2, &h3 |- *.
        let proof vv := &h1 &k1 &v1 &v2 ((refl _) \disj _) ((refl _) \disj _).
        leibniz (symm &vv) in &s2, &h1, &h2, &h3 |- *.
        lemma step1
          : List.fold.map &plus &zero &f ((&k1 \product &v1) :: &l1')%list
            = &plus (&f (&k1 \product &v1)) (List.fold.map &plus &zero &f &l1').
        {
          ipso (List.Law.folding.map.case.recurrence &plus &zero &f (&k1 \product &v1) &l1').
        }
        lemma step2
          : List.fold.map &plus &zero &f ((&k1 \product &v1) :: &l2')%list
            = &plus (&f (&k1 \product &v1)) (List.fold.map &plus &zero &f &l2').
        {
          ipso (List.Law.folding.map.case.recurrence &plus &zero &f (&k1 \product &v1) &l2').
        }
        leibniz
          -> &step1,
          -> &step2
          in |- *.
        lemma h1'
          : \forall (k : &K) (a : &V) (b : &V),
              ((k \product a) \in &l1')%list ->
              ((k \product b) \in &l2')%list -> a = b.
        {
          intros k a b ca cb.
          ipso (&h1 k a b (_ \disj &ca) (_ \disj &cb)).
        }
        lemma h2'
          : \forall (k : &K) (v : &V),
              ((k \product v) \in &l1')%list ->
              (\forall (w : &V), \neg ((k \product w) \in &l2')%list) ->
              v = &zeroV.
        {
          intros k v ca n.
          lemma n'
            : \forall (w : &V),
                \neg ((k \product w) \in ((&k1 \product &v1) :: &l2')%list)%list.
          {
            intro w.
            intro cb.
            match &cb with | same' | later end.
            - match (Product.Law.introduction.injectivity &same') with | kk _ end.
              let proof above
                := accumulation.ordering (&k1 \product &v1) &l1'
                    (k \product &v) &s1 &ca.
              leibniz &kk in &above.
              ex (Ordered.irreflexivity &k1 &above) quodlibet.
            - ex (&n &w &later) quodlibet.
          }
          ipso (&h2 k v (_ \disj &ca) &n').
        }
        lemma h3'
          : \forall (k : &K) (v : &V),
              ((k \product v) \in &l2')%list ->
              (\forall (w : &V), \neg ((k \product w) \in &l1')%list) ->
              v = &zeroV.
        {
          intros k v cb n.
          lemma n'
            : \forall (w : &V),
                \neg ((k \product w) \in ((&k1 \product &v1) :: &l1')%list)%list.
          {
            intro w.
            intro ca.
            match &ca with | same' | later end.
            - match (Product.Law.introduction.injectivity &same') with | kk _ end.
              let proof above
                := accumulation.ordering (&k1 \product &v1) &l2'
                    (k \product &v) &s2 &cb.
              leibniz &kk in &above.
              ex (Ordered.irreflexivity &k1 &above) quodlibet.
            - ex (&n &w &later) quodlibet.
          }
          ipso (&h3 k v (_ \disj &cb) &n').
        }
        leibniz (&IH1 &l2' &z &s1' &s2' &h1' &h2' &h3') in |- *.
        quod idem est.
      * let proof above
          := modus aequans (Ordered.Law.comparison.strict.transposition.specification &k1 &k2), &c.
        let proof miss
          := accumulation.absence &k2 (&k1 \product &v1) &l1' &s1 &above.
        let proof v0 := &h3 &k2 &v2 ((refl _) \disj _) &miss.
        leibniz &v0 in |- *.
        leibniz (accumulation.dropping &f (&k2 \product &zeroV) &l2' (&z &k2)) in |- *.
        lemma h1'
          : \forall (k : &K) (a : &V) (b : &V),
              ((k \product a) \in ((&k1 \product &v1) :: &l1')%list)%list ->
              ((k \product b) \in &l2')%list -> a = b.
        {
          intros k a b ca cb.
          ipso (&h1 k a b &ca (_ \disj &cb)).
        }
        lemma h2'
          : \forall (k : &K) (v : &V),
              ((k \product v) \in ((&k1 \product &v1) :: &l1')%list)%list ->
              (\forall (w : &V), \neg ((k \product w) \in &l2')%list) ->
              v = &zeroV.
        {
          intros k v ca n.
          lemma n'
            : \forall (w : &V),
                \neg ((k \product w) \in ((&k2 \product &v2) :: &l2')%list)%list.
          {
            intro w.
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
          : \forall (k : &K) (v : &V),
              ((k \product v) \in &l2')%list ->
              (\forall (w : &V),
                \neg ((k \product w)
                  \in ((&k1 \product &v1) :: &l1')%list)%list) ->
              v = &zeroV.
        {
          intros k v cb n.
          ipso (&h3 k v (_ \disj &cb) &n).
        }
        ipso (&IH2 &z &s1 &s2' &h1' &h2' &h3').
Qed.

(* A key is annotated with the value of its pair in [m]. *)
(* Map.Avl.Annotated.Law.accumulation.retrieval *)
#[local]
Lemma retrieval
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} {V : \Universe} (zeroV : V) (m : Map.Avl K V) (k : K) (v : V),
      ((k \product v) \in (m \into \List[K \Product V]))%list ->
      annotation zeroV k m = v.
Proof.
  intros K E R O V zeroV m k v c.
  unfold annotation in |- *.
  leibniz (modus aequans (Map.Avl.Law.conversion.retrieval &k &v &m), &c) in |- *.
  quod idem est.
Qed.

(* A key with no pair in [m] is annotated [zeroV]. *)
(* Map.Avl.Annotated.Law.accumulation.vacancy *)
#[local]
Lemma vacancy
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} {V : \Universe} (zeroV : V) (m : Map.Avl K V) (k : K),
      (\forall (w : V),
        \neg ((k \product w) \in (m \into \List[K \Product V]))%list) ->
      annotation zeroV k m = zeroV.
Proof.
  intros K E R O V zeroV m k n.
  unfold annotation in |- *.
  match (Map.Avl.find &k &m) with | | w end |- f; try? [quod idem est].
  ex (&n &w (modus aequans (Map.Avl.Law.conversion.retrieval &k &w &m), &f)) quodlibet.
Qed.

(* Pairing each key of a sorted list with a value keeps the list sorted by its
 * keys.
 *)
(* Map.Avl.Annotated.Law.accumulation.pairing *)
#[local]
Lemma pairing
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (a : K -> V) (L : \List[K]),
      List.Sorted (\precedes) L ->
      List.Sorted
        (\fun (p : K \Product V) (q : K \Product V) .
          ((\pi_1 p) \precedes (\pi_1 q)))
        ((\fun (k : K) . (k \product (a k))) \map L).
Proof.
  intros K E R O V a L.
  lemma all
    : \forall (x : &K) (l : \List[&K]),
        List.All (\fun (b : &K) . (x \precedes b) = true) l ->
        List.All
          (\fun (q : &K \Product &V) . (x \precedes (\pi_1 q)) = true)
          ((\fun (k : &K) . (k \product (&a k))) \map l).
  {
    intros x l.
    match &l with | | y l' by IH end by List.induction.
    - intro h.
      ipso \verum.
    - intro h.
      match &h with | hy hl end.
      unfold (_ \map _), List.List_functor in |- *.
      leibniz (List.Law.mapping.case.recurrence (\fun (k : &K) . (k \product (&a k))) &y &l') in |- *.
      ipso (&hy \conj (&IH &hl)).
  }
  match &L with | | x L' by IH end by List.induction.
  - intro s.
    ipso \verum.
  - intro s.
    match &s with | hx sL' end.
    unfold (_ \map _), List.List_functor in |- *.
    leibniz (List.Law.mapping.case.recurrence (\fun (k : &K) . (k \product (&a k))) &x &L') in |- *.
    ipso ((&all &x &L' &hx) \conj (&IH &sL')).
Qed.

(* Coinciding maps have one sum over their pairs under an [f] that sends [zeroV] to [zero]. *)
(* Map.Avl.Annotated.Law.accumulation.coincidence *)
#[local]
Lemma coincidence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} {V : \Universe} (zeroV : V) {A : \Universe} {plus : A -> A -> A} {zero : A}
      {M : Monoid plus zero} (f : K \Product V -> A) (m1 : Map.Avl K V)
      (m2 : Map.Avl K V),
      (\forall (k : K), f (k \product zeroV) = zero) ->
      Coincident zeroV m1 m2 ->
      List.fold.map plus zero f (m1 \into \List[K \Product V])
      = List.fold.map plus zero f (m2 \into \List[K \Product V]).
Proof.
  intros K E R O V zeroV A plus zero M f m1 m2 z e.
  unfold Coincident in &e.
  let proof value := accumulation.retrieval (K := &K) &zeroV.
  let proof vacancy := accumulation.vacancy (K := &K) &zeroV.
  lemma h1
    : \forall (k : &K) (a : &V) (b : &V),
        ((k \product a) \in (&m1 \into \List[&K \Product &V]))%list ->
        ((k \product b) \in (&m2 \into \List[&K \Product &V]))%list -> a = b.
  {
    intros k a b ca cb.
    leibniz
      <- (&value &m1 k a &ca),
      <- (&value &m2 k b &cb)
      in |- *.
    ipso (&e k).
  }
  lemma h2
    : \forall (k : &K) (v : &V),
        ((k \product v) \in (&m1 \into \List[&K \Product &V]))%list ->
        (\forall (w : &V),
          \neg ((k \product w) \in (&m2 \into \List[&K \Product &V]))%list) ->
        v = &zeroV.
  {
    intros k v ca n.
    leibniz?
      (&value &m1 k v &ca),
      (&e k)
      in |- *.
    ipso (&vacancy &m2 k &n).
  }
  lemma h3
    : \forall (k : &K) (v : &V),
        ((k \product v) \in (&m2 \into \List[&K \Product &V]))%list ->
        (\forall (w : &V),
          \neg ((k \product w) \in (&m1 \into \List[&K \Product &V]))%list) ->
        v = &zeroV.
  {
    intros k v cb n.
    leibniz
      <- (&value &m2 k v &cb),
      <- (&e k)
      in |- *.
    ipso (&vacancy &m1 k &n).
  }
  let proof facto
    := accumulation.merging &zeroV &f (&m1 \into \List[&K \Product &V])
        (&m2 \into \List[&K \Product &V]) &z (Map.Avl.Law.conversion.order &m1)
        (Map.Avl.Law.conversion.order &m2) &h1 &h2 &h3.
  ipso facto.
Qed.

(* [accumulate] respects [Coincident] where [g] sends [zeroV] to [zero]. *)
(* Map.Avl.Annotated.Law.accumulation.congruence *)
Theorem congruence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} {V : \Universe} (zeroV : V)
      {A : \Universe} {plus : A -> A -> A} {zero : A} {M : Monoid plus zero}
      {K' : \Universe} {E' : Comparable K'} {R' : K' -> K' -> \Prop}
      {O' : Ordered R'}
      (h : K -> K') (g : K -> V -> A)
      (m1 : Map.Avl K V) (m2 : Map.Avl K V) (init : Map.Avl K' A),
      (\forall (k : K), g k zeroV = zero) ->
      Coincident zeroV m1 m2 ->
      Coincident zero (accumulate plus zero h g m1 init) (accumulate plus zero h g m2 init).
Proof.
  intros K E R O V zeroV A plus zero M K' E' R' O' h g m1 m2 init z e.
  unfold Coincident in |- *.
  intro u.
  leibniz
    -> (accumulation.specification &h &g &m1 &init &u),
    -> (accumulation.specification &h &g &m2 &init &u)
    in |- *.
  lemma z'
    : \forall (k : &K),
        (\fun (p : &K \Product &V) .
          Support.iverson &zero (&g (\pi_1 p) (\pi_2 p))
            ((&h (\pi_1 p)) == &u))
          (k \product &zeroV)
        = &zero.
  {
    intro k.
    lemma reduced
      : Support.iverson &zero (&g k &zeroV) ((&h k) == &u) = &zero.
    {
      leibniz (&z k) in |- *.
      match ((&h k) == &u) with | true | false end; quod idem est.
    }
    ipso &reduced.
  }
  leibniz
    (accumulation.coincidence &zeroV
      (\fun (p : &K \Product &V) .
        Support.iverson &zero (&g (\pi_1 p) (\pi_2 p))
          ((&h (\pi_1 p)) == &u))
      &m1 &m2 &z' &e)
    in |- *.
  quod idem est.
Qed.

End accumulation. (* Map.Avl.Annotated.Law.accumulation *)

Module addition. (* Map.Avl.Annotated.Law.addition *)

(* Map.Avl.Annotated.Law.addition.specification *)
Theorem specification
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {A : \Universe} {plus : A -> A -> A} {zero : A} {M : Monoid plus zero}
      (m1 : Map.Avl K A) (m2 : Map.Avl K A) (u : K),
      annotation zero u (add plus zero m1 m2) = plus (annotation zero u m1) (annotation zero u m2).
Proof.
  intros K E R O A plus zero M m1 m2 u.
  leibniz (annotation.expansion (plus := &plus) &u &m2) in |- *.
  let proof facto
    := accumulation.specification (plus := &plus)
        (\fun (k : &K) . k) (\right) &m2 &m1 &u.
  ipso facto.
Qed.

(* Map.Avl.Annotated.Law.addition.congruence *)
Theorem congruence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {A : \Universe} {plus : A -> A -> A} {zero : A} {M : Monoid plus zero}
      (m1 : Map.Avl K A) (m1' : Map.Avl K A) (m2 : Map.Avl K A)
      (m2' : Map.Avl K A),
      Coincident zero m1 m1' -> Coincident zero m2 m2' ->
      Coincident zero (add plus zero m1 m2) (add plus zero m1' m2').
Proof.
  intros K E R O A plus zero M m1 m1' m2 m2' h1 h2.
  unfold Coincident in &h1, &h2 |- *.
  intro k.
  leibniz
    -> (addition.specification &m1 &m2 &k),
    -> (addition.specification &m1' &m2' &k),
    -> (&h1 &k),
    -> (&h2 &k)
    in |- *.
  quod idem est.
Qed.

(* A key of [m1] is among the keys of [add plus zero m1 m2]. *)
(* Map.Avl.Annotated.Law.addition.left_inclusion *)
#[local]
Lemma left_inclusion
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} {A : \Universe} (plus : A -> A -> A) (zero : A)
      (m1 : Map.Avl K A) (m2 : Map.Avl K A) (k : K),
      Map.Avl.test.member k m1 = true ->
      (k \in Map.Avl.keys.list (add plus zero m1 m2))%list.
Proof.
  intros K E R O A plus zero m1 m2 k c.
  let proof facto
    := modus aequans (Map.Avl.Law.keys.list.membership &k (add &plus &zero &m1 &m2)),
        (membership.addition &plus &zero &m1 &m2 &k (&c \disj _)).
  ipso facto.
Qed.

(* A key of [m2] is among the keys of [add plus zero m1 m2]. *)
(* Map.Avl.Annotated.Law.addition.right_inclusion *)
#[local]
Lemma right_inclusion
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} {A : \Universe} (plus : A -> A -> A) (zero : A)
      (m1 : Map.Avl K A) (m2 : Map.Avl K A) (k : K),
      Map.Avl.test.member k m2 = true ->
      (k \in Map.Avl.keys.list (add plus zero m1 m2))%list.
Proof.
  intros K E R O A plus zero m1 m2 k c.
  let proof facto
    := modus aequans (Map.Avl.Law.keys.list.membership &k (add &plus &zero &m1 &m2)),
        (membership.addition &plus &zero &m1 &m2 &k (_ \disj &c)).
  ipso facto.
Qed.

End addition. (* Map.Avl.Annotated.Law.addition *)

Module sum. (* Map.Avl.Annotated.Law.sum *)

(* Map.Avl.Annotated.Law.sum.expansion *)
Theorem expansion
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {A : \Universe}
      {plus : A -> A -> A} {zero : A}
      {M : Monoid plus zero} (m : Map.Avl K A),
      sum plus zero m = List.fold.map plus zero \pi_2 (m \into \List[K \Product A]).
Proof.
  intros K E R O A plus zero M m.
  match (Monoid.identity (List.fold.map &plus &zero \pi_2 (&m \into \List[&K \Product &A])))
    with | z _ end.
  let proof facto
    := Identity.transitivity
        (List.Law.folding.map.folding \pi_2 (&m \into \List[&K \Product &A]) &zero) &z.
  ipso facto.
Qed.

(* The sum may run over any sorted list of keys that holds every key of [m]. *)
(* Map.Avl.Annotated.Law.sum.representation *)
Theorem representation
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {A : \Universe} {plus : A -> A -> A} {zero : A} {M : Monoid plus zero}
      (m : Map.Avl K A) (L : \List[K]),
      List.Sorted (\precedes) L ->
      (\forall (k : K), Map.Avl.test.member k m = true -> (k \in L)%list) ->
      sum plus zero m = List.fold.map plus zero (\fun (k : K) . annotation zero k m) L.
Proof.
  intros K E R O A plus zero M m L sL hL.
  lemma origin
    : \forall (k : &K) (b : &A),
        ((k \product b)
          \in (\fun (j : &K) . (j \product (annotation &zero j &m))) \map &L)%list ->
        b = annotation &zero k &m.
  {
    intros k b cb.
    modus aequans
      (List.Law.mapping.membership.specification
        (\fun (j : &K) . (j \product (annotation &zero j &m)))
        (k \product b) &L), &cb |- d.
    match &d with | introduction j h end.
    match &h with | _ e end.
    match (Product.Law.introduction.injectivity &e) with | kj bj end.
    leibniz?
      &bj,
      &kj
      in |- *.
    quod idem est.
  }
  lemma h1
    : \forall (k : &K) (a : &A) (b : &A),
        ((k \product a) \in (&m \into \List[&K \Product &A]))%list ->
        ((k \product b)
          \in (\fun (j : &K) . (j \product (annotation &zero j &m))) \map &L)%list ->
        a = b.
  {
    intros k a b ca cb.
    leibniz (&origin k b &cb) in |- *.
    ipso (symm (accumulation.retrieval &zero &m k a &ca)).
  }
  lemma h2
    : \forall (k : &K) (a : &A),
        ((k \product a) \in (&m \into \List[&K \Product &A]))%list ->
        (\forall (w : &A),
          \neg ((k \product w)
            \in (\fun (j : &K) . (j \product (annotation &zero j &m)))
              \map &L)%list) ->
        a = &zero.
  {
    intros k a ca n.
    lemma present : Map.Avl.test.member k &m = true.
    {
      unfold Map.Avl.test.member in |- *.
      leibniz (modus aequans (Map.Avl.Law.conversion.retrieval k a &m), &ca) in |- *.
      quod idem est.
    }
    let proof mapped
      := List.Law.mapping.preservation.membership
          (\fun (j : &K) . (j \product (annotation &zero j &m))) k &L (&hL k &present).
    ex (&n (annotation &zero k &m) &mapped) quodlibet.
  }
  lemma h3
    : \forall (k : &K) (b : &A),
        ((k \product b)
          \in (\fun (j : &K) . (j \product (annotation &zero j &m))) \map &L)%list ->
        (\forall (w : &A),
          \neg ((k \product w) \in (&m \into \List[&K \Product &A]))%list) ->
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
          (accumulation.merging &zero \pi_2 (&m \into \List[&K \Product &A])
            ((\fun (j : &K) . (j \product (annotation &zero j &m))) \map &L)
            (\fun (k : &K) . Identity.reflexivity &zero) (Map.Avl.Law.conversion.order &m)
            (accumulation.pairing (\fun (j : &K) . annotation &zero j &m) &L &sL) &h1 &h2 &h3)
          (List.Law.folding.map.mapping &plus &zero \pi_2
            (\fun (j : &K) . (j \product (annotation &zero j &m))) &L)).
  ipso facto.
Qed.

(* Map.Avl.Annotated.Law.sum.values *)
Theorem values
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {A : \Universe}
      {plus : A -> A -> A} {zero : A}
      {M : Monoid plus zero} (m : Map.Avl K A),
      sum plus zero m = List.fold.map plus zero (\fun (a : A) . a) (Map.Avl.values m).
Proof.
  intros K E R O A plus zero M m.
  let proof facto
    := Identity.transitivity
        (sum.expansion &m)
        (Identity.symmetry
          (List.Law.folding.map.mapping &plus &zero (\fun (a : &A) . a) \pi_2
            (&m \into \List[&K \Product &A]))).
  ipso facto.
Qed.

(* Map.Avl.Annotated.Law.sum.scaling *)
Theorem scaling
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {A : \Universe}
      {plus : A -> A -> A} {zero : A}
      {M : Monoid plus zero} (times : A -> A -> A) (f : K -> A) (m : Map.Avl K A),
      sum plus zero (scale times f m)
      = List.fold.map plus zero (\fun (p : K \Product A) . times (f (\pi_1 p)) (\pi_2 p))
          (m \into \List[K \Product A]).
Proof.
  intros K E R O A plus zero M times f m.
  leibniz (sum.expansion (scale &times &f &m)) in |- *.
  leibniz (scaling.conversion &times &f &m) in |- *.
  let proof facto
    := List.Law.folding.map.mapping &plus &zero \pi_2
        (tree.revalue (\fun (k : &K) (a : &A) . &times (&f k) a)) (&m \into \List[&K \Product &A]).
  ipso facto.
Qed.

(* Map.Avl.Annotated.Law.sum.congruence *)
Theorem congruence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {A : \Universe} {plus : A -> A -> A} {zero : A} {M : Monoid plus zero}
      (m1 : Map.Avl K A) (m2 : Map.Avl K A),
      Coincident zero m1 m2 -> sum plus zero m1 = sum plus zero m2.
Proof.
  intros K E R O A plus zero M m1 m2 h.
  leibniz
    -> (sum.expansion &m1),
    -> (sum.expansion &m2)
    in |- *.
  let proof facto
    := accumulation.coincidence &zero \pi_2 &m1 &m2
        (\fun (k : &K) . Identity.reflexivity &zero) &h.
  ipso facto.
Qed.

(* Map.Avl.Annotated.Law.sum.additivity *)
Theorem additivity
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {A : \Universe} {plus : A -> A -> A} {zero : A} {M : Monoid.Abelian plus zero}
      (m1 : Map.Avl K A) (m2 : Map.Avl K A),
      sum plus zero (add plus zero m1 m2) = plus (sum plus zero m1) (sum plus zero m2).
Proof.
  intros K E R O A plus zero M m1 m2.
  let proof sL := Map.Avl.Law.keys.list.order (add &plus &zero &m1 &m2).
  let proof in1 := addition.left_inclusion &plus &zero &m1 &m2.
  let proof in2 := addition.right_inclusion &plus &zero &m1 &m2.
  lemma in3
    : \forall (k : &K), Map.Avl.test.member k (add &plus &zero &m1 &m2) = true ->
        (k \in Map.Avl.keys.list (add &plus &zero &m1 &m2))%list.
  {
    intros k c.
    let proof facto
      := modus aequans (Map.Avl.Law.keys.list.membership k (add &plus &zero &m1 &m2)), &c.
    ipso facto.
  }
  lemma pointwise
    : \forall (k : &K), (k \in Map.Avl.keys.list (add &plus &zero &m1 &m2))%list ->
        annotation &zero k (add &plus &zero &m1 &m2)
        = &plus (annotation &zero k &m1) (annotation &zero k &m2).
  {
    intros k _.
    ipso (addition.specification &m1 &m2 k).
  }
  leibniz
    -> (sum.representation &m1 (Map.Avl.keys.list (add &plus &zero &m1 &m2)) &sL &in1),
    -> (sum.representation &m2 (Map.Avl.keys.list (add &plus &zero &m1 &m2)) &sL &in2)
    in |- *.
  let proof facto
    := Identity.transitivity
        (sum.representation (add &plus &zero &m1 &m2) (Map.Avl.keys.list (add &plus &zero &m1 &m2))
          &sL &in3)
        (Identity.transitivity
          (List.Law.folding.map.extensionality &plus &zero
            (\fun (k : &K) . annotation &zero k (add &plus &zero &m1 &m2))
            (\fun (k : &K) . &plus (annotation &zero k &m1) (annotation &zero k &m2))
            (Map.Avl.keys.list (add &plus &zero &m1 &m2)) &pointwise)
          (List.Law.folding.map.additivity (\fun (k : &K) . annotation &zero k &m1)
            (\fun (k : &K) . annotation &zero k &m2)
              (Map.Avl.keys.list (add &plus &zero &m1 &m2)))).
  ipso facto.
Qed.

(* Map.Avl.Annotated.Law.sum.homogeneity *)
Theorem homogeneity
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {A : \Universe}
      {plus : A -> A -> A} {zero : A}
      {times : A -> A -> A} {one : A} {S : Semi.Ring plus zero times one} (a : A)
      (m : Map.Avl K A),
      sum plus zero (scale times (\fun (_ : K) . a) m) = times a (sum plus zero m).
Proof.
  intros K E R O A plus zero times one S a m.
  leibniz (sum.expansion (plus := &plus) &m) in |- *.
  let proof facto
    := Identity.transitivity
        (sum.scaling (plus := &plus) &times (\fun (_ : &K) . &a) &m)
        (List.Law.folding.map.homogeneity.left &a \pi_2 (&m \into \List[&K \Product &A])).
  ipso facto.
Qed.

(* Map.Avl.Annotated.Law.sum.splitting *)
Theorem splitting
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {A : \Universe}
      {plus : A -> A -> A} {zero : A}
      {times : A -> A -> A} {one : A} {S : Semi.Ring plus zero times one} (p : K -> \Bool)
      (m : Map.Avl K A),
      sum plus zero m
      = plus (sum plus zero (scale times (\fun (k : K) . Support.iverson zero one (p k)) m))
          (sum plus zero
            (scale times (\fun (k : K) . Support.iverson zero one (\not (p k))) m)).
Proof.
  intros K E R O A plus zero times one S p m.
  lemma point
    : \forall (q : &K \Product &A),
        (q \in (&m \into \List[&K \Product &A]))%list ->
        \pi_2 q
        = &plus (&times (Support.iverson &zero &one (&p (\pi_1 q))) (\pi_2 q))
            (&times (Support.iverson &zero &one (\not (&p (\pi_1 q))))
              (\pi_2 q)).
  {
    intros q _.
    match (&p (\pi_1 q)) with | | end.
    - unfold (\not _) in |- *.
      simpl.
      match (Monoid.identity (op := &times) (\pi_2 q)) with | o _ end.
      match (Annihilative.annihilativity (\pi_2 q)) with | z _ end.
      leibniz
        -> &o,
        -> &z
        in |- *.
      match (Monoid.identity (op := &plus) (\pi_2 q)) with | _ r end.
      ipso &r.
    - unfold (\not _) in |- *.
      simpl.
      match (Monoid.identity (op := &times) (\pi_2 q)) with | o _ end.
      match (Annihilative.annihilativity (\pi_2 q)) with | z _ end.
      leibniz
        -> &o,
        -> &z
        in |- *.
      match (Monoid.identity (op := &plus) (\pi_2 q)) with | l0 _ end.
      ipso &l0.
  }
  leibniz
    -> (sum.scaling (plus := &plus) &times (\fun (k : &K) . Support.iverson &zero &one (&p k)) &m),
    -> (sum.scaling (plus := &plus) &times
      (\fun (k : &K) . Support.iverson &zero &one (\not (&p k))) &m)
    in |- *.
  let proof facto
    := Identity.transitivity
        (sum.expansion (plus := &plus) &m)
        (Identity.transitivity
          (List.Law.folding.map.extensionality &plus &zero \pi_2
            (\fun (q : &K \Product &A) .
              &plus (&times (Support.iverson &zero &one (&p (\pi_1 q))) (\pi_2 q))
                (&times (Support.iverson &zero &one (\not (&p (\pi_1 q))))
                  (\pi_2 q)))
            (&m \into \List[&K \Product &A]) &point)
          (List.Law.folding.map.additivity
            (\fun (q : &K \Product &A) .
              &times (Support.iverson &zero &one (&p (\pi_1 q))) (\pi_2 q))
            (\fun (q : &K \Product &A) .
              &times (Support.iverson &zero &one (\not (&p (\pi_1 q))))
                (\pi_2 q))
            (&m \into \List[&K \Product &A]))).
  ipso facto.
Qed.

(* Adding [w] at [u] adds [w], weighted by [f u], to the weighted sum. *)
(* Map.Avl.Annotated.Law.sum.insertion *)
Theorem insertion
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {A : \Universe} {plus : A -> A -> A} {zero : A} {times : A -> A -> A} {one : A}
      {S : Semi.Ring plus zero times one} (f : K -> A) (u : K) (w : A) (acc : Map.Avl K A),
      sum plus zero
        (scale times f (Map.Avl.insert (u \product (plus (annotation zero u acc) w)) acc))
      = plus (sum plus zero (scale times f acc)) (times (f u) w).
Proof.
  intros K E R O A plus zero times one S f u w acc.
  let proof sL
    := Map.Avl.Law.keys.list.order
      (Map.Avl.insert (&u \product (&plus (annotation &zero &u &acc) &w)) &acc).
  lemma inN
    : \forall (k : &K),
        Map.Avl.test.member k
          (scale &times &f
            (Map.Avl.insert (&u \product (&plus (annotation &zero &u &acc) &w)) &acc))
        = true ->
        (k \in Map.Avl.keys.list
          (Map.Avl.insert (&u \product (&plus (annotation &zero &u &acc) &w)) &acc))%list.
  {
    intros k c.
    leibniz
      (membership.scaling &times &f k
        (Map.Avl.insert (&u \product (&plus (annotation &zero &u &acc) &w)) &acc))
      in &c.
    let proof facto
      := modus aequans
          (Map.Avl.Law.keys.list.membership k
            (Map.Avl.insert (&u \product (&plus (annotation &zero &u &acc) &w)) &acc)),
          &c.
    ipso facto.
  }
  lemma inacc
    : \forall (k : &K), Map.Avl.test.member k (scale &times &f &acc) = true ->
        (k \in Map.Avl.keys.list
          (Map.Avl.insert (&u \product (&plus (annotation &zero &u &acc) &w)) &acc))%list.
  {
    intros k c.
    leibniz (membership.scaling &times &f k &acc) in &c.
    let proof facto
      := modus aequans
          (Map.Avl.Law.keys.list.membership k
            (Map.Avl.insert (&u \product (&plus (annotation &zero &u &acc) &w)) &acc)),
          (membership.insertion k &u (&plus (annotation &zero &u &acc) &w) &acc (_ \disj &c)).
    ipso facto.
  }
  lemma inu
    : (&u \in Map.Avl.keys.list
      (Map.Avl.insert (&u \product (&plus (annotation &zero &u &acc) &w)) &acc))%list.
  {
    let proof facto
      := modus aequans
          (Map.Avl.Law.keys.list.membership &u
            (Map.Avl.insert (&u \product (&plus (annotation &zero &u &acc) &w)) &acc)),
          (membership.insertion &u &u (&plus (annotation &zero &u &acc) &w) &acc
            ((Identity.reflexivity &u) \disj _)).
    ipso facto.
  }
  lemma point
    : \forall (k : &K),
        (k \in Map.Avl.keys.list
          (Map.Avl.insert (&u \product (&plus (annotation &zero &u &acc) &w)) &acc))%list ->
        annotation &zero k
          (scale &times &f
            (Map.Avl.insert (&u \product (&plus (annotation &zero &u &acc) &w)) &acc))
        = &plus (annotation &zero k (scale &times &f &acc))
            (Support.iverson &zero (&times (&f k) &w) (&u == k)).
  {
    intros k _.
    leibniz
      -> (scaling.specification (plus := &plus) &f k
        (Map.Avl.insert (&u \product (&plus (annotation &zero &u &acc) &w)) &acc)),
      -> (scaling.specification (plus := &plus) &f k &acc)
      in |- *.
    leibniz (annotation.insertion &zero &u (&plus (annotation &zero &u &acc) &w) k &acc) in |- *.
    match (&u == k) with | true | false end |- c.
    - let proof e := modus aequans (Setoid.Decidable.reflection &u k), &c.
      simpl.
      leibniz &e in |- *.
      match (Distributive.distributivity (&f k) (annotation &zero k &acc) &w) with | d _ end.
      ipso &d.
    - unfold Support.iverson in |- *.
      match (Monoid.identity (op := &plus) (&times (&f k) (annotation &zero k &acc))) with
      | _ r end.
      ipso &r.
  }
  lemma ht : \forall (k : &K), (&u == k) = true \Biconditional k = &u.
  {
    intro k.
    let proof r := Setoid.Decidable.reflection &u k.
    divide et impera.
    - intro d.
      ipso (modus aequans &r, &d).
    - intro e.
      ipso (modus aequans &r, &e).
  }
  lemma sel
    : List.fold.map &plus &zero
        (\fun (k : &K) . Support.iverson &zero (&times (&f k) &w) (&u == k))
        (Map.Avl.keys.list (Map.Avl.insert (&u \product (&plus (annotation &zero &u &acc) &w))
          &acc))
      = &times (&f &u) &w.
  {
    let proof facto
      := List.Law.folding.map.selection (plus := &plus) (\fun (j : &K) . j) &u
          (\fun (k : &K) . (&u == k)) (\fun (k : &K) . &times (&f k) &w)
          (Map.Avl.keys.list (Map.Avl.insert (&u \product (&plus (annotation &zero &u &acc) &w))
            &acc))
          &u &ht &sL &inu (Identity.reflexivity &u).
    ipso facto.
  }
  leibniz
    (sum.representation (scale &times &f &acc)
      (Map.Avl.keys.list (Map.Avl.insert (&u \product (&plus (annotation &zero &u &acc) &w)) &acc))
      &sL &inacc)
    in |- *.
  leibniz (symm &sel) in |- *.
  let proof facto
    := Identity.transitivity
        (sum.representation
          (scale &times &f
            (Map.Avl.insert (&u \product (&plus (annotation &zero &u &acc) &w)) &acc))
          (Map.Avl.keys.list (Map.Avl.insert (&u \product (&plus (annotation &zero &u &acc) &w))
            &acc))
          &sL &inN)
        (Identity.transitivity
          (List.Law.folding.map.extensionality &plus &zero
            (\fun (k : &K) .
              annotation &zero k
                (scale &times &f
                  (Map.Avl.insert (&u \product (&plus (annotation &zero &u &acc) &w)) &acc)))
            (\fun (k : &K) .
              &plus (annotation &zero k (scale &times &f &acc))
                (Support.iverson &zero (&times (&f k) &w) (&u == k)))
            (Map.Avl.keys.list (Map.Avl.insert (&u \product (&plus (annotation &zero &u &acc) &w))
              &acc))
            &point)
          (List.Law.folding.map.additivity
            (\fun (k : &K) . annotation &zero k (scale &times &f &acc))
            (\fun (k : &K) .
              Support.iverson &zero (&times (&f k) &w) (&u == k))
            (Map.Avl.keys.list (Map.Avl.insert (&u \product (&plus (annotation &zero &u &acc) &w))
              &acc)))).
  ipso facto.
Qed.

(* After [accumulate], each pair [k \product v] of [m] adds [g k v], weighted by [f (h k)],
 * to the weighted sum.
 *)
(* Map.Avl.Annotated.Law.sum.weighting *)
Theorem weighting
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      {A : \Universe}
      {K' : \Universe} {E' : Comparable K'} {R' : K' -> K' -> \Prop}
      {O' : Ordered R'} {plus : A -> A -> A} {zero : A} {times : A -> A -> A} {one : A}
      {S : Semi.Ring plus zero times one} (f : K' -> A) (h : K -> K') (g : K -> V -> A)
      (m : Map.Avl K V) (init : Map.Avl K' A),
      sum plus zero (scale times f (accumulate plus zero h g m init))
      = plus (sum plus zero (scale times f init))
          (List.fold.map plus zero
            (\fun (p : K \Product V) .
              times (f (h (\pi_1 p))) (g (\pi_1 p) (\pi_2 p)))
            (m \into \List[K \Product V])).
Proof.
  intros K E R O V A K' E' R' O' plus zero times one S f h g m init.
  lemma general
    : \forall (l : \List[&K \Product &V]) (acc : Map.Avl &K' &A),
        sum &plus &zero
          (scale &times &f
            (List.fold.left
              (\fun (acc0 : Map.Avl &K' &A) (p : &K \Product &V) .
                Map.Avl.insert ((&h (\pi_1 p)) \product
                  (&plus (annotation &zero (&h (\pi_1 p)) acc0)
                    (&g (\pi_1 p) (\pi_2 p))))
                  acc0)
              acc l))
        = &plus (sum &plus &zero (scale &times &f acc))
            (List.fold.map &plus &zero
              (\fun (p : &K \Product &V) .
                &times (&f (&h (\pi_1 p))) (&g (\pi_1 p) (\pi_2 p)))
              l).
  {
    intro l.
    match &l with | | p l' by IH end by List.induction.
    - intro acc.
      match (Monoid.identity (op := &plus) (sum &plus &zero (scale &times &f acc))) with
      | _ r end.
      ipso &r.
    - intro acc.
      let proof i
        := &IH
            (Map.Avl.insert ((&h (\pi_1 &p)) \product (&plus (annotation &zero (&h (\pi_1 &p)) acc)
                (&g (\pi_1 &p) (\pi_2 &p))))
              acc).
      leibniz
        (sum.insertion (plus := &plus) &f (&h (\pi_1 &p))
          (&g (\pi_1 &p) (\pi_2 &p)) acc)
        in &i.
      leibniz
        (List.Law.folding.map.case.recurrence &plus &zero
          (\fun (p : &K \Product &V) . &times (&f (&h (\pi_1 p))) (&g (\pi_1 p) (\pi_2 p))) &p &l')
        in |- *.
      let proof facto := Identity.transitivity &i (Associative.associativity (op := &plus) _ _ _).
      ipso facto.
  }
  ipso (&general (&m \into \List[&K \Product &V]) &init).
Qed.

(* Scaling every annotation by [one] leaves the sum unchanged. *)
(* Map.Avl.Annotated.Law.sum.neutrality *)
#[local]
Lemma neutrality
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {A : \Universe}
      {plus : A -> A -> A} {zero : A}
      {times : A -> A -> A} {one : A} {S : Semi.Ring plus zero times one}
      (m : Map.Avl K A),
      sum plus zero (scale times (\fun (_ : K) . one) m) = sum plus zero m.
Proof.
  intros K E R O A plus zero times one S m.
  leibniz (sum.homogeneity &one &m) in |- *.
  match (Monoid.identity (op := &times) (sum &plus &zero &m)) with | o _ end.
  ipso &o.
Qed.

(* Map.Avl.Annotated.Law.sum.invariance *)
Theorem invariance
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {A : \Universe}
      {K' : \Universe} {E' : Comparable K'} {R' : K' -> K' -> \Prop}
      {O' : Ordered R'} {plus : A -> A -> A} {zero : A} {times : A -> A -> A} {one : A}
      {S : Semi.Ring plus zero times one} (h : K -> K') (m : Map.Avl K A),
      sum plus zero (push.forward plus zero h m) = sum plus zero m.
Proof.
  intros K E R O A K' E' R' O' plus zero times one S h m.
  leibniz
    <- (sum.neutrality (push.forward &plus &zero &h &m)),
    <- (sum.neutrality &m)
    in |- *.
  unfold push.forward in |- *.
  leibniz
    (sum.weighting (plus := &plus) (\fun (_ : &K') . &one) &h (\right) &m
      \empty)
    in |- *.
  match
    (Monoid.identity (op := &plus)
      (List.fold.map &plus &zero
        (\fun (p : &K \Product &A) . &times &one (\pi_2 p))
        (&m \into \List[&K \Product &A])))
    with | z _ end.
  let proof facto
    := Identity.transitivity &z
        (Identity.symmetry (sum.scaling (plus := &plus) &times (\fun (_ : &K) . &one) &m)).
  ipso facto.
Qed.

(* Map.Avl.Annotated.Law.sum.multiplicativity *)
Theorem multiplicativity
  : \forall {K1 : \Universe} {E1 : Comparable K1} {R1 : K1 -> K1 -> \Prop} {O1 : Ordered R1}
    {K2 : \Universe}
      {E2 : Comparable K2} {R2 : K2 -> K2 -> \Prop} {O2 : Ordered R2} {A : \Universe}
      {K' : \Universe} {E' : Comparable K'} {R' : K' -> K' -> \Prop}
      {O' : Ordered R'} {plus : A -> A -> A} {zero : A} {times : A -> A -> A} {one : A}
      {S : Semi.Ring plus zero times one} (h : K1 -> K2 -> K') (m1 : Map.Avl K1 A)
      (m2 : Map.Avl K2 A),
      sum plus zero (convolve plus zero times h m1 m2)
      = times (sum plus zero m1) (sum plus zero m2).
Proof.
  intros K1 E1 R1 O1 K2 E2 R2 O2 A K' E' R' O' plus zero times one S h m1 m2.
  lemma inner
    : \forall (a : &A),
        List.fold.map &plus &zero
          (\fun (p : &K2 \Product &A) . &times &one (&times a (\pi_2 p)))
          (&m2 \into \List[&K2 \Product &A])
        = &times a (sum &plus &zero &m2).
  {
    intro a.
    lemma unit
      : \forall (p : &K2 \Product &A), (p \in (&m2 \into \List[&K2 \Product &A]))%list ->
          &times &one (&times a (\pi_2 p))
          = (\fun (q : &K2 \Product &A) . &times a (\pi_2 q)) p.
    {
      intros p _.
      match (Monoid.identity (op := &times) (&times a (\pi_2 p))) with | o _ end.
      ipso &o.
    }
    leibniz (sum.expansion (plus := &plus) &m2) in |- *.
    let proof facto
      := Identity.transitivity
          (List.Law.folding.map.extensionality &plus &zero
            (\fun (p : &K2 \Product &A) . &times &one (&times a (\pi_2 p)))
            (\fun (q : &K2 \Product &A) . &times a (\pi_2 q))
            (&m2 \into \List[&K2 \Product &A]) &unit)
          (List.Law.folding.map.homogeneity.left a \pi_2 (&m2 \into \List[&K2 \Product &A])).
    ipso facto.
  }
  lemma step
    : \forall (k1 : &K1) (a : &A) (acc : Map.Avl &K' &A),
        sum &plus &zero
          (accumulate &plus &zero (&h k1) (\fun (_ : &K2) (b : &A) . &times a b) &m2 acc)
        = &plus (sum &plus &zero acc) (&times a (sum &plus &zero &m2)).
  {
    intros k1 a acc.
    leibniz
      <- (sum.neutrality
          (accumulate &plus &zero (&h k1) (\fun (_ : &K2) (b : &A) . &times a b) &m2 acc)),
      <- (sum.neutrality acc)
      in |- *.
    leibniz
      (sum.weighting (plus := &plus) (\fun (_ : &K') . &one) (&h k1)
        (\fun (_ : &K2) (b : &A) . &times a b) &m2 acc)
      in |- *.
    let proof facto
      := congru (&plus (sum &plus &zero (scale &times (\fun (_ : &K') . &one) acc))), (&inner a).
    ipso facto.
  }
  lemma general
    : \forall (l : \List[&K1 \Product &A]) (acc : Map.Avl &K' &A),
        sum &plus &zero
          (List.fold.left
            (\fun (acc0 : Map.Avl &K' &A) (p : &K1 \Product &A) .
              accumulate &plus &zero (&h (\pi_1 p))
                (\fun (_ : &K2) (b : &A) . &times (\pi_2 p) b) &m2 acc0)
            acc l)
        = &plus (sum &plus &zero acc)
            (List.fold.map &plus &zero
              (\fun (p : &K1 \Product &A) . &times (\pi_2 p) (sum &plus &zero &m2)) l).
  {
    intro l.
    match &l with | | p l' by IH end by List.induction.
    - intro acc.
      match (Monoid.identity (op := &plus) (sum &plus &zero acc)) with | _ r end.
      ipso &r.
    - intro acc.
      let proof i
        := &IH
            (accumulate &plus &zero (&h (\pi_1 &p))
              (\fun (_ : &K2) (b : &A) . &times (\pi_2 &p) b) &m2 acc).
      leibniz (&step (\pi_1 &p) (\pi_2 &p) acc) in &i.
      leibniz
        (List.Law.folding.map.case.recurrence &plus &zero
          (\fun (p : &K1 \Product &A) . &times (\pi_2 p) (sum &plus &zero &m2)) &p &l')
        in |- *.
      let proof facto := Identity.transitivity &i (Associative.associativity (op := &plus) _ _ _).
      ipso facto.
  }
  lemma whole
    : sum &plus &zero (convolve &plus &zero &times &h &m1 &m2)
      = &plus &zero
          (List.fold.map &plus &zero
            (\fun (p : &K1 \Product &A) . &times (\pi_2 p) (sum &plus &zero &m2))
            (&m1 \into \List[&K1 \Product &A])).
  {
    let proof facto := &general (&m1 \into \List[&K1 \Product &A]) \empty.
    ipso facto.
  }
  leibniz &whole in |- *.
  match
    (Monoid.identity (op := &plus)
      (List.fold.map &plus &zero
        (\fun (p : &K1 \Product &A) . &times (\pi_2 p) (sum &plus &zero &m2))
        (&m1 \into \List[&K1 \Product &A])))
    with | z _ end.
  leibniz &z in |- *.
  leibniz
    (List.Law.folding.map.homogeneity.right (sum &plus &zero &m2) \pi_2
      (&m1 \into \List[&K1 \Product &A]))
    in |- *.
  leibniz (symm (sum.expansion (plus := &plus) &m1)) in |- *.
  quod idem est.
Qed.

Module weighting. (* Map.Avl.Annotated.Law.sum.weighting *)

(* After [convolve], a pair of [m1] and a pair of [m2] add the product of their values,
 * weighted by [f] at [h] of their keys, to the weighted sum.
 *)
(* Map.Avl.Annotated.Law.sum.weighting.convolution *)
Theorem convolution
  : \forall {K1 : \Universe} {E1 : Comparable K1} {R1 : K1 -> K1 -> \Prop} {O1 : Ordered R1}
    {K2 : \Universe}
      {E2 : Comparable K2} {R2 : K2 -> K2 -> \Prop} {O2 : Ordered R2} {A : \Universe}
      {K' : \Universe} {E' : Comparable K'} {R' : K' -> K' -> \Prop}
      {O' : Ordered R'} {plus : A -> A -> A} {zero : A} {times : A -> A -> A} {one : A}
      {S : Semi.Ring plus zero times one} (f : K' -> A) (h : K1 -> K2 -> K')
      (m1 : Map.Avl K1 A) (m2 : Map.Avl K2 A),
      sum plus zero (scale times f (convolve plus zero times h m1 m2))
      = List.fold.map plus zero
          (\fun (p1 : K1 \Product A) .
            List.fold.map plus zero
              (\fun (p2 : K2 \Product A) .
                times (f (h (\pi_1 p1) (\pi_1 p2)))
                  (times (\pi_2 p1) (\pi_2 p2)))
              (m2 \into \List[K2 \Product A]))
          (m1 \into \List[K1 \Product A]).
Proof.
  intros K1 E1 R1 O1 K2 E2 R2 O2 A K' E' R' O' plus zero times one S f h m1 m2.
  lemma general
    : \forall (l : \List[&K1 \Product &A]) (acc : Map.Avl &K' &A),
        sum &plus &zero
          (scale &times &f
            (List.fold.left
              (\fun (acc0 : Map.Avl &K' &A) (p : &K1 \Product &A) .
                accumulate &plus &zero (&h (\pi_1 p))
                  (\fun (_ : &K2) (b : &A) . &times (\pi_2 p) b) &m2 acc0)
              acc l))
        = &plus (sum &plus &zero (scale &times &f acc))
            (List.fold.map &plus &zero
              (\fun (p1 : &K1 \Product &A) .
                List.fold.map &plus &zero
                  (\fun (p2 : &K2 \Product &A) .
                    &times (&f (&h (\pi_1 p1) (\pi_1 p2)))
                      (&times (\pi_2 p1) (\pi_2 p2)))
                  (&m2 \into \List[&K2 \Product &A]))
              l).
  {
    intro l.
    match &l with | | p l' by IH end by List.induction.
    - intro acc.
      match (Monoid.identity (op := &plus) (sum &plus &zero (scale &times &f &acc))) with | _ r end.
      ipso &r.
    - intro acc.
      let proof i
        := &IH
            (accumulate &plus &zero (&h (\pi_1 &p))
              (\fun (_ : &K2) (b : &A) . &times (\pi_2 &p) b) &m2 &acc).
      leibniz
        (sum.weighting (plus := &plus) &f (&h (\pi_1 &p))
          (\fun (_ : &K2) (b : &A) . &times (\pi_2 &p) b) &m2 &acc)
        in &i.
      leibniz
        (List.Law.folding.map.case.recurrence &plus &zero
          (\fun (p1 : &K1 \Product &A) . List.fold.map &plus &zero (\fun (p2 : &K2 \Product &A) . &times (&f (&h (\pi_1 p1) (\pi_1 p2))) (&times (\pi_2 p1) (\pi_2 p2))) (&m2 \into \List[&K2 \Product &A])) &p &l')
        in |- *.
      let proof facto := Identity.transitivity &i (Associative.associativity (op := &plus) _ _ _).
      ipso facto.
  }
  lemma whole
    : sum &plus &zero (scale &times &f (convolve &plus &zero &times &h &m1 &m2))
      = &plus &zero
          (List.fold.map &plus &zero
            (\fun (p1 : &K1 \Product &A) .
              List.fold.map &plus &zero
                (\fun (p2 : &K2 \Product &A) .
                  &times (&f (&h (\pi_1 p1) (\pi_1 p2)))
                    (&times (\pi_2 p1) (\pi_2 p2)))
                (&m2 \into \List[&K2 \Product &A]))
            (&m1 \into \List[&K1 \Product &A])).
  {
    let proof facto := &general (&m1 \into \List[&K1 \Product &A]) \empty.
    ipso facto.
  }
  leibniz &whole in |- *.
  match
    (Monoid.identity (op := &plus)
      (List.fold.map &plus &zero
        (\fun (p1 : &K1 \Product &A) .
          List.fold.map &plus &zero
            (\fun (p2 : &K2 \Product &A) .
              &times (&f (&h (\pi_1 p1) (\pi_1 p2)))
                (&times (\pi_2 p1) (\pi_2 p2)))
            (&m2 \into \List[&K2 \Product &A]))
        (&m1 \into \List[&K1 \Product &A])))
    with | z _ end.
  ipso &z.
Qed.

End weighting. (* Map.Avl.Annotated.Law.sum.weighting *)

(* A relation that [plus] keeps holds between two sums when it holds between
 * the annotations at every key.
 *)
(* Map.Avl.Annotated.Law.sum.monotonicity *)
Theorem monotonicity
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {A : \Universe} {plus : A -> A -> A} {zero : A} {M : Monoid plus zero} (Q : A -> A -> \Prop)
      (m1 : Map.Avl K A) (m2 : Map.Avl K A),
      Q zero zero ->
      (\forall (a : A) (b : A) (c : A) (d : A), Q a c -> Q b d -> Q (plus a b) (plus c d)) ->
      (\forall (k : K), Q (annotation zero k m1) (annotation zero k m2)) ->
      Q (sum plus zero m1) (sum plus zero m2).
Proof.
  intros K E R O A plus zero M Q m1 m2 base step h.
  let proof sL := Map.Avl.Law.keys.list.order (add &plus &zero &m1 &m2).
  let proof in1 := addition.left_inclusion &plus &zero &m1 &m2.
  let proof in2 := addition.right_inclusion &plus &zero &m1 &m2.
  lemma pointwise
    : \forall (L : \List[&K]),
        &Q (List.fold.map &plus &zero (\fun (k : &K) . annotation &zero k &m1) L)
          (List.fold.map &plus &zero (\fun (k : &K) . annotation &zero k &m2) L).
  {
    intro L.
    match &L with | | k L' by IH end by List.induction.
    - ipso &base.
    - leibniz
        -> (List.Law.folding.map.case.recurrence &plus &zero (\fun (k : &K) . annotation &zero k &m1) &k &L'),
        -> (List.Law.folding.map.case.recurrence &plus &zero (\fun (k : &K) . annotation &zero k &m2) &k &L')
        in |- *.
      let proof facto := &step (annotation &zero &k &m1)
        (List.fold.map &plus &zero (\fun (j : &K) . annotation &zero j &m1) &L')
        (annotation &zero &k &m2)
        (List.fold.map &plus &zero (\fun (j : &K) . annotation &zero j &m2) &L')
        (&h &k) &IH.
      ipso facto.
  }
  leibniz
    -> (sum.representation &m1 (Map.Avl.keys.list (add &plus &zero &m1 &m2)) &sL &in1),
    -> (sum.representation &m2 (Map.Avl.keys.list (add &plus &zero &m1 &m2)) &sL &in2)
    in |- *.
  ipso (&pointwise (Map.Avl.keys.list (add &plus &zero &m1 &m2))).
Qed.

(* Under a reflexive relation that [plus] keeps and that puts [zero] below
 * every value, each annotation is below the sum.
 *)
(* Map.Avl.Annotated.Law.sum.bound *)
Theorem bound
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {A : \Universe} {plus : A -> A -> A} {zero : A} {M : Monoid plus zero} (Q : A -> A -> \Prop)
      (m : Map.Avl K A) (k : K),
      (\forall (a : A), Q a a) ->
      (\forall (a : A), Q zero a) ->
      (\forall (a : A) (b : A) (c : A) (d : A), Q a c -> Q b d -> Q (plus a b) (plus c d)) ->
      Q (annotation zero k m) (sum plus zero m).
Proof.
  intros K E R O A plus zero M Q m k reflexive bottom step.
  lemma bounded
    : \forall (L : \List[&K]), (&k \in L)%list ->
        &Q (annotation &zero &k &m)
          (List.fold.map &plus &zero (\fun (j : &K) . annotation &zero j &m) L).
  {
    intro L.
    match &L with | | j L' by IH end by List.induction.
    - quod est absurdum.
    - intro c.
      unfold (_ \in _), List.List_container, List.Contains in &c.
      leibniz
        (List.Law.folding.map.case.recurrence &plus &zero (\fun (j : &K) . annotation &zero j &m) &j &L')
        in |- *.
      match &c with | e | c' end.
      + leibniz (symm &e) in |- *.
        let proof s := &step (annotation &zero &k &m) &zero (annotation &zero &k &m)
                        (List.fold.map &plus &zero (\fun (i : &K) . annotation &zero i &m) &L')
                        (&reflexive (annotation &zero &k &m))
                        (&bottom
                          (List.fold.map &plus &zero (\fun (i : &K) . annotation &zero i &m) &L')).
        match (Monoid.identity (annotation &zero &k &m)) with | _ r end.
        leibniz &r in &s.
        ipso &s.
      + let proof s := &step &zero (annotation &zero &k &m) (annotation &zero &j &m)
                        (List.fold.map &plus &zero (\fun (i : &K) . annotation &zero i &m) &L')
                        (&bottom (annotation &zero &j &m)) (&IH &c').
        match (Monoid.identity (annotation &zero &k &m)) with | l _ end.
        leibniz &l in &s.
        ipso &s.
  }
  lemma listed
    : \forall (j : &K), Map.Avl.test.member j &m = true ->
        (j \in Map.Avl.keys.list &m)%list.
  {
    intros j c.
    ipso (modus aequans (Map.Avl.Law.keys.list.membership j &m), &c).
  }
  leibniz (sum.representation &m (Map.Avl.keys.list &m) (Map.Avl.Law.keys.list.order &m)
    &listed) in |- *.
  match (Bool.Law.dichotomy (Map.Avl.test.member &k &m)) with | present | absent end.
  - ipso (&bounded (Map.Avl.keys.list &m) (&listed &k &present)).
  - lemma vanishing : annotation &zero &k &m = &zero.
    {
      apply \delta-reduction Map.Avl.test.member to &absent.
      apply \beta-reduction to &absent.
      apply \delta-reduction annotation to |- *.
      apply \beta-reduction to |- *.
      match (Map.Avl.find &k &m) with | | a end; try [quod idem est | quod est absurdum].
    }
    leibniz &vanishing in |- *.
    let proof facto := &bottom
      (List.fold.map &plus &zero (\fun (j : &K) . annotation &zero j &m)
        (Map.Avl.keys.list &m)).
    ipso facto.
Qed.

End sum. (* Map.Avl.Annotated.Law.sum *)

Module mapping. (* Map.Avl.Annotated.Law.mapping *)

(* Map.Avl.Annotated.Law.mapping.specification *)
Theorem specification
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {A : \Universe}
      {B : \Universe} (zero : A) (zero' : B)
      (g : A -> B) (k : K) (m : Map.Avl K A),
      g zero = zero' -> annotation zero' k (map g m) = g (annotation zero k m).
Proof.
  intros K E R O A B zero zero' g k m e.
  unfold annotation, map in |- *.
  leibniz (Map.Avl.Law.mapping.search &g &k &m) in |- *.
  match (Map.Avl.find &k &m) with | | a end; try? [quod idem est].
  simpl.
  ipso &e.
Qed.

(* Map.Avl.Annotated.Law.mapping.congruence *)
Theorem congruence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {A : \Universe}
      {B : \Universe} (zero : A) (zero' : B)
      (g : A -> B) (m1 : Map.Avl K A) (m2 : Map.Avl K A),
      g zero = zero' -> Coincident zero m1 m2 -> Coincident zero' (map g m1) (map g m2).
Proof.
  intros K E R O A B zero zero' g m1 m2 e h.
  unfold Coincident in &h |- *.
  intro k.
  euclid annotation &zero' &k (map &g &m1)
    = &g (annotation &zero &k &m1)        per mapping.specification &zero &zero' &g &k &m1 &e
    = &g (annotation &zero &k &m2)        per &h &k
    = annotation &zero' &k (map &g &m2)   per mapping.specification &zero &zero' &g &k &m2 &e.
Qed.

(* Map.Avl.Annotated.Law.mapping.homomorphism *)
Theorem homomorphism
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {A : \Universe}
      {B : \Universe}
      {plus : A -> A -> A} {zero : A} {times : A -> A -> A} {one : A}
      {S : Semi.Ring plus zero times one}
      {plus' : B -> B -> B} {zero' : B} {times' : B -> B -> B} {one' : B}
      {S' : Semi.Ring plus' zero' times' one'} (f : A -> B) (m : Map.Avl K A),
      Semi.Ring.Homomorphism plus zero times one plus' zero' times' one' f ->
      sum plus' zero' (map f m) = f (sum plus zero m).
Proof.
  intros K E R O A B plus zero times one S plus' zero' times' one' S' f m H.
  match &H with | ha _ end.
  match &ha with | sums end.
  leibniz
    -> (sum.values (plus := &plus') (map &f &m)),
    -> (sum.values (plus := &plus) &m)
    in |- *.
  unfold map in |- *.
  leibniz (Map.Avl.Law.mapping.values &f &m) in |- *.
  leibniz (List.Law.folding.map.mapping &plus' &zero' (\fun (b : &B) . b) &f
    (Map.Avl.values &m)) in |- *.
  let proof facto
    := Identity.symmetry
        (List.Law.folding.map.homomorphism &plus &zero &plus' &zero' &f (\fun (a : &A) . a)
          (Map.Avl.values &m)
          &sums).
  ipso facto.
Qed.

End mapping. (* Map.Avl.Annotated.Law.mapping *)

Module pushing. (* Map.Avl.Annotated.Law.pushing *)

Module forward. (* Map.Avl.Annotated.Law.pushing.forward *)

(* Map.Avl.Annotated.Law.pushing.forward.specification *)
Theorem specification
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {A : \Universe}
      {K' : \Universe} {E' : Comparable K'} {R' : K' -> K' -> \Prop}
      {O' : Ordered R'} {plus : A -> A -> A} {zero : A} {times : A -> A -> A} {one : A}
      {S : Semi.Ring plus zero times one} (h : K -> K') (m : Map.Avl K A) (u : K'),
      annotation zero u (push.forward plus zero h m)
      = sum plus zero
          (scale times (\fun (k : K) . Support.iverson zero one ((h k) == u)) m).
Proof.
  intros K E R O A K' E' R' O' plus zero times one S h m u.
  lemma point
    : \forall (p : &K \Product &A), (p \in (&m \into \List[&K \Product &A]))%list ->
        Support.iverson &zero (\pi_2 p) ((&h (\pi_1 p)) == &u)
        = &times (Support.iverson &zero &one ((&h (\pi_1 p)) == &u))
            (\pi_2 p).
  {
    intros p _.
    match ((&h (\pi_1 p)) == &u) with | true | false end.
    - unfold Support.iverson in |- *.
      match (Monoid.identity (op := &times) (\pi_2 p)) with | o _ end.
      ipso &o.
    - unfold Support.iverson in |- *.
      match (Annihilative.annihilativity (\pi_2 p)) with | z _ end.
      ipso &z.
  }
  lemma e
    : annotation &zero &u (push.forward &plus &zero &h &m)
      = List.fold.map &plus &zero
          (\fun (p : &K \Product &A) .
            Support.iverson &zero (\pi_2 p) ((&h (\pi_1 p)) == &u))
          (&m \into \List[&K \Product &A]).
  {
    unfold push.forward in |- *.
    leibniz
      (accumulation.specification (plus := &plus) &h (\right) &m
        \empty &u)
      in |- *.
    leibniz (empty.annotation &zero &u) in |- *.
    match
      (Monoid.identity (op := &plus)
        (List.fold.map &plus &zero
          (\fun (p : &K \Product &A) .
            Support.iverson &zero (\pi_2 p)
              ((&h (\pi_1 p)) == &u))
          (&m \into \List[&K \Product &A])))
      with | z _ end.
    ipso &z.
  }
  leibniz &e in |- *.
  let proof facto
    := Identity.transitivity
        (List.Law.folding.map.extensionality &plus &zero
          (\fun (p : &K \Product &A) .
            Support.iverson &zero (\pi_2 p) ((&h (\pi_1 p)) == &u))
          (\fun (p : &K \Product &A) .
            &times
              (Support.iverson &zero &one ((&h (\pi_1 p)) == &u))
              (\pi_2 p))
          (&m \into \List[&K \Product &A]) &point)
        (Identity.symmetry
          (sum.scaling (plus := &plus) &times
            (\fun (k : &K) . Support.iverson &zero &one ((&h k) == &u)) &m)).
  ipso facto.
Qed.

(* Map.Avl.Annotated.Law.pushing.forward.congruence *)
Theorem congruence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {A : \Universe} {K' : \Universe} {E' : Comparable K'} {R' : K' -> K' -> \Prop}
      {O' : Ordered R'} {plus : A -> A -> A} {zero : A} {M : Monoid plus zero}
      (h : K -> K') (m1 : Map.Avl K A) (m2 : Map.Avl K A),
      Coincident zero m1 m2 ->
      Coincident zero (push.forward plus zero h m1) (push.forward plus zero h m2).
Proof.
  intros K E R O A K' E' R' O' plus zero M h m1 m2 c.
  let proof facto
    := accumulation.congruence &zero &h (\right) &m1 &m2
        \empty (\fun (k : &K) . Identity.reflexivity &zero) &c.
  ipso facto.
Qed.

(* Map.Avl.Annotated.Law.pushing.forward.composition *)
Theorem composition
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {A : \Universe}
      {K1 : \Universe} {E1 : Comparable K1} {R1 : K1 -> K1 -> \Prop}
      {O1 : Ordered R1} {K2 : \Universe} {E2 : Comparable K2}
      {R2 : K2 -> K2 -> \Prop} {O2 : Ordered R2}
      {plus : A -> A -> A} {zero : A} {times : A -> A -> A} {one : A}
      {S : Semi.Ring plus zero times one} (h1 : K -> K1) (h2 : K1 -> K2) (m : Map.Avl K A),
      Coincident zero
        (push.forward plus zero h2 (push.forward plus zero h1 m))
        (push.forward plus zero (\fun (k : K) . h2 (h1 k)) m).
Proof.
  intros K E R O A K1 E1 R1 O1 K2 E2 R2 O2 plus zero times one S h1 h2 m.
  unfold Coincident in |- *.
  intro w.
  leibniz
    -> (pushing.forward.specification (times := &times) &h2 (push.forward &plus &zero &h1 &m) &w),
    -> (pushing.forward.specification (times := &times) (\fun (k : &K) . &h2 (&h1 k)) &m &w)
    in |- *.
  unfold push.forward in |- *.
  leibniz
    (sum.weighting (plus := &plus)
      (\fun (k1 : &K1) . Support.iverson &zero &one ((&h2 k1) == &w)) &h1
      (\right) &m \empty)
    in |- *.
  match
    (Monoid.identity (op := &plus)
      (List.fold.map &plus &zero
        (\fun (p : &K \Product &A) .
          &times (Support.iverson &zero &one ((&h2 (&h1 (\pi_1 p))) == &w))
            (\pi_2 p))
        (&m \into \List[&K \Product &A])))
    with | z _ end.
  let proof facto
    := Identity.transitivity &z
        (Identity.symmetry
          (sum.scaling (plus := &plus) &times
            (\fun (k : &K) .
              Support.iverson &zero &one ((&h2 (&h1 k)) == &w))
            &m)).
  ipso facto.
Qed.

(* Map.Avl.Annotated.Law.pushing.forward.extensionality *)
Theorem extensionality
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {A : \Universe} {K' : \Universe} {E' : Comparable K'} {R' : K' -> K' -> \Prop}
      {O' : Ordered R'} {plus : A -> A -> A} {zero : A} {times : A -> A -> A} {one : A}
      {S : Semi.Ring plus zero times one} (h1 : K -> K') (h2 : K -> K') (m : Map.Avl K A),
      (\forall (k : K), h1 k = h2 k \Disjunction annotation zero k m = zero) ->
      Coincident zero (push.forward plus zero h1 m) (push.forward plus zero h2 m).
Proof.
  intros K E R O A K' E' R' O' plus zero times one S h1 h2 m h.
  unfold Coincident in |- *.
  intro u.
  lemma weights
    : \forall (k : &K),
        Support.iverson &zero &one ((&h1 k) == &u)
        = Support.iverson &zero &one ((&h2 k) == &u)
        \Disjunction annotation &zero k &m = &zero.
  {
    intro k.
    match (&h k) with | e | z end.
    - leibniz &e in |- *.
      ipso ((refl _) \disj _).
    - disj _, &z.
  }
  leibniz
    -> (pushing.forward.specification (times := &times) &h1 &m &u),
    -> (pushing.forward.specification (times := &times) &h2 &m &u)
    in |- *.
  let proof facto
    := sum.congruence _ _
        (scaling.extensionality
          (\fun (k : &K) . Support.iverson &zero &one ((&h1 k) == &u))
          (\fun (k : &K) . Support.iverson &zero &one ((&h2 k) == &u))
          &m &weights).
  ipso facto.
Qed.

(* A relation that [plus] keeps holds between two maps pushed forward when it
 * holds between their annotations at every key.
 *)
(* Map.Avl.Annotated.Law.pushing.forward.monotonicity *)
Theorem monotonicity
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {A : \Universe} {K' : \Universe} {E' : Comparable K'} {R' : K' -> K' -> \Prop}
      {O' : Ordered R'} {plus : A -> A -> A} {zero : A} {times : A -> A -> A} {one : A}
      {S : Semi.Ring plus zero times one} (Q : A -> A -> \Prop) (h : K -> K')
      (m1 : Map.Avl K A) (m2 : Map.Avl K A) (u : K'),
      Q zero zero ->
      (\forall (a : A) (b : A) (c : A) (d : A), Q a c -> Q b d -> Q (plus a b) (plus c d)) ->
      (\forall (k : K), Q (annotation zero k m1) (annotation zero k m2)) ->
      Q (annotation zero u (push.forward plus zero h m1))
        (annotation zero u (push.forward plus zero h m2)).
Proof.
  intros K E R O A K' E' R' O' plus zero times one S Q h m1 m2 u base step below.
  lemma weighted
    : \forall (k : &K),
        &Q
          (annotation &zero k
            (scale &times
              (\fun (j : &K) . Support.iverson &zero &one ((&h j) == &u))
              &m1))
          (annotation &zero k
            (scale &times
              (\fun (j : &K) . Support.iverson &zero &one ((&h j) == &u))
              &m2)).
  {
    intro k.
    leibniz
      -> (scaling.specification
        (\fun (j : &K) . Support.iverson &zero &one ((&h j) == &u)) &k &m1),
      -> (scaling.specification
        (\fun (j : &K) . Support.iverson &zero &one ((&h j) == &u)) &k &m2)
      in |- *.
    simpl.
    match ((&h &k) == &u) with | true | false end.
    - unfold Support.iverson in |- *.
      match (Monoid.identity (op := &times) (annotation &zero &k &m1)) with | o1 _ end.
      match (Monoid.identity (op := &times) (annotation &zero &k &m2)) with | o2 _ end.
      leibniz
        -> &o1,
        -> &o2
        in |- *.
      ipso (&below &k).
    - unfold Support.iverson in |- *.
      match (Annihilative.annihilativity (annotation &zero &k &m1)) with | z1 _ end.
      match (Annihilative.annihilativity (annotation &zero &k &m2)) with | z2 _ end.
      leibniz
        -> &z1,
        -> &z2
        in |- *.
      ipso &base.
  }
  leibniz
    -> (pushing.forward.specification (times := &times) &h &m1 &u),
    -> (pushing.forward.specification (times := &times) &h &m2 &u)
    in |- *.
  ipso (sum.monotonicity &Q _ _ &base &step &weighted).
Qed.

(* Where [g] takes [h k] back to [k] at every key whose annotation is not
 * [zero], the annotation at [u] comes from the key [g u] alone.
 *)
(* Map.Avl.Annotated.Law.pushing.forward.inversion *)
Theorem inversion
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {A : \Universe} {K' : \Universe} {E' : Comparable K'} {R' : K' -> K' -> \Prop}
      {O' : Ordered R'} {plus : A -> A -> A} {zero : A} {times : A -> A -> A} {one : A}
      {S : Semi.Ring plus zero times one} (h : K -> K') (g : K' -> K) (m : Map.Avl K A)
      (u : K'),
      (\forall (k : K), g (h k) = k \Disjunction annotation zero k m = zero) ->
      annotation zero u (push.forward plus zero h m)
      = Support.iverson zero (annotation zero (g u) m) ((h (g u)) == u).
Proof.
  intros K E R O A K' E' R' O' plus zero times one S h g m u inverse.
  lemma weights
    : \forall (k : &K),
        Support.iverson &zero &one ((&h k) == &u)
        = Support.iverson &zero
            (Support.iverson &zero &one ((&h (&g &u)) == &u))
            (k == (&g &u))
        \Disjunction annotation &zero k &m = &zero.
  {
    intro k.
    match (&inverse &k) with | e | z end.
    - match (&k == (&g &u)) with | true | false end |- d.
      + let proof ek := modus aequans (Setoid.Decidable.reflection &k (&g &u)), &d.
        leibniz &ek in |- *.
        ipso ((refl _) \disj _).
      + match ((&h &k) == &u) with | true | false end |- d'.
        * let proof hk := modus aequans (Setoid.Decidable.reflection (&h &k) &u), &d'.
          leibniz &hk in &e.
          match (Setoid.Decidable.reflection &k (&g &u)) with | _ back end.
          let proof t := &back (Identity.symmetry &e).
          leibniz &d in &t.
          ex &t quodlibet.
        * ipso ((refl _) \disj _).
    - disj _, &z.
  }
  lemma moved
    : sum &plus &zero
        (scale &times
          (\fun (k : &K) . Support.iverson &zero &one ((&h k) == &u)) &m)
      = sum &plus &zero
          (scale &times
            (\fun (k : &K) .
              Support.iverson &zero
                (Support.iverson &zero &one ((&h (&g &u)) == &u))
                (k == (&g &u)))
            &m).
  {
    let proof facto
      := sum.congruence _ _
          (scaling.extensionality
            (\fun (k : &K) . Support.iverson &zero &one ((&h k) == &u))
            (\fun (k : &K) .
              Support.iverson &zero
                (Support.iverson &zero &one ((&h (&g &u)) == &u))
                (k == (&g &u)))
            &m &weights).
    ipso facto.
  }
  lemma point
    : \forall (p : &K \Product &A), (p \in (&m \into \List[&K \Product &A]))%list ->
        &times
          (Support.iverson &zero
            (Support.iverson &zero &one ((&h (&g &u)) == &u))
            ((\pi_1 p) == (&g &u)))
          (\pi_2 p)
        = &times (Support.iverson &zero &one ((&h (&g &u)) == &u))
            (Support.iverson &zero (\pi_2 p)
              ((\pi_1 p) == (&g &u))).
  {
    intros p _.
    match ((\pi_1 &p) == (&g &u)) with | true | false end;
      try? [quod idem est].
    match (Annihilative.annihilativity (\pi_2 &p)) with | zl _ end.
    match
      (Annihilative.annihilativity
        (Support.iverson &zero &one ((&h (&g &u)) == &u)))
      with | _ zr end.
    ipso (Identity.transitivity &zl (Identity.symmetry &zr)).
  }
  lemma selection
    : sum &plus &zero
        (scale &times
          (\fun (k : &K) .
            Support.iverson &zero
              (Support.iverson &zero &one ((&h (&g &u)) == &u))
              (k == (&g &u)))
          &m)
      = &times (Support.iverson &zero &one ((&h (&g &u)) == &u))
          (annotation &zero (&g &u) &m).
  {
    leibniz
      -> (sum.scaling (plus := &plus) &times
        (\fun (k : &K) .
          Support.iverson &zero
            (Support.iverson &zero &one ((&h (&g &u)) == &u))
            (k == (&g &u)))
        &m),
      -> (annotation.expansion (plus := &plus) (&g &u) &m)
      in |- *.
    leibniz (symm (List.Law.folding.map.homogeneity.left
          (Support.iverson &zero &one ((&h (&g &u)) == &u))
          (\fun (p : &K \Product &A) .
            Support.iverson &zero (\pi_2 p)
              ((\pi_1 p) == (&g &u)))
          (&m \into \List[&K \Product &A]))) in |- *.
    let proof facto
      := List.Law.folding.map.extensionality &plus &zero
          (\fun (p : &K \Product &A) .
            &times
              (Support.iverson &zero
                (Support.iverson &zero &one ((&h (&g &u)) == &u))
                ((\pi_1 p) == (&g &u)))
              (\pi_2 p))
          (\fun (p : &K \Product &A) .
            &times (Support.iverson &zero &one ((&h (&g &u)) == &u))
              (Support.iverson &zero (\pi_2 p)
                ((\pi_1 p) == (&g &u))))
          (&m \into \List[&K \Product &A]) &point.
    ipso facto.
  }
  leibniz
    -> (pushing.forward.specification (times := &times) &h &m &u),
    -> &moved,
    -> &selection
    in |- *.
  match ((&h (&g &u)) == &u) with | true | false end.
  - match (Monoid.identity (op := &times) (annotation &zero (&g &u) &m)) with | o _ end.
    ipso &o.
  - match (Annihilative.annihilativity (annotation &zero (&g &u) &m)) with | z _ end.
    ipso &z.
Qed.

End forward. (* Map.Avl.Annotated.Law.pushing.forward *)

End pushing. (* Map.Avl.Annotated.Law.pushing *)

Module convolution. (* Map.Avl.Annotated.Law.convolution *)

(* Map.Avl.Annotated.Law.convolution.specification *)
Theorem specification
  : \forall {K1 : \Universe} {E1 : Comparable K1} {R1 : K1 -> K1 -> \Prop} {O1 : Ordered R1}
    {K2 : \Universe}
      {E2 : Comparable K2} {R2 : K2 -> K2 -> \Prop} {O2 : Ordered R2} {A : \Universe}
      {K' : \Universe} {E' : Comparable K'} {R' : K' -> K' -> \Prop}
      {O' : Ordered R'} {plus : A -> A -> A} {zero : A} {times : A -> A -> A} {one : A}
      {S : Semi.Ring plus zero times one} (h : K1 -> K2 -> K') (m1 : Map.Avl K1 A)
      (m2 : Map.Avl K2 A) (u : K'),
      annotation zero u (convolve plus zero times h m1 m2)
      = sum plus zero
          (scale times
            (\fun (k2 : K2) .
              annotation zero u (push.forward plus zero (\fun (k1 : K1) . h k1 k2) m1))
            m2).
Proof.
  intros K1 E1 R1 O1 K2 E2 R2 O2 A K' E' R' O' plus zero times one S h m1 m2 u.
  lemma general
    : \forall (l : \List[&K1 \Product &A]) (acc : Map.Avl &K' &A),
        annotation &zero &u
          (List.fold.left
            (\fun (acc0 : Map.Avl &K' &A) (p : &K1 \Product &A) .
              accumulate &plus &zero (&h (\pi_1 p))
                (\fun (_ : &K2) (b : &A) . &times (\pi_2 p) b) &m2 acc0)
            acc l)
        = &plus (annotation &zero &u acc)
            (List.fold.map &plus &zero
              (\fun (p1 : &K1 \Product &A) .
                List.fold.map &plus &zero
                  (\fun (p2 : &K2 \Product &A) .
                    Support.iverson &zero (&times (\pi_2 p1) (\pi_2 p2))
                      ((&h (\pi_1 p1) (\pi_1 p2)) == &u))
                  (&m2 \into \List[&K2 \Product &A]))
              l).
  {
    intro l.
    match &l with | | p l' by IH end by List.induction.
    - intro acc.
      match (Monoid.identity (op := &plus) (annotation &zero &u acc)) with | _ r end.
      ipso &r.
    - intro acc.
      let proof i
        := &IH
            (accumulate &plus &zero (&h (\pi_1 &p))
              (\fun (_ : &K2) (b : &A) . &times (\pi_2 &p) b) &m2 acc).
      leibniz
        (accumulation.specification (plus := &plus) (&h (\pi_1 &p))
          (\fun (_ : &K2) (b : &A) . &times (\pi_2 &p) b) &m2 acc &u)
        in &i.
      leibniz
        (List.Law.folding.map.case.recurrence &plus &zero
          (\fun (p1 : &K1 \Product &A) . List.fold.map &plus &zero (\fun (p2 : &K2 \Product &A) . Support.iverson &zero (&times (\pi_2 p1) (\pi_2 p2)) ((&h (\pi_1 p1) (\pi_1 p2)) == &u)) (&m2 \into \List[&K2 \Product &A])) &p &l')
        in |- *.
      let proof facto := Identity.transitivity &i (Associative.associativity (op := &plus) _ _ _).
      ipso facto.
  }
  lemma lhs
    : annotation &zero &u (convolve &plus &zero &times &h &m1 &m2)
      = List.fold.map &plus &zero
          (\fun (p1 : &K1 \Product &A) .
            List.fold.map &plus &zero
              (\fun (p2 : &K2 \Product &A) .
                Support.iverson &zero (&times (\pi_2 p1) (\pi_2 p2))
                  ((&h (\pi_1 p1) (\pi_1 p2)) == &u))
              (&m2 \into \List[&K2 \Product &A]))
          (&m1 \into \List[&K1 \Product &A]).
  {
    let proof g := &general (&m1 \into \List[&K1 \Product &A]) \empty.
    leibniz (empty.annotation &zero &u) in &g.
    match
      (Monoid.identity (op := &plus)
        (List.fold.map &plus &zero
          (\fun (p1 : &K1 \Product &A) .
            List.fold.map &plus &zero
              (\fun (p2 : &K2 \Product &A) .
                Support.iverson &zero (&times (\pi_2 p1) (\pi_2 p2))
                  ((&h (\pi_1 p1) (\pi_1 p2)) == &u))
              (&m2 \into \List[&K2 \Product &A]))
          (&m1 \into \List[&K1 \Product &A])))
      with | z _ end.
    ipso (Identity.transitivity &g &z).
  }
  lemma cell
    : \forall (a1 : &A) (b2 : &A) (b : \Bool),
        &times (&times (Support.iverson &zero &one b) a1) b2
        = Support.iverson &zero (&times a1 b2) b.
  {
    intros a1 b2 b.
    match &b with | | end.
    - apply \delta-reduction Support.iverson to |- *.
      apply \beta-reduction to |- *.
      apply \iota-reduction to |- *.
      match (Monoid.identity (op := &times) a1) with | o _ end.
      leibniz &o in |- *.
      quod idem est.
    - apply \delta-reduction Support.iverson to |- *.
      apply \beta-reduction to |- *.
      apply \iota-reduction to |- *.
      match (Annihilative.annihilativity a1) with | z _ end.
      leibniz &z in |- *.
      match (Annihilative.annihilativity b2) with | z' _ end.
      ipso &z'.
  }
  lemma inner
    : \forall (k2 : &K2),
        annotation &zero &u (push.forward &plus &zero (\fun (k1 : &K1) . &h k1 k2) &m1)
        = List.fold.map &plus &zero
            (\fun (p1 : &K1 \Product &A) .
              &times (Support.iverson &zero &one ((&h (\pi_1 p1) k2) == &u))
                (\pi_2 p1))
            (&m1 \into \List[&K1 \Product &A]).
  {
    intro k2.
    let proof facto
      := Identity.transitivity
          (pushing.forward.specification (times := &times) (\fun (k1 : &K1) . &h k1 k2) &m1 &u)
          (sum.scaling (plus := &plus) &times
            (\fun (k1 : &K1) .
              Support.iverson &zero &one (((\fun (k0 : &K1) . &h k0 k2) k1) == &u))
            &m1).
    ipso facto.
  }
  lemma point
    : \forall (p2 : &K2 \Product &A), (p2 \in (&m2 \into \List[&K2 \Product &A]))%list ->
        &times
          (annotation &zero &u
            (push.forward &plus &zero (\fun (k1 : &K1) . &h k1 (\pi_1 p2)) &m1))
          (\pi_2 p2)
        = List.fold.map &plus &zero
            (\fun (p1 : &K1 \Product &A) .
              Support.iverson &zero (&times (\pi_2 p1) (\pi_2 p2))
                ((&h (\pi_1 p1) (\pi_1 p2)) == &u))
            (&m1 \into \List[&K1 \Product &A]).
  {
    intros p2 _.
    leibniz (&inner (\pi_1 p2)) in |- *.
    leibniz (symm (List.Law.folding.map.homogeneity.right (\pi_2 p2)
          (\fun (p1 : &K1 \Product &A) .
            &times
              (Support.iverson &zero &one
                ((&h (\pi_1 p1) (\pi_1 p2)) == &u))
              (\pi_2 p1))
          (&m1 \into \List[&K1 \Product &A]))) in |- *.
    lemma each
      : \forall (p1 : &K1 \Product &A), (p1 \in (&m1 \into \List[&K1 \Product &A]))%list ->
          &times
            (&times
              (Support.iverson &zero &one
                ((&h (\pi_1 p1) (\pi_1 p2)) == &u))
              (\pi_2 p1))
            (\pi_2 p2)
          = Support.iverson &zero (&times (\pi_2 p1) (\pi_2 p2))
              ((&h (\pi_1 p1) (\pi_1 p2)) == &u).
    {
      intros p1 _.
      let proof facto
        := &cell (\pi_2 p1) (\pi_2 p2)
            ((&h (\pi_1 p1) (\pi_1 p2)) == &u).
      ipso facto.
    }
    let proof facto
      := List.Law.folding.map.extensionality &plus &zero
          (\fun (p1 : &K1 \Product &A) .
            &times
              (&times
                (Support.iverson &zero &one
                  ((&h (\pi_1 p1) (\pi_1 p2)) == &u))
                (\pi_2 p1))
              (\pi_2 p2))
          (\fun (p1 : &K1 \Product &A) .
            Support.iverson &zero (&times (\pi_2 p1) (\pi_2 p2))
              ((&h (\pi_1 p1) (\pi_1 p2)) == &u))
          (&m1 \into \List[&K1 \Product &A]) &each.
    ipso facto.
  }
  leibniz &lhs in |- *.
  leibniz
    (sum.scaling (plus := &plus) &times
      (\fun (k2 : &K2) .
        annotation &zero &u (push.forward &plus &zero (\fun (k1 : &K1) . &h k1 k2) &m1))
      &m2)
    in |- *.
  let proof facto
    := Identity.transitivity
        (List.Law.folding.map.interchange
          (\fun (p1 : &K1 \Product &A) (p2 : &K2 \Product &A) .
            Support.iverson &zero (&times (\pi_2 p1) (\pi_2 p2))
              ((&h (\pi_1 p1) (\pi_1 p2)) == &u))
          (&m1 \into \List[&K1 \Product &A]) (&m2 \into \List[&K2 \Product &A]))
        (Identity.symmetry
          (List.Law.folding.map.extensionality &plus &zero
            (\fun (p2 : &K2 \Product &A) .
              &times
                (annotation &zero &u
                  (push.forward &plus &zero (\fun (k1 : &K1) . &h k1 (\pi_1 p2)) &m1))
                (\pi_2 p2))
            (\fun (p2 : &K2 \Product &A) .
              List.fold.map &plus &zero
                (\fun (p1 : &K1 \Product &A) .
                  Support.iverson &zero (&times (\pi_2 p1) (\pi_2 p2))
                    ((&h (\pi_1 p1) (\pi_1 p2)) == &u))
                (&m1 \into \List[&K1 \Product &A]))
            (&m2 \into \List[&K2 \Product &A]) &point)).
  ipso facto.
Qed.

(* Map.Avl.Annotated.Law.convolution.congruence *)
Theorem congruence
  : \forall {K1 : \Universe} {E1 : Comparable K1} {R1 : K1 -> K1 -> \Prop}
      {O1 : Ordered R1} {K2 : \Universe} {E2 : Comparable K2}
      {R2 : K2 -> K2 -> \Prop} {O2 : Ordered R2} {A : \Universe}
      {K' : \Universe} {E' : Comparable K'} {R' : K' -> K' -> \Prop}
      {O' : Ordered R'} {plus : A -> A -> A} {zero : A} {times : A -> A -> A} {one : A}
      {S : Semi.Ring plus zero times one} (h : K1 -> K2 -> K') (m1 : Map.Avl K1 A)
      (m1' : Map.Avl K1 A) (m2 : Map.Avl K2 A) (m2' : Map.Avl K2 A),
      Coincident zero m1 m1' -> Coincident zero m2 m2' ->
      Coincident zero (convolve plus zero times h m1 m2)
        (convolve plus zero times h m1' m2').
Proof.
  intros K1 E1 R1 O1 K2 E2 R2 O2 A K' E' R' O' plus zero times one S h m1 m1' m2 m2' c1 c2.
  unfold Coincident in |- *.
  intro u.
  leibniz
    -> (convolution.specification (one := &one) &h &m1 &m2 &u),
    -> (convolution.specification (one := &one) &h &m1' &m2' &u)
    in |- *.
  lemma same
    : \forall (p : &K2 \Product &A), (p \in (&m2' \into \List[&K2 \Product &A]))%list ->
        &times
          (annotation &zero &u
            (push.forward &plus &zero (\fun (k1 : &K1) . &h k1 (\pi_1 p)) &m1))
          (\pi_2 p)
        = &times
            (annotation &zero &u
              (push.forward &plus &zero (\fun (k1 : &K1) . &h k1 (\pi_1 p)) &m1'))
            (\pi_2 p).
  {
    intros p _.
    leibniz
      (pushing.forward.congruence (\fun (k1 : &K1) . &h k1 (\pi_1 p)) &m1 &m1' &c1 &u)
      in |- *.
    quod idem est.
  }
  let proof facto
    := Identity.transitivity
        (sum.congruence
          (scale &times
            (\fun (k2 : &K2) .
              annotation &zero &u
                (push.forward &plus &zero (\fun (k1 : &K1) . &h k1 k2) &m1))
            &m2)
          (scale &times
            (\fun (k2 : &K2) .
              annotation &zero &u
                (push.forward &plus &zero (\fun (k1 : &K1) . &h k1 k2) &m1))
            &m2')
          (scaling.congruence
            (\fun (k2 : &K2) .
              annotation &zero &u
                (push.forward &plus &zero (\fun (k1 : &K1) . &h k1 k2) &m1))
            &m2 &m2' &c2))
        (Identity.transitivity
          (sum.scaling (plus := &plus) &times
            (\fun (k2 : &K2) .
              annotation &zero &u
                (push.forward &plus &zero (\fun (k1 : &K1) . &h k1 k2) &m1))
            &m2')
          (Identity.transitivity
            (List.Law.folding.map.extensionality &plus &zero
              (\fun (p : &K2 \Product &A) .
                &times
                  (annotation &zero &u
                    (push.forward &plus &zero (\fun (k1 : &K1) . &h k1 (\pi_1 p)) &m1))
                  (\pi_2 p))
              (\fun (p : &K2 \Product &A) .
                &times
                  (annotation &zero &u
                    (push.forward &plus &zero (\fun (k1 : &K1) . &h k1 (\pi_1 p)) &m1'))
                  (\pi_2 p))
              (&m2' \into \List[&K2 \Product &A]) &same)
            (Identity.symmetry
              (sum.scaling (plus := &plus) &times
                (\fun (k2 : &K2) .
                  annotation &zero &u
                    (push.forward &plus &zero (\fun (k1 : &K1) . &h k1 k2) &m1'))
                &m2')))).
  ipso facto.
Qed.

End convolution. (* Map.Avl.Annotated.Law.convolution *)

Module normalization. (* Map.Avl.Annotated.Law.normalization *)

(* The pairs [normalize] keeps are those whose value is the annotation and is
 * not [zero].
 *)
(* Map.Avl.Annotated.Law.normalization.membership *)
Theorem membership
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {A : \Universe} {D : Comparable A} (zero : A)
      (m : Map.Avl K A) (k : K) (v : A),
      ((k \product v)
        \in List.filter (\fun (p : K \Product A) . Support.test zero (\pi_2 p))
          (m \into \List[K \Product A]))%list
      \Biconditional annotation zero k m = v \Conjunction Support.test zero v = true.
Proof.
  intros K E R O A D zero m k v.
  let proof f
    := List.Law.filtering.specification
        (\fun (p : &K \Product &A) . Support.test &zero (\pi_2 p))
        (&k \product &v) (&m \into \List[&K \Product &A]).
  let proof r := Map.Avl.Law.conversion.retrieval &k &v &m.
  divide et impera.
  - intro c.
    match (modus aequans &f, &c) with | inl t end.
    let proof found := modus aequans &r, &inl.
    divide et impera.
    + unfold annotation in |- *.
      leibniz &found in |- *.
      quod idem est.
    + ipso &t.
  - intro w.
    match &w with | a t end.
    unfold annotation in &a.
    match (Map.Avl.find &k &m) with | | v' end |- g.
    + let proof z
        : &zero = &v
        := &a.
      leibniz (symm &z) in &t.
      leibniz
        (modus aequans (Support.Law.testing.refutation &zero &zero), (Identity.reflexivity &zero))
        in &t.
      ex &t quodlibet.
    + let proof z
        : &v' = &v
        := &a.
      leibniz &z in &g.
      lemma both
        : ((&k \product &v) \in (&m \into \List[&K \Product &A]))%list
          \Conjunction (\fun (p : &K \Product &A) . Support.test &zero (\pi_2 p))
                        (&k \product &v)
                        = true.
      {
        let proof facto
          := (modus aequans (Map.Avl.Law.conversion.retrieval &k &v &m), &g) \conj &t.
        ipso facto.
      }
      ipso (modus aequans &f, &both).
Qed.

(* Map.Avl.Annotated.Law.normalization.presence *)
Theorem presence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {A : \Universe} {D : Comparable A} (zero : A)
      (m : Map.Avl K A) (k : K),
      Support.test zero (annotation zero k m) = true ->
      Map.Avl.find k (normalize zero m) = Some (annotation zero k m).
Proof.
  intros K E R O A D zero m k t.
  let proof s
    := List.Law.sortedness.filtering
        (\fun (p : &K \Product &A) (q : &K \Product &A) .
          ((\pi_1 p) \precedes (\pi_1 q)))
        (\fun (p : &K \Product &A) . Support.test &zero (\pi_2 p))
        (&m \into \List[&K \Product &A]) (Map.Avl.Law.conversion.order &m).
  let proof c
    := modus aequans (normalization.membership &zero &m &k (annotation &zero &k &m)),
        ((Identity.reflexivity (annotation &zero &k &m)) \conj &t).
  let proof facto
    := Map.Avl.Law.insertion.iteration.presence
        &k (annotation &zero &k &m) \empty
        (List.filter (\fun (p : &K \Product &A) . Support.test &zero (\pi_2 p))
          (&m \into \List[&K \Product &A]))
        &s &c.
  ipso facto.
Qed.

(* Map.Avl.Annotated.Law.normalization.absence *)
Theorem absence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {A : \Universe} {D : Comparable A} (zero : A)
      (m : Map.Avl K A) (k : K),
      Support.test zero (annotation zero k m) = false ->
      Map.Avl.find k (normalize zero m) = None.
Proof.
  intros K E R O A D zero m k t.
  lemma none
    : \forall (v : &A),
        \neg ((&k \product v)
          \in List.filter (\fun (p : &K \Product &A) . Support.test &zero (\pi_2 p))
            (&m \into \List[&K \Product &A]))%list.
  {
    intro v.
    intro c.
    match (modus aequans (normalization.membership &zero &m &k v), &c) with | a tv end.
    leibniz
      -> &a,
      -> &tv
      in &t.
    ex &t quodlibet.
  }
  let proof facto
    := Identity.transitivity
        (Map.Avl.Law.insertion.iteration.absence &k \empty
          (List.filter (\fun (p : &K \Product &A) . Support.test &zero (\pi_2 p))
            (&m \into \List[&K \Product &A]))
          &none)
        (Map.Avl.Law.empty.search &A &k).
  ipso facto.
Qed.

(* Map.Avl.Annotated.Law.normalization.coincidence *)
Theorem coincidence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {A : \Universe} {D : Comparable A} (zero : A)
      (m : Map.Avl K A),
      Coincident zero (normalize zero m) m.
Proof.
  intros K E R O A D zero m.
  unfold Coincident in |- *.
  intro k.
  match (Support.test &zero (annotation &zero &k &m)) with | | end |- t.
  - unfold annotation at 1 in |- *.
    leibniz (normalization.presence &zero &m &k &t) in |- *.
    quod idem est.
  - unfold annotation at 1 in |- *.
    leibniz (normalization.absence &zero &m &k &t) in |- *.
    let proof facto
      := Identity.symmetry
          (modus aequans (Support.Law.testing.refutation &zero (annotation &zero &k &m)), &t).
    ipso facto.
Qed.

(* Map.Avl.Annotated.Law.normalization.support *)
Theorem support
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {A : \Universe} {D : Comparable A} (zero : A)
      (m : Map.Avl K A) (k : K),
      Map.Avl.test.member k (normalize zero m) = Support.test zero (annotation zero k m).
Proof.
  intros K E R O A D zero m k.
  match (Support.test &zero (annotation &zero &k &m)) with | | end |- t.
  - unfold Map.Avl.test.member in |- *.
    leibniz (normalization.presence &zero &m &k &t) in |- *.
    quod idem est.
  - unfold Map.Avl.test.member in |- *.
    leibniz (normalization.absence &zero &m &k &t) in |- *.
    quod idem est.
Qed.

(* Map.Avl.Annotated.Law.normalization.canonicity *)
Theorem canonicity
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {A : \Universe} {D : Comparable A} (zero : A)
      (m1 : Map.Avl K A) (m2 : Map.Avl K A),
      Coincident zero m1 m2 -> normalize zero m1 = normalize zero m2.
Proof.
  intros K E R O A D zero m1 m2 h.
  unfold Coincident in &h.
  lemma same
    : \forall (p : &K \Product &A),
        (p \in List.filter (\fun (q : &K \Product &A) . Support.test &zero (\pi_2 q))
          (&m1 \into \List[&K \Product &A]))%list
        \Biconditional (p \in List.filter (\fun (q : &K \Product &A) . Support.test &zero (\pi_2 q))
              (&m2 \into \List[&K \Product &A]))%list.
  {
    intro p.
    match &p with | introduction k v end.
    let proof r1 := normalization.membership &zero &m1 &k &v.
    let proof r2 := normalization.membership &zero &m2 &k &v.
    divide et impera.
    - intro c.
      match (modus aequans &r1, &c) with | a t end.
      leibniz (&h &k) in &a.
      ipso (modus aequans &r2, (&a \conj &t)).
    - intro c.
      match (modus aequans &r2, &c) with | a t end.
      leibniz (symm (&h &k)) in &a.
      ipso (modus aequans &r1, (&a \conj &t)).
  }
  let proof lists
    := List.Law.sortedness.uniqueness
        (\fun (p : &K \Product &A) (q : &K \Product &A) .
          ((\pi_1 p) \precedes (\pi_1 q)))
        (\fun (p : &K \Product &A) . Ordered.Law.order.strict.irreflexivity (\pi_1 p))
        (\fun (p : &K \Product &A) (q : &K \Product &A) (r : &K \Product &A) .
          Ordered.Law.order.strict.transitivity (\pi_1 p) (\pi_1 q) (\pi_1 r))
        (List.filter (\fun (q : &K \Product &A) . Support.test &zero (\pi_2 q))
          (&m1 \into \List[&K \Product &A]))
        (List.filter (\fun (q : &K \Product &A) . Support.test &zero (\pi_2 q))
          (&m2 \into \List[&K \Product &A]))
        (List.Law.sortedness.filtering
          (\fun (p : &K \Product &A) (q : &K \Product &A) .
            ((\pi_1 p) \precedes (\pi_1 q)))
          (\fun (q : &K \Product &A) . Support.test &zero (\pi_2 q))
          (&m1 \into \List[&K \Product &A]) (Map.Avl.Law.conversion.order &m1))
        (List.Law.sortedness.filtering
          (\fun (p : &K \Product &A) (q : &K \Product &A) .
            ((\pi_1 p) \precedes (\pi_1 q)))
          (\fun (q : &K \Product &A) . Support.test &zero (\pi_2 q))
          (&m2 \into \List[&K \Product &A]) (Map.Avl.Law.conversion.order &m2))
        &same.
  ipso (congru (\into Map.Avl &K &A), &lists).
Qed.

(* Map.Avl.Annotated.Law.normalization.idempotence *)
Theorem idempotence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {A : \Universe} {D : Comparable A} (zero : A)
      (m : Map.Avl K A),
      normalize zero (normalize zero m) = normalize zero m.
Proof.
  intros K E R O A D zero m.
  let proof facto
    := normalization.canonicity &zero (normalize &zero &m) &m (normalization.coincidence &zero &m).
  ipso facto.
Qed.

End normalization. (* Map.Avl.Annotated.Law.normalization *)

Module coincidence. (* Map.Avl.Annotated.Law.coincidence *)

(* Map.Avl.Annotated.Law.coincidence.reflexivity *)
Theorem reflexivity
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {A : \Universe}
      (zero : A)
      (m : Map.Avl K A),
      Coincident zero m m.
Proof.
  intros K E R O A zero m.
  unfold Coincident in |- *.
  intro k.
  quod idem est.
Qed.

(* Map.Avl.Annotated.Law.coincidence.symmetry *)
Theorem symmetry
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {A : \Universe}
      (zero : A)
      (m1 : Map.Avl K A) (m2 : Map.Avl K A),
      Coincident zero m1 m2 -> Coincident zero m2 m1.
Proof.
  intros K E R O A zero m1 m2 h.
  unfold Coincident in &h |- *.
  intro k.
  ipso (&h &k).
Qed.

(* Map.Avl.Annotated.Law.coincidence.transitivity *)
Theorem transitivity
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {A : \Universe}
      (zero : A)
      (m1 : Map.Avl K A) (m2 : Map.Avl K A) (m3 : Map.Avl K A),
      Coincident zero m1 m2 -> Coincident zero m2 m3 -> Coincident zero m1 m3.
Proof.
  intros K E R O A zero m1 m2 m3 h12 h23.
  unfold Coincident in &h12, &h23 |- *.
  intro k.
  ipso (Identity.transitivity (&h12 &k) (&h23 &k)).
Qed.

(* Map.Avl.Annotated.Law.coincidence.reflection *)
Theorem reflection
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {A : \Universe} {D : Comparable A} (zero : A)
      (m1 : Map.Avl K A) (m2 : Map.Avl K A),
      test.coincident zero m1 m2 = true \Biconditional Coincident zero m1 m2.
Proof.
  intros K E R O A D zero m1 m2.
  unfold test.coincident in |- *.
  let proof r
    := Map.Avl.Law.equality.reflection (normalize &zero &m1) (normalize &zero &m2).
  divide et impera.
  - intro t.
    let proof e := modus aequans &r, &t.
    lemma between : Coincident &zero (normalize &zero &m1) (normalize &zero &m2).
    {
      unfold Coincident in |- *.
      intro k.
      unfold annotation in |- *.
      let proof ek := &e &k.
      leibniz &ek in |- *.
      quod idem est.
    }
    let proof c1
      := coincidence.symmetry &zero (normalize &zero &m1) &m1 (normalization.coincidence &zero &m1).
    let proof c12
      := coincidence.transitivity &zero &m1 (normalize &zero &m1) (normalize &zero &m2)
          &c1 &between.
    let proof facto
      := coincidence.transitivity &zero &m1 (normalize &zero &m2) &m2 &c12
          (normalization.coincidence &zero &m2).
    ipso facto.
  - intro c.
    let proof n := normalization.canonicity &zero &m1 &m2 &c.
    lemma same : Map.Avl.Equivalent (normalize &zero &m1) (normalize &zero &m2).
    {
      unfold Map.Avl.Equivalent in |- *.
      intro k.
      leibniz &n in |- *.
      quod idem est.
    }
    ipso (modus aequans &r, &same).
Qed.

End coincidence. (* Map.Avl.Annotated.Law.coincidence *)

End Law2. (* Map.Avl.Annotated.Law *)
Import Law2.

Module Law := Law1 <+ Law2. (* Map.Avl.Annotated.Law *)

End Annotated. (* Map.Avl.Annotated *)

End Avl. (* Map.Avl *)

End Map. (* Map *)

#[export]
Instance Map_Avl_Annotated_Coincident_equivalence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {A : \Universe}
      (zero : A),
      Equivalence (@Map.Avl.Annotated.Coincident K E R O A zero) :=
  \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {A : \Universe}
    (zero : A) .
    ({| Equivalence.reflexivity :=
          {| Reflexive.reflexivity := Map.Avl.Annotated.Law.coincidence.reflexivity zero |}
      ; Equivalence.symmetry :=
          {| Symmetric.symmetry := Map.Avl.Annotated.Law.coincidence.symmetry zero |}
      ; Equivalence.transitivity :=
          {| Transitive.transitivity := Map.Avl.Annotated.Law.coincidence.transitivity zero |} |}).
