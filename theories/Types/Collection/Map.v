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
From Principia Require Import Types.Collection.Interval.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Collection.Tree.
From Principia Require Import Types.Collection.Tree.Avl.
From Principia Require Import Types.Collection.Tree.Bst.
From Principia Require Import Types.Derived.Support.
From Principia Require Import Types.Former.Assert.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Number.Nat0.Fast.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Container.
From Principia Require Import Types.Typeclass.Iterable.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Sized.

Local Unset Elimination Schemes.

Local Open Scope principia_container_scope.

Module Map. (* Map *)

(* A map from keys to values kept in the order [compare] decides on the keys: an
 * AVL tree of pairs of a key and its value, together with the proof that
 * the tree of its keys passes [Tree.Avl.test.valid], so that no key occurs twice.
 *)
Module Sorted. (* Map.Sorted *)

(* The proof is a [Bool] check under [Assert], whose proofs are all equal,
 * so two maps with the same tree are the same map.
 *)
(* Map.Sorted.T *)
Inductive T {K : Type} (compare : K -> K -> Comparison) (V : Type) : Type :=
  | introduction
      : forall (t : Tree.Avl (Product K V)),
          Assert (Tree.Avl.test.valid compare (Tree.Avl.map Product.first t)) -> T compare V.

Arguments introduction {K} {compare} {V} t p.

Abbreviation Sorted := T.

(* The walks on a tree of pairs, each comparing a key with the first
 * component at every node. Their laws come with them, since the operations
 * of [Map.Sorted] build their proofs from those laws.
 *)
Module tree. (* Map.Sorted.tree *)

(* [insert] walks the path that the comparison picks and puts the pair at
 * the leaf it ends on, rebalancing each node on the way back up. A pair
 * whose key the tree already holds replaces the pair there.
 *)
(* Map.Sorted.tree.insert *)
(* [forall {K : Type} {V : Type},
 *   (K -> K -> Comparison) -> K -> V -> Tree.Avl (Product K V) -> Tree.Avl (Product K V)]
 *)
Fixpoint insert {K : Type} {V : Type} (compare : K -> K -> Comparison) (k : K) (v : V)
  (t : Tree.Avl (Product K V)) : Tree.Avl (Product K V) :=
  match t with
  | Tree.Avl.Leaf         => Tree.Avl.node Tree.Avl.Leaf (Product.introduction k v) Tree.Avl.Leaf
  | Tree.Avl.Node l b r h =>
      match compare k (Product.first b) with
      | Comparison.Less    => Tree.Avl.balance (insert compare k v l) b r
      | Comparison.Equal   => Tree.Avl.Node l (Product.introduction k v) r h
      | Comparison.Greater => Tree.Avl.balance l b (insert compare k v r)
      end
  end.

(* [remove] walks the path that the comparison picks. Where it finds the
 * key, the node goes and its two subtrees are joined; each node on the way
 * back up is rebalanced.
 *)
(* Map.Sorted.tree.remove *)
(* [forall {K : Type} {V : Type},
 *   (K -> K -> Comparison) -> K -> Tree.Avl (Product K V) -> Tree.Avl (Product K V)]
 *)
Fixpoint remove {K : Type} {V : Type} (compare : K -> K -> Comparison) (k : K)
  (t : Tree.Avl (Product K V)) : Tree.Avl (Product K V) :=
  match t with
  | Tree.Avl.Leaf         => Tree.Avl.Leaf
  | Tree.Avl.Node l b r _ =>
      match compare k (Product.first b) with
      | Comparison.Less    => Tree.Avl.balance (remove compare k l) b r
      | Comparison.Equal   => Tree.Avl.join l r
      | Comparison.Greater => Tree.Avl.balance l b (remove compare k r)
      end
  end.

(* The value at the key, found on the one path the comparison picks. *)
(* Map.Sorted.tree.find *)
(* [forall {K : Type} {V : Type}, (K -> K -> Comparison) -> K -> Tree.Avl (Product K V) -> Option V] *)
Fixpoint find {K : Type} {V : Type} (compare : K -> K -> Comparison) (k : K)
  (t : Tree.Avl (Product K V)) : Option V :=
  match t with
  | Tree.Avl.Leaf         => None
  | Tree.Avl.Node l b r _ =>
      match compare k (Product.first b) with
      | Comparison.Less    => find compare k l
      | Comparison.Equal   => Some (Product.second b)
      | Comparison.Greater => find compare k r
      end
  end.

(* The pairs whose key lies in [i]: the tree is split at each end of [i],
 * and the pair at a closed end, cut out by [Tree.Avl.split], is put back by
 * [insert].
 *)
(* Map.Sorted.tree.restrict *)
(* [forall {K : Type} {V : Type} (compare : K -> K -> Comparison),
 *   Interval compare -> Tree.Avl (Product K V) -> Tree.Avl (Product K V)]
 *)
Definition restrict := fun {K : Type} {V : Type} (compare : K -> K -> Comparison)
                        (i : Interval compare) (t : Tree.Avl (Product K V)) .
  let above :=
    match Interval.inferior i with
    | Interval.Bound.Closed a  =>
        match Tree.Avl.split compare Product.first a t with
        | Product.introduction _ (Product.introduction None s)     => s
        | Product.introduction _ (Product.introduction (Some q) s) =>
            insert compare (Product.first q) (Product.second q) s
        end
    | Interval.Bound.Open a    =>
        Product.second (Product.second (Tree.Avl.split compare Product.first a t))
    | Interval.Bound.Unbounded => t
    end in
  match Interval.superior i with
  | Interval.Bound.Closed c  =>
      match Tree.Avl.split compare Product.first c above with
      | Product.introduction s (Product.introduction None _)     => s
      | Product.introduction s (Product.introduction (Some q) _) =>
          insert compare (Product.first q) (Product.second q) s
      end
  | Interval.Bound.Open c    => Product.first (Tree.Avl.split compare Product.first c above)
  | Interval.Bound.Unbounded => above
  end.

End tree. (* Map.Sorted.tree *)

Module Law1. (* Map.Sorted.Law *)

Module tree. (* Map.Sorted.Law.tree *)

Import Map.Sorted.tree.

Module insertion. (* Map.Sorted.Law.tree.insertion *)

(* The keys of the tree after [insert] are the keys before with
 * [Tree.Avl.insert] applied. A replaced pair keeps the key it had, and [C] is
 * what makes the two keys equal.
 *)
(* Map.Sorted.Law.tree.insertion.projection *)
Theorem projection
  : forall {K : Type} {V : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
      Ordered compare lt ->
      forall (k : K) (v : V) (t : Tree.Avl (Product K V)),
        Tree.Avl.map Product.first (insert compare k v t) = Tree.Avl.insert compare k (Tree.Avl.map Product.first t).
Proof.
  intros K V compare lt C k v t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) h end per Tree.Avl.induction.
  - simpl insert in |- *.
    leibniz
      (Tree.Avl.Law.mapping.commutation.construction
        Product.first Tree.Avl.Leaf (Product.introduction &k &v) Tree.Avl.Leaf)
      in |- *.
    quod idem est.
  - simpl in |- *.
    match (&compare &k (Product.first &b)) with | | | end |- c.
    + leibniz
        (Tree.Avl.Law.mapping.commutation.balancing Product.first (insert &compare &k &v &l) &b &r), &IHl
        in |- *.
      quod idem est.
    + let proof e
        := modus aequans (Ordered.Law.comparison.equality.specification &k (Product.first &b)), &c.
      simpl in |- *.
      leibniz &e in |- *.
      quod idem est.
    + leibniz
        (Tree.Avl.Law.mapping.commutation.balancing Product.first &l &b (insert &compare &k &v &r)), &IHr
        in |- *.
      quod idem est.
Qed.

(* Map.Sorted.Law.tree.insertion.validity *)
Theorem validity
  : forall {K : Type} {V : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
      Ordered compare lt ->
      forall (k : K) (v : V) (t : Tree.Avl (Product K V)),
        Assert (Tree.Avl.test.valid compare (Tree.Avl.map Product.first t)) ->
        Assert (Tree.Avl.test.valid compare (Tree.Avl.map Product.first (insert compare k v t))).
Proof.
  intros K V compare lt C k v t p.
  leibniz (tree.insertion.projection &C &k &v &t) in |- *.
  let proof parts
    := Biconditional.Law.forward.elimination
        (Tree.Avl.Law.validity.reflection &C (Tree.Avl.map Product.first &t)) &p.
  match &parts with | m rest end.
  match &rest with | b o end.
  ipso
    (Biconditional.Law.backward.elimination
      (Tree.Avl.Law.validity.reflection &C (Tree.Avl.insert &compare &k (Tree.Avl.map Product.first &t)))
      (conjoin (Tree.Avl.Law.insertion.preservation.measurement &compare &k (Tree.Avl.map Product.first &t) &m),
        (conjoin (Tree.Avl.Law.insertion.preservation.balance &compare &k (Tree.Avl.map Product.first &t) &m &b),
          (Tree.Avl.Law.insertion.preservation.order &C &k (Tree.Avl.map Product.first &t) &o)))).
Qed.

(* On a tree whose keys are ordered, the pairs after [insert] are the new
 * pair and those before whose key differs: no other pair has the key.
 *)
(* Map.Sorted.Law.tree.insertion.membership *)
Theorem membership
  : forall {K : Type} {V : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
      Ordered compare lt ->
      forall (k : K) (v : V) (t : Tree.Avl (Product K V)) (p : Product K V),
        Tree.Avl.Ordered lt (Tree.Avl.map Product.first t) ->
        (Tree.Binary.Contains p (Tree.Avl.convert.into.tree (insert compare k v t))
          <-> p = Product.introduction k v
              \/ (Tree.Binary.Contains p (Tree.Avl.convert.into.tree t) /\ ~ (Product.first p = k))).
Proof.
  intros K V compare lt C k v t p.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) h end per Tree.Avl.induction.
  - intro o.
    simpl insert, Tree.Avl.node in |- *.
    simpl in |- *.
    divide et impera.
    + intro d.
      match &d with | f | d' end.
      * ex &f quodlibet.
      * match &d' with | e | f end.
        -- ipso (disjoin &e, _).
        -- ex &f quodlibet.
    + intro d.
      match &d with | e | c end.
      * ipso (disjoin _, (disjoin &e, _)).
      * match &c with | f _ end.
        ex &f quodlibet.
  - intro o.
    match &b with | introduction bk bv end.
    let proof o0 := simpl &o.
    simpl Tree.Avl.Ordered in &o0.
    simpl in &o0.
    match &o0 with | al rest end.
    match &rest with | ar rest' end.
    match &rest' with | ol or end.
    modus aequans (Tree.Binary.Law.quantification.all.specification _ _), &al |- below.
    modus aequans (Tree.Binary.Law.quantification.all.specification _ _), &ar |- above.
    simpl in |- *.
    match (&compare &k &bk) with | | | end |- c.
    + let proof lk := modus aequans (Ordered.Law.comparison.strict.specification &k &bk), &c.
      let proof il := &IHl &ol.
      let proof bm
        := Tree.Avl.Law.balancing.membership (insert &compare &k &v &l) (Product.introduction &bk &bv) &r &p.
      simpl Tree.Avl.node in &bm.
      simpl in &bm.
      divide et impera.
      * intro x.
        modus aequans &bm, &x |- y.
        match &y with | ci | y' end.
        -- modus aequans &il, &ci |- z.
          match &z with | e | w end.
          ++ ipso (disjoin &e, _).
          ++ match &w with | cl ne end.
              ipso (disjoin _, (conjoin (disjoin &cl, _), &ne)).
        -- match &y' with | eb | cr end.
          ++ lemma ne : ~ (Product.first &p = &k).
              {
                intro e.
                leibniz &eb in &e.
                simpl in &e.
                leibniz &e in &lk.
                ex (Ordered.Law.order.strict.irreflexivity &k &lk) quodlibet.
              }
              ipso (disjoin _, (conjoin (disjoin _, (disjoin &eb, _)), &ne)).
          ++ lemma ne : ~ (Product.first &p = &k).
              {
                intro e.
                let proof ka
                  := &above (Product.first &p)
                      (Tree.Avl.Law.mapping.preservation.membership Product.first &p &r &cr).
                leibniz &e in &ka.
                ex (Order.Partial.Strict.Law.asymmetry &k &bk &lk &ka) quodlibet.
              }
              ipso (disjoin _, (conjoin (disjoin _, (disjoin _, &cr)), &ne)).
      * intro x.
        match &x with | e | w end.
        -- modus aequans &il, (disjoin &e, _) |- ci.
          ipso (modus aequans &bm, (disjoin &ci, _)).
        -- match &w with | d ne end.
          match &d with | cl | d' end.
          ++ modus aequans &il, (disjoin _, (conjoin &cl, &ne)) |- ci.
              ipso (modus aequans &bm, (disjoin &ci, _)).
          ++ ipso (modus aequans &bm, (disjoin _, &d')).
    + let proof ek := modus aequans (Ordered.Law.comparison.equality.specification &k &bk), &c.
      leibniz <- &ek in &below, &above |- *.
      simpl in |- *.
      divide et impera.
      * intro x.
        match &x with | cl | x' end.
        -- lemma ne : ~ (Product.first &p = &k).
          {
            intro e.
            let proof kl
              := &below (Product.first &p)
                  (Tree.Avl.Law.mapping.preservation.membership Product.first &p &l &cl).
            leibniz &e in &kl.
            ex (Ordered.Law.order.strict.irreflexivity &k &kl) quodlibet.
          }
          ipso (disjoin _, (conjoin (disjoin &cl, _), &ne)).
        -- match &x' with | e | cr end.
          ++ ipso (disjoin &e, _).
          ++ lemma ne : ~ (Product.first &p = &k).
              {
                intro e.
                let proof ka
                  := &above (Product.first &p)
                      (Tree.Avl.Law.mapping.preservation.membership Product.first &p &r &cr).
                leibniz &e in &ka.
                ex (Ordered.Law.order.strict.irreflexivity &k &ka) quodlibet.
              }
              ipso (disjoin _, (conjoin (disjoin _, (disjoin _, &cr)), &ne)).
      * intro x.
        match &x with | e | w end.
        -- ipso (disjoin _, (disjoin &e, _)).
        -- match &w with | d ne end.
          match &d with | cl | d' end.
          ++ ipso (disjoin &cl, _).
          ++ match &d' with | eb | cr end.
              ** ex (&ne (congru Product.first, &eb)) quodlibet.
              ** ipso (disjoin _, (disjoin _, &cr)).
    + let proof gk
        := modus aequans (Ordered.Law.comparison.strict.transposition.specification &k &bk), &c.
      let proof ir := &IHr &or.
      let proof bm
        := Tree.Avl.Law.balancing.membership &l (Product.introduction &bk &bv) (insert &compare &k &v &r) &p.
      simpl Tree.Avl.node in &bm.
      simpl in &bm.
      divide et impera.
      * intro x.
        modus aequans &bm, &x |- y.
        match &y with | cl | y' end.
        -- lemma ne : ~ (Product.first &p = &k).
          {
            intro e.
            let proof kl
              := &below (Product.first &p)
                  (Tree.Avl.Law.mapping.preservation.membership Product.first &p &l &cl).
            leibniz &e in &kl.
            ex (Order.Partial.Strict.Law.asymmetry &bk &k &gk &kl) quodlibet.
          }
          ipso (disjoin _, (conjoin (disjoin &cl, _), &ne)).
        -- match &y' with | eb | ci end.
          ++ lemma ne : ~ (Product.first &p = &k).
              {
                intro e.
                leibniz &eb in &e.
                simpl in &e.
                leibniz &e in &gk.
                ex (Ordered.Law.order.strict.irreflexivity &k &gk) quodlibet.
              }
              ipso (disjoin _, (conjoin (disjoin _, (disjoin &eb, _)), &ne)).
          ++ modus aequans &ir, &ci |- z.
              match &z with | e | w end.
              ** ipso (disjoin &e, _).
              ** match &w with | cr ne end.
                ipso (disjoin _, (conjoin (disjoin _, (disjoin _, &cr)), &ne)).
      * intro x.
        match &x with | e | w end.
        -- modus aequans &ir, (disjoin &e, _) |- ci.
          ipso (modus aequans &bm, (disjoin _, (disjoin _, &ci))).
        -- match &w with | d ne end.
          match &d with | cl | d' end.
          ++ ipso (modus aequans &bm, (disjoin &cl, _)).
          ++ match &d' with | eb | cr end.
              ** ipso (modus aequans &bm, (disjoin _, (disjoin &eb, _))).
              ** modus aequans &ir, (disjoin _, (conjoin &cr, &ne)) |- ci.
                ipso (modus aequans &bm, (disjoin _, (disjoin _, &ci))).
Qed.

End insertion. (* Map.Sorted.Law.tree.insertion *)

Module removal. (* Map.Sorted.Law.tree.removal *)

(* Map.Sorted.Law.tree.removal.projection *)
Theorem projection
  : forall {K : Type} {V : Type} (compare : K -> K -> Comparison) (k : K) (t : Tree.Avl (Product K V)),
      Tree.Avl.map Product.first (remove compare k t) = Tree.Avl.remove compare k (Tree.Avl.map Product.first t).
Proof.
  intros K V compare k t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) h end per Tree.Avl.induction.
  - quod idem est.
  - simpl in |- *.
    match (&compare &k (Product.first &b)) with | | | end.
    + leibniz
        (Tree.Avl.Law.mapping.commutation.balancing Product.first (remove &compare &k &l) &b &r), &IHl
        in |- *.
      quod idem est.
    + ipso (Tree.Avl.Law.mapping.commutation.joining Product.first &l &r).
    + leibniz
        (Tree.Avl.Law.mapping.commutation.balancing Product.first &l &b (remove &compare &k &r)), &IHr
        in |- *.
      quod idem est.
Qed.

(* Map.Sorted.Law.tree.removal.validity *)
Theorem validity
  : forall {K : Type} {V : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
      Ordered compare lt ->
      forall (k : K) (t : Tree.Avl (Product K V)),
        Assert (Tree.Avl.test.valid compare (Tree.Avl.map Product.first t)) ->
        Assert (Tree.Avl.test.valid compare (Tree.Avl.map Product.first (remove compare k t))).
Proof.
  intros K V compare lt C k t p.
  leibniz (tree.removal.projection &compare &k &t) in |- *.
  let proof parts
    := Biconditional.Law.forward.elimination
        (Tree.Avl.Law.validity.reflection &C (Tree.Avl.map Product.first &t)) &p.
  match &parts with | m rest end.
  match &rest with | b o end.
  ipso
    (Biconditional.Law.backward.elimination
      (Tree.Avl.Law.validity.reflection &C (Tree.Avl.remove &compare &k (Tree.Avl.map Product.first &t)))
      (conjoin (Tree.Avl.Law.removal.preservation.measurement &compare &k (Tree.Avl.map Product.first &t) &m),
        (conjoin (Tree.Avl.Law.removal.preservation.balance &compare &k (Tree.Avl.map Product.first &t) &m &b),
          (Tree.Avl.Law.removal.preservation.order &C &k (Tree.Avl.map Product.first &t) &o)))).
Qed.

(* On a tree whose keys are ordered, the pairs after [remove] are those
 * before whose key differs: no other pair had the key.
 *)
(* Map.Sorted.Law.tree.removal.membership *)
Theorem membership
  : forall {K : Type} {V : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
      Ordered compare lt ->
      forall (k : K) (t : Tree.Avl (Product K V)) (p : Product K V),
        Tree.Avl.Ordered lt (Tree.Avl.map Product.first t) ->
        (Tree.Binary.Contains p (Tree.Avl.convert.into.tree (remove compare k t))
          <-> Tree.Binary.Contains p (Tree.Avl.convert.into.tree t) /\ ~ (Product.first p = k)).
Proof.
  intros K V compare lt C k t p.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) h end per Tree.Avl.induction.
  - intro o.
    simpl in |- *.
    divide et impera.
    + intro f.
      ex &f quodlibet.
    + intro w.
      match &w with | f _ end.
      ex &f quodlibet.
  - intro o.
    match &b with | introduction bk bv end.
    let proof o0 := simpl &o.
    simpl Tree.Avl.Ordered in &o0.
    simpl in &o0.
    match &o0 with | al rest end.
    match &rest with | ar rest' end.
    match &rest' with | ol or end.
    modus aequans (Tree.Binary.Law.quantification.all.specification _ _), &al |- below.
    modus aequans (Tree.Binary.Law.quantification.all.specification _ _), &ar |- above.
    simpl in |- *.
    match (&compare &k &bk) with | | | end |- c.
    + let proof lk := modus aequans (Ordered.Law.comparison.strict.specification &k &bk), &c.
      let proof il := &IHl &ol.
      let proof bm
        := Tree.Avl.Law.balancing.membership (remove &compare &k &l) (Product.introduction &bk &bv) &r &p.
      simpl Tree.Avl.node in &bm.
      simpl in &bm.
      divide et impera.
      * intro x.
        modus aequans &bm, &x |- y.
        match &y with | ci | y' end.
        -- modus aequans &il, &ci |- z.
          match &z with | cl ne end.
          ipso (conjoin (disjoin &cl, _), &ne).
        -- match &y' with | eb | cr end.
          ++ lemma ne : ~ (Product.first &p = &k).
              {
                intro e.
                leibniz &eb in &e.
                simpl in &e.
                leibniz &e in &lk.
                ex (Ordered.Law.order.strict.irreflexivity &k &lk) quodlibet.
              }
              ipso (conjoin (disjoin _, (disjoin &eb, _)), &ne).
          ++ lemma ne : ~ (Product.first &p = &k).
              {
                intro e.
                let proof ka
                  := &above (Product.first &p)
                      (Tree.Avl.Law.mapping.preservation.membership Product.first &p &r &cr).
                leibniz &e in &ka.
                ex (Order.Partial.Strict.Law.asymmetry &k &bk &lk &ka) quodlibet.
              }
              ipso (conjoin (disjoin _, (disjoin _, &cr)), &ne).
      * intro x.
        match &x with | d ne end.
        match &d with | cl | d' end.
        -- modus aequans &il, (conjoin &cl, &ne) |- ci.
          ipso (modus aequans &bm, (disjoin &ci, _)).
        -- ipso (modus aequans &bm, (disjoin _, &d')).
    + let proof ek := modus aequans (Ordered.Law.comparison.equality.specification &k &bk), &c.
      leibniz <- &ek in &below, &above |- *.
      let proof jm := Tree.Avl.Law.joining.membership &l &r &p.
      divide et impera.
      * intro x.
        modus aequans &jm, &x |- y.
        match &y with | cl | cr end.
        -- lemma ne : ~ (Product.first &p = &k).
          {
            intro e.
            let proof kl
              := &below (Product.first &p)
                  (Tree.Avl.Law.mapping.preservation.membership Product.first &p &l &cl).
            leibniz &e in &kl.
            ex (Ordered.Law.order.strict.irreflexivity &k &kl) quodlibet.
          }
          ipso (conjoin (disjoin &cl, _), &ne).
        -- lemma ne : ~ (Product.first &p = &k).
          {
            intro e.
            let proof ka
              := &above (Product.first &p)
                  (Tree.Avl.Law.mapping.preservation.membership Product.first &p &r &cr).
            leibniz &e in &ka.
            ex (Ordered.Law.order.strict.irreflexivity &k &ka) quodlibet.
          }
          ipso (conjoin (disjoin _, (disjoin _, &cr)), &ne).
      * intro x.
        match &x with | d ne end.
        match &d with | cl | d' end.
        -- ipso (modus aequans &jm, (disjoin &cl, _)).
        -- match &d' with | eb | cr end.
          ++ ex (&ne (congru Product.first, &eb)) quodlibet.
          ++ ipso (modus aequans &jm, (disjoin _, &cr)).
    + let proof gk
        := modus aequans (Ordered.Law.comparison.strict.transposition.specification &k &bk), &c.
      let proof ir := &IHr &or.
      let proof bm
        := Tree.Avl.Law.balancing.membership &l (Product.introduction &bk &bv) (remove &compare &k &r) &p.
      simpl Tree.Avl.node in &bm.
      simpl in &bm.
      divide et impera.
      * intro x.
        modus aequans &bm, &x |- y.
        match &y with | cl | y' end.
        -- lemma ne : ~ (Product.first &p = &k).
          {
            intro e.
            let proof kl
              := &below (Product.first &p)
                  (Tree.Avl.Law.mapping.preservation.membership Product.first &p &l &cl).
            leibniz &e in &kl.
            ex (Order.Partial.Strict.Law.asymmetry &bk &k &gk &kl) quodlibet.
          }
          ipso (conjoin (disjoin &cl, _), &ne).
        -- match &y' with | eb | ci end.
          ++ lemma ne : ~ (Product.first &p = &k).
              {
                intro e.
                leibniz &eb in &e.
                simpl in &e.
                leibniz &e in &gk.
                ex (Ordered.Law.order.strict.irreflexivity &k &gk) quodlibet.
              }
              ipso (conjoin (disjoin _, (disjoin &eb, _)), &ne).
          ++ modus aequans &ir, &ci |- z.
              match &z with | cr ne end.
              ipso (conjoin (disjoin _, (disjoin _, &cr)), &ne).
      * intro x.
        match &x with | d ne end.
        match &d with | cl | d' end.
        -- ipso (modus aequans &bm, (disjoin &cl, _)).
        -- match &d' with | eb | cr end.
          ++ ipso (modus aequans &bm, (disjoin _, (disjoin &eb, _))).
          ++ modus aequans &ir, (conjoin &cr, &ne) |- ci.
              ipso (modus aequans &bm, (disjoin _, (disjoin _, &ci))).
Qed.

End removal. (* Map.Sorted.Law.tree.removal *)

Module search. (* Map.Sorted.Law.tree.search *)

(* On a tree whose keys are ordered, [find] answers the membership of the
 * pair: the path the comparison picks is the only place the key can be.
 *)
(* Map.Sorted.Law.tree.search.specification *)
Theorem specification
  : forall {K : Type} {V : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
      Ordered compare lt ->
      forall (k : K) (v : V) (t : Tree.Avl (Product K V)),
        Tree.Avl.Ordered lt (Tree.Avl.map Product.first t) ->
        (find compare k t = Some v
          <-> Tree.Binary.Contains (Product.introduction k v) (Tree.Avl.convert.into.tree t)).
Proof.
  intros K V compare lt C k v t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) h end per Tree.Avl.induction.
  - intro o.
    simpl in |- *.
    divide et impera.
    + intro e.
      ex &e quodlibet.
    + intro c.
      ex &c quodlibet.
  - intro o.
    match &b with | introduction bk bv end.
    let proof o0 := simpl &o.
    simpl Tree.Avl.Ordered in &o0.
    simpl in &o0.
    match &o0 with | al rest end.
    match &rest with | ar rest' end.
    match &rest' with | ol or end.
    simpl in |- *.
    match (&compare &k &bk) with | | | end |- c.
    + modus aequans (Tree.Binary.Law.quantification.all.specification _ _), &ar |- above.
      let proof lk := modus aequans (Ordered.Law.comparison.strict.specification &k &bk), &c.
      divide et impera.
      * intro e.
        ipso (disjoin (modus aequans (&IHl &ol), &e), _).
      * intro d.
        match &d with | cl | d' end.
        -- ipso (modus aequans (&IHl &ol), &cl).
        -- match &d' with | eb | cr end.
          ++ let proof ek : &k = &bk := congru Product.first, &eb.
              leibniz &ek in &lk.
              ex (Ordered.Law.order.strict.irreflexivity &bk &lk) quodlibet.
          ++ let proof gk
                := &above &k
                    (Tree.Avl.Law.mapping.preservation.membership
                      Product.first (Product.introduction &k &v) &r &cr).
              ex (Order.Partial.Strict.Law.asymmetry &k &bk &lk &gk) quodlibet.
    + let proof ek := modus aequans (Ordered.Law.comparison.equality.specification &k &bk), &c.
      leibniz <- &ek in &al, &ar |- *.
      modus aequans (Tree.Binary.Law.quantification.all.specification _ _), &al |- below.
      modus aequans (Tree.Binary.Law.quantification.all.specification _ _), &ar |- above.
      divide et impera.
      * intro s.
        let proof ev := Option.Law.some.injectivity &s.
        leibniz &ev in |- *.
        ipso (disjoin _, (disjoin (Identity.reflexivity _), _)).
      * intro d.
        match &d with | cl | d' end.
        -- let proof lk
            := &below &k
                (Tree.Avl.Law.mapping.preservation.membership
                  Product.first (Product.introduction &k &v) &l &cl).
          ex (Ordered.Law.order.strict.irreflexivity &k &lk) quodlibet.
        -- match &d' with | eb | cr end.
          ++ let proof ev : &v = &bv := congru Product.second, &eb.
              leibniz &ev in |- *.
              quod idem est.
          ++ let proof gk
                := &above &k
                    (Tree.Avl.Law.mapping.preservation.membership
                      Product.first (Product.introduction &k &v) &r &cr).
              ex (Ordered.Law.order.strict.irreflexivity &k &gk) quodlibet.
    + modus aequans (Tree.Binary.Law.quantification.all.specification _ _), &al |- below.
      let proof gk
        := modus aequans (Ordered.Law.comparison.strict.transposition.specification &k &bk), &c.
      divide et impera.
      * intro e.
        ipso (disjoin _, (disjoin _, (modus aequans (&IHr &or), &e))).
      * intro d.
        match &d with | cl | d' end.
        -- let proof lk
            := &below &k
                (Tree.Avl.Law.mapping.preservation.membership
                  Product.first (Product.introduction &k &v) &l &cl).
          ex (Order.Partial.Strict.Law.asymmetry &bk &k &gk &lk) quodlibet.
        -- match &d' with | eb | cr end.
          ++ let proof ek : &k = &bk := congru Product.first, &eb.
              leibniz &ek in &gk.
              ex (Ordered.Law.order.strict.irreflexivity &bk &gk) quodlibet.
          ++ ipso (modus aequans (&IHr &or), &cr).
Qed.

End search. (* Map.Sorted.Law.tree.search *)

Module mapping. (* Map.Sorted.Law.tree.mapping *)

(* A function applied to the values leaves the keys as they are. *)
(* Map.Sorted.Law.tree.mapping.projection *)
Theorem projection
  : forall {K : Type} {V : Type} {W : Type} (f : V -> W) (t : Tree.Avl (Product K V)),
      Tree.Avl.map Product.first (Tree.Avl.map (Product.map.second f) t) = Tree.Avl.map Product.first t.
Proof.
  intros K V W f t.
  lemma same
    : forall (p : Product &K &V), Product.first (Product.map.second &f p) = Product.first p.
  {
    intro p.
    match &p with | introduction a b end.
    quod idem est.
  }
  leibniz (Tree.Avl.Law.mapping.composition (Product.map.second &f) Product.first &t) in |- *.
  ipso
    (Tree.Avl.Law.mapping.extensionality
      (fun (p : Product &K &V) . Product.first (Product.map.second &f p)) Product.first &t
      &same).
Qed.

(* Map.Sorted.Law.tree.mapping.validity *)
Theorem validity
  : forall {K : Type} {V : Type} {W : Type} (compare : K -> K -> Comparison) (f : V -> W)
      (t : Tree.Avl (Product K V)),
      Assert (Tree.Avl.test.valid compare (Tree.Avl.map Product.first t)) ->
      Assert (Tree.Avl.test.valid compare (Tree.Avl.map Product.first (Tree.Avl.map (Product.map.second f) t))).
Proof.
  intros K V W compare f t p.
  leibniz (tree.mapping.projection &f &t) in |- *.
  ipso &p.
Qed.

End mapping. (* Map.Sorted.Law.tree.mapping *)

Module restriction. (* Map.Sorted.Law.tree.restriction *)

(* The cut at the inferior end of [restrict], on its own: the pairs of [u]
 * whose key that end admits, in a tree whose keys stay ordered, measured
 * and balanced.
 *)
(* Map.Sorted.Law.tree.restriction.inferior_cut *)
Local Lemma inferior_cut
  : forall {K : Type} {V : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
      Ordered compare lt ->
      forall (b : Interval.Bound K) (u : Tree.Avl (Product K V)) (w : Tree.Avl (Product K V)),
        Tree.Avl.Ordered lt (Tree.Avl.map Product.first u) ->
        w = match b with
            | Interval.Bound.Closed a  =>
                match Tree.Avl.split compare Product.first a u with
                | Product.introduction _ (Product.introduction None s)     => s
                | Product.introduction _ (Product.introduction (Some q) s) =>
                    insert compare (Product.first q) (Product.second q) s
                end
            | Interval.Bound.Open a    =>
                Product.second (Product.second (Tree.Avl.split compare Product.first a u))
            | Interval.Bound.Unbounded => u
            end ->
        Tree.Avl.Ordered lt (Tree.Avl.map Product.first w)
        /\ (Tree.Avl.Measured (Tree.Avl.map Product.first u)
            -> Tree.Avl.Balanced (Tree.Avl.map Product.first u)
            -> Tree.Avl.Measured (Tree.Avl.map Product.first w)
               /\ Tree.Avl.Balanced (Tree.Avl.map Product.first w))
        /\ (forall (p : Product K V),
              Tree.Binary.Contains p (Tree.Avl.convert.into.tree w)
              <-> Tree.Binary.Contains p (Tree.Avl.convert.into.tree u)
                  /\ Interval.Bound.Inferior compare b (Product.first p)).
Proof.
  intros K V compare lt C b u w o e.
  leibniz &e in |- *.
  match &b with | Closed a | Open a | Unbounded end.
  - lemma comm
      : Tree.Avl.split &compare (fun (j : &K) . j) &a (Tree.Avl.map Product.first &u)
        = Product.map.both (Tree.Avl.map Product.first)
            (Product.map.both (Option.map Product.first) (Tree.Avl.map Product.first))
            (Tree.Avl.split &compare Product.first &a &u).
    {
      ipso (Tree.Avl.Law.mapping.commutation.splitting &compare (fun (j : &K) . j) Product.first &a &u).
    }
    let proof so := Tree.Avl.Law.splitting.preservation.order &C Product.first &a &u &o.
    let proof sa
      := fun (p : Product &K &V) . Tree.Avl.Law.splitting.above &C Product.first &a &u p &o.
    let proof sm
      := fun (q : Product &K &V) . Tree.Avl.Law.splitting.middle &C Product.first &a &u q &o.
    match (Tree.Avl.split &compare Product.first &a &u) with | introduction s1 rest end.
    match &rest with | introduction mid s2 end.
    simpl in &comm, &so, &sa, &sm.
    match &so with | o1 o2 end.
    lemma shape
      : Tree.Avl.Measured (Tree.Avl.map Product.first &u)
        -> Tree.Avl.Balanced (Tree.Avl.map Product.first &u)
        -> Tree.Avl.Measured (Tree.Avl.map Product.first &s2)
           /\ Tree.Avl.Balanced (Tree.Avl.map Product.first &s2).
    {
      intros mu bu.
      let proof sm'
        := Tree.Avl.Law.splitting.preservation.measurement
            &compare (fun (j : &K) . j) &a (Tree.Avl.map Product.first &u) &mu.
      let proof sb'
        := Tree.Avl.Law.splitting.preservation.balance
            &compare (fun (j : &K) . j) &a (Tree.Avl.map Product.first &u) &mu &bu.
      leibniz &comm in &sm', &sb'.
      simpl in &sm', &sb'.
      match &sm' with | m1 m2 end.
      match &sb' with | b1 b2 end.
      ipso (conjoin &m2, &b2).
    }
    match &mid with | None | Some q end.
    + simpl in |- *.
      lemma members
        : forall (p : Product &K &V),
            Tree.Binary.Contains p (Tree.Avl.convert.into.tree &s2)
            <-> Tree.Binary.Contains p (Tree.Avl.convert.into.tree &u)
                /\ Interval.Bound.Inferior &compare (Interval.Bound.Closed &a) (Product.first p).
      {
        intro p.
        let proof closed := Interval.Bound.Law.inferiority.closed.specification &a (Product.first &p).
        divide et impera.
        - intro m.
          modus aequans (&sa &p), &m |- d.
          match &d with | mu g end.
          lemma le : Closure.Reflexive &lt &a (Product.first &p).
          {
            simpl Closure.Reflexive in |- *.
            ipso (disjoin _, &g).
          }
          ipso (conjoin &mu, (modus aequans &closed, &le)).
        - intro d.
          match &d with | mu inf end.
          modus aequans &closed, &inf |- le.
          simpl Closure.Reflexive in &le.
          match &le with | f | g end.
          + let proof none := modus aequans (&sm &p), (conjoin &mu, (symm &f)).
            ex &none quodlibet.
          + ipso (modus aequans (&sa &p), (conjoin &mu, &g)).
      }
      ipso (conjoin &o2, (conjoin &shape, &members)).
    + match &q with | introduction kq vq end.
      simpl in |- *.
      modus aequans
        (&sm (Product.introduction &kq &vq)), (refl (Some (Product.introduction &kq &vq)))
        |- dq.
      match &dq with | qu qa end.
      simpl in &qa.
      lemma ordered
        : Tree.Avl.Ordered &lt (Tree.Avl.map Product.first (insert &compare &kq &vq &s2)).
      {
        leibniz (tree.insertion.projection &C &kq &vq &s2) in |- *.
        ipso (Tree.Avl.Law.insertion.preservation.order &C &kq (Tree.Avl.map Product.first &s2) &o2).
      }
      lemma shape'
        : Tree.Avl.Measured (Tree.Avl.map Product.first &u)
          -> Tree.Avl.Balanced (Tree.Avl.map Product.first &u)
          -> Tree.Avl.Measured (Tree.Avl.map Product.first (insert &compare &kq &vq &s2))
             /\ Tree.Avl.Balanced (Tree.Avl.map Product.first (insert &compare &kq &vq &s2)).
      {
        intros mu bu.
        match (&shape &mu &bu) with | m2 b2 end.
        leibniz (tree.insertion.projection &C &kq &vq &s2) in |- *.
        let proof m2'
          := Tree.Avl.Law.insertion.preservation.measurement
              &compare &kq (Tree.Avl.map Product.first &s2) &m2.
        let proof b2'
          := Tree.Avl.Law.insertion.preservation.balance
              &compare &kq (Tree.Avl.map Product.first &s2) &m2 &b2.
        ipso (conjoin &m2', &b2').
      }
      lemma members
        : forall (p : Product &K &V),
            Tree.Binary.Contains p (Tree.Avl.convert.into.tree (insert &compare &kq &vq &s2))
            <-> Tree.Binary.Contains p (Tree.Avl.convert.into.tree &u)
                /\ Interval.Bound.Inferior &compare (Interval.Bound.Closed &a) (Product.first p).
      {
        intro p.
        let proof closed := Interval.Bound.Law.inferiority.closed.specification &a (Product.first &p).
        let proof im := tree.insertion.membership &C &kq &vq &s2 &p &o2.
        divide et impera.
        - intro m.
          modus aequans &im, &m |- d.
          match &d with | ep | d' end.
          + leibniz &ep in |- *.
            lemma le : Closure.Reflexive &lt &a &kq.
            {
              simpl Closure.Reflexive in |- *.
              ipso (disjoin (symm &qa), _).
            }
            let proof inf
              := modus aequans (Interval.Bound.Law.inferiority.closed.specification &a &kq), &le.
            ipso (conjoin &qu, &inf).
          + match &d' with | ms ne end.
            modus aequans (&sa &p), &ms |- d''.
            match &d'' with | mu g end.
            lemma le : Closure.Reflexive &lt &a (Product.first &p).
            {
              simpl Closure.Reflexive in |- *.
              ipso (disjoin _, &g).
            }
            ipso (conjoin &mu, (modus aequans &closed, &le)).
        - intro d.
          match &d with | mu inf end.
          modus aequans &closed, &inf |- le.
          simpl Closure.Reflexive in &le.
          match &le with | f | g end.
          + let proof same := modus aequans (&sm &p), (conjoin &mu, (symm &f)).
            let proof qp := Option.Law.some.injectivity &same.
            ipso (Biconditional.Law.backward.elimination &im (disjoin (symm &qp), _)).
          + let proof ms := modus aequans (&sa &p), (conjoin &mu, &g).
            lemma ne : ~ (Product.first &p = &kq).
            {
              simpl (~ _) in |- *.
              intro f.
              leibniz &f, &qa in &g.
              ex (Ordered.Law.order.strict.irreflexivity &a &g) quodlibet.
            }
            ipso (Biconditional.Law.backward.elimination &im (disjoin _, (conjoin &ms, &ne))).
      }
      ipso (conjoin &ordered, (conjoin &shape', &members)).
  - lemma comm
      : Tree.Avl.split &compare (fun (j : &K) . j) &a (Tree.Avl.map Product.first &u)
        = Product.map.both (Tree.Avl.map Product.first)
            (Product.map.both (Option.map Product.first) (Tree.Avl.map Product.first))
            (Tree.Avl.split &compare Product.first &a &u).
    {
      ipso (Tree.Avl.Law.mapping.commutation.splitting &compare (fun (j : &K) . j) Product.first &a &u).
    }
    let proof so := Tree.Avl.Law.splitting.preservation.order &C Product.first &a &u &o.
    let proof sa
      := fun (p : Product &K &V) . Tree.Avl.Law.splitting.above &C Product.first &a &u p &o.
    match (Tree.Avl.split &compare Product.first &a &u) with | introduction s1 rest end.
    match &rest with | introduction mid s2 end.
    simpl in &comm, &so, &sa |- *.
    match &so with | o1 o2 end.
    lemma shape
      : Tree.Avl.Measured (Tree.Avl.map Product.first &u)
        -> Tree.Avl.Balanced (Tree.Avl.map Product.first &u)
        -> Tree.Avl.Measured (Tree.Avl.map Product.first &s2)
           /\ Tree.Avl.Balanced (Tree.Avl.map Product.first &s2).
    {
      intros mu bu.
      let proof sm'
        := Tree.Avl.Law.splitting.preservation.measurement
            &compare (fun (j : &K) . j) &a (Tree.Avl.map Product.first &u) &mu.
      let proof sb'
        := Tree.Avl.Law.splitting.preservation.balance
            &compare (fun (j : &K) . j) &a (Tree.Avl.map Product.first &u) &mu &bu.
      leibniz &comm in &sm', &sb'.
      simpl in &sm', &sb'.
      match &sm' with | m1 m2 end.
      match &sb' with | b1 b2 end.
      ipso (conjoin &m2, &b2).
    }
    lemma members
      : forall (p : Product &K &V),
          Tree.Binary.Contains p (Tree.Avl.convert.into.tree &s2)
          <-> Tree.Binary.Contains p (Tree.Avl.convert.into.tree &u)
              /\ Interval.Bound.Inferior &compare (Interval.Bound.Open &a) (Product.first p).
    {
      intro p.
      let proof open := Interval.Bound.Law.inferiority.open.specification &a (Product.first &p).
      divide et impera.
      - intro m.
        modus aequans (&sa &p), &m |- d.
        match &d with | mu g end.
        ipso (conjoin &mu, (modus aequans &open, &g)).
      - intro d.
        match &d with | mu inf end.
        ipso (modus aequans (&sa &p), (conjoin &mu, (modus aequans &open, &inf))).
    }
    ipso (conjoin &o2, (conjoin &shape, &members)).
  - lemma members
      : forall (p : Product &K &V),
          Tree.Binary.Contains p (Tree.Avl.convert.into.tree &u)
          <-> Tree.Binary.Contains p (Tree.Avl.convert.into.tree &u)
              /\ Interval.Bound.Inferior &compare Interval.Bound.Unbounded (Product.first p).
    {
      intro p.
      divide et impera.
      - intro m.
        let proof inf
          := Interval.Bound.Law.inferiority.unbounded.universality &compare (Product.first &p).
        ipso (conjoin &m, &inf).
      - intro d.
        match &d with | m inf end.
        ipso &m.
    }
    lemma shape
      : Tree.Avl.Measured (Tree.Avl.map Product.first &u)
        -> Tree.Avl.Balanced (Tree.Avl.map Product.first &u)
        -> Tree.Avl.Measured (Tree.Avl.map Product.first &u)
           /\ Tree.Avl.Balanced (Tree.Avl.map Product.first &u).
    {
      intros mu bu.
      ipso (conjoin &mu, &bu).
    }
    ipso (conjoin &o, (conjoin &shape, &members)).
Qed.

(* The cut at the superior end of [restrict], the mirror of [inferior_cut]. *)
(* Map.Sorted.Law.tree.restriction.superior_cut *)
Local Lemma superior_cut
  : forall {K : Type} {V : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
      Ordered compare lt ->
      forall (b : Interval.Bound K) (u : Tree.Avl (Product K V)) (w : Tree.Avl (Product K V)),
        Tree.Avl.Ordered lt (Tree.Avl.map Product.first u) ->
        w = match b with
            | Interval.Bound.Closed c  =>
                match Tree.Avl.split compare Product.first c u with
                | Product.introduction s (Product.introduction None _)     => s
                | Product.introduction s (Product.introduction (Some q) _) =>
                    insert compare (Product.first q) (Product.second q) s
                end
            | Interval.Bound.Open c    => Product.first (Tree.Avl.split compare Product.first c u)
            | Interval.Bound.Unbounded => u
            end ->
        Tree.Avl.Ordered lt (Tree.Avl.map Product.first w)
        /\ (Tree.Avl.Measured (Tree.Avl.map Product.first u)
            -> Tree.Avl.Balanced (Tree.Avl.map Product.first u)
            -> Tree.Avl.Measured (Tree.Avl.map Product.first w)
               /\ Tree.Avl.Balanced (Tree.Avl.map Product.first w))
        /\ (forall (p : Product K V),
              Tree.Binary.Contains p (Tree.Avl.convert.into.tree w)
              <-> Tree.Binary.Contains p (Tree.Avl.convert.into.tree u)
                  /\ Interval.Bound.Superior compare b (Product.first p)).
Proof.
  intros K V compare lt C b u w o e.
  leibniz &e in |- *.
  match &b with | Closed c | Open c | Unbounded end.
  - lemma comm
      : Tree.Avl.split &compare (fun (j : &K) . j) &c (Tree.Avl.map Product.first &u)
        = Product.map.both (Tree.Avl.map Product.first)
            (Product.map.both (Option.map Product.first) (Tree.Avl.map Product.first))
            (Tree.Avl.split &compare Product.first &c &u).
    {
      ipso (Tree.Avl.Law.mapping.commutation.splitting &compare (fun (j : &K) . j) Product.first &c &u).
    }
    let proof so := Tree.Avl.Law.splitting.preservation.order &C Product.first &c &u &o.
    let proof sb
      := fun (p : Product &K &V) . Tree.Avl.Law.splitting.below &C Product.first &c &u p &o.
    let proof sm
      := fun (q : Product &K &V) . Tree.Avl.Law.splitting.middle &C Product.first &c &u q &o.
    match (Tree.Avl.split &compare Product.first &c &u) with | introduction s1 rest end.
    match &rest with | introduction mid s2 end.
    simpl in &comm, &so, &sb, &sm.
    match &so with | o1 o2 end.
    lemma shape
      : Tree.Avl.Measured (Tree.Avl.map Product.first &u)
        -> Tree.Avl.Balanced (Tree.Avl.map Product.first &u)
        -> Tree.Avl.Measured (Tree.Avl.map Product.first &s1)
           /\ Tree.Avl.Balanced (Tree.Avl.map Product.first &s1).
    {
      intros mu bu.
      let proof sm'
        := Tree.Avl.Law.splitting.preservation.measurement
            &compare (fun (j : &K) . j) &c (Tree.Avl.map Product.first &u) &mu.
      let proof sb'
        := Tree.Avl.Law.splitting.preservation.balance
            &compare (fun (j : &K) . j) &c (Tree.Avl.map Product.first &u) &mu &bu.
      leibniz &comm in &sm', &sb'.
      simpl in &sm', &sb'.
      match &sm' with | m1 m2 end.
      match &sb' with | b1 b2 end.
      ipso (conjoin &m1, &b1).
    }
    match &mid with | None | Some q end.
    + simpl in |- *.
      lemma members
        : forall (p : Product &K &V),
            Tree.Binary.Contains p (Tree.Avl.convert.into.tree &s1)
            <-> Tree.Binary.Contains p (Tree.Avl.convert.into.tree &u)
                /\ Interval.Bound.Superior &compare (Interval.Bound.Closed &c) (Product.first p).
      {
        intro p.
        let proof closed := Interval.Bound.Law.superiority.closed.specification &c (Product.first &p).
        divide et impera.
        - intro m.
          modus aequans (&sb &p), &m |- d.
          match &d with | mu g end.
          lemma le : Closure.Reflexive &lt (Product.first &p) &c.
          {
            simpl Closure.Reflexive in |- *.
            ipso (disjoin _, &g).
          }
          ipso (conjoin &mu, (modus aequans &closed, &le)).
        - intro d.
          match &d with | mu sup end.
          modus aequans &closed, &sup |- le.
          simpl Closure.Reflexive in &le.
          match &le with | f | g end.
          + let proof none := modus aequans (&sm &p), (conjoin &mu, &f).
            ex &none quodlibet.
          + ipso (modus aequans (&sb &p), (conjoin &mu, &g)).
      }
      ipso (conjoin &o1, (conjoin &shape, &members)).
    + match &q with | introduction kq vq end.
      simpl in |- *.
      modus aequans
        (&sm (Product.introduction &kq &vq)), (refl (Some (Product.introduction &kq &vq)))
        |- dq.
      match &dq with | qu qa end.
      simpl in &qa.
      lemma ordered
        : Tree.Avl.Ordered &lt (Tree.Avl.map Product.first (insert &compare &kq &vq &s1)).
      {
        leibniz (tree.insertion.projection &C &kq &vq &s1) in |- *.
        ipso (Tree.Avl.Law.insertion.preservation.order &C &kq (Tree.Avl.map Product.first &s1) &o1).
      }
      lemma shape'
        : Tree.Avl.Measured (Tree.Avl.map Product.first &u)
          -> Tree.Avl.Balanced (Tree.Avl.map Product.first &u)
          -> Tree.Avl.Measured (Tree.Avl.map Product.first (insert &compare &kq &vq &s1))
             /\ Tree.Avl.Balanced (Tree.Avl.map Product.first (insert &compare &kq &vq &s1)).
      {
        intros mu bu.
        match (&shape &mu &bu) with | m1 b1 end.
        leibniz (tree.insertion.projection &C &kq &vq &s1) in |- *.
        let proof m1'
          := Tree.Avl.Law.insertion.preservation.measurement
              &compare &kq (Tree.Avl.map Product.first &s1) &m1.
        let proof b1'
          := Tree.Avl.Law.insertion.preservation.balance
              &compare &kq (Tree.Avl.map Product.first &s1) &m1 &b1.
        ipso (conjoin &m1', &b1').
      }
      lemma members
        : forall (p : Product &K &V),
            Tree.Binary.Contains p (Tree.Avl.convert.into.tree (insert &compare &kq &vq &s1))
            <-> Tree.Binary.Contains p (Tree.Avl.convert.into.tree &u)
                /\ Interval.Bound.Superior &compare (Interval.Bound.Closed &c) (Product.first p).
      {
        intro p.
        let proof closed := Interval.Bound.Law.superiority.closed.specification &c (Product.first &p).
        let proof im := tree.insertion.membership &C &kq &vq &s1 &p &o1.
        divide et impera.
        - intro m.
          modus aequans &im, &m |- d.
          match &d with | ep | d' end.
          + leibniz &ep in |- *.
            lemma le : Closure.Reflexive &lt &kq &c.
            {
              simpl Closure.Reflexive in |- *.
              ipso (disjoin &qa, _).
            }
            let proof sup
              := modus aequans (Interval.Bound.Law.superiority.closed.specification &c &kq), &le.
            ipso (conjoin &qu, &sup).
          + match &d' with | ms ne end.
            modus aequans (&sb &p), &ms |- d''.
            match &d'' with | mu g end.
            lemma le : Closure.Reflexive &lt (Product.first &p) &c.
            {
              simpl Closure.Reflexive in |- *.
              ipso (disjoin _, &g).
            }
            ipso (conjoin &mu, (modus aequans &closed, &le)).
        - intro d.
          match &d with | mu sup end.
          modus aequans &closed, &sup |- le.
          simpl Closure.Reflexive in &le.
          match &le with | f | g end.
          + let proof same := modus aequans (&sm &p), (conjoin &mu, &f).
            let proof qp := Option.Law.some.injectivity &same.
            ipso (Biconditional.Law.backward.elimination &im (disjoin (symm &qp), _)).
          + let proof ms := modus aequans (&sb &p), (conjoin &mu, &g).
            lemma ne : ~ (Product.first &p = &kq).
            {
              simpl (~ _) in |- *.
              intro f.
              leibniz &f, &qa in &g.
              ex (Ordered.Law.order.strict.irreflexivity &c &g) quodlibet.
            }
            ipso (Biconditional.Law.backward.elimination &im (disjoin _, (conjoin &ms, &ne))).
      }
      ipso (conjoin &ordered, (conjoin &shape', &members)).
  - lemma comm
      : Tree.Avl.split &compare (fun (j : &K) . j) &c (Tree.Avl.map Product.first &u)
        = Product.map.both (Tree.Avl.map Product.first)
            (Product.map.both (Option.map Product.first) (Tree.Avl.map Product.first))
            (Tree.Avl.split &compare Product.first &c &u).
    {
      ipso (Tree.Avl.Law.mapping.commutation.splitting &compare (fun (j : &K) . j) Product.first &c &u).
    }
    let proof so := Tree.Avl.Law.splitting.preservation.order &C Product.first &c &u &o.
    let proof sb
      := fun (p : Product &K &V) . Tree.Avl.Law.splitting.below &C Product.first &c &u p &o.
    match (Tree.Avl.split &compare Product.first &c &u) with | introduction s1 rest end.
    match &rest with | introduction mid s2 end.
    simpl in &comm, &so, &sb |- *.
    match &so with | o1 o2 end.
    lemma shape
      : Tree.Avl.Measured (Tree.Avl.map Product.first &u)
        -> Tree.Avl.Balanced (Tree.Avl.map Product.first &u)
        -> Tree.Avl.Measured (Tree.Avl.map Product.first &s1)
           /\ Tree.Avl.Balanced (Tree.Avl.map Product.first &s1).
    {
      intros mu bu.
      let proof sm'
        := Tree.Avl.Law.splitting.preservation.measurement
            &compare (fun (j : &K) . j) &c (Tree.Avl.map Product.first &u) &mu.
      let proof sb'
        := Tree.Avl.Law.splitting.preservation.balance
            &compare (fun (j : &K) . j) &c (Tree.Avl.map Product.first &u) &mu &bu.
      leibniz &comm in &sm', &sb'.
      simpl in &sm', &sb'.
      match &sm' with | m1 m2 end.
      match &sb' with | b1 b2 end.
      ipso (conjoin &m1, &b1).
    }
    lemma members
      : forall (p : Product &K &V),
          Tree.Binary.Contains p (Tree.Avl.convert.into.tree &s1)
          <-> Tree.Binary.Contains p (Tree.Avl.convert.into.tree &u)
              /\ Interval.Bound.Superior &compare (Interval.Bound.Open &c) (Product.first p).
    {
      intro p.
      let proof open := Interval.Bound.Law.superiority.open.specification &c (Product.first &p).
      divide et impera.
      - intro m.
        modus aequans (&sb &p), &m |- d.
        match &d with | mu g end.
        ipso (conjoin &mu, (modus aequans &open, &g)).
      - intro d.
        match &d with | mu sup end.
        ipso (modus aequans (&sb &p), (conjoin &mu, (modus aequans &open, &sup))).
    }
    ipso (conjoin &o1, (conjoin &shape, &members)).
  - lemma members
      : forall (p : Product &K &V),
          Tree.Binary.Contains p (Tree.Avl.convert.into.tree &u)
          <-> Tree.Binary.Contains p (Tree.Avl.convert.into.tree &u)
              /\ Interval.Bound.Superior &compare Interval.Bound.Unbounded (Product.first p).
    {
      intro p.
      divide et impera.
      - intro m.
        let proof sup
          := Interval.Bound.Law.superiority.unbounded.universality &compare (Product.first &p).
        ipso (conjoin &m, &sup).
      - intro d.
        match &d with | m sup end.
        ipso &m.
    }
    lemma shape
      : Tree.Avl.Measured (Tree.Avl.map Product.first &u)
        -> Tree.Avl.Balanced (Tree.Avl.map Product.first &u)
        -> Tree.Avl.Measured (Tree.Avl.map Product.first &u)
           /\ Tree.Avl.Balanced (Tree.Avl.map Product.first &u).
    {
      intros mu bu.
      ipso (conjoin &mu, &bu).
    }
    ipso (conjoin &o, (conjoin &shape, &members)).
Qed.

(* Both cuts keep the keys ordered, measured and balanced. *)
(* Map.Sorted.Law.tree.restriction.validity *)
Theorem validity
  : forall {K : Type} {V : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
      Ordered compare lt ->
      forall (i : Interval compare) (t : Tree.Avl (Product K V)),
        Assert (Tree.Avl.test.valid compare (Tree.Avl.map Product.first t))
        -> Assert (Tree.Avl.test.valid compare (Tree.Avl.map Product.first (restrict compare i t))).
Proof.
  intros K V compare lt C i t p.
  let proof parts
    := Biconditional.Law.forward.elimination
        (Tree.Avl.Law.validity.reflection &C (Tree.Avl.map Product.first &t)) &p.
  match &parts with | m rest end.
  match &rest with | b o end.
  let proof lower := inferior_cut &C (Interval.inferior &i) &t _ &o (Identity.reflexivity _).
  match &lower with | o1 rest1 end.
  match &rest1 with | shape1 members1 end.
  match (&shape1 &m &b) with | m1 b1 end.
  let proof upper := superior_cut &C (Interval.superior &i) _ _ &o1 (Identity.reflexivity _).
  match &upper with | o2 rest2 end.
  match &rest2 with | shape2 members2 end.
  match (&shape2 &m1 &b1) with | m2 b2 end.
  let proof facto
    := Biconditional.Law.backward.elimination
        (Tree.Avl.Law.validity.reflection &C _) (conjoin &m2, (conjoin &b2, &o2)).
  ipso facto.
Qed.

(* Map.Sorted.Law.tree.restriction.membership *)
Theorem membership
  : forall {K : Type} {V : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
      Ordered compare lt ->
      forall (i : Interval compare) (t : Tree.Avl (Product K V)) (p : Product K V),
        Tree.Avl.Ordered lt (Tree.Avl.map Product.first t) ->
        (Tree.Binary.Contains p (Tree.Avl.convert.into.tree (restrict compare i t))
          <-> Tree.Binary.Contains p (Tree.Avl.convert.into.tree t)
              /\ Interval.Contains (Product.first p) i).
Proof.
  intros K V compare lt C i t p o.
  let proof lower := inferior_cut &C (Interval.inferior &i) &t _ &o (Identity.reflexivity _).
  match &lower with | o1 rest1 end.
  match &rest1 with | shape1 members1 end.
  let proof upper := superior_cut &C (Interval.superior &i) _ _ &o1 (Identity.reflexivity _).
  match &upper with | o2 rest2 end.
  match &rest2 with | shape2 members2 end.
  let proof m2 := &members2 &p.
  let proof m1 := &members1 &p.
  divide et impera.
  - intro m.
    modus aequans &m2, &m |- d.
    match &d with | ml sup end.
    modus aequans &m1, &ml |- d'.
    match &d' with | mt inf end.
    ipso (conjoin &mt, (conjoin &inf, &sup)).
  - intro d.
    match &d with | mt c end.
    simpl Interval.Contains in &c.
    match &c with | inf sup end.
    let proof ml := modus aequans &m1, (conjoin &mt, &inf).
    ipso (modus aequans &m2, (conjoin &ml, &sup)).
Qed.

End restriction. (* Map.Sorted.Law.tree.restriction *)

End tree. (* Map.Sorted.Law.tree *)

End Law1. (* Map.Sorted.Law *)
Import Law1.

(* The map with no key. The check computes to [true] on a leaf, so
 * [Verum]'s proof [I] is its proof.
 *)
(* Map.Sorted.empty *)
(* [forall {K : Type} (compare : K -> K -> Comparison) {V : Type}, Sorted compare V] *)
Definition empty := fun {K : Type} (compare : K -> K -> Comparison) {V : Type} .
  @Map.Sorted.introduction K compare V Tree.Avl.Leaf I.

(* [tree.insert], with the proof from [tree.insertion.validity]. Keeping the
 * order needs [compare] to decide a strict order, so [insert] takes that fact as
 * an instance.
 *)
(* Map.Sorted.insert *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop},
 *   Ordered compare lt -> K -> V -> Sorted compare V -> Sorted compare V]
 *)
Definition insert
  := fun {K : Type} {compare : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (k : K) (v : V) (m : Sorted compare V) .
  match m with
  | Map.Sorted.introduction t p =>
      Map.Sorted.introduction (tree.insert compare k v t) (tree.insertion.validity C k v t p)
  end.

(* [tree.remove], with the proof from [tree.removal.validity]; it takes the
 * fact that [compare] decides a strict order as [insert] does.
 *)
(* Map.Sorted.remove *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop},
 *   Ordered compare lt -> K -> Sorted compare V -> Sorted compare V]
 *)
Definition remove
  := fun {K : Type} {compare : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (k : K) (m : Sorted compare V) .
  match m with
  | Map.Sorted.introduction t p =>
      Map.Sorted.introduction (tree.remove compare k t) (tree.removal.validity C k t p)
  end.

Module convert. (* Map.Sorted.convert *)

Module into. (* Map.Sorted.convert.into *)

(* The tree inside. *)
(* Map.Sorted.convert.into.avl *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {V : Type},
 *   Sorted compare V -> Tree.Avl (Product K V)]
 *)
Definition avl := fun {K : Type} {compare : K -> K -> Comparison} {V : Type} (m : Sorted compare V) .
  match m with
  | Map.Sorted.introduction t _ => t
  end.

(* The pairs in the order of their keys. *)
(* Map.Sorted.convert.into.list *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {V : Type},
 *   Sorted compare V -> List (Product K V)]
 *)
Definition list := fun {K : Type} {compare : K -> K -> Comparison} {V : Type} (m : Sorted compare V) .
  Tree.Binary.convert.into.list (Tree.Avl.convert.into.tree (convert.into.avl m)).

End into. (* Map.Sorted.convert.into *)

Module from. (* Map.Sorted.convert.from *)

(* The pairs of [l] inserted from the left, so that of two pairs with one
 * key the later one stands.
 *)
(* Map.Sorted.convert.from.list *)
(* [forall {K : Type} (compare : K -> K -> Comparison) {V : Type} {lt : K -> K -> Prop},
 *   Ordered compare lt -> List (Product K V) -> Sorted compare V]
 *)
Definition list
  := fun {K : Type} (compare : K -> K -> Comparison) {V : Type} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (l : List (Product K V)) .
  List.fold.left
    (fun (m : Sorted compare V) (p : Product K V) . insert (Product.first p) (Product.second p) m)
    (empty compare) l.

End from. (* Map.Sorted.convert.from *)

End convert. (* Map.Sorted.convert *)

(* The search of [tree.find] on the tree inside; it needs no proof. *)
(* Map.Sorted.find *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {V : Type}, K -> Sorted compare V -> Option V] *)
Definition find := fun {K : Type} {compare : K -> K -> Comparison} {V : Type} (k : K)
                    (m : Sorted compare V) .
  tree.find compare k (convert.into.avl m).

(* The pair with the smallest key; [None] on the empty map. *)
(* Map.Sorted.minimum *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {V : Type},
 *   Sorted compare V -> Option (Product K V)]
 *)
Definition minimum := fun {K : Type} {compare : K -> K -> Comparison} {V : Type}
                       (m : Sorted compare V) .
  Tree.Avl.minimum (convert.into.avl m).

(* The pair with the greatest key; [None] on the empty map. *)
(* Map.Sorted.maximum *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {V : Type},
 *   Sorted compare V -> Option (Product K V)]
 *)
Definition maximum := fun {K : Type} {compare : K -> K -> Comparison} {V : Type}
                       (m : Sorted compare V) .
  Tree.Avl.maximum (convert.into.avl m).

(* The pair whose key is the greatest at or below [k]; [None] where every key
 * is above [k].
 *)
(* Map.Sorted.floor *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {V : Type},
 *   K -> Sorted compare V -> Option (Product K V)]
 *)
Definition floor := fun {K : Type} {compare : K -> K -> Comparison} {V : Type} (k : K)
                     (m : Sorted compare V) .
  Tree.Avl.floor compare Product.first k (convert.into.avl m).

(* The pair whose key is the least at or above [k]; [None] where every key is
 * below [k].
 *)
(* Map.Sorted.ceiling *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {V : Type},
 *   K -> Sorted compare V -> Option (Product K V)]
 *)
Definition ceiling := fun {K : Type} {compare : K -> K -> Comparison} {V : Type} (k : K)
                       (m : Sorted compare V) .
  Tree.Avl.ceiling compare Product.first k (convert.into.avl m).

Module test. (* Map.Sorted.test *)

(* Whether [find] finds a value at the key. *)
(* Map.Sorted.test.member *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {V : Type}, K -> Sorted compare V -> Bool] *)
Definition member := fun {K : Type} {compare : K -> K -> Comparison} {V : Type} (k : K)
                      (m : Sorted compare V) .
  match find k m with
  | None   => false
  | Some _ => true
  end.

(* Whether two maps hold the same pairs, decided on their lists by the tests
 * of the keys and of the values; the lists are in the order of the keys, so
 * two trees of one mapping give one list.
 *)
(* Map.Sorted.test.equivalent *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop},
 *   Ordered compare lt -> Comparable V -> Sorted compare V -> Sorted compare V -> Bool]
 *)
Definition equivalent
  := fun {K : Type} {compare : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Ordered compare lt} {D : Comparable V} (m1 : Sorted compare V) (m2 : Sorted compare V) .
  List.equal_to (Product.equal_to (Product.introduction (Ordered.equal_to compare) Comparable.equal_to))
    (convert.into.list m1) (convert.into.list m2).

End test. (* Map.Sorted.test *)

(* [k] is a key of [m], which [test.member] decides. *)
(* Map.Sorted.Contains *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {V : Type}, K -> Sorted compare V -> Prop] *)
Definition Contains := fun {K : Type} {compare : K -> K -> Comparison} {V : Type} (k : K)
                        (m : Sorted compare V) .
  test.member k m = true.

(* The number of keys. *)
(* Map.Sorted.size *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {V : Type}, Sorted compare V -> Nat0.Fast] *)
Definition size := fun {K : Type} {compare : K -> K -> Comparison} {V : Type} (m : Sorted compare V) .
  Tree.Binary.size (Tree.Avl.convert.into.tree (convert.into.avl m)).

(* The keys in increasing order. *)
(* Map.Sorted.keys *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {V : Type}, Sorted compare V -> List K] *)
Definition keys := fun {K : Type} {compare : K -> K -> Comparison} {V : Type} (m : Sorted compare V) .
  List.map Product.first (convert.into.list m).

(* The values in the order of their keys. *)
(* Map.Sorted.values *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {V : Type}, Sorted compare V -> List V] *)
Definition values := fun {K : Type} {compare : K -> K -> Comparison} {V : Type} (m : Sorted compare V) .
  List.map Product.second (convert.into.list m).

(* [f] applied to each key and its value in the order of the keys, the
 * accumulator first, as [List.fold.left] takes it.
 *)
(* Map.Sorted.fold *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {B : Type},
 *   (B -> K -> V -> B) -> B -> Sorted compare V -> B]
 *)
Definition fold := fun {K : Type} {compare : K -> K -> Comparison} {V : Type} {B : Type}
                    (f : B -> K -> V -> B) (z : B) (m : Sorted compare V) .
  List.fold.left
    (fun (acc : B) (p : Product K V) . f acc (Product.first p) (Product.second p))
    z (convert.into.list m).

(* [f] applied to every value, the keys left as they are, with the proof
 * from [tree.mapping.validity].
 *)
(* Map.Sorted.map *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {W : Type},
 *   (V -> W) -> Sorted compare V -> Sorted compare W]
 *)
Definition map := fun {K : Type} {compare : K -> K -> Comparison} {V : Type} {W : Type}
                    (f : V -> W) (m : Sorted compare V) .
  match m with
  | Map.Sorted.introduction t p =>
      Map.Sorted.introduction (Tree.Avl.map (Product.map.second f) t) (tree.mapping.validity compare f t p)
  end.

(* The pairs whose key and value pass [p]: [m] with the key of every other
 * pair removed.
 *)
(* Map.Sorted.filter *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop},
 *   Ordered compare lt -> (K -> V -> Bool) -> Sorted compare V -> Sorted compare V]
 *)
Definition filter
  := fun {K : Type} {compare : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (p : K -> V -> Bool) (m : Sorted compare V) .
  fold
    (fun (acc : Sorted compare V) (k : K) (v : V) .
      match p k v with
      | true  => acc
      | false => remove k acc
      end)
    m m.

(* The keys of both maps; at a key of both, [f] merges the value in [m1] with
 * the value in [m2].
 *)
(* Map.Sorted.union *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop},
 *   Ordered compare lt -> (V -> V -> V) -> Sorted compare V -> Sorted compare V
 *   -> Sorted compare V]
 *)
Definition union
  := fun {K : Type} {compare : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (f : V -> V -> V) (m1 : Sorted compare V) (m2 : Sorted compare V) .
  fold
    (fun (acc : Sorted compare V) (k : K) (v2 : V) .
      insert k
        (match find k m1 with
         | None    => v2
         | Some v1 => f v1 v2
         end)
        acc)
    m1 m2.

(* [tree.restrict], with the proof from [tree.restriction.validity]: the
 * pairs whose key lies in [i].
 *)
(* Map.Sorted.restrict *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop},
 *   Ordered compare lt -> Interval compare -> Sorted compare V -> Sorted compare V]
 *)
Definition restrict
  := fun {K : Type} {compare : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (i : Interval compare) (m : Sorted compare V) .
  match m with
  | Map.Sorted.introduction t p =>
      Map.Sorted.introduction (tree.restrict compare i t) (tree.restriction.validity C i t p)
  end.

(* The same tree inside: two maps of the same pairs in trees of two shapes
 * are two values.
 *)
(* Map.Sorted.equal_to *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {V : Type},
 *   (Product K V -> Product K V -> Bool) -> Sorted compare V -> Sorted compare V -> Bool]
 *)
Definition equal_to := fun {K : Type} {compare : K -> K -> Comparison} {V : Type}
                    (tester : Product K V -> Product K V -> Bool)
                    (m1 : Sorted compare V) (m2 : Sorted compare V) .
  Tree.Avl.equal_to tester (convert.into.avl m1) (convert.into.avl m2).

(* The same value, or none, at every key: the maps hold one mapping, whatever
 * the shapes of their trees.
 *)
(* Map.Sorted.Equivalent *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {V : Type},
 *   Sorted compare V -> Sorted compare V -> Prop]
 *)
Definition Equivalent := fun {K : Type} {compare : K -> K -> Comparison} {V : Type}
                          (m1 : Sorted compare V) (m2 : Sorted compare V) .
  forall (k : K), find k m1 = find k m2.

(* A map walks as the list of its pairs in the order of their keys. *)
Instance Map_Sorted_iterable
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type},
      Iterable (Sorted compare V) (Product K V) :=
  fun (K : Type) (compare : K -> K -> Comparison) (V : Type) .
    ({| Iterable.State := List (Product K V)
      ; Iterable.seed := fun (m : Sorted compare V) . convert.into.list m
      ; Iterable.iterator :=
          {| Iterator.next := fun (l : List (Product K V)) . List.pop l
           ; Iterator.wf := List.wf |} |}).

Module Law2. (* Map.Sorted.Law *)

(* The keys of every map are ordered, read off its proof. *)
(* Map.Sorted.Law.order *)
Theorem order
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (m : Sorted compare V),
      Tree.Avl.Ordered lt (Tree.Avl.map Product.first (convert.into.avl m)).
Proof.
  intros K compare V lt C m.
  match &m with | introduction t p end.
  let proof parts
    := Biconditional.Law.forward.elimination
        (Tree.Avl.Law.validity.reflection &C (Tree.Avl.map Product.first &t)) &p.
  match &parts with | _ rest end.
  match &rest with | _ o end.
  ipso &o.
Qed.

(* Map.Sorted.Law.emptiness *)
Theorem emptiness
  : forall {K : Type} (compare : K -> K -> Comparison) (V : Type) (k : K),
      find k (@empty K compare V) = None.
Proof.
  intros K compare V k.
  quod idem est.
Qed.

Module membership. (* Map.Sorted.Law.membership *)

(* [test.member] walks the pairs, and its answer is the search for the key in
 * the tree of the keys.
 *)
(* Map.Sorted.Law.membership.projection *)
Theorem projection
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} (k : K) (m : Sorted compare V),
      test.member k m = Tree.Avl.test.member compare k (Tree.Avl.map Product.first (convert.into.avl m)).
Proof.
  intros K compare V k m.
  match &m with | introduction t p end.
  simpl test.member, find, convert.into.avl in |- *.
  rm &p.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) h end per Tree.Avl.induction.
  - quod idem est.
  - simpl in |- *.
    match (&compare &k (Product.first &b)) with | | | end.
    + ipso &IHl.
    + quod idem est.
    + ipso &IHr.
Qed.

(* Map.Sorted.Law.membership.specification *)
Theorem specification
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} (k : K) (m : Sorted compare V),
      test.member k m = true <-> (forsome (v : V), find k m = Some v).
Proof.
  intros K compare V k m.
  simpl test.member in |- *.
  match (find &k &m) with | | w end.
  - divide et impera.
    + intro e.
      ex &e quodlibet.
    + intro x.
      match &x with | introduction w e end.
      ex &e quodlibet.
  - divide et impera.
    + intro e.
      exists &w.
      quod idem est.
    + intro x.
      quod idem est.
Qed.

End membership. (* Map.Sorted.Law.membership *)

Module insertion. (* Map.Sorted.Law.insertion *)

(* Map.Sorted.Law.insertion.retrieval *)
Theorem retrieval
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (k : K) (v : V) (m : Sorted compare V),
      find k (insert k v m) = Some v.
Proof.
  intros K compare V lt C k v m.
  match &m with | introduction t p end.
  let proof o : Tree.Avl.Ordered &lt (Tree.Avl.map Product.first &t) := order (Map.Sorted.introduction &t &p).
  let proof o'
    : Tree.Avl.Ordered &lt (Tree.Avl.map Product.first (tree.insert &compare &k &v &t))
    := order (insert &k &v (Map.Sorted.introduction &t &p)).
  simpl find, insert, convert.into.avl in |- *.
  modus aequans
    (tree.insertion.membership &C &k &v &t (Product.introduction &k &v) &o),
    (disjoin (Identity.reflexivity _), _) |- ci.
  ipso
    (modus aequans (tree.search.specification &C &k &v (tree.insert &compare &k &v &t) &o'), &ci).
Qed.

(* Map.Sorted.Law.insertion.independence *)
Theorem independence
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (j : K) (k : K) (v : V) (m : Sorted compare V),
      ~ (j = k) -> find j (insert k v m) = find j m.
Proof.
  intros K compare V lt C j k v m ne.
  match &m with | introduction t p end.
  let proof o : Tree.Avl.Ordered &lt (Tree.Avl.map Product.first &t) := order (Map.Sorted.introduction &t &p).
  let proof o'
    : Tree.Avl.Ordered &lt (Tree.Avl.map Product.first (tree.insert &compare &k &v &t))
    := order (insert &k &v (Map.Sorted.introduction &t &p)).
  simpl find, insert, convert.into.avl in |- *.
  match (tree.find &compare &j &t) with | | w end |- e.
  - match (tree.find &compare &j (tree.insert &compare &k &v &t)) with | | w end |- e'.
    + quod idem est.
    + modus aequans
        (tree.search.specification &C &j &w (tree.insert &compare &k &v &t) &o'), &e' |- ci.
      modus aequans (tree.insertion.membership &C &k &v &t (Product.introduction &j &w) &o), &ci
        |- z.
      match &z with | eq | x end.
      * ex (&ne (congru Product.first, &eq)) quodlibet.
      * match &x with | cj _ end.
        modus aequans (tree.search.specification &C &j &w &t &o), &cj |- f.
        ex (trans (symm &e), &f) quodlibet.
  - modus aequans (tree.search.specification &C &j &w &t &o), &e |- cj.
    modus aequans
      (tree.insertion.membership &C &k &v &t (Product.introduction &j &w) &o),
      (disjoin _, (conjoin &cj, &ne)) |- ci.
    ipso
      (modus aequans (tree.search.specification &C &j &w (tree.insert &compare &k &v &t) &o'), &ci).
Qed.

(* Map.Sorted.Law.insertion.membership *)
Theorem membership
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (j : K) (k : K) (v : V) (m : Sorted compare V),
      test.member j (insert k v m) = true <-> j = k \/ test.member j m = true.
Proof.
  intros K compare V lt C j k v m.
  match (Bool.Law.dichotomy (Ordered.equal_to &compare &j &k)) with | e | n end.
  - let proof same := modus aequans (Ordered.Law.comparison.equality.reflection &j &k), &e.
    leibniz &same in |- *.
    simpl test.member in |- *.
    leibniz (insertion.retrieval &k &v &m) in |- *.
    divide et impera.
    + intro h.
      ipso (disjoin (refl &k), _).
    + intro h.
      quod idem est.
  - let proof different := modus aequans (Ordered.Law.comparison.equality.refutation &j &k), &n.
    simpl test.member in |- *.
    leibniz (insertion.independence &j &k &v &m &different) in |- *.
    divide et impera.
    + intro h.
      ipso (disjoin _, &h).
    + intro h.
      match &h with | same | found end.
      * ex (&different &same) quodlibet.
      * ipso &found.
Qed.

(* Map.Sorted.Law.insertion.congruence *)
Theorem congruence
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (k : K) (v : V) (m1 : Sorted compare V) (m2 : Sorted compare V),
      Equivalent m1 m2 -> Equivalent (insert k v m1) (insert k v m2).
Proof.
  intros K compare V lt C k v m1 m2 h.
  simpl Equivalent in &h |- *.
  intro j.
  match (Ordered.equal_to &compare &j &k) with | | end |- t.
  - let proof e := modus aequans (@Ordered.Law.comparison.equality.reflection _ &compare &lt &C &j &k), &t.
    leibniz &e in |- *.
    leibniz (insertion.retrieval &k &v &m1), (insertion.retrieval &k &v &m2) in |- *.
    quod idem est.
  - let proof ne := modus aequans (@Ordered.Law.comparison.equality.refutation _ &compare &lt &C &j &k), &t.
    leibniz (insertion.independence &j &k &v &m1 &ne), (insertion.independence &j &k &v &m2 &ne)
      in |- *.
    ipso (&h &j).
Qed.

(* Two insertions at two keys hold one mapping in either order. *)
(* Map.Sorted.Law.insertion.commutation *)
Theorem commutation
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (j : K) (k : K) (v : V) (w : V) (m : Sorted compare V),
      ~ (j = k) -> Equivalent (insert j v (insert k w m)) (insert k w (insert j v m)).
Proof.
  intros K compare V lt C j k v w m ne.
  simpl Equivalent in |- *.
  intro i.
  match (Ordered.equal_to &compare &i &j) with | | end |- t.
  - let proof e := modus aequans (@Ordered.Law.comparison.equality.reflection _ &compare &lt &C &i &j), &t.
    leibniz &e in |- *.
    leibniz (insertion.retrieval &j &v (insert &k &w &m)) in |- *.
    leibniz (insertion.independence &j &k &w (insert &j &v &m) &ne) in |- *.
    leibniz (insertion.retrieval &j &v &m) in |- *.
    quod idem est.
  - let proof nij := modus aequans (@Ordered.Law.comparison.equality.refutation _ &compare &lt &C &i &j), &t.
    match (Ordered.equal_to &compare &i &k) with | | end |- s.
    + let proof e := modus aequans (@Ordered.Law.comparison.equality.reflection _ &compare &lt &C &i &k), &s.
      leibniz &e in &nij |- *.
      leibniz (insertion.independence &k &j &v (insert &k &w &m) &nij) in |- *.
      leibniz (insertion.retrieval &k &w &m), (insertion.retrieval &k &w (insert &j &v &m)) in |- *.
      quod idem est.
    + let proof nik := modus aequans (@Ordered.Law.comparison.equality.refutation _ &compare &lt &C &i &k), &s.
      leibniz (insertion.independence &i &j &v (insert &k &w &m) &nij) in |- *.
      leibniz (insertion.independence &i &k &w &m &nik) in |- *.
      leibniz (insertion.independence &i &k &w (insert &j &v &m) &nik) in |- *.
      leibniz (insertion.independence &i &j &v &m &nij) in |- *.
      quod idem est.
Qed.

Module size. (* Map.Sorted.Law.insertion.size *)

(* Map.Sorted.Law.insertion.size.growth *)
Theorem growth
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (k : K) (v : V) (m : Sorted compare V),
      test.member k m = false -> size (insert k v m) = (++ (size m))%nat0_fast.
Proof.
  intros K compare V lt C k v m e.
  leibniz (membership.projection &k &m) in &e.
  match &m with | introduction t p end.
  simpl convert.into.avl in &e.
  simpl size, insert, convert.into.avl in |- *.
  leibniz
    <- (Tree.Avl.Law.mapping.preservation.size Product.first (tree.insert &compare &k &v &t)),
    <- (Tree.Avl.Law.mapping.preservation.size Product.first &t),
    (tree.insertion.projection &C &k &v &t)
    in |- *.
  ipso (Tree.Avl.Law.insertion.size.growth &compare &k (Tree.Avl.map Product.first &t) &e).
Qed.

(* Map.Sorted.Law.insertion.size.invariance *)
Theorem invariance
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (k : K) (v : V) (m : Sorted compare V),
      test.member k m = true -> size (insert k v m) = size m.
Proof.
  intros K compare V lt C k v m e.
  leibniz (membership.projection &k &m) in &e.
  match &m with | introduction t p end.
  simpl convert.into.avl in &e.
  simpl size, insert, convert.into.avl in |- *.
  leibniz
    <- (Tree.Avl.Law.mapping.preservation.size Product.first (tree.insert &compare &k &v &t)),
    <- (Tree.Avl.Law.mapping.preservation.size Product.first &t),
    (tree.insertion.projection &C &k &v &t)
    in |- *.
  ipso (Tree.Avl.Law.insertion.size.invariance &compare &k (Tree.Avl.map Product.first &t) &e).
Qed.

End size. (* Map.Sorted.Law.insertion.size *)

(* The pairs of a list inserted from the left, into any map [m0], as
 * [convert.from.list] does into [empty].
 *)
Module iteration. (* Map.Sorted.Law.insertion.iteration *)

(* A list with no pair at [k] leaves [find k] as it was. *)
(* Map.Sorted.Law.insertion.iteration.absence *)
Theorem absence
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (k : K) (m0 : Sorted compare V) (l : List (Product K V)),
      (forall (v : V), ~ (l contains_member (Product.introduction k v))%list) ->
      find k
        (List.fold.left
          (fun (m : Sorted compare V) (p : Product K V) . insert (Product.first p) (Product.second p) m)
          m0 l)
      = find k m0.
Proof.
  intros K compare V lt C k m0 l.
  extro &m0.
  match &l with | | q l' by IH end per List.induction.
  - intros m0 h.
    quod idem est.
  - intros m0 h.
    match &q with | introduction j w end.
    lemma ne : ~ (&k = &j).
    {
      simpl (~ _) in |- *.
      intro e.
      lemma c : ((Product.introduction &j &w :: &l') contains_member (Product.introduction &k &w))%list.
      {
        simpl in |- *.
        leibniz &e in |- *.
        ipso (disjoin (Identity.reflexivity (Product.introduction &j &w)), _).
      }
      ex (&h &w &c) quodlibet.
    }
    lemma h' : forall (v : &V), ~ (&l' contains_member (Product.introduction &k v))%list.
    {
      intro v.
      simpl (~ _) in |- *.
      intro c.
      lemma c' : ((Product.introduction &j &w :: &l') contains_member (Product.introduction &k v))%list.
      {
        simpl in |- *.
        ipso (disjoin _, &c).
      }
      ex (&h v &c') quodlibet.
    }
    ipso
      (Identity.transitivity
        (&IH (insert &j &w m0) &h')
        (insertion.independence &k &j &w m0 &ne)).
Qed.

(* Of a list sorted strictly by key, the pair at [k] is the last inserted at
 * [k], since no later pair has that key.
 *)
(* Map.Sorted.Law.insertion.iteration.presence *)
Theorem presence
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (k : K) (v : V) (m0 : Sorted compare V) (l : List (Product K V)),
      List.Sorted
        (fun (p : Product K V) (q : Product K V) .
          Ordered.less_than compare (Product.first p) (Product.first q))
        l ->
      (l contains_member (Product.introduction k v))%list ->
      find k
        (List.fold.left
          (fun (m : Sorted compare V) (p : Product K V) . insert (Product.first p) (Product.second p) m)
          m0 l)
      = Some v.
Proof.
  intros K compare V lt C k v m0 l.
  extro &m0.
  match &l with | | q l' by IH end per List.induction.
  - intros m0 s c.
    ex &c quodlibet.
  - intros m0 s c.
    match &q with | introduction j w end.
    simpl in &s.
    match &s with | below s' end.
    simpl in &c.
    match &c with | e | c' end.
    + let proof kj := congru Product.first, &e.
      let proof vw := congru Product.second, &e.
      simpl in &kj, &vw.
      leibniz &kj, &vw in |- *.
      lemma none : forall (u : &V), ~ (&l' contains_member (Product.introduction &j u))%list.
      {
        intro u.
        simpl (~ _) in |- *.
        intro cu.
        let proof b : Ordered.less_than &compare &j &j = true
          := List.Law.quantification.all.forward.specification &below (Product.introduction &j u) &cu.
        let proof r := modus aequans (Ordered.Law.order.strict.reflection &j &j), &b.
        ex (Ordered.Law.order.strict.irreflexivity &j &r) quodlibet.
      }
      ipso
        (Identity.transitivity
          (absence &j (insert &j &w m0) &l' &none)
          (insertion.retrieval &j &w m0)).
    + ipso (&IH (insert &j &w m0) &s' &c').
Qed.

End iteration. (* Map.Sorted.Law.insertion.iteration *)

End insertion. (* Map.Sorted.Law.insertion *)

Module removal. (* Map.Sorted.Law.removal *)

(* Map.Sorted.Law.removal.absence *)
Theorem absence
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (k : K) (m : Sorted compare V),
      find k (remove k m) = None.
Proof.
  intros K compare V lt C k m.
  match &m with | introduction t p end.
  let proof o : Tree.Avl.Ordered &lt (Tree.Avl.map Product.first &t) := order (Map.Sorted.introduction &t &p).
  let proof o'
    : Tree.Avl.Ordered &lt (Tree.Avl.map Product.first (tree.remove &compare &k &t))
    := order (remove &k (Map.Sorted.introduction &t &p)).
  simpl find, remove, convert.into.avl in |- *.
  match (tree.find &compare &k (tree.remove &compare &k &t)) with | | w end |- e.
  - quod idem est.
  - modus aequans (tree.search.specification &C &k &w (tree.remove &compare &k &t) &o'), &e |- ci.
    modus aequans (tree.removal.membership &C &k &t (Product.introduction &k &w) &o), &ci |- z.
    match &z with | _ ne end.
    ex (&ne (Identity.reflexivity &k)) quodlibet.
Qed.

(* Map.Sorted.Law.removal.independence *)
Theorem independence
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (j : K) (k : K) (m : Sorted compare V),
      ~ (j = k) -> find j (remove k m) = find j m.
Proof.
  intros K compare V lt C j k m ne.
  match &m with | introduction t p end.
  let proof o : Tree.Avl.Ordered &lt (Tree.Avl.map Product.first &t) := order (Map.Sorted.introduction &t &p).
  let proof o'
    : Tree.Avl.Ordered &lt (Tree.Avl.map Product.first (tree.remove &compare &k &t))
    := order (remove &k (Map.Sorted.introduction &t &p)).
  simpl find, remove, convert.into.avl in |- *.
  match (tree.find &compare &j &t) with | | w end |- e.
  - match (tree.find &compare &j (tree.remove &compare &k &t)) with | | w end |- e'.
    + quod idem est.
    + modus aequans (tree.search.specification &C &j &w (tree.remove &compare &k &t) &o'), &e'
        |- ci.
      modus aequans (tree.removal.membership &C &k &t (Product.introduction &j &w) &o), &ci
        |- z.
      match &z with | cj _ end.
      modus aequans (tree.search.specification &C &j &w &t &o), &cj |- f.
      ex (trans (symm &e), &f) quodlibet.
  - modus aequans (tree.search.specification &C &j &w &t &o), &e |- cj.
    modus aequans
      (tree.removal.membership &C &k &t (Product.introduction &j &w) &o), (conjoin &cj, &ne)
      |- ci.
    ipso
      (modus aequans (tree.search.specification &C &j &w (tree.remove &compare &k &t) &o'), &ci).
Qed.

(* Map.Sorted.Law.removal.membership *)
Theorem membership
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (j : K) (k : K) (m : Sorted compare V),
      test.member j (remove k m) = true <-> test.member j m = true /\ ~ (j = k).
Proof.
  intros K compare V lt C j k m.
  match (Bool.Law.dichotomy (Ordered.equal_to &compare &j &k)) with | e | n end.
  - let proof same := modus aequans (Ordered.Law.comparison.equality.reflection &j &k), &e.
    leibniz &same in |- *.
    simpl test.member in |- *.
    leibniz (removal.absence &k &m) in |- *.
    divide et impera.
    + intro h.
      ex &h quodlibet.
    + intro h.
      match &h with | _ different end.
      ex (&different (refl &k)) quodlibet.
  - let proof different := modus aequans (Ordered.Law.comparison.equality.refutation &j &k), &n.
    simpl test.member in |- *.
    leibniz (removal.independence &j &k &m &different) in |- *.
    divide et impera.
    + intro h.
      ipso (conjoin &h, &different).
    + intro h.
      match &h with | found _ end.
      ipso &found.
Qed.

(* Map.Sorted.Law.removal.congruence *)
Theorem congruence
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (k : K) (m1 : Sorted compare V) (m2 : Sorted compare V),
      Equivalent m1 m2 -> Equivalent (remove k m1) (remove k m2).
Proof.
  intros K compare V lt C k m1 m2 h.
  simpl Equivalent in &h |- *.
  intro j.
  match (Ordered.equal_to &compare &j &k) with | | end |- t.
  - let proof e := modus aequans (@Ordered.Law.comparison.equality.reflection _ &compare &lt &C &j &k), &t.
    leibniz &e in |- *.
    leibniz (removal.absence &k &m1), (removal.absence &k &m2) in |- *.
    quod idem est.
  - let proof ne := modus aequans (@Ordered.Law.comparison.equality.refutation _ &compare &lt &C &j &k), &t.
    leibniz (removal.independence &j &k &m1 &ne), (removal.independence &j &k &m2 &ne) in |- *.
    ipso (&h &j).
Qed.

Module size. (* Map.Sorted.Law.removal.size *)

(* Map.Sorted.Law.removal.size.shrinkage *)
Theorem shrinkage
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (k : K) (m : Sorted compare V),
      test.member k m = true -> (++ (size (remove k m)))%nat0_fast = size m.
Proof.
  intros K compare V lt C k m e.
  leibniz (membership.projection &k &m) in &e.
  match &m with | introduction t p end.
  simpl convert.into.avl in &e.
  simpl size, remove, convert.into.avl in |- *.
  leibniz
    <- (Tree.Avl.Law.mapping.preservation.size Product.first (tree.remove &compare &k &t)),
    <- (Tree.Avl.Law.mapping.preservation.size Product.first &t),
    (tree.removal.projection &compare &k &t)
    in |- *.
  ipso (Tree.Avl.Law.removal.size.shrinkage &compare &k (Tree.Avl.map Product.first &t) &e).
Qed.

(* Map.Sorted.Law.removal.size.invariance *)
Theorem invariance
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (k : K) (m : Sorted compare V),
      test.member k m = false -> size (remove k m) = size m.
Proof.
  intros K compare V lt C k m e.
  leibniz (membership.projection &k &m) in &e.
  match &m with | introduction t p end.
  simpl convert.into.avl in &e.
  simpl size, remove, convert.into.avl in |- *.
  leibniz
    <- (Tree.Avl.Law.mapping.preservation.size Product.first (tree.remove &compare &k &t)),
    <- (Tree.Avl.Law.mapping.preservation.size Product.first &t),
    (tree.removal.projection &compare &k &t)
    in |- *.
  ipso (Tree.Avl.Law.removal.size.invariance &compare &k (Tree.Avl.map Product.first &t) &e).
Qed.

End size. (* Map.Sorted.Law.removal.size *)

End removal. (* Map.Sorted.Law.removal *)

Module conversion. (* Map.Sorted.Law.conversion *)

(* Map.Sorted.Law.conversion.injectivity *)
Theorem injectivity
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type}
      (m1 : Sorted compare V) (m2 : Sorted compare V),
      convert.into.avl m1 = convert.into.avl m2 -> m1 = m2.
Proof.
  intros K compare V m1 m2.
  match &m1 with | introduction t1 p1 end.
  match &m2 with | introduction t2 p2 end.
  simpl convert.into.avl in |- *.
  intro e.
  extro &p2.
  match &e with end.
  intro p2.
  ipso (congru (Map.Sorted.introduction &t1), (Assert.Law.uniqueness _ &p1 &p2)).
Qed.

(* Map.Sorted.Law.conversion.size *)
Theorem size
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} (m : Sorted compare V),
      List.length (convert.into.list m) = size m.
Proof.
  intros K compare V m.
  match &m with | introduction t p end.
  ipso (Tree.Binary.Law.conversion.size (Tree.Avl.convert.into.tree &t)).
Qed.

(* The pairs come in increasing order of their keys, the order of the tree
 * of the keys carried over by [Product.first].
 *)
(* Map.Sorted.Law.conversion.order *)
Theorem order
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (m : Sorted compare V),
      List.Sorted
        (fun (p : Product K V) (q : Product K V) .
          Ordered.less_than compare (Product.first p) (Product.first q))
        (convert.into.list m).
Proof.
  intros K compare V lt C m.
  match &m with | introduction t p end.
  let proof o : Tree.Avl.Ordered &lt (Tree.Avl.map Product.first &t) := order (Map.Sorted.introduction &t &p).
  simpl Tree.Avl.Ordered in &o.
  leibniz (Tree.Avl.Law.mapping.commutation.conversion.tree Product.first &t) in &o.
  let proof s
    := Tree.Bst.Law.order.sortedness &C (Tree.Binary.map Product.first (Tree.Avl.convert.into.tree &t)) &o.
  leibniz (Tree.Binary.Law.conversion.mapping Product.first (Tree.Avl.convert.into.tree &t)) in &s.
  simpl convert.into.list, convert.into.avl in |- *.
  ipso
    (modus aequans
      (List.Law.sortedness.mapping
        (Ordered.less_than &compare) Product.first
        (Tree.Binary.convert.into.list (Tree.Avl.convert.into.tree &t))),
      &s).
Qed.

(* The search finds a value exactly where the tree holds the pair, since the
 * tree of the keys is ordered, and the tree's pairs are those of its list.
 *)
(* Map.Sorted.Law.conversion.retrieval *)
Theorem retrieval
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (k : K) (v : V) (m : Sorted compare V),
      find k m = Some v <-> (convert.into.list m contains_member (Product.introduction k v))%list.
Proof.
  intros K compare V lt C k v m.
  let proof o
    : Tree.Avl.Ordered &lt (Tree.Avl.map Product.first (convert.into.avl &m)) := Law2.order &m.
  let proof found := tree.search.specification &C &k &v (convert.into.avl &m) &o.
  let proof listed
    := Tree.Binary.Law.conversion.membership
        (Product.introduction &k &v) (Tree.Avl.convert.into.tree (convert.into.avl &m)).
  ipso (Biconditional.Law.transitivity &found &listed).
Qed.

Module list. (* Map.Sorted.Law.conversion.list *)

(* Map.Sorted.Law.conversion.list.emptiness *)
Theorem emptiness
  : forall {K : Type} (compare : K -> K -> Comparison) (V : Type) {lt : K -> K -> Prop}
      {C : Ordered compare lt},
      @convert.from.list K compare V lt C []%list = empty compare.
Proof.
  intros K compare V lt C.
  quod idem est.
Qed.

(* The last pair of the list is inserted last. *)
(* Map.Sorted.Law.conversion.list.appending *)
Theorem appending
  : forall {K : Type} (compare : K -> K -> Comparison) {V : Type} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (l : List (Product K V)) (p : Product K V),
      convert.from.list compare (List.append l p)
      = insert (Product.first p) (Product.second p) (convert.from.list compare l).
Proof.
  intros K compare V lt C l p.
  simpl convert.from.list in |- *.
  leibniz
    (List.Law.appending.specification &l &p),
    (List.Law.folding.left.composition.over.concatenation
      (fun (m : Sorted &compare &V) (q : Product &K &V) .
        insert (Product.first q) (Product.second q) m)
      (empty &compare) &l (&p :: [])%list)
    in |- *.
  quod idem est.
Qed.

(* Map.Sorted.Law.conversion.list.retrieval *)
Theorem retrieval
  : forall {K : Type} (compare : K -> K -> Comparison) {V : Type} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (l : List (Product K V)) (k : K) (v : V),
      find k (convert.from.list compare (List.append l (Product.introduction k v))) = Some v.
Proof.
  intros K compare V lt C l k v.
  leibniz (conversion.list.appending &compare &l (Product.introduction &k &v)) in |- *.
  ipso (insertion.retrieval &k &v (convert.from.list &compare &l)).
Qed.

(* Map.Sorted.Law.conversion.list.independence *)
Theorem independence
  : forall {K : Type} (compare : K -> K -> Comparison) {V : Type} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (l : List (Product K V)) (p : Product K V) (j : K),
      ~ (j = Product.first p) ->
      find j (convert.from.list compare (List.append l p)) = find j (convert.from.list compare l).
Proof.
  intros K compare V lt C l p j ne.
  leibniz (conversion.list.appending &compare &l &p) in |- *.
  ipso
    (insertion.independence
      &j (Product.first &p) (Product.second &p) (convert.from.list &compare &l) &ne).
Qed.

End list. (* Map.Sorted.Law.conversion.list *)

End conversion. (* Map.Sorted.Law.conversion *)

Module keys. (* Map.Sorted.Law.keys *)

(* Map.Sorted.Law.keys.order *)
Theorem order
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (m : Sorted compare V),
      List.Sorted (Ordered.less_than compare) (keys m).
Proof.
  intros K compare V lt C m.
  simpl keys in |- *.
  ipso
    (modus aequans
      (List.Law.sortedness.mapping (Ordered.less_than &compare) Product.first (convert.into.list &m)),
      (conversion.order &m)).
Qed.

(* Map.Sorted.Law.keys.length *)
Theorem length
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} (m : Sorted compare V),
      List.length (keys m) = size m.
Proof.
  intros K compare V m.
  simpl keys in |- *.
  leibniz (List.Law.mapping.preservation.length Product.first (convert.into.list &m)) in |- *.
  ipso (conversion.size &m).
Qed.

(* A key is in the list exactly when the map holds a value at it: the pair
 * found by [find] is a member of the tree, and a member's key is found.
 *)
(* Map.Sorted.Law.keys.membership *)
Theorem membership
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (k : K) (m : Sorted compare V),
      test.member k m = true <-> (keys m contains_member k)%list.
Proof.
  intros K compare V lt C k m.
  let proof o
    : Tree.Avl.Ordered &lt (Tree.Avl.map Product.first (convert.into.avl &m)) := Law2.order &m.
  let proof cs := membership.specification &k &m.
  let proof ks := List.Law.mapping.membership.specification Product.first &k (convert.into.list &m).
  simpl keys in |- *.
  divide et impera.
  - intro c.
    modus aequans &cs, &c |- x.
    match &x with | introduction v e end.
    let proof ct
      := modus aequans (tree.search.specification &C &k &v (convert.into.avl &m) &o), &e.
    let proof cl
      := modus aequans
          (Tree.Binary.Law.conversion.membership
            (Product.introduction &k &v) (Tree.Avl.convert.into.tree (convert.into.avl &m))),
          &ct.
    ipso
      (modus aequans &ks,
        (Exists.introduction
          (Product.introduction &k &v) (conjoin &cl, (Identity.reflexivity &k)))).
  - intro c.
    modus aequans &ks, &c |- x.
    match &x with | introduction p w end.
    match &w with | cp e end.
    match &p with | introduction pk pv end.
    simpl in &e.
    leibniz <- &e in &cp.
    let proof ct
      := modus aequans
          (Tree.Binary.Law.conversion.membership
            (Product.introduction &k &pv) (Tree.Avl.convert.into.tree (convert.into.avl &m))),
          &cp.
    let proof f
      := modus aequans (tree.search.specification &C &k &pv (convert.into.avl &m) &o), &ct.
    ipso (modus aequans &cs, (Exists.introduction &pv &f)).
Qed.

End keys. (* Map.Sorted.Law.keys *)

Module values. (* Map.Sorted.Law.values *)

(* Map.Sorted.Law.values.length *)
Theorem length
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} (m : Sorted compare V),
      List.length (values m) = size m.
Proof.
  intros K compare V m.
  simpl values in |- *.
  leibniz (List.Law.mapping.preservation.length Product.second (convert.into.list &m)) in |- *.
  ipso (conversion.size &m).
Qed.

End values. (* Map.Sorted.Law.values *)

Module mapping. (* Map.Sorted.Law.mapping *)

(* Map.Sorted.Law.mapping.search *)
Theorem search
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {W : Type}
      (f : V -> W) (k : K) (m : Sorted compare V),
      find k (map f m) = Option.map f (find k m).
Proof.
  intros K compare V W f k m.
  match &m with | introduction t p end.
  simpl find, map, convert.into.avl in |- *.
  rm &p.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) h end per Tree.Avl.induction.
  - quod idem est.
  - match &b with | introduction bk bv end.
    simpl in |- *.
    match (&compare &k &bk) with | | | end.
    + ipso &IHl.
    + quod idem est.
    + ipso &IHr.
Qed.

(* Map.Sorted.Law.mapping.membership *)
Theorem membership
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {W : Type}
      (f : V -> W) (k : K) (m : Sorted compare V),
      test.member k (map f m) = test.member k m.
Proof.
  intros K compare V W f k m.
  simpl test.member in |- *.
  leibniz (mapping.search &f &k &m) in |- *.
  match (find &k &m) with | | w end.
  - quod idem est.
  - quod idem est.
Qed.

(* Map.Sorted.Law.mapping.keys *)
Theorem keys
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {W : Type}
      (f : V -> W) (m : Sorted compare V),
      keys (map f m) = keys m.
Proof.
  intros K compare V W f m.
  match &m with | introduction t p end.
  simpl keys, map, convert.into.list, convert.into.avl in |- *.
  euclid List.map Product.first (Tree.Binary.convert.into.list
          (Tree.Avl.convert.into.tree (Tree.Avl.map (Product.map.second &f) &t)))
    = Tree.Binary.convert.into.list (Tree.Binary.map Product.first
          (Tree.Avl.convert.into.tree (Tree.Avl.map (Product.map.second &f) &t)))
        per Tree.Binary.Law.conversion.mapping
              Product.first (Tree.Avl.convert.into.tree (Tree.Avl.map (Product.map.second &f) &t))
    = Tree.Binary.convert.into.list (Tree.Avl.convert.into.tree
          (Tree.Avl.map Product.first (Tree.Avl.map (Product.map.second &f) &t)))
        per Tree.Avl.Law.mapping.commutation.conversion.tree
              Product.first (Tree.Avl.map (Product.map.second &f) &t)
    = Tree.Binary.convert.into.list (Tree.Avl.convert.into.tree (Tree.Avl.map Product.first &t))
        per tree.mapping.projection &f &t
    = Tree.Binary.convert.into.list
          (Tree.Binary.map Product.first (Tree.Avl.convert.into.tree &t))
        per Tree.Avl.Law.mapping.commutation.conversion.tree Product.first &t
    = List.map Product.first (Tree.Binary.convert.into.list (Tree.Avl.convert.into.tree &t))
        per Tree.Binary.Law.conversion.mapping Product.first (Tree.Avl.convert.into.tree &t).
Qed.

(* Both sides are carried to the tree, where taking the values after [f]
 * and applying [f] after taking the values are one map, by composition and
 * extensionality.
 *)
(* Map.Sorted.Law.mapping.values *)
Theorem values
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {W : Type}
      (f : V -> W) (m : Sorted compare V),
      values (map f m) = List.map f (values m).
Proof.
  intros K compare V W f m.
  match &m with | introduction t p end.
  simpl values, map, convert.into.list, convert.into.avl in |- *.
  lemma same
    : forall (q : Product &K &V), Product.second (Product.map.second &f q) = &f (Product.second q).
  {
    intro q.
    match &q with | introduction a b end.
    quod idem est.
  }
  leibniz
    <- (Tree.Binary.Law.conversion.mapping
        Product.second (Tree.Avl.convert.into.tree (Tree.Avl.map (Product.map.second &f) &t))),
    <- (Tree.Binary.Law.conversion.mapping Product.second (Tree.Avl.convert.into.tree &t)),
    <- (Tree.Binary.Law.conversion.mapping
        &f (Tree.Binary.map Product.second (Tree.Avl.convert.into.tree &t))),
    <- (Tree.Avl.Law.mapping.commutation.conversion.tree
        Product.second (Tree.Avl.map (Product.map.second &f) &t)),
    <- (Tree.Avl.Law.mapping.commutation.conversion.tree Product.second &t),
    <- (Tree.Avl.Law.mapping.commutation.conversion.tree &f (Tree.Avl.map Product.second &t)),
    (Tree.Avl.Law.mapping.composition (Product.map.second &f) Product.second &t),
    (Tree.Avl.Law.mapping.composition Product.second &f &t),
    (Tree.Avl.Law.mapping.extensionality
      (fun (q : Product &K &V) . Product.second (Product.map.second &f q))
      (fun (q : Product &K &V) . &f (Product.second q)) &t &same)
    in |- *.
  quod idem est.
Qed.

(* Map.Sorted.Law.mapping.conversion *)
Theorem conversion
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {W : Type}
      (f : V -> W) (m : Sorted compare V),
      convert.into.list (map f m) = List.map (Product.map.second f) (convert.into.list m).
Proof.
  intros K compare V W f m.
  match &m with | introduction t p end.
  simpl map, convert.into.list, convert.into.avl in |- *.
  leibniz
    (Tree.Avl.Law.mapping.commutation.conversion.tree (Product.map.second &f) &t),
    (Tree.Binary.Law.conversion.mapping (Product.map.second &f) (Tree.Avl.convert.into.tree &t))
    in |- *.
  quod idem est.
Qed.

(* Map.Sorted.Law.mapping.size *)
Theorem size
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {W : Type}
      (f : V -> W) (m : Sorted compare V),
      size (map f m) = size m.
Proof.
  intros K compare V W f m.
  match &m with | introduction t p end.
  simpl size, map, convert.into.avl in |- *.
  ipso (Tree.Avl.Law.mapping.preservation.size (Product.map.second &f) &t).
Qed.

(* Map.Sorted.Law.mapping.congruence *)
Theorem congruence
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {W : Type}
      (f : V -> W) (m1 : Sorted compare V) (m2 : Sorted compare V),
      Equivalent m1 m2 -> Equivalent (map f m1) (map f m2).
Proof.
  intros K compare V W f m1 m2 h.
  simpl Equivalent in &h |- *.
  intro k.
  leibniz (mapping.search &f &k &m1), (mapping.search &f &k &m2), (&h &k) in |- *.
  quod idem est.
Qed.

End mapping. (* Map.Sorted.Law.mapping *)

Module filtering. (* Map.Sorted.Law.filtering *)

(* The fold runs over a map [acc] and a list [l] of pairs: a value is found
 * at [k] in the end exactly when it was found in [acc] and every pair of [l]
 * at [k] passes [p]. A pair of the list of [m] is what [find] finds in [m],
 * so the one pair at [k] is the one with the value found.
 *)
(* Map.Sorted.Law.filtering.retrieval *)
Theorem retrieval
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (p : K -> V -> Bool) (k : K) (v : V) (m : Sorted compare V),
      find k (filter p m) = Some v <-> find k m = Some v /\ p k v = true.
Proof.
  intros K compare V lt C p k v m.
  lemma general
    : forall (l : List (Product &K &V)) (acc : Sorted &compare &V),
        find &k
          (List.fold.left
            (fun (a : Sorted &compare &V) (q : Product &K &V) .
              match &p (Product.first q) (Product.second q) with
              | true  => a
              | false => remove (Product.first q) a
              end)
            acc l)
          = Some &v
        <-> find &k acc = Some &v
            /\ (forall (w : &V),
                  (l contains_member (Product.introduction &k w))%list -> &p &k w = true).
  {
    intro l.
    match &l with | | q l' by IH end per List.induction.
    - intro acc.
      simpl in |- *.
      divide et impera.
      + intro f.
        lemma none : forall (w : &V), Falsum -> &p &k w = true.
        {
          intros w x.
          ex &x quodlibet.
        }
        ipso (conjoin &f, &none).
      + intro h.
        match &h with | f _ end.
        ipso &f.
    - intro acc.
      match &q with | introduction j u end.
      simpl in |- *.
      match (&p &j &u) with | | end |- c.
      + let proof i := &IH &acc.
        divide et impera.
        * intro h.
          modus aequans &i, &h |- both.
          match &both with | fa rest end.
          lemma every
            : forall (w : &V),
                (Product.introduction &k w = Product.introduction &j &u
                  \/ (&l' contains_member (Product.introduction &k w))%list)
                -> &p &k w = true.
          {
            intros w d.
            match &d with | e | mk end.
            - match (Product.Law.introduction.injectivity &e) with | kj wu end.
              leibniz &kj, &wu in |- *.
              ipso &c.
            - ipso (&rest &w &mk).
          }
          ipso (conjoin &fa, &every).
        * intro h.
          match &h with | fa every end.
          lemma rest
            : forall (w : &V),
                (&l' contains_member (Product.introduction &k w))%list -> &p &k w = true.
          {
            intros w mk.
            ipso (&every &w (disjoin _, &mk)).
          }
          ipso (modus aequans &i, (conjoin &fa, &rest)).
      + let proof i := &IH (remove &j &acc).
        match (Ordered.equal_to &compare &k &j) with | | end |- d.
        * modus aequans (Ordered.Law.comparison.equality.reflection &k &j), &d |- kj.
          leibniz &kj in |- *.
          leibniz &kj in &i.
          divide et impera.
          -- intro h.
            modus aequans &i, &h |- both.
            match &both with | fr _ end.
            leibniz (removal.absence &j &acc) in &fr.
            ex &fr quodlibet.
          -- intro h.
            match &h with | _ every end.
            let proof pu := &every &u (disjoin (refl (Product.introduction &j &u)), _).
            leibniz &c in &pu.
            ex &pu quodlibet.
        * modus aequans (Ordered.Law.comparison.equality.refutation &k &j), &d |- nkj.
          let proof same := removal.independence &k &j &acc &nkj.
          leibniz &same in &i.
          divide et impera.
          -- intro h.
            modus aequans &i, &h |- both.
            match &both with | fa rest end.
            lemma every
              : forall (w : &V),
                  (Product.introduction &k w = Product.introduction &j &u
                    \/ (&l' contains_member (Product.introduction &k w))%list)
                  -> &p &k w = true.
            {
              intros w e.
              match &e with | ek | mk end.
              - match (Product.Law.introduction.injectivity &ek) with | kj _ end.
                ex (&nkj &kj) quodlibet.
              - ipso (&rest &w &mk).
            }
            ipso (conjoin &fa, &every).
          -- intro h.
            match &h with | fa every end.
            lemma rest
              : forall (w : &V),
                  (&l' contains_member (Product.introduction &k w))%list -> &p &k w = true.
            {
              intros w mk.
              ipso (&every &w (disjoin _, &mk)).
            }
            ipso (modus aequans &i, (conjoin &fa, &rest)).
  }
  let proof g := &general (convert.into.list &m) &m.
  divide et impera.
  - intro h.
    modus aequans &g, &h |- both.
    match &both with | fa every end.
    ipso (conjoin &fa, (&every &v (modus aequans (conversion.retrieval &k &v &m), &fa))).
  - intro h.
    match &h with | fa pv end.
    lemma every
      : forall (w : &V),
          (convert.into.list &m contains_member (Product.introduction &k w))%list
          -> &p &k w = true.
    {
      intros w mk.
      modus aequans (conversion.retrieval &k &w &m), &mk |- fw.
      leibniz &fa in &fw.
      let proof vw := Option.Law.some.injectivity &fw.
      leibniz <- &vw in |- *.
      ipso &pv.
    }
    ipso (modus aequans &g, (conjoin &fa, &every)).
Qed.

(* Map.Sorted.Law.filtering.congruence *)
Theorem congruence
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (p : K -> V -> Bool) (m1 : Sorted compare V) (m2 : Sorted compare V),
      Equivalent m1 m2 -> Equivalent (filter p m1) (filter p m2).
Proof.
  intros K compare V lt C p m1 m2 h.
  simpl Equivalent in &h |- *.
  intro k.
  match (find &k (filter &p &m1)) with | | v end |- f1.
  - match (find &k (filter &p &m2)) with | | w end |- f2.
    + quod idem est.
    + modus aequans (filtering.retrieval &p &k &w &m2), &f2 |- z.
      match &z with | fw pw end.
      leibniz <- (&h &k) in &fw.
      modus aequans (filtering.retrieval &p &k &w &m1), (conjoin &fw, &pw) |- g.
      ex (trans (symm &f1), &g) quodlibet.
  - modus aequans (filtering.retrieval &p &k &v &m1), &f1 |- z.
    match &z with | fv pv end.
    leibniz (&h &k) in &fv.
    modus aequans (filtering.retrieval &p &k &v &m2), (conjoin &fv, &pv) |- g.
    ipso &g.
Qed.

End filtering. (* Map.Sorted.Law.filtering *)

Module minimum. (* Map.Sorted.Law.minimum *)

Module absence. (* Map.Sorted.Law.minimum.absence *)

(* Map.Sorted.Law.minimum.absence.specification *)
Theorem specification
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (m : Sorted compare V),
      minimum m = None <-> (forall (k : K), find k m = None).
Proof.
  intros K compare V lt C m.
  let proof o := Law2.order &m.
  let proof search
    := fun (j : &K) (w : &V) . tree.search.specification &C j w (convert.into.avl &m) &o.
  let proof lookup := Tree.Avl.Law.minimum.absence.specification (convert.into.avl &m).
  divide et impera.
  - intros e k.
    modus aequans &lookup, &e |- empty.
    match (find &k &m) with | None | Some v end |- found.
    + quod idem est.
    + let proof c := modus aequans (&search &k &v), &found.
      ex (&empty (Product.introduction &k &v) &c) quodlibet.
  - intro none.
    lemma empty
      : forall (b : Product &K &V),
          ~ Tree.Binary.Contains b (Tree.Avl.convert.into.tree (convert.into.avl &m)).
    {
      intro b.
      simpl (~ _) in |- *.
      intro c.
      match &b with | introduction j w end.
      let proof found : find &j &m = Some &w
        := modus aequans (&search &j &w), &c.
      leibniz (&none &j) in &found.
      ex &found quodlibet.
    }
    ipso (modus aequans &lookup, &empty).
Qed.

End absence. (* Map.Sorted.Law.minimum.absence *)

(* Map.Sorted.Law.minimum.specification *)
Theorem specification
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (k : K) (v : V) (m : Sorted compare V),
      minimum m = Some (Product.introduction k v)
      <-> find k m = Some v
          /\ (forall (j : K) (w : V), find j m = Some w -> Closure.Reflexive lt k j).
Proof.
  intros K compare V lt C k v m.
  let proof o := Law2.order &m.
  let proof search
    := fun (j : &K) (w : &V) . tree.search.specification &C j w (convert.into.avl &m) &o.
  let proof lookup
    := Tree.Avl.Law.minimum.specification
        &C Product.first (Product.introduction &k &v) (convert.into.avl &m) &o.
  divide et impera.
  - intro e.
    modus aequans &lookup, &e |- d.
    match &d with | c least end.
    let proof found := modus aequans (&search &k &v), &c.
    lemma least'
      : forall (j : &K) (w : &V), find j &m = Some w -> Closure.Reflexive &lt &k j.
    {
      intros j w fj.
      let proof cj := modus aequans (&search &j &w), &fj.
      ipso (&least (Product.introduction &j &w) &cj).
    }
    ipso (conjoin &found, &least').
  - intro d.
    match &d with | found least end.
    let proof c := modus aequans (&search &k &v), &found.
    lemma least'
      : forall (b : Product &K &V),
          Tree.Binary.Contains b (Tree.Avl.convert.into.tree (convert.into.avl &m))
          -> Closure.Reflexive &lt &k (Product.first b).
    {
      intros b cb.
      match &b with | introduction j w end.
      let proof fj := modus aequans (&search &j &w), &cb.
      ipso (&least &j &w &fj).
    }
    ipso (modus aequans &lookup, (conjoin &c, &least')).
Qed.

End minimum. (* Map.Sorted.Law.minimum *)

Module maximum. (* Map.Sorted.Law.maximum *)

Module absence. (* Map.Sorted.Law.maximum.absence *)

(* Map.Sorted.Law.maximum.absence.specification *)
Theorem specification
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (m : Sorted compare V),
      maximum m = None <-> (forall (k : K), find k m = None).
Proof.
  intros K compare V lt C m.
  let proof o := Law2.order &m.
  let proof search
    := fun (j : &K) (w : &V) . tree.search.specification &C j w (convert.into.avl &m) &o.
  let proof lookup := Tree.Avl.Law.maximum.absence.specification (convert.into.avl &m).
  divide et impera.
  - intros e k.
    modus aequans &lookup, &e |- empty.
    match (find &k &m) with | None | Some v end |- found.
    + quod idem est.
    + let proof c := modus aequans (&search &k &v), &found.
      ex (&empty (Product.introduction &k &v) &c) quodlibet.
  - intro none.
    lemma empty
      : forall (b : Product &K &V),
          ~ Tree.Binary.Contains b (Tree.Avl.convert.into.tree (convert.into.avl &m)).
    {
      intro b.
      simpl (~ _) in |- *.
      intro c.
      match &b with | introduction j w end.
      let proof found : find &j &m = Some &w
        := modus aequans (&search &j &w), &c.
      leibniz (&none &j) in &found.
      ex &found quodlibet.
    }
    ipso (modus aequans &lookup, &empty).
Qed.

End absence. (* Map.Sorted.Law.maximum.absence *)

(* Map.Sorted.Law.maximum.specification *)
Theorem specification
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (k : K) (v : V) (m : Sorted compare V),
      maximum m = Some (Product.introduction k v)
      <-> find k m = Some v
          /\ (forall (j : K) (w : V), find j m = Some w -> Closure.Reflexive lt j k).
Proof.
  intros K compare V lt C k v m.
  let proof o := Law2.order &m.
  let proof search
    := fun (j : &K) (w : &V) . tree.search.specification &C j w (convert.into.avl &m) &o.
  let proof lookup
    := Tree.Avl.Law.maximum.specification
        &C Product.first (Product.introduction &k &v) (convert.into.avl &m) &o.
  divide et impera.
  - intro e.
    modus aequans &lookup, &e |- d.
    match &d with | c greatest end.
    let proof found := modus aequans (&search &k &v), &c.
    lemma greatest'
      : forall (j : &K) (w : &V), find j &m = Some w -> Closure.Reflexive &lt j &k.
    {
      intros j w fj.
      let proof cj := modus aequans (&search &j &w), &fj.
      ipso (&greatest (Product.introduction &j &w) &cj).
    }
    ipso (conjoin &found, &greatest').
  - intro d.
    match &d with | found greatest end.
    let proof c := modus aequans (&search &k &v), &found.
    lemma greatest'
      : forall (b : Product &K &V),
          Tree.Binary.Contains b (Tree.Avl.convert.into.tree (convert.into.avl &m))
          -> Closure.Reflexive &lt (Product.first b) &k.
    {
      intros b cb.
      match &b with | introduction j w end.
      let proof fj := modus aequans (&search &j &w), &cb.
      ipso (&greatest &j &w &fj).
    }
    ipso (modus aequans &lookup, (conjoin &c, &greatest')).
Qed.

End maximum. (* Map.Sorted.Law.maximum *)

Module floor. (* Map.Sorted.Law.floor *)

Module absence. (* Map.Sorted.Law.floor.absence *)

(* Map.Sorted.Law.floor.absence.specification *)
Theorem specification
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (k : K) (m : Sorted compare V),
      floor k m = None <-> (forall (j : K) (w : V), find j m = Some w -> lt k j).
Proof.
  intros K compare V lt C k m.
  let proof o := Law2.order &m.
  let proof search
    := fun (j : &K) (w : &V) . tree.search.specification &C j w (convert.into.avl &m) &o.
  let proof lookup
    := Tree.Avl.Law.floor.absence.specification &C Product.first &k (convert.into.avl &m) &o.
  divide et impera.
  - intros e j w fj.
    modus aequans &lookup, &e |- above.
    let proof cj := modus aequans (&search &j &w), &fj.
    ipso (&above (Product.introduction &j &w) &cj).
  - intro above.
    lemma above'
      : forall (b : Product &K &V),
          Tree.Binary.Contains b (Tree.Avl.convert.into.tree (convert.into.avl &m))
          -> &lt &k (Product.first b).
    {
      intros b cb.
      match &b with | introduction j w end.
      let proof fj := modus aequans (&search &j &w), &cb.
      ipso (&above &j &w &fj).
    }
    ipso (modus aequans &lookup, &above').
Qed.

End absence. (* Map.Sorted.Law.floor.absence *)

(* Map.Sorted.Law.floor.specification *)
Theorem specification
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (k : K) (k' : K) (v : V) (m : Sorted compare V),
      floor k m = Some (Product.introduction k' v)
      <-> find k' m = Some v
          /\ Closure.Reflexive lt k' k
          /\ (forall (j : K), lt k' j -> Closure.Reflexive lt j k -> find j m = None).
Proof.
  intros K compare V lt C k k' v m.
  let proof o := Law2.order &m.
  let proof search
    := fun (j : &K) (w : &V) . tree.search.specification &C j w (convert.into.avl &m) &o.
  let proof lookup
    := Tree.Avl.Law.floor.specification
        &C Product.first &k (Product.introduction &k' &v) (convert.into.avl &m) &o.
  divide et impera.
  - intro e.
    modus aequans &lookup, &e |- d.
    match &d with | c rest end.
    match &rest with | below between end.
    let proof found := modus aequans (&search &k' &v), &c.
    lemma absent
      : forall (j : &K), &lt &k' j -> Closure.Reflexive &lt j &k -> find j &m = None.
    {
      intros j g r.
      match (find &j &m) with | None | Some w end |- fj.
      - quod idem est.
      - let proof cj := modus aequans (&search &j &w), &fj.
        ex (&between (Product.introduction &j &w) &cj &g &r) quodlibet.
    }
    ipso (conjoin &found, (conjoin &below, &absent)).
  - intro d.
    match &d with | found rest end.
    match &rest with | below absent end.
    let proof c := modus aequans (&search &k' &v), &found.
    lemma between
      : forall (b : Product &K &V),
          Tree.Binary.Contains b (Tree.Avl.convert.into.tree (convert.into.avl &m))
          -> &lt &k' (Product.first b) -> ~ Closure.Reflexive &lt (Product.first b) &k.
    {
      intros b cb g.
      match &b with | introduction j w end.
      simpl (~ _) in |- *.
      intro r.
      let proof fj : find &j &m = Some &w
        := modus aequans (&search &j &w), &cb.
      leibniz (&absent &j &g &r) in &fj.
      ex &fj quodlibet.
    }
    ipso (modus aequans &lookup, (conjoin &c, (conjoin &below, &between))).
Qed.

End floor. (* Map.Sorted.Law.floor *)

Module ceiling. (* Map.Sorted.Law.ceiling *)

Module absence. (* Map.Sorted.Law.ceiling.absence *)

(* Map.Sorted.Law.ceiling.absence.specification *)
Theorem specification
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (k : K) (m : Sorted compare V),
      ceiling k m = None <-> (forall (j : K) (w : V), find j m = Some w -> lt j k).
Proof.
  intros K compare V lt C k m.
  let proof o := Law2.order &m.
  let proof search
    := fun (j : &K) (w : &V) . tree.search.specification &C j w (convert.into.avl &m) &o.
  let proof lookup
    := Tree.Avl.Law.ceiling.absence.specification &C Product.first &k (convert.into.avl &m) &o.
  divide et impera.
  - intros e j w fj.
    modus aequans &lookup, &e |- below.
    let proof cj := modus aequans (&search &j &w), &fj.
    ipso (&below (Product.introduction &j &w) &cj).
  - intro below.
    lemma below'
      : forall (b : Product &K &V),
          Tree.Binary.Contains b (Tree.Avl.convert.into.tree (convert.into.avl &m))
          -> &lt (Product.first b) &k.
    {
      intros b cb.
      match &b with | introduction j w end.
      let proof fj := modus aequans (&search &j &w), &cb.
      ipso (&below &j &w &fj).
    }
    ipso (modus aequans &lookup, &below').
Qed.

End absence. (* Map.Sorted.Law.ceiling.absence *)

(* Map.Sorted.Law.ceiling.specification *)
Theorem specification
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (k : K) (k' : K) (v : V) (m : Sorted compare V),
      ceiling k m = Some (Product.introduction k' v)
      <-> find k' m = Some v
          /\ Closure.Reflexive lt k k'
          /\ (forall (j : K), lt j k' -> Closure.Reflexive lt k j -> find j m = None).
Proof.
  intros K compare V lt C k k' v m.
  let proof o := Law2.order &m.
  let proof search
    := fun (j : &K) (w : &V) . tree.search.specification &C j w (convert.into.avl &m) &o.
  let proof lookup
    := Tree.Avl.Law.ceiling.specification
        &C Product.first &k (Product.introduction &k' &v) (convert.into.avl &m) &o.
  divide et impera.
  - intro e.
    modus aequans &lookup, &e |- d.
    match &d with | c rest end.
    match &rest with | above between end.
    let proof found := modus aequans (&search &k' &v), &c.
    lemma absent
      : forall (j : &K), &lt j &k' -> Closure.Reflexive &lt &k j -> find j &m = None.
    {
      intros j g r.
      match (find &j &m) with | None | Some w end |- fj.
      - quod idem est.
      - let proof cj := modus aequans (&search &j &w), &fj.
        ex (&between (Product.introduction &j &w) &cj &g &r) quodlibet.
    }
    ipso (conjoin &found, (conjoin &above, &absent)).
  - intro d.
    match &d with | found rest end.
    match &rest with | above absent end.
    let proof c := modus aequans (&search &k' &v), &found.
    lemma between
      : forall (b : Product &K &V),
          Tree.Binary.Contains b (Tree.Avl.convert.into.tree (convert.into.avl &m))
          -> &lt (Product.first b) &k' -> ~ Closure.Reflexive &lt &k (Product.first b).
    {
      intros b cb g.
      match &b with | introduction j w end.
      simpl (~ _) in |- *.
      intro r.
      let proof fj : find &j &m = Some &w
        := modus aequans (&search &j &w), &cb.
      leibniz (&absent &j &g &r) in &fj.
      ex &fj quodlibet.
    }
    ipso (modus aequans &lookup, (conjoin &c, (conjoin &above, &between))).
Qed.

End ceiling. (* Map.Sorted.Law.ceiling *)

Module union. (* Map.Sorted.Law.union *)

(* The fold inserts at each key of [m2] the value merged from both maps, so
 * the keys of [m2] are found with that value, every other key as in [m1].
 *)
(* Map.Sorted.Law.union.retrieval *)
Theorem retrieval
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (f : V -> V -> V) (k : K) (m1 : Sorted compare V)
      (m2 : Sorted compare V),
      find k (union f m1 m2) = Option.adjoin f (find k m1) (find k m2).
Proof.
  intros K compare V lt C f k m1 m2.
  lemma unvisited
    : forall (g : &K -> &V -> &V) (i : &K) (l : List (Product &K &V)) (acc : Sorted &compare &V),
        (forall (w : &V), ~ (l contains_member (Product.introduction i w))%list)
        -> find i
            (List.fold.left
              (fun (a : Sorted &compare &V) (p : Product &K &V) .
                insert (Product.first p) (g (Product.first p) (Product.second p)) a)
              acc l)
          = find i acc.
  {
    intros g i l.
    match &l with | | q l' by IH end per List.induction.
    - intros acc h.
      quod idem est.
    - intros acc h.
      match &q with | introduction j w end.
      lemma ne : ~ (&i = &j).
      {
        simpl (~ _) in |- *.
        intro e.
        lemma c
          : ((Product.introduction &j &w :: &l') contains_member (Product.introduction &i &w))%list.
        {
          simpl in |- *.
          leibniz &e in |- *.
          ipso (disjoin (Identity.reflexivity (Product.introduction &j &w)), _).
        }
        ex (&h &w &c) quodlibet.
      }
      lemma h' : forall (u : &V), ~ (&l' contains_member (Product.introduction &i u))%list.
      {
        intro u.
        simpl (~ _) in |- *.
        intro c.
        lemma c'
          : ((Product.introduction &j &w :: &l') contains_member (Product.introduction &i u))%list.
        {
          simpl in |- *.
          ipso (disjoin _, &c).
        }
        ex (&h u &c') quodlibet.
      }
      let proof facto
        := Identity.transitivity
            (&IH (insert &j (&g &j &w) acc) &h')
            (insertion.independence &i &j (&g &j &w) acc &ne).
      ipso facto.
  }
  lemma visited
    : forall (g : &K -> &V -> &V) (i : &K) (w : &V) (l : List (Product &K &V))
        (acc : Sorted &compare &V),
        List.Sorted
          (fun (p : Product &K &V) (q : Product &K &V) .
            Ordered.less_than &compare (Product.first p) (Product.first q))
          l
        -> (l contains_member (Product.introduction i w))%list
        -> find i
            (List.fold.left
              (fun (a : Sorted &compare &V) (p : Product &K &V) .
                insert (Product.first p) (g (Product.first p) (Product.second p)) a)
              acc l)
          = Some (g i w).
  {
    intros g i w l.
    match &l with | | q l' by IH end per List.induction.
    - intros acc s c.
      ex &c quodlibet.
    - intros acc s c.
      match &q with | introduction j u end.
      simpl in &s.
      match &s with | below s' end.
      simpl in &c.
      match &c with | e | c' end.
      + let proof ij := congru Product.first, &e.
        let proof wu := congru Product.second, &e.
        simpl in &ij, &wu.
        leibniz &ij, &wu in |- *.
        lemma none : forall (z : &V), ~ (&l' contains_member (Product.introduction &j z))%list.
        {
          intro z.
          simpl (~ _) in |- *.
          intro cz.
          let proof b : Ordered.less_than &compare &j &j = true
            := List.Law.quantification.all.forward.specification &below (Product.introduction &j z) &cz.
          let proof r := modus aequans (Ordered.Law.order.strict.reflection &j &j), &b.
          ex (Ordered.Law.order.strict.irreflexivity &j &r) quodlibet.
        }
        let proof facto
          := Identity.transitivity
              (&unvisited &g &j &l' (insert &j (&g &j &u) acc) &none)
              (insertion.retrieval &j (&g &j &u) acc).
        ipso facto.
      + ipso (&IH (insert &j (&g &j &u) acc) &s' &c').
  }
  let g : &K -> &V -> &V
    := fun (j : &K) (v2 : &V) .
        match find j &m1 with
        | None    => v2
        | Some v1 => &f v1 v2
        end.
  match (find &k &m2) with | None | Some w end |- found.
  - lemma h
      : forall (w : &V), ~ (convert.into.list &m2 contains_member (Product.introduction &k w))%list.
    {
      intro w.
      simpl (~ _) in |- *.
      intro c.
      modus aequans (conversion.retrieval &k w &m2), &c |- e.
      leibniz &found in &e.
      ex &e quodlibet.
    }
    lemma kept : find &k (union &f &m1 &m2) = find &k &m1.
    {
      ipso (&unvisited &g &k (convert.into.list &m2) &m1 &h).
    }
    leibniz &kept in |- *.
    match (find &k &m1) with | None | Some v1 end; quod idem est.
  - modus aequans (conversion.retrieval &k &w &m2), &found |- c.
    lemma merged
      : find &k (union &f &m1 &m2)
        = Some
            (match find &k &m1 with
             | None    => &w
             | Some v1 => &f v1 &w
             end).
    {
      ipso (&visited &g &k &w (convert.into.list &m2) &m1 (conversion.order &m2) &c).
    }
    leibniz &merged in |- *.
    match (find &k &m1) with | None | Some v1 end; quod idem est.
Qed.

End union. (* Map.Sorted.Law.union *)

Module restriction. (* Map.Sorted.Law.restriction *)

(* Map.Sorted.Law.restriction.retrieval *)
Theorem retrieval
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (i : Interval compare) (k : K) (v : V) (m : Sorted compare V),
      find k (restrict i m) = Some v <-> find k m = Some v /\ Interval.Contains k i.
Proof.
  intros K compare V lt C i k v m.
  match &m with | introduction t p end.
  let proof o := Law2.order (Map.Sorted.introduction &t &p).
  let proof o' := Law2.order (restrict &i (Map.Sorted.introduction &t &p)).
  let proof after := tree.search.specification &C &k &v (tree.restrict &compare &i &t) &o'.
  let proof before := tree.search.specification &C &k &v &t &o.
  let proof members := tree.restriction.membership &C &i &t (Product.introduction &k &v) &o.
  divide et impera.
  - intro f.
    modus aequans &after, &f |- c.
    modus aequans &members, &c |- d.
    match &d with | ct inside end.
    ipso (conjoin (modus aequans &before, &ct), &inside).
  - intro d.
    match &d with | f inside end.
    let proof ct := modus aequans &before, &f.
    let proof c := modus aequans &members, (conjoin &ct, &inside).
    ipso (modus aequans &after, &c).
Qed.

End restriction. (* Map.Sorted.Law.restriction *)

Module equality. (* Map.Sorted.Law.equality *)

(* Map.Sorted.Law.equality.reflection *)
Theorem reflection
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {C : Comparable (Product K V)}
      (m1 : Sorted compare V) (m2 : Sorted compare V),
      equal_to Comparable.equal_to m1 m2 = true <-> m1 = m2.
Proof.
  intros K compare V C m1 m2.
  simpl equal_to in |- *.
  let proof r := Tree.Avl.Law.equality.reflection (convert.into.avl &m1) (convert.into.avl &m2).
  divide et impera.
  - intro e.
    ipso (conversion.injectivity &m1 &m2 (modus aequans &r, &e)).
  - intro e.
    ipso (modus aequans &r, (congru convert.into.avl, &e)).
Qed.

End equality. (* Map.Sorted.Law.equality *)

Module equivalence. (* Map.Sorted.Law.equivalence *)

(* Map.Sorted.Law.equivalence.reflexivity *)
Theorem reflexivity
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} (m : Sorted compare V),
      Equivalent m m.
Proof.
  intros K compare V m.
  simpl Equivalent in |- *.
  intro k.
  quod idem est.
Qed.

(* Map.Sorted.Law.equivalence.symmetry *)
Theorem symmetry
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type}
      (m1 : Sorted compare V) (m2 : Sorted compare V),
      Equivalent m1 m2 -> Equivalent m2 m1.
Proof.
  intros K compare V m1 m2 h.
  simpl Equivalent in &h |- *.
  intro k.
  ipso (&h &k).
Qed.

(* Map.Sorted.Law.equivalence.transitivity *)
Theorem transitivity
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type}
      (m1 : Sorted compare V) (m2 : Sorted compare V) (m3 : Sorted compare V),
      Equivalent m1 m2 -> Equivalent m2 m3 -> Equivalent m1 m3.
Proof.
  intros K compare V m1 m2 m3 h12 h23.
  simpl Equivalent in &h12, &h23 |- *.
  intro k.
  ipso (Identity.transitivity (&h12 &k) (&h23 &k)).
Qed.

(* Two maps of one mapping list the same pairs: each list holds exactly the
 * pairs [find] finds, in increasing order of their keys, and two sorted
 * lists of the same members are equal by [List.Law.sortedness.uniqueness].
 *)
(* Map.Sorted.Law.equivalence.reflection *)
Theorem reflection
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Ordered compare lt} {D : Comparable V} (m1 : Sorted compare V) (m2 : Sorted compare V),
      test.equivalent m1 m2 = true <-> Equivalent m1 m2.
Proof.
  intros K compare V lt C D m1 m2.
  simpl test.equivalent in |- *.
  let proof r := List.Law.equality.reflection (convert.into.list &m1) (convert.into.list &m2).
  lemma lists : convert.into.list &m1 = convert.into.list &m2 <-> Equivalent &m1 &m2.
  {
    simpl Equivalent in |- *.
    divide et impera.
    - intros e k.
      match (find &k &m1) with | | v end |- f1.
      + match (find &k &m2) with | | w end |- f2.
        * quod idem est.
        * modus aequans (conversion.retrieval &k &w &m2), &f2 |- c2.
          leibniz <- &e in &c2.
          modus aequans (conversion.retrieval &k &w &m1), &c2 |- g.
          ex (trans (symm &f1), &g) quodlibet.
      + modus aequans (conversion.retrieval &k &v &m1), &f1 |- c1.
        leibniz &e in &c1.
        modus aequans (conversion.retrieval &k &v &m2), &c1 |- g.
        ipso &g.
    - intro h.
      lemma same
        : forall (p : Product &K &V),
            (convert.into.list &m1 contains_member p)%list
            <-> (convert.into.list &m2 contains_member p)%list.
      {
        intro p.
        match &p with | introduction k v end.
        let proof r1 := conversion.retrieval &k &v &m1.
        let proof r2 := conversion.retrieval &k &v &m2.
        divide et impera.
        - intro c.
          let proof f := modus aequans &r1, &c.
          leibniz (&h &k) in &f.
          ipso (modus aequans &r2, &f).
        - intro c.
          let proof f := modus aequans &r2, &c.
          leibniz <- (&h &k) in &f.
          ipso (modus aequans &r1, &f).
      }
      lemma irreflexive
        : forall (p : Product &K &V),
            Ordered.less_than &compare (Product.first p) (Product.first p) = false.
      {
        intro p.
        lemma le : Closure.Reflexive &lt (Product.first p) (Product.first p).
        {
          simpl Closure.Reflexive in |- *.
          ipso (disjoin (Identity.reflexivity (Product.first p)), _).
        }
        ipso (modus aequans (Ordered.Law.order.strict.refutation (Product.first p) (Product.first p)), &le).
      }
      lemma transitive
        : forall (p : Product &K &V) (q : Product &K &V) (s : Product &K &V),
            Ordered.less_than &compare (Product.first p) (Product.first q) = true ->
            Ordered.less_than &compare (Product.first q) (Product.first s) = true ->
            Ordered.less_than &compare (Product.first p) (Product.first s) = true.
      {
        intros p q s pq qs.
        let proof pq'
          := modus aequans (Ordered.Law.order.strict.reflection (Product.first p) (Product.first q)), &pq.
        let proof qs'
          := modus aequans (Ordered.Law.order.strict.reflection (Product.first q) (Product.first s)), &qs.
        ipso
          (modus aequans (Ordered.Law.order.strict.reflection (Product.first p) (Product.first s)),
            (Ordered.transitivity (Product.first p) (Product.first q) (Product.first s) &pq' &qs')).
      }
      ipso
        (List.Law.sortedness.uniqueness
          (fun (p : Product &K &V) (q : Product &K &V) .
            Ordered.less_than &compare (Product.first p) (Product.first q))
          &irreflexive &transitive
          (convert.into.list &m1) (convert.into.list &m2)
          (conversion.order &m1) (conversion.order &m2)
          &same).
  }
  ipso (Biconditional.Law.transitivity &r &lists).
Qed.

End equivalence. (* Map.Sorted.Law.equivalence *)


Module iteration. (* Map.Sorted.Law.iteration *)

(* Map.Sorted.Law.iteration.specification *)
Theorem specification
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} (m : Sorted compare V),
      List.convert.from.iterator (Iterable.seed m) = convert.into.list m.
Proof.
  intros K compare V m.
  ipso (List.Law.conversion.iterator.identity (convert.into.list &m)).
Qed.

End iteration. (* Map.Sorted.Law.iteration *)

End Law2. (* Map.Sorted.Law *)
Import Law2.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Map.Sorted.Law2.equality.reflection) :: known ().

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Map.Sorted.Law2.equivalence.reflection) :: known ().

Module Law := Law1 <+ Law2. (* Map.Sorted.Law *)

(* A map tells its values apart when its pairs do. *)
Instance Sorted_comparable
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {C : Comparable (Product K V)},
      Comparable (Sorted compare V) :=
  fun (K : Type) (compare : K -> K -> Comparison) (V : Type) (C : Comparable (Product K V)) .
    ({| Comparable.equal_to := equal_to Comparable.equal_to
      ; Comparable.reflection := Map.Sorted.Law.equality.reflection |}).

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
                          (zero : A) (k : K) (m : Sorted compare A) .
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
                          (zero : A) (m1 : Sorted compare A) (m2 : Sorted compare A) .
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
                   (g : A -> B) (m : Sorted compare A) .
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
  ipso
    (Tree.Avl.Law.mapping.extensionality
      (fun (q : Product &K &V) . Product.first (revalue &g q)) Product.first &t &same).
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
  match &t with | Leaf | Node (l by IHl) b (r by IHr) h end per Tree.Avl.induction.
  - quod idem est.
  - match &b with | introduction bk bv end.
    simpl in |- *.
    match (&compare &k &bk) with | | | end |- c.
    + ipso &IHl.
    + let proof e := modus aequans (Ordered.Law.comparison.equality.specification &k &bk), &c.
      leibniz &e in |- *.
      quod idem est.
    + ipso &IHr.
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
                     (times : A -> A -> A) (f : K -> A) (m : Sorted compare A) .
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
                   (plus : A -> A -> A) (zero : A) (m : Sorted compare A) .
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
      (m : Sorted compare V) (init : Sorted compare' A) .
  Map.Sorted.fold
    (fun (acc : Sorted compare' A) (k : K) (v : V) .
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
      (m1 : Sorted compare A) (m2 : Sorted compare A) .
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
      {C' : Ordered compare' lt'} (h : K -> K') (m : Sorted compare A) .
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
      (m1 : Sorted compare1 A) (m2 : Sorted compare2 A) .
  Map.Sorted.fold
    (fun (acc : Sorted compare' A) (k1 : K1) (a : A) .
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
      (m : Sorted compare A) .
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
      (m1 : Sorted compare A) (m2 : Sorted compare A) .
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
      {A : Type} (zero : A) (k : K) (a : A) (u : K) (m : Sorted compare A),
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
      (u : K) (m : Sorted compare A),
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
      match (Ordered.equal_to &compare &k &u) with | | end |- d.
      - let proof e := modus aequans (Ordered.Law.comparison.equality.reflection &k &u), &d.
        leibniz &e in &cp.
        let proof found := modus aequans (Map.Sorted.Law.conversion.retrieval &u &v &m), &cp.
        leibniz &f in &found.
        ex &found quodlibet.
      - quod idem est.
    }
    ipso
      (Identity.symmetry
        (List.Law.summation.rejection
          (fun (p : Product &K &A) . Ordered.equal_to &compare (Product.first p) &u) Product.second
          (Map.Sorted.convert.into.list &m) &none)).
  - let proof cp := modus aequans (Map.Sorted.Law.conversion.retrieval &u &v &m), &f.
    ipso
      (Identity.symmetry
        (List.Law.summation.selection Product.first &u
          (fun (p : Product &K &A) . Ordered.equal_to &compare (Product.first p) &u) Product.second
          (Map.Sorted.convert.into.list &m) (Product.introduction &u &v) &ht &s &cp
          (Identity.reflexivity &u))).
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
      {A : Type} (j : K) (k : K) (a : A) (m : Sorted compare A),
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
      {A : Type} (times : A -> A -> A) (f : K -> A) (k : K) (m : Sorted compare A),
      Map.Sorted.test.member k (scale times f m) = Map.Sorted.test.member k m.
Proof.
  intros K compare lt C A times f k m.
  match &m with | introduction t p end.
  simpl Map.Sorted.test.member, Map.Sorted.find, scale, Map.Sorted.convert.into.avl in |- *.
  leibniz
    (tree.revaluation.search (fun (k0 : &K) (a : &A) . &times (&f k0) a) &k &t)
    in |- *.
  match (Map.Sorted.tree.find &compare &k &t) with | | a end.
  - quod idem est.
  - quod idem est.
Qed.

(* Map.Sorted.Annotated.Law.membership.accumulation *)
Theorem accumulation
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {A : Type}
      {K' : Type} {compare' : K' -> K' -> Comparison} {lt' : K' -> K' -> Prop}
      {C' : Ordered compare' lt'} (plus : A -> A -> A) (zero : A) (h : K -> K') (g : K -> V -> A)
      (m : Sorted compare V) (init : Sorted compare' A) (u : K'),
      Map.Sorted.test.member u init = true
      \/ (forsome (p : Product K V),
            (Map.Sorted.convert.into.list m contains_member p)%list /\ h (Product.first p) = u) ->
      Map.Sorted.test.member u (accumulate plus zero h g m init) = true.
Proof.
  intros K compare V A K' compare' lt' C' plus zero h g m init u hu.
  lemma kept
    : forall (l : List (Product &K &V)) (acc : Sorted &compare' &A),
        Map.Sorted.test.member &u acc = true ->
        Map.Sorted.test.member &u
          (List.fold.left
            (fun (acc0 : Sorted &compare' &A) (p : Product &K &V) .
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
      ipso
        (&IH
          (Map.Sorted.insert (&h (Product.first &p))
            (&plus (annotation &zero (&h (Product.first &p)) acc)
              (&g (Product.first &p) (Product.second &p)))
            acc)
          (membership.insertion &u (&h (Product.first &p))
            (&plus (annotation &zero (&h (Product.first &p)) acc)
              (&g (Product.first &p) (Product.second &p)))
            acc (disjoin _, &c))).
  }
  lemma added
    : forall (l : List (Product &K &V)) (acc : Sorted &compare' &A),
        (forsome (p : Product &K &V), (l contains_member p)%list /\ &h (Product.first p) = &u) ->
        Map.Sorted.test.member &u
          (List.fold.left
            (fun (acc0 : Sorted &compare' &A) (p : Product &K &V) .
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
        ipso
          (&kept &l'
            (Map.Sorted.insert (&h (Product.first &q))
              (&plus (annotation &zero (&h (Product.first &q)) acc)
                (&g (Product.first &q) (Product.second &q)))
              acc)
            (membership.insertion &u (&h (Product.first &q))
              (&plus (annotation &zero (&h (Product.first &q)) acc)
                (&g (Product.first &q) (Product.second &q)))
              acc (disjoin (Identity.symmetry &e), _))).
      + lemma w'
          : forsome (p0 : Product &K &V), (&l' contains_member p0)%list /\ &h (Product.first p0) = &u.
        {
          exists &p.
          ipso (conjoin &pl, &e).
        }
        ipso
          (&IH
            (Map.Sorted.insert (&h (Product.first &q))
              (&plus (annotation &zero (&h (Product.first &q)) acc)
                (&g (Product.first &q) (Product.second &q)))
              acc)
            &w').
  }
  match &hu with | c | w end.
  - ipso (&kept (Map.Sorted.convert.into.list &m) &init &c).
  - ipso (&added (Map.Sorted.convert.into.list &m) &init &w).
Qed.

(* Map.Sorted.Annotated.Law.membership.addition *)
Theorem addition
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      {A : Type} (plus : A -> A -> A) (zero : A) (m1 : Sorted compare A) (m2 : Sorted compare A)
      (k : K),
      Map.Sorted.test.member k m1 = true \/ Map.Sorted.test.member k m2 = true ->
      Map.Sorted.test.member k (add plus zero m1 m2) = true.
Proof.
  intros K compare lt C A plus zero m1 m2 k h.
  match &h with | c1 | c2 end.
  - ipso
      (membership.accumulation &plus &zero (fun (j : &K) . j) (fun (_ : &K) (a : &A) . a)
        &m2 &m1 &k (disjoin &c1, _)).
  - simpl Map.Sorted.test.member in &c2.
    match (Map.Sorted.find &k &m2) with | | v end |- f.
    + ex &c2 quodlibet.
    + let proof cp := modus aequans (Map.Sorted.Law.conversion.retrieval &k &v &m2), &f.
      lemma w
        : forsome (p : Product &K &A),
            (Map.Sorted.convert.into.list &m2 contains_member p)%list
            /\ (fun (j : &K) . j) (Product.first p) = &k.
      {
        exists (Product.introduction &k &v).
        ipso (conjoin &cp, (Identity.reflexivity &k)).
      }
      ipso
        (membership.accumulation &plus &zero (fun (j : &K) . j) (fun (_ : &K) (a : &A) . a)
          &m2 &m1 &k (disjoin _, &w)).
Qed.

End membership. (* Map.Sorted.Annotated.Law.membership *)

Module scaling. (* Map.Sorted.Annotated.Law.scaling *)

(* Map.Sorted.Annotated.Law.scaling.specification *)
Theorem specification
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      {A : Type} {plus : A -> A -> A} {zero : A} {times : A -> A -> A} {one : A}
      {S : Semi.Ring plus zero times one} (f : K -> A) (k : K) (m : Sorted compare A),
      annotation zero k (scale times f m) = times (f k) (annotation zero k m).
Proof.
  intros K compare lt C A plus zero times one S f k m.
  match &m with | introduction t p end.
  simpl annotation, scale, Map.Sorted.find, Map.Sorted.convert.into.avl in |- *.
  leibniz
    (tree.revaluation.search (fun (k0 : &K) (a : &A) . &times (&f k0) a) &k &t)
    in |- *.
  match (Map.Sorted.tree.find &compare &k &t) with | | a end.
  - simpl in |- *.
    match (Semi.Ring.annihilation (&f &k)) with | _ r end.
    ipso &r.
  - quod idem est.
Qed.

(* Map.Sorted.Annotated.Law.scaling.congruence *)
Theorem congruence
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      {A : Type} {plus : A -> A -> A} {zero : A} {times : A -> A -> A} {one : A}
      {S : Semi.Ring plus zero times one} (f : K -> A) (m1 : Sorted compare A)
      (m2 : Sorted compare A),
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
      {S : Semi.Ring plus zero times one} (f : K -> A) (g : K -> A) (m : Sorted compare A),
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
      (m : Sorted compare A),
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
      (h : K -> K') (g : K -> V -> A) (m : Sorted compare V) (init : Sorted compare' A) (u : K'),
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
    : forall (acc : Sorted &compare' &A) (k : &K) (v : &V),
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
    : forall (l : List (Product &K &V)) (acc : Sorted &compare' &A),
        annotation &zero &u
          (List.fold.left
            (fun (acc0 : Sorted &compare' &A) (p : Product &K &V) .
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
  ipso
    (modus aequans (Ordered.Law.order.strict.reflection (Product.first &p) (Product.first &q)),
      (&r &q &c)).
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
        ipso (&IH1 (Product.introduction &k2 &v2 :: &l2')%list &z &s1' &s2 &h1' &h2' &h3').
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
      {C : Ordered compare lt} {V : Type} (zeroV : V) (m : Sorted compare V) (k : K) (v : V),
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
      {C : Ordered compare lt} {V : Type} (zeroV : V) (m : Sorted compare V) (k : K),
      (forall (w : V),
        ~ (Map.Sorted.convert.into.list m contains_member Product.introduction k w)%list) ->
      annotation zeroV k m = zeroV.
Proof.
  intros K compare lt C V zeroV m k n.
  simpl annotation in |- *.
  match (Map.Sorted.find &k &m) with | | w end |- f.
  - quod idem est.
  - ex (&n &w (modus aequans (Map.Sorted.Law.conversion.retrieval &k &w &m), &f)) quodlibet.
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
      {M : Monoid plus zero} (f : Product K V -> A) (m1 : Sorted compare V)
      (m2 : Sorted compare V),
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
  ipso
    (accumulation.merging &zeroV &f (Map.Sorted.convert.into.list &m1)
      (Map.Sorted.convert.into.list &m2) &z (Map.Sorted.Law.conversion.order &m1)
      (Map.Sorted.Law.conversion.order &m2) &h1 &h2 &h3).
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
      (m1 : Sorted compare V) (m2 : Sorted compare V) (init : Sorted compare' A),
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
      match (Ordered.equal_to &compare' (&h k) &u) with | | end.
      - quod idem est.
      - quod idem est.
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
      (m1 : Sorted compare A) (m2 : Sorted compare A) (u : K),
      annotation zero u (add plus zero m1 m2) = plus (annotation zero u m1) (annotation zero u m2).
Proof.
  intros K compare lt C A plus zero M m1 m2 u.
  leibniz (annotation.expansion (plus := &plus) &u &m2) in |- *.
  ipso
    (accumulation.specification (plus := &plus)
      (fun (k : &K) . k) (fun (_ : &K) (a : &A) . a) &m2 &m1 &u).
Qed.

(* Map.Sorted.Annotated.Law.addition.congruence *)
Theorem congruence
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      {A : Type} {plus : A -> A -> A} {zero : A} {M : Monoid plus zero}
      (m1 : Sorted compare A) (m1' : Sorted compare A) (m2 : Sorted compare A)
      (m2' : Sorted compare A),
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

End addition. (* Map.Sorted.Annotated.Law.addition *)

Module sum. (* Map.Sorted.Annotated.Law.sum *)

(* Map.Sorted.Annotated.Law.sum.expansion *)
Theorem expansion
  : forall {K : Type} {compare : K -> K -> Comparison} {A : Type} {plus : A -> A -> A} {zero : A}
      {M : Monoid plus zero} (m : Sorted compare A),
      sum plus zero m = List.summation plus zero Product.second (Map.Sorted.convert.into.list m).
Proof.
  intros K compare A plus zero M m.
  match (Monoid.identity (List.summation &plus &zero Product.second (Map.Sorted.convert.into.list &m)))
    with | z _ end.
  ipso
    (Identity.transitivity
      (List.Law.summation.folding Product.second (Map.Sorted.convert.into.list &m) &zero) &z).
Qed.

(* The sum over any sorted list of keys that holds every key of [m]: a key
 * that [m] does not hold adds [zero].
 *)
(* Map.Sorted.Annotated.Law.sum.representation *)
Theorem representation
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      {A : Type} {plus : A -> A -> A} {zero : A} {M : Monoid plus zero}
      (m : Sorted compare A) (L : List K),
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
  ipso
    (Identity.transitivity
      (sum.expansion &m)
      (Identity.transitivity
        (accumulation.merging &zero Product.second (Map.Sorted.convert.into.list &m)
          (List.map (fun (j : &K) . Product.introduction j (annotation &zero j &m)) &L)
          (fun (k : &K) . Identity.reflexivity &zero) (Map.Sorted.Law.conversion.order &m)
          (accumulation.pairing (fun (j : &K) . annotation &zero j &m) &L &sL) &h1 &h2 &h3)
        (List.Law.summation.mapping &plus &zero Product.second
          (fun (j : &K) . Product.introduction j (annotation &zero j &m)) &L))).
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
      {M : Monoid plus zero} (m : Sorted compare A),
      sum plus zero m = List.summation plus zero (fun (a : A) . a) (Map.Sorted.values m).
Proof.
  intros K compare A plus zero M m.
  ipso
    (Identity.transitivity
      (sum.expansion &m)
      (Identity.symmetry
        (List.Law.summation.mapping &plus &zero (fun (a : &A) . a) Product.second
          (Map.Sorted.convert.into.list &m)))).
Qed.

(* Map.Sorted.Annotated.Law.sum.scaling *)
Theorem scaling
  : forall {K : Type} {compare : K -> K -> Comparison} {A : Type} {plus : A -> A -> A} {zero : A}
      {M : Monoid plus zero} (times : A -> A -> A) (f : K -> A) (m : Sorted compare A),
      sum plus zero (scale times f m)
      = List.summation plus zero (fun (p : Product K A) . times (f (Product.first p)) (Product.second p))
          (Map.Sorted.convert.into.list m).
Proof.
  intros K compare A plus zero M times f m.
  leibniz (sum.expansion (scale &times &f &m)) in |- *.
  leibniz (scaling.conversion &times &f &m) in |- *.
  ipso
    (List.Law.summation.mapping &plus &zero Product.second
      (tree.revalue (fun (k : &K) (a : &A) . &times (&f k) a)) (Map.Sorted.convert.into.list &m)).
Qed.

(* The two lists of pairs differ only by pairs that hold [zero]. *)
(* Map.Sorted.Annotated.Law.sum.congruence *)
Theorem congruence
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      {A : Type} {plus : A -> A -> A} {zero : A} {M : Monoid plus zero}
      (m1 : Sorted compare A) (m2 : Sorted compare A),
      Coincident zero m1 m2 -> sum plus zero m1 = sum plus zero m2.
Proof.
  intros K compare lt C A plus zero M m1 m2 h.
  leibniz (sum.expansion &m1), (sum.expansion &m2) in |- *.
  ipso
    (accumulation.coincidence &zero Product.second &m1 &m2
      (fun (k : &K) . Identity.reflexivity &zero) &h).
Qed.

(* Map.Sorted.Annotated.Law.sum.additivity *)
Theorem additivity
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      {A : Type} {plus : A -> A -> A} {zero : A} {M : Monoid.Abelian plus zero}
      (m1 : Sorted compare A) (m2 : Sorted compare A),
      sum plus zero (add plus zero m1 m2) = plus (sum plus zero m1) (sum plus zero m2).
Proof.
  intros K compare lt C A plus zero M m1 m2.
  let proof sL := Map.Sorted.Law.keys.order (add &plus &zero &m1 &m2).
  lemma in1
    : forall (k : &K), Map.Sorted.test.member k &m1 = true ->
        (Map.Sorted.keys (add &plus &zero &m1 &m2) contains_member k)%list.
  {
    intros k c.
    ipso
      (modus aequans (Map.Sorted.Law.keys.membership k (add &plus &zero &m1 &m2)),
        (membership.addition &plus &zero &m1 &m2 k (disjoin &c, _))).
  }
  lemma in2
    : forall (k : &K), Map.Sorted.test.member k &m2 = true ->
        (Map.Sorted.keys (add &plus &zero &m1 &m2) contains_member k)%list.
  {
    intros k c.
    ipso
      (modus aequans (Map.Sorted.Law.keys.membership k (add &plus &zero &m1 &m2)),
        (membership.addition &plus &zero &m1 &m2 k (disjoin _, &c))).
  }
  lemma in3
    : forall (k : &K), Map.Sorted.test.member k (add &plus &zero &m1 &m2) = true ->
        (Map.Sorted.keys (add &plus &zero &m1 &m2) contains_member k)%list.
  {
    intros k c.
    ipso (modus aequans (Map.Sorted.Law.keys.membership k (add &plus &zero &m1 &m2)), &c).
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
  ipso
    (Identity.transitivity
      (sum.representation (add &plus &zero &m1 &m2) (Map.Sorted.keys (add &plus &zero &m1 &m2))
        &sL &in3)
      (Identity.transitivity
        (List.Law.summation.extensionality &plus &zero
          (fun (k : &K) . annotation &zero k (add &plus &zero &m1 &m2))
          (fun (k : &K) . &plus (annotation &zero k &m1) (annotation &zero k &m2))
          (Map.Sorted.keys (add &plus &zero &m1 &m2)) &pointwise)
        (List.Law.summation.additivity (fun (k : &K) . annotation &zero k &m1)
          (fun (k : &K) . annotation &zero k &m2) (Map.Sorted.keys (add &plus &zero &m1 &m2))))).
Qed.

(* Map.Sorted.Annotated.Law.sum.homogeneity *)
Theorem homogeneity
  : forall {K : Type} {compare : K -> K -> Comparison} {A : Type} {plus : A -> A -> A} {zero : A}
      {times : A -> A -> A} {one : A} {S : Semi.Ring plus zero times one} (a : A)
      (m : Sorted compare A),
      sum plus zero (scale times (fun (_ : K) . a) m) = times a (sum plus zero m).
Proof.
  intros K compare A plus zero times one S a m.
  leibniz (sum.expansion (plus := &plus) &m) in |- *.
  ipso
    (Identity.transitivity
      (sum.scaling (plus := &plus) &times (fun (_ : &K) . &a) &m)
      (List.Law.summation.homogeneity.left &a Product.second (Map.Sorted.convert.into.list &m))).
Qed.

(* Map.Sorted.Annotated.Law.sum.splitting *)
Theorem splitting
  : forall {K : Type} {compare : K -> K -> Comparison} {A : Type} {plus : A -> A -> A} {zero : A}
      {times : A -> A -> A} {one : A} {S : Semi.Ring plus zero times one} (p : K -> Bool)
      (m : Sorted compare A),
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
  ipso
    (Identity.transitivity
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
          (Map.Sorted.convert.into.list &m)))).
Qed.

(* One insertion of the kind [accumulate] makes adds [w], weighted by [f u],
 * to the weighted sum.
 *)
(* Map.Sorted.Annotated.Law.sum.insertion *)
Theorem insertion
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      {A : Type} {plus : A -> A -> A} {zero : A} {times : A -> A -> A} {one : A}
      {S : Semi.Ring plus zero times one} (f : K -> A) (u : K) (w : A) (acc : Sorted compare A),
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
    ipso
      (modus aequans
        (Map.Sorted.Law.keys.membership k
          (Map.Sorted.insert &u (&plus (annotation &zero &u &acc) &w) &acc)),
        &c).
  }
  lemma inacc
    : forall (k : &K), Map.Sorted.test.member k (scale &times &f &acc) = true ->
        (Map.Sorted.keys (Map.Sorted.insert &u (&plus (annotation &zero &u &acc) &w) &acc)
          contains_member k)%list.
  {
    intros k c.
    leibniz (membership.scaling &times &f k &acc) in &c.
    ipso
      (modus aequans
        (Map.Sorted.Law.keys.membership k
          (Map.Sorted.insert &u (&plus (annotation &zero &u &acc) &w) &acc)),
        (membership.insertion k &u (&plus (annotation &zero &u &acc) &w) &acc (disjoin _, &c))).
  }
  lemma inu
    : (Map.Sorted.keys (Map.Sorted.insert &u (&plus (annotation &zero &u &acc) &w) &acc)
        contains_member &u)%list.
  {
    ipso
      (modus aequans
        (Map.Sorted.Law.keys.membership &u
          (Map.Sorted.insert &u (&plus (annotation &zero &u &acc) &w) &acc)),
        (membership.insertion &u &u (&plus (annotation &zero &u &acc) &w) &acc
          (disjoin (Identity.reflexivity &u), _))).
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
    ipso
      (List.Law.summation.selection (plus := &plus) (fun (j : &K) . j) &u
        (fun (k : &K) . Ordered.equal_to &compare &u k) (fun (k : &K) . &times (&f k) &w)
        (Map.Sorted.keys (Map.Sorted.insert &u (&plus (annotation &zero &u &acc) &w) &acc))
        &u &ht &sL &inu (Identity.reflexivity &u)).
  }
  leibniz
    (sum.representation (scale &times &f &acc)
      (Map.Sorted.keys (Map.Sorted.insert &u (&plus (annotation &zero &u &acc) &w) &acc))
      &sL &inacc)
    in |- *.
  leibniz <- &sel in |- *.
  ipso
    (Identity.transitivity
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
          (fun (k : &K) . Support.iverson &zero (&times (&f k) &w) (Ordered.equal_to &compare &u k))
          (Map.Sorted.keys (Map.Sorted.insert &u (&plus (annotation &zero &u &acc) &w) &acc))))).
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
      (m : Sorted compare V) (init : Sorted compare' A),
      sum plus zero (scale times f (accumulate plus zero h g m init))
      = plus (sum plus zero (scale times f init))
          (List.summation plus zero
            (fun (p : Product K V) .
              times (f (h (Product.first p))) (g (Product.first p) (Product.second p)))
            (Map.Sorted.convert.into.list m)).
Proof.
  intros K compare V A K' compare' lt' C' plus zero times one S f h g m init.
  lemma general
    : forall (l : List (Product &K &V)) (acc : Sorted &compare' &A),
        sum &plus &zero
          (scale &times &f
            (List.fold.left
              (fun (acc0 : Sorted &compare' &A) (p : Product &K &V) .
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
      ipso (Identity.transitivity &i (Semi.Group.associativity (op := &plus) _ _ _)).
  }
  ipso (&general (Map.Sorted.convert.into.list &m) &init).
Qed.

(* Map.Sorted.Annotated.Law.sum.invariance *)
Theorem invariance
  : forall {K : Type} {compare : K -> K -> Comparison} {A : Type}
      {K' : Type} {compare' : K' -> K' -> Comparison} {lt' : K' -> K' -> Prop}
      {C' : Ordered compare' lt'} {plus : A -> A -> A} {zero : A} {times : A -> A -> A} {one : A}
      {S : Semi.Ring plus zero times one} (h : K -> K') (m : Sorted compare A),
      sum plus zero (push.forward plus zero compare' h m) = sum plus zero m.
Proof.
  intros K compare A K' compare' lt' C' plus zero times one S h m.
  lemma neutral
    : forall (X : Type) (compareX : X -> X -> Comparison) (n : Sorted compareX &A),
        sum &plus &zero (scale &times (fun (_ : X) . &one) n) = sum &plus &zero n.
  {
    intros X compareX n.
    leibniz (sum.homogeneity &one n) in |- *.
    match (Monoid.identity (op := &times) (sum &plus &zero n)) with | o _ end.
    ipso &o.
  }
  leibniz
    <- (&neutral &K' &compare' (push.forward &plus &zero &compare' &h &m)),
    <- (&neutral &K &compare &m)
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
  ipso
    (Identity.transitivity &z
      (Identity.symmetry (sum.scaling (plus := &plus) &times (fun (_ : &K) . &one) &m))).
Qed.

(* Map.Sorted.Annotated.Law.sum.multiplicativity *)
Theorem multiplicativity
  : forall {K1 : Type} {compare1 : K1 -> K1 -> Comparison} {K2 : Type}
      {compare2 : K2 -> K2 -> Comparison} {A : Type}
      {K' : Type} {compare' : K' -> K' -> Comparison} {lt' : K' -> K' -> Prop}
      {C' : Ordered compare' lt'} {plus : A -> A -> A} {zero : A} {times : A -> A -> A} {one : A}
      {S : Semi.Ring plus zero times one} (h : K1 -> K2 -> K') (m1 : Sorted compare1 A)
      (m2 : Sorted compare2 A),
      sum plus zero (convolve plus zero times compare' h m1 m2)
      = times (sum plus zero m1) (sum plus zero m2).
Proof.
  intros K1 compare1 K2 compare2 A K' compare' lt' C' plus zero times one S h m1 m2.
  lemma neutral
    : forall (X : Type) (compareX : X -> X -> Comparison) (n : Sorted compareX &A),
        sum &plus &zero (scale &times (fun (_ : X) . &one) n) = sum &plus &zero n.
  {
    intros X compareX n.
    leibniz (sum.homogeneity &one n) in |- *.
    match (Monoid.identity (op := &times) (sum &plus &zero n)) with | o _ end.
    ipso &o.
  }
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
    ipso
      (Identity.transitivity
        (List.Law.summation.extensionality &plus &zero
          (fun (p : Product &K2 &A) . &times &one (&times a (Product.second p)))
          (fun (q : Product &K2 &A) . &times a (Product.second q))
          (Map.Sorted.convert.into.list &m2) &unit)
        (List.Law.summation.homogeneity.left a Product.second (Map.Sorted.convert.into.list &m2))).
  }
  lemma step
    : forall (k1 : &K1) (a : &A) (acc : Sorted &compare' &A),
        sum &plus &zero
          (accumulate &plus &zero (&h k1) (fun (_ : &K2) (b : &A) . &times a b) &m2 acc)
        = &plus (sum &plus &zero acc) (&times a (sum &plus &zero &m2)).
  {
    intros k1 a acc.
    leibniz
      <- (&neutral &K' &compare'
          (accumulate &plus &zero (&h k1) (fun (_ : &K2) (b : &A) . &times a b) &m2 acc)),
      <- (&neutral &K' &compare' acc)
      in |- *.
    leibniz
      (sum.weighting (plus := &plus) (fun (_ : &K') . &one) (&h k1)
        (fun (_ : &K2) (b : &A) . &times a b) &m2 acc)
      in |- *.
    ipso
      (congru (&plus (sum &plus &zero (scale &times (fun (_ : &K') . &one) acc))), (&inner a)).
  }
  lemma general
    : forall (l : List (Product &K1 &A)) (acc : Sorted &compare' &A),
        sum &plus &zero
          (List.fold.left
            (fun (acc0 : Sorted &compare' &A) (p : Product &K1 &A) .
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
      ipso (Identity.transitivity &i (Semi.Group.associativity (op := &plus) _ _ _)).
  }
  lemma whole
    : sum &plus &zero (convolve &plus &zero &times &compare' &h &m1 &m2)
      = &plus &zero
          (List.summation &plus &zero
            (fun (p : Product &K1 &A) . &times (Product.second p) (sum &plus &zero &m2))
            (Map.Sorted.convert.into.list &m1)).
  {
    ipso (&general (Map.Sorted.convert.into.list &m1) (Map.Sorted.empty &compare')).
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
      (m1 : Sorted compare1 A) (m2 : Sorted compare2 A),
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
    : forall (l : List (Product &K1 &A)) (acc : Sorted &compare' &A),
        sum &plus &zero
          (scale &times &f
            (List.fold.left
              (fun (acc0 : Sorted &compare' &A) (p : Product &K1 &A) .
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
      ipso (Identity.transitivity &i (Semi.Group.associativity (op := &plus) _ _ _)).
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
    ipso (&general (Map.Sorted.convert.into.list &m1) (Map.Sorted.empty &compare')).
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
      (m1 : Sorted compare A) (m2 : Sorted compare A),
      R zero zero ->
      (forall (a : A) (b : A) (c : A) (d : A), R a c -> R b d -> R (plus a b) (plus c d)) ->
      (forall (k : K), R (annotation zero k m1) (annotation zero k m2)) ->
      R (sum plus zero m1) (sum plus zero m2).
Proof.
  intros K compare lt C A plus zero M R m1 m2 base step h.
  let proof sL := Map.Sorted.Law.keys.order (add &plus &zero &m1 &m2).
  lemma in1
    : forall (k : &K), Map.Sorted.test.member k &m1 = true ->
        (Map.Sorted.keys (add &plus &zero &m1 &m2) contains_member k)%list.
  {
    intros k c.
    ipso
      (modus aequans (Map.Sorted.Law.keys.membership k (add &plus &zero &m1 &m2)),
        (membership.addition &plus &zero &m1 &m2 k (disjoin &c, _))).
  }
  lemma in2
    : forall (k : &K), Map.Sorted.test.member k &m2 = true ->
        (Map.Sorted.keys (add &plus &zero &m1 &m2) contains_member k)%list.
  {
    intros k c.
    ipso
      (modus aequans (Map.Sorted.Law.keys.membership k (add &plus &zero &m1 &m2)),
        (membership.addition &plus &zero &m1 &m2 k (disjoin _, &c))).
  }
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
      (m : Sorted compare A) (k : K),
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
      match (Map.Sorted.find &k &m) with | | a end.
      + quod idem est.
      + ex &absent quodlibet.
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
      (g : A -> B) (k : K) (m : Sorted compare A),
      g zero = zero' -> annotation zero' k (map g m) = g (annotation zero k m).
Proof.
  intros K compare A B zero zero' g k m e.
  simpl annotation, map in |- *.
  leibniz (Map.Sorted.Law.mapping.search &g &k &m) in |- *.
  match (Map.Sorted.find &k &m) with | | a end.
  - simpl in |- *.
    ipso &e.
  - quod idem est.
Qed.

(* Map.Sorted.Annotated.Law.mapping.congruence *)
Theorem congruence
  : forall {K : Type} {compare : K -> K -> Comparison} {A : Type} {B : Type} (zero : A) (zero' : B)
      (g : A -> B) (m1 : Sorted compare A) (m2 : Sorted compare A),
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
      {S' : Semi.Ring plus' zero' times' one'} (f : A -> B) (m : Sorted compare A),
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
  ipso
    (Identity.symmetry
      (List.Law.summation.homomorphism &plus &zero &plus' &zero' &f (fun (a : &A) . a) (Map.Sorted.values &m)
        &ha)).
Qed.

End mapping. (* Map.Sorted.Annotated.Law.mapping *)

Module pushing. (* Map.Sorted.Annotated.Law.pushing *)

Module forward. (* Map.Sorted.Annotated.Law.pushing.forward *)

(* Map.Sorted.Annotated.Law.pushing.forward.specification *)
Theorem specification
  : forall {K : Type} {compare : K -> K -> Comparison} {A : Type}
      {K' : Type} {compare' : K' -> K' -> Comparison} {lt' : K' -> K' -> Prop}
      {C' : Ordered compare' lt'} {plus : A -> A -> A} {zero : A} {times : A -> A -> A} {one : A}
      {S : Semi.Ring plus zero times one} (h : K -> K') (m : Sorted compare A) (u : K'),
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
  ipso
    (Identity.transitivity
      (List.Law.summation.extensionality &plus &zero
        (fun (p : Product &K &A) .
          Support.iverson &zero (Product.second p) (Ordered.equal_to &compare' (&h (Product.first p)) &u))
        (fun (p : Product &K &A) .
          &times (Support.iverson &zero &one (Ordered.equal_to &compare' (&h (Product.first p)) &u))
            (Product.second p))
        (Map.Sorted.convert.into.list &m) &point)
      (Identity.symmetry
        (sum.scaling (plus := &plus) &times
          (fun (k : &K) . Support.iverson &zero &one (Ordered.equal_to &compare' (&h k) &u)) &m))).
Qed.

(* [push.forward] is an [accumulate] that keeps each value as it is. *)
(* Map.Sorted.Annotated.Law.pushing.forward.congruence *)
Theorem congruence
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      {A : Type} {K' : Type} {compare' : K' -> K' -> Comparison} {lt' : K' -> K' -> Prop}
      {C' : Ordered compare' lt'} {plus : A -> A -> A} {zero : A} {M : Monoid plus zero}
      (h : K -> K') (m1 : Sorted compare A) (m2 : Sorted compare A),
      Coincident zero m1 m2 ->
      Coincident zero (push.forward plus zero compare' h m1) (push.forward plus zero compare' h m2).
Proof.
  intros K compare lt C A K' compare' lt' C' plus zero M h m1 m2 c.
  ipso
    (accumulation.congruence &zero &h (fun (_ : &K) (a : &A) . a) &m1 &m2
      (Map.Sorted.empty &compare') (fun (k : &K) . Identity.reflexivity &zero) &c).
Qed.

(* Map.Sorted.Annotated.Law.pushing.forward.composition *)
Theorem composition
  : forall {K : Type} {compare : K -> K -> Comparison} {A : Type}
      {K1 : Type} {compare1 : K1 -> K1 -> Comparison} {lt1 : K1 -> K1 -> Prop}
      {C1 : Ordered compare1 lt1} {K2 : Type} {compare2 : K2 -> K2 -> Comparison}
      {lt2 : K2 -> K2 -> Prop} {C2 : Ordered compare2 lt2}
      {plus : A -> A -> A} {zero : A} {times : A -> A -> A} {one : A}
      {S : Semi.Ring plus zero times one} (h1 : K -> K1) (h2 : K1 -> K2) (m : Sorted compare A),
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
  ipso
    (Identity.transitivity &z
      (Identity.symmetry
        (sum.scaling (plus := &plus) &times
          (fun (k : &K) . Support.iverson &zero &one (Ordered.equal_to &compare2 (&h2 (&h1 k)) &w)) &m))).
Qed.

(* Map.Sorted.Annotated.Law.pushing.forward.extensionality *)
Theorem extensionality
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      {A : Type} {K' : Type} {compare' : K' -> K' -> Comparison} {lt' : K' -> K' -> Prop}
      {C' : Ordered compare' lt'} {plus : A -> A -> A} {zero : A} {times : A -> A -> A} {one : A}
      {S : Semi.Ring plus zero times one} (h1 : K -> K') (h2 : K -> K') (m : Sorted compare A),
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
  ipso
    (sum.congruence _ _
      (scaling.extensionality
        (fun (k : &K) . Support.iverson &zero &one (Ordered.equal_to &compare' (&h1 k) &u))
        (fun (k : &K) . Support.iverson &zero &one (Ordered.equal_to &compare' (&h2 k) &u))
        &m &weights)).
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
      (m1 : Sorted compare A) (m2 : Sorted compare A) (u : K'),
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
      {S : Semi.Ring plus zero times one} (h : K -> K') (g : K' -> K) (m : Sorted compare A)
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
    ipso
      (sum.congruence _ _
        (scaling.extensionality
          (fun (k : &K) . Support.iverson &zero &one (Ordered.equal_to &compare' (&h k) &u))
          (fun (k : &K) .
            Support.iverson &zero
              (Support.iverson &zero &one (Ordered.equal_to &compare' (&h (&g &u)) &u))
              (Ordered.equal_to &compare k (&g &u)))
          &m &weights)).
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
    match (Ordered.equal_to &compare (Product.first &p) (&g &u)) with | | end.
    - quod idem est.
    - match (Semi.Ring.annihilation (Product.second &p)) with | zl _ end.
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
    ipso
      (List.Law.summation.extensionality &plus &zero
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
        (Map.Sorted.convert.into.list &m) &point).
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
      {S : Semi.Ring plus zero times one} (h : K1 -> K2 -> K') (m1 : Sorted compare1 A)
      (m2 : Sorted compare2 A) (u : K'),
      annotation zero u (convolve plus zero times compare' h m1 m2)
      = sum plus zero
          (scale times
            (fun (k2 : K2) .
              annotation zero u (push.forward plus zero compare' (fun (k1 : K1) . h k1 k2) m1))
            m2).
Proof.
  intros K1 compare1 K2 compare2 A K' compare' lt' C' plus zero times one S h m1 m2 u.
  lemma general
    : forall (l : List (Product &K1 &A)) (acc : Sorted &compare' &A),
        annotation &zero &u
          (List.fold.left
            (fun (acc0 : Sorted &compare' &A) (p : Product &K1 &A) .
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
      ipso (Identity.transitivity &i (Semi.Group.associativity (op := &plus) _ _ _)).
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
    ipso
      (Identity.transitivity
        (pushing.forward.specification (times := &times) (fun (k1 : &K1) . &h k1 k2) &m1 &u)
        (sum.scaling (plus := &plus) &times
          (fun (k1 : &K1) .
            Support.iverson &zero &one (Ordered.equal_to &compare' ((fun (k0 : &K1) . &h k0 k2) k1) &u))
          &m1)).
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
      ipso
        (&cell (Product.second p1) (Product.second p2)
          (Ordered.equal_to &compare' (&h (Product.first p1) (Product.first p2)) &u)).
    }
    ipso
      (List.Law.summation.extensionality &plus &zero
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
        (Map.Sorted.convert.into.list &m1) &each).
  }
  leibniz &lhs in |- *.
  leibniz
    (sum.scaling (plus := &plus) &times
      (fun (k2 : &K2) .
        annotation &zero &u (push.forward &plus &zero &compare' (fun (k1 : &K1) . &h k1 k2) &m1))
      &m2)
    in |- *.
  ipso
    (Identity.transitivity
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
          (Map.Sorted.convert.into.list &m2) &point))).
Qed.

(* Map.Sorted.Annotated.Law.convolution.congruence *)
Theorem congruence
  : forall {K1 : Type} {compare1 : K1 -> K1 -> Comparison} {lt1 : K1 -> K1 -> Prop}
      {C1 : Ordered compare1 lt1} {K2 : Type} {compare2 : K2 -> K2 -> Comparison}
      {lt2 : K2 -> K2 -> Prop} {C2 : Ordered compare2 lt2} {A : Type}
      {K' : Type} {compare' : K' -> K' -> Comparison} {lt' : K' -> K' -> Prop}
      {C' : Ordered compare' lt'} {plus : A -> A -> A} {zero : A} {times : A -> A -> A} {one : A}
      {S : Semi.Ring plus zero times one} (h : K1 -> K2 -> K') (m1 : Sorted compare1 A)
      (m1' : Sorted compare1 A) (m2 : Sorted compare2 A) (m2' : Sorted compare2 A),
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
  ipso
    (Identity.transitivity
      (sum.congruence
        (scale &times
          (fun (k2 : &K2) .
            annotation &zero &u (push.forward &plus &zero &compare' (fun (k1 : &K1) . &h k1 k2) &m1))
          &m2)
        (scale &times
          (fun (k2 : &K2) .
            annotation &zero &u (push.forward &plus &zero &compare' (fun (k1 : &K1) . &h k1 k2) &m1))
          &m2')
        (scaling.congruence
          (fun (k2 : &K2) .
            annotation &zero &u (push.forward &plus &zero &compare' (fun (k1 : &K1) . &h k1 k2) &m1))
          &m2 &m2' &c2))
      (Identity.transitivity
        (sum.scaling (plus := &plus) &times
          (fun (k2 : &K2) .
            annotation &zero &u (push.forward &plus &zero &compare' (fun (k1 : &K1) . &h k1 k2) &m1))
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
              &m2'))))).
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
      (m : Sorted compare A) (k : K) (v : A),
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
        ipso (conjoin (modus aequans (Map.Sorted.Law.conversion.retrieval &k &v &m), &g), &t).
      }
      ipso (modus aequans &f, &both).
Qed.

(* Map.Sorted.Annotated.Law.normalization.presence *)
Theorem presence
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      {A : Type} {D : Comparable A} (zero : A)
      (m : Sorted compare A) (k : K),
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
  ipso
    (Map.Sorted.Law.insertion.iteration.presence &k (annotation &zero &k &m) (Map.Sorted.empty &compare)
      (List.filter (fun (p : Product &K &A) . Support.test &zero (Product.second p))
        (Map.Sorted.convert.into.list &m))
      &s &c).
Qed.

(* Map.Sorted.Annotated.Law.normalization.absence *)
Theorem absence
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      {A : Type} {D : Comparable A} (zero : A)
      (m : Sorted compare A) (k : K),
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
  ipso
    (Identity.transitivity
      (Map.Sorted.Law.insertion.iteration.absence &k (Map.Sorted.empty &compare)
        (List.filter (fun (p : Product &K &A) . Support.test &zero (Product.second p))
          (Map.Sorted.convert.into.list &m))
        &none)
      (Map.Sorted.Law.emptiness &compare &A &k)).
Qed.

(* Map.Sorted.Annotated.Law.normalization.coincidence *)
Theorem coincidence
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      {A : Type} {D : Comparable A} (zero : A)
      (m : Sorted compare A),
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
    ipso
      (Identity.symmetry
        (modus aequans (Support.Law.testing.refutation &zero (annotation &zero &k &m)), &t)).
Qed.

(* Map.Sorted.Annotated.Law.normalization.support *)
Theorem support
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      {A : Type} {D : Comparable A} (zero : A)
      (m : Sorted compare A) (k : K),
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
      (m1 : Sorted compare A) (m2 : Sorted compare A),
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
    ipso (modus aequans (Ordered.Law.order.strict.refutation (Product.first p) (Product.first p)), &le).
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
    ipso
      (modus aequans (Ordered.Law.order.strict.reflection (Product.first p) (Product.first r)),
        (Ordered.transitivity (Product.first p) (Product.first q) (Product.first r) &pq' &qr')).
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
      (m : Sorted compare A),
      normalize zero (normalize zero m) = normalize zero m.
Proof.
  intros K compare lt C A D zero m.
  ipso (normalization.canonicity &zero (normalize &zero &m) &m (normalization.coincidence &zero &m)).
Qed.

End normalization. (* Map.Sorted.Annotated.Law.normalization *)

Module coincidence. (* Map.Sorted.Annotated.Law.coincidence *)

(* Map.Sorted.Annotated.Law.coincidence.reflexivity *)
Theorem reflexivity
  : forall {K : Type} {compare : K -> K -> Comparison} {A : Type} (zero : A) (m : Sorted compare A),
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
      (m1 : Sorted compare A) (m2 : Sorted compare A),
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
      (m1 : Sorted compare A) (m2 : Sorted compare A) (m3 : Sorted compare A),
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
      (m1 : Sorted compare A) (m2 : Sorted compare A),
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
    ipso
      (coincidence.transitivity &zero &m1 (normalize &zero &m2) &m2 &c1
        (normalization.coincidence &zero &m2)).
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

Abbreviation Sorted := Sorted.T.

End Map. (* Map *)

Existing Instance Map.Sorted.Sorted_comparable.

Existing Instance Map.Sorted.Map_Sorted_iterable.

Instance Map_Sorted_sized
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type}, Sized (Map.Sorted compare V) :=
  fun (K : Type) (compare : K -> K -> Comparison) (V : Type) .
    ({| Sized.cardinality := @Map.Sorted.size K compare V |}).

(* A map contains its keys. *)
Instance Map_Sorted_container
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type}, Container (Map.Sorted compare V) K :=
  fun (K : Type) (compare : K -> K -> Comparison) (V : Type) .
    ({| Container.Contains := @Map.Sorted.Contains K compare V |}).

Instance Map_Sorted_Equivalent_equivalence
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type},
      Equivalence (@Map.Sorted.Equivalent K compare V) :=
  fun {K : Type} {compare : K -> K -> Comparison} {V : Type} .
    ({| Equivalence.reflexivity :=
          {| Reflexive.reflexivity := Map.Sorted.Law.equivalence.reflexivity |}
      ; Equivalence.symmetry :=
          {| Symmetric.symmetry := Map.Sorted.Law.equivalence.symmetry |}
      ; Equivalence.transitivity :=
          {| Transitive.transitivity := Map.Sorted.Law.equivalence.transitivity |} |}).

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
