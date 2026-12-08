(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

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
From Principia Require Import Types.Former.Assert.
From Principia Require Import Types.Former.Extended.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Former.Product.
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

(* The pairs whose key lies in [i]: the tree is split at each finite end of
 * [i], and the pair at a closed end, cut out by [Tree.Avl.split], is put back
 * by [insert]; an end open at [-inf] or [+inf] keeps every pair or none.
 *)
(* Map.Sorted.tree.restrict *)
(* [forall {K : Type} {V : Type} (compare : K -> K -> Comparison),
 *   Interval compare -> Tree.Avl (Product K V) -> Tree.Avl (Product K V)]
 *)
Definition restrict := fun {K : Type} {V : Type} (compare : K -> K -> Comparison)
                        (i : Interval compare) (t : Tree.Avl (Product K V)) .
  let above :=
    match Interval.inferior i with
    | Interval.Endpoint.Closed a        =>
        match Tree.Avl.split compare Product.first a t with
        | Product.introduction _ (Product.introduction None s)     => s
        | Product.introduction _ (Product.introduction (Some q) s) =>
            insert compare (Product.first q) (Product.second q) s
        end
    | Interval.Endpoint.Open (Finite a) =>
        Product.second (Product.second (Tree.Avl.split compare Product.first a t))
    | Interval.Endpoint.Open -inf       => t
    | Interval.Endpoint.Open +inf       => Tree.Avl.Leaf
    end in
  match Interval.superior i with
  | Interval.Endpoint.Closed c        =>
      match Tree.Avl.split compare Product.first c above with
      | Product.introduction s (Product.introduction None _)     => s
      | Product.introduction s (Product.introduction (Some q) _) =>
          insert compare (Product.first q) (Product.second q) s
      end
  | Interval.Endpoint.Open (Finite c) =>
      Product.first (Tree.Avl.split compare Product.first c above)
  | Interval.Endpoint.Open -inf       => Tree.Avl.Leaf
  | Interval.Endpoint.Open +inf       => above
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
  let proof facto
    := Biconditional.Law.backward.elimination
        (Tree.Avl.Law.validity.reflection &C (Tree.Avl.insert &compare &k (Tree.Avl.map Product.first &t)))
        (conjoin (Tree.Avl.Law.insertion.preservation.measurement &compare &k (Tree.Avl.map Product.first &t) &m),
          (conjoin (Tree.Avl.Law.insertion.preservation.balance &compare &k (Tree.Avl.map Product.first &t) &m &b),
            (Tree.Avl.Law.insertion.preservation.order &C &k (Tree.Avl.map Product.first &t) &o))).
  ipso facto.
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
      match &d with | f | d' end; try? [quod est absurdum].
      match &d' with | e | f end; try? [quod est absurdum].
      disj &e, _.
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
        --
          modus aequans &il, &ci |- z.
          match &z with | e | w end.
          ++ disj &e, _.
          ++
            match &w with | cl ne end.
            ipso (disjoin _, (conjoin (disjoin &cl, _), &ne)).
        --
          match &y' with | eb | cr end.
          ++
            lemma ne : ~ (Product.first &p = &k).
            {
              intro e.
              leibniz &eb in &e.
              simpl in &e.
              leibniz &e in &lk.
              ex (Ordered.Law.order.strict.irreflexivity &k &lk) quodlibet.
            }
            ipso (disjoin _, (conjoin (disjoin _, (disjoin &eb, _)), &ne)).
          ++
            lemma ne : ~ (Product.first &p = &k).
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
        --
          modus aequans &il, (disjoin &e, _) |- ci.
          ipso (modus aequans &bm, (disjoin &ci, _)).
        --
          match &w with | d ne end.
          match &d with | cl | d' end.
          ++
            modus aequans &il, (disjoin _, (conjoin &cl, &ne)) |- ci.
            ipso (modus aequans &bm, (disjoin &ci, _)).
          ++ ipso (modus aequans &bm, (disjoin _, &d')).
    + let proof ek := modus aequans (Ordered.Law.comparison.equality.specification &k &bk), &c.
      leibniz <- &ek in &below, &above |- *.
      simpl in |- *.
      divide et impera.
      * intro x.
        match &x with | cl | x' end.
        --
          lemma ne : ~ (Product.first &p = &k).
          {
            intro e.
            let proof kl
              := &below (Product.first &p)
                  (Tree.Avl.Law.mapping.preservation.membership Product.first &p &l &cl).
            leibniz &e in &kl.
            ex (Ordered.Law.order.strict.irreflexivity &k &kl) quodlibet.
          }
          ipso (disjoin _, (conjoin (disjoin &cl, _), &ne)).
        --
          match &x' with | e | cr end.
          ++ disj &e, _.
          ++
            lemma ne : ~ (Product.first &p = &k).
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
        --
          match &w with | d ne end.
          match &d with | cl | d' end.
          ++ disj &cl, _.
          ++
            match &d' with | eb | cr end.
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
        --
          lemma ne : ~ (Product.first &p = &k).
          {
            intro e.
            let proof kl
              := &below (Product.first &p)
                  (Tree.Avl.Law.mapping.preservation.membership Product.first &p &l &cl).
            leibniz &e in &kl.
            ex (Order.Partial.Strict.Law.asymmetry &bk &k &gk &kl) quodlibet.
          }
          ipso (disjoin _, (conjoin (disjoin &cl, _), &ne)).
        --
          match &y' with | eb | ci end.
          ++
            lemma ne : ~ (Product.first &p = &k).
            {
              intro e.
              leibniz &eb in &e.
              simpl in &e.
              leibniz &e in &gk.
              ex (Ordered.Law.order.strict.irreflexivity &k &gk) quodlibet.
            }
            ipso (disjoin _, (conjoin (disjoin _, (disjoin &eb, _)), &ne)).
          ++
            modus aequans &ir, &ci |- z.
            match &z with | e | w end.
            ** disj &e, _.
            **
              match &w with | cr ne end.
              ipso (disjoin _, (conjoin (disjoin _, (disjoin _, &cr)), &ne)).
      * intro x.
        match &x with | e | w end.
        --
          modus aequans &ir, (disjoin &e, _) |- ci.
          ipso (modus aequans &bm, (disjoin _, (disjoin _, &ci))).
        --
          match &w with | d ne end.
          match &d with | cl | d' end.
          ++ ipso (modus aequans &bm, (disjoin &cl, _)).
          ++
            match &d' with | eb | cr end.
            ** ipso (modus aequans &bm, (disjoin _, (disjoin &eb, _))).
            **
              modus aequans &ir, (disjoin _, (conjoin &cr, &ne)) |- ci.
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
  match &t with | Leaf | Node (l by IHl) b (r by IHr) h end per Tree.Avl.induction;
    try? [quod idem est].
  simpl in |- *.
  match (&compare &k (Product.first &b)) with | | | end.
  - leibniz
      (Tree.Avl.Law.mapping.commutation.balancing Product.first (remove &compare &k &l) &b &r), &IHl
      in |- *.
    quod idem est.
  - ipso (Tree.Avl.Law.mapping.commutation.joining Product.first &l &r).
  - leibniz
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
  let proof facto
    := Biconditional.Law.backward.elimination
        (Tree.Avl.Law.validity.reflection &C (Tree.Avl.remove &compare &k (Tree.Avl.map Product.first &t)))
        (conjoin (Tree.Avl.Law.removal.preservation.measurement &compare &k (Tree.Avl.map Product.first &t) &m),
          (conjoin (Tree.Avl.Law.removal.preservation.balance &compare &k (Tree.Avl.map Product.first &t) &m &b),
            (Tree.Avl.Law.removal.preservation.order &C &k (Tree.Avl.map Product.first &t) &o))).
  ipso facto.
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
        --
          modus aequans &il, &ci |- z.
          match &z with | cl ne end.
          ipso (conjoin (disjoin &cl, _), &ne).
        --
          match &y' with | eb | cr end.
          ++
            lemma ne : ~ (Product.first &p = &k).
            {
              intro e.
              leibniz &eb in &e.
              simpl in &e.
              leibniz &e in &lk.
              ex (Ordered.Law.order.strict.irreflexivity &k &lk) quodlibet.
            }
            ipso (conjoin (disjoin _, (disjoin &eb, _)), &ne).
          ++
            lemma ne : ~ (Product.first &p = &k).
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
        --
          modus aequans &il, (conjoin &cl, &ne) |- ci.
          ipso (modus aequans &bm, (disjoin &ci, _)).
        -- ipso (modus aequans &bm, (disjoin _, &d')).
    + let proof ek := modus aequans (Ordered.Law.comparison.equality.specification &k &bk), &c.
      leibniz <- &ek in &below, &above |- *.
      let proof jm := Tree.Avl.Law.joining.membership &l &r &p.
      divide et impera.
      * intro x.
        modus aequans &jm, &x |- y.
        match &y with | cl | cr end.
        --
          lemma ne : ~ (Product.first &p = &k).
          {
            intro e.
            let proof kl
              := &below (Product.first &p)
                  (Tree.Avl.Law.mapping.preservation.membership Product.first &p &l &cl).
            leibniz &e in &kl.
            ex (Ordered.Law.order.strict.irreflexivity &k &kl) quodlibet.
          }
          ipso (conjoin (disjoin &cl, _), &ne).
        --
          lemma ne : ~ (Product.first &p = &k).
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
        --
          match &d' with | eb | cr end.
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
        --
          lemma ne : ~ (Product.first &p = &k).
          {
            intro e.
            let proof kl
              := &below (Product.first &p)
                  (Tree.Avl.Law.mapping.preservation.membership Product.first &p &l &cl).
            leibniz &e in &kl.
            ex (Order.Partial.Strict.Law.asymmetry &bk &k &gk &kl) quodlibet.
          }
          ipso (conjoin (disjoin &cl, _), &ne).
        --
          match &y' with | eb | ci end.
          ++
            lemma ne : ~ (Product.first &p = &k).
            {
              intro e.
              leibniz &eb in &e.
              simpl in &e.
              leibniz &e in &gk.
              ex (Ordered.Law.order.strict.irreflexivity &k &gk) quodlibet.
            }
            ipso (conjoin (disjoin _, (disjoin &eb, _)), &ne).
          ++
            modus aequans &ir, &ci |- z.
            match &z with | cr ne end.
            ipso (conjoin (disjoin _, (disjoin _, &cr)), &ne).
      * intro x.
        match &x with | d ne end.
        match &d with | cl | d' end.
        -- ipso (modus aequans &bm, (disjoin &cl, _)).
        --
          match &d' with | eb | cr end.
          ++ ipso (modus aequans &bm, (disjoin _, (disjoin &eb, _))).
          ++
            modus aequans &ir, (conjoin &cr, &ne) |- ci.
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
        --
          match &d' with | eb | cr end.
          ++
            let proof ek : &k = &bk := congru Product.first, &eb.
            leibniz &ek in &lk.
            ex (Ordered.Law.order.strict.irreflexivity &bk &lk) quodlibet.
          ++
            let proof gk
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
        --
          let proof lk
          := &below &k
              (Tree.Avl.Law.mapping.preservation.membership
                Product.first (Product.introduction &k &v) &l &cl).
          ex (Ordered.Law.order.strict.irreflexivity &k &lk) quodlibet.
        --
          match &d' with | eb | cr end.
          ++
            let proof ev : &v = &bv := congru Product.second, &eb.
            leibniz &ev in |- *.
            quod idem est.
          ++
            let proof gk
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
        --
          let proof lk
          := &below &k
              (Tree.Avl.Law.mapping.preservation.membership
                Product.first (Product.introduction &k &v) &l &cl).
          ex (Order.Partial.Strict.Law.asymmetry &bk &k &gk &lk) quodlibet.
        --
          match &d' with | eb | cr end.
          ++
            let proof ek : &k = &bk := congru Product.first, &eb.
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
  let proof facto
    := Tree.Avl.Law.mapping.extensionality
        (fun (p : Product &K &V) . Product.first (Product.map.second &f p)) Product.first &t
        &same.
  ipso facto.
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
      forall (b : Interval.Endpoint K) (u : Tree.Avl (Product K V)) (w : Tree.Avl (Product K V)),
        Tree.Avl.Ordered lt (Tree.Avl.map Product.first u) ->
        w = match b with
            | Interval.Endpoint.Closed a        =>
                match Tree.Avl.split compare Product.first a u with
                | Product.introduction _ (Product.introduction None s)     => s
                | Product.introduction _ (Product.introduction (Some q) s) =>
                    insert compare (Product.first q) (Product.second q) s
                end
            | Interval.Endpoint.Open (Finite a) =>
                Product.second (Product.second (Tree.Avl.split compare Product.first a u))
            | Interval.Endpoint.Open -inf       => u
            | Interval.Endpoint.Open +inf       => Tree.Avl.Leaf
            end ->
        Tree.Avl.Ordered lt (Tree.Avl.map Product.first w)
        /\ (Tree.Avl.Measured (Tree.Avl.map Product.first u)
            -> Tree.Avl.Balanced (Tree.Avl.map Product.first u)
            -> Tree.Avl.Measured (Tree.Avl.map Product.first w)
              /\ Tree.Avl.Balanced (Tree.Avl.map Product.first w))
        /\ (forall (p : Product K V),
              Tree.Binary.Contains p (Tree.Avl.convert.into.tree w)
              <-> Tree.Binary.Contains p (Tree.Avl.convert.into.tree u)
                  /\ Interval.Endpoint.Inferior compare b (Product.first p)).
Proof.
  intros K V compare lt C b u w o e.
  leibniz &e in |- *.
  match &b with | Closed a | Open z end.
  - lemma comm
      : Tree.Avl.split &compare (fun (j : &K) . j) &a (Tree.Avl.map Product.first &u)
        = Product.map.both (Tree.Avl.map Product.first)
            (Product.map.both (Option.map Product.first) (Tree.Avl.map Product.first))
            (Tree.Avl.split &compare Product.first &a &u).
    {
      let proof facto
        := Tree.Avl.Law.mapping.commutation.splitting
            &compare (fun (j : &K) . j) Product.first &a &u.
      ipso facto.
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
      conj &m2, &b2.
    }
    match &mid with | None | Some q end.
    + simpl in |- *.
      lemma members
        : forall (p : Product &K &V),
            Tree.Binary.Contains p (Tree.Avl.convert.into.tree &s2)
            <-> Tree.Binary.Contains p (Tree.Avl.convert.into.tree &u)
                /\ Interval.Endpoint.Inferior &compare (Interval.Endpoint.Closed &a)
                    (Product.first p).
      {
        intro p.
        let proof closed
          := Interval.Endpoint.Law.inferiority.closed.specification &a (Product.first &p).
        divide et impera.
        - intro m.
          modus aequans (&sa &p), &m |- d.
          match &d with | mu g end.
          lemma le : Closure.Reflexive &lt &a (Product.first &p).
          {
            simpl Closure.Reflexive in |- *.
            disj _, &g.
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
        let proof facto
          := Tree.Avl.Law.insertion.preservation.order &C &kq (Tree.Avl.map Product.first &s2) &o2.
        ipso facto.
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
        conj &m2', &b2'.
      }
      lemma members
        : forall (p : Product &K &V),
            Tree.Binary.Contains p (Tree.Avl.convert.into.tree (insert &compare &kq &vq &s2))
            <-> Tree.Binary.Contains p (Tree.Avl.convert.into.tree &u)
                /\ Interval.Endpoint.Inferior &compare (Interval.Endpoint.Closed &a)
                    (Product.first p).
      {
        intro p.
        let proof closed
          := Interval.Endpoint.Law.inferiority.closed.specification &a (Product.first &p).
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
              := modus aequans (Interval.Endpoint.Law.inferiority.closed.specification &a &kq), &le.
            conj &qu, &inf.
          + match &d' with | ms ne end.
            modus aequans (&sa &p), &ms |- d''.
            match &d'' with | mu g end.
            lemma le : Closure.Reflexive &lt &a (Product.first &p).
            {
              simpl Closure.Reflexive in |- *.
              disj _, &g.
            }
            ipso (conjoin &mu, (modus aequans &closed, &le)).
        - intro d.
          match &d with | mu inf end.
          modus aequans &closed, &inf |- le.
          simpl Closure.Reflexive in &le.
          match &le with | f | g end.
          + let proof same := modus aequans (&sm &p), (conjoin &mu, (symm &f)).
            let proof qp := Option.Law.some.injectivity &same.
            let proof facto := Biconditional.Law.backward.elimination &im (disjoin (symm &qp), _).
            ipso facto.
          + let proof ms := modus aequans (&sa &p), (conjoin &mu, &g).
            lemma ne : ~ (Product.first &p = &kq).
            {
              simpl (~ _) in |- *.
              intro f.
              leibniz &f, &qa in &g.
              ex (Ordered.Law.order.strict.irreflexivity &a &g) quodlibet.
            }
            let proof facto
              := Biconditional.Law.backward.elimination &im (disjoin _, (conjoin &ms, &ne)).
            ipso facto.
      }
      ipso (conjoin &ordered, (conjoin &shape', &members)).
  - match &z with | NegativeInfinity | Finite a | PositiveInfinity end.
      + lemma members
        : forall (p : Product &K &V),
            Tree.Binary.Contains p (Tree.Avl.convert.into.tree &u)
            <-> Tree.Binary.Contains p (Tree.Avl.convert.into.tree &u)
                /\ Interval.Endpoint.Inferior &compare (Interval.Endpoint.Open -inf)
                    (Product.first p).
      {
        intro p.
        divide et impera.
        - intro m.
          let proof inf
            := Interval.Endpoint.Law.inferiority.negative.universality &compare (Product.first &p).
          conj &m, &inf.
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
        conj &mu, &bu.
      }
      ipso (conjoin &o, (conjoin &shape, &members)).
      + lemma comm
        : Tree.Avl.split &compare (fun (j : &K) . j) &a (Tree.Avl.map Product.first &u)
          = Product.map.both (Tree.Avl.map Product.first)
              (Product.map.both (Option.map Product.first) (Tree.Avl.map Product.first))
              (Tree.Avl.split &compare Product.first &a &u).
      {
        let proof facto
          := Tree.Avl.Law.mapping.commutation.splitting
              &compare (fun (j : &K) . j) Product.first &a &u.
        ipso facto.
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
        conj &m2, &b2.
      }
      lemma members
        : forall (p : Product &K &V),
            Tree.Binary.Contains p (Tree.Avl.convert.into.tree &s2)
            <-> Tree.Binary.Contains p (Tree.Avl.convert.into.tree &u)
                /\ Interval.Endpoint.Inferior &compare (Interval.Endpoint.Open (Finite &a))
                    (Product.first p).
      {
        intro p.
        let proof open
          := Interval.Endpoint.Law.inferiority.open.specification &a (Product.first &p).
        divide et impera.
        - intro m.
          modus aequans (&sa &p), &m |- d.
          match &d with | mu g end.
          ipso (conjoin &mu, (modus aequans &open, &g)).
        - intro d.
          match &d with | mu inf end.
          let proof facto := modus aequans (&sa &p), (conjoin &mu, (modus aequans &open, &inf)).
          ipso facto.
      }
      ipso (conjoin &o2, (conjoin &shape, &members)).
    + lemma members
        : forall (p : Product &K &V),
            Tree.Binary.Contains p (Tree.Avl.convert.into.tree (@Tree.Avl.Leaf (Product &K &V)))
            <-> Tree.Binary.Contains p (Tree.Avl.convert.into.tree &u)
                /\ Interval.Endpoint.Inferior &compare (Interval.Endpoint.Open +inf)
                    (Product.first p).
      {
        intro p.
        divide et impera.
        - intro m.
          simpl in &m.
          ex &m quodlibet.
        - intro d.
          match &d with | m inf end.
          let proof none
            := Interval.Endpoint.Law.inferiority.positive.exclusion &compare (Product.first &p).
          ex (&none &inf) quodlibet.
      }
      lemma shape
        : Tree.Avl.Measured (Tree.Avl.map Product.first &u)
          -> Tree.Avl.Balanced (Tree.Avl.map Product.first &u)
          -> Tree.Avl.Measured (Tree.Avl.map Product.first (@Tree.Avl.Leaf (Product &K &V)))
            /\ Tree.Avl.Balanced (Tree.Avl.map Product.first (@Tree.Avl.Leaf (Product &K &V))).
      {
        intros mu bu.
        conj I, I.
      }
      ipso (conjoin I, (conjoin &shape, &members)).
Qed.

(* The cut at the superior end of [restrict], the mirror of [inferior_cut]. *)
(* Map.Sorted.Law.tree.restriction.superior_cut *)
Local Lemma superior_cut
  : forall {K : Type} {V : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
      Ordered compare lt ->
      forall (b : Interval.Endpoint K) (u : Tree.Avl (Product K V)) (w : Tree.Avl (Product K V)),
        Tree.Avl.Ordered lt (Tree.Avl.map Product.first u) ->
        w = match b with
            | Interval.Endpoint.Closed c        =>
                match Tree.Avl.split compare Product.first c u with
                | Product.introduction s (Product.introduction None _)     => s
                | Product.introduction s (Product.introduction (Some q) _) =>
                    insert compare (Product.first q) (Product.second q) s
                end
            | Interval.Endpoint.Open (Finite c) =>
                Product.first (Tree.Avl.split compare Product.first c u)
            | Interval.Endpoint.Open -inf       => Tree.Avl.Leaf
            | Interval.Endpoint.Open +inf       => u
            end ->
        Tree.Avl.Ordered lt (Tree.Avl.map Product.first w)
        /\ (Tree.Avl.Measured (Tree.Avl.map Product.first u)
            -> Tree.Avl.Balanced (Tree.Avl.map Product.first u)
            -> Tree.Avl.Measured (Tree.Avl.map Product.first w)
              /\ Tree.Avl.Balanced (Tree.Avl.map Product.first w))
        /\ (forall (p : Product K V),
              Tree.Binary.Contains p (Tree.Avl.convert.into.tree w)
              <-> Tree.Binary.Contains p (Tree.Avl.convert.into.tree u)
                  /\ Interval.Endpoint.Superior compare b (Product.first p)).
Proof.
  intros K V compare lt C b u w o e.
  leibniz &e in |- *.
  match &b with | Closed c | Open z end.
  - lemma comm
      : Tree.Avl.split &compare (fun (j : &K) . j) &c (Tree.Avl.map Product.first &u)
        = Product.map.both (Tree.Avl.map Product.first)
            (Product.map.both (Option.map Product.first) (Tree.Avl.map Product.first))
            (Tree.Avl.split &compare Product.first &c &u).
    {
      let proof facto
        := Tree.Avl.Law.mapping.commutation.splitting
            &compare (fun (j : &K) . j) Product.first &c &u.
      ipso facto.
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
      conj &m1, &b1.
    }
    match &mid with | None | Some q end.
    + simpl in |- *.
      lemma members
        : forall (p : Product &K &V),
            Tree.Binary.Contains p (Tree.Avl.convert.into.tree &s1)
            <-> Tree.Binary.Contains p (Tree.Avl.convert.into.tree &u)
                /\ Interval.Endpoint.Superior &compare (Interval.Endpoint.Closed &c)
                    (Product.first p).
      {
        intro p.
        let proof closed
          := Interval.Endpoint.Law.superiority.closed.specification &c (Product.first &p).
        divide et impera.
        - intro m.
          modus aequans (&sb &p), &m |- d.
          match &d with | mu g end.
          lemma le : Closure.Reflexive &lt (Product.first &p) &c.
          {
            simpl Closure.Reflexive in |- *.
            disj _, &g.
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
        let proof facto
          := Tree.Avl.Law.insertion.preservation.order &C &kq (Tree.Avl.map Product.first &s1) &o1.
        ipso facto.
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
        conj &m1', &b1'.
      }
      lemma members
        : forall (p : Product &K &V),
            Tree.Binary.Contains p (Tree.Avl.convert.into.tree (insert &compare &kq &vq &s1))
            <-> Tree.Binary.Contains p (Tree.Avl.convert.into.tree &u)
                /\ Interval.Endpoint.Superior &compare (Interval.Endpoint.Closed &c)
                    (Product.first p).
      {
        intro p.
        let proof closed
          := Interval.Endpoint.Law.superiority.closed.specification &c (Product.first &p).
        let proof im := tree.insertion.membership &C &kq &vq &s1 &p &o1.
        divide et impera.
        - intro m.
          modus aequans &im, &m |- d.
          match &d with | ep | d' end.
          + leibniz &ep in |- *.
            lemma le : Closure.Reflexive &lt &kq &c.
            {
              simpl Closure.Reflexive in |- *.
              disj &qa, _.
            }
            let proof sup
              := modus aequans (Interval.Endpoint.Law.superiority.closed.specification &c &kq), &le.
            conj &qu, &sup.
          + match &d' with | ms ne end.
            modus aequans (&sb &p), &ms |- d''.
            match &d'' with | mu g end.
            lemma le : Closure.Reflexive &lt (Product.first &p) &c.
            {
              simpl Closure.Reflexive in |- *.
              disj _, &g.
            }
            ipso (conjoin &mu, (modus aequans &closed, &le)).
        - intro d.
          match &d with | mu sup end.
          modus aequans &closed, &sup |- le.
          simpl Closure.Reflexive in &le.
          match &le with | f | g end.
          + let proof same := modus aequans (&sm &p), (conjoin &mu, &f).
            let proof qp := Option.Law.some.injectivity &same.
            let proof facto := Biconditional.Law.backward.elimination &im (disjoin (symm &qp), _).
            ipso facto.
          + let proof ms := modus aequans (&sb &p), (conjoin &mu, &g).
            lemma ne : ~ (Product.first &p = &kq).
            {
              simpl (~ _) in |- *.
              intro f.
              leibniz &f, &qa in &g.
              ex (Ordered.Law.order.strict.irreflexivity &c &g) quodlibet.
            }
            let proof facto
              := Biconditional.Law.backward.elimination &im (disjoin _, (conjoin &ms, &ne)).
            ipso facto.
      }
      ipso (conjoin &ordered, (conjoin &shape', &members)).
  - match &z with | NegativeInfinity | Finite c | PositiveInfinity end.
    + lemma members
        : forall (p : Product &K &V),
            Tree.Binary.Contains p (Tree.Avl.convert.into.tree (@Tree.Avl.Leaf (Product &K &V)))
            <-> Tree.Binary.Contains p (Tree.Avl.convert.into.tree &u)
                /\ Interval.Endpoint.Superior &compare (Interval.Endpoint.Open -inf)
                    (Product.first p).
      {
        intro p.
        divide et impera.
        - intro m.
          simpl in &m.
          ex &m quodlibet.
        - intro d.
          match &d with | m sup end.
          let proof none
            := Interval.Endpoint.Law.superiority.negative.exclusion &compare (Product.first &p).
          ex (&none &sup) quodlibet.
      }
      lemma shape
        : Tree.Avl.Measured (Tree.Avl.map Product.first &u)
          -> Tree.Avl.Balanced (Tree.Avl.map Product.first &u)
          -> Tree.Avl.Measured (Tree.Avl.map Product.first (@Tree.Avl.Leaf (Product &K &V)))
            /\ Tree.Avl.Balanced (Tree.Avl.map Product.first (@Tree.Avl.Leaf (Product &K &V))).
      {
        intros mu bu.
        conj I, I.
      }
      ipso (conjoin I, (conjoin &shape, &members)).
      + lemma comm
        : Tree.Avl.split &compare (fun (j : &K) . j) &c (Tree.Avl.map Product.first &u)
          = Product.map.both (Tree.Avl.map Product.first)
              (Product.map.both (Option.map Product.first) (Tree.Avl.map Product.first))
              (Tree.Avl.split &compare Product.first &c &u).
      {
        let proof facto
          := Tree.Avl.Law.mapping.commutation.splitting
              &compare (fun (j : &K) . j) Product.first &c &u.
        ipso facto.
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
        conj &m1, &b1.
      }
      lemma members
        : forall (p : Product &K &V),
            Tree.Binary.Contains p (Tree.Avl.convert.into.tree &s1)
            <-> Tree.Binary.Contains p (Tree.Avl.convert.into.tree &u)
                /\ Interval.Endpoint.Superior &compare (Interval.Endpoint.Open (Finite &c))
                    (Product.first p).
      {
        intro p.
        let proof open
          := Interval.Endpoint.Law.superiority.open.specification &c (Product.first &p).
        divide et impera.
        - intro m.
          modus aequans (&sb &p), &m |- d.
          match &d with | mu g end.
          ipso (conjoin &mu, (modus aequans &open, &g)).
        - intro d.
          match &d with | mu sup end.
          let proof facto := modus aequans (&sb &p), (conjoin &mu, (modus aequans &open, &sup)).
          ipso facto.
      }
      ipso (conjoin &o1, (conjoin &shape, &members)).
      + lemma members
        : forall (p : Product &K &V),
            Tree.Binary.Contains p (Tree.Avl.convert.into.tree &u)
            <-> Tree.Binary.Contains p (Tree.Avl.convert.into.tree &u)
                /\ Interval.Endpoint.Superior &compare (Interval.Endpoint.Open +inf)
                    (Product.first p).
      {
        intro p.
        divide et impera.
        - intro m.
          let proof sup
            := Interval.Endpoint.Law.superiority.positive.universality &compare (Product.first &p).
          conj &m, &sup.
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
        conj &mu, &bu.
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
  match &t with | Leaf | Node (l by IHl) b (r by IHr) h end per Tree.Avl.induction;
    try? [quod idem est].
  simpl in |- *.
  match (&compare &k (Product.first &b)) with | | | end.
  - ipso &IHl.
  - quod idem est.
  - ipso &IHr.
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
  let proof facto
    := modus aequans (tree.search.specification &C &k &v (tree.insert &compare &k &v &t) &o'), &ci.
  ipso facto.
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
  - match (tree.find &compare &j (tree.insert &compare &k &v &t)) with | | w end |- e';
      try? [quod idem est].
    modus aequans
      (tree.search.specification &C &j &w (tree.insert &compare &k &v &t) &o'), &e' |- ci.
    modus aequans (tree.insertion.membership &C &k &v &t (Product.introduction &j &w) &o), &ci
      |- z.
    match &z with | eq | x end.
    + ex (&ne (congru Product.first, &eq)) quodlibet.
    + match &x with | cj _ end.
      modus aequans (tree.search.specification &C &j &w &t &o), &cj |- f.
      ex (trans (symm &e), &f) quodlibet.
  - modus aequans (tree.search.specification &C &j &w &t &o), &e |- cj.
    modus aequans
      (tree.insertion.membership &C &k &v &t (Product.introduction &j &w) &o),
      (disjoin _, (conjoin &cj, &ne)) |- ci.
    let proof facto
      := modus aequans
          (tree.search.specification &C &j &w (tree.insert &compare &k &v &t) &o'), &ci.
    ipso facto.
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
      disj _, &h.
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
  let proof facto
    := Tree.Avl.Law.insertion.size.growth &compare &k (Tree.Avl.map Product.first &t) &e.
  ipso facto.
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
  let proof facto
    := Tree.Avl.Law.insertion.size.invariance &compare &k (Tree.Avl.map Product.first &t) &e.
  ipso facto.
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
        disj _, &c.
      }
      ex (&h v &c') quodlibet.
    }
    let proof facto
      := Identity.transitivity
          (&IH (insert &j &w m0) &h')
          (insertion.independence &k &j &w m0 &ne).
    ipso facto.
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
      let proof facto
        := Identity.transitivity
            (absence &j (insert &j &w m0) &l' &none)
            (insertion.retrieval &j &w m0).
      ipso facto.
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
  match (tree.find &compare &k (tree.remove &compare &k &t)) with | | w end |- e;
    try? [quod idem est].
  modus aequans (tree.search.specification &C &k &w (tree.remove &compare &k &t) &o'), &e |- ci.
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
  - match (tree.find &compare &j (tree.remove &compare &k &t)) with | | w end |- e';
      try? [quod idem est].
    modus aequans (tree.search.specification &C &j &w (tree.remove &compare &k &t) &o'), &e'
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
    let proof facto
      := modus aequans (tree.search.specification &C &j &w (tree.remove &compare &k &t) &o'), &ci.
    ipso facto.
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
      conj &h, &different.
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
  let proof facto
    := Tree.Avl.Law.removal.size.shrinkage &compare &k (Tree.Avl.map Product.first &t) &e.
  ipso facto.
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
  let proof facto
    := Tree.Avl.Law.removal.size.invariance &compare &k (Tree.Avl.map Product.first &t) &e.
  ipso facto.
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
  let proof facto := congru (Map.Sorted.introduction &t1), (Assert.Law.uniqueness _ &p1 &p2).
  ipso facto.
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
  let proof facto
    := modus aequans
        (List.Law.sortedness.mapping
          (Ordered.less_than &compare) Product.first
          (Tree.Binary.convert.into.list (Tree.Avl.convert.into.tree &t))),
        &s.
  ipso facto.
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
  let proof facto
    := insertion.independence
        &j (Product.first &p) (Product.second &p) (convert.from.list &compare &l) &ne.
  ipso facto.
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
  let proof facto
    := modus aequans
        (List.Law.sortedness.mapping (Ordered.less_than &compare) Product.first (convert.into.list &m)),
        (conversion.order &m).
  ipso facto.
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
    let proof facto
      := modus aequans &ks,
          (Exists.introduction
            (Product.introduction &k &v) (conjoin &cl, (Identity.reflexivity &k))).
    ipso facto.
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
  match &t with | Leaf | Node (l by IHl) b (r by IHr) h end per Tree.Avl.induction;
    try? [quod idem est].
  match &b with | introduction bk bv end.
  simpl in |- *.
  match (&compare &k &bk) with | | | end.
  - ipso &IHl.
  - quod idem est.
  - ipso &IHr.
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
  match (find &k &m) with | | w end; quod idem est.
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
        conj &f, &none.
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
          conj &fa, &every.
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
          --
            intro h.
            modus aequans &i, &h |- both.
            match &both with | fr _ end.
            leibniz (removal.absence &j &acc) in &fr.
            ex &fr quodlibet.
          --
            intro h.
            match &h with | _ every end.
            let proof pu := &every &u (disjoin (refl (Product.introduction &j &u)), _).
            leibniz &c in &pu.
            ex &pu quodlibet.
        * modus aequans (Ordered.Law.comparison.equality.refutation &k &j), &d |- nkj.
          let proof same := removal.independence &k &j &acc &nkj.
          leibniz &same in &i.
          divide et impera.
          --
            intro h.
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
            conj &fa, &every.
          --
            intro h.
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
    let proof facto
      := conjoin &fa, (&every &v (modus aequans (conversion.retrieval &k &v &m), &fa)).
    ipso facto.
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
  - match (find &k (filter &p &m2)) with | | w end |- f2; try? [quod idem est].
    modus aequans (filtering.retrieval &p &k &w &m2), &f2 |- z.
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

(* A map finds no key exactly when its tree holds no pair. *)
(* Map.Sorted.Law.tree_vacancy *)
Local Lemma tree_vacancy
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (m : Sorted compare V),
      (forall (b : Product K V),
          ~ Tree.Binary.Contains b (Tree.Avl.convert.into.tree (convert.into.avl m)))
      <-> (forall (k : K), find k m = None).
Proof.
  intros K compare V lt C m.
  let proof o := Law2.order &m.
  let proof search
    := fun (j : &K) (w : &V) . tree.search.specification &C j w (convert.into.avl &m) &o.
  divide et impera.
  - intros empty k.
    match (find &k &m) with | None | Some v end |- found; try? [quod idem est].
    let proof c := modus aequans (&search &k &v), &found.
    ex (&empty (Product.introduction &k &v) &c) quodlibet.
  - intros none b.
    simpl (~ _) in |- *.
    intro c.
    match &b with | introduction j w end.
    let proof found : find &j &m = Some &w
      := modus aequans (&search &j &w), &c.
    leibniz (&none &j) in &found.
    ex &found quodlibet.
Qed.

Module minimum. (* Map.Sorted.Law.minimum *)

Module absence. (* Map.Sorted.Law.minimum.absence *)

(* Map.Sorted.Law.minimum.absence.specification *)
Theorem specification
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (m : Sorted compare V),
      minimum m = None <-> (forall (k : K), find k m = None).
Proof.
  intros K compare V lt C m.
  let proof lookup := Tree.Avl.Law.minimum.absence.specification (convert.into.avl &m).
  divide et impera.
  - intro e.
    modus aequans &lookup, &e |- empty.
    ipso (modus aequans (tree_vacancy &m), &empty).
  - intro none.
    modus aequans (tree_vacancy &m), &none |- empty.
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
    conj &found, &least'.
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
  let proof lookup := Tree.Avl.Law.maximum.absence.specification (convert.into.avl &m).
  divide et impera.
  - intro e.
    modus aequans &lookup, &e |- empty.
    ipso (modus aequans (tree_vacancy &m), &empty).
  - intro none.
    modus aequans (tree_vacancy &m), &none |- empty.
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
    conj &found, &greatest'.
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
      match (find &j &m) with | None | Some w end |- fj; try? [quod idem est].
      let proof cj := modus aequans (&search &j &w), &fj.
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
      match (find &j &m) with | None | Some w end |- fj; try? [quod idem est].
      let proof cj := modus aequans (&search &j &w), &fj.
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
          disj _, &c.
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
      let proof facto := &visited &g &k &w (convert.into.list &m2) &m1 (conversion.order &m2) &c.
      ipso facto.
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
      + match (find &k &m2) with | | w end |- f2; try? [quod idem est].
        modus aequans (conversion.retrieval &k &w &m2), &f2 |- c2.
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
        let proof facto
          := modus aequans
              (Ordered.Law.order.strict.refutation (Product.first p) (Product.first p)), &le.
        ipso facto.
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
        let proof facto
          := modus aequans
              (Ordered.Law.order.strict.reflection (Product.first p) (Product.first s)),
              (Ordered.transitivity (Product.first p) (Product.first q) (Product.first s)
                &pq' &qs').
        ipso facto.
      }
      let proof facto
        := List.Law.sortedness.uniqueness
            (fun (p : Product &K &V) (q : Product &K &V) .
              Ordered.less_than &compare (Product.first p) (Product.first q))
            &irreflexive &transitive
            (convert.into.list &m1) (convert.into.list &m2)
            (conversion.order &m1) (conversion.order &m2)
            &same.
      ipso facto.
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
