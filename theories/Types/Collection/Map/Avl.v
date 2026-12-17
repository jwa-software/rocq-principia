(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Associative.
From Principia Require Import Algebra.Commutative.
From Principia Require Import Algebra.Idempotent.
From Principia Require Import Algebra.Monoid.
From Principia Require Import Algebra.Semi.Group.
From Principia Require Import Core.All.
From Principia Require Import Relation.Order.
From Principia Require Import Relation.Reflexive.
From Principia Require Import Relation.Symmetric.
From Principia Require Import Relation.Transitive.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Collection.Interval.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Collection.Menge.Ordered.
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
From Principia Require Import Types.Typeclass.Emptiable.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Inclusion.
From Principia Require Import Types.Typeclass.Increment.
From Principia Require Import Types.Typeclass.Into.
From Principia Require Import Types.Typeclass.Iterable.
From Principia Require Import Types.Typeclass.Monad.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Setoid.
From Principia Require Import Types.Typeclass.Sized.

#[local]
Unset Elimination Schemes.

Module Map. (* Map *)

(* A map from keys to values whose pairs sit in an AVL tree in the order of their keys, so no
 * key occurs twice.
 *)
Module Avl. (* Map.Avl *)

(* An AVL tree of pairs whose keys pass [Tree.Avl.test.valid]. *)
(* Map.Avl.T *)
Inductive T (K : \Universe) {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (V : \Universe)
  : \Universe :=
  | introduction
      : \forall (t : Tree.Avl (K \Product V)),
          Assert (Tree.Avl.test.valid (Tree.Avl.map \pi_1 t)) -> T K V.

#[global]
Arguments introduction {K} {E} {R} {O} {V} t p.

#[export]
Abbreviation Avl := T.

(* A goal shows [Map.Avl K V], which it would otherwise print as [Map.Avl.T K V]. *)
#[global]
Notation "'Map.Avl' K V" := (T K V) (only printing, at level 10, K at level 9, V at level 9).

#[global]
Bind Scope principia_map_avl_scope with Map.Avl.T.

(* The AVL tree that holds a map's pairs. *)
Module tree. (* Map.Avl.tree *)

(* [t] with the pair of [k] and [v], which replaces any pair at [k]. *)
(* Map.Avl.tree.insert *)
(* [\forall {K : \Universe} {V : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> K -> V -> Tree.Avl (K \Product V) -> Tree.Avl (K \Product V)]
 *)
Fixpoint insert {K : \Universe} {V : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
  {O : Ordered R}
  (k : K) (v : V) (t : Tree.Avl (K \Product V)) : Tree.Avl (K \Product V) :=
  match t with
  | Tree.Avl.Leaf         => Tree.Avl.node Tree.Avl.Leaf (k \product v) Tree.Avl.Leaf
  | Tree.Avl.Node l b r h =>
      match (k <=> (\pi_1 b)) with
      | Comparison.Less    => Tree.Avl.balance (insert k v l) b r
      | Comparison.Equal   => Tree.Avl.Node l (k \product v) r h
      | Comparison.Greater => Tree.Avl.balance l b (insert k v r)
      end
  end.

(* [t] without the pair at [k]. *)
(* Map.Avl.tree.remove *)
(* [\forall {K : \Universe} {V : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> K -> Tree.Avl (K \Product V) -> Tree.Avl (K \Product V)]
 *)
Fixpoint remove {K : \Universe} {V : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
  {O : Ordered R}
  (k : K) (t : Tree.Avl (K \Product V)) : Tree.Avl (K \Product V) :=
  match t with
  | Tree.Avl.Leaf         => Tree.Avl.Leaf
  | Tree.Avl.Node l b r _ =>
      match (k <=> (\pi_1 b)) with
      | Comparison.Less    => Tree.Avl.balance (remove k l) b r
      | Comparison.Equal   => Tree.Avl.join l r
      | Comparison.Greater => Tree.Avl.balance l b (remove k r)
      end
  end.

(* The value at [k], if [t] holds one. *)
(* Map.Avl.tree.find *)
(* [\forall {K : \Universe} {V : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> K -> Tree.Avl (K \Product V) -> Option V]
 *)
Fixpoint find {K : \Universe} {V : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
  {O : Ordered R}
  (k : K) (t : Tree.Avl (K \Product V)) : Option V :=
  match t with
  | Tree.Avl.Leaf         => None
  | Tree.Avl.Node l b r _ =>
      match (k <=> (\pi_1 b)) with
      | Comparison.Less    => find k l
      | Comparison.Equal   => Some (\pi_2 b)
      | Comparison.Greater => find k r
      end
  end.

(* The pairs of [t] whose key lies in [i]. *)
(* Map.Avl.tree.restrict *)
(* [\forall {K : \Universe} {V : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Interval K -> Tree.Avl (K \Product V) -> Tree.Avl (K \Product V)]
 *)
Definition restrict
  := \fun {K : \Universe} {V : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (i : Interval K) (t : Tree.Avl (K \Product V)) .
  let above :=
    match Interval.inferior i with
    | Interval.Endpoint.Closed a        =>
        match Tree.Avl.split \pi_1 a t with
        | _ \product (None \product s)     => s
        | _ \product ((Some q) \product s) =>
            insert (\pi_1 q) (\pi_2 q) s
        end
    | Interval.Endpoint.Open (Finite a) =>
        \pi_2 (\pi_2 (Tree.Avl.split \pi_1 a t))
    | Interval.Endpoint.Open \ninf      => t
    | Interval.Endpoint.Open \pinf      => Tree.Avl.Leaf
    end in
  match Interval.superior i with
  | Interval.Endpoint.Closed c        =>
      match Tree.Avl.split \pi_1 c above with
      | s \product (None \product _)     => s
      | s \product ((Some q) \product _) =>
          insert (\pi_1 q) (\pi_2 q) s
      end
  | Interval.Endpoint.Open (Finite c) =>
      \pi_1 (Tree.Avl.split \pi_1 c above)
  | Interval.Endpoint.Open \ninf      => Tree.Avl.Leaf
  | Interval.Endpoint.Open \pinf      => above
  end.

End tree. (* Map.Avl.tree *)

Module Law1. (* Map.Avl.Law *)

Module tree. (* Map.Avl.Law.tree *)

Import Map.Avl.tree.

Module insertion. (* Map.Avl.Law.tree.insertion *)

(* The keys after [insert] are the keys before with [k] put in by [Tree.Avl.insert]. *)
(* Map.Avl.Law.tree.insertion.projection *)
Theorem projection
  : \forall {K : \Universe} {V : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (k : K) (v : V) (t : Tree.Avl (K \Product V)),
        Tree.Avl.map \pi_1 (insert k v t) = Tree.Avl.insert k (Tree.Avl.map \pi_1 t).
Proof.
  intros K V E R O k v t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) h end by Tree.Avl.induction.
  - unfold insert in |- *.
    leibniz
      (Tree.Avl.Law.mapping.commutation.construction
        \pi_1 Tree.Avl.Leaf (&k \product &v) Tree.Avl.Leaf)
      in |- *.
    quod idem est.
  - simpl.
    match (&k <=> (\pi_1 &b)) with | Less | Equal | Greater end |- c.
    + leibniz
        -> (Tree.Avl.Law.mapping.commutation.balancing \pi_1 (insert &k &v &l) &b &r),
        -> &IHl
        in |- *.
      quod idem est.
    + let proof e
        := modus aequans (Ordered.Law.comparison.equality.specification &k (\pi_1 &b)), &c.
      simpl.
      leibniz &e in |- *.
      quod idem est.
    + leibniz
        -> (Tree.Avl.Law.mapping.commutation.balancing \pi_1 &l &b (insert &k &v &r)),
        -> &IHr
        in |- *.
      quod idem est.
Qed.

(* Map.Avl.Law.tree.insertion.validity *)
Theorem validity
  : \forall {K : \Universe} {V : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (k : K) (v : V) (t : Tree.Avl (K \Product V)),
        Assert (Tree.Avl.test.valid (Tree.Avl.map \pi_1 t)) ->
        Assert (Tree.Avl.test.valid (Tree.Avl.map \pi_1 (insert k v t))).
Proof.
  intros K V E R O k v t p.
  leibniz (tree.insertion.projection &k &v &t) in |- *.
  let proof parts
    := Biconditional.Law.forward.elimination
        (Tree.Avl.Law.validity.reflection (Tree.Avl.map \pi_1 &t)) &p.
  match &parts with | m rest end.
  match &rest with | b o end.
  let proof facto
    := Biconditional.Law.backward.elimination
        (Tree.Avl.Law.validity.reflection (Tree.Avl.insert &k (Tree.Avl.map \pi_1 &t)))
        ((Tree.Avl.Law.insertion.preservation.measurement &k (Tree.Avl.map \pi_1 &t) &m) \conj
          ((Tree.Avl.Law.insertion.preservation.balance &k (Tree.Avl.map \pi_1 &t) &m &b) \conj
            (Tree.Avl.Law.insertion.preservation.order &k (Tree.Avl.map \pi_1 &t) &o))).
  ipso facto.
Qed.

(* When the keys are ordered, the pairs after [insert] are the new pair and those before at
 * other keys.
 *)
(* Map.Avl.Law.tree.insertion.membership *)
Theorem membership
  : \forall {K : \Universe} {V : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (k : K) (v : V) (t : Tree.Avl (K \Product V)) (p : K \Product V),
        Tree.Avl.Ordered R (Tree.Avl.map \pi_1 t) ->
        (p \in ((insert k v t) \into Tree.Binary (K \Product V))
          \Biconditional p = (k \product v)
              \Disjunction (p \in (t \into Tree.Binary (K \Product V))
                \Conjunction (\neg (\pi_1 p = k)))).
Proof.
  intros K V E R O k v t p.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) h end by Tree.Avl.induction.
  - intro o.
    unfold insert, Tree.Avl.node in |- *.
    simpl.
    divide et impera.
    + intro d.
      match &d with | f | d' end; try? [quod est absurdum].
      match &d' with | e | f end; try? [quod est absurdum].
      disj &e, _.
    + intro d.
      match &d with | e | c end.
      * ipso (_ \disj (&e \disj _)).
      * match &c with | f _ end.
        ex &f quodlibet.
  - intro o.
    match &b with | introduction bk bv end.
    let proof o0 := simpl &o.
    unfold Tree.Avl.Ordered in &o0.
    simpl &o0.
    match &o0 with | al rest end.
    match &rest with | ar rest' end.
    match &rest' with | ol or end.
    modus aequans (Tree.Binary.Law.quantification.all.specification _ _), &al |- below.
    modus aequans (Tree.Binary.Law.quantification.all.specification _ _), &ar |- above.
    simpl.
    match (&k <=> &bk) with | Less | Equal | Greater end |- c.
    + let proof lk := modus aequans (Ordered.Law.comparison.strict.specification &k &bk), &c.
      let proof il := &IHl &ol.
      let proof bm
        := Tree.Avl.Law.balancing.membership (insert &k &v &l) (&bk \product &bv) &r &p.
      unfold Tree.Avl.node in &bm.
      divide et impera.
      * intro x.
        modus aequans &bm, &x |- y.
        leibniz
          (Tree.Avl.Law.conversion.membership.case.recurrence
            &p (insert &k &v &l) (&bk \product &bv) &r
            (\increment \max (Tree.Avl.height (insert &k &v &l)) (Tree.Avl.height &r)))
          in &y.
        match &y with | ci | y' end.
        --
          modus aequans &il, &ci |- z.
          match &z with | e | w end.
          ++ disj &e, _.
          ++
            match &w with | cl ne end.
            ipso (_ \disj ((&cl \disj _) \conj &ne)).
        --
          match &y' with | eb | cr end.
          ++
            lemma ne : \neg (\pi_1 &p = &k).
            {
              intro e.
              leibniz &eb in &e.
              simpl &e.
              leibniz &e in &lk.
              ex (Ordered.irreflexivity &k &lk) quodlibet.
            }
            ipso (_ \disj ((_ \disj (&eb \disj _)) \conj &ne)).
          ++
            lemma ne : \neg (\pi_1 &p = &k).
            {
              intro e.
              let proof ka
                := &above (\pi_1 &p)
                    (Tree.Avl.Law.mapping.preservation.membership \pi_1 &p &r &cr).
              leibniz &e in &ka.
              ex (Order.Partial.Strict.Law.asymmetry &k &bk &lk &ka) quodlibet.
            }
            ipso (_ \disj ((_ \disj (_ \disj &cr)) \conj &ne)).
      * intro x.
        match &x with | e | w end.
        --
          modus aequans &il, (&e \disj _) |- ci.
          ipso (modus aequans &bm, (&ci \disj _)).
        --
          match &w with | d ne end.
          leibniz
            (Tree.Avl.Law.conversion.membership.case.recurrence &p &l (&bk \product &bv) &r &h)
            in &d.
          match &d with | cl | d' end.
          ++
            modus aequans &il, (_ \disj (&cl \conj &ne)) |- ci.
            ipso (modus aequans &bm, (&ci \disj _)).
          ++ ipso (modus aequans &bm, (_ \disj &d')).
    + let proof ek := modus aequans (Ordered.Law.comparison.equality.specification &k &bk), &c.
      leibniz (symm &ek) in &below, &above |- *.
      divide et impera.
      * intro x.
        leibniz
          (Tree.Avl.Law.conversion.membership.case.recurrence &p &l (&k \product &v) &r &h)
          in &x.
        match &x with | cl | x' end.
        --
          lemma ne : \neg (\pi_1 &p = &k).
          {
            intro e.
            let proof kl
              := &below (\pi_1 &p)
                  (Tree.Avl.Law.mapping.preservation.membership \pi_1 &p &l &cl).
            leibniz &e in &kl.
            ex (Ordered.irreflexivity &k &kl) quodlibet.
          }
          ipso (_ \disj ((&cl \disj _) \conj &ne)).
        --
          match &x' with | e | cr end.
          ++ disj &e, _.
          ++
            lemma ne : \neg (\pi_1 &p = &k).
            {
              intro e.
              let proof ka
                := &above (\pi_1 &p)
                    (Tree.Avl.Law.mapping.preservation.membership \pi_1 &p &r &cr).
              leibniz &e in &ka.
              ex (Ordered.irreflexivity &k &ka) quodlibet.
            }
            ipso (_ \disj ((_ \disj (_ \disj &cr)) \conj &ne)).
      * intro x.
        match &x with | e | w end.
        -- ipso (_ \disj (&e \disj _)).
        --
          match &w with | d ne end.
          leibniz
            (Tree.Avl.Law.conversion.membership.case.recurrence &p &l (&k \product &bv) &r &h)
            in &d.
          match &d with | cl | d' end.
          ++ disj &cl, _.
          ++
            match &d' with | eb | cr end.
            ** ex (&ne (congru \pi_1, &eb)) quodlibet.
            ** ipso (_ \disj (_ \disj &cr)).
    + let proof gk
        := modus aequans (Ordered.Law.comparison.strict.transposition.specification &k &bk), &c.
      let proof ir := &IHr &or.
      let proof bm
        := Tree.Avl.Law.balancing.membership &l (&bk \product &bv) (insert &k &v &r) &p.
      unfold Tree.Avl.node in &bm.
      divide et impera.
      * intro x.
        modus aequans &bm, &x |- y.
        leibniz
          (Tree.Avl.Law.conversion.membership.case.recurrence
            &p &l (&bk \product &bv) (insert &k &v &r)
            (\increment \max (Tree.Avl.height &l) (Tree.Avl.height (insert &k &v &r))))
          in &y.
        match &y with | cl | y' end.
        --
          lemma ne : \neg (\pi_1 &p = &k).
          {
            intro e.
            let proof kl
              := &below (\pi_1 &p)
                  (Tree.Avl.Law.mapping.preservation.membership \pi_1 &p &l &cl).
            leibniz &e in &kl.
            ex (Order.Partial.Strict.Law.asymmetry &bk &k &gk &kl) quodlibet.
          }
          ipso (_ \disj ((&cl \disj _) \conj &ne)).
        --
          match &y' with | eb | ci end.
          ++
            lemma ne : \neg (\pi_1 &p = &k).
            {
              intro e.
              leibniz &eb in &e.
              simpl &e.
              leibniz &e in &gk.
              ex (Ordered.irreflexivity &k &gk) quodlibet.
            }
            ipso (_ \disj ((_ \disj (&eb \disj _)) \conj &ne)).
          ++
            modus aequans &ir, &ci |- z.
            match &z with | e | w end.
            ** disj &e, _.
            **
              match &w with | cr ne end.
              ipso (_ \disj ((_ \disj (_ \disj &cr)) \conj &ne)).
      * intro x.
        match &x with | e | w end.
        --
          modus aequans &ir, (&e \disj _) |- ci.
          ipso (modus aequans &bm, (_ \disj (_ \disj &ci))).
        --
          match &w with | d ne end.
          leibniz
            (Tree.Avl.Law.conversion.membership.case.recurrence &p &l (&bk \product &bv) &r &h)
            in &d.
          match &d with | cl | d' end.
          ++ ipso (modus aequans &bm, (&cl \disj _)).
          ++
            match &d' with | eb | cr end.
            ** ipso (modus aequans &bm, (_ \disj (&eb \disj _))).
            **
              modus aequans &ir, (_ \disj (&cr \conj &ne)) |- ci.
              ipso (modus aequans &bm, (_ \disj (_ \disj &ci))).
Qed.

End insertion. (* Map.Avl.Law.tree.insertion *)

Module removal. (* Map.Avl.Law.tree.removal *)

(* Map.Avl.Law.tree.removal.projection *)
Theorem projection
  : \forall {K : \Universe} {V : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
    (k : K)
      (t : Tree.Avl (K \Product V)),
      Tree.Avl.map \pi_1 (remove k t) = Tree.Avl.remove k (Tree.Avl.map \pi_1 t).
Proof.
  intros K V E R O k t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) h end by Tree.Avl.induction;
    try? [quod idem est].
  simpl.
  match (&k <=> (\pi_1 &b)) with | Less | Equal | Greater end.
  - leibniz
      -> (Tree.Avl.Law.mapping.commutation.balancing \pi_1 (remove &k &l) &b &r),
      -> &IHl
      in |- *.
    quod idem est.
  - ipso (Tree.Avl.Law.mapping.commutation.joining \pi_1 &l &r).
  - leibniz
      -> (Tree.Avl.Law.mapping.commutation.balancing \pi_1 &l &b (remove &k &r)),
      -> &IHr
      in |- *.
    quod idem est.
Qed.

(* Map.Avl.Law.tree.removal.validity *)
Theorem validity
  : \forall {K : \Universe} {V : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (k : K) (t : Tree.Avl (K \Product V)),
        Assert (Tree.Avl.test.valid (Tree.Avl.map \pi_1 t)) ->
        Assert (Tree.Avl.test.valid (Tree.Avl.map \pi_1 (remove k t))).
Proof.
  intros K V E R O k t p.
  leibniz (tree.removal.projection &k &t) in |- *.
  let proof parts
    := Biconditional.Law.forward.elimination
        (Tree.Avl.Law.validity.reflection (Tree.Avl.map \pi_1 &t)) &p.
  match &parts with | m rest end.
  match &rest with | b o end.
  let proof facto
    := Biconditional.Law.backward.elimination
        (Tree.Avl.Law.validity.reflection (Tree.Avl.remove &k (Tree.Avl.map \pi_1 &t)))
        ((Tree.Avl.Law.removal.preservation.measurement &k (Tree.Avl.map \pi_1 &t) &m) \conj
          ((Tree.Avl.Law.removal.preservation.balance &k (Tree.Avl.map \pi_1 &t) &m &b) \conj
            (Tree.Avl.Law.removal.preservation.order &k (Tree.Avl.map \pi_1 &t) &o))).
  ipso facto.
Qed.

(* When the keys are ordered, the pairs after [remove] are those before at other keys. *)
(* Map.Avl.Law.tree.removal.membership *)
Theorem membership
  : \forall {K : \Universe} {V : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (k : K) (t : Tree.Avl (K \Product V)) (p : K \Product V),
        Tree.Avl.Ordered R (Tree.Avl.map \pi_1 t) ->
        (p \in ((remove k t) \into Tree.Binary (K \Product V))
          \Biconditional p \in (t \into Tree.Binary (K \Product V))
            \Conjunction (\neg (\pi_1 p = k))).
Proof.
  intros K V E R O k t p.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) h end by Tree.Avl.induction.
  - intro o.
    simpl.
    divide et impera.
    + quod est absurdum.
    + intro w.
      match &w with | f _ end.
      ex &f quodlibet.
  - intro o.
    match &b with | introduction bk bv end.
    let proof o0 := simpl &o.
    unfold Tree.Avl.Ordered in &o0.
    simpl &o0.
    match &o0 with | al rest end.
    match &rest with | ar rest' end.
    match &rest' with | ol or end.
    modus aequans (Tree.Binary.Law.quantification.all.specification _ _), &al |- below.
    modus aequans (Tree.Binary.Law.quantification.all.specification _ _), &ar |- above.
    simpl.
    match (&k <=> &bk) with | Less | Equal | Greater end |- c.
    + let proof lk := modus aequans (Ordered.Law.comparison.strict.specification &k &bk), &c.
      let proof il := &IHl &ol.
      let proof bm
        := Tree.Avl.Law.balancing.membership (remove &k &l) (&bk \product &bv) &r &p.
      unfold Tree.Avl.node in &bm.
      divide et impera.
      * intro x.
        modus aequans &bm, &x |- y.
        leibniz
          (Tree.Avl.Law.conversion.membership.case.recurrence
            &p (remove &k &l) (&bk \product &bv) &r
            (\increment \max (Tree.Avl.height (remove &k &l)) (Tree.Avl.height &r)))
          in &y.
        match &y with | ci | y' end.
        --
          modus aequans &il, &ci |- z.
          match &z with | cl ne end.
          ipso ((&cl \disj _) \conj &ne).
        --
          match &y' with | eb | cr end.
          ++
            lemma ne : \neg (\pi_1 &p = &k).
            {
              intro e.
              leibniz &eb in &e.
              simpl &e.
              leibniz &e in &lk.
              ex (Ordered.irreflexivity &k &lk) quodlibet.
            }
            ipso ((_ \disj (&eb \disj _)) \conj &ne).
          ++
            lemma ne : \neg (\pi_1 &p = &k).
            {
              intro e.
              let proof ka
                := &above (\pi_1 &p)
                    (Tree.Avl.Law.mapping.preservation.membership \pi_1 &p &r &cr).
              leibniz &e in &ka.
              ex (Order.Partial.Strict.Law.asymmetry &k &bk &lk &ka) quodlibet.
            }
            ipso ((_ \disj (_ \disj &cr)) \conj &ne).
      * intro x.
        match &x with | d ne end.
        leibniz
          (Tree.Avl.Law.conversion.membership.case.recurrence &p &l (&bk \product &bv) &r &h)
          in &d.
        match &d with | cl | d' end.
        --
          modus aequans &il, (&cl \conj &ne) |- ci.
          ipso (modus aequans &bm, (&ci \disj _)).
        -- ipso (modus aequans &bm, (_ \disj &d')).
    + let proof ek := modus aequans (Ordered.Law.comparison.equality.specification &k &bk), &c.
      leibniz (symm &ek) in &below, &above |- *.
      let proof jm := Tree.Avl.Law.joining.membership &l &r &p.
      divide et impera.
      * intro x.
        modus aequans &jm, &x |- y.
        match &y with | cl | cr end.
        --
          lemma ne : \neg (\pi_1 &p = &k).
          {
            intro e.
            let proof kl
              := &below (\pi_1 &p)
                  (Tree.Avl.Law.mapping.preservation.membership \pi_1 &p &l &cl).
            leibniz &e in &kl.
            ex (Ordered.irreflexivity &k &kl) quodlibet.
          }
          ipso ((&cl \disj _) \conj &ne).
        --
          lemma ne : \neg (\pi_1 &p = &k).
          {
            intro e.
            let proof ka
              := &above (\pi_1 &p)
                  (Tree.Avl.Law.mapping.preservation.membership \pi_1 &p &r &cr).
            leibniz &e in &ka.
            ex (Ordered.irreflexivity &k &ka) quodlibet.
          }
          ipso ((_ \disj (_ \disj &cr)) \conj &ne).
      * intro x.
        match &x with | d ne end.
        leibniz
          (Tree.Avl.Law.conversion.membership.case.recurrence &p &l (&k \product &bv) &r &h)
          in &d.
        match &d with | cl | d' end.
        -- ipso (modus aequans &jm, (&cl \disj _)).
        --
          match &d' with | eb | cr end.
          ++ ex (&ne (congru \pi_1, &eb)) quodlibet.
          ++ ipso (modus aequans &jm, (_ \disj &cr)).
    + let proof gk
        := modus aequans (Ordered.Law.comparison.strict.transposition.specification &k &bk), &c.
      let proof ir := &IHr &or.
      let proof bm
        := Tree.Avl.Law.balancing.membership &l (&bk \product &bv) (remove &k &r) &p.
      unfold Tree.Avl.node in &bm.
      divide et impera.
      * intro x.
        modus aequans &bm, &x |- y.
        leibniz
          (Tree.Avl.Law.conversion.membership.case.recurrence
            &p &l (&bk \product &bv) (remove &k &r)
            (\increment \max (Tree.Avl.height &l) (Tree.Avl.height (remove &k &r))))
          in &y.
        match &y with | cl | y' end.
        --
          lemma ne : \neg (\pi_1 &p = &k).
          {
            intro e.
            let proof kl
              := &below (\pi_1 &p)
                  (Tree.Avl.Law.mapping.preservation.membership \pi_1 &p &l &cl).
            leibniz &e in &kl.
            ex (Order.Partial.Strict.Law.asymmetry &bk &k &gk &kl) quodlibet.
          }
          ipso ((&cl \disj _) \conj &ne).
        --
          match &y' with | eb | ci end.
          ++
            lemma ne : \neg (\pi_1 &p = &k).
            {
              intro e.
              leibniz &eb in &e.
              simpl &e.
              leibniz &e in &gk.
              ex (Ordered.irreflexivity &k &gk) quodlibet.
            }
            ipso ((_ \disj (&eb \disj _)) \conj &ne).
          ++
            modus aequans &ir, &ci |- z.
            match &z with | cr ne end.
            ipso ((_ \disj (_ \disj &cr)) \conj &ne).
      * intro x.
        match &x with | d ne end.
        leibniz
          (Tree.Avl.Law.conversion.membership.case.recurrence &p &l (&bk \product &bv) &r &h)
          in &d.
        match &d with | cl | d' end.
        -- ipso (modus aequans &bm, (&cl \disj _)).
        --
          match &d' with | eb | cr end.
          ++ ipso (modus aequans &bm, (_ \disj (&eb \disj _))).
          ++
            modus aequans &ir, (&cr \conj &ne) |- ci.
            ipso (modus aequans &bm, (_ \disj (_ \disj &ci))).
Qed.

End removal. (* Map.Avl.Law.tree.removal *)

Module search. (* Map.Avl.Law.tree.search *)

(* When the keys are ordered, [find] finds [v] at [k] exactly when the pair is in [t]. *)
(* Map.Avl.Law.tree.search.specification *)
Theorem specification
  : \forall {K : \Universe} {V : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (k : K) (v : V) (t : Tree.Avl (K \Product V)),
        Tree.Avl.Ordered R (Tree.Avl.map \pi_1 t) ->
        (find k t = Some v
          \Biconditional (k \product v) \in (t \into Tree.Binary (K \Product V))).
Proof.
  intros K V E R O k v t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) h end by Tree.Avl.induction.
  - intro o.
    simpl.
    divide et impera.
    + quod est absurdum.
    + intro c.
      ex &c quodlibet.
  - intro o.
    match &b with | introduction bk bv end.
    let proof o0 := simpl &o.
    unfold Tree.Avl.Ordered in &o0.
    simpl &o0.
    match &o0 with | al rest end.
    match &rest with | ar rest' end.
    match &rest' with | ol or end.
    simpl.
    match (&k <=> &bk) with | Less | Equal | Greater end |- c.
    + modus aequans (Tree.Binary.Law.quantification.all.specification _ _), &ar |- above.
      let proof lk := modus aequans (Ordered.Law.comparison.strict.specification &k &bk), &c.
      divide et impera.
      * intro e.
        ipso ((modus aequans (&IHl &ol), &e) \disj _).
      * intro d.
        leibniz
          (Tree.Avl.Law.conversion.membership.case.recurrence
            (&k \product &v) &l (&bk \product &bv) &r &h)
          in &d.
        match &d with | cl | d' end.
        -- ipso (modus aequans (&IHl &ol), &cl).
        --
          match &d' with | eb | cr end.
          ++
            let proof ek
              : &k = &bk
              := congru \pi_1, &eb.
            leibniz &ek in &lk.
            ex (Ordered.irreflexivity &bk &lk) quodlibet.
          ++
            let proof gk
              := &above &k
                  (Tree.Avl.Law.mapping.preservation.membership
                    \pi_1 (&k \product &v) &r &cr).
            ex (Order.Partial.Strict.Law.asymmetry &k &bk &lk &gk) quodlibet.
    + let proof ek := modus aequans (Ordered.Law.comparison.equality.specification &k &bk), &c.
      leibniz (symm &ek) in &al, &ar |- *.
      modus aequans (Tree.Binary.Law.quantification.all.specification _ _), &al |- below.
      modus aequans (Tree.Binary.Law.quantification.all.specification _ _), &ar |- above.
      divide et impera.
      * intro s.
        let proof ev := Option.Law.some.injectivity &s.
        leibniz &ev in |- *.
        ipso (_ \disj ((Identity.reflexivity _) \disj _)).
      * intro d.
        leibniz
          (Tree.Avl.Law.conversion.membership.case.recurrence
            (&k \product &v) &l (&k \product &bv) &r &h)
          in &d.
        match &d with | cl | d' end.
        --
          let proof lk
          := &below &k
              (Tree.Avl.Law.mapping.preservation.membership
                \pi_1 (&k \product &v) &l &cl).
          ex (Ordered.irreflexivity &k &lk) quodlibet.
        --
          match &d' with | eb | cr end.
          ++
            let proof ev
              : &v = &bv
              := congru \pi_2, &eb.
            leibniz &ev in |- *.
            quod idem est.
          ++
            let proof gk
              := &above &k
                  (Tree.Avl.Law.mapping.preservation.membership
                    \pi_1 (&k \product &v) &r &cr).
            ex (Ordered.irreflexivity &k &gk) quodlibet.
    + modus aequans (Tree.Binary.Law.quantification.all.specification _ _), &al |- below.
      let proof gk
        := modus aequans (Ordered.Law.comparison.strict.transposition.specification &k &bk), &c.
      divide et impera.
      * intro e.
        ipso (_ \disj (_ \disj (modus aequans (&IHr &or), &e))).
      * intro d.
        leibniz
          (Tree.Avl.Law.conversion.membership.case.recurrence
            (&k \product &v) &l (&bk \product &bv) &r &h)
          in &d.
        match &d with | cl | d' end.
        --
          let proof lk
          := &below &k
              (Tree.Avl.Law.mapping.preservation.membership
                \pi_1 (&k \product &v) &l &cl).
          ex (Order.Partial.Strict.Law.asymmetry &bk &k &gk &lk) quodlibet.
        --
          match &d' with | eb | cr end.
          ++
            let proof ek
              : &k = &bk
              := congru \pi_1, &eb.
            leibniz &ek in &gk.
            ex (Ordered.irreflexivity &bk &gk) quodlibet.
          ++ ipso (modus aequans (&IHr &or), &cr).
Qed.

End search. (* Map.Avl.Law.tree.search *)

Module mapping. (* Map.Avl.Law.tree.mapping *)

(* A function applied to the values leaves the keys as they are. *)
(* Map.Avl.Law.tree.mapping.projection *)
Theorem projection
  : \forall {K : \Universe} {V : \Universe} {W : \Universe} (f : V -> W)
    (t : Tree.Avl (K \Product V)),
      Tree.Avl.map \pi_1 (Tree.Avl.map (Product.map.second f) t) = Tree.Avl.map \pi_1 t.
Proof.
  intros K V W f t.
  lemma same
    : \forall (p : &K \Product &V), \pi_1 (Product.map.second &f p) = \pi_1 p.
  {
    intro p.
    match &p with | introduction a b end.
    quod idem est.
  }
  leibniz (Tree.Avl.Law.mapping.composition (Product.map.second &f) \pi_1 &t) in |- *.
  let proof facto
    := Tree.Avl.Law.mapping.extensionality
        (\pi_1 \compose Product.map.second &f) \pi_1 &t
        &same.
  ipso facto.
Qed.

(* Map.Avl.Law.tree.mapping.validity *)
Theorem validity
  : \forall {K : \Universe} {V : \Universe} {W : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (f : V -> W)
      (t : Tree.Avl (K \Product V)),
      Assert (Tree.Avl.test.valid (Tree.Avl.map \pi_1 t)) ->
      Assert (Tree.Avl.test.valid (Tree.Avl.map \pi_1 (Tree.Avl.map (Product.map.second f) t))).
Proof.
  intros K V W E R O f t p.
  leibniz (tree.mapping.projection &f &t) in |- *.
  ipso &p.
Qed.

End mapping. (* Map.Avl.Law.tree.mapping *)

Module restriction. (* Map.Avl.Law.tree.restriction *)

(* The cut at the inferior end [b] keeps the pairs of [u] whose key [b] admits, and keeps the
 * keys ordered, measured and balanced.
 *)
(* Map.Avl.Law.tree.restriction.inferior_cut *)
#[local]
Lemma inferior_cut
  : \forall {K : \Universe} {V : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (b : Interval.Endpoint K) (u : Tree.Avl (K \Product V)) (w : Tree.Avl (K \Product V)),
        Tree.Avl.Ordered R (Tree.Avl.map \pi_1 u) ->
        w = match b with
            | Interval.Endpoint.Closed a        =>
                match Tree.Avl.split \pi_1 a u with
                | _ \product (None \product s)     => s
                | _ \product ((Some q) \product s) =>
                    insert (\pi_1 q) (\pi_2 q) s
                end
            | Interval.Endpoint.Open (Finite a) =>
                \pi_2 (\pi_2 (Tree.Avl.split \pi_1 a u))
            | Interval.Endpoint.Open \ninf      => u
            | Interval.Endpoint.Open \pinf      => Tree.Avl.Leaf
            end ->
        Tree.Avl.Ordered R (Tree.Avl.map \pi_1 w)
        \Conjunction (Tree.Avl.Measured (Tree.Avl.map \pi_1 u)
                      -> Tree.Avl.Balanced (Tree.Avl.map \pi_1 u)
                      -> Tree.Avl.Measured (Tree.Avl.map \pi_1 w)
                        \Conjunction Tree.Avl.Balanced (Tree.Avl.map \pi_1 w))
        \Conjunction (\forall (p : K \Product V),
                        p \in (w \into Tree.Binary (K \Product V))
                        \Biconditional p \in (u \into Tree.Binary (K \Product V))
                            \Conjunction Interval.Endpoint.Inferior R b (\pi_1 p)).
Proof.
  intros K V E R O b u w o e.
  leibniz &e in |- *.
  match &b with | Closed a | Open z end.
  - lemma comm
      : Tree.Avl.split (\identity) &a (Tree.Avl.map \pi_1 &u)
        = Product.map (Tree.Avl.map \pi_1)
            (Product.map ((\map) \pi_1) (Tree.Avl.map \pi_1))
            (Tree.Avl.split \pi_1 &a &u).
    {
      let proof facto
        := Tree.Avl.Law.mapping.commutation.splitting
            (\identity) \pi_1 &a &u.
      ipso facto.
    }
    let proof so := Tree.Avl.Law.splitting.preservation.order \pi_1 &a &u &o.
    let proof sa
      := \fun (p : &K \Product &V) . Tree.Avl.Law.splitting.above \pi_1 &a &u p &o.
    let proof sm
      := \fun (q : &K \Product &V) . Tree.Avl.Law.splitting.middle \pi_1 &a &u q &o.
    match (Tree.Avl.split \pi_1 &a &u) with | introduction s1 rest end.
    match &rest with | introduction mid s2 end.
    simpl &comm, &so, &sa, &sm.
    match &so with | o1 o2 end.
    lemma shape
      : Tree.Avl.Measured (Tree.Avl.map \pi_1 &u)
        -> Tree.Avl.Balanced (Tree.Avl.map \pi_1 &u)
        -> Tree.Avl.Measured (Tree.Avl.map \pi_1 &s2)
          \Conjunction Tree.Avl.Balanced (Tree.Avl.map \pi_1 &s2).
    {
      intros mu bu.
      let proof sm'
        := Tree.Avl.Law.splitting.preservation.measurement
            (\identity) &a (Tree.Avl.map \pi_1 &u) &mu.
      let proof sb'
        := Tree.Avl.Law.splitting.preservation.balance
            (\identity) &a (Tree.Avl.map \pi_1 &u) &mu &bu.
      leibniz &comm in &sm', &sb'.
      simpl &sm', &sb'.
      match &sm' with | m1 m2 end.
      match &sb' with | b1 b2 end.
      conj &m2, &b2.
    }
    match &mid with | None | Some q end.
    + simpl.
      lemma members
        : \forall (p : &K \Product &V),
            p \in (&s2 \into Tree.Binary (&K \Product &V))
            \Biconditional p \in (&u \into Tree.Binary (&K \Product &V))
                \Conjunction Interval.Endpoint.Inferior &R (Interval.Endpoint.Closed &a)
                              (\pi_1 p).
      {
        intro p.
        let proof closed
          := Interval.Endpoint.Law.inferiority.closed.specification &a (\pi_1 &p).
        divide et impera.
        - intro m.
          modus aequans (&sa &p), &m |- d.
          match &d with | mu g end.
          lemma le : Closure.Reflexive &R &a (\pi_1 &p).
          {
            unfold Closure.Reflexive in |- *.
            disj _, &g.
          }
          ipso (&mu \conj (modus aequans &closed, &le)).
        - intro d.
          match &d with | mu inf end.
          modus aequans &closed, &inf |- le.
          unfold Closure.Reflexive in &le.
          match &le with | f | g end.
          + let proof none := modus aequans (&sm &p), (&mu \conj (symm &f)).
            ex &none quodlibet.
          + ipso (modus aequans (&sa &p), (&mu \conj &g)).
      }
      ipso (&o2 \conj (&shape \conj &members)).
    + match &q with | introduction kq vq end.
      simpl.
      modus aequans
        (&sm (&kq \product &vq)), (refl (Some (&kq \product &vq)))
        |- dq.
      match &dq with | qu qa end.
      simpl &qa.
      lemma ordered
        : Tree.Avl.Ordered &R (Tree.Avl.map \pi_1 (insert &kq &vq &s2)).
      {
        leibniz (tree.insertion.projection &kq &vq &s2) in |- *.
        let proof facto
          := Tree.Avl.Law.insertion.preservation.order &kq (Tree.Avl.map \pi_1 &s2) &o2.
        ipso facto.
      }
      lemma shape'
        : Tree.Avl.Measured (Tree.Avl.map \pi_1 &u)
          -> Tree.Avl.Balanced (Tree.Avl.map \pi_1 &u)
          -> Tree.Avl.Measured (Tree.Avl.map \pi_1 (insert &kq &vq &s2))
            \Conjunction Tree.Avl.Balanced (Tree.Avl.map \pi_1 (insert &kq &vq &s2)).
      {
        intros mu bu.
        match (&shape &mu &bu) with | m2 b2 end.
        leibniz (tree.insertion.projection &kq &vq &s2) in |- *.
        let proof m2'
          := Tree.Avl.Law.insertion.preservation.measurement
              &kq (Tree.Avl.map \pi_1 &s2) &m2.
        let proof b2'
          := Tree.Avl.Law.insertion.preservation.balance
              &kq (Tree.Avl.map \pi_1 &s2) &m2 &b2.
        conj &m2', &b2'.
      }
      lemma members
        : \forall (p : &K \Product &V),
            p \in ((insert &kq &vq &s2) \into Tree.Binary (&K \Product &V))
            \Biconditional p \in (&u \into Tree.Binary (&K \Product &V))
                \Conjunction Interval.Endpoint.Inferior &R (Interval.Endpoint.Closed &a)
                              (\pi_1 p).
      {
        intro p.
        let proof closed
          := Interval.Endpoint.Law.inferiority.closed.specification &a (\pi_1 &p).
        let proof im := tree.insertion.membership &kq &vq &s2 &p &o2.
        divide et impera.
        - intro m.
          modus aequans &im, &m |- d.
          match &d with | ep | d' end.
          + leibniz &ep in |- *.
            lemma le : Closure.Reflexive &R &a &kq.
            {
              unfold Closure.Reflexive in |- *.
              ipso ((symm &qa) \disj _).
            }
            let proof inf
              := modus aequans (Interval.Endpoint.Law.inferiority.closed.specification &a &kq), &le.
            conj &qu, &inf.
          + match &d' with | ms ne end.
            modus aequans (&sa &p), &ms |- d''.
            match &d'' with | mu g end.
            lemma le : Closure.Reflexive &R &a (\pi_1 &p).
            {
              unfold Closure.Reflexive in |- *.
              disj _, &g.
            }
            ipso (&mu \conj (modus aequans &closed, &le)).
        - intro d.
          match &d with | mu inf end.
          modus aequans &closed, &inf |- le.
          unfold Closure.Reflexive in &le.
          match &le with | f | g end.
          + let proof same := modus aequans (&sm &p), (&mu \conj (symm &f)).
            let proof qp := Option.Law.some.injectivity &same.
            let proof facto := Biconditional.Law.backward.elimination &im ((symm &qp) \disj _).
            ipso facto.
          + let proof ms := modus aequans (&sa &p), (&mu \conj &g).
            lemma ne : \neg (\pi_1 &p = &kq).
            {
              intro f.
              leibniz
                -> &f,
                -> &qa
                in &g.
              ex (Ordered.irreflexivity &a &g) quodlibet.
            }
            let proof facto
              := Biconditional.Law.backward.elimination &im (_ \disj (&ms \conj &ne)).
            ipso facto.
      }
      ipso (&ordered \conj (&shape' \conj &members)).
  - match &z with | NegativeInfinity | Finite a | PositiveInfinity end.
      + lemma members
        : \forall (p : &K \Product &V),
            p \in (&u \into Tree.Binary (&K \Product &V))
            \Biconditional p \in (&u \into Tree.Binary (&K \Product &V))
                \Conjunction Interval.Endpoint.Inferior R (Interval.Endpoint.Open \ninf)
                              (\pi_1 p).
      {
        intro p.
        divide et impera.
        - intro m.
          let proof inf
            := Interval.Endpoint.Law.inferiority.negative.universality &R (\pi_1 &p).
          conj &m, &inf.
        - intro d.
          match &d with | m inf end.
          ipso &m.
      }
      lemma shape
        : Tree.Avl.Measured (Tree.Avl.map \pi_1 &u)
          -> Tree.Avl.Balanced (Tree.Avl.map \pi_1 &u)
          -> Tree.Avl.Measured (Tree.Avl.map \pi_1 &u)
            \Conjunction Tree.Avl.Balanced (Tree.Avl.map \pi_1 &u).
      {
        intros mu bu.
        conj &mu, &bu.
      }
      ipso (&o \conj (&shape \conj &members)).
      + lemma comm
        : Tree.Avl.split (\identity) &a (Tree.Avl.map \pi_1 &u)
          = Product.map (Tree.Avl.map \pi_1)
              (Product.map ((\map) \pi_1) (Tree.Avl.map \pi_1))
              (Tree.Avl.split \pi_1 &a &u).
      {
        let proof facto
          := Tree.Avl.Law.mapping.commutation.splitting
              (\identity) \pi_1 &a &u.
        ipso facto.
      }
      let proof so := Tree.Avl.Law.splitting.preservation.order \pi_1 &a &u &o.
      let proof sa
        := \fun (p : &K \Product &V) . Tree.Avl.Law.splitting.above \pi_1 &a &u p &o.
      match (Tree.Avl.split \pi_1 &a &u) with | introduction s1 rest end.
      match &rest with | introduction mid s2 end.
      simpl &comm, &so, &sa |- *.
      match &so with | o1 o2 end.
      lemma shape
        : Tree.Avl.Measured (Tree.Avl.map \pi_1 &u)
          -> Tree.Avl.Balanced (Tree.Avl.map \pi_1 &u)
          -> Tree.Avl.Measured (Tree.Avl.map \pi_1 &s2)
            \Conjunction Tree.Avl.Balanced (Tree.Avl.map \pi_1 &s2).
      {
        intros mu bu.
        let proof sm'
          := Tree.Avl.Law.splitting.preservation.measurement
              (\identity) &a (Tree.Avl.map \pi_1 &u) &mu.
        let proof sb'
          := Tree.Avl.Law.splitting.preservation.balance
              (\identity) &a (Tree.Avl.map \pi_1 &u) &mu &bu.
        leibniz &comm in &sm', &sb'.
        simpl &sm', &sb'.
        match &sm' with | m1 m2 end.
        match &sb' with | b1 b2 end.
        conj &m2, &b2.
      }
      lemma members
        : \forall (p : &K \Product &V),
            p \in (&s2 \into Tree.Binary (&K \Product &V))
            \Biconditional p \in (&u \into Tree.Binary (&K \Product &V))
                \Conjunction Interval.Endpoint.Inferior &R (Interval.Endpoint.Open (Finite &a))
                              (\pi_1 p).
      {
        intro p.
        let proof open
          := Interval.Endpoint.Law.inferiority.open.specification &R &a (\pi_1 &p).
        divide et impera.
        - intro m.
          modus aequans (&sa &p), &m |- d.
          match &d with | mu g end.
          ipso (&mu \conj (modus aequans &open, &g)).
        - intro d.
          match &d with | mu inf end.
          let proof facto := modus aequans (&sa &p), (&mu \conj (modus aequans &open, &inf)).
          ipso facto.
      }
      ipso (&o2 \conj (&shape \conj &members)).
    + lemma members
        : \forall (p : &K \Product &V),
            p \in ((@Tree.Avl.Leaf (&K \Product &V)) \into Tree.Binary (&K \Product &V))
            \Biconditional p \in (&u \into Tree.Binary (&K \Product &V))
                \Conjunction Interval.Endpoint.Inferior R (Interval.Endpoint.Open \pinf)
                              (\pi_1 p).
      {
        intro p.
        divide et impera.
        - quod est absurdum.
        - intro d.
          match &d with | m inf end.
          let proof none
            := Interval.Endpoint.Law.inferiority.positive.exclusion &R (\pi_1 &p).
          ex (&none &inf) quodlibet.
      }
      lemma shape
        : Tree.Avl.Measured (Tree.Avl.map \pi_1 &u)
          -> Tree.Avl.Balanced (Tree.Avl.map \pi_1 &u)
          -> Tree.Avl.Measured (Tree.Avl.map \pi_1 (@Tree.Avl.Leaf (&K \Product &V)))
            \Conjunction Tree.Avl.Balanced (Tree.Avl.map \pi_1 (@Tree.Avl.Leaf (&K \Product &V))).
      {
        intros mu bu.
        conj \verum, \verum.
      }
      ipso (\verum \conj (&shape \conj &members)).
Qed.

(* The cut at the superior end [b] keeps the pairs of [u] whose key [b] admits, and keeps the
 * keys ordered, measured and balanced.
 *)
(* Map.Avl.Law.tree.restriction.superior_cut *)
#[local]
Lemma superior_cut
  : \forall {K : \Universe} {V : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (b : Interval.Endpoint K) (u : Tree.Avl (K \Product V)) (w : Tree.Avl (K \Product V)),
        Tree.Avl.Ordered R (Tree.Avl.map \pi_1 u) ->
        w = match b with
            | Interval.Endpoint.Closed c        =>
                match Tree.Avl.split \pi_1 c u with
                | s \product (None \product _)     => s
                | s \product ((Some q) \product _) =>
                    insert (\pi_1 q) (\pi_2 q) s
                end
            | Interval.Endpoint.Open (Finite c) =>
                \pi_1 (Tree.Avl.split \pi_1 c u)
            | Interval.Endpoint.Open \ninf      => Tree.Avl.Leaf
            | Interval.Endpoint.Open \pinf      => u
            end ->
        Tree.Avl.Ordered R (Tree.Avl.map \pi_1 w)
        \Conjunction (Tree.Avl.Measured (Tree.Avl.map \pi_1 u)
                      -> Tree.Avl.Balanced (Tree.Avl.map \pi_1 u)
                      -> Tree.Avl.Measured (Tree.Avl.map \pi_1 w)
                        \Conjunction Tree.Avl.Balanced (Tree.Avl.map \pi_1 w))
        \Conjunction (\forall (p : K \Product V),
                        p \in (w \into Tree.Binary (K \Product V))
                        \Biconditional p \in (u \into Tree.Binary (K \Product V))
                            \Conjunction Interval.Endpoint.Superior R b (\pi_1 p)).
Proof.
  intros K V E R O b u w o e.
  leibniz &e in |- *.
  match &b with | Closed c | Open z end.
  - lemma comm
      : Tree.Avl.split (\identity) &c (Tree.Avl.map \pi_1 &u)
        = Product.map (Tree.Avl.map \pi_1)
            (Product.map ((\map) \pi_1) (Tree.Avl.map \pi_1))
            (Tree.Avl.split \pi_1 &c &u).
    {
      let proof facto
        := Tree.Avl.Law.mapping.commutation.splitting
            (\identity) \pi_1 &c &u.
      ipso facto.
    }
    let proof so := Tree.Avl.Law.splitting.preservation.order \pi_1 &c &u &o.
    let proof sb
      := \fun (p : &K \Product &V) . Tree.Avl.Law.splitting.below \pi_1 &c &u p &o.
    let proof sm
      := \fun (q : &K \Product &V) . Tree.Avl.Law.splitting.middle \pi_1 &c &u q &o.
    match (Tree.Avl.split \pi_1 &c &u) with | introduction s1 rest end.
    match &rest with | introduction mid s2 end.
    simpl &comm, &so, &sb, &sm.
    match &so with | o1 o2 end.
    lemma shape
      : Tree.Avl.Measured (Tree.Avl.map \pi_1 &u)
        -> Tree.Avl.Balanced (Tree.Avl.map \pi_1 &u)
        -> Tree.Avl.Measured (Tree.Avl.map \pi_1 &s1)
          \Conjunction Tree.Avl.Balanced (Tree.Avl.map \pi_1 &s1).
    {
      intros mu bu.
      let proof sm'
        := Tree.Avl.Law.splitting.preservation.measurement
            (\identity) &c (Tree.Avl.map \pi_1 &u) &mu.
      let proof sb'
        := Tree.Avl.Law.splitting.preservation.balance
            (\identity) &c (Tree.Avl.map \pi_1 &u) &mu &bu.
      leibniz &comm in &sm', &sb'.
      simpl &sm', &sb'.
      match &sm' with | m1 m2 end.
      match &sb' with | b1 b2 end.
      conj &m1, &b1.
    }
    match &mid with | None | Some q end.
    + simpl.
      lemma members
        : \forall (p : &K \Product &V),
            p \in (&s1 \into Tree.Binary (&K \Product &V))
            \Biconditional p \in (&u \into Tree.Binary (&K \Product &V))
                \Conjunction Interval.Endpoint.Superior &R (Interval.Endpoint.Closed &c)
                              (\pi_1 p).
      {
        intro p.
        let proof closed
          := Interval.Endpoint.Law.superiority.closed.specification &c (\pi_1 &p).
        divide et impera.
        - intro m.
          modus aequans (&sb &p), &m |- d.
          match &d with | mu g end.
          lemma le : Closure.Reflexive &R (\pi_1 &p) &c.
          {
            unfold Closure.Reflexive in |- *.
            disj _, &g.
          }
          ipso (&mu \conj (modus aequans &closed, &le)).
        - intro d.
          match &d with | mu sup end.
          modus aequans &closed, &sup |- le.
          unfold Closure.Reflexive in &le.
          match &le with | f | g end.
          + let proof none := modus aequans (&sm &p), (&mu \conj &f).
            ex &none quodlibet.
          + ipso (modus aequans (&sb &p), (&mu \conj &g)).
      }
      ipso (&o1 \conj (&shape \conj &members)).
    + match &q with | introduction kq vq end.
      simpl.
      modus aequans
        (&sm (&kq \product &vq)), (refl (Some (&kq \product &vq)))
        |- dq.
      match &dq with | qu qa end.
      simpl &qa.
      lemma ordered
        : Tree.Avl.Ordered &R (Tree.Avl.map \pi_1 (insert &kq &vq &s1)).
      {
        leibniz (tree.insertion.projection &kq &vq &s1) in |- *.
        let proof facto
          := Tree.Avl.Law.insertion.preservation.order &kq (Tree.Avl.map \pi_1 &s1) &o1.
        ipso facto.
      }
      lemma shape'
        : Tree.Avl.Measured (Tree.Avl.map \pi_1 &u)
          -> Tree.Avl.Balanced (Tree.Avl.map \pi_1 &u)
          -> Tree.Avl.Measured (Tree.Avl.map \pi_1 (insert &kq &vq &s1))
            \Conjunction Tree.Avl.Balanced (Tree.Avl.map \pi_1 (insert &kq &vq &s1)).
      {
        intros mu bu.
        match (&shape &mu &bu) with | m1 b1 end.
        leibniz (tree.insertion.projection &kq &vq &s1) in |- *.
        let proof m1'
          := Tree.Avl.Law.insertion.preservation.measurement
              &kq (Tree.Avl.map \pi_1 &s1) &m1.
        let proof b1'
          := Tree.Avl.Law.insertion.preservation.balance
              &kq (Tree.Avl.map \pi_1 &s1) &m1 &b1.
        conj &m1', &b1'.
      }
      lemma members
        : \forall (p : &K \Product &V),
            p \in ((insert &kq &vq &s1) \into Tree.Binary (&K \Product &V))
            \Biconditional p \in (&u \into Tree.Binary (&K \Product &V))
                \Conjunction Interval.Endpoint.Superior &R (Interval.Endpoint.Closed &c)
                              (\pi_1 p).
      {
        intro p.
        let proof closed
          := Interval.Endpoint.Law.superiority.closed.specification &c (\pi_1 &p).
        let proof im := tree.insertion.membership &kq &vq &s1 &p &o1.
        divide et impera.
        - intro m.
          modus aequans &im, &m |- d.
          match &d with | ep | d' end.
          + leibniz &ep in |- *.
            lemma le : Closure.Reflexive &R &kq &c.
            {
              unfold Closure.Reflexive in |- *.
              disj &qa, _.
            }
            let proof sup
              := modus aequans (Interval.Endpoint.Law.superiority.closed.specification &c &kq), &le.
            conj &qu, &sup.
          + match &d' with | ms ne end.
            modus aequans (&sb &p), &ms |- d''.
            match &d'' with | mu g end.
            lemma le : Closure.Reflexive &R (\pi_1 &p) &c.
            {
              unfold Closure.Reflexive in |- *.
              disj _, &g.
            }
            ipso (&mu \conj (modus aequans &closed, &le)).
        - intro d.
          match &d with | mu sup end.
          modus aequans &closed, &sup |- le.
          unfold Closure.Reflexive in &le.
          match &le with | f | g end.
          + let proof same := modus aequans (&sm &p), (&mu \conj &f).
            let proof qp := Option.Law.some.injectivity &same.
            let proof facto := Biconditional.Law.backward.elimination &im ((symm &qp) \disj _).
            ipso facto.
          + let proof ms := modus aequans (&sb &p), (&mu \conj &g).
            lemma ne : \neg (\pi_1 &p = &kq).
            {
              intro f.
              leibniz
                -> &f,
                -> &qa
                in &g.
              ex (Ordered.irreflexivity &c &g) quodlibet.
            }
            let proof facto
              := Biconditional.Law.backward.elimination &im (_ \disj (&ms \conj &ne)).
            ipso facto.
      }
      ipso (&ordered \conj (&shape' \conj &members)).
  - match &z with | NegativeInfinity | Finite c | PositiveInfinity end.
    + lemma members
        : \forall (p : &K \Product &V),
            p \in ((@Tree.Avl.Leaf (&K \Product &V)) \into Tree.Binary (&K \Product &V))
            \Biconditional p \in (&u \into Tree.Binary (&K \Product &V))
                \Conjunction Interval.Endpoint.Superior R (Interval.Endpoint.Open \ninf)
                              (\pi_1 p).
      {
        intro p.
        divide et impera.
        - quod est absurdum.
        - intro d.
          match &d with | m sup end.
          let proof none
            := Interval.Endpoint.Law.superiority.negative.exclusion &R (\pi_1 &p).
          ex (&none &sup) quodlibet.
      }
      lemma shape
        : Tree.Avl.Measured (Tree.Avl.map \pi_1 &u)
          -> Tree.Avl.Balanced (Tree.Avl.map \pi_1 &u)
          -> Tree.Avl.Measured (Tree.Avl.map \pi_1 (@Tree.Avl.Leaf (&K \Product &V)))
            \Conjunction Tree.Avl.Balanced (Tree.Avl.map \pi_1 (@Tree.Avl.Leaf (&K \Product &V))).
      {
        intros mu bu.
        conj \verum, \verum.
      }
      ipso (\verum \conj (&shape \conj &members)).
      + lemma comm
        : Tree.Avl.split (\identity) &c (Tree.Avl.map \pi_1 &u)
          = Product.map (Tree.Avl.map \pi_1)
              (Product.map ((\map) \pi_1) (Tree.Avl.map \pi_1))
              (Tree.Avl.split \pi_1 &c &u).
      {
        let proof facto
          := Tree.Avl.Law.mapping.commutation.splitting
              (\identity) \pi_1 &c &u.
        ipso facto.
      }
      let proof so := Tree.Avl.Law.splitting.preservation.order \pi_1 &c &u &o.
      let proof sb
        := \fun (p : &K \Product &V) . Tree.Avl.Law.splitting.below \pi_1 &c &u p &o.
      match (Tree.Avl.split \pi_1 &c &u) with | introduction s1 rest end.
      match &rest with | introduction mid s2 end.
      simpl &comm, &so, &sb |- *.
      match &so with | o1 o2 end.
      lemma shape
        : Tree.Avl.Measured (Tree.Avl.map \pi_1 &u)
          -> Tree.Avl.Balanced (Tree.Avl.map \pi_1 &u)
          -> Tree.Avl.Measured (Tree.Avl.map \pi_1 &s1)
            \Conjunction Tree.Avl.Balanced (Tree.Avl.map \pi_1 &s1).
      {
        intros mu bu.
        let proof sm'
          := Tree.Avl.Law.splitting.preservation.measurement
              (\identity) &c (Tree.Avl.map \pi_1 &u) &mu.
        let proof sb'
          := Tree.Avl.Law.splitting.preservation.balance
              (\identity) &c (Tree.Avl.map \pi_1 &u) &mu &bu.
        leibniz &comm in &sm', &sb'.
        simpl &sm', &sb'.
        match &sm' with | m1 m2 end.
        match &sb' with | b1 b2 end.
        conj &m1, &b1.
      }
      lemma members
        : \forall (p : &K \Product &V),
            p \in (&s1 \into Tree.Binary (&K \Product &V))
            \Biconditional p \in (&u \into Tree.Binary (&K \Product &V))
                \Conjunction Interval.Endpoint.Superior &R (Interval.Endpoint.Open (Finite &c))
                              (\pi_1 p).
      {
        intro p.
        let proof open
          := Interval.Endpoint.Law.superiority.open.specification &R &c (\pi_1 &p).
        divide et impera.
        - intro m.
          modus aequans (&sb &p), &m |- d.
          match &d with | mu g end.
          ipso (&mu \conj (modus aequans &open, &g)).
        - intro d.
          match &d with | mu sup end.
          let proof facto := modus aequans (&sb &p), (&mu \conj (modus aequans &open, &sup)).
          ipso facto.
      }
      ipso (&o1 \conj (&shape \conj &members)).
      + lemma members
        : \forall (p : &K \Product &V),
            p \in (&u \into Tree.Binary (&K \Product &V))
            \Biconditional p \in (&u \into Tree.Binary (&K \Product &V))
                \Conjunction Interval.Endpoint.Superior R (Interval.Endpoint.Open \pinf)
                              (\pi_1 p).
      {
        intro p.
        divide et impera.
        - intro m.
          let proof sup
            := Interval.Endpoint.Law.superiority.positive.universality &R (\pi_1 &p).
          conj &m, &sup.
        - intro d.
          match &d with | m sup end.
          ipso &m.
      }
      lemma shape
        : Tree.Avl.Measured (Tree.Avl.map \pi_1 &u)
          -> Tree.Avl.Balanced (Tree.Avl.map \pi_1 &u)
          -> Tree.Avl.Measured (Tree.Avl.map \pi_1 &u)
            \Conjunction Tree.Avl.Balanced (Tree.Avl.map \pi_1 &u).
      {
        intros mu bu.
        conj &mu, &bu.
      }
      ipso (&o \conj (&shape \conj &members)).
Qed.

(* The keys after [restrict] still pass [Tree.Avl.test.valid]. *)
(* Map.Avl.Law.tree.restriction.validity *)
Theorem validity
  : \forall {K : \Universe} {V : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (i : Interval K) (t : Tree.Avl (K \Product V)),
        Assert (Tree.Avl.test.valid (Tree.Avl.map \pi_1 t))
        -> Assert (Tree.Avl.test.valid (Tree.Avl.map \pi_1 (restrict i t))).
Proof.
  intros K V E R O i t p.
  let proof parts
    := Biconditional.Law.forward.elimination
        (Tree.Avl.Law.validity.reflection (Tree.Avl.map \pi_1 &t)) &p.
  match &parts with | m rest end.
  match &rest with | b o end.
  let proof lower := inferior_cut (Interval.inferior &i) &t _ &o (Identity.reflexivity _).
  match &lower with | o1 rest1 end.
  match &rest1 with | shape1 members1 end.
  match (&shape1 &m &b) with | m1 b1 end.
  let proof upper := superior_cut (Interval.superior &i) _ _ &o1 (Identity.reflexivity _).
  match &upper with | o2 rest2 end.
  match &rest2 with | shape2 members2 end.
  match (&shape2 &m1 &b1) with | m2 b2 end.
  let proof facto
    := Biconditional.Law.backward.elimination
        (Tree.Avl.Law.validity.reflection _) (&m2 \conj (&b2 \conj &o2)).
  ipso facto.
Qed.

(* Map.Avl.Law.tree.restriction.membership *)
Theorem membership
  : \forall {K : \Universe} {V : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (i : Interval K) (t : Tree.Avl (K \Product V)) (p : K \Product V),
        Tree.Avl.Ordered R (Tree.Avl.map \pi_1 t) ->
        (p \in ((restrict i t) \into Tree.Binary (K \Product V))
          \Biconditional p \in (t \into Tree.Binary (K \Product V))
              \Conjunction (\pi_1 p) \in i).
Proof.
  intros K V E R O i t p o.
  let proof lower := inferior_cut (Interval.inferior &i) &t _ &o (Identity.reflexivity _).
  match &lower with | o1 rest1 end.
  match &rest1 with | shape1 members1 end.
  let proof upper := superior_cut (Interval.superior &i) _ _ &o1 (Identity.reflexivity _).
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
    ipso (&mt \conj (&inf \conj &sup)).
  - intro d.
    match &d with | mt c end.
    match &c with | inf sup end.
    let proof ml := modus aequans &m1, (&mt \conj &inf).
    ipso (modus aequans &m2, (&ml \conj &sup)).
Qed.

End restriction. (* Map.Avl.Law.tree.restriction *)

End tree. (* Map.Avl.Law.tree *)

End Law1. (* Map.Avl.Law *)
Import Law1.

(* The map with no key. *)
(* Map.Avl.empty *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> \forall {V : \Universe}, Avl K V]
 *)
Definition empty
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe} .
  @Map.Avl.introduction K E R O V Tree.Avl.Leaf \verum.

(* The empty map. *)
#[global]
Notation "{}" := (@Emptiable.empty (T _ _) _)
  : principia_map_avl_scope.

#[export]
Instance Map_Avl_emptiable
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe}, Emptiable (Avl K V) :=
  \fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R) (V : \Universe) .
    ({| Emptiable.empty := @Map.Avl.empty K E R O V |}).

(* [m] with the pair [p], which replaces any value at its key. *)
(* Map.Avl.insert *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> \forall {V : \Universe}, K \Product V -> Avl K V -> Avl K V]
 *)
Definition insert
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (p : K \Product V) (m : Avl K V) .
  match m with
  | Map.Avl.introduction t q =>
      Map.Avl.introduction (tree.insert (\pi_1 p) (\pi_2 p) t)
        (tree.insertion.validity (\pi_1 p) (\pi_2 p) t q)
  end.

(* [m] without the pair at [k]. *)
(* Map.Avl.remove *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> \forall {V : \Universe}, K -> Avl K V -> Avl K V]
 *)
Definition remove
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (k : K) (m : Avl K V) .
  match m with
  | Map.Avl.introduction t p =>
      Map.Avl.introduction (tree.remove k t) (tree.removal.validity k t p)
  end.

(* The AVL tree that holds the pairs of [m]. *)
#[export]
Instance Map_Avl_into_tree_avl
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe}, Avl K V \Into Tree.Avl (K \Product V) :=
  \fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R)
      (V : \Universe) .
    ({| Into.into :=
        \fun (m : Avl K V) .
          match m with
          | Map.Avl.introduction t _ => t
          end |}).

(* The pairs in the order of their keys. *)
#[export]
Instance Map_Avl_into_list
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe}, Avl K V \Into \List[K \Product V] :=
  \fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R)
      (V : \Universe) .
    ({| Into.into :=
        \fun (m : Avl K V) .
          (m \into Tree.Avl (K \Product V) \into Tree.Binary (K \Product V))
            \into \List[K \Product V] |}).

(* The map of the pairs of [l]; of two pairs at one key, the later one stands. *)
#[export]
Instance List_into_map_avl
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe}, \List[K \Product V] \Into Avl K V :=
  \fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R)
      (V : \Universe) .
    ({| Into.into :=
        \fun (l : \List[K \Product V]) .
          List.fold.left
            (\fun (m : Avl K V) (p : K \Product V) . insert ((\pi_1 p) \product (\pi_2 p)) m)
            \empty l |}).

(* A key and its value, written as a pair of the map. *)
#[global]
Notation "k \mapsto v" := (k \product v)
  : principia_map_avl_scope.
#[global]
Notation "( \mapsto )" := (\product) (only parsing)
  : principia_map_avl_scope.

(* The map of the pairs written; of two pairs at one key the later stands. *)
#[global]
Notation "{ x , .. , y }" :=
  ((List.Cons x .. (List.Cons y List.Nil) ..) \into T _ _)
  : principia_map_avl_scope.

(* The value at [k], if [m] holds one. *)
(* Map.Avl.find *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> \forall {V : \Universe}, K -> Avl K V -> Option V]
 *)
Definition find
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (k : K)
                    (m : Avl K V) .
  tree.find k (m \into Tree.Avl (K \Product V)).

(* [m] with the pair [p] where its key is absent; a value already at the key stands. *)
(* Map.Avl.extend *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> \forall {V : \Universe}, K \Product V -> Avl K V -> Avl K V]
 *)
Definition extend
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (p : K \Product V) (m : Avl K V) .
  match find (\pi_1 p) m with
  | None   => insert p m
  | Some _ => m
  end.

(* The pair with the smallest key; [None] on the empty map. *)
(* Map.Avl.minimum *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> \forall {V : \Universe}, Avl K V -> Option (K \Product V)]
 *)
Definition minimum
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe}
                      (m : Avl K V) .
  Tree.Avl.minimum (m \into Tree.Avl (K \Product V)).

(* The pair with the greatest key; [None] on the empty map. *)
(* Map.Avl.maximum *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> \forall {V : \Universe}, Avl K V -> Option (K \Product V)]
 *)
Definition maximum
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe}
                      (m : Avl K V) .
  Tree.Avl.maximum (m \into Tree.Avl (K \Product V)).

(* The pair whose key is the greatest at or below [k]; [None] where every key
 * is above [k].
 *)
(* Map.Avl.floor *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> \forall {V : \Universe}, K -> Avl K V -> Option (K \Product V)]
 *)
Definition floor
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (k : K)
                    (m : Avl K V) .
  Tree.Avl.floor \pi_1 k (m \into Tree.Avl (K \Product V)).

(* The pair whose key is the least at or above [k]; [None] where every key is
 * below [k].
 *)
(* Map.Avl.ceiling *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> \forall {V : \Universe}, K -> Avl K V -> Option (K \Product V)]
 *)
Definition ceiling
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (k : K)
                      (m : Avl K V) .
  Tree.Avl.ceiling \pi_1 k (m \into Tree.Avl (K \Product V)).

Module test. (* Map.Avl.test *)

(* Whether [m] holds a value at [k]. *)
(* Map.Avl.test.member *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> \forall {V : \Universe}, K -> Avl K V -> \Bool]
 *)
Definition member
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (k : K)
                      (m : Avl K V) .
  match find k m with
  | None   => false
  | Some _ => true
  end.

(* Whether every pair of [m1] is a pair of [m2]. *)
(* Map.Avl.test.included *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> \forall {V : \Universe}, Comparable V -> Avl K V -> Avl K V -> \Bool]
 *)
Definition included
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      {D : Comparable V} (m1 : Avl K V) (m2 : Avl K V) .
  List.test.all
    (\fun (p : K \Product V) .
      match find (\pi_1 p) m2 with
      | None   => false
      | Some w => (\pi_2 p) == w
      end)
    (m1 \into \List[K \Product V]).

End test. (* Map.Avl.test *)

(* [k] is a key of [m], which [test.member] decides. *)
#[export]
Instance Map_Avl_container
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe},
      Container (Avl K V) K :=
  \fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R)
      (V : \Universe) .
    ({| Container.Contains :=
          \fun (k : K) (m : Avl K V) .
            test.member k m = true |}).

(* The number of keys. *)
(* Map.Avl.size *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> \forall {V : \Universe}, Avl K V -> \Nat0.Fast]
 *)
Definition size
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (m : Avl K V) .
  \cardinality (m \into Tree.Avl (K \Product V) \into Tree.Binary (K \Product V)).

#[export]
Instance Map_Avl_sized
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe}, Sized (Avl K V) :=
  \fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R) (V : \Universe) .
    ({| Sized.cardinality := @size K E R O V |}).

Module keys. (* Map.Avl.keys *)

(* The keys in increasing order, as a list. *)
(* Map.Avl.keys.list *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> \forall {V : \Universe}, Avl K V -> \List[K]]
 *)
Definition list
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (m : Avl K V) .
  \pi_1 \map (m \into \List[K \Product V]).

(* The keys of [m], as a set. *)
(* Map.Avl.keys.menge *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> \forall {V : \Universe}, Avl K V -> Menge.Ordered K]
 *)
Definition menge
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (m : Avl K V) .
  (list m) \into Menge.Ordered K.

End keys. (* Map.Avl.keys *)

(* The values in the order of their keys. *)
(* Map.Avl.values *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> \forall {V : \Universe}, Avl K V -> \List[V]]
 *)
Definition values
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (m : Avl K V) .
  \pi_2 \map (m \into \List[K \Product V]).

(* [f] applied from [z] to each key and its value, in increasing order of the keys. *)
(* Map.Avl.fold *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
 *   {B : \Universe},
 *   (B -> K -> V -> B) -> B -> Avl K V -> B]
 *)
Definition fold
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      {B : \Universe}
                    (f : B -> K -> V -> B) (z : B) (m : Avl K V) .
  List.fold.left
    (\fun (acc : B) (p : K \Product V) . f acc (\pi_1 p) (\pi_2 p))
    z (m \into \List[K \Product V]).

(* [f] applied to every value, the keys left as they are. *)
(* Map.Avl.map *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
 *   {W : \Universe},
 *   (V -> W) -> Avl K V -> Avl K W]
 *)
Definition map
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      {W : \Universe}
                    (f : V -> W) (m : Avl K V) .
  match m with
  | Map.Avl.introduction t p =>
      Map.Avl.introduction (Tree.Avl.map (Product.map.second f) t) (tree.mapping.validity f t p)
  end.

(* The pairs of [m] whose key and value pass [p]. *)
(* Map.Avl.filter *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> \forall {V : \Universe}, (K -> V -> \Bool) -> Avl K V -> Avl K V]
 *)
Definition filter
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (p : K -> V -> \Bool) (m : Avl K V) .
  fold
    (\fun (acc : Avl K V) (k : K) (v : V) .
      match p k v with
      | true  => acc
      | false => remove k acc
      end)
    m m.

(* The keys of either map; at a key of both, [f] merges the value in [m1] with the value in
 * [m2].
 *)
(* Map.Avl.union *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> \forall {V : \Universe}, (V -> V -> V) -> Avl K V -> Avl K V
 *   -> Avl K V]
 *)
Definition union
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (f : V -> V -> V) (m1 : Avl K V) (m2 : Avl K V) .
  fold
    (\fun (acc : Avl K V) (k : K) (v2 : V) .
      insert (k \product (match find k m1 with
         | None    => v2
         | Some v1 => f v1 v2
         end))
        acc)
    m1 m2.

(* The keys of both maps; at each, [f] merges the value in [m1] with the value in [m2]. *)
(* Map.Avl.intersection *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> \forall {V : \Universe}, (V -> V -> V) -> Avl K V -> Avl K V
 *   -> Avl K V]
 *)
Definition intersection
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (f : V -> V -> V) (m1 : Avl K V) (m2 : Avl K V) .
  fold
    (\fun (acc : Avl K V) (k : K) (v1 : V) .
      match find k m2 with
      | None    => acc
      | Some v2 => insert (k \product (f v1 v2)) acc
      end)
    \empty m1.

(* The pairs of [m] whose key lies in [i]. *)
(* Map.Avl.restrict *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> \forall {V : \Universe}, Interval K -> Avl K V -> Avl K V]
 *)
Definition restrict
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (i : Interval K) (m : Avl K V) .
  match m with
  | Map.Avl.introduction t p =>
      Map.Avl.introduction (tree.restrict i t) (tree.restriction.validity i t p)
  end.

(* Whether two maps hold the same pairs. *)
(* Map.Avl.equal_to *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> \forall {V : \Universe}, Comparable V -> Avl K V -> Avl K V -> \Bool]
 *)
Definition equal_to
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      {D : Comparable V} (m1 : Avl K V) (m2 : Avl K V) .
  List.equal_to (Product.equal_to ((==) \product (==)))
    (m1 \into \List[K \Product V]) (m2 \into \List[K \Product V]).

(* The same value, or none, at every key: the maps hold the same pairs. *)
(* Map.Avl.EquivalentTo *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> \forall {V : \Universe}, Avl K V -> Avl K V -> \Prop]
 *)
Definition EquivalentTo
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe}
                          (m1 : Avl K V) (m2 : Avl K V) .
  \forall (k : K), find k m1 = find k m2.

(* Every pair of [m1] is a pair of [m2]: [m1] is a submap of [m2]. *)
#[export]
Instance Map_Avl_inclusion
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe},
      Inclusion (Avl K V) :=
  \fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R)
      (V : \Universe) .
    ({| Inclusion.IncludedIn :=
          \fun (m1 : Avl K V) (m2 : Avl K V) .
            \forall (k : K) (v : V), find k m1 = Some v -> find k m2 = Some v |}).

(* A map iterates over its pairs in increasing order of their keys. *)
#[export]
Instance Map_Avl_iterable
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
    {V : \Universe},
      Iterable (Avl K V) (K \Product V) :=
  \fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R) (V : \Universe) .
    ({| Iterable.State := \List[K \Product V]
      ; Iterable.seed := \fun (m : Avl K V) . m \into \List[K \Product V]
      ; Iterable.iterator :=
          {| Iterator.next := \fun (l : \List[K \Product V]) . List.pop l
           ; Iterator.wf := List.wf |} |}).

Module Law2. (* Map.Avl.Law *)

Module conversion1. (* Map.Avl.Law.conversion *)

Module into. (* Map.Avl.Law.conversion.into *)

Module avl. (* Map.Avl.Law.conversion.into.avl *)

(* Map.Avl.Law.conversion.into.avl.computation *)
Theorem computation
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} (t : Tree.Avl (K \Product V))
      (p : Assert (Tree.Avl.test.valid (Tree.Avl.map \pi_1 t))),
      (Map.Avl.introduction t p) \into Tree.Avl (K \Product V) = t.
Proof.
  intros K E R O V t p.
  quod idem est.
Qed.

End avl. (* Map.Avl.Law.conversion.into.avl *)

Module list. (* Map.Avl.Law.conversion.into.list *)

(* Map.Avl.Law.conversion.into.list.factorization *)
Theorem factorization
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (m : Avl K V),
      m \into \List[K \Product V]
      = (m \into Tree.Avl (K \Product V) \into Tree.Binary (K \Product V))
          \into \List[K \Product V].
Proof.
  intros K E R O V m.
  quod idem est.
Qed.

End list. (* Map.Avl.Law.conversion.into.list *)

End into. (* Map.Avl.Law.conversion.into *)

End conversion1. (* Map.Avl.Law.conversion *)

(* The keys of every map are ordered. *)
(* Map.Avl.Law.order *)
Theorem order
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (m : Avl K V),
      Tree.Avl.Ordered R (Tree.Avl.map \pi_1 (m \into Tree.Avl (K \Product V))).
Proof.
  intros K E V R O m.
  match &m with | introduction t p end.
  let proof parts
    := Biconditional.Law.forward.elimination
        (Tree.Avl.Law.validity.reflection (Tree.Avl.map \pi_1 &t)) &p.
  match &parts with | _ rest end.
  match &rest with | _ o end.
  ipso &o.
Qed.

Module empty1. (* Map.Avl.Law.empty *)

(* Map.Avl.Law.empty.search *)
Theorem search
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (V : \Universe)
    (k : K),
      find k (\empty : T K V) = None.
Proof.
  intros K E R O V k.
  quod idem est.
Qed.

End empty1. (* Map.Avl.Law.empty *)

Module membership. (* Map.Avl.Law.membership *)

(* [test.member] answers as [Tree.Avl.test.member] does on the keys of [m]. *)
(* Map.Avl.Law.membership.projection *)
Theorem projection
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
    (k : K)
      (m : Avl K V),
      test.member k m
      = Tree.Avl.test.member k (Tree.Avl.map \pi_1 (m \into Tree.Avl (K \Product V))).
Proof.
  intros K E R O V k m.
  match &m with | introduction t p end.
  unfold test.member, find in |- *.
  leibniz (conversion1.into.avl.computation &t &p) in |- *.
  rm &p.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) h end by Tree.Avl.induction;
    try? [quod idem est].
  simpl.
  match (&k <=> (\pi_1 &b)) with | Less | Equal | Greater end.
  - ipso &IHl.
  - quod idem est.
  - ipso &IHr.
Qed.

(* Map.Avl.Law.membership.specification *)
Theorem specification
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
    (k : K)
      (m : Avl K V),
      k \in m \Biconditional (\forsome (v : V), find k m = Some v).
Proof.
  intros K E R O V k m.
  lemma decided
    : test.member &k &m = true \Biconditional (\forsome (v : &V), find &k &m = Some v).
  {
    unfold test.member in |- *.
    match (find &k &m) with | | w end.
    - divide et impera.
      + quod est absurdum.
      + intro x.
        match &x with | introduction w e end.
        ex &e quodlibet.
    - divide et impera.
      + intro e.
        exists &w.
        quod idem est.
      + intro x.
        quod idem est.
  }
  ipso &decided.
Qed.

(* Map.Avl.Law.membership.absence *)
Theorem absence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
    (k : K)
      (m : Avl K V),
      k \notin m \Biconditional find k m = None.
Proof.
  intros K E R O V k m.
  divide et impera.
  - intro absent.
    match (find &k &m) with | | w end |- f.
    + quod idem est.
    + lemma present : \forsome (v : &V), find &k &m = Some v.
      {
        exists &w.
        ipso &f.
      }
      ex (&absent (modus aequans (membership.specification &k &m), &present)) quodlibet.
  - intros none c.
    match (modus aequans (membership.specification &k &m), &c) with | introduction v f end.
    leibniz &none in &f.
    ex &f quodlibet.
Qed.

(* Map.Avl.Law.membership.reflection *)
Theorem reflection
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
    (k : K)
      (m : Avl K V),
      test.member k m = true \Biconditional k \in m.
Proof.
  intros K E R O V k m.
  ipso (Biconditional.Law.reflexivity _).
Qed.

End membership. (* Map.Avl.Law.membership *)

Module size. (* Map.Avl.Law.size *)

(* Map.Avl.Law.size.specification *)
Theorem specification
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (m : Avl K V),
      \cardinality m = size m.
Proof.
  intros K E R O V m.
  quod idem est.
Qed.

End size. (* Map.Avl.Law.size *)

Module insertion. (* Map.Avl.Law.insertion *)

(* Map.Avl.Law.insertion.retrieval *)
Theorem retrieval
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (k : K) (v : V) (m : Avl K V),
      find k (insert (k \product v) m) = Some v.
Proof.
  intros K E V R O k v m.
  match &m with | introduction t p end.
  let proof o
    : Tree.Avl.Ordered &R (Tree.Avl.map \pi_1 &t)
    := order (Map.Avl.introduction &t &p).
  let proof o'
    : Tree.Avl.Ordered &R (Tree.Avl.map \pi_1 (tree.insert &k &v &t))
    := order (insert (&k \product &v) (Map.Avl.introduction &t &p)).
  unfold find, insert, \pi_1, \pi_2 in |- *.
  leibniz
    (conversion1.into.avl.computation
      (tree.insert &k &v &t) (tree.insertion.validity &k &v &t &p))
    in |- *.
  modus aequans
    (tree.insertion.membership &k &v &t (&k \product &v) &o),
    ((Identity.reflexivity _) \disj _) |- ci.
  let proof facto
    := modus aequans (tree.search.specification &k &v (tree.insert &k &v &t) &o'), &ci.
  ipso facto.
Qed.

(* Map.Avl.Law.insertion.independence *)
Theorem independence
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (j : K) (k : K) (v : V) (m : Avl K V),
      \neg (j = k) -> find j (insert (k \product v) m) = find j m.
Proof.
  intros K E V R O j k v m ne.
  match &m with | introduction t p end.
  let proof o
    : Tree.Avl.Ordered &R (Tree.Avl.map \pi_1 &t)
    := order (Map.Avl.introduction &t &p).
  let proof o'
    : Tree.Avl.Ordered &R (Tree.Avl.map \pi_1 (tree.insert &k &v &t))
    := order (insert (&k \product &v) (Map.Avl.introduction &t &p)).
  unfold find, insert, \pi_1, \pi_2 in |- *.
  leibniz
    -> (conversion1.into.avl.computation &t &p),
    -> (conversion1.into.avl.computation
          (tree.insert &k &v &t) (tree.insertion.validity &k &v &t &p))
    in |- *.
  match (tree.find &j &t) with | | w end |- e.
  - match (tree.find &j (tree.insert &k &v &t)) with | | w end |- e';
      try? [quod idem est].
    modus aequans
      (tree.search.specification &j &w (tree.insert &k &v &t) &o'), &e' |- ci.
    modus aequans (tree.insertion.membership &k &v &t (&j \product &w) &o), &ci
      |- z.
    match &z with | eq | x end.
    + ex (&ne (congru \pi_1, &eq)) quodlibet.
    + match &x with | cj _ end.
      modus aequans (tree.search.specification &j &w &t &o), &cj |- f.
      ex (trans (symm &e), &f) quodlibet.
  - modus aequans (tree.search.specification &j &w &t &o), &e |- cj.
    modus aequans
      (tree.insertion.membership &k &v &t (&j \product &w) &o),
      (_ \disj (&cj \conj &ne)) |- ci.
    let proof facto
      := modus aequans
          (tree.search.specification &j &w (tree.insert &k &v &t) &o'), &ci.
    ipso facto.
Qed.

(* Map.Avl.Law.insertion.membership *)
Theorem membership
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (j : K) (k : K) (v : V) (m : Avl K V),
      j \in insert (k \product v) m \Biconditional j = k \Disjunction j \in m.
Proof.
  intros K E V R O j k v m.
  lemma decided
    : test.member &j (insert (&k \product &v) &m) = true
      \Biconditional &j = &k \Disjunction test.member &j &m = true.
  {
    match (Bool.Law.dichotomy (&j == &k)) with | e | n end.
    - let proof same := modus aequans (Setoid.Decidable.reflection &j &k), &e.
      leibniz &same in |- *.
      unfold test.member in |- *.
      leibniz (insertion.retrieval &k &v &m) in |- *.
      divide et impera.
      + intro h.
        ipso ((refl &k) \disj _).
      + intro h.
        quod idem est.
    - let proof different := modus aequans (Setoid.Decidable.Law.equality.refutation &j &k), &n.
      unfold test.member in |- *.
      leibniz (insertion.independence &j &k &v &m &different) in |- *.
      divide et impera.
      + intro h.
        disj _, &h.
      + intro h.
        match &h with | same | found end.
        * ex (&different &same) quodlibet.
        * ipso &found.
  }
  ipso &decided.
Qed.

(* Map.Avl.Law.insertion.congruence *)
Theorem congruence
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (k : K) (v : V) (m1 : Avl K V) (m2 : Avl K V),
      EquivalentTo m1 m2 -> EquivalentTo (insert (k \product v) m1) (insert (k \product v) m2).
Proof.
  intros K E V R O k v m1 m2 h.
  unfold EquivalentTo in &h |- *.
  intro j.
  match (&j == &k) with | true | false end |- t.
  - let proof e := modus aequans (Setoid.Decidable.reflection &j &k), &t.
    leibniz &e in |- *.
    leibniz
      -> (insertion.retrieval &k &v &m1),
      -> (insertion.retrieval &k &v &m2)
      in |- *.
    quod idem est.
  - let proof ne := modus aequans (Setoid.Decidable.Law.equality.refutation &j &k), &t.
    leibniz
      -> (insertion.independence &j &k &v &m1 &ne),
      -> (insertion.independence &j &k &v &m2 &ne)
      in |- *.
    ipso (&h &j).
Qed.

(* Insertions at two different keys give the same pairs in either order. *)
(* Map.Avl.Law.insertion.commutation *)
Theorem commutation
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (j : K) (k : K) (v : V) (w : V) (m : Avl K V),
      \neg (j = k)
        -> EquivalentTo (insert (j \product v) (insert (k \product w) m))
          (insert (k \product w) (insert (j \product v) m)).
Proof.
  intros K E V R O j k v w m ne.
  unfold EquivalentTo in |- *.
  intro i.
  match (&i == &j) with | true | false end |- t.
  - let proof e := modus aequans (Setoid.Decidable.reflection &i &j), &t.
    leibniz &e in |- *.
    euclid find &j (insert (&j \product &v) (insert (&k \product &w) &m))
      = Some &v
        per insertion.retrieval &j &v (insert (&k \product &w) &m)
      = find &j (insert (&j \product &v) &m)
        per insertion.retrieval &j &v &m
      = find &j (insert (&k \product &w) (insert (&j \product &v) &m))
        per insertion.independence &j &k &w (insert (&j \product &v) &m) &ne.
  - let proof nij := modus aequans (Setoid.Decidable.Law.equality.refutation &i &j), &t.
    match (&i == &k) with | true | false end |- s.
    + let proof e := modus aequans (Setoid.Decidable.reflection &i &k), &s.
      leibniz &e in &nij |- *.
      leibniz (insertion.independence &k &j &v (insert (&k \product &w) &m) &nij) in |- *.
      leibniz
        -> (insertion.retrieval &k &w &m),
        -> (insertion.retrieval &k &w (insert (&j \product &v) &m))
        in |- *.
      quod idem est.
    + let proof nik := modus aequans (Setoid.Decidable.Law.equality.refutation &i &k), &s.
      euclid find &i (insert (&j \product &v) (insert (&k \product &w) &m))
        = find &i (insert (&k \product &w) &m)
          per insertion.independence &i &j &v (insert (&k \product &w) &m) &nij
        = find &i &m
          per insertion.independence &i &k &w &m &nik
        = find &i (insert (&j \product &v) &m)
          per insertion.independence &i &j &v &m &nij
        = find &i (insert (&k \product &w) (insert (&j \product &v) &m))
          per insertion.independence &i &k &w (insert (&j \product &v) &m) &nik.
Qed.

Module size. (* Map.Avl.Law.insertion.size *)

(* Map.Avl.Law.insertion.size.growth *)
Theorem growth
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (k : K) (v : V) (m : Avl K V),
      k \notin m -> \cardinality (insert (k \product v) m) = (\increment (\cardinality m)).
Proof.
  intros K E V R O k v m e.
  modus aequans (Bool.Law.falsity.specification (test.member &k &m)), &e |- missing.
  leibniz (membership.projection &k &m) in &missing.
  leibniz
    -> (size.specification (insert (&k \product &v) &m)),
    -> (size.specification &m)
    in |- *.
  match &m with | introduction t p end.
  leibniz (conversion1.into.avl.computation &t &p) in &missing.
  unfold size, insert, \pi_1, \pi_2 in |- *.
  leibniz
    -> (conversion1.into.avl.computation &t &p),
    -> (conversion1.into.avl.computation
          (tree.insert &k &v &t) (tree.insertion.validity &k &v &t &p))
    in |- *.
  leibniz?
    (Tree.Avl.Law.mapping.preservation.size \pi_1 (tree.insert &k &v &t)),
    (Tree.Avl.Law.mapping.preservation.size \pi_1 &t),
    (tree.insertion.projection &k &v &t)
    in |- *.
  let proof facto
    := Tree.Avl.Law.insertion.size.growth &k (Tree.Avl.map \pi_1 &t) &missing.
  ipso facto.
Qed.

(* Map.Avl.Law.insertion.size.invariance *)
Theorem invariance
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (k : K) (v : V) (m : Avl K V),
      k \in m -> \cardinality (insert (k \product v) m) = \cardinality m.
Proof.
  intros K E V R O k v m e.
  let proof found
    : test.member &k &m = true
    := &e.
  leibniz (membership.projection &k &m) in &found.
  leibniz
    -> (size.specification (insert (&k \product &v) &m)),
    -> (size.specification &m)
    in |- *.
  match &m with | introduction t p end.
  leibniz (conversion1.into.avl.computation &t &p) in &found.
  unfold size, insert, \pi_1, \pi_2 in |- *.
  leibniz
    -> (conversion1.into.avl.computation &t &p),
    -> (conversion1.into.avl.computation
          (tree.insert &k &v &t) (tree.insertion.validity &k &v &t &p))
    in |- *.
  leibniz?
    (Tree.Avl.Law.mapping.preservation.size \pi_1 (tree.insert &k &v &t)),
    (Tree.Avl.Law.mapping.preservation.size \pi_1 &t),
    (tree.insertion.projection &k &v &t)
    in |- *.
  let proof facto
    := Tree.Avl.Law.insertion.size.invariance &k (Tree.Avl.map \pi_1 &t) &found.
  ipso facto.
Qed.

End size. (* Map.Avl.Law.insertion.size *)

(* The pairs of a list inserted from the left into a map [m0]. *)
Module iteration. (* Map.Avl.Law.insertion.iteration *)

(* A list with no pair at [k] leaves the value at [k] as it was. *)
(* Map.Avl.Law.insertion.iteration.absence *)
Theorem absence
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (k : K) (m0 : Avl K V) (l : \List[K \Product V]),
      (\forall (v : V), \neg ((k \product v) \in l)%list) ->
      find k
        (List.fold.left
          (\fun (m : Avl K V) (p : K \Product V) . insert ((\pi_1 p) \product (\pi_2 p)) m)
          m0 l)
      = find k m0.
Proof.
  intros K E V R O k m0 l.
  extro &m0.
  match &l with | | q l' by IH end by List.induction.
  - intros m0 h.
    quod idem est.
  - intros m0 h.
    match &q with | introduction j w end.
    lemma ne : \neg (&k = &j).
    {
      intro e.
      lemma c : ((&k \product &w) \in ((&j \product &w) :: &l'))%list.
      {
        leibniz &e in |- *.
        ipso ((Identity.reflexivity (&j \product &w)) \disj _).
      }
      ex (&h &w &c) quodlibet.
    }
    lemma h' : \forall (v : &V), \neg ((&k \product v) \in &l')%list.
    {
      intro v.
      intro c.
      lemma c' : ((&k \product v) \in ((&j \product &w) :: &l'))%list.
      {
        disj _, &c.
      }
      ex (&h v &c') quodlibet.
    }
    let proof facto
      := Identity.transitivity
          (&IH (insert (&j \product &w) m0) &h')
          (insertion.independence &k &j &w m0 &ne).
    ipso facto.
Qed.

(* After the pairs of a list in increasing order of their keys, [k] holds the value of its
 * pair in the list.
 *)
(* Map.Avl.Law.insertion.iteration.presence *)
Theorem presence
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (k : K) (v : V) (m0 : Avl K V) (l : \List[K \Product V]),
      List.Sorted
        (\fun (p : K \Product V) (q : K \Product V) .
          ((\pi_1 p) \precedes (\pi_1 q)))
        l ->
      ((k \product v) \in l)%list ->
      find k
        (List.fold.left
          (\fun (m : Avl K V) (p : K \Product V) . insert ((\pi_1 p) \product (\pi_2 p)) m)
          m0 l)
      = Some v.
Proof.
  intros K E V R O k v m0 l.
  extro &m0.
  match &l with | | q l' by IH end by List.induction.
  - quod est absurdum.
  - intros m0 s c.
    match &q with | introduction j w end.
    simpl &s.
    match &s with | below s' end.
    leibniz (List.Law.membership.case.recurrence (&k \product &v) (&j \product &w) &l') in &c.
    match &c with | e | c' end.
    + let proof kj := congru \pi_1, &e.
      let proof vw := congru \pi_2, &e.
      simpl &kj, &vw.
      leibniz
        -> &kj,
        -> &vw
        in |- *.
      lemma none : \forall (u : &V), \neg ((&j \product u) \in &l')%list.
      {
        intro u.
        intro cu.
        let proof b
          : (&j \precedes &j) = true
          := List.Law.quantification.all.forward.specification &below (&j \product u) &cu.
        let proof r := modus aequans (Ordered.reflection &j &j), &b.
        ex (Ordered.irreflexivity &j &r) quodlibet.
      }
      let proof facto
        := Identity.transitivity
            (absence &j (insert (&j \product &w) m0) &l' &none)
            (insertion.retrieval &j &w m0).
      ipso facto.
    + ipso (&IH (insert (&j \product &w) m0) &s' &c').
Qed.

End iteration. (* Map.Avl.Law.insertion.iteration *)

End insertion. (* Map.Avl.Law.insertion *)

Module extension. (* Map.Avl.Law.extension *)

(* Map.Avl.Law.extension.retrieval *)
Theorem retrieval
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (k : K) (v : V) (m : Avl K V),
      k \notin m -> find k (extend (k \product v) m) = Some v.
Proof.
  intros K E V R O k v m t.
  modus aequans (membership.absence &k &m), &t |- none.
  unfold extend, \pi_1 in |- *.
  leibniz &none in |- *.
  ipso (insertion.retrieval &k &v &m).
Qed.

(* [extend] leaves a map that holds the key as it is. *)
(* Map.Avl.Law.extension.preservation *)
Theorem preservation
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (k : K) (v : V) (m : Avl K V),
      k \in m -> extend (k \product v) m = m.
Proof.
  intros K E V R O k v m t.
  match (modus aequans (membership.specification &k &m), &t) with | introduction w found end.
  unfold extend, \pi_1 in |- *.
  leibniz &found in |- *.
  quod idem est.
Qed.

(* Map.Avl.Law.extension.independence *)
Theorem independence
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (j : K) (k : K) (v : V) (m : Avl K V),
      \neg (j = k) -> find j (extend (k \product v) m) = find j m.
Proof.
  intros K E V R O j k v m jk.
  unfold extend, \pi_1 in |- *.
  match (find &k &m) with | | w end.
  - ipso (insertion.independence &j &k &v &m &jk).
  - quod idem est.
Qed.

Module size. (* Map.Avl.Law.extension.size *)

(* Map.Avl.Law.extension.size.growth *)
Theorem growth
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (k : K) (v : V) (m : Avl K V),
      k \notin m -> \cardinality (extend (k \product v) m) = (\increment (\cardinality m)).
Proof.
  intros K E V R O k v m t.
  let proof g := insertion.size.growth &k &v &m &t.
  modus aequans (membership.absence &k &m), &t |- none.
  unfold extend, \pi_1 in |- *.
  leibniz &none in |- *.
  ipso &g.
Qed.

(* Map.Avl.Law.extension.size.invariance *)
Theorem invariance
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (k : K) (v : V) (m : Avl K V),
      k \in m -> \cardinality (extend (k \product v) m) = \cardinality m.
Proof.
  intros K E V R O k v m t.
  leibniz (preservation &k &v &m &t) in |- *.
  quod idem est.
Qed.

End size. (* Map.Avl.Law.extension.size *)

End extension. (* Map.Avl.Law.extension *)

Module removal. (* Map.Avl.Law.removal *)

(* Map.Avl.Law.removal.absence *)
Theorem absence
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (k : K) (m : Avl K V),
      find k (remove k m) = None.
Proof.
  intros K E V R O k m.
  match &m with | introduction t p end.
  let proof o
    : Tree.Avl.Ordered &R (Tree.Avl.map \pi_1 &t)
    := order (Map.Avl.introduction &t &p).
  let proof o'
    : Tree.Avl.Ordered &R (Tree.Avl.map \pi_1 (tree.remove &k &t))
    := order (remove &k (Map.Avl.introduction &t &p)).
  unfold find, remove in |- *.
  leibniz
    (conversion1.into.avl.computation (tree.remove &k &t) (tree.removal.validity &k &t &p))
    in |- *.
  match (tree.find &k (tree.remove &k &t)) with | | w end |- e;
    try? [quod idem est].
  modus aequans (tree.search.specification &k &w (tree.remove &k &t) &o'), &e |- ci.
  modus aequans (tree.removal.membership &k &t (&k \product &w) &o), &ci |- z.
  match &z with | _ ne end.
  ex (&ne (Identity.reflexivity &k)) quodlibet.
Qed.

(* Map.Avl.Law.removal.independence *)
Theorem independence
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (j : K) (k : K) (m : Avl K V),
      \neg (j = k) -> find j (remove k m) = find j m.
Proof.
  intros K E V R O j k m ne.
  match &m with | introduction t p end.
  let proof o
    : Tree.Avl.Ordered &R (Tree.Avl.map \pi_1 &t)
    := order (Map.Avl.introduction &t &p).
  let proof o'
    : Tree.Avl.Ordered &R (Tree.Avl.map \pi_1 (tree.remove &k &t))
    := order (remove &k (Map.Avl.introduction &t &p)).
  unfold find, remove in |- *.
  leibniz
    -> (conversion1.into.avl.computation &t &p),
    -> (conversion1.into.avl.computation (tree.remove &k &t) (tree.removal.validity &k &t &p))
    in |- *.
  match (tree.find &j &t) with | | w end |- e.
  - match (tree.find &j (tree.remove &k &t)) with | | w end |- e';
      try? [quod idem est].
    modus aequans (tree.search.specification &j &w (tree.remove &k &t) &o'), &e'
      |- ci.
    modus aequans (tree.removal.membership &k &t (&j \product &w) &o), &ci
      |- z.
    match &z with | cj _ end.
    modus aequans (tree.search.specification &j &w &t &o), &cj |- f.
    ex (trans (symm &e), &f) quodlibet.
  - modus aequans (tree.search.specification &j &w &t &o), &e |- cj.
    modus aequans
      (tree.removal.membership &k &t (&j \product &w) &o), (&cj \conj &ne)
      |- ci.
    let proof facto
      := modus aequans (tree.search.specification &j &w (tree.remove &k &t) &o'), &ci.
    ipso facto.
Qed.

(* Map.Avl.Law.removal.membership *)
Theorem membership
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (j : K) (k : K) (m : Avl K V),
      j \in remove k m \Biconditional j \in m \Conjunction (\neg (j = k)).
Proof.
  intros K E V R O j k m.
  lemma decided
    : test.member &j (remove &k &m) = true
      \Biconditional test.member &j &m = true \Conjunction (\neg (&j = &k)).
  {
    match (Bool.Law.dichotomy (&j == &k)) with | e | n end.
    - let proof same := modus aequans (Setoid.Decidable.reflection &j &k), &e.
      leibniz &same in |- *.
      unfold test.member in |- *.
      leibniz (removal.absence &k &m) in |- *.
      divide et impera.
      + quod est absurdum.
      + intro h.
        match &h with | _ different end.
        ex (&different (refl &k)) quodlibet.
    - let proof different := modus aequans (Setoid.Decidable.Law.equality.refutation &j &k), &n.
      unfold test.member in |- *.
      leibniz (removal.independence &j &k &m &different) in |- *.
      divide et impera.
      + intro h.
        conj &h, &different.
      + intro h.
        match &h with | found _ end.
        ipso &found.
  }
  ipso &decided.
Qed.

(* Map.Avl.Law.removal.congruence *)
Theorem congruence
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (k : K) (m1 : Avl K V) (m2 : Avl K V),
      EquivalentTo m1 m2 -> EquivalentTo (remove k m1) (remove k m2).
Proof.
  intros K E V R O k m1 m2 h.
  unfold EquivalentTo in &h |- *.
  intro j.
  match (&j == &k) with | true | false end |- t.
  - let proof e := modus aequans (Setoid.Decidable.reflection &j &k), &t.
    leibniz &e in |- *.
    leibniz
      -> (removal.absence &k &m1),
      -> (removal.absence &k &m2)
      in |- *.
    quod idem est.
  - let proof ne := modus aequans (Setoid.Decidable.Law.equality.refutation &j &k), &t.
    leibniz
      -> (removal.independence &j &k &m1 &ne),
      -> (removal.independence &j &k &m2 &ne)
      in |- *.
    ipso (&h &j).
Qed.

Module size. (* Map.Avl.Law.removal.size *)

(* Map.Avl.Law.removal.size.shrinkage *)
Theorem shrinkage
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (k : K) (m : Avl K V),
      k \in m -> (\increment (\cardinality (remove k m))) = \cardinality m.
Proof.
  intros K E V R O k m e.
  let proof found
    : test.member &k &m = true
    := &e.
  leibniz (membership.projection &k &m) in &found.
  leibniz
    -> (size.specification (remove &k &m)),
    -> (size.specification &m)
    in |- *.
  match &m with | introduction t p end.
  leibniz (conversion1.into.avl.computation &t &p) in &found.
  unfold size, remove in |- *.
  leibniz
    -> (conversion1.into.avl.computation &t &p),
    -> (conversion1.into.avl.computation (tree.remove &k &t) (tree.removal.validity &k &t &p))
    in |- *.
  leibniz?
    (Tree.Avl.Law.mapping.preservation.size \pi_1 (tree.remove &k &t)),
    (Tree.Avl.Law.mapping.preservation.size \pi_1 &t),
    (tree.removal.projection &k &t)
    in |- *.
  let proof facto
    := Tree.Avl.Law.removal.size.shrinkage &k (Tree.Avl.map \pi_1 &t) &found.
  ipso facto.
Qed.

(* Map.Avl.Law.removal.size.invariance *)
Theorem invariance
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (k : K) (m : Avl K V),
      k \notin m -> \cardinality (remove k m) = \cardinality m.
Proof.
  intros K E V R O k m e.
  modus aequans (Bool.Law.falsity.specification (test.member &k &m)), &e |- missing.
  leibniz (membership.projection &k &m) in &missing.
  leibniz
    -> (size.specification (remove &k &m)),
    -> (size.specification &m)
    in |- *.
  match &m with | introduction t p end.
  leibniz (conversion1.into.avl.computation &t &p) in &missing.
  unfold size, remove in |- *.
  leibniz
    -> (conversion1.into.avl.computation &t &p),
    -> (conversion1.into.avl.computation (tree.remove &k &t) (tree.removal.validity &k &t &p))
    in |- *.
  leibniz?
    (Tree.Avl.Law.mapping.preservation.size \pi_1 (tree.remove &k &t)),
    (Tree.Avl.Law.mapping.preservation.size \pi_1 &t),
    (tree.removal.projection &k &t)
    in |- *.
  let proof facto
    := Tree.Avl.Law.removal.size.invariance &k (Tree.Avl.map \pi_1 &t) &missing.
  ipso facto.
Qed.

End size. (* Map.Avl.Law.removal.size *)

End removal. (* Map.Avl.Law.removal *)

Module conversion2. (* Map.Avl.Law.conversion *)

(* Map.Avl.Law.conversion.injectivity *)
Theorem injectivity
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (m1 : Avl K V) (m2 : Avl K V),
      m1 \into Tree.Avl (K \Product V) = m2 \into Tree.Avl (K \Product V) -> m1 = m2.
Proof.
  intros K E R O V m1 m2.
  match &m1 with | introduction t1 p1 end.
  match &m2 with | introduction t2 p2 end.
  leibniz
    -> (conversion1.into.avl.computation &t1 &p1),
    -> (conversion1.into.avl.computation &t2 &p2)
    in |- *.
  intro e.
  extro &p2.
  match &e with end.
  intro p2.
  let proof facto := congru (Map.Avl.introduction &t1), (Assert.Law.uniqueness _ &p1 &p2).
  ipso facto.
Qed.

(* Map.Avl.Law.conversion.size *)
Theorem size
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (m : Avl K V),
      \cardinality (m \into \List[K \Product V]) = \cardinality m.
Proof.
  intros K E R O V m.
  leibniz (conversion1.into.list.factorization &m) in |- *.
  match &m with | introduction t p end.
  ipso (Tree.Binary.Law.conversion.size (&t \into Tree.Binary (&K \Product &V))).
Qed.

(* The pairs come in increasing order of their keys. *)
(* Map.Avl.Law.conversion.order *)
Theorem order
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (m : Avl K V),
      List.Sorted
        (\fun (p : K \Product V) (q : K \Product V) .
          ((\pi_1 p) \precedes (\pi_1 q)))
        (m \into \List[K \Product V]).
Proof.
  intros K E V R O m.
  leibniz (conversion1.into.list.factorization &m) in |- *.
  match &m with | introduction t p end.
  let proof o
    : Tree.Avl.Ordered &R (Tree.Avl.map \pi_1 &t)
    := order (Map.Avl.introduction &t &p).
  unfold Tree.Avl.Ordered in &o.
  leibniz (Tree.Avl.Law.mapping.commutation.conversion.tree \pi_1 &t) in &o.
  let proof s
    := Tree.Bst.Law.order.sortedness (\pi_1 \map (&t \into Tree.Binary (&K \Product &V))) &o.
  leibniz
    (Tree.Binary.Law.conversion.mapping \pi_1 (&t \into Tree.Binary (&K \Product &V))) in &s.
  leibniz (conversion1.into.avl.computation &t &p) in |- *.
  let proof facto
    := modus aequans
        (List.Law.sortedness.mapping
          (\precedes) \pi_1
          (&t \into Tree.Binary (&K \Product &V) \into \List[&K \Product &V])),
        &s.
  ipso facto.
Qed.

(* [m] holds [v] at [k] exactly when the pair is one of [m \into \List[K \Product V]]. *)
(* Map.Avl.Law.conversion.retrieval *)
Theorem retrieval
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (k : K) (v : V) (m : Avl K V),
      find k m = Some v \Biconditional ((k \product v) \in (m \into \List[K \Product V]))%list.
Proof.
  intros K E V R O k v m.
  leibniz (conversion1.into.list.factorization &m) in |- *.
  let proof o
    : Tree.Avl.Ordered &R (Tree.Avl.map \pi_1 (&m \into Tree.Avl (&K \Product &V)))
    := Law2.order &m.
  let proof found := tree.search.specification &k &v (&m \into Tree.Avl (&K \Product &V)) &o.
  let proof listed
    := Tree.Binary.Law.conversion.membership
        (&k \product &v)
        (&m \into Tree.Avl (&K \Product &V) \into Tree.Binary (&K \Product &V)).
  ipso (Biconditional.Law.transitivity &found &listed).
Qed.

Module list. (* Map.Avl.Law.conversion.list *)

Module case. (* Map.Avl.Law.conversion.list.case *)

(* Map.Avl.Law.conversion.list.case.base *)
Theorem base
  : \forall {K : \Universe} {E : Comparable K} (V : \Universe) {R : K -> K -> \Prop}
      {O : Ordered R},
      (([]%list : \List[K \Product V]) \into Avl K V) = \empty.
Proof.
  intros K E V R O.
  quod idem est.
Qed.

End case. (* Map.Avl.Law.conversion.list.case *)

(* The last pair of the list is inserted last. *)
(* Map.Avl.Law.conversion.list.appending *)
Theorem appending
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (l : \List[K \Product V]) (p : K \Product V),
      (List.append p l) \into Avl K V
      = insert ((\pi_1 p) \product (\pi_2 p)) (l \into Avl K V).
Proof.
  intros K E V R O l p.
  euclid (List.append &p &l) \into Avl &K &V
    = List.fold.left
        (\fun (m : Avl &K &V) (q : &K \Product &V) . insert ((\pi_1 q) \product (\pi_2 q)) m)
        \empty (List.append &p &l)
        per definitionem
    = List.fold.left
        (\fun (m : Avl &K &V) (q : &K \Product &V) . insert ((\pi_1 q) \product (\pi_2 q)) m)
        \empty (&l ++ (&p :: []))%list
        per List.Law.appending.specification &p &l
    = List.fold.left
        (\fun (m : Avl &K &V) (q : &K \Product &V) . insert ((\pi_1 q) \product (\pi_2 q)) m)
        (List.fold.left
          (\fun (m : Avl &K &V) (q : &K \Product &V) . insert ((\pi_1 q) \product (\pi_2 q)) m)
          \empty &l)
        (&p :: [])%list
        per List.Law.folding.left.composition.over.concatenation
              (\fun (m : Avl &K &V) (q : &K \Product &V) .
                insert ((\pi_1 q) \product (\pi_2 q)) m)
              (\empty) &l (&p :: [])%list
    = insert ((\pi_1 &p) \product (\pi_2 &p)) (&l \into Avl &K &V)
        per definitionem.
Qed.

(* Map.Avl.Law.conversion.list.retrieval *)
Theorem retrieval
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (l : \List[K \Product V]) (k : K) (v : V),
      find k ((List.append (k \product v) l) \into Avl K V) = Some v.
Proof.
  intros K E V R O l k v.
  leibniz (conversion2.list.appending &l (&k \product &v)) in |- *.
  ipso (insertion.retrieval &k &v (&l \into Avl &K &V)).
Qed.

(* Map.Avl.Law.conversion.list.independence *)
Theorem independence
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (l : \List[K \Product V]) (p : K \Product V) (j : K),
      \neg (j = \pi_1 p) ->
      find j ((List.append p l) \into Avl K V) = find j (l \into Avl K V).
Proof.
  intros K E V R O l p j ne.
  leibniz (conversion2.list.appending &l &p) in |- *.
  let proof facto
    := insertion.independence
        &j (\pi_1 &p) (\pi_2 &p) (&l \into Avl &K &V) &ne.
  ipso facto.
Qed.

End list. (* Map.Avl.Law.conversion.list *)

End conversion2. (* Map.Avl.Law.conversion *)

Module conversion := conversion1 <+ conversion2. (* Map.Avl.Law.conversion *)

Module keys1. (* Map.Avl.Law.keys *)

Module list. (* Map.Avl.Law.keys.list *)

(* Map.Avl.Law.keys.list.order *)
Theorem order
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (m : Avl K V),
      List.Sorted (\precedes) (keys.list m).
Proof.
  intros K E V R O m.
  unfold keys.list in |- *.
  let proof facto
    := modus aequans
        (List.Law.sortedness.mapping (\precedes) \pi_1 (&m \into \List[&K \Product &V])),
        (conversion.order &m).
  ipso facto.
Qed.

(* Map.Avl.Law.keys.list.length *)
Theorem length
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (m : Avl K V),
      \cardinality (keys.list m) = \cardinality m.
Proof.
  intros K E R O V m.
  unfold keys.list in |- *.
  leibniz
    (List.Law.mapping.preservation.length \pi_1 (&m \into \List[&K \Product &V])) in |- *.
  ipso (conversion.size &m).
Qed.

(* A map holds a key exactly when the key is one of its keys. *)
(* Map.Avl.Law.keys.list.membership *)
Theorem membership
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (k : K) (m : Avl K V),
      k \in m \Biconditional k \in keys.list m.
Proof.
  intros K E V R O k m.
  let proof o
    : Tree.Avl.Ordered &R (Tree.Avl.map \pi_1 (&m \into Tree.Avl (&K \Product &V)))
    := Law2.order &m.
  let proof cs := membership.specification &k &m.
  let proof ks
    := List.Law.mapping.membership.specification \pi_1 &k (&m \into \List[&K \Product &V]).
  leibniz (conversion.into.list.factorization &m) in &ks.
  unfold keys.list in |- *.
  divide et impera.
  - intro c.
    modus aequans &cs, &c |- x.
    match &x with | introduction v e end.
    let proof ct
      := modus aequans
          (tree.search.specification &k &v (&m \into Tree.Avl (&K \Product &V)) &o), &e.
    let proof cl
      := modus aequans
          (Tree.Binary.Law.conversion.membership
            (&k \product &v)
            (&m \into Tree.Avl (&K \Product &V) \into Tree.Binary (&K \Product &V))),
          &ct.
    let proof facto
      := modus aequans &ks,
          (Exists.introduction
            (&k \product &v) (&cl \conj (Identity.reflexivity &k))).
    ipso facto.
  - intro c.
    modus aequans &ks, &c |- x.
    match &x with | introduction p w end.
    match &w with | cp e end.
    match &p with | introduction pk pv end.
    simpl &e.
    leibniz (symm &e) in &cp.
    let proof ct
      := modus aequans
          (Tree.Binary.Law.conversion.membership
            (&k \product &pv)
            (&m \into Tree.Avl (&K \Product &V) \into Tree.Binary (&K \Product &V))),
          &cp.
    let proof f
      := modus aequans
          (tree.search.specification &k &pv (&m \into Tree.Avl (&K \Product &V)) &o), &ct.
    ipso (modus aequans &cs, (Exists.introduction &pv &f)).
Qed.

End list. (* Map.Avl.Law.keys.list *)

End keys1. (* Map.Avl.Law.keys *)

Module values. (* Map.Avl.Law.values *)

(* Map.Avl.Law.values.length *)
Theorem length
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (m : Avl K V),
      \cardinality (values m) = \cardinality m.
Proof.
  intros K E R O V m.
  unfold values in |- *.
  leibniz
    (List.Law.mapping.preservation.length \pi_2 (&m \into \List[&K \Product &V])) in |- *.
  ipso (conversion.size &m).
Qed.

End values. (* Map.Avl.Law.values *)

Module mapping. (* Map.Avl.Law.mapping *)

(* Map.Avl.Law.mapping.search *)
Theorem search
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      {W : \Universe}
      (f : V -> W) (k : K) (m : Avl K V),
      find k (map f m) = f \map (find k m).
Proof.
  intros K E R O V W f k m.
  match &m with | introduction t p end.
  unfold find, map in |- *.
  leibniz
    -> (Law2.conversion.into.avl.computation &t &p),
    -> (Law2.conversion.into.avl.computation
          (Tree.Avl.map (Product.map.second &f) &t) (tree.mapping.validity &f &t &p))
    in |- *.
  rm &p.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) h end by Tree.Avl.induction;
    try? [quod idem est].
  match &b with | introduction bk bv end.
  simpl.
  match (&k <=> &bk) with | Less | Equal | Greater end.
  - ipso &IHl.
  - quod idem est.
  - ipso &IHr.
Qed.

(* Map.Avl.Law.mapping.membership *)
Theorem membership
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      {W : \Universe}
      (f : V -> W) (k : K) (m : Avl K V),
      test.member k (map f m) = test.member k m.
Proof.
  intros K E R O V W f k m.
  unfold test.member in |- *.
  leibniz (mapping.search &f &k &m) in |- *.
  match (find &k &m) with | | w end; quod idem est.
Qed.

(* Map.Avl.Law.mapping.keys *)
Theorem keys
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      {W : \Universe}
      (f : V -> W) (m : Avl K V),
      keys.list (map f m) = keys.list m.
Proof.
  intros K E R O V W f m.
  unfold keys.list in |- *.
  leibniz
    -> (Law2.conversion.into.list.factorization (map &f &m)),
    -> (Law2.conversion.into.list.factorization &m)
    in |- *.
  match &m with | introduction t p end.
  unfold map in |- *.
  leibniz
    -> (Law2.conversion.into.avl.computation &t &p),
    -> (Law2.conversion.into.avl.computation
          (Tree.Avl.map (Product.map.second &f) &t) (tree.mapping.validity &f &t &p))
    in |- *.
  euclid \pi_1 \map
          (((Tree.Avl.map (Product.map.second &f) &t) \into Tree.Binary (&K \Product &W))
            \into \List[&K \Product &W])
    = ((\pi_1 \map
          ((Tree.Avl.map (Product.map.second &f) &t) \into Tree.Binary (&K \Product &W)))
        \into \List[&K])
        per Tree.Binary.Law.conversion.mapping
              \pi_1 ((Tree.Avl.map (Product.map.second &f) &t) \into Tree.Binary (&K \Product &W))
    = (((Tree.Avl.map \pi_1 (Tree.Avl.map (Product.map.second &f) &t))
          \into Tree.Binary &K)
        \into \List[&K])
        per Tree.Avl.Law.mapping.commutation.conversion.tree
              \pi_1 (Tree.Avl.map (Product.map.second &f) &t)
    = ((Tree.Avl.map \pi_1 &t) \into Tree.Binary &K \into \List[&K])
        per tree.mapping.projection &f &t
    = ((\pi_1 \map (&t \into Tree.Binary (&K \Product &V))) \into \List[&K])
        per Tree.Avl.Law.mapping.commutation.conversion.tree \pi_1 &t
    = \pi_1 \map (&t \into Tree.Binary (&K \Product &V) \into \List[&K \Product &V])
        per Tree.Binary.Law.conversion.mapping \pi_1 (&t \into Tree.Binary (&K \Product &V)).
Qed.

(* Map.Avl.Law.mapping.values *)
Theorem values
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      {W : \Universe}
      (f : V -> W) (m : Avl K V),
      values (map f m) = f \map (values m).
Proof.
  intros K E R O V W f m.
  unfold values in |- *.
  leibniz
    -> (Law2.conversion.into.list.factorization (map &f &m)),
    -> (Law2.conversion.into.list.factorization &m)
    in |- *.
  match &m with | introduction t p end.
  unfold map in |- *.
  leibniz
    -> (Law2.conversion.into.avl.computation &t &p),
    -> (Law2.conversion.into.avl.computation
          (Tree.Avl.map (Product.map.second &f) &t) (tree.mapping.validity &f &t &p))
    in |- *.
  lemma same
    : \forall (q : &K \Product &V), \pi_2 (Product.map.second &f q) = &f (\pi_2 q).
  {
    intro q.
    match &q with | introduction a b end.
    quod idem est.
  }
  leibniz?
    (Tree.Binary.Law.conversion.mapping
        \pi_2 ((Tree.Avl.map (Product.map.second &f) &t) \into Tree.Binary (&K \Product &W))),
    (Tree.Binary.Law.conversion.mapping \pi_2 (&t \into Tree.Binary (&K \Product &V))),
    (Tree.Avl.Law.mapping.commutation.conversion.tree
        \pi_2 (Tree.Avl.map (Product.map.second &f) &t)),
    (Tree.Avl.Law.mapping.commutation.conversion.tree \pi_2 &t),
    (Tree.Binary.Law.conversion.mapping
        &f ((Tree.Avl.map \pi_2 &t) \into Tree.Binary &V)),
    (Tree.Avl.Law.mapping.commutation.conversion.tree &f (Tree.Avl.map \pi_2 &t)),
    (Tree.Avl.Law.mapping.composition (Product.map.second &f) \pi_2 &t),
    (Tree.Avl.Law.mapping.composition \pi_2 &f &t),
    (Tree.Avl.Law.mapping.extensionality
      (\pi_2 \compose Product.map.second &f)
      (&f \compose \pi_2) &t &same)
    in |- *.
  quod idem est.
Qed.

(* Map.Avl.Law.mapping.conversion *)
Theorem conversion
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      {W : \Universe}
      (f : V -> W) (m : Avl K V),
      (map f m) \into \List[K \Product W]
      = (Product.map.second f) \map (m \into \List[K \Product V]).
Proof.
  intros K E R O V W f m.
  leibniz
    -> (Law2.conversion.into.list.factorization (map &f &m)),
    -> (Law2.conversion.into.list.factorization &m)
    in |- *.
  match &m with | introduction t p end.
  unfold map in |- *.
  leibniz
    -> (Law2.conversion.into.avl.computation &t &p),
    -> (Law2.conversion.into.avl.computation
          (Tree.Avl.map (Product.map.second &f) &t) (tree.mapping.validity &f &t &p))
    in |- *.
  leibniz
    -> (Tree.Avl.Law.mapping.commutation.conversion.tree (Product.map.second &f) &t),
    -> (Tree.Binary.Law.conversion.mapping
          (Product.map.second &f) (&t \into Tree.Binary (&K \Product &V)))
    in |- *.
  quod idem est.
Qed.

(* Map.Avl.Law.mapping.size *)
Theorem size
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      {W : \Universe}
      (f : V -> W) (m : Avl K V),
      \cardinality (map f m) = \cardinality m.
Proof.
  intros K E R O V W f m.
  leibniz
    -> (Law2.size.specification (map &f &m)),
    -> (Law2.size.specification &m)
    in |- *.
  match &m with | introduction t p end.
  unfold size, map in |- *.
  leibniz
    -> (Law2.conversion.into.avl.computation &t &p),
    -> (Law2.conversion.into.avl.computation
          (Tree.Avl.map (Product.map.second &f) &t) (tree.mapping.validity &f &t &p))
    in |- *.
  ipso (Tree.Avl.Law.mapping.preservation.size (Product.map.second &f) &t).
Qed.

(* Map.Avl.Law.mapping.congruence *)
Theorem congruence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      {W : \Universe}
      (f : V -> W) (m1 : Avl K V) (m2 : Avl K V),
      EquivalentTo m1 m2 -> EquivalentTo (map f m1) (map f m2).
Proof.
  intros K E R O V W f m1 m2 h.
  unfold EquivalentTo in &h |- *.
  intro k.
  leibniz
    -> (mapping.search &f &k &m1),
    -> (mapping.search &f &k &m2),
    -> (&h &k)
    in |- *.
  quod idem est.
Qed.

End mapping. (* Map.Avl.Law.mapping *)

Module filtering. (* Map.Avl.Law.filtering *)

(* Map.Avl.Law.filtering.retrieval *)
Theorem retrieval
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (p : K -> V -> \Bool) (k : K) (v : V) (m : Avl K V),
      find k (filter p m) = Some v \Biconditional find k m = Some v \Conjunction p k v = true.
Proof.
  intros K E V R O p k v m.
  lemma general
    : \forall (l : \List[&K \Product &V]) (acc : Avl &K &V),
        find &k
          (List.fold.left
            (\fun (a : Avl &K &V) (q : &K \Product &V) .
              match &p (\pi_1 q) (\pi_2 q) with
              | true  => a
              | false => remove (\pi_1 q) a
              end)
            acc l)
          = Some &v
        \Biconditional find &k acc = Some &v
            \Conjunction (\forall (w : &V),
                            ((&k \product w) \in l)%list -> &p &k w = true).
  {
    intro l.
    match &l with | | q l' by IH end by List.induction.
    - intro acc.
      simpl.
      divide et impera.
      + intro f.
        lemma none : \forall (w : &V), \Falsum -> &p &k w = true.
        {
          quod est absurdum.
        }
        conj &f, &none.
      + intro h.
        match &h with | f _ end.
        ipso &f.
    - intro acc.
      match &q with | introduction j u end.
      simpl.
      match (&p &j &u) with | | end |- c.
      + let proof i := &IH &acc.
        divide et impera.
        * intro h.
          modus aequans &i, &h |- both.
          match &both with | fa rest end.
          lemma every
            : \forall (w : &V),
                ((&k \product w) = (&j \product &u)
                  \Disjunction ((&k \product w) \in &l')%list)
                -> &p &k w = true.
          {
            intros w d.
            match &d with | e | mk end.
            - match (Product.Law.injectivity &e) with | kj wu end.
              leibniz
                -> &kj,
                -> &wu
                in |- *.
              ipso &c.
            - ipso (&rest &w &mk).
          }
          conj &fa, &every.
        * intro h.
          match &h with | fa every end.
          lemma rest
            : \forall (w : &V),
                ((&k \product w) \in &l')%list -> &p &k w = true.
          {
            intros w mk.
            ipso (&every &w (_ \disj &mk)).
          }
          ipso (modus aequans &i, (&fa \conj &rest)).
      + let proof i := &IH (remove &j &acc).
        match (&k == &j) with | true | false end |- d.
        * modus aequans (Setoid.Decidable.reflection &k &j), &d |- kj.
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
            let proof pu := &every &u ((refl (&j \product &u)) \disj _).
            leibniz &c in &pu.
            ex &pu quodlibet.
        * modus aequans (Setoid.Decidable.Law.equality.refutation &k &j), &d |- nkj.
          let proof same := removal.independence &k &j &acc &nkj.
          leibniz &same in &i.
          divide et impera.
          --
            intro h.
            modus aequans &i, &h |- both.
            match &both with | fa rest end.
            lemma every
              : \forall (w : &V),
                  ((&k \product w) = (&j \product &u)
                    \Disjunction ((&k \product w) \in &l')%list)
                  -> &p &k w = true.
            {
              intros w e.
              match &e with | ek | mk end.
              - match (Product.Law.injectivity &ek) with | kj _ end.
                ex (&nkj &kj) quodlibet.
              - ipso (&rest &w &mk).
            }
            conj &fa, &every.
          --
            intro h.
            match &h with | fa every end.
            lemma rest
              : \forall (w : &V),
                  ((&k \product w) \in &l')%list -> &p &k w = true.
            {
              intros w mk.
              ipso (&every &w (_ \disj &mk)).
            }
            ipso (modus aequans &i, (&fa \conj &rest)).
  }
  let proof g := &general (&m \into \List[&K \Product &V]) &m.
  divide et impera.
  - intro h.
    modus aequans &g, &h |- both.
    match &both with | fa every end.
    let proof facto
      := &fa \conj (&every &v (modus aequans (conversion.retrieval &k &v &m), &fa)).
    ipso facto.
  - intro h.
    match &h with | fa pv end.
    lemma every
      : \forall (w : &V),
          ((&k \product w) \in (&m \into \List[&K \Product &V]))%list
          -> &p &k w = true.
    {
      intros w mk.
      modus aequans (conversion.retrieval &k &w &m), &mk |- fw.
      leibniz &fa in &fw.
      let proof vw := Option.Law.some.injectivity &fw.
      leibniz (symm &vw) in |- *.
      ipso &pv.
    }
    ipso (modus aequans &g, (&fa \conj &every)).
Qed.

(* Map.Avl.Law.filtering.congruence *)
Theorem congruence
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (p : K -> V -> \Bool) (m1 : Avl K V) (m2 : Avl K V),
      EquivalentTo m1 m2 -> EquivalentTo (filter p m1) (filter p m2).
Proof.
  intros K E V R O p m1 m2 h.
  unfold EquivalentTo in &h |- *.
  intro k.
  match (find &k (filter &p &m1)) with | | v end |- f1.
  - match (find &k (filter &p &m2)) with | | w end |- f2; try? [quod idem est].
    modus aequans (filtering.retrieval &p &k &w &m2), &f2 |- z.
    match &z with | fw pw end.
    leibniz (symm (&h &k)) in &fw.
    modus aequans (filtering.retrieval &p &k &w &m1), (&fw \conj &pw) |- g.
    ex (trans (symm &f1), &g) quodlibet.
  - modus aequans (filtering.retrieval &p &k &v &m1), &f1 |- z.
    match &z with | fv pv end.
    leibniz (&h &k) in &fv.
    modus aequans (filtering.retrieval &p &k &v &m2), (&fv \conj &pv) |- g.
    ipso &g.
Qed.

End filtering. (* Map.Avl.Law.filtering *)

(* A map holds no key exactly when its AVL tree holds no pair. *)
(* Map.Avl.Law.tree_vacancy *)
#[local]
Lemma tree_vacancy
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (m : Avl K V),
      (\forall (b : K \Product V),
          b \notin (m \into Tree.Avl (K \Product V) \into Tree.Binary (K \Product V)))
      \Biconditional (\forall (k : K), find k m = None).
Proof.
  intros K E V R O m.
  let proof o := Law2.order &m.
  let proof search
    := \fun (j : &K) (w : &V) .
        tree.search.specification j w (&m \into Tree.Avl (&K \Product &V)) &o.
  divide et impera.
  - intros empty k.
    match (find &k &m) with | None | Some v end |- found; try? [quod idem est].
    let proof c := modus aequans (&search &k &v), &found.
    ex (&empty (&k \product &v) &c) quodlibet.
  - intros none b.
    intro c.
    match &b with | introduction j w end.
    let proof found
      : find &j &m = Some &w
      := modus aequans (&search &j &w), &c.
    leibniz (&none &j) in &found.
    ex &found quodlibet.
Qed.

Module minimum. (* Map.Avl.Law.minimum *)

Module absence. (* Map.Avl.Law.minimum.absence *)

(* Map.Avl.Law.minimum.absence.specification *)
Theorem specification
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (m : Avl K V),
      minimum m = None \Biconditional (\forall (k : K), find k m = None).
Proof.
  intros K E V R O m.
  let proof lookup
    := Tree.Avl.Law.minimum.absence.specification (&m \into Tree.Avl (&K \Product &V)).
  divide et impera.
  - intro e.
    modus aequans &lookup, &e |- empty.
    ipso (modus aequans (tree_vacancy &m), &empty).
  - intro none.
    modus aequans (tree_vacancy &m), &none |- empty.
    ipso (modus aequans &lookup, &empty).
Qed.

End absence. (* Map.Avl.Law.minimum.absence *)

(* Map.Avl.Law.minimum.specification *)
Theorem specification
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (k : K) (v : V) (m : Avl K V),
      minimum m = Some (k \product v)
      \Biconditional find k m = Some v
          \Conjunction (\forall (j : K) (w : V), find j m = Some w -> Closure.Reflexive R k j).
Proof.
  intros K E V R O k v m.
  let proof o := Law2.order &m.
  let proof search
    := \fun (j : &K) (w : &V) .
        tree.search.specification j w (&m \into Tree.Avl (&K \Product &V)) &o.
  let proof lookup
    := Tree.Avl.Law.minimum.specification
        \pi_1 (&k \product &v) (&m \into Tree.Avl (&K \Product &V)) &o.
  divide et impera.
  - intro e.
    modus aequans &lookup, &e |- d.
    match &d with | c least end.
    let proof found := modus aequans (&search &k &v), &c.
    lemma least'
      : \forall (j : &K) (w : &V), find j &m = Some w -> Closure.Reflexive &R &k j.
    {
      intros j w fj.
      let proof cj := modus aequans (&search &j &w), &fj.
      ipso (&least (&j \product &w) &cj).
    }
    conj &found, &least'.
  - intro d.
    match &d with | found least end.
    let proof c := modus aequans (&search &k &v), &found.
    lemma least'
      : \forall (b : &K \Product &V),
          b \in (&m \into Tree.Avl (&K \Product &V) \into Tree.Binary (&K \Product &V))
          -> Closure.Reflexive &R &k (\pi_1 b).
    {
      intros b cb.
      match &b with | introduction j w end.
      let proof fj := modus aequans (&search &j &w), &cb.
      ipso (&least &j &w &fj).
    }
    ipso (modus aequans &lookup, (&c \conj &least')).
Qed.

End minimum. (* Map.Avl.Law.minimum *)

Module maximum. (* Map.Avl.Law.maximum *)

Module absence. (* Map.Avl.Law.maximum.absence *)

(* Map.Avl.Law.maximum.absence.specification *)
Theorem specification
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (m : Avl K V),
      maximum m = None \Biconditional (\forall (k : K), find k m = None).
Proof.
  intros K E V R O m.
  let proof lookup
    := Tree.Avl.Law.maximum.absence.specification (&m \into Tree.Avl (&K \Product &V)).
  divide et impera.
  - intro e.
    modus aequans &lookup, &e |- empty.
    ipso (modus aequans (tree_vacancy &m), &empty).
  - intro none.
    modus aequans (tree_vacancy &m), &none |- empty.
    ipso (modus aequans &lookup, &empty).
Qed.

End absence. (* Map.Avl.Law.maximum.absence *)

(* Map.Avl.Law.maximum.specification *)
Theorem specification
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (k : K) (v : V) (m : Avl K V),
      maximum m = Some (k \product v)
      \Biconditional find k m = Some v
          \Conjunction (\forall (j : K) (w : V), find j m = Some w -> Closure.Reflexive R j k).
Proof.
  intros K E V R O k v m.
  let proof o := Law2.order &m.
  let proof search
    := \fun (j : &K) (w : &V) .
        tree.search.specification j w (&m \into Tree.Avl (&K \Product &V)) &o.
  let proof lookup
    := Tree.Avl.Law.maximum.specification
        \pi_1 (&k \product &v) (&m \into Tree.Avl (&K \Product &V)) &o.
  divide et impera.
  - intro e.
    modus aequans &lookup, &e |- d.
    match &d with | c greatest end.
    let proof found := modus aequans (&search &k &v), &c.
    lemma greatest'
      : \forall (j : &K) (w : &V), find j &m = Some w -> Closure.Reflexive &R j &k.
    {
      intros j w fj.
      let proof cj := modus aequans (&search &j &w), &fj.
      ipso (&greatest (&j \product &w) &cj).
    }
    conj &found, &greatest'.
  - intro d.
    match &d with | found greatest end.
    let proof c := modus aequans (&search &k &v), &found.
    lemma greatest'
      : \forall (b : &K \Product &V),
          b \in (&m \into Tree.Avl (&K \Product &V) \into Tree.Binary (&K \Product &V))
          -> Closure.Reflexive &R (\pi_1 b) &k.
    {
      intros b cb.
      match &b with | introduction j w end.
      let proof fj := modus aequans (&search &j &w), &cb.
      ipso (&greatest &j &w &fj).
    }
    ipso (modus aequans &lookup, (&c \conj &greatest')).
Qed.

End maximum. (* Map.Avl.Law.maximum *)

Module floor. (* Map.Avl.Law.floor *)

Module absence. (* Map.Avl.Law.floor.absence *)

(* Map.Avl.Law.floor.absence.specification *)
Theorem specification
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (k : K) (m : Avl K V),
      floor k m = None \Biconditional (\forall (j : K) (w : V), find j m = Some w -> R k j).
Proof.
  intros K E V R O k m.
  let proof o := Law2.order &m.
  let proof search
    := \fun (j : &K) (w : &V) .
        tree.search.specification j w (&m \into Tree.Avl (&K \Product &V)) &o.
  let proof lookup
    := Tree.Avl.Law.floor.absence.specification \pi_1 &k (&m \into Tree.Avl (&K \Product &V)) &o.
  divide et impera.
  - intros e j w fj.
    modus aequans &lookup, &e |- above.
    let proof cj := modus aequans (&search &j &w), &fj.
    ipso (&above (&j \product &w) &cj).
  - intro above.
    lemma above'
      : \forall (b : &K \Product &V),
          b \in (&m \into Tree.Avl (&K \Product &V) \into Tree.Binary (&K \Product &V))
          -> &R &k (\pi_1 b).
    {
      intros b cb.
      match &b with | introduction j w end.
      let proof fj := modus aequans (&search &j &w), &cb.
      ipso (&above &j &w &fj).
    }
    ipso (modus aequans &lookup, &above').
Qed.

End absence. (* Map.Avl.Law.floor.absence *)

(* Map.Avl.Law.floor.specification *)
Theorem specification
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (k : K) (k' : K) (v : V) (m : Avl K V),
      floor k m = Some (k' \product v)
      \Biconditional find k' m = Some v
          \Conjunction Closure.Reflexive R k' k
          \Conjunction (\forall (j : K), R k' j -> Closure.Reflexive R j k -> find j m = None).
Proof.
  intros K E V R O k k' v m.
  let proof o := Law2.order &m.
  let proof search
    := \fun (j : &K) (w : &V) .
        tree.search.specification j w (&m \into Tree.Avl (&K \Product &V)) &o.
  let proof lookup
    := Tree.Avl.Law.floor.specification
        \pi_1 &k (&k' \product &v) (&m \into Tree.Avl (&K \Product &V)) &o.
  divide et impera.
  - intro e.
    modus aequans &lookup, &e |- d.
    match &d with | c rest end.
    match &rest with | below between end.
    let proof found := modus aequans (&search &k' &v), &c.
    lemma absent
      : \forall (j : &K), &R &k' j -> Closure.Reflexive &R j &k -> find j &m = None.
    {
      intros j g r.
      match (find &j &m) with | None | Some w end |- fj; try? [quod idem est].
      let proof cj := modus aequans (&search &j &w), &fj.
      ex (&between (&j \product &w) &cj &g &r) quodlibet.
    }
    ipso (&found \conj (&below \conj &absent)).
  - intro d.
    match &d with | found rest end.
    match &rest with | below absent end.
    let proof c := modus aequans (&search &k' &v), &found.
    lemma between
      : \forall (b : &K \Product &V),
          b \in (&m \into Tree.Avl (&K \Product &V) \into Tree.Binary (&K \Product &V))
          -> &R &k' (\pi_1 b) -> \neg Closure.Reflexive &R (\pi_1 b) &k.
    {
      intros b cb g.
      match &b with | introduction j w end.
      intro r.
      let proof fj
        : find &j &m = Some &w
        := modus aequans (&search &j &w), &cb.
      leibniz (&absent &j &g &r) in &fj.
      ex &fj quodlibet.
    }
    ipso (modus aequans &lookup, (&c \conj (&below \conj &between))).
Qed.

End floor. (* Map.Avl.Law.floor *)

Module ceiling. (* Map.Avl.Law.ceiling *)

Module absence. (* Map.Avl.Law.ceiling.absence *)

(* Map.Avl.Law.ceiling.absence.specification *)
Theorem specification
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (k : K) (m : Avl K V),
      ceiling k m = None \Biconditional (\forall (j : K) (w : V), find j m = Some w -> R j k).
Proof.
  intros K E V R O k m.
  let proof o := Law2.order &m.
  let proof search
    := \fun (j : &K) (w : &V) .
        tree.search.specification j w (&m \into Tree.Avl (&K \Product &V)) &o.
  let proof lookup
    := Tree.Avl.Law.ceiling.absence.specification \pi_1 &k (&m \into Tree.Avl (&K \Product &V)) &o.
  divide et impera.
  - intros e j w fj.
    modus aequans &lookup, &e |- below.
    let proof cj := modus aequans (&search &j &w), &fj.
    ipso (&below (&j \product &w) &cj).
  - intro below.
    lemma below'
      : \forall (b : &K \Product &V),
          b \in (&m \into Tree.Avl (&K \Product &V) \into Tree.Binary (&K \Product &V))
          -> &R (\pi_1 b) &k.
    {
      intros b cb.
      match &b with | introduction j w end.
      let proof fj := modus aequans (&search &j &w), &cb.
      ipso (&below &j &w &fj).
    }
    ipso (modus aequans &lookup, &below').
Qed.

End absence. (* Map.Avl.Law.ceiling.absence *)

(* Map.Avl.Law.ceiling.specification *)
Theorem specification
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (k : K) (k' : K) (v : V) (m : Avl K V),
      ceiling k m = Some (k' \product v)
      \Biconditional find k' m = Some v
          \Conjunction Closure.Reflexive R k k'
          \Conjunction (\forall (j : K), R j k' -> Closure.Reflexive R k j -> find j m = None).
Proof.
  intros K E V R O k k' v m.
  let proof o := Law2.order &m.
  let proof search
    := \fun (j : &K) (w : &V) .
        tree.search.specification j w (&m \into Tree.Avl (&K \Product &V)) &o.
  let proof lookup
    := Tree.Avl.Law.ceiling.specification
        \pi_1 &k (&k' \product &v) (&m \into Tree.Avl (&K \Product &V)) &o.
  divide et impera.
  - intro e.
    modus aequans &lookup, &e |- d.
    match &d with | c rest end.
    match &rest with | above between end.
    let proof found := modus aequans (&search &k' &v), &c.
    lemma absent
      : \forall (j : &K), &R j &k' -> Closure.Reflexive &R &k j -> find j &m = None.
    {
      intros j g r.
      match (find &j &m) with | None | Some w end |- fj; try? [quod idem est].
      let proof cj := modus aequans (&search &j &w), &fj.
      ex (&between (&j \product &w) &cj &g &r) quodlibet.
    }
    ipso (&found \conj (&above \conj &absent)).
  - intro d.
    match &d with | found rest end.
    match &rest with | above absent end.
    let proof c := modus aequans (&search &k' &v), &found.
    lemma between
      : \forall (b : &K \Product &V),
          b \in (&m \into Tree.Avl (&K \Product &V) \into Tree.Binary (&K \Product &V))
          -> &R (\pi_1 b) &k' -> \neg Closure.Reflexive &R &k (\pi_1 b).
    {
      intros b cb g.
      match &b with | introduction j w end.
      intro r.
      let proof fj
        : find &j &m = Some &w
        := modus aequans (&search &j &w), &cb.
      leibniz (&absent &j &g &r) in &fj.
      ex &fj quodlibet.
    }
    ipso (modus aequans &lookup, (&c \conj (&above \conj &between))).
Qed.

End ceiling. (* Map.Avl.Law.ceiling *)

Module union. (* Map.Avl.Law.union *)

(* At a key of both maps the union holds the merged value; at any other key, the value of
 * the map that holds one.
 *)
(* Map.Avl.Law.union.retrieval *)
Theorem retrieval
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (f : V -> V -> V) (k : K) (m1 : Avl K V)
      (m2 : Avl K V),
      find k (union f m1 m2) = Option.adjoin f (find k m1) (find k m2).
Proof.
  intros K E V R O f k m1 m2.
  lemma unvisited
    : \forall (g : &K -> &V -> &V) (i : &K) (l : \List[&K \Product &V]) (acc : Avl &K &V),
        (\forall (w : &V), \neg ((i \product w) \in l)%list)
        -> find i
            (List.fold.left
              (\fun (a : Avl &K &V) (p : &K \Product &V) .
                insert ((\pi_1 p) \product (g (\pi_1 p) (\pi_2 p))) a)
              acc l)
          = find i acc.
  {
    intros g i l.
    match &l with | | q l' by IH end by List.induction.
    - intros acc h.
      quod idem est.
    - intros acc h.
      match &q with | introduction j w end.
      lemma ne : \neg (&i = &j).
      {
        intro e.
        lemma c
          : ((&i \product &w) \in ((&j \product &w) :: &l'))%list.
        {
          leibniz &e in |- *.
          ipso ((Identity.reflexivity (&j \product &w)) \disj _).
        }
        ex (&h &w &c) quodlibet.
      }
      lemma h' : \forall (u : &V), \neg ((&i \product u) \in &l')%list.
      {
        intro u.
        intro c.
        lemma c'
          : ((&i \product u) \in ((&j \product &w) :: &l'))%list.
        {
          disj _, &c.
        }
        ex (&h u &c') quodlibet.
      }
      let proof facto
        := Identity.transitivity
            (&IH (insert (&j \product (&g &j &w)) acc) &h')
            (insertion.independence &i &j (&g &j &w) acc &ne).
      ipso facto.
  }
  lemma visited
    : \forall (g : &K -> &V -> &V) (i : &K) (w : &V) (l : \List[&K \Product &V])
        (acc : Avl &K &V),
        List.Sorted
          (\fun (p : &K \Product &V) (q : &K \Product &V) .
            ((\pi_1 p) \precedes (\pi_1 q)))
          l
        -> ((i \product w) \in l)%list
        -> find i
            (List.fold.left
              (\fun (a : Avl &K &V) (p : &K \Product &V) .
                insert ((\pi_1 p) \product (g (\pi_1 p) (\pi_2 p))) a)
              acc l)
          = Some (g i w).
  {
    intros g i w l.
    match &l with | | q l' by IH end by List.induction.
    - quod est absurdum.
    - intros acc s c.
      match &q with | introduction j u end.
      simpl &s.
      match &s with | below s' end.
      leibniz (List.Law.membership.case.recurrence (&i \product &w) (&j \product &u) &l') in &c.
      match &c with | e | c' end.
      + let proof ij := congru \pi_1, &e.
        let proof wu := congru \pi_2, &e.
        simpl &ij, &wu.
        leibniz
          -> &ij,
          -> &wu
          in |- *.
        lemma none : \forall (z : &V), \neg ((&j \product z) \in &l')%list.
        {
          intro z.
          intro cz.
          let proof b
            : (&j \precedes &j) = true
            := List.Law.quantification.all.forward.specification &below (&j \product z) &cz.
          let proof r := modus aequans (Ordered.reflection &j &j), &b.
          ex (Ordered.irreflexivity &j &r) quodlibet.
        }
        let proof facto
          := Identity.transitivity
              (&unvisited &g &j &l' (insert (&j \product (&g &j &u)) acc) &none)
              (insertion.retrieval &j (&g &j &u) acc).
        ipso facto.
      + ipso (&IH (insert (&j \product (&g &j &u)) acc) &s' &c').
  }
  let g : &K -> &V -> &V
    := \fun (j : &K) (v2 : &V) .
        match find j &m1 with
        | None    => v2
        | Some v1 => &f v1 v2
        end.
  match (find &k &m2) with | None | Some w end |- found.
  - lemma h
      : \forall (w : &V), \neg ((&k \product w) \in (&m2 \into \List[&K \Product &V]))%list.
    {
      intro w.
      intro c.
      modus aequans (conversion.retrieval &k w &m2), &c |- e.
      leibniz &found in &e.
      ex &e quodlibet.
    }
    lemma kept : find &k (union &f &m1 &m2) = find &k &m1.
    {
      ipso (&unvisited &g &k (&m2 \into \List[&K \Product &V]) &m1 &h).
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
      let proof facto
        := &visited &g &k &w (&m2 \into \List[&K \Product &V]) &m1 (conversion.order &m2) &c.
      ipso facto.
    }
    leibniz &merged in |- *.
    match (find &k &m1) with | None | Some v1 end; quod idem est.
Qed.

(* The laws of an algebra hold of a union up to [EquivalentTo]. *)
(* Map.Avl.Law.union.membership *)
Theorem membership
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (f : V -> V -> V) (k : K) (m1 : Avl K V) (m2 : Avl K V),
      k \in union f m1 m2 \Biconditional k \in m1 \Disjunction k \in m2.
Proof.
  intros K E V R O f k m1 m2.
  lemma decided
    : test.member &k (union &f &m1 &m2) = true
      \Biconditional test.member &k &m1 = true \Disjunction test.member &k &m2 = true.
  {
    unfold test.member in |- *.
    leibniz (retrieval &f &k &m1 &m2) in |- *.
    match (find &k &m1) with | | a end; match (find &k &m2) with | | b end; simpl.
    - divide et impera.
      + quod est absurdum.
      + intro d.
        match &d with | e | e end; ex &e quodlibet.
    - divide et impera.
      + intro t.
        disj _, &t.
      + intro d.
        quod idem est.
    - divide et impera.
      + intro t.
        disj &t, _.
      + intro d.
        quod idem est.
    - divide et impera.
      + intro t.
        disj &t, _.
      + intro d.
        quod idem est.
  }
  ipso &decided.
Qed.

(* Map.Avl.Law.union.associativity *)
Theorem associativity
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (f : V -> V -> V) {S : Semi.Group f}
      (m1 : Avl K V) (m2 : Avl K V) (m3 : Avl K V),
      EquivalentTo (union f (union f m1 m2) m3) (union f m1 (union f m2 m3)).
Proof.
  intros K E V R O f S m1 m2 m3.
  unfold EquivalentTo in |- *.
  intro k.
  euclid find &k (union &f (union &f &m1 &m2) &m3)
    = Option.adjoin &f (find &k (union &f &m1 &m2)) (find &k &m3)
      per retrieval &f &k (union &f &m1 &m2) &m3
    = Option.adjoin &f (Option.adjoin &f (find &k &m1) (find &k &m2)) (find &k &m3)
      per retrieval &f &k &m1 &m2
    = Option.adjoin &f (find &k &m1) (Option.adjoin &f (find &k &m2) (find &k &m3))
      per Option.Law.adjoining.associativity (op := &f) (find &k &m1) (find &k &m2) (find &k &m3)
    = Option.adjoin &f (find &k &m1) (find &k (union &f &m2 &m3))
      per retrieval &f &k &m2 &m3
    = find &k (union &f &m1 (union &f &m2 &m3))
      per retrieval &f &k &m1 (union &f &m2 &m3).
Qed.

(* Map.Avl.Law.union.commutativity *)
Theorem commutativity
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (f : V -> V -> V) {C : Commutative f} (m1 : Avl K V) (m2 : Avl K V),
      EquivalentTo (union f m1 m2) (union f m2 m1).
Proof.
  intros K E V R O f C m1 m2.
  unfold EquivalentTo in |- *.
  intro k.
  leibniz (retrieval &f &k &m1 &m2) in |- *.
  leibniz (retrieval &f &k &m2 &m1) in |- *.
  ipso (Option.Law.adjoining.commutativity _ _).
Qed.

(* Map.Avl.Law.union.idempotence *)
Theorem idempotence
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (f : V -> V -> V) {D : Idempotent f} (m : Avl K V),
      EquivalentTo (union f m m) m.
Proof.
  intros K E V R O f D m.
  unfold EquivalentTo in |- *.
  intro k.
  leibniz (retrieval &f &k &m &m) in |- *.
  ipso (Option.Law.adjoining.idempotence _).
Qed.

Module left. (* Map.Avl.Law.union.left *)

(* Map.Avl.Law.union.left.identity *)
Theorem identity
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (f : V -> V -> V) (m : Avl K V),
      EquivalentTo (union f \empty m) m.
Proof.
  intros K E V R O f m.
  unfold EquivalentTo in |- *.
  intro k.
  leibniz (retrieval &f &k \empty &m) in |- *.
  leibniz (empty1.search &V &k) in |- *.
  ipso (Option.Law.adjoining.left.identity &f _).
Qed.

End left. (* Map.Avl.Law.union.left *)

Module right. (* Map.Avl.Law.union.right *)

(* Map.Avl.Law.union.right.identity *)
Theorem identity
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (f : V -> V -> V) (m : Avl K V),
      EquivalentTo (union f m \empty) m.
Proof.
  intros K E V R O f m.
  unfold EquivalentTo in |- *.
  intro k.
  leibniz (retrieval &f &k &m \empty) in |- *.
  leibniz (empty1.search &V &k) in |- *.
  ipso (Option.Law.adjoining.right.identity &f _).
Qed.

End right. (* Map.Avl.Law.union.right *)

End union. (* Map.Avl.Law.union *)

Module intersection. (* Map.Avl.Law.intersection *)

(* Map.Avl.Law.intersection.retrieval *)
Theorem retrieval
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (f : V -> V -> V) (k : K) (m1 : Avl K V) (m2 : Avl K V),
      find k (intersection f m1 m2)
      = (find k m1) \bind (\fun (a : V) . (f a) \map (find k m2)).
Proof.
  intros K E V R O f k m1 m2.
  (* A key with no pair in [l] keeps the value it had in [acc]. *)
  lemma unvisited
    : \forall (i : &K) (l : \List[&K \Product &V]) (acc : Avl &K &V),
        (\forall (w : &V), \neg ((i \product w) \in l)%list)
        -> find i
            (List.fold.left
              (\fun (a : Avl &K &V) (p : &K \Product &V) .
                match find (\pi_1 p) &m2 with
                | None    => a
                | Some v2 => insert ((\pi_1 p) \product (&f (\pi_2 p) v2)) a
                end)
              acc l)
          = find i acc.
  {
    intros i l.
    match &l with | | q l' by IH end by List.induction.
    - intros acc h.
      quod idem est.
    - intros acc h.
      match &q with | introduction j w end.
      lemma ne : \neg (&i = &j).
      {
        intro e.
        lemma c : ((&i \product &w) \in ((&j \product &w) :: &l'))%list.
        {
          leibniz &e in |- *.
          ipso ((Identity.reflexivity (&j \product &w)) \disj _).
        }
        ex (&h &w &c) quodlibet.
      }
      lemma h' : \forall (u : &V), \neg ((&i \product u) \in &l')%list.
      {
        intro u.
        intro c.
        lemma c' : ((&i \product u) \in ((&j \product &w) :: &l'))%list.
        {
          disj _, &c.
        }
        ex (&h u &c') quodlibet.
      }
      simpl.
      match (find &j &m2) with | | v2 end.
      + ipso (&IH acc &h').
      + let proof facto
          := Identity.transitivity
              (&IH (insert (&j \product (&f &w &v2)) acc) &h')
              (insertion.independence &i &j (&f &w &v2) acc &ne).
        ipso facto.
  }
  (* The pair at [i] in a list sorted by key is merged with the value of [m2], if any. *)
  lemma visited
    : \forall (i : &K) (w : &V) (l : \List[&K \Product &V]) (acc : Avl &K &V),
        List.Sorted
          (\fun (p : &K \Product &V) (q : &K \Product &V) . ((\pi_1 p) \precedes (\pi_1 q)))
          l
        -> ((i \product w) \in l)%list
        -> find i
            (List.fold.left
              (\fun (a : Avl &K &V) (p : &K \Product &V) .
                match find (\pi_1 p) &m2 with
                | None    => a
                | Some v2 => insert ((\pi_1 p) \product (&f (\pi_2 p) v2)) a
                end)
              acc l)
          = match find i &m2 with
            | None    => find i acc
            | Some v2 => Some (&f w v2)
            end.
  {
    intros i w l.
    match &l with | | q l' by IH end by List.induction.
    - quod est absurdum.
    - intros acc s c.
      match &q with | introduction j u end.
      simpl &s.
      match &s with | below s' end.
      leibniz (List.Law.membership.case.recurrence (&i \product &w) (&j \product &u) &l') in &c.
      match &c with | e | c' end.
      + let proof ij := congru \pi_1, &e.
        let proof wu := congru \pi_2, &e.
        simpl &ij, &wu.
        leibniz
          -> &ij,
          -> &wu
          in |- *.
        lemma none : \forall (z : &V), \neg ((&j \product z) \in &l')%list.
        {
          intro z.
          intro cz.
          let proof b
            : (&j \precedes &j) = true
            := List.Law.quantification.all.forward.specification &below (&j \product z) &cz.
          let proof r := modus aequans (Ordered.reflection &j &j), &b.
          ex (Ordered.irreflexivity &j &r) quodlibet.
        }
        simpl.
        match (find &j &m2) with | | v2 end.
        * ipso (&unvisited &j &l' acc &none).
        * let proof facto
            := Identity.transitivity
                (&unvisited &j &l' (insert (&j \product (&f &u &v2)) acc) &none)
                (insertion.retrieval &j (&f &u &v2) acc).
          ipso facto.
      + let proof b
          : (&j \precedes &i) = true
          := List.Law.quantification.all.forward.specification &below (&i \product &w) &c'.
        let proof ji := modus aequans (Ordered.reflection &j &i), &b.
        lemma ne : \neg (&i = &j).
        {
          intro e.
          leibniz &e in &ji.
          ex (Ordered.irreflexivity &j &ji) quodlibet.
        }
        simpl.
        let proof ih
          := &IH
              (match find &j &m2 with
               | None    => acc
               | Some v2 => insert (&j \product (&f &u v2)) acc
               end)
              &s' &c'.
        leibniz &ih in |- *.
        match (find &j &m2) with | | v2 end.
        * quod idem est.
        * match (find &i &m2) with | | v2' end.
          -- ipso (insertion.independence &i &j (&f &u &v2) acc &ne).
          -- quod idem est.
  }
  match (find &k &m1) with | None | Some v1 end |- found.
  - lemma h : \forall (w : &V), \neg ((&k \product w) \in (&m1 \into \List[&K \Product &V]))%list.
    {
      intro w.
      intro c.
      modus aequans (conversion.retrieval &k w &m1), &c |- e.
      leibniz &found in &e.
      ex &e quodlibet.
    }
    ipso (&unvisited &k (&m1 \into \List[&K \Product &V]) \empty &h).
  - modus aequans (conversion.retrieval &k &v1 &m1), &found |- c.
    lemma unfolded
      : intersection &f &m1 &m2
        = List.fold.left
            (\fun (a : Avl &K &V) (p : &K \Product &V) .
              match find (\pi_1 p) &m2 with
              | None    => a
              | Some v2 => insert ((\pi_1 p) \product (&f (\pi_2 p) v2)) a
              end)
            \empty (&m1 \into \List[&K \Product &V]).
    {
      quod idem est.
    }
    leibniz &unfolded in |- *.
    let proof facto
      := &visited &k &v1 (&m1 \into \List[&K \Product &V]) \empty (conversion.order &m1) &c.
    leibniz &facto in |- *.
    match (find &k &m2) with | | v2 end; quod idem est.
Qed.

(* Map.Avl.Law.intersection.membership *)
Theorem membership
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (f : V -> V -> V) (k : K) (m1 : Avl K V) (m2 : Avl K V),
      k \in intersection f m1 m2 \Biconditional k \in m1 \Conjunction k \in m2.
Proof.
  intros K E V R O f k m1 m2.
  lemma decided
    : test.member &k (intersection &f &m1 &m2) = true
      \Biconditional test.member &k &m1 = true \Conjunction test.member &k &m2 = true.
  {
    unfold test.member in |- *.
    leibniz (retrieval &f &k &m1 &m2) in |- *.
    match (find &k &m1) with | | a end; match (find &k &m2) with | | b end; simpl.
    - divide et impera.
      + quod est absurdum.
      + intro c.
        match &c with | e _ end.
        ex &e quodlibet.
    - divide et impera.
      + quod est absurdum.
      + intro c.
        match &c with | e _ end.
        ex &e quodlibet.
    - divide et impera.
      + quod est absurdum.
      + intro c.
        match &c with | _ e end.
        ex &e quodlibet.
    - divide et impera.
      + intro t.
        ipso ((Identity.reflexivity true) \conj (Identity.reflexivity true)).
      + intro c.
        quod idem est.
  }
  ipso &decided.
Qed.

(* Map.Avl.Law.intersection.associativity *)
Theorem associativity
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (f : V -> V -> V) {S : Semi.Group f}
      (m1 : Avl K V) (m2 : Avl K V) (m3 : Avl K V),
      EquivalentTo (intersection f (intersection f m1 m2) m3)
        (intersection f m1 (intersection f m2 m3)).
Proof.
  intros K E V R O f S m1 m2 m3.
  unfold EquivalentTo in |- *.
  intro k.
  leibniz (retrieval &f &k (intersection &f &m1 &m2) &m3) in |- *.
  leibniz (retrieval &f &k &m1 &m2) in |- *.
  leibniz (retrieval &f &k &m1 (intersection &f &m2 &m3)) in |- *.
  leibniz (retrieval &f &k &m2 &m3) in |- *.
  match (find &k &m1) with | | a end; try? [quod idem est].
  match (find &k &m2) with | | b end; try? [quod idem est].
  match (find &k &m3) with | | c end; try? [quod idem est].
  ipso (congru Some, (Associative.associativity &a &b &c)).
Qed.

(* Map.Avl.Law.intersection.commutativity *)
Theorem commutativity
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (f : V -> V -> V) {C : Commutative f} (m1 : Avl K V) (m2 : Avl K V),
      EquivalentTo (intersection f m1 m2) (intersection f m2 m1).
Proof.
  intros K E V R O f C m1 m2.
  unfold EquivalentTo in |- *.
  intro k.
  leibniz (retrieval &f &k &m1 &m2) in |- *.
  leibniz (retrieval &f &k &m2 &m1) in |- *.
  match (find &k &m1) with | | a end; match (find &k &m2) with | | b end; try? [quod idem est].
  ipso (congru Some, (Commutative.commutativity &a &b)).
Qed.

(* Map.Avl.Law.intersection.idempotence *)
Theorem idempotence
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (f : V -> V -> V) {D : Idempotent f} (m : Avl K V),
      EquivalentTo (intersection f m m) m.
Proof.
  intros K E V R O f D m.
  unfold EquivalentTo in |- *.
  intro k.
  leibniz (retrieval &f &k &m &m) in |- *.
  match (find &k &m) with | | a end; try? [quod idem est].
  ipso (congru Some, (Idempotent.idempotence &a)).
Qed.

(* The empty map annihilates on either side. *)
(* Map.Avl.Law.intersection.annihilativity *)
Theorem annihilativity
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (f : V -> V -> V) (m : Avl K V),
      EquivalentTo (intersection f \empty m) \empty
        \Conjunction EquivalentTo (intersection f m \empty) \empty.
Proof.
  intros K E V R O f m.
  lemma left : EquivalentTo (intersection &f \empty &m) \empty.
  {
    unfold EquivalentTo in |- *.
    intro k.
    leibniz (retrieval &f &k \empty &m) in |- *.
    leibniz (empty1.search &V &k) in |- *.
    quod idem est.
  }
  lemma right : EquivalentTo (intersection &f &m \empty) \empty.
  {
    unfold EquivalentTo in |- *.
    intro k.
    leibniz (retrieval &f &k &m \empty) in |- *.
    leibniz (empty1.search &V &k) in |- *.
    match (find &k &m) with | | a end; quod idem est.
  }
  conj &left, &right.
Qed.

End intersection. (* Map.Avl.Law.intersection *)

Module keys2. (* Map.Avl.Law.keys *)

Module menge. (* Map.Avl.Law.keys.menge *)

(* Map.Avl.Law.keys.menge.membership *)
Theorem membership
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (k : K) (m : Avl K V),
      Menge.Ordered.test.member k (keys.menge m) = test.member k m.
Proof.
  intros K E V R O k m.
  ipso (Bool.Law.truth.extensionality _ _
          (Biconditional.Law.transitivity
            (Menge.Ordered.Law.conversion.list.membership &k (keys.list &m))
            (Biconditional.Law.symmetry (keys1.list.membership &k &m)))).
Qed.

(* The keys of a union are the keys of either map, whatever [f] merges. *)
(* Map.Avl.Law.keys.menge.union *)
Theorem union
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (f : V -> V -> V) (m1 : Avl K V) (m2 : Avl K V),
      keys.menge (union f m1 m2)
      = Menge.Ordered.union (keys.menge m1) (keys.menge m2).
Proof.
  intros K E V R O f m1 m2.
  lemma h
    : \forall (a : &K),
        Menge.Ordered.test.member a (keys.menge (Map.Avl.union &f &m1 &m2))
        = Menge.Ordered.test.member a (Menge.Ordered.union (keys.menge &m1) (keys.menge &m2)).
  {
    intro a.
    leibniz (membership &a (Map.Avl.union &f &m1 &m2)) in |- *.
    let proof r
      : Menge.Ordered.test.member &a (Menge.Ordered.union (keys.menge &m1) (keys.menge &m2)) = true
        \Biconditional Menge.Ordered.test.member &a (keys.menge &m1) = true
          \Disjunction Menge.Ordered.test.member &a (keys.menge &m2) = true
      := Menge.Ordered.Law.union.membership &a (keys.menge &m1) (keys.menge &m2).
    leibniz
      -> (membership &a &m1),
      -> (membership &a &m2)
      in &r.
    ipso (Bool.Law.truth.extensionality _ _
            (Biconditional.Law.transitivity
              (Law2.union.membership &f &a &m1 &m2) (Biconditional.Law.symmetry &r))).
  }
  ipso (Menge.Ordered.Law.membership.extensionality _ _ &h).
Qed.

(* The keys of an intersection are the keys of both maps. *)
(* Map.Avl.Law.keys.menge.intersection *)
Theorem intersection
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (f : V -> V -> V) (m1 : Avl K V) (m2 : Avl K V),
      keys.menge (intersection f m1 m2)
      = Menge.Ordered.intersection (keys.menge m1) (keys.menge m2).
Proof.
  intros K E V R O f m1 m2.
  lemma h
    : \forall (a : &K),
        Menge.Ordered.test.member a (keys.menge (Map.Avl.intersection &f &m1 &m2))
        = Menge.Ordered.test.member a
            (Menge.Ordered.intersection (keys.menge &m1) (keys.menge &m2)).
  {
    intro a.
    leibniz (membership &a (Map.Avl.intersection &f &m1 &m2)) in |- *.
    let proof r
      : Menge.Ordered.test.member &a
          (Menge.Ordered.intersection (keys.menge &m1) (keys.menge &m2)) = true
        \Biconditional Menge.Ordered.test.member &a (keys.menge &m1) = true
          \Conjunction Menge.Ordered.test.member &a (keys.menge &m2) = true
      := Menge.Ordered.Law.intersection.membership &a (keys.menge &m1) (keys.menge &m2).
    leibniz
      -> (membership &a &m1),
      -> (membership &a &m2)
      in &r.
    ipso (Bool.Law.truth.extensionality _ _
            (Biconditional.Law.transitivity
              (Law2.intersection.membership &f &a &m1 &m2) (Biconditional.Law.symmetry &r))).
  }
  ipso (Menge.Ordered.Law.membership.extensionality _ _ &h).
Qed.

End menge. (* Map.Avl.Law.keys.menge *)

End keys2. (* Map.Avl.Law.keys *)

Module keys := keys1 <+ keys2. (* Map.Avl.Law.keys *)

Module empty2. (* Map.Avl.Law.empty *)

Module keys. (* Map.Avl.Law.empty.keys *)

(* The empty map has no keys. *)
(* Map.Avl.Law.empty.keys.menge *)
Theorem menge
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
    (V : \Universe),
      keys.menge (\empty : T K V) = \empty.
Proof.
  intros K E R O V.
  lemma h
    : \forall (a : &K),
        Menge.Ordered.test.member a (keys.menge (\empty : T &K &V))
        = Menge.Ordered.test.member a \empty.
  {
    intro a.
    leibniz (keys.menge.membership &a (\empty : T &K &V)) in |- *.
    quod idem est.
  }
  ipso (Menge.Ordered.Law.membership.extensionality _ _ &h).
Qed.

End keys. (* Map.Avl.Law.empty.keys *)

End empty2. (* Map.Avl.Law.empty *)

Module empty := empty1 <+ empty2. (* Map.Avl.Law.empty *)

Module inclusion. (* Map.Avl.Law.inclusion *)

(* Map.Avl.Law.inclusion.specification *)
Theorem specification
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe}
      (m1 : Avl K V) (m2 : Avl K V),
      m1 \included_in m2
      \Biconditional (\forall (k : K) (v : V), find k m1 = Some v -> find k m2 = Some v).
Proof.
  intros K E R O V m1 m2.
  ipso (Biconditional.Law.reflexivity _).
Qed.

(* Map.Avl.Law.inclusion.reflexivity *)
Theorem reflexivity
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (m : Avl K V),
      m \included_in m.
Proof.
  intros K E V R O m.
  intros k v h.
  ipso &h.
Qed.

(* Map.Avl.Law.inclusion.transitivity *)
Theorem transitivity
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (m1 : Avl K V) (m2 : Avl K V) (m3 : Avl K V),
      m1 \included_in m2 -> m2 \included_in m3 -> m1 \included_in m3.
Proof.
  intros K E V R O m1 m2 m3 h12 h23.
  intros k v h.
  ipso (&h23 &k &v (&h12 &k &v &h)).
Qed.

(* Two maps that are submaps of each other hold the same pairs. *)
(* Map.Avl.Law.inclusion.antisymmetry *)
Theorem antisymmetry
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (m1 : Avl K V) (m2 : Avl K V),
      m1 \included_in m2 -> m2 \included_in m1 -> EquivalentTo m1 m2.
Proof.
  intros K E V R O m1 m2 h12 h21.
  unfold EquivalentTo in |- *.
  intro k.
  match (find &k &m1) with | | v end |- f1.
  - match (find &k &m2) with | | w end |- f2.
    + quod idem est.
    + let proof g := &h21 &k &w &f2.
      leibniz &f1 in &g.
      ex &g quodlibet.
  - ipso (symm (&h12 &k &v &f1)).
Qed.

(* Map.Avl.Law.inclusion.reflection *)
Theorem reflection
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} {D : Comparable V} (m1 : Avl K V) (m2 : Avl K V),
      test.included m1 m2 = true \Biconditional m1 \included_in m2.
Proof.
  intros K E V R O D m1 m2.
  unfold test.included in |- *.
  (* A pair passes the test when [m2] finds its value at its key. *)
  lemma passes
    : \forall (p : &K \Product &V),
        (match find (\pi_1 p) &m2 with
         | None   => false
         | Some w => (\pi_2 p) == w
         end) = true
        \Biconditional find (\pi_1 p) &m2 = Some (\pi_2 p).
  {
    intro p.
    match (find (\pi_1 &p) &m2) with | | w end.
    - divide et impera.
      + quod est absurdum.
      + intro h.
        ex &h quodlibet.
    - divide et impera.
      + intro h.
        modus aequans (Comparable.Law.equality.reflection _ _), &h |- e.
        leibniz &e in |- *.
        quod idem est.
      + intro h.
        let proof e := Option.Law.some.injectivity &h.
        leibniz &e in |- *.
        ipso (modus aequans (Comparable.Law.equality.reflection _ _), (refl (\pi_2 &p))).
  }
  let proof all
    := List.Law.quantification.all.reflection
        (\fun (p : &K \Product &V) .
          match find (\pi_1 p) &m2 with
          | None   => false
          | Some w => (\pi_2 p) == w
          end)
        (&m1 \into \List[&K \Product &V]).
  divide et impera.
  - intros t k v f.
    modus aequans &all, &t |- a.
    modus aequans (conversion.retrieval &k &v &m1), &f |- c.
    let proof passed := List.Law.quantification.all.forward.specification &a _ &c.
    ipso (modus aequans (&passes (&k \product &v)), &passed).
  - intro h.
    lemma each
      : \forall (p : &K \Product &V),
          (p \in (&m1 \into \List[&K \Product &V]))
          -> (match find (\pi_1 p) &m2 with
              | None   => false
              | Some w => (\pi_2 p) == w
              end) = true.
    {
      intros p c.
      match &p with | introduction k v end.
      modus aequans (conversion.retrieval &k &v &m1), &c |- f.
      ipso (modus aequans (&passes (&k \product &v)), (&h &k &v &f)).
    }
    ipso (modus aequans &all, (List.Law.quantification.all.backward.specification &each)).
Qed.

End inclusion. (* Map.Avl.Law.inclusion *)

Module restriction. (* Map.Avl.Law.restriction *)

(* Map.Avl.Law.restriction.retrieval *)
Theorem retrieval
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} (i : Interval K) (k : K) (v : V) (m : Avl K V),
      find k (restrict i m) = Some v \Biconditional find k m = Some v
        \Conjunction k \in i.
Proof.
  intros K E V R O i k v m.
  match &m with | introduction t p end.
  let proof o := Law2.order (Map.Avl.introduction &t &p).
  let proof o' := Law2.order (restrict &i (Map.Avl.introduction &t &p)).
  let proof after := tree.search.specification &k &v (tree.restrict &i &t) &o'.
  let proof before := tree.search.specification &k &v &t &o.
  let proof members := tree.restriction.membership &i &t (&k \product &v) &o.
  divide et impera.
  - intro f.
    modus aequans &after, &f |- c.
    modus aequans &members, &c |- d.
    match &d with | ct inside end.
    ipso ((modus aequans &before, &ct) \conj &inside).
  - intro d.
    match &d with | f inside end.
    let proof ct := modus aequans &before, &f.
    let proof c := modus aequans &members, (&ct \conj &inside).
    ipso (modus aequans &after, &c).
Qed.

End restriction. (* Map.Avl.Law.restriction *)

Module equivalence. (* Map.Avl.Law.equivalence *)

(* Map.Avl.Law.equivalence.reflexivity *)
Theorem reflexivity
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (m : Avl K V),
      EquivalentTo m m.
Proof.
  intros K E R O V m.
  unfold EquivalentTo in |- *.
  intro k.
  quod idem est.
Qed.

(* Map.Avl.Law.equivalence.symmetry *)
Theorem symmetry
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (m1 : Avl K V) (m2 : Avl K V),
      EquivalentTo m1 m2 -> EquivalentTo m2 m1.
Proof.
  intros K E R O V m1 m2 h.
  unfold EquivalentTo in &h |- *.
  intro k.
  ipso (&h &k).
Qed.

(* Map.Avl.Law.equivalence.transitivity *)
Theorem transitivity
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (m1 : Avl K V) (m2 : Avl K V) (m3 : Avl K V),
      EquivalentTo m1 m2 -> EquivalentTo m2 m3 -> EquivalentTo m1 m3.
Proof.
  intros K E R O V m1 m2 m3 h12 h23.
  unfold EquivalentTo in &h12, &h23 |- *.
  intro k.
  ipso (Identity.transitivity (&h12 &k) (&h23 &k)).
Qed.

End equivalence. (* Map.Avl.Law.equivalence *)

Module equality. (* Map.Avl.Law.equality *)

(* [equal_to] decides whether two maps hold the same pairs. *)
(* Map.Avl.Law.equality.reflection *)
Theorem reflection
  : \forall {K : \Universe} {E : Comparable K} {V : \Universe} {R : K -> K -> \Prop}
      {O : Ordered R} {D : Comparable V} (m1 : Avl K V) (m2 : Avl K V),
      equal_to m1 m2 = true \Biconditional EquivalentTo m1 m2.
Proof.
  intros K E V R O D m1 m2.
  unfold equal_to in |- *.
  let proof r
    := List.Law.equality.reflection
        (&m1 \into \List[&K \Product &V]) (&m2 \into \List[&K \Product &V]).
  lemma lists
    : &m1 \into \List[&K \Product &V] = &m2 \into \List[&K \Product &V]
      \Biconditional EquivalentTo &m1 &m2.
  {
    unfold EquivalentTo in |- *.
    divide et impera.
    - intros e k.
      match (find &k &m1) with | | v end |- f1.
      + match (find &k &m2) with | | w end |- f2; try? [quod idem est].
        modus aequans (conversion.retrieval &k &w &m2), &f2 |- c2.
        leibniz (symm &e) in &c2.
        modus aequans (conversion.retrieval &k &w &m1), &c2 |- g.
        ex (trans (symm &f1), &g) quodlibet.
      + modus aequans (conversion.retrieval &k &v &m1), &f1 |- c1.
        leibniz &e in &c1.
        modus aequans (conversion.retrieval &k &v &m2), &c1 |- g.
        ipso &g.
    - intro h.
      lemma same
        : \forall (p : &K \Product &V),
            (p \in (&m1 \into \List[&K \Product &V]))%list
            \Biconditional (p \in (&m2 \into \List[&K \Product &V]))%list.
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
          leibniz (symm (&h &k)) in &f.
          ipso (modus aequans &r1, &f).
      }
      let proof facto
        := List.Law.sortedness.uniqueness
            (\fun (p : &K \Product &V) (q : &K \Product &V) .
              ((\pi_1 p) \precedes (\pi_1 q)))
            (\fun (p : &K \Product &V) . Ordered.Law.order.strict.irreflexivity (\pi_1 p))
            (\fun (p : &K \Product &V) (q : &K \Product &V) (s : &K \Product &V) .
              Ordered.Law.order.strict.transitivity (\pi_1 p) (\pi_1 q) (\pi_1 s))
            (&m1 \into \List[&K \Product &V]) (&m2 \into \List[&K \Product &V])
            (conversion.order &m1) (conversion.order &m2)
            &same.
      ipso facto.
  }
  ipso (Biconditional.Law.transitivity &r &lists).
Qed.

End equality. (* Map.Avl.Law.equality *)


Module iteration. (* Map.Avl.Law.iteration *)

(* Map.Avl.Law.iteration.specification *)
Theorem specification
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (m : Avl K V),
      List.collect (Iterable.seed m) = m \into \List[K \Product V].
Proof.
  intros K E R O V m.
  ipso (List.Law.collection.identity (&m \into \List[&K \Product &V])).
Qed.

End iteration. (* Map.Avl.Law.iteration *)

End Law2. (* Map.Avl.Law *)
Import Law2.

Module Law := Law1 <+ Law2. (* Map.Avl.Law *)

End Avl. (* Map.Avl *)

#[export]
Abbreviation Avl := Avl.T.

End Map. (* Map *)

Export (notations) Map.Avl.

#[export]
Existing Instance Map.Avl.Map_Avl_into_tree_avl.

#[export]
Existing Instance Map.Avl.Map_Avl_into_list.

#[export]
Existing Instance Map.Avl.List_into_map_avl.

#[export]
Existing Instance Map.Avl.Map_Avl_iterable.

#[export]
Existing Instance Map.Avl.Map_Avl_sized.

#[export]
Existing Instance Map.Avl.Map_Avl_inclusion.

#[export]
Existing Instance Map.Avl.Map_Avl_emptiable.

(* A map contains its keys. *)
#[export]
Existing Instance Map.Avl.Map_Avl_container.

#[export]
Instance Map_Avl_EquivalentTo_setoid
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
    {V : \Universe},
      Setoid (@Map.Avl.EquivalentTo K E R O V) :=
  \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe} .
    ({| Setoid.reflexivity :=
          {| Reflexive.reflexivity := Map.Avl.Law.equivalence.reflexivity |}
      ; Setoid.symmetry :=
          {| Symmetric.symmetry := Map.Avl.Law.equivalence.symmetry |}
      ; Setoid.transitivity :=
          {| Transitive.transitivity := Map.Avl.Law.equivalence.transitivity |} |}).

(* Two maps are equivalent when they hold the same pairs, which [==] decides. *)
#[export]
Instance Map_Avl_EquivalentTo_setoid_decidable
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      {D : Comparable V},
      \Setoid.Decidable (@Map.Avl.EquivalentTo K E R O V) :=
  \fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R) (V : \Universe)
    (D : Comparable V) .
    ({| Setoid.Decidable.equal_to := @Map.Avl.equal_to K E R O V D
      ; Setoid.Decidable.reflection := @Map.Avl.Law.equality.reflection K E V R O D |}).

(* The submaps form a preorder: two maps that are submaps of each other hold the same pairs,
 * yet need not be equal.
 *)
#[export]
Instance Map_Avl_included_pre_order
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
    {V : \Universe},
      Order.Pre ((\included_in) : Map.Avl K V -> Map.Avl K V -> \Prop) :=
  \fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R) (V : \Universe) .
    ({| Order.Pre.reflexivity :=
          {| Reflexive.reflexivity := Map.Avl.Law.inclusion.reflexivity |}
      ; Order.Pre.transitivity :=
          {| Transitive.transitivity := Map.Avl.Law.inclusion.transitivity |} |}).

(* [keys.menge] carries a union of maps, by any [f], to the union of their keys. *)
#[export]
Instance Map_Avl_keys_menge_union_monoid_homomorphism
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      {f : V -> V -> V},
      Monoid.Homomorphism (@Map.Avl.union K E R O V f) \empty
        (@Menge.Ordered.union K E R O) \empty Map.Avl.keys.menge :=
  \fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R) (V : \Universe)
    (f : V -> V -> V) .
    ({| Monoid.Homomorphism.semi_group_homomorphism :=
          {| Semi.Group.Homomorphism.preservation := Map.Avl.Law.keys.menge.union f |}
      ; Monoid.Homomorphism.unitality := Map.Avl.Law.empty.keys.menge V |}).

(* [keys.menge] carries an intersection of maps, by any [f], to the intersection of their
 * keys.
 *)
#[export]
Instance Map_Avl_keys_menge_intersection_semi_group_homomorphism
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      {f : V -> V -> V},
      Semi.Group.Homomorphism (@Map.Avl.intersection K E R O V f)
        (@Menge.Ordered.intersection K E R O) Map.Avl.keys.menge :=
  \fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R) (V : \Universe)
    (f : V -> V -> V) .
    ({| Semi.Group.Homomorphism.preservation := Map.Avl.Law.keys.menge.intersection f |}).
