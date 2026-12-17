(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Annihilative.
From Principia Require Import Algebra.Associative.
From Principia Require Import Algebra.Commutative.
From Principia Require Import Algebra.Idempotent.
From Principia Require Import Algebra.Monoid.
From Principia Require Import Algebra.Projection.
From Principia Require Import Algebra.Semi.Group.
From Principia Require Import Core.All.
From Principia Require Import Relation.Order.
From Principia Require Import Tactic.EX_FALSO_QUODLIBET.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Collection.Interval.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Collection.Menge.Ordered.
From Principia Require Import Types.Collection.Tree.
From Principia Require Import Types.Collection.Tree.Bst.
From Principia Require Import Types.Collection.Tree.Canonical.
From Principia Require Import Types.Former.Assert.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Number.Nat0.Fast.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Container.
From Principia Require Import Types.Typeclass.Emptiable.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.
From Principia Require Import Types.Typeclass.Inclusion.
From Principia Require Import Types.Typeclass.Increment.
From Principia Require Import Types.Typeclass.Into.
From Principia Require Import Types.Typeclass.Iterable.
From Principia Require Import Types.Typeclass.Iterator.
From Principia Require Import Types.Typeclass.Monad.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Sized.

#[local]
Unset Elimination Schemes.

Module Map. (* Map *)

(* A map with ordered keys and values, held so that two maps with the same pairs are equal.
 * Maps are ordered by their pairs, lexicographically.
 *)
Module Ordered. (* Map.Ordered *)

(* A map is the canonical tree of its pairs, with a check that its keys are ordered, so that
 * no key holds two values.
 *)
(* Map.Ordered.T *)
Inductive T
  (K : \Universe) {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
  (V : \Universe) {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV} : \Universe :=
  | introduction
      : \forall (t : Tree.Canonical (K \Product V)),
          Assert
            (Tree.Bst.test.ordered (\pi_1 \map (t \into Tree.Binary (K \Product V))))
          -> T K V.

#[global]
Arguments introduction {K} {E} {R} {O} {V} {EV} {RV} {OV} t p.

(* A goal shows [Map.Ordered K V], which it would otherwise print as [Map.Ordered.T K V]. *)
#[global]
Notation "'Map.Ordered' K V" := (T K V) (only printing, at level 10, K at level 9, V at level 9).

#[global]
Bind Scope principia_map_ordered_scope with Map.Ordered.T.

#[local]
Open Scope principia_list_scope.

(* A map read as its pairs in increasing order of their keys. *)
Module list. (* Map.Ordered.list *)

(* The pairs of [l] with [p] added, in place of the pair with its key if there is one. *)
(* Map.Ordered.list.insert *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 * Ordered R -> \forall {V : \Universe}, K \Product V -> \List[K \Product V] -> \List[K \Product V]]
 *)
Definition insert
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} (p : K \Product V) (l : \List[K \Product V]) .
  (fix go (m : \List[K \Product V]) (r : \List[K \Product V]) : \List[K \Product V] :=
    match m with
    | []      => List.fold.left (\swap (::)) (p :: []) r
    | q :: m' =>
        match ((\pi_1 p) <=> (\pi_1 q)) with
        | Comparison.Less    =>
            List.fold.left (\swap (::)) (p :: m) r
        | Comparison.Equal   =>
            List.fold.left (\swap (::)) (p :: m') r
        | Comparison.Greater => go m' (q :: r)
        end
    end)
    l [].

(* The pairs of [l] without the one whose key is [k]. *)
(* Map.Ordered.list.remove *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *    Ordered R -> \forall {V : \Universe}, K -> \List[K \Product V] -> \List[K \Product V]]
 *)
Definition remove
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} (k : K) (l : \List[K \Product V]) .
  (fix go (m : \List[K \Product V]) (r : \List[K \Product V]) : \List[K \Product V] :=
    match m with
    | []      => List.reverse r
    | q :: m' =>
        match (k <=> (\pi_1 q)) with
        | Comparison.Less    =>
            List.fold.left (\swap (::)) m r
        | Comparison.Equal   =>
            List.fold.left (\swap (::)) m' r
        | Comparison.Greater => go m' (q :: r)
        end
    end)
    l [].

(* The pairs of [l] and of [m]; at a key of both, [f] merges the value in [l] with the value
 * in [m].
 *)
(* Map.Ordered.list.merge *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *    Ordered R -> \forall {V : \Universe},
 *    (V -> V -> V) -> \List[K \Product V] -> \List[K \Product V] -> \List[K \Product V]]
 *)
Definition merge
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} (f : V -> V -> V) (l : \List[K \Product V]) (m : \List[K \Product V]) .
  (fix go (l : \List[K \Product V]) (m : \List[K \Product V]) (r : \List[K \Product V])
    {struct l} : \List[K \Product V] :=
    match l with
    | []      => List.fold.left (\swap (::)) m r
    | p :: l' =>
        (fix walk (k : \List[K \Product V]) (r : \List[K \Product V]) : \List[K \Product V] :=
          match k with
          | []      =>
              List.fold.left (\swap (::)) l r
          | q :: k' =>
              match ((\pi_1 p) <=> (\pi_1 q)) with
              | Comparison.Less    => go l' k (p :: r)
              | Comparison.Equal   => go l' k' (((\pi_1 p) \product (f (\pi_2 p) (\pi_2 q))) :: r)
              | Comparison.Greater => walk k' (q :: r)
              end
          end)
          m r
    end)
    l m [].

(* The pairs at the keys of both [l] and [m]; [f] merges the value in [l] with the value in
 * [m].
 *)
(* Map.Ordered.list.intersect *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *    Ordered R -> \forall {V : \Universe},
 *    (V -> V -> V) -> \List[K \Product V] -> \List[K \Product V] -> \List[K \Product V]]
 *)
Definition intersect
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} (f : V -> V -> V) (l : \List[K \Product V]) (m : \List[K \Product V]) .
  (fix go (l : \List[K \Product V]) (m : \List[K \Product V]) (r : \List[K \Product V])
    {struct l} : \List[K \Product V] :=
    match l with
    | []      => List.reverse r
    | p :: l' =>
        (fix walk (k : \List[K \Product V]) (r : \List[K \Product V]) : \List[K \Product V] :=
          match k with
          | []      => List.reverse r
          | q :: k' =>
              match ((\pi_1 p) <=> (\pi_1 q)) with
              | Comparison.Less    => go l' k r
              | Comparison.Equal   => go l' k' (((\pi_1 p) \product (f (\pi_2 p) (\pi_2 q))) :: r)
              | Comparison.Greater => walk k' r
              end
          end)
          m r
    end)
    l m [].

(* The run [r] pushed onto the stack of runs [s]: a full slot merges its run with [r], the
 * value in [r] standing at a key of both, and carries the result to the next slot.
 *)
(* Map.Ordered.list.push *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *    Ordered R -> \forall {V : \Universe},
 *    \List[K \Product V] -> \List[Option (\List[K \Product V])]
 *    -> \List[Option (\List[K \Product V])]]
 *)
Definition push
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} (r : \List[K \Product V]) (s : \List[Option (\List[K \Product V])]) .
  (fix go (c : \List[K \Product V]) (t : \List[Option (\List[K \Product V])])
    (a : \List[Option (\List[K \Product V])]) : \List[Option (\List[K \Product V])] :=
    match t with
    | []           =>
        List.fold.left
          (\swap (::))
          (Some c :: []) a
    | None :: t'   =>
        List.fold.left
          (\swap (::))
          (Some c :: t') a
    | Some q :: t' => go (merge (\right) q c) t' (None :: a)
    end)
    r s [].

(* The runs of [s] merged into one; at a key of two runs, the run nearer the head stands. *)
(* Map.Ordered.list.flush *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *    Ordered R -> \forall {V : \Universe},
 *    \List[Option (\List[K \Product V])] -> \List[K \Product V]]
 *)
Definition flush
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} (s : \List[Option (\List[K \Product V])]) .
  List.fold.right
    (\fun (o : Option (\List[K \Product V])) (a : \List[K \Product V]) .
      match o with
      | None   => a
      | Some r => merge (\right) a r
      end)
    [] s.

(* The value of the pair of [l] whose key is [k]. *)
(* Map.Ordered.list.find *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *    Ordered R -> \forall {V : \Universe}, K -> \List[K \Product V] -> Option V]
 *)
Fixpoint find {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
  {V : \Universe}
  (k : K) (l : \List[K \Product V]) : Option V :=
  match l with
  | []      => None
  | q :: l' =>
      match (k <=> (\pi_1 q)) with
      | Comparison.Less    => None
      | Comparison.Equal   => Some (\pi_2 q)
      | Comparison.Greater => find k l'
      end
  end.

End list. (* Map.Ordered.list *)

(* The tree that holds a map's pairs, ordered by their keys. *)
Module tree. (* Map.Ordered.tree *)

(* The value of the pair of [t] whose key is [k]. *)
(* Map.Ordered.tree.find *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *    Ordered R -> \forall {V : \Universe}, K -> Tree.Binary (K \Product V) -> Option V]
 *)
Fixpoint find {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
  {V : \Universe}
  (k : K) (t : Tree.Binary (K \Product V)) : Option V :=
  match t with
  | Tree.Binary.Leaf       => None
  | Tree.Binary.Node l b r =>
      match (k <=> (\pi_1 b)) with
      | Comparison.Less    => find k l
      | Comparison.Equal   => Some (\pi_2 b)
      | Comparison.Greater => find k r
      end
  end.

(* The pair whose key is the greatest at or below [k]. *)
(* Map.Ordered.tree.floor *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 * Ordered R -> \forall {V : \Universe}, K -> Tree.Binary (K \Product V) -> Option (K \Product V)]
 *)
Definition floor
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} (k : K) (t : Tree.Binary (K \Product V)) .
  (fix go (t : Tree.Binary (K \Product V)) (best : Option (K \Product V))
    : Option (K \Product V) :=
    match t with
    | Tree.Binary.Leaf       => best
    | Tree.Binary.Node l b r =>
        match (k <=> (\pi_1 b)) with
        | Comparison.Less    => go l best
        | Comparison.Equal   => Some b
        | Comparison.Greater => go r (Some b)
        end
    end)
    t None.

#[global]
Arguments floor : simpl never.

(* The pair whose key is the least at or above [k]. *)
(* Map.Ordered.tree.ceiling *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 * Ordered R -> \forall {V : \Universe}, K -> Tree.Binary (K \Product V) -> Option (K \Product V)]
 *)
Definition ceiling
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} (k : K) (t : Tree.Binary (K \Product V)) .
  (fix go (t : Tree.Binary (K \Product V)) (best : Option (K \Product V))
    : Option (K \Product V) :=
    match t with
    | Tree.Binary.Leaf       => best
    | Tree.Binary.Node l b r =>
        match (k <=> (\pi_1 b)) with
        | Comparison.Less    => go l (Some b)
        | Comparison.Equal   => Some b
        | Comparison.Greater => go r best
        end
    end)
    t None.

#[global]
Arguments ceiling : simpl never.

End tree. (* Map.Ordered.tree *)

Module Law1. (* Map.Ordered.Law *)

(* The laws of a map read as its pairs in increasing order of their keys. *)
Module list. (* Map.Ordered.Law.list *)

Import Map.Ordered.list.

Module order. (* Map.Ordered.Law.list.order *)

(* Keys that increase make pairs that increase. *)
(* Map.Ordered.Law.list.order.lexicography *)
Theorem lexicography
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (l : \List[K \Product V]),
      List.Sorted (\fun (p : K \Product V) (q : K \Product V) . (\pi_1 p) \precedes (\pi_1 q)) l
      -> List.Sorted (\precedes) l.
Proof.
  intros K E R O V EV RV OV l.
  match &l with | | p l' by IH end by List.induction.
  - intro s.
    ipso \verum.
  - intro s.
    simpl &s |- *.
    match &s with | pl sl end.
    let proof al
      := List.Law.quantification.all.monotonicity
          (\fun (q : &K \Product &V) (h : ((\pi_1 &p) \precedes (\pi_1 q)) = true) .
            Product.Law.order.strict.precedence &p q h)
          &pl.
    ipso (&al \conj (&IH &sl)).
Qed.

End order. (* Map.Ordered.Law.list.order *)

Module search. (* Map.Ordered.Law.list.search *)

(* Pairs whose keys are all above [k] have no value at [k]. *)
(* Map.Ordered.Law.list.search.lower *)
Theorem lower
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (k : K) (l : \List[K \Product V]),
      List.All (\fun (q : K \Product V) . (k \precedes (\pi_1 q)) = true) l -> find k l = None.
Proof.
  intros K E R O V k l.
  match &l with | | q l' by IH end by List.induction.
  - intro a.
    quod idem est.
  - intro a.
    simpl &a.
    match &a with | kq _ end.
    modus aequans (Ordered.reflection &k (\pi_1 &q)), &kq |- kq'.
    modus aequans (Ordered.Law.comparison.strict.specification &k (\pi_1 &q)), &kq' |- c.
    simpl.
    leibniz &c in |- *.
    quod idem est.
Qed.

(* Appending pairs that have no value at [k] leaves the value at [k] as it was. *)
(* Map.Ordered.Law.list.search.prefix *)
Theorem prefix
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (k : K) (l : \List[K \Product V]) (m : \List[K \Product V]),
      find k m = None -> find k (l ++ m) = find k l.
Proof.
  intros K E R O V k l m h.
  match &l with | | q l' by IH end by List.induction.
  - ipso &h.
  - leibniz (List.Law.concatenation.case.recurrence &q &l' &m) in |- *.
    simpl.
    match (&k <=> (\pi_1 &q)) with | Less | Equal | Greater end |- c.
    + quod idem est.
    + quod idem est.
    + ipso &IH.
Qed.

(* Pairs put in front whose keys are all below [k] leave the value at [k] as it was. *)
(* Map.Ordered.Law.list.search.suffix *)
Theorem suffix
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (k : K) (l : \List[K \Product V]) (m : \List[K \Product V]),
      List.All (\fun (q : K \Product V) . ((\pi_1 q) \precedes k) = true) l
      -> find k (l ++ m) = find k m.
Proof.
  intros K E R O V k l m.
  match &l with | | q l' by IH end by List.induction.
  - intro a.
    quod idem est.
  - intro a.
    simpl &a.
    match &a with | qk a' end.
    modus aequans (Ordered.reflection (\pi_1 &q) &k), &qk |- qk'.
    modus aequans (Ordered.Law.comparison.strict.transposition.specification &k (\pi_1 &q)), &qk'
      |- c.
    leibniz (List.Law.concatenation.case.recurrence &q &l' &m) in |- *.
    simpl.
    leibniz &c in |- *.
    ipso (&IH &a').
Qed.

End search. (* Map.Ordered.Law.list.search *)

Module insertion. (* Map.Ordered.Law.list.insertion *)

(* The loop of [list.insert] puts its accumulator, reversed, in front of what [list.insert]
 * gives.
 *)
#[local]
Lemma loop
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} (p : K \Product V) (m : \List[K \Product V]) (r : \List[K \Product V]),
      (fix go (m : \List[K \Product V]) (r : \List[K \Product V]) : \List[K \Product V] :=
        match m with
        | []      => List.fold.left (\swap (::)) (p :: []) r
        | q :: m' =>
            match ((\pi_1 p) <=> (\pi_1 q)) with
            | Comparison.Less    =>
                List.fold.left (\swap (::)) (p :: m) r
            | Comparison.Equal   =>
                List.fold.left (\swap (::)) (p :: m') r
            | Comparison.Greater => go m' (q :: r)
            end
        end)
        m r
      = List.fold.left (\swap (::))
          (list.insert p m) r.
Proof.
  intros K E R O V p m.
  match &m with | Nil | Cons q (m' by IH) end by List.induction.
  - intro r.
    quod idem est.
  - intro r.
    apply \delta-reduction list.insert to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    match ((\pi_1 &p) <=> (\pi_1 &q)) with | Less | Equal | Greater end; try? [quod idem est].
    leibniz
      -> (&IH (&q :: &r)),
      -> (&IH (&q :: []))
      in |- *.
    quod idem est.
Qed.

Module case. (* Map.Ordered.Law.list.insertion.case *)

(* Map.Ordered.Law.list.insertion.case.base *)
Theorem base
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} (p : K \Product V),
      list.insert p [] = p :: [].
Proof.
  intros K E R O V p.
  quod idem est.
Qed.

(* Map.Ordered.Law.list.insertion.case.recurrence *)
Theorem recurrence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} (p : K \Product V) (q : K \Product V) (l : \List[K \Product V]),
      list.insert p (q :: l)
      = match ((\pi_1 p) <=> (\pi_1 q)) with
        | Comparison.Less    => p :: q :: l
        | Comparison.Equal   => p :: l
        | Comparison.Greater => q :: list.insert p l
        end.
Proof.
  intros K E R O V p q l.
  apply \delta-reduction list.insert to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  match ((\pi_1 &p) <=> (\pi_1 &q)) with | Less | Equal | Greater end; try? [quod idem est].
  ipso (list.insertion.loop &p &l (&q :: [])).
Qed.

End case. (* Map.Ordered.Law.list.insertion.case *)

(* Map.Ordered.Law.list.insertion.retrieval *)
Theorem retrieval
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (k : K) (v : V) (l : \List[K \Product V]),
      find k (insert (k \product v) l) = Some v.
Proof.
  intros K E R O V k v l.
  match &l with | | q l' by IH end by List.induction.
  - simpl.
    leibniz (Ordered.Law.comparison.reflexivity &k) in |- *.
    quod idem est.
  - leibniz (list.insertion.case.recurrence (&k \product &v) &q &l') in |- *.
    simpl.
    match (&k <=> (\pi_1 &q)) with | Less | Equal | Greater end |- e.
    + simpl.
      leibniz (Ordered.Law.comparison.reflexivity &k) in |- *.
      quod idem est.
    + simpl.
      leibniz (Ordered.Law.comparison.reflexivity &k) in |- *.
      quod idem est.
    + simpl.
      leibniz &e in |- *.
      ipso &IH.
Qed.

(* Map.Ordered.Law.list.insertion.independence *)
Theorem independence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (j : K) (k : K) (v : V) (l : \List[K \Product V]),
      \neg (j = k) -> find j (insert (k \product v) l) = find j l.
Proof.
  intros K E R O V j k v l jk.
  match &l with | | q l' by IH end by List.induction.
  - simpl.
    match (&j <=> &k) with | Less | Equal | Greater end |- c.
    + quod idem est.
    + modus aequans (Ordered.Law.comparison.equality.specification &j &k), &c |- e.
      ex (&jk &e) quodlibet.
    + quod idem est.
  - leibniz (list.insertion.case.recurrence (&k \product &v) &q &l') in |- *.
    simpl.
    match (&k <=> (\pi_1 &q)) with | Less | Equal | Greater end |- e.
    + simpl.
      match (&j <=> &k) with | Less | Equal | Greater end |- c.
      * modus aequans (Ordered.Law.comparison.strict.specification &j &k), &c |- jk'.
        modus aequans (Ordered.Law.comparison.strict.specification &k (\pi_1 &q)), &e |- kq.
        let proof jq := Ordered.transitivity &j &k (\pi_1 &q) &jk' &kq.
        modus aequans (Ordered.Law.comparison.strict.specification &j (\pi_1 &q)), &jq |- c'.
        leibniz &c' in |- *.
        quod idem est.
      * modus aequans (Ordered.Law.comparison.equality.specification &j &k), &c |- e'.
        ex (&jk &e') quodlibet.
      * quod idem est.
    + modus aequans (Ordered.Law.comparison.equality.specification &k (\pi_1 &q)), &e |- kq.
      simpl.
      leibniz &kq in &jk |- *.
      match (&j <=> (\pi_1 &q)) with | Less | Equal | Greater end |- c.
      * quod idem est.
      * modus aequans (Ordered.Law.comparison.equality.specification &j (\pi_1 &q)), &c |- e'.
        ex (&jk &e') quodlibet.
      * quod idem est.
    + simpl.
      match (&j <=> (\pi_1 &q)) with | Less | Equal | Greater end |- c.
      * quod idem est.
      * quod idem est.
      * ipso &IH.
Qed.

(* Map.Ordered.Law.list.insertion.inclusion *)
Theorem inclusion
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (p : K \Product V) (x : K \Product V) (l : \List[K \Product V]),
      x \in insert p l -> x = p \Disjunction x \in l.
Proof.
  intros K E R O V p x l.
  match &l with | | q l' by IH end by List.induction.
  - ut supra.
  - leibniz (list.insertion.case.recurrence &p &q &l') in |- *.
    match ((\pi_1 &p) <=> (\pi_1 &q)) with | Less | Equal | Greater end |- e.
    + ut supra.
    + intro h.
      leibniz (List.Law.membership.case.recurrence &x &p &l') in &h.
      match &h with | xp | xl end.
      * disj &xp, _.
      * ipso (_ \disj (_ \disj &xl)).
    + intro h.
      leibniz (List.Law.membership.case.recurrence &x &q (insert &p &l')) in &h.
      match &h with | xq | inside end.
      * ipso (_ \disj (&xq \disj _)).
      * match (&IH &inside) with | xp | xl end.
        -- disj &xp, _.
        -- ipso (_ \disj (_ \disj &xl)).
Qed.

(* Map.Ordered.Law.list.insertion.order *)
Theorem order
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (p : K \Product V) (l : \List[K \Product V]),
      List.Sorted (\fun (a : K \Product V) (b : K \Product V) . (\pi_1 a) \precedes (\pi_1 b)) l
      -> List.Sorted
          (\fun (a : K \Product V) (b : K \Product V) . (\pi_1 a) \precedes (\pi_1 b))
          (insert p l).
Proof.
  intros K E R O V p l.
  match &l with | | q l' by IH end by List.induction.
  - intro s.
    ipso (\verum \conj \verum).
  - intro s.
    let proof s0 := simpl &s.
    match &s0 with | ql sl end.
    leibniz (list.insertion.case.recurrence &p &q &l') in |- *.
    match ((\pi_1 &p) <=> (\pi_1 &q)) with | Less | Equal | Greater end |- e.
    + modus aequans (Ordered.Law.comparison.strict.specification (\pi_1 &p) (\pi_1 &q)), &e |- pq.
      modus aequans (Ordered.reflection (\pi_1 &p) (\pi_1 &q)), &pq |- pq'.
      let proof al
        := List.Law.quantification.all.monotonicity
            (\fun (x : &K \Product &V) (h : ((\pi_1 &q) \precedes (\pi_1 x)) = true) .
              Ordered.Law.order.strict.transitivity (\pi_1 &p) (\pi_1 &q) (\pi_1 x) &pq' h)
            &ql.
      ipso ((&pq' \conj &al) \conj (&ql \conj &sl)).
    + modus aequans (Ordered.Law.comparison.equality.specification (\pi_1 &p) (\pi_1 &q)), &e |- pq.
      leibniz (symm &pq) in &ql.
      conj &ql, &sl.
    + modus aequans
        (Ordered.Law.comparison.strict.transposition.specification (\pi_1 &p) (\pi_1 &q)), &e
        |- qp.
      modus aequans (Ordered.reflection (\pi_1 &q) (\pi_1 &p)), &qp |- qp'.
      lemma above
        : \forall (x : &K \Product &V),
              x \in insert &p &l' -> ((\pi_1 &q) \precedes (\pi_1 x)) = true.
      {
        intros x m.
        match (inclusion &p x &l' &m) with | xp | xl end.
        - leibniz &xp in |- *.
          ipso &qp'.
        - ipso (List.Law.quantification.all.forward.specification &ql &x &xl).
      }
      ipso ((List.Law.quantification.all.backward.specification &above) \conj (&IH &sl)).
Qed.

End insertion. (* Map.Ordered.Law.list.insertion *)

Module removal. (* Map.Ordered.Law.list.removal *)

(* The loop of [list.remove] puts its accumulator, reversed, in front of what [list.remove]
 * gives.
 *)
#[local]
Lemma loop
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} (k : K) (m : \List[K \Product V]) (r : \List[K \Product V]),
      (fix go (m : \List[K \Product V]) (r : \List[K \Product V]) : \List[K \Product V] :=
        match m with
        | []      => List.reverse r
        | q :: m' =>
            match (k <=> (\pi_1 q)) with
            | Comparison.Less    =>
                List.fold.left (\swap (::)) m r
            | Comparison.Equal   =>
                List.fold.left (\swap (::)) m' r
            | Comparison.Greater => go m' (q :: r)
            end
        end)
        m r
      = List.fold.left (\swap (::))
          (list.remove k m) r.
Proof.
  intros K E R O V k m.
  match &m with | Nil | Cons q (m' by IH) end by List.induction.
  - intro r.
    quod idem est.
  - intro r.
    apply \delta-reduction list.remove to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    match (&k <=> (\pi_1 &q)) with | Less | Equal | Greater end; try? [quod idem est].
    leibniz
      -> (&IH (&q :: &r)),
      -> (&IH (&q :: []))
      in |- *.
    quod idem est.
Qed.

Module case. (* Map.Ordered.Law.list.removal.case *)

(* Map.Ordered.Law.list.removal.case.base *)
Theorem base
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} (k : K),
      list.remove k (@List.Nil (K \Product V)) = [].
Proof.
  intros K E R O V k.
  quod idem est.
Qed.

(* Map.Ordered.Law.list.removal.case.recurrence *)
Theorem recurrence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} (k : K) (q : K \Product V) (l : \List[K \Product V]),
      list.remove k (q :: l)
      = match (k <=> (\pi_1 q)) with
        | Comparison.Less    => q :: l
        | Comparison.Equal   => l
        | Comparison.Greater => q :: list.remove k l
        end.
Proof.
  intros K E R O V k q l.
  apply \delta-reduction list.remove to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  match (&k <=> (\pi_1 &q)) with | Less | Equal | Greater end; try? [quod idem est].
  ipso (list.removal.loop &k &l (&q :: [])).
Qed.

End case. (* Map.Ordered.Law.list.removal.case *)

(* Map.Ordered.Law.list.removal.absence *)
Theorem absence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (k : K) (l : \List[K \Product V]),
      List.Sorted (\fun (a : K \Product V) (b : K \Product V) . (\pi_1 a) \precedes (\pi_1 b)) l
      -> find k (remove k l) = None.
Proof.
  intros K E R O V k l.
  match &l with | | q l' by IH end by List.induction.
  - intro s.
    quod idem est.
  - intro s.
    let proof s0 := simpl &s.
    match &s0 with | ql sl end.
    leibniz (list.removal.case.recurrence &k &q &l') in |- *.
    match (&k <=> (\pi_1 &q)) with | Less | Equal | Greater end |- e.
    + simpl.
      leibniz &e in |- *.
      quod idem est.
    + modus aequans (Ordered.Law.comparison.equality.specification &k (\pi_1 &q)), &e |- kq.
      leibniz (symm &kq) in &ql.
      ipso (search.lower &k &l' &ql).
    + simpl.
      leibniz &e in |- *.
      ipso (&IH &sl).
Qed.

(* Map.Ordered.Law.list.removal.independence *)
Theorem independence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (j : K) (k : K) (l : \List[K \Product V]),
      List.Sorted (\fun (a : K \Product V) (b : K \Product V) . (\pi_1 a) \precedes (\pi_1 b)) l
      -> \neg (j = k) -> find j (remove k l) = find j l.
Proof.
  intros K E R O V j k l.
  match &l with | | q l' by IH end by List.induction.
  - intros s jk.
    quod idem est.
  - intros s jk.
    let proof s0 := simpl &s.
    match &s0 with | ql sl end.
    leibniz (list.removal.case.recurrence &k &q &l') in |- *.
    simpl.
    match (&k <=> (\pi_1 &q)) with | Less | Equal | Greater end |- e.
    + quod idem est.
    + modus aequans (Ordered.Law.comparison.equality.specification &k (\pi_1 &q)), &e |- kq.
      match (&j <=> (\pi_1 &q)) with | Less | Equal | Greater end |- c.
      * modus aequans (Ordered.Law.comparison.strict.specification &j (\pi_1 &q)), &c |- jq.
        modus aequans (Ordered.reflection &j (\pi_1 &q)), &jq |- jq'.
        let proof below
          := List.Law.quantification.all.monotonicity
              (\fun (x : &K \Product &V) (h : ((\pi_1 &q) \precedes (\pi_1 x)) = true) .
                Ordered.Law.order.strict.transitivity &j (\pi_1 &q) (\pi_1 x) &jq' h)
              &ql.
        ipso (search.lower &j &l' &below).
      * modus aequans (Ordered.Law.comparison.equality.specification &j (\pi_1 &q)), &c |- jq.
        ex (&jk (trans &jq, (symm &kq))) quodlibet.
      * quod idem est.
    + simpl.
      match (&j <=> (\pi_1 &q)) with | Less | Equal | Greater end |- c.
      * quod idem est.
      * quod idem est.
      * ipso (&IH &sl &jk).
Qed.

(* Map.Ordered.Law.list.removal.inclusion *)
Theorem inclusion
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (k : K) (x : K \Product V) (l : \List[K \Product V]),
      x \in remove k l -> x \in l.
Proof.
  intros K E R O V k x l.
  match &l with | | q l' by IH end by List.induction.
  - intro h.
    ipso &h.
  - leibniz (list.removal.case.recurrence &k &q &l') in |- *.
    match (&k <=> (\pi_1 &q)) with | Less | Equal | Greater end |- e.
    + intro h.
      ipso &h.
    + intro h.
      ipso (_ \disj &h).
    + intro h.
      leibniz (List.Law.membership.case.recurrence &x &q (remove &k &l')) in &h.
      match &h with | xq | inside end.
      * disj &xq, _.
      * ipso (_ \disj (&IH &inside)).
Qed.

(* Map.Ordered.Law.list.removal.order *)
Theorem order
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (k : K) (l : \List[K \Product V]),
      List.Sorted (\fun (a : K \Product V) (b : K \Product V) . (\pi_1 a) \precedes (\pi_1 b)) l
      -> List.Sorted
          (\fun (a : K \Product V) (b : K \Product V) . (\pi_1 a) \precedes (\pi_1 b))
          (remove k l).
Proof.
  intros K E R O V k l.
  match &l with | | q l' by IH end by List.induction.
  - intro s.
    ipso \verum.
  - intro s.
    let proof s0 := simpl &s.
    match &s0 with | ql sl end.
    leibniz (list.removal.case.recurrence &k &q &l') in |- *.
    match (&k <=> (\pi_1 &q)) with | Less | Equal | Greater end |- e.
    + ipso &s.
    + ipso &sl.
    + lemma above
        : \forall (x : &K \Product &V),
              x \in remove &k &l' -> ((\pi_1 &q) \precedes (\pi_1 x)) = true.
      {
        intros x m.
        ipso (List.Law.quantification.all.forward.specification &ql &x (inclusion &k &x &l' &m)).
      }
      ipso ((List.Law.quantification.all.backward.specification &above) \conj (&IH &sl)).
Qed.

End removal. (* Map.Ordered.Law.list.removal *)

Module merging. (* Map.Ordered.Law.list.merging *)

(* The loop of [list.merge] puts its accumulator, reversed, in front of what [list.merge]
 * gives.
 *)
#[local]
Lemma loop
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} (f : V -> V -> V) (l : \List[K \Product V]) (m : \List[K \Product V])
      (r : \List[K \Product V]),
      (fix go (l : \List[K \Product V]) (m : \List[K \Product V]) (r : \List[K \Product V])
        {struct l} : \List[K \Product V] :=
        match l with
        | []      => List.fold.left (\swap (::)) m r
        | p :: l' =>
            (fix walk (k : \List[K \Product V]) (r : \List[K \Product V]) : \List[K \Product V] :=
              match k with
              | []      =>
                  List.fold.left (\swap (::)) l r
              | q :: k' =>
                  match ((\pi_1 p) <=> (\pi_1 q)) with
                  | Comparison.Less    => go l' k (p :: r)
                  | Comparison.Equal   => go l' k' (((\pi_1 p) \product (f (\pi_2 p) (\pi_2 q))) :: r)
                  | Comparison.Greater => walk k' (q :: r)
                  end
              end)
              m r
        end)
        l m r
      = List.fold.left (\swap (::))
          (list.merge f l m) r.
Proof.
  intros K E R O V f l.
  match &l with | Nil | Cons p (l' by IH) end by List.induction.
  - intros m r.
    quod idem est.
  - intro m.
    apply \delta-reduction list.merge to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    match &m with | Nil | Cons q (m' by IH2) end by List.induction.
    + intro r.
      quod idem est.
    + intro r.
      match ((\pi_1 &p) <=> (\pi_1 &q)) with | Less | Equal | Greater end.
      * leibniz
          -> (&IH (&q :: &m') (&p :: &r)),
          -> (&IH (&q :: &m') (&p :: []))
          in |- *.
        quod idem est.
      * leibniz
          -> (&IH &m' (((\pi_1 &p) \product (&f (\pi_2 &p) (\pi_2 &q))) :: &r)),
          -> (&IH &m' (((\pi_1 &p) \product (&f (\pi_2 &p) (\pi_2 &q))) :: []))
          in |- *.
        quod idem est.
      * leibniz
          -> (&IH2 (&q :: &r)),
          -> (&IH2 (&q :: []))
          in |- *.
        quod idem est.
Qed.

Module case. (* Map.Ordered.Law.list.merging.case *)

Module base. (* Map.Ordered.Law.list.merging.case.base *)

(* Map.Ordered.Law.list.merging.case.base.left *)
Theorem left
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} (f : V -> V -> V) (m : \List[K \Product V]),
      list.merge f [] m = m.
Proof.
  intros K E R O V f m.
  quod idem est.
Qed.

(* Map.Ordered.Law.list.merging.case.base.right *)
Theorem right
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} (f : V -> V -> V) (l : \List[K \Product V]),
      list.merge f l [] = l.
Proof.
  intros K E R O V f l.
  match &l with | Nil | Cons p l' end; quod idem est.
Qed.

End base. (* Map.Ordered.Law.list.merging.case.base *)

(* Map.Ordered.Law.list.merging.case.recurrence *)
Theorem recurrence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} (f : V -> V -> V) (p : K \Product V) (q : K \Product V)
      (l : \List[K \Product V]) (m : \List[K \Product V]),
      list.merge f (p :: l) (q :: m)
      = match ((\pi_1 p) <=> (\pi_1 q)) with
        | Comparison.Less    => p :: list.merge f l (q :: m)
        | Comparison.Equal   => ((\pi_1 p) \product (f (\pi_2 p) (\pi_2 q))) :: list.merge f l m
        | Comparison.Greater => q :: list.merge f (p :: l) m
        end.
Proof.
  intros K E R O V f p q l m.
  apply \delta-reduction list.merge to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  match ((\pi_1 &p) <=> (\pi_1 &q)) with | Less | Equal | Greater end.
  - ipso (list.merging.loop &f &l (&q :: &m) (&p :: [])).
  - ipso (list.merging.loop &f &l &m (((\pi_1 &p) \product (&f (\pi_2 &p) (\pi_2 &q))) :: [])).
  - ipso (list.merging.loop &f (&p :: &l) &m (&q :: [])).
Qed.

End case. (* Map.Ordered.Law.list.merging.case *)

(* A key below every key of [l] and of [m] is below every key of their merge. *)
(* Map.Ordered.Law.list.merging.bound *)
Theorem bound
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (f : V -> V -> V) (b : K) (l : \List[K \Product V]) (m : \List[K \Product V]),
      List.All (\fun (x : K \Product V) . (b \precedes (\pi_1 x)) = true) l
      -> List.All (\fun (x : K \Product V) . (b \precedes (\pi_1 x)) = true) m
      -> List.All (\fun (x : K \Product V) . (b \precedes (\pi_1 x)) = true) (merge f l m).
Proof.
  intros K E R O V f b l.
  match &l with | | p l' by IH1 end by List.induction.
  - intros m al am.
    ipso &am.
  - intro m.
    match &m with | | q m' by IH2 end by List.induction.
    + intros al am.
      ipso &al.
    + intros al am.
      let proof al0 := simpl &al.
      let proof am0 := simpl &am.
      match &al0 with | bp al' end.
      match &am0 with | bq am' end.
      leibniz (list.merging.case.recurrence &f &p &q &l' &m') in |- *.
      match ((\pi_1 &p) <=> (\pi_1 &q)) with | Less | Equal | Greater end |- e.
      * ipso (&bp \conj (&IH1 (&q :: &m') &al' &am)).
      * ipso (&bp \conj (&IH1 &m' &al' &am')).
      * ipso (&bq \conj (&IH2 &al &am')).
Qed.

(* Map.Ordered.Law.list.merging.order *)
Theorem order
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (f : V -> V -> V) (l : \List[K \Product V]) (m : \List[K \Product V]),
      List.Sorted (\fun (a : K \Product V) (b : K \Product V) . (\pi_1 a) \precedes (\pi_1 b)) l
      -> List.Sorted (\fun (a : K \Product V) (b : K \Product V) . (\pi_1 a) \precedes (\pi_1 b)) m
      -> List.Sorted
          (\fun (a : K \Product V) (b : K \Product V) . (\pi_1 a) \precedes (\pi_1 b))
          (merge f l m).
Proof.
  intros K E R O V f l.
  match &l with | | p l' by IH1 end by List.induction.
  - intros m sl sm.
    ipso &sm.
  - intro m.
    match &m with | | q m' by IH2 end by List.induction.
    + intros sl sm.
      ipso &sl.
    + intros sl sm.
      let proof sl0 := simpl &sl.
      let proof sm0 := simpl &sm.
      match &sl0 with | pl sl' end.
      match &sm0 with | qm sm' end.
      leibniz (list.merging.case.recurrence &f &p &q &l' &m') in |- *.
      match ((\pi_1 &p) <=> (\pi_1 &q)) with | Less | Equal | Greater end |- e.
      * modus aequans (Ordered.Law.comparison.strict.specification (\pi_1 &p) (\pi_1 &q)), &e
          |- pq.
        modus aequans (Ordered.reflection (\pi_1 &p) (\pi_1 &q)), &pq |- pq'.
        let proof pm
          := List.Law.quantification.all.monotonicity
              (\fun (x : &K \Product &V) (h : ((\pi_1 &q) \precedes (\pi_1 x)) = true) .
                Ordered.Law.order.strict.transitivity (\pi_1 &p) (\pi_1 &q) (\pi_1 x) &pq' h)
              &qm.
        let proof above := bound &f (\pi_1 &p) &l' (&q :: &m') &pl (&pq' \conj &pm).
        ipso (&above \conj (&IH1 (&q :: &m') &sl' &sm)).
      * modus aequans (Ordered.Law.comparison.equality.specification (\pi_1 &p) (\pi_1 &q)), &e
          |- pq.
        leibniz (symm &pq) in &qm.
        let proof above := bound &f (\pi_1 &p) &l' &m' &pl &qm.
        ipso (&above \conj (&IH1 &m' &sl' &sm')).
      * modus aequans
          (Ordered.Law.comparison.strict.transposition.specification (\pi_1 &p) (\pi_1 &q)), &e
          |- qp.
        modus aequans (Ordered.reflection (\pi_1 &q) (\pi_1 &p)), &qp |- qp'.
        let proof ql
          := List.Law.quantification.all.monotonicity
              (\fun (x : &K \Product &V) (h : ((\pi_1 &p) \precedes (\pi_1 x)) = true) .
                Ordered.Law.order.strict.transitivity (\pi_1 &q) (\pi_1 &p) (\pi_1 x) &qp' h)
              &pl.
        let proof above := bound &f (\pi_1 &q) (&p :: &l') &m' (&qp' \conj &ql) &qm.
        ipso (&above \conj (&IH2 &sl &sm')).
Qed.

(* At a key of both [l] and [m], [f] merges the two values; at a key of one, its value stays. *)
(* Map.Ordered.Law.list.merging.retrieval *)
Theorem retrieval
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (f : V -> V -> V) (k : K) (l : \List[K \Product V]) (m : \List[K \Product V]),
      find k (merge f l m) = Option.adjoin f (find k l) (find k m).
Proof.
  intros K E R O V f k l.
  lemma right : \forall (o : Option &V), Option.adjoin &f o None = o.
  {
    intro o.
    match &o with | | a end; quod idem est.
  }
  match &l with | | p l' by IH1 end by List.induction.
  - intro m.
    quod idem est.
  - intro m.
    match &m with | | q m' by IH2 end by List.induction.
    + ipso (symm (&right (find &k (&p :: &l')))).
    + leibniz (list.merging.case.recurrence &f &p &q &l' &m') in |- *.
      match ((\pi_1 &p) <=> (\pi_1 &q)) with | Less | Equal | Greater end |- e.
      * modus aequans (Ordered.Law.comparison.strict.specification (\pi_1 &p) (\pi_1 &q)), &e
          |- pq.
        unfold find in |- *.
        match (&k <=> (\pi_1 &p)) with | Less | Equal | Greater end |- c.
        -- modus aequans (Ordered.Law.comparison.strict.specification &k (\pi_1 &p)), &c |- kp.
           let proof kq := Ordered.transitivity &k (\pi_1 &p) (\pi_1 &q) &kp &pq.
           modus aequans (Ordered.Law.comparison.strict.specification &k (\pi_1 &q)), &kq |- c'.
           leibniz &c' in |- *.
           quod idem est.
        -- modus aequans (Ordered.Law.comparison.equality.specification &k (\pi_1 &p)), &c |- kp.
           leibniz &kp in |- *.
           modus aequans (Ordered.Law.comparison.strict.specification (\pi_1 &p) (\pi_1 &q)), &pq
             |- c'.
           leibniz &c' in |- *.
           quod idem est.
        -- ipso (&IH1 (&q :: &m')).
      * modus aequans (Ordered.Law.comparison.equality.specification (\pi_1 &p) (\pi_1 &q)), &e
          |- pq.
        unfold find in |- *.
        simpl.
        leibniz (symm &pq) in |- *.
        match (&k <=> (\pi_1 &p)) with | Less | Equal | Greater end |- c.
        -- quod idem est.
        -- quod idem est.
        -- ipso (&IH1 &m').
      * modus aequans
          (Ordered.Law.comparison.strict.transposition.specification (\pi_1 &p) (\pi_1 &q)), &e
          |- qp.
        unfold find in |- *.
        match (&k <=> (\pi_1 &q)) with | Less | Equal | Greater end |- c.
        -- modus aequans (Ordered.Law.comparison.strict.specification &k (\pi_1 &q)), &c |- kq.
           let proof kp := Ordered.transitivity &k (\pi_1 &q) (\pi_1 &p) &kq &qp.
           modus aequans (Ordered.Law.comparison.strict.specification &k (\pi_1 &p)), &kp |- c'.
           leibniz &c' in |- *.
           quod idem est.
        -- modus aequans (Ordered.Law.comparison.equality.specification &k (\pi_1 &q)), &c |- kq.
           leibniz &kq in |- *.
           modus aequans (Ordered.Law.comparison.strict.specification (\pi_1 &q) (\pi_1 &p)), &qp
             |- c'.
           leibniz &c' in |- *.
           quod idem est.
        -- ipso &IH2.
Qed.

End merging. (* Map.Ordered.Law.list.merging *)

Module intersecting. (* Map.Ordered.Law.list.intersecting *)

(* The loop of [list.intersect] puts its accumulator, reversed, in front of what
 * [list.intersect] gives.
 *)
#[local]
Lemma loop
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} (f : V -> V -> V) (l : \List[K \Product V]) (m : \List[K \Product V])
      (r : \List[K \Product V]),
      (fix go (l : \List[K \Product V]) (m : \List[K \Product V]) (r : \List[K \Product V])
        {struct l} : \List[K \Product V] :=
        match l with
        | []      => List.reverse r
        | p :: l' =>
            (fix walk (k : \List[K \Product V]) (r : \List[K \Product V]) : \List[K \Product V] :=
              match k with
              | []      => List.reverse r
              | q :: k' =>
                  match ((\pi_1 p) <=> (\pi_1 q)) with
                  | Comparison.Less    => go l' k r
                  | Comparison.Equal   => go l' k' (((\pi_1 p) \product (f (\pi_2 p) (\pi_2 q))) :: r)
                  | Comparison.Greater => walk k' r
                  end
              end)
              m r
        end)
        l m r
      = List.fold.left (\swap (::))
          (list.intersect f l m) r.
Proof.
  intros K E R O V f l.
  match &l with | Nil | Cons p (l' by IH) end by List.induction.
  - intros m r.
    quod idem est.
  - intro m.
    apply \delta-reduction list.intersect to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    match &m with | Nil | Cons q (m' by IH2) end by List.induction.
    + intro r.
      quod idem est.
    + intro r.
      match ((\pi_1 &p) <=> (\pi_1 &q)) with | Less | Equal | Greater end.
      * leibniz
          -> (&IH (&q :: &m') &r),
          -> (&IH (&q :: &m') [])
          in |- *.
        quod idem est.
      * leibniz
          -> (&IH &m' (((\pi_1 &p) \product (&f (\pi_2 &p) (\pi_2 &q))) :: &r)),
          -> (&IH &m' (((\pi_1 &p) \product (&f (\pi_2 &p) (\pi_2 &q))) :: []))
          in |- *.
        quod idem est.
      * ipso (&IH2 &r).
Qed.

Module case. (* Map.Ordered.Law.list.intersecting.case *)

Module base. (* Map.Ordered.Law.list.intersecting.case.base *)

(* Map.Ordered.Law.list.intersecting.case.base.left *)
Theorem left
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} (f : V -> V -> V) (m : \List[K \Product V]),
      list.intersect f [] m = [].
Proof.
  intros K E R O V f m.
  quod idem est.
Qed.

(* Map.Ordered.Law.list.intersecting.case.base.right *)
Theorem right
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} (f : V -> V -> V) (l : \List[K \Product V]),
      list.intersect f l [] = [].
Proof.
  intros K E R O V f l.
  match &l with | Nil | Cons p l' end; quod idem est.
Qed.

End base. (* Map.Ordered.Law.list.intersecting.case.base *)

(* Map.Ordered.Law.list.intersecting.case.recurrence *)
Theorem recurrence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} (f : V -> V -> V) (p : K \Product V) (q : K \Product V)
      (l : \List[K \Product V]) (m : \List[K \Product V]),
      list.intersect f (p :: l) (q :: m)
      = match ((\pi_1 p) <=> (\pi_1 q)) with
        | Comparison.Less    => list.intersect f l (q :: m)
        | Comparison.Equal   => ((\pi_1 p) \product (f (\pi_2 p) (\pi_2 q))) :: list.intersect f l m
        | Comparison.Greater => list.intersect f (p :: l) m
        end.
Proof.
  intros K E R O V f p q l m.
  apply \delta-reduction list.intersect to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  match ((\pi_1 &p) <=> (\pi_1 &q)) with | Less | Equal | Greater end.
  - ipso (list.intersecting.loop &f &l (&q :: &m) []).
  - ipso (list.intersecting.loop &f &l &m (((\pi_1 &p) \product (&f (\pi_2 &p) (\pi_2 &q))) :: [])).
  - ipso (list.intersecting.loop &f (&p :: &l) &m []).
Qed.

End case. (* Map.Ordered.Law.list.intersecting.case *)

(* A key below every key of [l] is below every key of its intersection with [m]. *)
(* Map.Ordered.Law.list.intersecting.bound *)
Theorem bound
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (f : V -> V -> V) (b : K) (l : \List[K \Product V]) (m : \List[K \Product V]),
      List.All (\fun (x : K \Product V) . (b \precedes (\pi_1 x)) = true) l
      -> List.All (\fun (x : K \Product V) . (b \precedes (\pi_1 x)) = true) (intersect f l m).
Proof.
  intros K E R O V f b l.
  match &l with | | p l' by IH1 end by List.induction.
  - intros m al.
    ipso \verum.
  - intro m.
    match &m with | | q m' by IH2 end by List.induction.
    + intro al.
      ipso \verum.
    + intro al.
      let proof al0 := simpl &al.
      match &al0 with | bp al' end.
      leibniz (list.intersecting.case.recurrence &f &p &q &l' &m') in |- *.
      match ((\pi_1 &p) <=> (\pi_1 &q)) with | Less | Equal | Greater end |- e.
      * ipso (&IH1 (&q :: &m') &al').
      * ipso (&bp \conj (&IH1 &m' &al')).
      * ipso (&IH2 &al).
Qed.

(* Map.Ordered.Law.list.intersecting.order *)
Theorem order
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (f : V -> V -> V) (l : \List[K \Product V]) (m : \List[K \Product V]),
      List.Sorted (\fun (a : K \Product V) (b : K \Product V) . (\pi_1 a) \precedes (\pi_1 b)) l
      -> List.Sorted
          (\fun (a : K \Product V) (b : K \Product V) . (\pi_1 a) \precedes (\pi_1 b))
          (intersect f l m).
Proof.
  intros K E R O V f l.
  match &l with | | p l' by IH1 end by List.induction.
  - intros m sl.
    ipso \verum.
  - intro m.
    match &m with | | q m' by IH2 end by List.induction.
    + intro sl.
      ipso \verum.
    + intro sl.
      let proof sl0 := simpl &sl.
      match &sl0 with | pl sl' end.
      leibniz (list.intersecting.case.recurrence &f &p &q &l' &m') in |- *.
      match ((\pi_1 &p) <=> (\pi_1 &q)) with | Less | Equal | Greater end |- e.
      * ipso (&IH1 (&q :: &m') &sl').
      * ipso ((bound &f (\pi_1 &p) &l' &m' &pl) \conj (&IH1 &m' &sl')).
      * ipso (&IH2 &sl).
Qed.

(* At a key of both [l] and [m], [f] merges the two values; any other key is missing. *)
(* Map.Ordered.Law.list.intersecting.retrieval *)
Theorem retrieval
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (f : V -> V -> V) (k : K) (l : \List[K \Product V]) (m : \List[K \Product V]),
      List.Sorted (\fun (a : K \Product V) (b : K \Product V) . (\pi_1 a) \precedes (\pi_1 b)) l
      -> find k (intersect f l m)
         = (find k l) \bind (\fun (a : V) . (f a) \map (find k m)).
Proof.
  intros K E R O V f k l.
  (* At or below the key of [p], an intersection of pairs whose keys are above it finds
   * nothing.
   *)
  lemma tail
    : \forall (p : &K \Product &V) (n : \List[&K \Product &V]) (o : \List[&K \Product &V]),
        List.All (\fun (x : &K \Product &V) . ((\pi_1 p) \precedes (\pi_1 x)) = true) n
        -> (&k <=> (\pi_1 p)) = Comparison.Less \Disjunction (&k <=> (\pi_1 p)) = Comparison.Equal
        -> find &k (intersect &f n o) = None.
  {
    intros p n o a d.
    let proof a' := bound &f (\pi_1 &p) &n &o &a.
    match &d with | c | c end.
    - modus aequans (Ordered.Law.comparison.strict.specification &k (\pi_1 &p)), &c |- kp.
      modus aequans (Ordered.reflection &k (\pi_1 &p)), &kp |- kp'.
      let proof below
        := List.Law.quantification.all.monotonicity
            (\fun (x : &K \Product &V) (h : ((\pi_1 &p) \precedes (\pi_1 x)) = true) .
              Ordered.Law.order.strict.transitivity &k (\pi_1 &p) (\pi_1 x) &kp' h)
            &a'.
      ipso (search.lower &k _ &below).
    - modus aequans (Ordered.Law.comparison.equality.specification &k (\pi_1 &p)), &c |- kp.
      leibniz (symm &kp) in &a'.
      ipso (search.lower &k _ &a').
  }
  match &l with | | p l' by IH1 end by List.induction.
  - intros m sl.
    quod idem est.
  - intro m.
    match &m with | | q m' by IH2 end by List.induction.
    + intro sl.
      simpl.
      match (&k <=> (\pi_1 &p)) with | Less | Equal | Greater end |- c.
      * quod idem est.
      * quod idem est.
      * match (find &k &l') with | | a end; quod idem est.
    + intro sl.
      let proof sl0 := simpl &sl.
      match &sl0 with | pl sl' end.
      leibniz (list.intersecting.case.recurrence &f &p &q &l' &m') in |- *.
      simpl.
      match ((\pi_1 &p) <=> (\pi_1 &q)) with | Less | Equal | Greater end |- e.
      * modus aequans (Ordered.Law.comparison.strict.specification (\pi_1 &p) (\pi_1 &q)), &e
          |- pq.
        match (&k <=> (\pi_1 &p)) with | Less | Equal | Greater end |- c.
        -- ipso (&tail &p &l' (&q :: &m') &pl (&c \disj _)).
        -- modus aequans (Ordered.Law.comparison.equality.specification &k (\pi_1 &p)), &c |- kp.
           let proof none := &tail &p &l' (&q :: &m') &pl (_ \disj &c).
           leibniz &none in |- *.
           leibniz &kp in |- *.
           modus aequans (Ordered.Law.comparison.strict.specification (\pi_1 &p) (\pi_1 &q)), &pq
             |- c'.
           leibniz &c' in |- *.
           quod idem est.
        -- ipso (&IH1 (&q :: &m') &sl').
      * modus aequans (Ordered.Law.comparison.equality.specification (\pi_1 &p) (\pi_1 &q)), &e
          |- pq.
        unfold find in |- *.
        simpl.
        leibniz (symm &pq) in |- *.
        match (&k <=> (\pi_1 &p)) with | Less | Equal | Greater end |- c.
        -- quod idem est.
        -- quod idem est.
        -- ipso (&IH1 &m' &sl').
      * modus aequans
          (Ordered.Law.comparison.strict.transposition.specification (\pi_1 &p) (\pi_1 &q)), &e
          |- qp.
        (* Below the head [p] of the first list, its intersection with the rest finds nothing. *)
        lemma ahead
          : R &k (\pi_1 &p)
            -> find &k (intersect &f (&p :: &l') &m') = None
               \Conjunction (&k <=> (\pi_1 &p)) = Comparison.Less.
        {
          intro kp.
          modus aequans (Ordered.reflection &k (\pi_1 &p)), &kp |- kp'.
          let proof rest
            := List.Law.quantification.all.monotonicity
                (\fun (x : &K \Product &V) (h : ((\pi_1 &p) \precedes (\pi_1 x)) = true) .
                  Ordered.Law.order.strict.transitivity &k (\pi_1 &p) (\pi_1 x) &kp' h)
                &pl.
          let proof none := search.lower &k _ (bound &f &k (&p :: &l') &m' (&kp' \conj &rest)).
          modus aequans (Ordered.Law.comparison.strict.specification &k (\pi_1 &p)), &kp |- c'.
          conj &none, &c'.
        }
        match (&k <=> (\pi_1 &q)) with | Less | Equal | Greater end |- c.
        -- modus aequans (Ordered.Law.comparison.strict.specification &k (\pi_1 &q)), &c |- kq.
           match (&ahead (Ordered.transitivity &k (\pi_1 &q) (\pi_1 &p) &kq &qp)) with
           | none c' end.
           leibniz &c' in |- *.
           ipso &none.
        -- modus aequans (Ordered.Law.comparison.equality.specification &k (\pi_1 &q)), &c |- kq.
           leibniz (symm &kq) in &qp.
           match (&ahead &qp) with | none c' end.
           leibniz &c' in |- *.
           ipso &none.
        -- ipso (&IH2 &sl).
Qed.

End intersecting. (* Map.Ordered.Law.list.intersecting *)

Module mapping. (* Map.Ordered.Law.list.mapping *)

(* A function on the values leaves the keys, and so their order. *)
(* Map.Ordered.Law.list.mapping.order *)
Theorem order
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {W : \Universe} (f : V -> W) (l : \List[K \Product V]),
      List.Sorted (\fun (a : K \Product V) (b : K \Product V) . (\pi_1 a) \precedes (\pi_1 b)) l
      -> List.Sorted
          (\fun (a : K \Product W) (b : K \Product W) . (\pi_1 a) \precedes (\pi_1 b))
          ((\fun (x : K \Product V) . ((\pi_1 x) \product (f (\pi_2 x)))) \map l).
Proof.
  intros K E R O V W f l s.
  ipso (modus aequans (List.Law.sortedness.mapping
            (\fun (a : &K \Product &W) (b : &K \Product &W) . (\pi_1 a) \precedes (\pi_1 b))
            (\fun (x : &K \Product &V) . ((\pi_1 x) \product (&f (\pi_2 x)))) &l), &s).
Qed.

End mapping. (* Map.Ordered.Law.list.mapping *)

Module stacking. (* Map.Ordered.Law.list.stacking *)

(* The loop of [list.push] puts its accumulator, reversed, in front of what [list.push]
 * gives.
 *)
#[local]
Lemma loop
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} (t : \List[Option (\List[K \Product V])]) (c : \List[K \Product V])
      (a : \List[Option (\List[K \Product V])]),
      (fix go (c : \List[K \Product V]) (t : \List[Option (\List[K \Product V])])
        (a : \List[Option (\List[K \Product V])]) : \List[Option (\List[K \Product V])] :=
        match t with
        | []           =>
            List.fold.left
              (\swap (::))
              (Some c :: []) a
        | None :: t'   =>
            List.fold.left
              (\swap (::))
              (Some c :: t') a
        | Some q :: t' => go (list.merge (\right) q c) t' (None :: a)
        end)
        c t a
      = List.fold.left
          (\swap (::))
          (list.push c t) a.
Proof.
  intros K E R O V t.
  match &t with | Nil | Cons o (t' by IH) end by List.induction.
  - intros c a.
    quod idem est.
  - intros c a.
    match &o with | None | Some q end; try? [quod idem est].
    apply \delta-reduction list.push to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    leibniz
      -> (&IH (list.merge (\right) &q &c) (None :: &a)),
      -> (&IH (list.merge (\right) &q &c) (None :: []))
      in |- *.
    quod idem est.
Qed.

Module push. (* Map.Ordered.Law.list.stacking.push *)

Module case. (* Map.Ordered.Law.list.stacking.push.case *)

(* Map.Ordered.Law.list.stacking.push.case.base *)
Theorem base
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} (r : \List[K \Product V]),
      list.push r [] = Some r :: [].
Proof.
  intros K E R O V r.
  quod idem est.
Qed.

(* Map.Ordered.Law.list.stacking.push.case.recurrence *)
Theorem recurrence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} (r : \List[K \Product V]) (o : Option (\List[K \Product V]))
      (s : \List[Option (\List[K \Product V])]),
      list.push r (o :: s)
      = match o with
        | None   => Some r :: s
        | Some q => None :: list.push (list.merge (\right) q r) s
        end.
Proof.
  intros K E R O V r o s.
  match &o with | None | Some q end; try? [quod idem est].
  ipso (list.stacking.loop &s (list.merge (\right) &q &r) (None :: [])).
Qed.

End case. (* Map.Ordered.Law.list.stacking.push.case *)

End push. (* Map.Ordered.Law.list.stacking.push *)

Module flush. (* Map.Ordered.Law.list.stacking.flush *)

Module case. (* Map.Ordered.Law.list.stacking.flush.case *)

(* Map.Ordered.Law.list.stacking.flush.case.base *)
Theorem base
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe},
      list.flush (@List.Nil (Option (\List[K \Product V]))) = [].
Proof.
  intros K E R O V.
  quod idem est.
Qed.

(* Map.Ordered.Law.list.stacking.flush.case.recurrence *)
Theorem recurrence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} (o : Option (\List[K \Product V])) (s : \List[Option (\List[K \Product V])]),
      list.flush (o :: s)
      = match o with
        | None   => list.flush s
        | Some r => list.merge (\right) (list.flush s) r
        end.
Proof.
  intros K E R O V o s.
  ipso (List.Law.folding.right.case.recurrence _ _ &o &s).
Qed.

End case. (* Map.Ordered.Law.list.stacking.flush.case *)

End flush. (* Map.Ordered.Law.list.stacking.flush *)

(* Map.Ordered.Law.list.stacking.order *)
Theorem order
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (r : \List[K \Product V]) (s : \List[Option (\List[K \Product V])]),
      List.Sorted (\fun (a : K \Product V) (b : K \Product V) . (\pi_1 a) \precedes (\pi_1 b)) r
      -> List.All
          (\fun (o : Option (\List[K \Product V])) .
            match o with
            | None   => \Verum
            | Some q =>
                List.Sorted
                  (\fun (a : K \Product V) (b : K \Product V) . (\pi_1 a) \precedes (\pi_1 b)) q
            end)
          s
      -> List.All
          (\fun (o : Option (\List[K \Product V])) .
            match o with
            | None   => \Verum
            | Some q =>
                List.Sorted
                  (\fun (a : K \Product V) (b : K \Product V) . (\pi_1 a) \precedes (\pi_1 b)) q
            end)
          (push r s).
Proof.
  intros K E R O V r s.
  extro &r.
  match &s with | | o s' by IH end by List.induction.
  - intros r kr a.
    ipso (&kr \conj \verum).
  - intros r kr a.
    simpl &a.
    match &a with | po as' end.
    match &o with | | q end.
    + conj &kr, &as'.
    + leibniz (list.stacking.push.case.recurrence &r (Some &q) &s') in |- *.
      ipso (\verum \conj (&IH (merge (\right) &q &r)
                      (merging.order _ &q &r &po &kr) &as')).
Qed.

(* Map.Ordered.Law.list.stacking.flattening *)
Theorem flattening
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (s : \List[Option (\List[K \Product V])]),
      List.All
        (\fun (o : Option (\List[K \Product V])) .
          match o with
          | None   => \Verum
          | Some q =>
              List.Sorted
                (\fun (a : K \Product V) (b : K \Product V) . (\pi_1 a) \precedes (\pi_1 b)) q
          end)
        s
      -> List.Sorted
          (\fun (a : K \Product V) (b : K \Product V) . (\pi_1 a) \precedes (\pi_1 b))
          (flush s).
Proof.
  intros K E R O V s.
  match &s with | | o s' by IH end by List.induction.
  - intro a.
    ipso \verum.
  - intro a.
    leibniz (list.stacking.flush.case.recurrence &o &s') in |- *.
    simpl &a.
    match &a with | po as' end.
    match &o with | | q end.
    + ipso (&IH &as').
    + ipso (merging.order _ _ &q (&IH &as') &po).
Qed.

(* Map.Ordered.Law.list.stacking.iteration *)
Theorem iteration
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (l : \List[K \Product V]) (s : \List[Option (\List[K \Product V])]),
      List.All
        (\fun (o : Option (\List[K \Product V])) .
          match o with
          | None   => \Verum
          | Some q =>
              List.Sorted
                (\fun (a : K \Product V) (b : K \Product V) . (\pi_1 a) \precedes (\pi_1 b)) q
          end)
        s
      -> List.All
          (\fun (o : Option (\List[K \Product V])) .
            match o with
            | None   => \Verum
            | Some q =>
                List.Sorted
                  (\fun (a : K \Product V) (b : K \Product V) . (\pi_1 a) \precedes (\pi_1 b)) q
            end)
          (List.fold.left
            (\fun (t : \List[Option (\List[K \Product V])]) (p : K \Product V) . push (p :: []) t)
            s l).
Proof.
  intros K E R O V l.
  match &l with | | p l' by IH end by List.induction.
  - intros s a.
    ipso &a.
  - intros s a.
    ipso (&IH (push (&p :: []) &s) (order (&p :: []) &s (\verum \conj \verum) &a)).
Qed.

(* A run pushed onto a stack stands over the earlier runs at a key of both. *)
(* Map.Ordered.Law.list.stacking.retrieval *)
Theorem retrieval
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (k : K) (r : \List[K \Product V]) (s : \List[Option (\List[K \Product V])]),
      find k (flush (push r s))
      = Option.adjoin (\right) (find k (flush s)) (find k r).
Proof.
  intros K E R O V k r s.
  lemma assoc
    : \forall (a : Option &V) (b : Option &V) (c : Option &V),
        Option.adjoin (\right) (Option.adjoin (\right) a b)
          c
        = Option.adjoin (\right) a
          (Option.adjoin (\right) b c).
  {
    intros a b c.
    match &a with | | x end; match &b with | | y end; match &c with | | z end; quod idem est.
  }
  extro &r.
  match &s with | | o s' by IH end by List.induction.
  - intro r.
    quod idem est.
  - intro r.
    match &o with | | q end.
    + leibniz (list.stacking.push.case.recurrence &r None &s') in |- *.
      apply \iota-reduction to |- *.
      leibniz
        -> (list.stacking.flush.case.recurrence (Some &r) &s'),
        -> (list.stacking.flush.case.recurrence None &s')
        in |- *.
      ipso (merging.retrieval (\right) &k (flush &s') &r).
    + leibniz (list.stacking.push.case.recurrence &r (Some &q) &s') in |- *.
      apply \iota-reduction to |- *.
      leibniz
        -> (list.stacking.flush.case.recurrence None (push (merge (\right) &q &r) &s')),
        -> (list.stacking.flush.case.recurrence (Some &q) &s')
        in |- *.
      let proof ih := &IH (merge (\right) &q &r).
      let proof m1 := merging.retrieval (\right) &k &q &r.
      let proof m2 := merging.retrieval (\right) &k (flush &s') &q.
      leibniz &m1 in &ih.
      leibniz (symm (&assoc (find &k (flush &s')) (find &k &q) (find &k &r))) in &ih.
      leibniz (symm &m2) in &ih.
      ipso &ih.
Qed.

End stacking. (* Map.Ordered.Law.list.stacking *)

(* Two lists of pairs in increasing order of their keys that agree at every key are equal. *)
(* Map.Ordered.Law.list.extensionality *)
Theorem extensionality
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (l : \List[K \Product V]) (m : \List[K \Product V]),
      List.Sorted (\fun (a : K \Product V) (b : K \Product V) . (\pi_1 a) \precedes (\pi_1 b)) l
      -> List.Sorted (\fun (a : K \Product V) (b : K \Product V) . (\pi_1 a) \precedes (\pi_1 b)) m
      -> (\forall (k : K), find k l = find k m)
      -> l = m.
Proof.
  intros K E R O V l.
  lemma at_key : \forall (n : \List[&K \Product &V]) (p : &K \Product &V),
    find (\pi_1 p) (p :: n) = Some (\pi_2 p).
  {
    intros n p.
    simpl.
    leibniz (Ordered.Law.comparison.reflexivity (\pi_1 &p)) in |- *.
    quod idem est.
  }
  (* At or below the key of [p], pairs whose keys are above it find nothing. *)
  lemma tail
    : \forall (n : \List[&K \Product &V]) (p : &K \Product &V) (k : &K),
        List.All (\fun (x : &K \Product &V) . ((\pi_1 p) \precedes (\pi_1 x)) = true) n
        -> (k <=> (\pi_1 p)) = Comparison.Less \Disjunction (k <=> (\pi_1 p)) = Comparison.Equal
        -> find k n = None.
  {
    intros n p k a d.
    match &d with | c | c end.
    - modus aequans (Ordered.Law.comparison.strict.specification &k (\pi_1 &p)), &c |- kp.
      modus aequans (Ordered.reflection &k (\pi_1 &p)), &kp |- kp'.
      let proof below
        := List.Law.quantification.all.monotonicity
            (\fun (x : &K \Product &V) (h : ((\pi_1 &p) \precedes (\pi_1 x)) = true) .
              Ordered.Law.order.strict.transitivity &k (\pi_1 &p) (\pi_1 x) &kp' h)
            &a.
      ipso (search.lower &k &n &below).
    - modus aequans (Ordered.Law.comparison.equality.specification &k (\pi_1 &p)), &c |- kp.
      leibniz (symm &kp) in &a.
      ipso (search.lower &k &n &a).
  }
  match &l with | | p l' by IH end by List.induction.
  - intro m.
    match &m with | | q m' end.
    + intros sl sm h.
      quod idem est.
    + intros sl sm h.
      let proof hq := &h (\pi_1 &q).
      leibniz (&at_key &m' &q) in &hq.
      ex &hq quodlibet.
  - intro m.
    match &m with | | q m' end.
    + intros sl sm h.
      let proof hp := &h (\pi_1 &p).
      leibniz (&at_key &l' &p) in &hp.
      ex &hp quodlibet.
    + intros sl sm h.
      let proof sl0 := simpl &sl.
      let proof sm0 := simpl &sm.
      match &sl0 with | pl sl' end.
      match &sm0 with | qm sm' end.
      match ((\pi_1 &p) <=> (\pi_1 &q)) with | Less | Equal | Greater end |- e.
      * let proof hp := &h (\pi_1 &p).
        leibniz (&at_key &l' &p) in &hp.
        unfold find in &hp.
        leibniz &e in &hp.
        ex &hp quodlibet.
      * modus aequans (Ordered.Law.comparison.equality.specification (\pi_1 &p) (\pi_1 &q)), &e
          |- pq.
        let proof hp := &h (\pi_1 &p).
        leibniz (&at_key &l' &p) in &hp.
        unfold find in &hp.
        leibniz &e in &hp.
        let proof vq := Option.Law.some.injectivity &hp.
        lemma heads : &p = &q.
        {
          match &p with | introduction a x end.
          match &q with | introduction b y end.
          simpl &pq, &vq.
          leibniz
            -> &pq,
            -> &vq
            in |- *.
          quod idem est.
        }
        lemma tails : \forall (k : &K), find k &l' = find k &m'.
        {
          intro k.
          let proof hk := &h &k.
          unfold find in &hk.
          leibniz (symm &pq) in &hk.
          match (&k <=> (\pi_1 &p)) with | Less | Equal | Greater end |- c.
          - leibniz (symm &pq) in &qm.
            ipso
              (trans (&tail &l' &p &k &pl (&c \disj _)), (symm (&tail &m' &p &k &qm (&c \disj _)))).
          - leibniz (symm &pq) in &qm.
            ipso
              (trans (&tail &l' &p &k &pl (_ \disj &c)), (symm (&tail &m' &p &k &qm (_ \disj &c)))).
          - ipso &hk.
        }
        leibniz &heads in |- *.
        leibniz (&IH &m' &sl' &sm' &tails) in |- *.
        quod idem est.
      * let proof hq := &h (\pi_1 &q).
        leibniz (&at_key &m' &q) in &hq.
        unfold find in &hq.
        modus aequans
          (Ordered.Law.comparison.strict.transposition.specification (\pi_1 &p) (\pi_1 &q)), &e
          |- qp.
        modus aequans (Ordered.Law.comparison.strict.specification (\pi_1 &q) (\pi_1 &p)), &qp
          |- c.
        leibniz &c in &hq.
        ex &hq quodlibet.
Qed.

End list. (* Map.Ordered.Law.list *)

(* The laws of the tree that holds a map's pairs. *)
Module tree. (* Map.Ordered.Law.tree *)

(* When [find] finds [v] at [k], the pair of [k] and [v] is in [t]. *)
(* Map.Ordered.Law.tree.membership *)
Theorem membership
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (k : K) (v : V) (t : Tree.Binary (K \Product V)),
      Map.Ordered.tree.find k t = Some v -> (k \product v) \in t.
Proof.
  intros K E R O V k v t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) end by Tree.Binary.induction.
  - intro h.
    ex &h quodlibet.
  - match &b with | introduction bk bv end.
    simpl.
    match (&k <=> &bk) with | Less | Equal | Greater end |- c.
    + intro h.
      ipso ((&IHl &h) \disj _).
    + intro h.
      modus aequans (Ordered.Law.comparison.equality.specification &k &bk), &c |- kb.
      let proof vb := Option.Law.some.injectivity &h.
      leibniz
        -> &kb,
        -> &vb
        in |- *.
      ipso (_ \disj ((Identity.reflexivity _) \disj _)).
    + intro h.
      ipso (_ \disj (_ \disj (&IHr &h))).
Qed.

Module search. (* Map.Ordered.Law.tree.search *)

(* On a tree ordered by its keys, [find] gives what it gives on the pairs of the tree in
 * order.
 *)
(* Map.Ordered.Law.tree.search.conversion *)
Theorem conversion
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (k : K) (t : Tree.Binary (K \Product V)),
      Tree.Bst.Ordered R (\pi_1 \map t)
      -> Map.Ordered.tree.find k t = Map.Ordered.list.find k (t \into \List[K \Product V]).
Proof.
  intros K E R O V k t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) end by Tree.Binary.induction.
  - intro o.
    quod idem est.
  - intro o.
    let proof o1 := &o.
    leibniz (Tree.Binary.Law.mapping.case.recurrence \pi_1 &l &b &r) in &o1.
    let proof o0 := simpl &o1.
    match &o0 with | al rest end.
    match &rest with | ar rest' end.
    match &rest' with | ol or end.
    modus aequans (Tree.Binary.Law.quantification.all.specification _ _), &al |- below.
    lemma inside
      : \forall (q : &K \Product &V),
          (q \in (&l \into \List[&K \Product &V])) -> ((\pi_1 q) \precedes (\pi_1 &b)) = true.
    {
      intros q m.
      modus aequans (Tree.Binary.Law.conversion.membership _ _), &m |- c.
      let proof lq :=
        &below (\pi_1 &q) (Tree.Binary.Law.mapping.preservation.membership \pi_1 &q &l &c).
      ipso (modus aequans (Ordered.reflection (\pi_1 &q) (\pi_1 &b)), &lq).
    }
    let proof front := List.Law.quantification.all.backward.specification &inside.
    simpl.
    leibniz (Tree.Binary.Law.conversion.into.list.case.recurrence &l &b &r) in |- *.
    match (&k <=> (\pi_1 &b)) with | Less | Equal | Greater end |- c.
    + lemma none
        : Map.Ordered.list.find &k (&b :: (&r \into \List[&K \Product &V])) = None.
      {
        simpl.
        leibniz &c in |- *.
        quod idem est.
      }
      let proof p := list.search.prefix &k (&l \into \List[&K \Product &V]) _ &none.
      ipso (trans (&IHl &ol), (symm &p)).
    + modus aequans (Ordered.Law.comparison.equality.specification &k (\pi_1 &b)), &c |- kb.
      leibniz (symm &kb) in &front.
      let proof s := list.search.suffix &k (&l \into \List[&K \Product &V])
        (&b :: (&r \into \List[&K \Product &V])) &front.
      leibniz &s in |- *.
      simpl.
      leibniz &c in |- *.
      quod idem est.
    + modus aequans (Ordered.Law.comparison.strict.transposition.specification &k (\pi_1 &b)), &c
        |- bk.
      modus aequans (Ordered.reflection (\pi_1 &b) &k), &bk |- bk'.
      let proof front'
        := List.Law.quantification.all.monotonicity
            (\fun (q : &K \Product &V) (h : ((\pi_1 q) \precedes (\pi_1 &b)) = true) .
              Ordered.Law.order.strict.transitivity (\pi_1 q) (\pi_1 &b) &k h &bk')
            &front.
      let proof s := list.search.suffix &k (&l \into \List[&K \Product &V])
        (&b :: (&r \into \List[&K \Product &V])) &front'.
      leibniz &s in |- *.
      simpl.
      leibniz &c in |- *.
      ipso (&IHr &or).
Qed.

End search. (* Map.Ordered.Law.tree.search *)

End tree. (* Map.Ordered.Law.tree *)

(* The check under [Assert] that the keys of a map are ordered. *)
Module assertion. (* Map.Ordered.Law.assertion *)

(* Taking the keys and listing a tree in order can be done in either order. *)
(* Map.Ordered.Law.assertion.keys *)
#[local]
Lemma keys
  : \forall {K : \Universe} {V : \Universe} (t : Tree.Binary (K \Product V)),
      (\pi_1 \map t) \into \List[K]
      = \pi_1 \map (t \into \List[K \Product V]).
Proof.
  intros K V t.
  ipso (Tree.Binary.Law.conversion.mapping \pi_1 &t).
Qed.

(* Map.Ordered.Law.assertion.building *)
Theorem building
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (l : \List[K \Product V]),
      List.Sorted (\fun (a : K \Product V) (b : K \Product V) . (\pi_1 a) \precedes (\pi_1 b)) l
      -> Assert (Tree.Bst.test.ordered (\pi_1 \map (Tree.Canonical.build l))).
Proof.
  intros K E R O V l s.
  let proof mapped := modus aequans (List.Law.sortedness.mapping (\precedes) \pi_1 &l), &s.
  leibniz
    <- (Tree.Canonical.Law.building.flattening &l),
    <- (keys (Tree.Canonical.build &l))
    in &mapped.
  let proof o := modus aequans (Tree.Bst.Law.order.characterization _), &mapped.
  ipso (modus aequans (Tree.Bst.Law.order.reflection _), &o).
Qed.

(* Map.Ordered.Law.assertion.order *)
Theorem order
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (t : Tree.Binary (K \Product V)),
      Assert (Tree.Bst.test.ordered (\pi_1 \map t))
      -> List.Sorted
          (\fun (a : K \Product V) (b : K \Product V) . (\pi_1 a) \precedes (\pi_1 b))
          (t \into \List[K \Product V]).
Proof.
  intros K E R O V t p.
  let proof o := modus aequans (Tree.Bst.Law.order.reflection _), &p.
  let proof s := modus aequans (Tree.Bst.Law.order.characterization _), &o.
  leibniz (keys &t) in &s.
  ipso (modus aequans (List.Law.sortedness.mapping (\precedes) \pi_1 _), &s).
Qed.

(* Map.Ordered.Law.assertion.search *)
Theorem search
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (t : Tree.Binary (K \Product V)),
      Assert (Tree.Bst.test.ordered (\pi_1 \map t))
      -> Tree.Bst.Ordered R (\pi_1 \map t).
Proof.
  intros K E R O V t p.
  ipso (modus aequans (Tree.Bst.Law.order.reflection _), &p).
Qed.

End assertion. (* Map.Ordered.Law.assertion *)

End Law1. (* Map.Ordered.Law *)

(* The map whose pairs are those of [l], given that the keys of [l] increase. *)
(* Map.Ordered.build *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *    Ordered R -> \forall {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop},
 *    Ordered RV -> \forall (l : \List[K \Product V]),
 *    List.Sorted (fun a b . (\pi_1 a) \precedes (\pi_1 b)) l -> Map.Ordered K V]
 *)
Definition build
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (l : \List[K \Product V])
      (s : List.Sorted
            (\fun (a : K \Product V) (b : K \Product V) . (\pi_1 a) \precedes (\pi_1 b)) l) .
  @Map.Ordered.introduction K E R O V EV RV OV
    (Tree.Canonical.introduction
      (Tree.Canonical.build l)
      (Biconditional.Law.backward.elimination
        (Assert.Law.specification _)
        (Tree.Canonical.Law.building.canonicity _ (Law1.list.order.lexicography l s))))
    (Law1.assertion.building l s).

(* The map with no pair. *)
(* Map.Ordered.empty *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *    Ordered R -> \forall {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop},
 *    Ordered RV -> Map.Ordered K V]
 *)
Definition empty
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV} .
  @Map.Ordered.introduction K E R O V EV RV OV
    (Tree.Canonical.introduction Tree.Binary.Leaf \verum) \verum.

(* The empty map. *)
#[global]
Notation "{}" := (@Emptiable.empty (T _ _) _)
  : principia_map_ordered_scope.

#[export]
Instance Map_Ordered_emptiable
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV},
      Emptiable (T K V) :=
  \fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R)
    (V : \Universe) (EV : Comparable V) (RV : V -> V -> \Prop) (OV : Ordered RV) .
    ({| Emptiable.empty := @Map.Ordered.empty K E R O V EV RV OV |}).

(* The value at [k], or [None] when [m] does not hold [k]. *)
(* Map.Ordered.find *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *    Ordered R -> \forall {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop},
 *    Ordered RV -> K -> Map.Ordered K V -> Option V]
 *)
Definition find
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (k : K) (m : T K V) .
  match m with
  | Map.Ordered.introduction t _ =>
      Map.Ordered.tree.find k (t \into Tree.Binary (K \Product V))
  end.

(* [m] with the pair [p], which replaces any value at the key of [p]. *)
(* Map.Ordered.insert *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *    Ordered R -> \forall {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop},
 *    Ordered RV -> K \Product V -> Map.Ordered K V -> Map.Ordered K V]
 *)
Definition insert
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (p : K \Product V) (m : T K V) .
  match m with
  | Map.Ordered.introduction t q =>
      build
        (Map.Ordered.list.insert p (t \into \List[K \Product V]))
        (Law1.list.insertion.order p _ (Law1.assertion.order _ q))
  end.

(* [m] without the pair at [k]. *)
(* Map.Ordered.remove *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *    Ordered R -> \forall {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop},
 *    Ordered RV -> K -> Map.Ordered K V -> Map.Ordered K V]
 *)
Definition remove
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (k : K) (m : T K V) .
  match m with
  | Map.Ordered.introduction t q =>
      build
        (Map.Ordered.list.remove k (t \into \List[K \Product V]))
        (Law1.list.removal.order k _ (Law1.assertion.order _ q))
  end.

(* [m] with the pair [p] when [m] does not hold its key, and [m] as it is otherwise. *)
(* Map.Ordered.extend *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *    Ordered R -> \forall {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop},
 *    Ordered RV -> K \Product V -> Map.Ordered K V -> Map.Ordered K V]
 *)
Definition extend
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (p : K \Product V) (m : T K V) .
  match find (\pi_1 p) m with
  | None   => insert p m
  | Some _ => m
  end.

(* The canonical tree of the pairs of [m]. *)
#[export]
Instance Map_Ordered_into_tree_canonical
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV},
      T K V \Into Tree.Canonical (K \Product V) :=
  \fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R)
    (V : \Universe) (EV : Comparable V) (RV : V -> V -> \Prop) (OV : Ordered RV) .
    ({| Into.into :=
        \fun (m : T K V) .
          match m with
          | Map.Ordered.introduction t _ => t
          end |}).

(* The pairs in the order of their keys. *)
#[export]
Instance Map_Ordered_into_list
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV},
      T K V \Into \List[K \Product V] :=
  \fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R)
    (V : \Universe) (EV : Comparable V) (RV : V -> V -> \Prop) (OV : Ordered RV) .
    ({| Into.into :=
        \fun (m : T K V) .
          m \into Tree.Canonical (K \Product V) \into \List[K \Product V] |}).

(* The map of the pairs of [l]; of two pairs with one key, the later one stands. *)
#[export]
Instance List_into_map_ordered
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV},
      \List[K \Product V] \Into T K V :=
  \fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R)
    (V : \Universe) (EV : Comparable V) (RV : V -> V -> \Prop) (OV : Ordered RV) .
    ({| Into.into :=
        \fun (l : \List[K \Product V]) .
          build
            (Map.Ordered.list.flush
              (List.fold.left
                (\fun (s : \List[Option (\List[K \Product V])]) (p : K \Product V) .
                  Map.Ordered.list.push (p :: []) s)
                [] l))
            (Law1.list.stacking.flattening _ (Law1.list.stacking.iteration l [] \verum)) |}).

(* A key and its value, written as a pair of the map. *)
#[global]
Notation "k \mapsto v" := (k \product v)
  : principia_map_ordered_scope.
#[global]
Notation "( \mapsto )" := (\product) (only parsing)
  : principia_map_ordered_scope.

(* The map of the pairs written; of two pairs at one key the later stands. *)
#[global]
Notation "{ x , .. , y }" :=
  ((List.Cons x .. (List.Cons y List.Nil) ..) \into T _ _)
  : principia_map_ordered_scope.

(* The keys of both maps; at a key of both, [f] merges the value in [m1] with the value in
 * [m2], and a key of one map keeps its value.
 *)
(* Map.Ordered.union *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *    Ordered R -> \forall {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop},
 *    Ordered RV -> (V -> V -> V) -> Map.Ordered K V -> Map.Ordered K V -> Map.Ordered K V]
 *)
Definition union
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (f : V -> V -> V) (m1 : T K V) (m2 : T K V) .
  match m1, m2 with
  | Map.Ordered.introduction t1 q1, Map.Ordered.introduction t2 q2 =>
      build
        (Map.Ordered.list.merge f
          (t1 \into \List[K \Product V]) (t2 \into \List[K \Product V]))
        (Law1.list.merging.order f _ _ (Law1.assertion.order _ q1) (Law1.assertion.order _ q2))
  end.

(* The keys held by both maps, at each the merge by [f] of the value in [m1] with the value
 * in [m2].
 *)
(* Map.Ordered.intersection *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *    Ordered R -> \forall {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop},
 *    Ordered RV -> (V -> V -> V) -> Map.Ordered K V -> Map.Ordered K V -> Map.Ordered K V]
 *)
Definition intersection
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (f : V -> V -> V) (m1 : T K V) (m2 : T K V) .
  match m1 with
  | Map.Ordered.introduction t1 q1 =>
      build
        (Map.Ordered.list.intersect f
          (t1 \into \List[K \Product V]) (m2 \into \List[K \Product V]))
        (Law1.list.intersecting.order f _ _ (Law1.assertion.order _ q1))
  end.

(* The pairs whose key and value pass [p]. *)
(* Map.Ordered.filter *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *    Ordered R -> \forall {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop},
 *    Ordered RV -> (K -> V -> \Bool) -> Map.Ordered K V -> Map.Ordered K V]
 *)
Definition filter
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (p : K -> V -> \Bool) (m : T K V) .
  match m with
  | Map.Ordered.introduction t q =>
      build
        (List.filter (\fun (x : K \Product V) . p (\pi_1 x) (\pi_2 x))
          (t \into \List[K \Product V]))
        (List.Law.sortedness.filtering _ _ _ (Law1.assertion.order _ q))
  end.

(* The pairs whose key lies in the interval [i]. *)
(* Map.Ordered.restrict *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *    Ordered R -> \forall {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop},
 *    Ordered RV -> Interval K -> Map.Ordered K V -> Map.Ordered K V]
 *)
Definition restrict
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (i : Interval K) (m : T K V) .
  filter (\fun (k : K) (_ : V) . Interval.test.member k i) m.

(* [f] applied to every value, the keys left as they are. *)
(* Map.Ordered.map *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *    Ordered R -> \forall {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop},
 *    Ordered RV -> \forall {W : \Universe} {EW : Comparable W} {RW : W -> W -> \Prop},
 *    Ordered RW -> (V -> W) -> Map.Ordered K V -> Map.Ordered K W]
 *)
Definition map
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      {W : \Universe} {EW : Comparable W} {RW : W -> W -> \Prop} {OW : Ordered RW}
      (f : V -> W) (m : T K V) .
  match m with
  | Map.Ordered.introduction t q =>
      build
        ((\fun (x : K \Product V) . ((\pi_1 x) \product (f (\pi_2 x))))
          \map (t \into \List[K \Product V]))
        (Law1.list.mapping.order f _ (Law1.assertion.order _ q))
  end.

Module keys. (* Map.Ordered.keys *)

(* The keys in increasing order, as a list. *)
(* Map.Ordered.keys.list *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *    Ordered R -> \forall {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop},
 *    Ordered RV -> Map.Ordered K V -> \List[K]]
 *)
Definition list
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (m : T K V) .
  \pi_1 \map (m \into \List[K \Product V]).

(* The keys of [m], as a set. *)
(* Map.Ordered.keys.menge *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *    Ordered R -> \forall {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop},
 *    Ordered RV -> Map.Ordered K V -> Menge.Ordered K]
 *)
Definition menge
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (m : T K V) .
  (list m) \into Menge.Ordered K.

End keys. (* Map.Ordered.keys *)

(* The values in the order of their keys. *)
(* Map.Ordered.values *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *    Ordered R -> \forall {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop},
 *    Ordered RV -> Map.Ordered K V -> \List[V]]
 *)
Definition values
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (m : T K V) .
  \pi_2 \map (m \into \List[K \Product V]).

(* [f] applied to each key and its value in increasing order of the keys, the accumulator
 * first.
 *)
(* Map.Ordered.fold *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *    Ordered R -> \forall {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop},
 *    Ordered RV -> \forall {B : \Universe}, (B -> K -> V -> B) -> B -> Map.Ordered K V -> B]
 *)
Definition fold
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      {B : \Universe} (f : B -> K -> V -> B) (z : B) (m : T K V) .
  List.fold.left
    (\fun (acc : B) (p : K \Product V) . f acc (\pi_1 p) (\pi_2 p))
    z (m \into \List[K \Product V]).

(* The number of keys. *)
(* Map.Ordered.size *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *    Ordered R -> \forall {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop},
 *    Ordered RV -> Map.Ordered K V -> \Nat0.Fast]
 *)
Definition size
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (m : T K V) .
  \cardinality (m \into Tree.Canonical (K \Product V)).

#[export]
Instance Map_Ordered_sized
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV},
      Sized (T K V) :=
  \fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R)
    (V : \Universe) (EV : Comparable V) (RV : V -> V -> \Prop) (OV : Ordered RV) .
    ({| Sized.cardinality := @size K E R O V EV RV OV |}).

(* The pair of the least key. *)
(* Map.Ordered.minimum *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *    Ordered R -> \forall {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop},
 *    Ordered RV -> Map.Ordered K V -> Option (K \Product V)]
 *)
Definition minimum
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (m : T K V) .
  Tree.Bst.minimum (m \into Tree.Canonical (K \Product V) \into Tree.Binary (K \Product V)).

(* The pair of the greatest key. *)
(* Map.Ordered.maximum *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *    Ordered R -> \forall {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop},
 *    Ordered RV -> Map.Ordered K V -> Option (K \Product V)]
 *)
Definition maximum
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (m : T K V) .
  Tree.Bst.maximum (m \into Tree.Canonical (K \Product V) \into Tree.Binary (K \Product V)).

(* The pair whose key is the greatest at or below [k]. *)
(* Map.Ordered.floor *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *    Ordered R -> \forall {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop},
 *    Ordered RV -> K -> Map.Ordered K V -> Option (K \Product V)]
 *)
Definition floor
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (k : K) (m : T K V) .
  Map.Ordered.tree.floor k
    (m \into Tree.Canonical (K \Product V) \into Tree.Binary (K \Product V)).

(* The pair whose key is the least at or above [k]. *)
(* Map.Ordered.ceiling *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *    Ordered R -> \forall {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop},
 *    Ordered RV -> K -> Map.Ordered K V -> Option (K \Product V)]
 *)
Definition ceiling
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (k : K) (m : T K V) .
  Map.Ordered.tree.ceiling k
    (m \into Tree.Canonical (K \Product V) \into Tree.Binary (K \Product V)).

Module test. (* Map.Ordered.test *)

(* Whether [m] holds [k]. *)
(* Map.Ordered.test.member *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *    Ordered R -> \forall {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop},
 *    Ordered RV -> K -> Map.Ordered K V -> \Bool]
 *)
Definition member
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (k : K) (m : T K V) .
  match find k m with
  | None   => false
  | Some _ => true
  end.

(* Whether every pair of [m1] is a pair of [m2]. *)
(* Map.Ordered.test.included *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *    Ordered R -> \forall {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop},
 *    Ordered RV -> Map.Ordered K V -> Map.Ordered K V -> \Bool]
 *)
Definition included
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (m1 : T K V) (m2 : T K V) .
  List.test.all
    (\fun (p : K \Product V) .
      match find (\pi_1 p) m2 with
      | None   => false
      | Some w => (\pi_2 p) == w
      end)
    (m1 \into \List[K \Product V]).

End test. (* Map.Ordered.test *)

(* [k] is a key of [m], which [test.member] decides. *)
#[export]
Instance Map_Ordered_container
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV},
      Container (T K V) K :=
  \fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R)
      (V : \Universe) (EV : Comparable V) (RV : V -> V -> \Prop) (OV : Ordered RV) .
    ({| Container.Contains :=
          \fun (k : K) (m : T K V) .
            test.member k m = true |}).

(* Every pair of [m1] is a pair of [m2]: [m1] is a submap of [m2]. *)
#[export]
Instance Map_Ordered_inclusion
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV},
      Inclusion (T K V) :=
  \fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R)
      (V : \Universe) (EV : Comparable V) (RV : V -> V -> \Prop) (OV : Ordered RV) .
    ({| Inclusion.IncludedIn :=
          \fun (m1 : T K V) (m2 : T K V) .
            \forall (k : K) (v : V), find k m1 = Some v -> find k m2 = Some v |}).

(* Whether [m1] and [m2] hold the same pairs. *)
(* Map.Ordered.equal_to *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *    Ordered R -> \forall {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop},
 *    Ordered RV -> Map.Ordered K V -> Map.Ordered K V -> \Bool]
 *)
Definition equal_to
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (m1 : T K V) (m2 : T K V) .
  (m1 \into Tree.Canonical (K \Product V)) == (m2 \into Tree.Canonical (K \Product V)).

(* [m1] comes before [m2] when its pairs, in order, come before those of [m2]
 * lexicographically.
 *)
(* Map.Ordered.Precedes *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *    Ordered R -> \forall {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop},
 *    Ordered RV -> Map.Ordered K V -> Map.Ordered K V -> \Prop]
 *)
Definition Precedes
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (m1 : T K V) (m2 : T K V) .
  List.Precedes (Product.Precedes R RV)
    (m1 \into \List[K \Product V]) (m2 \into \List[K \Product V]).

(* Map.Ordered.precedes *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *    Ordered R -> \forall {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop},
 *    Ordered RV -> Map.Ordered K V -> Map.Ordered K V -> \Bool]
 *)
Definition precedes
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (m1 : T K V) (m2 : T K V) .
  (m1 \into \List[K \Product V]) \precedes (m2 \into \List[K \Product V]).

Module hash. (* Map.Ordered.hash *)

(* A map is hashed as the canonical tree of its pairs. *)
(* Map.Ordered.hash.absorb *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *    Ordered R -> \forall {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop},
 *    Ordered RV -> \forall {S : \Universe} {Code : \Universe},
 *    Hasher S Code -> Hash K -> Hash V -> Map.Ordered K V -> S -> S]
 *)
Definition absorb
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      {S : \Universe} {Code : \Universe} {H : Hasher S Code} {XK : Hash K} {XV : Hash V}
        (m : T K V) .
  Hash.absorb (H := H) (m \into Tree.Canonical (K \Product V)).

End hash. (* Map.Ordered.hash *)

(* A map is iterated as its pairs in increasing order of their keys. *)
#[export]
Instance Map_Ordered_iterable
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV},
      Iterable (T K V) (K \Product V) :=
  \fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R)
    (V : \Universe) (EV : Comparable V) (RV : V -> V -> \Prop) (OV : Ordered RV) .
    ({| Iterable.State := \List[K \Product V]
      ; Iterable.seed := \fun (m : T K V) . m \into \List[K \Product V]
      ; Iterable.iterator :=
          {| Iterator.next := \fun (l : \List[K \Product V]) . List.pop l
           ; Iterator.wf := List.wf |} |}).

Module Law2. (* Map.Ordered.Law *)

(* In pairs whose keys increase, [find] finds [v] at [k] exactly when the pair of [k] and [v]
 * is one of them.
 *)
(* Map.Ordered.Law.found *)
#[local]
Lemma found
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (k : K) (v : V) (l : \List[K \Product V]),
      List.Sorted (\fun (a : K \Product V) (b : K \Product V) . (\pi_1 a) \precedes (\pi_1 b)) l
      -> (Map.Ordered.list.find k l = Some v \Biconditional (k \product v) \in l).
Proof.
  intros K E R O V k v l.
  match &l with | | q l' by IH end by List.induction.
  - intro s.
    simpl.
    divide et impera; intro h; ex &h quodlibet.
  - intro s.
    let proof s0 := simpl &s.
    match &s0 with | ql sl end.
    let proof rest := &IH &sl.
    match &q with | introduction a x end.
    simpl.
    match (&k <=> &a) with | Less | Equal | Greater end |- c.
    + modus aequans (Ordered.Law.comparison.strict.specification &k &a), &c |- ka.
      divide et impera.
      * intro h.
        ex &h quodlibet.
      * intro d.
        leibniz (List.Law.membership.case.recurrence (&k \product &v) (&a \product &x) &l') in &d.
        match &d with | e | inside end.
        -- let proof ea : &k = &a := congru \pi_1, &e.
           leibniz &ea in &ka.
           ex (Ordered.irreflexivity &a &ka) quodlibet.
        -- let proof ak := List.Law.quantification.all.forward.specification &ql _ &inside.
           simpl &ak.
           modus aequans (Ordered.reflection &a &k), &ak |- ak'.
           ex (Order.Partial.Strict.Law.asymmetry &k &a &ka &ak') quodlibet.
    + modus aequans (Ordered.Law.comparison.equality.specification &k &a), &c |- ka.
      divide et impera.
      * intro h.
        let proof xv := Option.Law.some.injectivity &h.
        leibniz
          -> &ka,
          -> &xv
          in |- *.
        disj (Identity.reflexivity _), _.
      * intro d.
        leibniz (List.Law.membership.case.recurrence (&k \product &v) (&a \product &x) &l') in &d.
        match &d with | e | inside end.
        -- let proof ev : &v = &x := congru \pi_2, &e.
           leibniz &ev in |- *.
           quod idem est.
        -- let proof ak := List.Law.quantification.all.forward.specification &ql _ &inside.
           simpl &ak.
           leibniz &ka in &ak.
           leibniz (Ordered.Law.order.strict.irreflexivity &a) in &ak.
           ex &ak quodlibet.
    + modus aequans (Ordered.Law.comparison.strict.transposition.specification &k &a), &c |- ak.
      divide et impera.
      * intro h.
        ipso (_ \disj (modus aequans &rest, &h)).
      * intro d.
        leibniz (List.Law.membership.case.recurrence (&k \product &v) (&a \product &x) &l') in &d.
        match &d with | e | inside end.
        -- let proof ea : &k = &a := congru \pi_1, &e.
           leibniz &ea in &ak.
           ex (Ordered.irreflexivity &a &ak) quodlibet.
        -- ipso (modus aequans &rest, &inside).
Qed.

(* In pairs whose keys increase, a filter by [p] keeps the value at [k] exactly when [p]
 * holds of [k] and that value.
 *)
(* Map.Ordered.Law.filtered *)
#[local]
Lemma filtered
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (p : K -> V -> \Bool) (k : K) (l : \List[K \Product V]),
      List.Sorted (\fun (a : K \Product V) (b : K \Product V) . (\pi_1 a) \precedes (\pi_1 b)) l
      -> Map.Ordered.list.find k (List.filter (\fun (x : K \Product V) . p (\pi_1 x) (\pi_2 x)) l)
         = (Map.Ordered.list.find k l)
             \bind (\fun (v : V) . match p k v with | true => Some v | false => None end).
Proof.
  intros K E R O V p k l.
  match &l with | | q l' by IH end by List.induction.
  - intro s.
    quod idem est.
  - intro s.
    let proof s0 := simpl &s.
    match &s0 with | ql sl end.
    let proof rest := &IH &sl.
    (* A filter of the tail finds nothing at or below the key of [q]. *)
    lemma below
      : (&k <=> (\pi_1 &q)) = Comparison.Less \Disjunction (&k <=> (\pi_1 &q)) = Comparison.Equal
        -> Map.Ordered.list.find &k
             (List.filter (\fun (x : &K \Product &V) . &p (\pi_1 x) (\pi_2 x)) &l')
           = None.
    {
      intro d.
      lemma kept
        : \forall (x : &K \Product &V),
            (x \in List.filter (\fun (y : &K \Product &V) . &p (\pi_1 y) (\pi_2 y)) &l')
            -> ((\pi_1 &q) \precedes (\pi_1 x)) = true.
      {
        intros x m.
        modus aequans (List.Law.filtering.specification _ _ _), &m |- parts.
        match &parts with | xl _ end.
        ipso (List.Law.quantification.all.forward.specification &ql _ &xl).
      }
      let proof a := List.Law.quantification.all.backward.specification &kept.
      match &d with | c | c end.
      - modus aequans (Ordered.Law.comparison.strict.specification &k (\pi_1 &q)), &c |- kq.
        modus aequans (Ordered.reflection &k (\pi_1 &q)), &kq |- kq'.
        let proof a'
          := List.Law.quantification.all.monotonicity
              (\fun (x : &K \Product &V) (h : ((\pi_1 &q) \precedes (\pi_1 x)) = true) .
                Ordered.Law.order.strict.transitivity &k (\pi_1 &q) (\pi_1 x) &kq' h)
              &a.
        ipso (Law1.list.search.lower &k _ &a').
      - modus aequans (Ordered.Law.comparison.equality.specification &k (\pi_1 &q)), &c |- kq.
        leibniz (symm &kq) in &a.
        ipso (Law1.list.search.lower &k _ &a).
    }
    leibniz
      (List.Law.filtering.case.recurrence (\fun (x : &K \Product &V) . &p (\pi_1 x) (\pi_2 x)) &q &l')
      in |- *.
    simpl.
    match (&p (\pi_1 &q) (\pi_2 &q)) with | | end |- t.
    + simpl.
      match (&k <=> (\pi_1 &q)) with | Less | Equal | Greater end |- c.
      * quod idem est.
      * modus aequans (Ordered.Law.comparison.equality.specification &k (\pi_1 &q)), &c |- kq.
        leibniz &kq in |- *.
        leibniz
          (Option.Law.binding.some (\pi_2 &q)
            (\fun (v : &V) . match &p (\pi_1 &q) v with | true => Some v | false => None end))
          in |- *.
        apply \beta-reduction to |- *.
        leibniz &t in |- *.
        quod idem est.
      * ipso &rest.
    + match (&k <=> (\pi_1 &q)) with | Less | Equal | Greater end |- c.
      * ipso (&below ((Identity.reflexivity _) \disj _)).
      * modus aequans (Ordered.Law.comparison.equality.specification &k (\pi_1 &q)), &c |- kq.
        leibniz (&below (_ \disj (Identity.reflexivity _))) in |- *.
        leibniz &kq in |- *.
        leibniz
          (Option.Law.binding.some (\pi_2 &q)
            (\fun (v : &V) . match &p (\pi_1 &q) v with | true => Some v | false => None end))
          in |- *.
        apply \beta-reduction to |- *.
        leibniz &t in |- *.
        quod idem est.
      * ipso &rest.
Qed.

(* The laws of the conversions, joined below with those of the conversion from a list. *)
Module conversion1. (* Map.Ordered.Law.conversion *)

Module into. (* Map.Ordered.Law.conversion.into *)

Module list. (* Map.Ordered.Law.conversion.into.list *)

(* Map.Ordered.Law.conversion.into.list.factorization *)
Theorem factorization
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (m : T K V),
      m \into \List[K \Product V]
      = m \into Tree.Canonical (K \Product V) \into \List[K \Product V].
Proof.
  intros K E R O V EV RV OV m.
  quod idem est.
Qed.

End list. (* Map.Ordered.Law.conversion.into.list *)

End into. (* Map.Ordered.Law.conversion.into *)

(* Map.Ordered.Law.conversion.order *)
Theorem order
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (m : T K V),
      List.Sorted
        (\fun (a : K \Product V) (b : K \Product V) . (\pi_1 a) \precedes (\pi_1 b))
        (m \into \List[K \Product V]).
Proof.
  intros K E R O V EV RV OV m.
  match &m with | introduction t q end.
  ipso (Law1.assertion.order _ &q).
Qed.

(* The pairs of the map built from [l] are those of [l], in order. *)
(* Map.Ordered.Law.conversion.building *)
Theorem building
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (l : \List[K \Product V])
      (s : List.Sorted
            (\fun (a : K \Product V) (b : K \Product V) . (\pi_1 a) \precedes (\pi_1 b)) l),
      (build l s) \into \List[K \Product V] = l.
Proof.
  intros K E R O V EV RV OV l s.
  ipso (Tree.Canonical.Law.building.flattening &l).
Qed.

(* The value at [k] in [m] is the value at [k] among the pairs of [m]. *)
(* Map.Ordered.Law.conversion.search *)
Theorem search
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (k : K) (m : T K V),
      find k m = Map.Ordered.list.find k (m \into \List[K \Product V]).
Proof.
  intros K E R O V EV RV OV k m.
  match &m with | introduction t q end.
  ipso (Law1.tree.search.conversion &k _ (Law1.assertion.search _ &q)).
Qed.

(* Map.Ordered.Law.conversion.retrieval *)
Theorem retrieval
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (k : K) (v : V) (m : T K V),
      find k m = Some v \Biconditional ((k \product v) \in (m \into \List[K \Product V])).
Proof.
  intros K E R O V EV RV OV k v m.
  leibniz (search &k &m) in |- *.
  ipso (found &k &v _ (order &m)).
Qed.

(* Two maps with the same pairs in order are equal. *)
(* Map.Ordered.Law.conversion.injectivity *)
Theorem injectivity
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (m1 : T K V) (m2 : T K V),
      m1 \into \List[K \Product V] = m2 \into \List[K \Product V] -> m1 = m2.
Proof.
  intros K E R O V EV RV OV m1 m2.
  match &m1 with | introduction t1 q1 end.
  match &m2 with | introduction t2 q2 end.
  intro e.
  let proof tt
    : &t1 = &t2
    := Tree.Canonical.Law.extensionality &t1 &t2 &e.
  extros &q2 &e.
  match &tt with end.
  intros q2 e.
  ipso (congru (Map.Ordered.introduction &t1), (Assert.Law.uniqueness _ &q1 &q2)).
Qed.

(* Map.Ordered.Law.conversion.size *)
Theorem size
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (m : T K V),
      \cardinality (m \into \List[K \Product V]) = \cardinality m.
Proof.
  intros K E R O V EV RV OV m.
  leibniz (conversion1.into.list.factorization &m) in |- *.
  ipso (Tree.Binary.Law.conversion.size
    (&m \into Tree.Canonical (&K \Product &V) \into Tree.Binary (&K \Product &V))).
Qed.

End conversion1. (* Map.Ordered.Law.conversion *)

(* Two maps with the same value, or none, at every key are equal. *)
(* Map.Ordered.Law.extensionality *)
Theorem extensionality
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (m1 : T K V) (m2 : T K V),
      (\forall (k : K), find k m1 = find k m2) -> m1 = m2.
Proof.
  intros K E R O V EV RV OV m1 m2 h.
  lemma same
    : \forall (k : &K),
        Map.Ordered.list.find k (&m1 \into \List[&K \Product &V])
        = Map.Ordered.list.find k (&m2 \into \List[&K \Product &V]).
  {
    intro k.
    ipso (trans (symm (conversion1.search &k &m1)), (trans (&h &k), (conversion1.search &k &m2))).
  }
  let proof l
    := Law1.list.extensionality _ _ (conversion1.order &m1) (conversion1.order &m2) &same.
  ipso (conversion1.injectivity &m1 &m2 &l).
Qed.

Module empty1. (* Map.Ordered.Law.empty *)

(* Map.Ordered.Law.empty.search *)
Theorem search
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV} (k : K),
      find k (\empty : T K V) = None.
Proof.
  intros K E R O V EV RV OV k.
  quod idem est.
Qed.

End empty1. (* Map.Ordered.Law.empty *)

Module membership. (* Map.Ordered.Law.membership *)

(* Map.Ordered.Law.membership.specification *)
Theorem specification
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (k : K) (m : T K V),
      k \in m \Biconditional (\forsome (v : V), find k m = Some v).
Proof.
  intros K E R O V EV RV OV k m.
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

(* Map.Ordered.Law.membership.absence *)
Theorem absence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (k : K) (m : T K V),
      k \notin m \Biconditional find k m = None.
Proof.
  intros K E R O V EV RV OV k m.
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

(* Map.Ordered.Law.membership.reflection *)
Theorem reflection
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (k : K) (m : T K V),
      test.member k m = true \Biconditional k \in m.
Proof.
  intros K E R O V EV RV OV k m.
  ipso (Biconditional.Law.reflexivity _).
Qed.

End membership. (* Map.Ordered.Law.membership *)

(* A map has as many pairs as its size. *)
(* Map.Ordered.Law.counted *)
#[local]
Lemma counted
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (m : T K V),
      \cardinality (m \into \List[K \Product V]) = \cardinality m.
Proof.
  intros K E R O V EV RV OV m.
  leibniz (conversion1.into.list.factorization &m) in |- *.
  ipso (Tree.Binary.Law.conversion.size
    (&m \into Tree.Canonical (&K \Product &V) \into Tree.Binary (&K \Product &V))).
Qed.

(* Map.Ordered.Law.lengthened *)
#[local]
Lemma lengthened
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (k : K) (v : V) (l : \List[K \Product V]),
      Map.Ordered.list.find k l = None
      -> \cardinality (Map.Ordered.list.insert (k \product v) l) = (\increment (\cardinality l)).
Proof.
  intros K E R O V k v l.
  match &l with | | q l' by IH end by List.induction.
  - intro h.
    quod idem est.
  - leibniz (Law1.list.insertion.case.recurrence (&k \product &v) &q &l') in |- *.
    simpl.
    match (&k <=> (\pi_1 &q)) with | Less | Equal | Greater end |- c.
    + intro h.
      ipso (List.Law.length.case.recurrence (&k \product &v) (&q :: &l')).
    + intro h.
      ex &h quodlibet.
    + intro h.
      leibniz
        -> (List.Law.length.case.recurrence &q (Map.Ordered.list.insert (&k \product &v) &l')),
        -> (&IH &h),
        -> (List.Law.length.case.recurrence &q &l')
        in |- *.
      quod idem est.
Qed.

(* Map.Ordered.Law.kept *)
#[local]
Lemma kept
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (k : K) (v : V) (w : V) (l : \List[K \Product V]),
      Map.Ordered.list.find k l = Some w
      -> \cardinality (Map.Ordered.list.insert (k \product v) l) = \cardinality l.
Proof.
  intros K E R O V k v w l.
  match &l with | | q l' by IH end by List.induction.
  - intro h.
    ex &h quodlibet.
  - leibniz (Law1.list.insertion.case.recurrence (&k \product &v) &q &l') in |- *.
    simpl.
    match (&k <=> (\pi_1 &q)) with | Less | Equal | Greater end |- c.
    + intro h.
      ex &h quodlibet.
    + intro h.
      quod idem est.
    + intro h.
      leibniz
        -> (List.Law.length.case.recurrence &q (Map.Ordered.list.insert (&k \product &v) &l')),
        -> (&IH &h),
        -> (List.Law.length.case.recurrence &q &l')
        in |- *.
      quod idem est.
Qed.

(* Map.Ordered.Law.shortened *)
#[local]
Lemma shortened
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (k : K) (w : V) (l : \List[K \Product V]),
      Map.Ordered.list.find k l = Some w
      -> (\increment (\cardinality (Map.Ordered.list.remove k l))) = \cardinality l.
Proof.
  intros K E R O V k w l.
  match &l with | | q l' by IH end by List.induction.
  - intro h.
    ex &h quodlibet.
  - leibniz (Law1.list.removal.case.recurrence &k &q &l') in |- *.
    simpl.
    match (&k <=> (\pi_1 &q)) with | Less | Equal | Greater end |- c.
    + intro h.
      ex &h quodlibet.
    + intro h.
      ipso (List.Law.length.case.recurrence &q &l').
    + intro h.
      leibniz
        -> (List.Law.length.case.recurrence &q (Map.Ordered.list.remove &k &l')),
        -> (&IH &h),
        -> (List.Law.length.case.recurrence &q &l')
        in |- *.
      quod idem est.
Qed.

(* Map.Ordered.Law.unshortened *)
#[local]
Lemma unshortened
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (k : K) (l : \List[K \Product V]),
      Map.Ordered.list.find k l = None
      -> \cardinality (Map.Ordered.list.remove k l) = \cardinality l.
Proof.
  intros K E R O V k l.
  match &l with | | q l' by IH end by List.induction.
  - intro h.
    quod idem est.
  - leibniz (Law1.list.removal.case.recurrence &k &q &l') in |- *.
    simpl.
    match (&k <=> (\pi_1 &q)) with | Less | Equal | Greater end |- c.
    + intro h.
      quod idem est.
    + intro h.
      ex &h quodlibet.
    + intro h.
      leibniz
        -> (List.Law.length.case.recurrence &q (Map.Ordered.list.remove &k &l')),
        -> (&IH &h),
        -> (List.Law.length.case.recurrence &q &l')
        in |- *.
      quod idem est.
Qed.

Module insertion. (* Map.Ordered.Law.insertion *)

(* Map.Ordered.Law.insertion.conversion *)
Theorem conversion
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (p : K \Product V) (m : T K V),
      (insert p m) \into \List[K \Product V]
      = Map.Ordered.list.insert p (m \into \List[K \Product V]).
Proof.
  intros K E R O V EV RV OV p m.
  match &m with | introduction t q end.
  ipso (Tree.Canonical.Law.building.flattening _).
Qed.

(* Map.Ordered.Law.insertion.retrieval *)
Theorem retrieval
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (k : K) (v : V) (m : T K V),
      find k (insert (k \product v) m) = Some v.
Proof.
  intros K E R O V EV RV OV k v m.
  leibniz (Law2.conversion1.search &k (insert (&k \product &v) &m)) in |- *.
  leibniz (conversion (&k \product &v) &m) in |- *.
  ipso (Law1.list.insertion.retrieval &k &v _).
Qed.

(* Map.Ordered.Law.insertion.independence *)
Theorem independence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (j : K) (k : K) (v : V) (m : T K V),
      \neg (j = k) -> find j (insert (k \product v) m) = find j m.
Proof.
  intros K E R O V EV RV OV j k v m jk.
  euclid find &j (insert (&k \product &v) &m)
    = Map.Ordered.list.find &j ((insert (&k \product &v) &m) \into \List[&K \Product &V])
      per Law2.conversion1.search &j (insert (&k \product &v) &m)
    = Map.Ordered.list.find &j
        (Map.Ordered.list.insert (&k \product &v) (&m \into \List[&K \Product &V]))
      per conversion (&k \product &v) &m
    = Map.Ordered.list.find &j (&m \into \List[&K \Product &V])
      per Law1.list.insertion.independence &j &k &v (&m \into \List[&K \Product &V]) &jk
    = find &j &m
      per Law2.conversion1.search &j &m.
Qed.

(* Map.Ordered.Law.insertion.membership *)
Theorem membership
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (j : K) (k : K) (v : V) (m : T K V),
      j \in insert (k \product v) m \Biconditional j = k \Disjunction j \in m.
Proof.
  intros K E R O V EV RV OV j k v m.
  lemma decided
    : test.member &j (insert (&k \product &v) &m) = true
      \Biconditional &j = &k \Disjunction test.member &j &m = true.
  {
    unfold test.member in |- *.
    match (&j == &k) with | | end |- c.
    - modus aequans (Comparable.Law.equality.reflection &j &k), &c |- jk.
      leibniz &jk in |- *.
      leibniz (retrieval &k &v &m) in |- *.
      divide et impera.
      + intro t.
        disj (Identity.reflexivity _), _.
      + intro d.
        quod idem est.
    - modus aequans (Setoid.Decidable.Law.equality.refutation &j &k), &c |- jk.
      leibniz (independence &j &k &v &m &jk) in |- *.
      divide et impera.
      + intro t.
        disj _, &t.
      + intro d.
        match &d with | e | t end.
        * ex (&jk &e) quodlibet.
        * ipso &t.
  }
  ipso &decided.
Qed.

(* Inserting at two keys in either order gives one map. *)
(* Map.Ordered.Law.insertion.commutation *)
Theorem commutation
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (j : K) (k : K) (v : V) (w : V) (m : T K V),
      \neg (j = k)
      -> insert (j \product v) (insert (k \product w) m)
         = insert (k \product w) (insert (j \product v) m).
Proof.
  intros K E R O V EV RV OV j k v w m jk.
  lemma kj : \neg (&k = &j).
  {
    intro e.
    ipso (&jk (symm &e)).
  }
  lemma same
    : \forall (i : &K),
        find i (insert (&j \product &v) (insert (&k \product &w) &m))
        = find i (insert (&k \product &w) (insert (&j \product &v) &m)).
  {
    intro i.
    match (&i == &j) with | | end |- c.
    - modus aequans (Comparable.Law.equality.reflection &i &j), &c |- ij.
      leibniz &ij in |- *.
      leibniz (retrieval &j &v (insert (&k \product &w) &m)) in |- *.
      leibniz (independence &j &k &w (insert (&j \product &v) &m) &jk) in |- *.
      ipso (symm (retrieval &j &v &m)).
    - modus aequans (Setoid.Decidable.Law.equality.refutation &i &j), &c |- ij.
      leibniz (independence &i &j &v (insert (&k \product &w) &m) &ij) in |- *.
      match (&i == &k) with | | end |- d.
      + modus aequans (Comparable.Law.equality.reflection &i &k), &d |- ik.
        leibniz &ik in |- *.
        leibniz (retrieval &k &w &m) in |- *.
        ipso (symm (retrieval &k &w (insert (&j \product &v) &m))).
      + modus aequans (Setoid.Decidable.Law.equality.refutation &i &k), &d |- ik.
        leibniz (independence &i &k &w &m &ik) in |- *.
        leibniz (independence &i &k &w (insert (&j \product &v) &m) &ik) in |- *.
        ipso (symm (independence &i &j &v &m &ij)).
  }
  ipso (extensionality _ _ &same).
Qed.

Module size. (* Map.Ordered.Law.insertion.size *)

(* Map.Ordered.Law.insertion.size.growth *)
Theorem growth
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (k : K) (v : V) (m : T K V),
      k \notin m -> \cardinality (insert (k \product v) m) = (\increment (\cardinality m)).
Proof.
  intros K E R O V EV RV OV k v m t.
  modus aequans (membership.absence &k &m), &t |- f.
  leibniz
    <- (counted (insert (&k \product &v) &m)),
    <- (counted &m)
    in |- *.
  leibniz (conversion (&k \product &v) &m) in |- *.
  leibniz (Law2.conversion1.search &k &m) in &f.
  ipso (lengthened &k &v _ &f).
Qed.

(* Map.Ordered.Law.insertion.size.invariance *)
Theorem invariance
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (k : K) (v : V) (m : T K V),
      k \in m -> \cardinality (insert (k \product v) m) = \cardinality m.
Proof.
  intros K E R O V EV RV OV k v m t.
  match (modus aequans (membership.specification &k &m), &t) with | introduction w f end.
  leibniz
    <- (counted (insert (&k \product &v) &m)),
    <- (counted &m)
    in |- *.
  leibniz (conversion (&k \product &v) &m) in |- *.
  leibniz (Law2.conversion1.search &k &m) in &f.
  ipso (kept &k &v &w _ &f).
Qed.

End size. (* Map.Ordered.Law.insertion.size *)

Module iteration. (* Map.Ordered.Law.insertion.iteration *)

(* Inserting pairs none of whose keys is [k] leaves the value at [k] as it was. *)
(* Map.Ordered.Law.insertion.iteration.absence *)
Theorem absence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (k : K) (m0 : T K V) (l : \List[K \Product V]),
      (\forall (v : V), \neg ((k \product v) \in l)%list) ->
      find k (List.fold.left (\swap insert) m0 l)
      = find k m0.
Proof.
  intros K E R O V EV RV OV k m0 l.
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
          (independence &k &j &w m0 &ne).
    ipso facto.
Qed.

(* Inserting pairs whose keys increase, the pair of [k] and [v] among them, gives [v] at
 * [k].
 *)
(* Map.Ordered.Law.insertion.iteration.presence *)
Theorem presence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (k : K) (v : V) (m0 : T K V) (l : \List[K \Product V]),
      List.Sorted
        (\fun (p : K \Product V) (q : K \Product V) . ((\pi_1 p) \precedes (\pi_1 q)))
        l ->
      ((k \product v) \in l)%list ->
      find k (List.fold.left (\swap insert) m0 l)
      = Some v.
Proof.
  intros K E R O V EV RV OV k v m0 l.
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
            (retrieval &j &w m0).
      ipso facto.
    + ipso (&IH (insert (&j \product &w) m0) &s' &c').
Qed.

End iteration. (* Map.Ordered.Law.insertion.iteration *)

End insertion. (* Map.Ordered.Law.insertion *)

Module extension. (* Map.Ordered.Law.extension *)

(* Map.Ordered.Law.extension.extended *)
#[local]
Lemma extended
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (k : K) (v : V) (m : T K V),
      extend (k \product v) m
      = match find k m with
        | None   => insert (k \product v) m
        | Some _ => m
        end.
Proof.
  intros K E R O V EV RV OV k v m.
  quod idem est.
Qed.

(* Map.Ordered.Law.extension.retrieval *)
Theorem retrieval
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (k : K) (v : V) (m : T K V),
      k \notin m -> find k (extend (k \product v) m) = Some v.
Proof.
  intros K E R O V EV RV OV k v m t.
  modus aequans (membership.absence &k &m), &t |- none.
  leibniz (extended &k &v &m) in |- *.
  leibniz &none in |- *.
  ipso (insertion.retrieval &k &v &m).
Qed.

(* A map that holds the key is left as it is. *)
(* Map.Ordered.Law.extension.preservation *)
Theorem preservation
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (k : K) (v : V) (m : T K V),
      k \in m -> extend (k \product v) m = m.
Proof.
  intros K E R O V EV RV OV k v m t.
  match (modus aequans (membership.specification &k &m), &t) with | introduction w found end.
  leibniz (extended &k &v &m) in |- *.
  leibniz &found in |- *.
  quod idem est.
Qed.

(* Map.Ordered.Law.extension.independence *)
Theorem independence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (j : K) (k : K) (v : V) (m : T K V),
      \neg (j = k) -> find j (extend (k \product v) m) = find j m.
Proof.
  intros K E R O V EV RV OV j k v m jk.
  leibniz (extended &k &v &m) in |- *.
  match (find &k &m) with | | w end.
  - ipso (insertion.independence &j &k &v &m &jk).
  - quod idem est.
Qed.

Module size. (* Map.Ordered.Law.extension.size *)

(* Map.Ordered.Law.extension.size.growth *)
Theorem growth
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (k : K) (v : V) (m : T K V),
      k \notin m -> \cardinality (extend (k \product v) m) = (\increment (\cardinality m)).
Proof.
  intros K E R O V EV RV OV k v m t.
  let proof g := insertion.size.growth &k &v &m &t.
  modus aequans (membership.absence &k &m), &t |- none.
  leibniz (extended &k &v &m) in |- *.
  leibniz &none in |- *.
  ipso &g.
Qed.

(* Map.Ordered.Law.extension.size.invariance *)
Theorem invariance
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (k : K) (v : V) (m : T K V),
      k \in m -> \cardinality (extend (k \product v) m) = \cardinality m.
Proof.
  intros K E R O V EV RV OV k v m t.
  leibniz (preservation &k &v &m &t) in |- *.
  quod idem est.
Qed.

End size. (* Map.Ordered.Law.extension.size *)

End extension. (* Map.Ordered.Law.extension *)

Module removal. (* Map.Ordered.Law.removal *)

(* Map.Ordered.Law.removal.conversion *)
Theorem conversion
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (k : K) (m : T K V),
      (remove k m) \into \List[K \Product V]
      = Map.Ordered.list.remove k (m \into \List[K \Product V]).
Proof.
  intros K E R O V EV RV OV k m.
  match &m with | introduction t q end.
  ipso (Tree.Canonical.Law.building.flattening _).
Qed.

(* Map.Ordered.Law.removal.absence *)
Theorem absence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (k : K) (m : T K V),
      find k (remove k m) = None.
Proof.
  intros K E R O V EV RV OV k m.
  leibniz (Law2.conversion1.search &k (remove &k &m)) in |- *.
  leibniz (conversion &k &m) in |- *.
  ipso (Law1.list.removal.absence &k _ (Law2.conversion1.order &m)).
Qed.

(* Map.Ordered.Law.removal.independence *)
Theorem independence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (j : K) (k : K) (m : T K V),
      \neg (j = k) -> find j (remove k m) = find j m.
Proof.
  intros K E R O V EV RV OV j k m jk.
  euclid find &j (remove &k &m)
    = Map.Ordered.list.find &j ((remove &k &m) \into \List[&K \Product &V])
      per Law2.conversion1.search &j (remove &k &m)
    = Map.Ordered.list.find &j (Map.Ordered.list.remove &k (&m \into \List[&K \Product &V]))
      per conversion &k &m
    = Map.Ordered.list.find &j (&m \into \List[&K \Product &V])
      per Law1.list.removal.independence &j &k _ (Law2.conversion1.order &m) &jk
    = find &j &m
      per Law2.conversion1.search &j &m.
Qed.

(* Map.Ordered.Law.removal.membership *)
Theorem membership
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (j : K) (k : K) (m : T K V),
      j \in remove k m \Biconditional j \in m \Conjunction (\neg (j = k)).
Proof.
  intros K E R O V EV RV OV j k m.
  lemma decided
    : test.member &j (remove &k &m) = true
      \Biconditional test.member &j &m = true \Conjunction (\neg (&j = &k)).
  {
    unfold test.member in |- *.
    match (&j == &k) with | | end |- c.
    - modus aequans (Comparable.Law.equality.reflection &j &k), &c |- jk.
      leibniz &jk in |- *.
      leibniz (absence &k &m) in |- *.
      divide et impera.
      + quod est absurdum.
      + intro w.
        match &w with | _ n end.
        ex (&n (Identity.reflexivity _)) quodlibet.
    - modus aequans (Setoid.Decidable.Law.equality.refutation &j &k), &c |- jk.
      leibniz (independence &j &k &m &jk) in |- *.
      divide et impera.
      + intro t.
        conj &t, &jk.
      + intro w.
        match &w with | t _ end.
        ipso &t.
  }
  ipso &decided.
Qed.

Module size. (* Map.Ordered.Law.removal.size *)

(* Map.Ordered.Law.removal.size.shrinkage *)
Theorem shrinkage
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (k : K) (m : T K V),
      k \in m -> (\increment (\cardinality (remove k m))) = \cardinality m.
Proof.
  intros K E R O V EV RV OV k m t.
  match (modus aequans (membership.specification &k &m), &t) with | introduction w f end.
  leibniz
    <- (counted (remove &k &m)),
    <- (counted &m)
    in |- *.
  leibniz (conversion &k &m) in |- *.
  leibniz (Law2.conversion1.search &k &m) in &f.
  ipso (shortened &k &w _ &f).
Qed.

(* Map.Ordered.Law.removal.size.invariance *)
Theorem invariance
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (k : K) (m : T K V),
      k \notin m -> \cardinality (remove k m) = \cardinality m.
Proof.
  intros K E R O V EV RV OV k m t.
  modus aequans (membership.absence &k &m), &t |- f.
  leibniz
    <- (counted (remove &k &m)),
    <- (counted &m)
    in |- *.
  leibniz (conversion &k &m) in |- *.
  leibniz (Law2.conversion1.search &k &m) in &f.
  ipso (unshortened &k _ &f).
Qed.

End size. (* Map.Ordered.Law.removal.size *)

End removal. (* Map.Ordered.Law.removal *)

Module union. (* Map.Ordered.Law.union *)

(* Map.Ordered.Law.union.conversion *)
Theorem conversion
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (f : V -> V -> V) (m1 : T K V) (m2 : T K V),
      (union f m1 m2) \into \List[K \Product V]
      = Map.Ordered.list.merge f (m1 \into \List[K \Product V]) (m2 \into \List[K \Product V]).
Proof.
  intros K E R O V EV RV OV f m1 m2.
  match &m1 with | introduction t1 q1 end.
  match &m2 with | introduction t2 q2 end.
  ipso (Tree.Canonical.Law.building.flattening _).
Qed.

(* Map.Ordered.Law.union.retrieval *)
Theorem retrieval
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (f : V -> V -> V) (k : K) (m1 : T K V) (m2 : T K V),
      find k (union f m1 m2) = Option.adjoin f (find k m1) (find k m2).
Proof.
  intros K E R O V EV RV OV f k m1 m2.
  leibniz (Law2.conversion1.search &k (union &f &m1 &m2)) in |- *.
  leibniz (Law2.conversion1.search &k &m1) in |- *.
  leibniz (Law2.conversion1.search &k &m2) in |- *.
  leibniz (conversion &f &m1 &m2) in |- *.
  ipso (Law1.list.merging.retrieval &f &k _ _).
Qed.

(* Map.Ordered.Law.union.membership *)
Theorem membership
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (f : V -> V -> V) (k : K) (m1 : T K V) (m2 : T K V),
      k \in union f m1 m2 \Biconditional k \in m1 \Disjunction k \in m2.
Proof.
  intros K E R O V EV RV OV f k m1 m2.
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

(* Map.Ordered.Law.union.associativity *)
Theorem associativity
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (f : V -> V -> V) {S : Semi.Group f} (m1 : T K V) (m2 : T K V) (m3 : T K V),
      union f (union f m1 m2) m3 = union f m1 (union f m2 m3).
Proof.
  intros K E R O V EV RV OV f S m1 m2 m3.
  lemma same
    : \forall (k : &K),
        find k (union &f (union &f &m1 &m2) &m3) = find k (union &f &m1 (union &f &m2 &m3)).
  {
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
  }
  ipso (Law2.extensionality _ _ &same).
Qed.

(* Map.Ordered.Law.union.commutativity *)
Theorem commutativity
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (f : V -> V -> V) {C : Commutative f} (m1 : T K V) (m2 : T K V),
      union f m1 m2 = union f m2 m1.
Proof.
  intros K E R O V EV RV OV f C m1 m2.
  lemma same : \forall (k : &K), find k (union &f &m1 &m2) = find k (union &f &m2 &m1).
  {
    intro k.
    leibniz (retrieval &f &k &m1 &m2) in |- *.
    leibniz (retrieval &f &k &m2 &m1) in |- *.
    ipso (Option.Law.adjoining.commutativity _ _).
  }
  ipso (Law2.extensionality _ _ &same).
Qed.

(* Map.Ordered.Law.union.idempotence *)
Theorem idempotence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (f : V -> V -> V) {D : Idempotent f} (m : T K V),
      union f m m = m.
Proof.
  intros K E R O V EV RV OV f D m.
  lemma same : \forall (k : &K), find k (union &f &m &m) = find k &m.
  {
    intro k.
    leibniz (retrieval &f &k &m &m) in |- *.
    ipso (Option.Law.adjoining.idempotence _).
  }
  ipso (Law2.extensionality _ _ &same).
Qed.

Module left. (* Map.Ordered.Law.union.left *)

(* Map.Ordered.Law.union.left.identity *)
Theorem identity
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (f : V -> V -> V) (m : T K V),
      union f \empty m = m.
Proof.
  intros K E R O V EV RV OV f m.
  lemma same : \forall (k : &K), find k (union &f \empty &m) = find k &m.
  {
    intro k.
    leibniz (retrieval &f &k \empty &m) in |- *.
    leibniz (empty1.search (V := &V) &k) in |- *.
    ipso (Option.Law.adjoining.left.identity &f _).
  }
  ipso (Law2.extensionality _ _ &same).
Qed.

End left. (* Map.Ordered.Law.union.left *)

Module right. (* Map.Ordered.Law.union.right *)

(* Map.Ordered.Law.union.right.identity *)
Theorem identity
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (f : V -> V -> V) (m : T K V),
      union f m \empty = m.
Proof.
  intros K E R O V EV RV OV f m.
  lemma same : \forall (k : &K), find k (union &f &m \empty) = find k &m.
  {
    intro k.
    leibniz (retrieval &f &k &m \empty) in |- *.
    leibniz (empty1.search (V := &V) &k) in |- *.
    ipso (Option.Law.adjoining.right.identity &f _).
  }
  ipso (Law2.extensionality _ _ &same).
Qed.

End right. (* Map.Ordered.Law.union.right *)

End union. (* Map.Ordered.Law.union *)

Module intersection. (* Map.Ordered.Law.intersection *)

(* Map.Ordered.Law.intersection.conversion *)
Theorem conversion
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (f : V -> V -> V) (m1 : T K V) (m2 : T K V),
      (intersection f m1 m2) \into \List[K \Product V]
      = Map.Ordered.list.intersect f (m1 \into \List[K \Product V])
          (m2 \into \List[K \Product V]).
Proof.
  intros K E R O V EV RV OV f m1 m2.
  match &m1 with | introduction t1 q1 end.
  ipso (Tree.Canonical.Law.building.flattening _).
Qed.

(* Map.Ordered.Law.intersection.retrieval *)
Theorem retrieval
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (f : V -> V -> V) (k : K) (m1 : T K V) (m2 : T K V),
      find k (intersection f m1 m2)
      = (find k m1) \bind (\fun (a : V) . (f a) \map (find k m2)).
Proof.
  intros K E R O V EV RV OV f k m1 m2.
  leibniz (Law2.conversion1.search &k (intersection &f &m1 &m2)) in |- *.
  leibniz (Law2.conversion1.search &k &m1) in |- *.
  leibniz (Law2.conversion1.search &k &m2) in |- *.
  leibniz (conversion &f &m1 &m2) in |- *.
  ipso (Law1.list.intersecting.retrieval &f &k _ _ (Law2.conversion1.order &m1)).
Qed.

(* Map.Ordered.Law.intersection.membership *)
Theorem membership
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (f : V -> V -> V) (k : K) (m1 : T K V) (m2 : T K V),
      k \in intersection f m1 m2 \Biconditional k \in m1 \Conjunction k \in m2.
Proof.
  intros K E R O V EV RV OV f k m1 m2.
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

(* Map.Ordered.Law.intersection.associativity *)
Theorem associativity
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (f : V -> V -> V) {S : Semi.Group f} (m1 : T K V) (m2 : T K V) (m3 : T K V),
      intersection f (intersection f m1 m2) m3 = intersection f m1 (intersection f m2 m3).
Proof.
  intros K E R O V EV RV OV f S m1 m2 m3.
  lemma same
    : \forall (k : &K),
        find k (intersection &f (intersection &f &m1 &m2) &m3)
        = find k (intersection &f &m1 (intersection &f &m2 &m3)).
  {
    intro k.
    leibniz (retrieval &f &k (intersection &f &m1 &m2) &m3) in |- *.
    leibniz (retrieval &f &k &m1 &m2) in |- *.
    leibniz (retrieval &f &k &m1 (intersection &f &m2 &m3)) in |- *.
    leibniz (retrieval &f &k &m2 &m3) in |- *.
    match (find &k &m1) with | | a end; try? [quod idem est].
    match (find &k &m2) with | | b end; try? [quod idem est].
    match (find &k &m3) with | | c end; try? [quod idem est].
    ipso (congru Some, (Associative.associativity &a &b &c)).
  }
  ipso (Law2.extensionality _ _ &same).
Qed.

(* Map.Ordered.Law.intersection.commutativity *)
Theorem commutativity
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (f : V -> V -> V) {C : Commutative f} (m1 : T K V) (m2 : T K V),
      intersection f m1 m2 = intersection f m2 m1.
Proof.
  intros K E R O V EV RV OV f C m1 m2.
  lemma same
    : \forall (k : &K), find k (intersection &f &m1 &m2) = find k (intersection &f &m2 &m1).
  {
    intro k.
    leibniz (retrieval &f &k &m1 &m2) in |- *.
    leibniz (retrieval &f &k &m2 &m1) in |- *.
    match (find &k &m1) with | | a end; match (find &k &m2) with | | b end; try? [quod idem est].
    ipso (congru Some, (Commutative.commutativity &a &b)).
  }
  ipso (Law2.extensionality _ _ &same).
Qed.

(* Map.Ordered.Law.intersection.idempotence *)
Theorem idempotence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (f : V -> V -> V) {D : Idempotent f} (m : T K V),
      intersection f m m = m.
Proof.
  intros K E R O V EV RV OV f D m.
  lemma same : \forall (k : &K), find k (intersection &f &m &m) = find k &m.
  {
    intro k.
    leibniz (retrieval &f &k &m &m) in |- *.
    match (find &k &m) with | | a end; try? [quod idem est].
    ipso (congru Some, (Idempotent.idempotence &a)).
  }
  ipso (Law2.extensionality _ _ &same).
Qed.

(* The empty map annihilates on either side. *)
(* Map.Ordered.Law.intersection.annihilativity *)
Theorem annihilativity
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (f : V -> V -> V) (m : T K V),
      intersection f \empty m = \empty \Conjunction intersection f m \empty = \empty.
Proof.
  intros K E R O V EV RV OV f m.
  lemma left : \forall (k : &K), find k (intersection &f \empty &m) = find k \empty.
  {
    intro k.
    leibniz (retrieval &f &k \empty &m) in |- *.
    quod idem est.
  }
  lemma right : \forall (k : &K), find k (intersection &f &m \empty) = find k \empty.
  {
    intro k.
    leibniz (retrieval &f &k &m \empty) in |- *.
    match (find &k &m) with | | a end; quod idem est.
  }
  ipso ((Law2.extensionality _ _ &left) \conj (Law2.extensionality _ _ &right)).
Qed.

End intersection. (* Map.Ordered.Law.intersection *)

Module filtering. (* Map.Ordered.Law.filtering *)

(* Map.Ordered.Law.filtering.conversion *)
Theorem conversion
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (p : K -> V -> \Bool) (m : T K V),
      (filter p m) \into \List[K \Product V]
      = List.filter (\fun (x : K \Product V) . p (\pi_1 x) (\pi_2 x)) (m \into \List[K \Product V]).
Proof.
  intros K E R O V EV RV OV p m.
  match &m with | introduction t q end.
  ipso (Tree.Canonical.Law.building.flattening _).
Qed.

(* Map.Ordered.Law.filtering.retrieval *)
Theorem retrieval
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (p : K -> V -> \Bool) (k : K) (v : V) (m : T K V),
      find k (filter p m) = Some v \Biconditional find k m = Some v \Conjunction p k v = true.
Proof.
  intros K E R O V EV RV OV p k v m.
  leibniz (Law2.conversion1.search &k (filter &p &m)) in |- *.
  leibniz (conversion &p &m) in |- *.
  leibniz (filtered &p &k _ (Law2.conversion1.order &m)) in |- *.
  leibniz (symm (Law2.conversion1.search &k &m)) in |- *.
  match (find &k &m) with | | w end.
  - divide et impera.
    + intro h.
      ex &h quodlibet.
    + intro h.
      match &h with | n _ end.
      ex &n quodlibet.
  - leibniz
      (Option.Law.binding.some &w
        (\fun (v : &V) . match &p &k v with | true => Some v | false => None end))
      in |- *.
    apply \beta-reduction to |- *.
    match (&p &k &w) with | | end |- t.
    + divide et impera.
      * intro h.
        let proof wv := Option.Law.some.injectivity &h.
        leibniz (symm &wv) in |- *.
        ipso ((Identity.reflexivity _) \conj &t).
      * intro h.
        match &h with | e _ end.
        ipso &e.
    + divide et impera.
      * intro h.
        ex &h quodlibet.
      * intro h.
        match &h with | e t' end.
        let proof wv := Option.Law.some.injectivity &e.
        leibniz &wv in &t.
        leibniz &t in &t'.
        ex &t' quodlibet.
Qed.

End filtering. (* Map.Ordered.Law.filtering *)

Module restriction. (* Map.Ordered.Law.restriction *)

(* Map.Ordered.Law.restriction.retrieval *)
Theorem retrieval
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (i : Interval K) (k : K) (v : V) (m : T K V),
      find k (restrict i m) = Some v
        \Biconditional find k m = Some v \Conjunction k \in i.
Proof.
  intros K E R O V EV RV OV i k v m.
  let proof r := filtering.retrieval (\fun (j : &K) (_ : &V) . Interval.test.member j &i) &k &v &m.
  let proof c := Interval.Law.membership.reflection &k &i.
  let proof a := Assert.Law.specification (Interval.test.member &k &i).
  divide et impera.
  - intro h.
    match (modus aequans &r, &h) with | f t end.
    ipso (&f \conj (modus aequans &c, (modus aequans &a, &t))).
  - intro h.
    match &h with | f ki end.
    ipso (modus aequans &r, (&f \conj (modus aequans &a, (modus aequans &c, &ki)))).
Qed.

End restriction. (* Map.Ordered.Law.restriction *)

(* Applying [f] to the values of pairs applies [f] to the value at [k]. *)
(* Map.Ordered.Law.mapped *)
#[local]
Lemma mapped
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {W : \Universe} (f : V -> W) (k : K) (l : \List[K \Product V]),
      Map.Ordered.list.find k
        ((\fun (x : K \Product V) . ((\pi_1 x) \product (f (\pi_2 x)))) \map l)
      = f \map (Map.Ordered.list.find k l).
Proof.
  intros K E R O V W f k l.
  match &l with | | q l' by IH end by List.induction.
  - quod idem est.
  - leibniz
      (List.Law.mapping.case.recurrence
        (\fun (x : &K \Product &V) . ((\pi_1 x) \product (&f (\pi_2 x)))) &q &l')
      in |- *.
    simpl.
    match (&k <=> (\pi_1 &q)) with | Less | Equal | Greater end; try? [quod idem est].
    ipso &IH.
Qed.

Module mapping. (* Map.Ordered.Law.mapping *)

(* Map.Ordered.Law.mapping.conversion *)
Theorem conversion
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      {W : \Universe} {EW : Comparable W} {RW : W -> W -> \Prop} {OW : Ordered RW}
      (f : V -> W) (m : T K V),
      (map f m) \into \List[K \Product W]
      = (\fun (x : K \Product V) . ((\pi_1 x) \product (f (\pi_2 x))))
        \map (m \into \List[K \Product V]).
Proof.
  intros K E R O V EV RV OV W EW RW OW f m.
  match &m with | introduction t q end.
  ipso (Tree.Canonical.Law.building.flattening _).
Qed.

(* Map.Ordered.Law.mapping.search *)
Theorem search
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      {W : \Universe} {EW : Comparable W} {RW : W -> W -> \Prop} {OW : Ordered RW}
      (f : V -> W) (k : K) (m : T K V),
      find k (map f m) = f \map (find k m).
Proof.
  intros K E R O V EV RV OV W EW RW OW f k m.
  leibniz (Law2.conversion1.search &k (map &f &m)) in |- *.
  leibniz (Law2.conversion1.search &k &m) in |- *.
  leibniz (conversion &f &m) in |- *.
  ipso (mapped &f &k _).
Qed.

(* Map.Ordered.Law.mapping.membership *)
Theorem membership
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      {W : \Universe} {EW : Comparable W} {RW : W -> W -> \Prop} {OW : Ordered RW}
      (f : V -> W) (k : K) (m : T K V),
      test.member k (map f m) = test.member k m.
Proof.
  intros K E R O V EV RV OV W EW RW OW f k m.
  unfold test.member in |- *.
  leibniz (search &f &k &m) in |- *.
  match (find &k &m) with | | v end; quod idem est.
Qed.

(* Map.Ordered.Law.mapping.keys *)
Theorem keys
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      {W : \Universe} {EW : Comparable W} {RW : W -> W -> \Prop} {OW : Ordered RW}
      (f : V -> W) (m : T K V),
      keys.list (map f m) = keys.list m.
Proof.
  intros K E R O V EV RV OV W EW RW OW f m.
  unfold keys.list in |- *.
  leibniz (conversion &f &m) in |- *.
  ipso (List.Law.mapping.composition
          (\fun (x : &K \Product &V) . ((\pi_1 x) \product (&f (\pi_2 x)))) \pi_1 _).
Qed.

(* Map.Ordered.Law.mapping.values *)
Theorem values
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      {W : \Universe} {EW : Comparable W} {RW : W -> W -> \Prop} {OW : Ordered RW}
      (f : V -> W) (m : T K V),
      values (map f m) = f \map (values m).
Proof.
  intros K E R O V EV RV OV W EW RW OW f m.
  unfold values in |- *.
  leibniz (conversion &f &m) in |- *.
  let proof l := List.Law.mapping.composition
    (\fun (x : &K \Product &V) . ((\pi_1 x) \product (&f (\pi_2 x)))) \pi_2
    (&m \into \List[&K \Product &V]).
  let proof r := List.Law.mapping.composition \pi_2 &f (&m \into \List[&K \Product &V]).
  ipso (trans &l, (symm &r)).
Qed.

(* Map.Ordered.Law.mapping.size *)
Theorem size
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      {W : \Universe} {EW : Comparable W} {RW : W -> W -> \Prop} {OW : Ordered RW}
      (f : V -> W) (m : T K V),
      \cardinality (map f m) = \cardinality m.
Proof.
  intros K E R O V EV RV OV W EW RW OW f m.
  let proof l := Tree.Binary.Law.conversion.size
    (map &f &m \into Tree.Canonical (&K \Product &W) \into Tree.Binary (&K \Product &W)).
  let proof r := Tree.Binary.Law.conversion.size
    (&m \into Tree.Canonical (&K \Product &V) \into Tree.Binary (&K \Product &V)).
  let proof c := conversion &f &m.
  let proof n := List.Law.mapping.preservation.length
    (\fun (x : &K \Product &V) . ((\pi_1 x) \product (&f (\pi_2 x))))
    (&m \into \List[&K \Product &V]).
  ipso (trans (symm &l), (trans (congru (\cardinality), &c), (trans &n, &r))).
Qed.

End mapping. (* Map.Ordered.Law.mapping *)

Module keys. (* Map.Ordered.Law.keys *)

Module list. (* Map.Ordered.Law.keys.list *)

(* Map.Ordered.Law.keys.list.order *)
Theorem order
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (m : T K V),
      List.Sorted (\precedes) (keys.list m).
Proof.
  intros K E R O V EV RV OV m.
  ipso (modus aequans (List.Law.sortedness.mapping (\precedes) \pi_1
          (&m \into \List[&K \Product &V])),
          (Law2.conversion1.order &m)).
Qed.

(* Map.Ordered.Law.keys.list.membership *)
Theorem membership
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (k : K) (m : T K V),
      k \in m \Biconditional k \in keys.list m.
Proof.
  intros K E R O V EV RV OV k m.
  let proof s := List.Law.mapping.membership.specification \pi_1 &k
    (&m \into \List[&K \Product &V]).
  divide et impera.
  - intro t.
    modus aequans (membership.specification &k &m), &t |- w.
    match &w with | introduction v f end.
    let proof c := modus aequans (Law2.conversion1.retrieval &k &v &m), &f.
    lemma pair : \forsome (a : &K \Product &V),
      (a \in (&m \into \List[&K \Product &V])) \Conjunction &k = \pi_1 a.
    {
      exists (&k \product &v).
      ipso (&c \conj (Identity.reflexivity _)).
    }
    ipso (modus aequans &s, &pair).
  - intro c.
    modus aequans &s, &c |- w.
    match &w with | introduction a parts end.
    match &parts with | ca ka end.
    match &a with | introduction j v end.
    simpl &ka.
    leibniz (symm &ka) in &ca.
    let proof f := modus aequans (Law2.conversion1.retrieval &k &v &m), &ca.
    lemma some : \forsome (w : &V), find &k &m = Some w.
    {
      exists &v.
      ipso &f.
    }
    ipso (modus aequans (membership.specification &k &m), &some).
Qed.

(* Map.Ordered.Law.keys.list.length *)
Theorem length
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (m : T K V),
      \cardinality (keys.list m) = \cardinality m.
Proof.
  intros K E R O V EV RV OV m.
  let proof n := List.Law.mapping.preservation.length \pi_1 (&m \into \List[&K \Product &V]).
  let proof r := Tree.Binary.Law.conversion.size
    (&m \into Tree.Canonical (&K \Product &V) \into Tree.Binary (&K \Product &V)).
  ipso (trans &n, &r).
Qed.

End list. (* Map.Ordered.Law.keys.list *)

Module menge. (* Map.Ordered.Law.keys.menge *)

(* Map.Ordered.Law.keys.menge.membership *)
Theorem membership
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (k : K) (m : T K V),
      Menge.Ordered.test.member k (keys.menge m) = test.member k m.
Proof.
  intros K E R O V EV RV OV k m.
  ipso (Bool.Law.truth.extensionality _ _
          (Biconditional.Law.transitivity
            (Menge.Ordered.Law.conversion.list.membership &k (keys.list &m))
            (Biconditional.Law.symmetry (keys.list.membership &k &m)))).
Qed.

(* The keys of a union are the keys of either map, whatever [f] merges. *)
(* Map.Ordered.Law.keys.menge.union *)
Theorem union
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (f : V -> V -> V) (m1 : T K V) (m2 : T K V),
      keys.menge (union f m1 m2)
      = Menge.Ordered.union (keys.menge m1) (keys.menge m2).
Proof.
  intros K E R O V EV RV OV f m1 m2.
  lemma h
    : \forall (a : &K),
        Menge.Ordered.test.member a (keys.menge (Map.Ordered.union &f &m1 &m2))
        = Menge.Ordered.test.member a (Menge.Ordered.union (keys.menge &m1) (keys.menge &m2)).
  {
    intro a.
    leibniz (membership &a (Map.Ordered.union &f &m1 &m2)) in |- *.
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
(* Map.Ordered.Law.keys.menge.intersection *)
Theorem intersection
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (f : V -> V -> V) (m1 : T K V) (m2 : T K V),
      keys.menge (intersection f m1 m2)
      = Menge.Ordered.intersection (keys.menge m1) (keys.menge m2).
Proof.
  intros K E R O V EV RV OV f m1 m2.
  lemma h
    : \forall (a : &K),
        Menge.Ordered.test.member a (keys.menge (Map.Ordered.intersection &f &m1 &m2))
        = Menge.Ordered.test.member a
            (Menge.Ordered.intersection (keys.menge &m1) (keys.menge &m2)).
  {
    intro a.
    leibniz (membership &a (Map.Ordered.intersection &f &m1 &m2)) in |- *.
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

End menge. (* Map.Ordered.Law.keys.menge *)

End keys. (* Map.Ordered.Law.keys *)

Module empty2. (* Map.Ordered.Law.empty *)

Module keys. (* Map.Ordered.Law.empty.keys *)

(* The empty map has no keys. *)
(* Map.Ordered.Law.empty.keys.menge *)
Theorem menge
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (V : \Universe) {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV},
      keys.menge (\empty : T K V) = \empty.
Proof.
  intros K E R O V EV RV OV.
  lemma h
    : \forall (a : &K),
        Menge.Ordered.test.member a (keys.menge (\empty : T &K &V))
        = Menge.Ordered.test.member a \empty.
  {
    intro a.
    leibniz (keys.menge.membership &a ((\empty : T _ &V))) in |- *.
    quod idem est.
  }
  ipso (Menge.Ordered.Law.membership.extensionality _ _ &h).
Qed.

End keys. (* Map.Ordered.Law.empty.keys *)

End empty2. (* Map.Ordered.Law.empty *)

Module empty := empty1 <+ empty2. (* Map.Ordered.Law.empty *)

Module values. (* Map.Ordered.Law.values *)

(* Map.Ordered.Law.values.length *)
Theorem length
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (m : T K V),
      \cardinality (values m) = \cardinality m.
Proof.
  intros K E R O V EV RV OV m.
  let proof n := List.Law.mapping.preservation.length \pi_2 (&m \into \List[&K \Product &V]).
  let proof r := Tree.Binary.Law.conversion.size
    (&m \into Tree.Canonical (&K \Product &V) \into Tree.Binary (&K \Product &V)).
  ipso (trans &n, &r).
Qed.

End values. (* Map.Ordered.Law.values *)

(* The value at [k] in the map of [l] is the one in the merged stack of the pairs of [l]. *)
(* Map.Ordered.Law.stacked *)
#[local]
Lemma stacked
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (k : K) (l : \List[K \Product V]),
      find k (l \into T K V)
      = Map.Ordered.list.find k
          (Map.Ordered.list.flush
            (List.fold.left
              (\fun (s : \List[Option (\List[K \Product V])]) (p : K \Product V) .
                Map.Ordered.list.push (p :: []) s)
              [] l)).
Proof.
  intros K E R O V EV RV OV k l.
  leibniz (conversion1.search &k (&l \into T &K &V)) in |- *.
  ipso (congru (Map.Ordered.list.find &k), (conversion1.building _ _)).
Qed.

(* The stack of a list with a pair at its end is that pair pushed onto the stack of the list. *)
(* Map.Ordered.Law.pushed *)
#[local]
Lemma pushed
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (l : \List[K \Product V]) (p : K \Product V),
      List.fold.left
        (\fun (s : \List[Option (\List[K \Product V])]) (q : K \Product V) .
          Map.Ordered.list.push (q :: []) s)
        [] (List.append p l)
      = Map.Ordered.list.push (p :: [])
          (List.fold.left
            (\fun (s : \List[Option (\List[K \Product V])]) (q : K \Product V) .
              Map.Ordered.list.push (q :: []) s)
            [] l).
Proof.
  intros K E R O V l p.
  leibniz
    -> (List.Law.appending.specification &p &l),
    -> (List.Law.folding.left.composition.over.concatenation
      (\fun (s : \List[Option (\List[&K \Product &V])]) (q : &K \Product &V) .
        Map.Ordered.list.push (q :: []) s)
      [] &l (&p :: [])%list)
    in |- *.
  quod idem est.
Qed.

Module conversion2. (* Map.Ordered.Law.conversion *)

Module list. (* Map.Ordered.Law.conversion.list *)

Module case. (* Map.Ordered.Law.conversion.list.case *)

(* Map.Ordered.Law.conversion.list.case.base *)
Theorem base
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (V : \Universe) {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV},
      ([]%list \into T K V) = \empty.
Proof.
  intros K E R O V EV RV OV.
  lemma same : \forall (k : &K),
    find k ([]%list \into T &K &V) = find k \empty.
  {
    intro k.
    quod idem est.
  }
  ipso (Law2.extensionality _ _ &same).
Qed.

End case. (* Map.Ordered.Law.conversion.list.case *)

(* Map.Ordered.Law.conversion.list.appending *)
Theorem appending
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (l : \List[K \Product V]) (p : K \Product V),
      (List.append p l) \into T K V = insert p (l \into T K V).
Proof.
  intros K E R O V EV RV OV l p.
  match &p with | introduction j v end.
  lemma same
    : \forall (k : &K),
        find k ((List.append (&j \product &v) &l) \into T &K &V)
        = find k (insert (&j \product &v) (&l \into T &K &V)).
  {
    intro k.
    leibniz (stacked &k (List.append (&j \product &v) &l)) in |- *.
    leibniz (pushed &l (&j \product &v)) in |- *.
    leibniz
      (Law1.list.stacking.retrieval &k ((&j \product &v) :: [])
        (List.fold.left
          (\fun (s : \List[Option (\List[&K \Product &V])]) (q : &K \Product &V) .
            Map.Ordered.list.push (q :: []) s)
          [] &l))
      in |- *.
    match (&k == &j) with | | end |- c.
    - modus aequans (Comparable.Law.equality.reflection &k &j), &c |- kj.
      leibniz &kj in |- *.
      leibniz (insertion.retrieval &j &v (&l \into T &K &V)) in |- *.
      lemma here : Map.Ordered.list.find &j ((&j \product &v) :: []) = Some &v.
      {
        simpl.
        leibniz (Ordered.Law.comparison.reflexivity &j) in |- *.
        quod idem est.
      }
      leibniz &here in |- *.
      match
        (Map.Ordered.list.find &j
          (Map.Ordered.list.flush
            (List.fold.left
              (\fun (s : \List[Option (\List[&K \Product &V])]) (q : &K \Product &V) .
                Map.Ordered.list.push (q :: []) s)
              [] &l)))
      with | | w end; quod idem est.
    - modus aequans (Setoid.Decidable.Law.equality.refutation &k &j), &c |- kj.
      leibniz (insertion.independence &k &j &v (&l \into T &K &V) &kj) in |- *.
      leibniz (stacked &k &l) in |- *.
      lemma none : Map.Ordered.list.find &k ((&j \product &v) :: []) = None.
      {
        simpl.
        match (&k <=> &j) with | Less | Equal | Greater end |- d.
        - quod idem est.
        - modus aequans (Ordered.Law.comparison.equality.specification &k &j), &d |- e.
          ex (&kj &e) quodlibet.
        - quod idem est.
      }
      leibniz &none in |- *.
      match
        (Map.Ordered.list.find &k
          (Map.Ordered.list.flush
            (List.fold.left
              (\fun (s : \List[Option (\List[&K \Product &V])]) (q : &K \Product &V) .
                Map.Ordered.list.push (q :: []) s)
              [] &l)))
      with | | w end; quod idem est.
  }
  ipso (Law2.extensionality _ _ &same).
Qed.

(* Map.Ordered.Law.conversion.list.retrieval *)
Theorem retrieval
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (l : \List[K \Product V]) (k : K) (v : V),
      find k ((List.append (k \product v) l) \into T K V) = Some v.
Proof.
  intros K E R O V EV RV OV l k v.
  leibniz (appending &l (&k \product &v)) in |- *.
  ipso (insertion.retrieval &k &v _).
Qed.

(* Map.Ordered.Law.conversion.list.independence *)
Theorem independence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (l : \List[K \Product V]) (p : K \Product V) (j : K),
      \neg (j = \pi_1 p)
        -> find j ((List.append p l) \into T K V) = find j (l \into T K V).
Proof.
  intros K E R O V EV RV OV l p j n.
  leibniz (appending &l &p) in |- *.
  match &p with | introduction k v end.
  ipso (insertion.independence &j &k &v _ &n).
Qed.

End list. (* Map.Ordered.Law.conversion.list *)

End conversion2. (* Map.Ordered.Law.conversion *)

Module conversion := conversion1 <+ conversion2. (* Map.Ordered.Law.conversion *)

Module equality. (* Map.Ordered.Law.equality *)

(* Map.Ordered.Law.equality.reflection *)
Theorem reflection
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (m1 : T K V) (m2 : T K V),
      equal_to m1 m2 = true \Biconditional m1 = m2.
Proof.
  intros K E R O V EV RV OV m1 m2.
  lemma forward : equal_to &m1 &m2 = true -> &m1 = &m2.
  {
    intro e.
    unfold equal_to in &e.
    modus aequans (Comparable.Law.equality.reflection _ _), &e |- same.
    let proof listed := congru (\into \List[&K \Product &V]), &same.
    leibniz
      <- (Law2.conversion1.into.list.factorization &m1),
      <- (Law2.conversion1.into.list.factorization &m2)
      in &listed.
    ipso (Law2.conversion1.injectivity &m1 &m2 &listed).
  }
  lemma backward : &m1 = &m2 -> equal_to &m1 &m2 = true.
  {
    intro e.
    match &e with end.
    unfold equal_to in |- *.
    ipso (modus aequans (Comparable.Law.equality.reflection _ _),
            (refl (&m1 \into Tree.Canonical (&K \Product &V)))).
  }
  ipso (&forward \iff &backward).
Qed.

End equality. (* Map.Ordered.Law.equality *)

Module order. (* Map.Ordered.Law.order *)

Module strict. (* Map.Ordered.Law.order.strict *)

(* Map.Ordered.Law.order.strict.reflection *)
Theorem reflection
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (m1 : T K V) (m2 : T K V),
      precedes m1 m2 = true \Biconditional Precedes m1 m2.
Proof.
  intros K E R O V EV RV OV m1 m2.
  ipso (List.Law.order.strict.reflection
          (&m1 \into \List[&K \Product &V]) (&m2 \into \List[&K \Product &V])).
Qed.

(* Map.Ordered.Law.order.strict.irreflexivity *)
Theorem irreflexivity
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (m : T K V),
      \neg (Precedes m m).
Proof.
  intros K E R O V EV RV OV m.
  ipso (List.Law.order.strict.irreflexivity (&m \into \List[&K \Product &V])).
Qed.

(* Map.Ordered.Law.order.strict.transitivity *)
Theorem transitivity
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (m1 : T K V) (m2 : T K V) (m3 : T K V),
      Precedes m1 m2 -> Precedes m2 m3 -> Precedes m1 m3.
Proof.
  intros K E R O V EV RV OV m1 m2 m3.
  ipso (List.Law.order.strict.transitivity _ _ _).
Qed.

(* Map.Ordered.Law.order.strict.trichotomy *)
Theorem trichotomy
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (m1 : T K V) (m2 : T K V),
      Precedes m1 m2 \Disjunction m1 = m2 \Disjunction Precedes m2 m1.
Proof.
  intros K E R O V EV RV OV m1 m2.
  let proof cases
    := List.Law.order.strict.trichotomy
        (&m1 \into \List[&K \Product &V]) (&m2 \into \List[&K \Product &V]).
  match &cases with | st | rest end.
  - ipso (&st \disj _).
  - match &rest with | e | ts end.
    + ipso (_ \disj ((Law2.conversion1.injectivity &m1 &m2 &e) \disj _)).
    + ipso (_ \disj (_ \disj &ts)).
Qed.

End strict. (* Map.Ordered.Law.order.strict *)

End order. (* Map.Ordered.Law.order *)

Module inclusion. (* Map.Ordered.Law.inclusion *)

(* Map.Ordered.Law.inclusion.specification *)
Theorem specification
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (m1 : T K V) (m2 : T K V),
      m1 \included_in m2
      \Biconditional (\forall (k : K) (v : V), find k m1 = Some v -> find k m2 = Some v).
Proof.
  intros K E R O V EV RV OV m1 m2.
  ipso (Biconditional.Law.reflexivity _).
Qed.

(* Map.Ordered.Law.inclusion.reflexivity *)
Theorem reflexivity
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (m : T K V),
      m \included_in m.
Proof.
  intros K E R O V EV RV OV m.
  intros k v h.
  ipso &h.
Qed.

(* Map.Ordered.Law.inclusion.transitivity *)
Theorem transitivity
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (m1 : T K V) (m2 : T K V) (m3 : T K V),
      m1 \included_in m2 -> m2 \included_in m3 -> m1 \included_in m3.
Proof.
  intros K E R O V EV RV OV m1 m2 m3 h12 h23.
  intros k v h.
  ipso (&h23 &k &v (&h12 &k &v &h)).
Qed.

(* Map.Ordered.Law.inclusion.antisymmetry *)
Theorem antisymmetry
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (m1 : T K V) (m2 : T K V),
      m1 \included_in m2 -> m2 \included_in m1 -> m1 = m2.
Proof.
  intros K E R O V EV RV OV m1 m2 h12 h21.
  lemma same : \forall (k : &K), find k &m1 = find k &m2.
  {
    intro k.
    match (find &k &m1) with | | v end |- f1.
    - match (find &k &m2) with | | w end |- f2.
      + quod idem est.
      + let proof g := &h21 &k &w &f2.
        leibniz &f1 in &g.
        ex &g quodlibet.
    - ipso (symm (&h12 &k &v &f1)).
  }
  ipso (Law2.extensionality _ _ &same).
Qed.

(* Map.Ordered.Law.inclusion.reflection *)
Theorem reflection
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (m1 : T K V) (m2 : T K V),
      test.included m1 m2 = true \Biconditional m1 \included_in m2.
Proof.
  intros K E R O V EV RV OV m1 m2.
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
    modus aequans (Law2.conversion1.retrieval &k &v &m1), &f |- c.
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
      modus aequans (Law2.conversion1.retrieval &k &v &m1), &c |- f.
      ipso (modus aequans (&passes (&k \product &v)), (&h &k &v &f)).
    }
    ipso (modus aequans &all, (List.Law.quantification.all.backward.specification &each)).
Qed.

End inclusion. (* Map.Ordered.Law.inclusion *)

(* The tree of [m] holds the pair of [k] and [v] exactly when [v] is the value at [k]. *)
(* Map.Ordered.Law.contained *)
#[local]
Lemma contained
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (k : K) (v : V) (m : T K V),
      (k \product v) \in (m \into Tree.Canonical (K \Product V) \into Tree.Binary (K \Product V))
      \Biconditional find k m = Some v.
Proof.
  intros K E R O V EV RV OV k v m.
  let proof c := Tree.Binary.Law.conversion.membership (&k \product &v)
    (&m \into Tree.Canonical (&K \Product &V) \into Tree.Binary (&K \Product &V)).
  let proof r := Biconditional.Law.symmetry (conversion1.retrieval &k &v &m).
  ipso (Biconditional.Law.transitivity &c &r).
Qed.

(* Two pairs of one map are in order, or equal, exactly when their keys are. *)
(* Map.Ordered.Law.lexical *)
#[local]
Lemma lexical
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (k : K) (v : V) (j : K) (w : V) (m : T K V),
      find k m = Some v -> find j m = Some w
      -> (Closure.Reflexive (Product.Precedes R RV) (k \product v) (j \product w)
          \Biconditional Closure.Reflexive R k j).
Proof.
  intros K E R O V EV RV OV k v j w m fk fj.
  unfold Closure.Reflexive in |- *.
  divide et impera.
  - intro d.
    match &d with | e | l end.
    + disj (congru \pi_1, &e), _.
    + unfold Product.Precedes in &l.
      match &l with | kj | same end.
      * disj _, &kj.
      * match &same with | kj _ end.
        disj &kj, _.
  - intro d.
    match &d with | kj | kj end.
    + leibniz &kj in &fk.
      leibniz &fk in &fj.
      let proof vw := Option.Law.some.injectivity &fj.
      leibniz
        -> &kj,
        -> &vw
        in |- *.
      disj (Identity.reflexivity _), _.
    + ipso (_ \disj (&kj \disj _)).
Qed.

(* Facts about [find] at a node of a tree ordered by its keys. *)
(* Map.Ordered.Law.node_left *)
#[local]
Lemma node_left
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (j : K) (l : Tree.Binary (K \Product V)) (b : K \Product V) (r : Tree.Binary (K \Product V)),
      R j (\pi_1 b)
      -> Map.Ordered.tree.find j (Tree.Binary.Node l b r) = Map.Ordered.tree.find j l.
Proof.
  intros K E R O V j l b r h.
  modus aequans (Ordered.Law.comparison.strict.specification &j (\pi_1 &b)), &h |- c.
  simpl.
  leibniz &c in |- *.
  quod idem est.
Qed.

(* Map.Ordered.Law.node_right *)
#[local]
Lemma node_right
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (j : K) (l : Tree.Binary (K \Product V)) (b : K \Product V) (r : Tree.Binary (K \Product V)),
      R (\pi_1 b) j
      -> Map.Ordered.tree.find j (Tree.Binary.Node l b r) = Map.Ordered.tree.find j r.
Proof.
  intros K E R O V j l b r h.
  modus aequans (Ordered.Law.comparison.strict.transposition.specification &j (\pi_1 &b)), &h |- c.
  simpl.
  leibniz &c in |- *.
  quod idem est.
Qed.

(* Map.Ordered.Law.node_root *)
#[local]
Lemma node_root
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (l : Tree.Binary (K \Product V)) (b : K \Product V) (r : Tree.Binary (K \Product V)),
      Map.Ordered.tree.find (\pi_1 b) (Tree.Binary.Node l b r) = Some (\pi_2 b).
Proof.
  intros K E R O V l b r.
  simpl.
  leibniz (Ordered.Law.comparison.reflexivity (\pi_1 &b)) in |- *.
  quod idem est.
Qed.

(* Map.Ordered.Law.key_left *)
#[local]
Lemma key_left
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (j : K) (w : V)
      (l : Tree.Binary (K \Product V)) (b : K \Product V) (r : Tree.Binary (K \Product V)),
      Tree.Bst.Ordered R (\pi_1 \map (Tree.Binary.Node l b r))
      -> Map.Ordered.tree.find j l = Some w -> R j (\pi_1 b).
Proof.
  intros K E R O V j w l b r o f.
  let proof o1 := &o.
  leibniz (Tree.Binary.Law.mapping.case.recurrence \pi_1 &l &b &r) in &o1.
  let proof o0 := simpl &o1.
  match &o0 with | al _ end.
  modus aequans (Tree.Binary.Law.quantification.all.specification _ _), &al |- below.
  let proof c := Law1.tree.membership &j &w &l &f.
  ipso (&below &j (Tree.Binary.Law.mapping.preservation.membership \pi_1 (&j \product &w) &l &c)).
Qed.

(* Map.Ordered.Law.key_right *)
#[local]
Lemma key_right
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (j : K) (w : V)
      (l : Tree.Binary (K \Product V)) (b : K \Product V) (r : Tree.Binary (K \Product V)),
      Tree.Bst.Ordered R (\pi_1 \map (Tree.Binary.Node l b r))
      -> Map.Ordered.tree.find j r = Some w -> R (\pi_1 b) j.
Proof.
  intros K E R O V j w l b r o f.
  let proof o1 := &o.
  leibniz (Tree.Binary.Law.mapping.case.recurrence \pi_1 &l &b &r) in &o1.
  let proof o0 := simpl &o1.
  match &o0 with | _ rest end.
  match &rest with | ar _ end.
  modus aequans (Tree.Binary.Law.quantification.all.specification _ _), &ar |- above.
  let proof c := Law1.tree.membership &j &w &r &f.
  ipso (&above &j (Tree.Binary.Law.mapping.preservation.membership \pi_1 (&j \product &w) &r &c)).
Qed.

(* Map.Ordered.Law.eta *)
#[local]
Lemma eta
  : \forall {K : \Universe} {V : \Universe} (p : K \Product V), p = ((\pi_1 p) \product (\pi_2 p)).
Proof.
  intros K V p.
  match &p with | introduction x y end.
  quod idem est.
Qed.

(* The loop of [tree.floor] answers what [tree.floor] answers, and [best] where [tree.floor]
 * finds nothing.
 *)
(* Map.Ordered.Law.floor_loop *)
#[local]
Lemma floor_loop
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (k : K) (t : Tree.Binary (K \Product V)) (best : Option (K \Product V)),
      (fix go (t : Tree.Binary (K \Product V)) (best : Option (K \Product V))
        : Option (K \Product V) :=
        match t with
        | Tree.Binary.Leaf       => best
        | Tree.Binary.Node l b r =>
            match (k <=> (\pi_1 b)) with
            | Comparison.Less    => go l best
            | Comparison.Equal   => Some b
            | Comparison.Greater => go r (Some b)
            end
        end)
        t best
      = match Map.Ordered.tree.floor k t with
        | None   => best
        | Some c => Some c
        end.
Proof.
  intros K E R O V k t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) end by Tree.Binary.induction;
    intro best; try? [quod idem est].
  apply \delta-reduction Map.Ordered.tree.floor to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  match (&k <=> (\pi_1 &b)) with | | | end.
  - leibniz
      -> (&IHl &best),
      -> (&IHl None)
      in |- *.
    match (Map.Ordered.tree.floor &k &l) with | None | Some c end; quod idem est.
  - quod idem est.
  - leibniz (&IHr (Some &b)) in |- *.
    match (Map.Ordered.tree.floor &k &r) with | None | Some c end; quod idem est.
Qed.

(* Map.Ordered.Law.floor_node *)
#[local]
Lemma floor_node
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (k : K) (l : Tree.Binary (K \Product V)) (b : K \Product V) (r : Tree.Binary (K \Product V)),
      Map.Ordered.tree.floor k (Tree.Binary.Node l b r)
      = match (k <=> (\pi_1 b)) with
        | Comparison.Less    => Map.Ordered.tree.floor k l
        | Comparison.Equal   => Some b
        | Comparison.Greater =>
            match Map.Ordered.tree.floor k r with
            | None   => Some b
            | Some c => Some c
            end
        end.
Proof.
  intros K E R O V k l b r.
  apply \delta-reduction Map.Ordered.tree.floor to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  match (&k <=> (\pi_1 &b)) with | | | end; try? [quod idem est].
  ipso (floor_loop &k &r (Some &b)).
Qed.

(* Map.Ordered.Law.floor_absence *)
#[local]
Lemma floor_absence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (k : K) (t : Tree.Binary (K \Product V)),
      Tree.Bst.Ordered R (\pi_1 \map t)
      -> (Map.Ordered.tree.floor k t = None
          \Biconditional (\forall (j : K) (w : V), Map.Ordered.tree.find j t = Some w -> R k j)).
Proof.
  intros K E R O V k t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) end by Tree.Binary.induction.
  - intro o.
    divide et impera.
    + intros n j w h.
      ex &h quodlibet.
    + intro h.
      quod idem est.
  - intro o.
    let proof o1 := &o.
    leibniz (Tree.Binary.Law.mapping.case.recurrence \pi_1 &l &b &r) in &o1.
    let proof o0 := simpl &o1.
    match &o0 with | al rest end.
    match &rest with | ar rest' end.
    match &rest' with | ol or end.
    let proof root := node_root &l &b &r.
    leibniz (floor_node &k &l &b &r) in |- *.
    match (&k <=> (\pi_1 &b)) with | Less | Equal | Greater end |- c.
    + modus aequans (Ordered.Law.comparison.strict.specification &k (\pi_1 &b)), &c |- kb.
      let proof ih := &IHl &ol.
      divide et impera.
      * intros n j w h.
        let proof hl := modus aequans &ih, &n.
        match (&j <=> (\pi_1 &b)) with | Less | Equal | Greater end |- d.
        -- modus aequans (Ordered.Law.comparison.strict.specification &j (\pi_1 &b)), &d |- jb.
           leibniz (node_left &j &l &b &r &jb) in &h.
           ipso (&hl &j &w &h).
        -- modus aequans (Ordered.Law.comparison.equality.specification &j (\pi_1 &b)), &d |- jb.
           leibniz &jb in |- *.
           ipso &kb.
        -- modus aequans (Ordered.Law.comparison.strict.transposition.specification &j (\pi_1 &b)),
             &d |- bj.
           ipso (Ordered.transitivity &k (\pi_1 &b) &j &kb &bj).
      * intro h.
        lemma inner
          : \forall (j : &K) (w : &V), Map.Ordered.tree.find j &l = Some w -> &R &k j.
        {
          intros j w f.
          let proof jb := key_left &j &w &l &b &r &o &f.
          leibniz (symm (node_left &j &l &b &r &jb)) in &f.
          ipso (&h &j &w &f).
        }
        ipso (modus aequans &ih, &inner).
    + modus aequans (Ordered.Law.comparison.equality.specification &k (\pi_1 &b)), &c |- kb.
      divide et impera.
      * intro n.
        ex &n quodlibet.
      * intro h.
        let proof x := &h (\pi_1 &b) (\pi_2 &b) &root.
        leibniz &kb in &x.
        ex (Ordered.irreflexivity _ &x) quodlibet.
    + modus aequans (Ordered.Law.comparison.strict.transposition.specification &k (\pi_1 &b)), &c
        |- bk.
      match (Map.Ordered.tree.floor &k &r) with | | e end.
      * divide et impera.
        -- intro n.
           ex &n quodlibet.
        -- intro h.
           let proof x := &h (\pi_1 &b) (\pi_2 &b) &root.
           ex (Order.Partial.Strict.Law.asymmetry _ _ &x &bk) quodlibet.
      * divide et impera.
        -- intro n.
           ex &n quodlibet.
        -- intro h.
           let proof x := &h (\pi_1 &b) (\pi_2 &b) &root.
           ex (Order.Partial.Strict.Law.asymmetry _ _ &x &bk) quodlibet.
Qed.

(* Map.Ordered.Law.floor_specification *)
#[local]
Lemma floor_specification
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (k : K) (t : Tree.Binary (K \Product V)),
      Tree.Bst.Ordered R (\pi_1 \map t)
      -> \forall (k' : K) (v : V),
          (Map.Ordered.tree.floor k t = Some (k' \product v)
           \Biconditional Map.Ordered.tree.find k' t = Some v
               \Conjunction Closure.Reflexive R k' k
               \Conjunction (\forall (j : K),
                               R k' j
                                  -> Closure.Reflexive R j k
                                  -> Map.Ordered.tree.find j t = None)).
Proof.
  intros K E R O V k t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) end by Tree.Binary.induction.
  - intros o k' v.
    divide et impera.
    + intro e.
      ex &e quodlibet.
    + intro h.
      match &h with | f _ end.
      ex &f quodlibet.
  - intros o k' v.
    let proof o1 := &o.
    leibniz (Tree.Binary.Law.mapping.case.recurrence \pi_1 &l &b &r) in &o1.
    let proof o0 := simpl &o1.
    match &o0 with | al rest end.
    match &rest with | ar rest' end.
    match &rest' with | ol or end.
    let proof root := node_root &l &b &r.
    leibniz (floor_node &k &l &b &r) in |- *.
    match (&k <=> (\pi_1 &b)) with | Less | Equal | Greater end |- c.
    + modus aequans (Ordered.Law.comparison.strict.specification &k (\pi_1 &b)), &c |- kb.
      lemma same
        : \forall (j : &K),
            Closure.Reflexive &R j &k
            -> Map.Ordered.tree.find j (Tree.Binary.Node &l &b &r) = Map.Ordered.tree.find j &l.
      {
        intros j d.
        lemma jb : &R j (\pi_1 &b).
        {
          match &d with | e | jk end.
          - leibniz &e in |- *.
            ipso &kb.
          - ipso (Ordered.transitivity &j &k (\pi_1 &b) &jk &kb).
        }
        ipso (node_left &j &l &b &r &jb).
      }
      let proof ih := &IHl &ol &k' &v.
      divide et impera.
      * intro e.
        match (modus aequans &ih, &e) with | f rest end.
        match &rest with | le gaps end.
        leibniz (symm (&same &k' &le)) in &f.
        lemma gaps'
          : \forall (j : &K),
              &R &k' j -> Closure.Reflexive &R j &k
              -> Map.Ordered.tree.find j (Tree.Binary.Node &l &b &r) = None.
        {
          intros j a d.
          leibniz (&same &j &d) in |- *.
          ipso (&gaps &j &a &d).
        }
        ipso (&f \conj (&le \conj &gaps')).
      * intro h.
        match &h with | f rest end.
        match &rest with | le gaps end.
        leibniz (&same &k' &le) in &f.
        lemma gaps'
          : \forall (j : &K),
              &R &k' j -> Closure.Reflexive &R j &k -> Map.Ordered.tree.find j &l = None.
        {
          intros j a d.
          leibniz (symm (&same &j &d)) in |- *.
          ipso (&gaps &j &a &d).
        }
        ipso (modus aequans &ih, (&f \conj (&le \conj &gaps'))).
    + modus aequans (Ordered.Law.comparison.equality.specification &k (\pi_1 &b)), &c |- kb.
      divide et impera.
      * intro e.
        let proof bkv := Option.Law.some.injectivity &e.
        let proof e1
          : \pi_1 &b = &k'
          := congru \pi_1, &bkv.
        let proof e2
          : \pi_2 &b = &v
          := congru \pi_2, &bkv.
        leibniz
          <- &e1,
          <- &e2
          in |- *.
        lemma gaps
          : \forall (j : &K),
              &R (\pi_1 &b) j -> Closure.Reflexive &R j &k
              -> Map.Ordered.tree.find j (Tree.Binary.Node &l &b &r) = None.
        {
          intros j a d.
          leibniz &kb in &d.
          match &d with | jk | jb end.
          - leibniz &jk in &a.
            ex (Ordered.irreflexivity _ &a) quodlibet.
          - ex (Order.Partial.Strict.Law.asymmetry _ _ &a &jb) quodlibet.
        }
        ipso (&root \conj (((symm &kb) \disj _) \conj &gaps)).
      * intro h.
        match &h with | f rest end.
        match &rest with | le gaps end.
        match &le with | kk | kk end.
        -- leibniz &kb in &kk.
           leibniz &kk in &f |- *.
           leibniz &root in &f.
           let proof bv := Option.Law.some.injectivity &f.
           leibniz (symm &bv) in |- *.
           ipso (congru Some, (eta &b)).
        -- let proof g := &gaps &k &kk ((Identity.reflexivity _) \disj _).
           leibniz &kb in &g.
           leibniz &root in &g.
           ex &g quodlibet.
    + modus aequans (Ordered.Law.comparison.strict.transposition.specification &k (\pi_1 &b)), &c
        |- bk.
      let proof abs := floor_absence &k &r &or.
      match (Map.Ordered.tree.floor &k &r) with | | e end |- fr.
      * let proof above := modus aequans &abs, (Identity.reflexivity None).
        divide et impera.
        -- intro e.
           let proof bkv := Option.Law.some.injectivity &e.
           let proof e1
             : \pi_1 &b = &k'
             := congru \pi_1, &bkv.
           let proof e2
             : \pi_2 &b = &v
             := congru \pi_2, &bkv.
           leibniz
             <- &e1,
             <- &e2
             in |- *.
           lemma gaps
             : \forall (j : &K),
                 &R (\pi_1 &b) j -> Closure.Reflexive &R j &k
                 -> Map.Ordered.tree.find j (Tree.Binary.Node &l &b &r) = None.
           {
             intros j a d.
             leibniz (node_right &j &l &b &r &a) in |- *.
             match (Map.Ordered.tree.find &j &r) with | | w end |- g.
             - quod idem est.
             - let proof kj := &above &j &w &g.
               match &d with | jk' | jk end.
               + leibniz &jk' in &kj.
                 ex (Ordered.irreflexivity _ &kj) quodlibet.
               + ex (Order.Partial.Strict.Law.asymmetry _ _ &jk &kj) quodlibet.
           }
           ipso (&root \conj ((_ \disj &bk) \conj &gaps)).
        -- intro h.
           match &h with | f rest end.
           match &rest with | le gaps end.
           match (&k' <=> (\pi_1 &b)) with | Less | Equal | Greater end |- d.
           ++ modus aequans (Ordered.Law.comparison.strict.specification &k' (\pi_1 &b)), &d |- kb'.
              let proof g := &gaps (\pi_1 &b) &kb' (_ \disj &bk).
              leibniz &root in &g.
              ex &g quodlibet.
           ++ modus aequans (Ordered.Law.comparison.equality.specification &k' (\pi_1 &b)),
              &d |- kb'.
              leibniz &kb' in &f |- *.
              leibniz &root in &f.
              let proof bv := Option.Law.some.injectivity &f.
              leibniz (symm &bv) in |- *.
              ipso (congru Some, (eta &b)).
           ++ modus aequans
                (Ordered.Law.comparison.strict.transposition.specification &k' (\pi_1 &b)), &d
                  |- bk'.
              leibniz (node_right &k' &l &b &r &bk') in &f.
              let proof kk := &above &k' &v &f.
              match &le with | x | x end.
              ** leibniz &x in &kk.
                 ex (Ordered.irreflexivity _ &kk) quodlibet.
              ** ex (Order.Partial.Strict.Law.asymmetry _ _ &x &kk) quodlibet.
      * let proof ih := &IHr &or &k' &v.
        let proof ihc := &IHr &or (\pi_1 &e) (\pi_2 &e).
        match (modus aequans &ihc, (congru Some, (eta &e))) with | fc rest end.
        match &rest with | cle cgaps end.
        let proof bc := key_right (\pi_1 &e) (\pi_2 &e) &l &b &r &o &fc.
        divide et impera.
        -- intro x.
           match (modus aequans &ih, &x) with | f rest end.
           match &rest with | le gaps end.
           let proof bk' := key_right &k' &v &l &b &r &o &f.
           leibniz (symm (node_right &k' &l &b &r &bk')) in &f.
           lemma gaps'
             : \forall (j : &K),
                 &R &k' j -> Closure.Reflexive &R j &k
                 -> Map.Ordered.tree.find j (Tree.Binary.Node &l &b &r) = None.
           {
             intros j a d.
             let proof bj := Ordered.transitivity (\pi_1 &b) &k' &j &bk' &a.
             leibniz (node_right &j &l &b &r &bj) in |- *.
             ipso (&gaps &j &a &d).
           }
           ipso (&f \conj (&le \conj &gaps')).
        -- intro h.
           match &h with | f rest end.
           match &rest with | le gaps end.
           match (&k' <=> (\pi_1 &b)) with | Less | Equal | Greater end |- d.
           ++ modus aequans (Ordered.Law.comparison.strict.specification &k' (\pi_1 &b)), &d |- kb'.
              let proof g := &gaps (\pi_1 &b) &kb' (_ \disj &bk).
              leibniz &root in &g.
              ex &g quodlibet.
           ++ modus aequans (Ordered.Law.comparison.equality.specification &k' (\pi_1 &b)),
              &d |- kb'.
              let proof kc := &bc.
              leibniz (symm &kb') in &kc.
              let proof g := &gaps (\pi_1 &e) &kc &cle.
              leibniz (node_right (\pi_1 &e) &l &b &r &bc) in &g.
              leibniz &fc in &g.
              ex &g quodlibet.
           ++ modus aequans
                (Ordered.Law.comparison.strict.transposition.specification &k' (\pi_1 &b)), &d
                  |- bk'.
              leibniz (node_right &k' &l &b &r &bk') in &f.
              lemma gaps'
                : \forall (j : &K),
                    &R &k' j -> Closure.Reflexive &R j &k -> Map.Ordered.tree.find j &r = None.
              {
                intros j a jk.
                let proof bj := Ordered.transitivity (\pi_1 &b) &k' &j &bk' &a.
                leibniz (symm (node_right &j &l &b &r &bj)) in |- *.
                ipso (&gaps &j &a &jk).
              }
              ipso (modus aequans &ih, (&f \conj (&le \conj &gaps'))).
Qed.

Module floor. (* Map.Ordered.Law.floor *)

Module absence. (* Map.Ordered.Law.floor.absence *)

(* Map.Ordered.Law.floor.absence.specification *)
Theorem specification
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (k : K) (m : T K V),
      floor k m = None \Biconditional (\forall (j : K) (w : V), find j m = Some w -> R k j).
Proof.
  intros K E R O V EV RV OV k m.
  match &m with | introduction t q end.
  ipso (floor_absence &k _ (Law1.assertion.search _ &q)).
Qed.

End absence. (* Map.Ordered.Law.floor.absence *)

(* Map.Ordered.Law.floor.specification *)
Theorem specification
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (k : K) (k' : K) (v : V) (m : T K V),
      floor k m = Some (k' \product v)
      \Biconditional find k' m = Some v
          \Conjunction Closure.Reflexive R k' k
          \Conjunction (\forall (j : K), R k' j -> Closure.Reflexive R j k -> find j m = None).
Proof.
  intros K E R O V EV RV OV k k' v m.
  match &m with | introduction t q end.
  ipso (floor_specification &k _ (Law1.assertion.search _ &q) &k' &v).
Qed.

End floor. (* Map.Ordered.Law.floor *)

(* The loop of [tree.ceiling] answers what [tree.ceiling] answers, and [best] where
 * [tree.ceiling] finds nothing.
 *)
(* Map.Ordered.Law.ceiling_loop *)
#[local]
Lemma ceiling_loop
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (k : K) (t : Tree.Binary (K \Product V)) (best : Option (K \Product V)),
      (fix go (t : Tree.Binary (K \Product V)) (best : Option (K \Product V))
        : Option (K \Product V) :=
        match t with
        | Tree.Binary.Leaf       => best
        | Tree.Binary.Node l b r =>
            match (k <=> (\pi_1 b)) with
            | Comparison.Less    => go l (Some b)
            | Comparison.Equal   => Some b
            | Comparison.Greater => go r best
            end
        end)
        t best
      = match Map.Ordered.tree.ceiling k t with
        | None   => best
        | Some c => Some c
        end.
Proof.
  intros K E R O V k t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) end by Tree.Binary.induction;
    intro best; try? [quod idem est].
  apply \delta-reduction Map.Ordered.tree.ceiling to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  match (&k <=> (\pi_1 &b)) with | | | end.
  - leibniz (&IHl (Some &b)) in |- *.
    match (Map.Ordered.tree.ceiling &k &l) with | None | Some c end; quod idem est.
  - quod idem est.
  - leibniz
      -> (&IHr &best),
      -> (&IHr None)
      in |- *.
    match (Map.Ordered.tree.ceiling &k &r) with | None | Some c end; quod idem est.
Qed.

(* Map.Ordered.Law.ceiling_node *)
#[local]
Lemma ceiling_node
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (k : K) (l : Tree.Binary (K \Product V)) (b : K \Product V) (r : Tree.Binary (K \Product V)),
      Map.Ordered.tree.ceiling k (Tree.Binary.Node l b r)
      = match (k <=> (\pi_1 b)) with
        | Comparison.Less    =>
            match Map.Ordered.tree.ceiling k l with
            | None   => Some b
            | Some c => Some c
            end
        | Comparison.Equal   => Some b
        | Comparison.Greater => Map.Ordered.tree.ceiling k r
        end.
Proof.
  intros K E R O V k l b r.
  apply \delta-reduction Map.Ordered.tree.ceiling to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  match (&k <=> (\pi_1 &b)) with | | | end; try? [quod idem est].
  ipso (ceiling_loop &k &l (Some &b)).
Qed.

(* Map.Ordered.Law.ceiling_absence *)
#[local]
Lemma ceiling_absence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (k : K) (t : Tree.Binary (K \Product V)),
      Tree.Bst.Ordered R (\pi_1 \map t)
      -> (Map.Ordered.tree.ceiling k t = None
          \Biconditional (\forall (j : K) (w : V), Map.Ordered.tree.find j t = Some w -> R j k)).
Proof.
  intros K E R O V k t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) end by Tree.Binary.induction.
  - intro o.
    divide et impera.
    + intros n j w h.
      ex &h quodlibet.
    + intro h.
      quod idem est.
  - intro o.
    let proof o1 := &o.
    leibniz (Tree.Binary.Law.mapping.case.recurrence \pi_1 &l &b &r) in &o1.
    let proof o0 := simpl &o1.
    match &o0 with | al rest end.
    match &rest with | ar rest' end.
    match &rest' with | ol or end.
    let proof root := node_root &l &b &r.
    leibniz (ceiling_node &k &l &b &r) in |- *.
    match (&k <=> (\pi_1 &b)) with | Less | Equal | Greater end |- c.
    + modus aequans (Ordered.Law.comparison.strict.specification &k (\pi_1 &b)), &c |- kb.
      match (Map.Ordered.tree.ceiling &k &l) with | | x end.
      * divide et impera.
        -- intro n.
           ex &n quodlibet.
        -- intro h.
           let proof y := &h (\pi_1 &b) (\pi_2 &b) &root.
           ex (Order.Partial.Strict.Law.asymmetry _ _ &y &kb) quodlibet.
      * divide et impera.
        -- intro n.
           ex &n quodlibet.
        -- intro h.
           let proof y := &h (\pi_1 &b) (\pi_2 &b) &root.
           ex (Order.Partial.Strict.Law.asymmetry _ _ &y &kb) quodlibet.
    + modus aequans (Ordered.Law.comparison.equality.specification &k (\pi_1 &b)), &c |- kb.
      divide et impera.
      * intro n.
        ex &n quodlibet.
      * intro h.
        let proof y := &h (\pi_1 &b) (\pi_2 &b) &root.
        leibniz &kb in &y.
        ex (Ordered.irreflexivity _ &y) quodlibet.
    + modus aequans (Ordered.Law.comparison.strict.transposition.specification &k (\pi_1 &b)), &c
        |- bk.
      let proof ih := &IHr &or.
      divide et impera.
      * intros n j w h.
        let proof hr := modus aequans &ih, &n.
        match (&j <=> (\pi_1 &b)) with | Less | Equal | Greater end |- d.
        -- modus aequans (Ordered.Law.comparison.strict.specification &j (\pi_1 &b)), &d |- jb.
           ipso (Ordered.transitivity &j (\pi_1 &b) &k &jb &bk).
        -- modus aequans (Ordered.Law.comparison.equality.specification &j (\pi_1 &b)), &d |- jb.
           leibniz &jb in |- *.
           ipso &bk.
        -- modus aequans (Ordered.Law.comparison.strict.transposition.specification &j (\pi_1 &b)),
             &d |- bj.
           leibniz (node_right &j &l &b &r &bj) in &h.
           ipso (&hr &j &w &h).
      * intro h.
        lemma inner
          : \forall (j : &K) (w : &V), Map.Ordered.tree.find j &r = Some w -> &R j &k.
        {
          intros j w f.
          let proof bj := key_right &j &w &l &b &r &o &f.
          leibniz (symm (node_right &j &l &b &r &bj)) in &f.
          ipso (&h &j &w &f).
        }
        ipso (modus aequans &ih, &inner).
Qed.

(* Map.Ordered.Law.ceiling_specification *)
#[local]
Lemma ceiling_specification
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
      (k : K) (t : Tree.Binary (K \Product V)),
      Tree.Bst.Ordered R (\pi_1 \map t)
      -> \forall (k' : K) (v : V),
          (Map.Ordered.tree.ceiling k t = Some (k' \product v)
           \Biconditional Map.Ordered.tree.find k' t = Some v
               \Conjunction Closure.Reflexive R k k'
               \Conjunction (\forall (j : K),
                               R j k'
                                  -> Closure.Reflexive R k j
                                  -> Map.Ordered.tree.find j t = None)).
Proof.
  intros K E R O V k t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) end by Tree.Binary.induction.
  - intros o k' v.
    divide et impera.
    + intro x.
      ex &x quodlibet.
    + intro h.
      match &h with | f _ end.
      ex &f quodlibet.
  - intros o k' v.
    let proof o1 := &o.
    leibniz (Tree.Binary.Law.mapping.case.recurrence \pi_1 &l &b &r) in &o1.
    let proof o0 := simpl &o1.
    match &o0 with | al rest end.
    match &rest with | ar rest' end.
    match &rest' with | ol or end.
    let proof root := node_root &l &b &r.
    leibniz (ceiling_node &k &l &b &r) in |- *.
    match (&k <=> (\pi_1 &b)) with | Less | Equal | Greater end |- c.
    + modus aequans (Ordered.Law.comparison.strict.specification &k (\pi_1 &b)), &c |- kb.
      let proof abs := ceiling_absence &k &l &ol.
      match (Map.Ordered.tree.ceiling &k &l) with | | x end |- fl.
      * let proof below := modus aequans &abs, (Identity.reflexivity None).
        divide et impera.
        -- intro y.
           let proof bkv := Option.Law.some.injectivity &y.
           let proof e1
             : \pi_1 &b = &k'
             := congru \pi_1, &bkv.
           let proof e2
             : \pi_2 &b = &v
             := congru \pi_2, &bkv.
           leibniz
             <- &e1,
             <- &e2
             in |- *.
           lemma gaps
             : \forall (j : &K),
                 &R j (\pi_1 &b) -> Closure.Reflexive &R &k j
                 -> Map.Ordered.tree.find j (Tree.Binary.Node &l &b &r) = None.
           {
             intros j a d.
             leibniz (node_left &j &l &b &r &a) in |- *.
             match (Map.Ordered.tree.find &j &l) with | | w end |- g.
             - quod idem est.
             - let proof jk := &below &j &w &g.
               match &d with | kj' | kj end.
               + leibniz &kj' in &jk.
                 ex (Ordered.irreflexivity _ &jk) quodlibet.
               + ex (Order.Partial.Strict.Law.asymmetry _ _ &kj &jk) quodlibet.
           }
           ipso (&root \conj ((_ \disj &kb) \conj &gaps)).
        -- intro h.
           match &h with | f rest end.
           match &rest with | le gaps end.
           match (&k' <=> (\pi_1 &b)) with | Less | Equal | Greater end |- d.
           ++ modus aequans (Ordered.Law.comparison.strict.specification &k' (\pi_1 &b)), &d |- kb'.
              leibniz (node_left &k' &l &b &r &kb') in &f.
              let proof kk := &below &k' &v &f.
              match &le with | z | z end.
              ** leibniz &z in &kk.
                 ex (Ordered.irreflexivity _ &kk) quodlibet.
              ** ex (Order.Partial.Strict.Law.asymmetry _ _ &z &kk) quodlibet.
           ++ modus aequans (Ordered.Law.comparison.equality.specification &k' (\pi_1 &b)),
              &d |- kb'.
              leibniz &kb' in &f |- *.
              leibniz &root in &f.
              let proof bv := Option.Law.some.injectivity &f.
              leibniz (symm &bv) in |- *.
              ipso (congru Some, (eta &b)).
           ++ modus aequans
                (Ordered.Law.comparison.strict.transposition.specification &k' (\pi_1 &b)), &d
                  |- bk'.
              let proof g := &gaps (\pi_1 &b) &bk' (_ \disj &kb).
              leibniz &root in &g.
              ex &g quodlibet.
      * let proof ih := &IHl &ol &k' &v.
        let proof ihc := &IHl &ol (\pi_1 &x) (\pi_2 &x).
        match (modus aequans &ihc, (congru Some, (eta &x))) with | fc rest end.
        match &rest with | cle cgaps end.
        let proof cb := key_left (\pi_1 &x) (\pi_2 &x) &l &b &r &o &fc.
        divide et impera.
        -- intro y.
           match (modus aequans &ih, &y) with | f rest end.
           match &rest with | le gaps end.
           let proof kb' := key_left &k' &v &l &b &r &o &f.
           leibniz (symm (node_left &k' &l &b &r &kb')) in &f.
           lemma gaps'
             : \forall (j : &K),
                 &R j &k' -> Closure.Reflexive &R &k j
                 -> Map.Ordered.tree.find j (Tree.Binary.Node &l &b &r) = None.
           {
             intros j a d.
             let proof jb := Ordered.transitivity &j &k' (\pi_1 &b) &a &kb'.
             leibniz (node_left &j &l &b &r &jb) in |- *.
             ipso (&gaps &j &a &d).
           }
           ipso (&f \conj (&le \conj &gaps')).
        -- intro h.
           match &h with | f rest end.
           match &rest with | le gaps end.
           match (&k' <=> (\pi_1 &b)) with | Less | Equal | Greater end |- d.
           ++ modus aequans (Ordered.Law.comparison.strict.specification &k' (\pi_1 &b)), &d |- kb'.
              leibniz (node_left &k' &l &b &r &kb') in &f.
              lemma gaps'
                : \forall (j : &K),
                    &R j &k' -> Closure.Reflexive &R &k j -> Map.Ordered.tree.find j &l = None.
              {
                intros j a kj.
                let proof jb := Ordered.transitivity &j &k' (\pi_1 &b) &a &kb'.
                leibniz (symm (node_left &j &l &b &r &jb)) in |- *.
                ipso (&gaps &j &a &kj).
              }
              ipso (modus aequans &ih, (&f \conj (&le \conj &gaps'))).
           ++ modus aequans (Ordered.Law.comparison.equality.specification &k' (\pi_1 &b)),
              &d |- kb'.
              let proof ck := &cb.
              leibniz (symm &kb') in &ck.
              let proof g := &gaps (\pi_1 &x) &ck &cle.
              leibniz (node_left (\pi_1 &x) &l &b &r &cb) in &g.
              leibniz &fc in &g.
              ex &g quodlibet.
           ++ modus aequans
                (Ordered.Law.comparison.strict.transposition.specification &k' (\pi_1 &b)), &d
                  |- bk'.
              let proof g := &gaps (\pi_1 &b) &bk' (_ \disj &kb).
              leibniz &root in &g.
              ex &g quodlibet.
    + modus aequans (Ordered.Law.comparison.equality.specification &k (\pi_1 &b)), &c |- kb.
      divide et impera.
      * intro y.
        let proof bkv := Option.Law.some.injectivity &y.
        let proof e1
          : \pi_1 &b = &k'
          := congru \pi_1, &bkv.
        let proof e2
          : \pi_2 &b = &v
          := congru \pi_2, &bkv.
        leibniz
          <- &e1,
          <- &e2
          in |- *.
        lemma gaps
          : \forall (j : &K),
              &R j (\pi_1 &b) -> Closure.Reflexive &R &k j
              -> Map.Ordered.tree.find j (Tree.Binary.Node &l &b &r) = None.
        {
          intros j a d.
          leibniz &kb in &d.
          match &d with | jk | bj end.
          - leibniz (symm &jk) in &a.
            ex (Ordered.irreflexivity _ &a) quodlibet.
          - ex (Order.Partial.Strict.Law.asymmetry _ _ &a &bj) quodlibet.
        }
        ipso (&root \conj ((&kb \disj _) \conj &gaps)).
      * intro h.
        match &h with | f rest end.
        match &rest with | le gaps end.
        match &le with | kk | kk end.
        -- leibniz &kb in &kk.
           leibniz (symm &kk) in &f |- *.
           leibniz &root in &f.
           let proof bv := Option.Law.some.injectivity &f.
           leibniz (symm &bv) in |- *.
           ipso (congru Some, (eta &b)).
        -- let proof g := &gaps &k &kk ((Identity.reflexivity _) \disj _).
           leibniz &kb in &g.
           leibniz &root in &g.
           ex &g quodlibet.
    + modus aequans (Ordered.Law.comparison.strict.transposition.specification &k (\pi_1 &b)), &c
        |- bk.
      lemma same
        : \forall (j : &K),
            Closure.Reflexive &R &k j
            -> Map.Ordered.tree.find j (Tree.Binary.Node &l &b &r) = Map.Ordered.tree.find j &r.
      {
        intros j d.
        lemma bj : &R (\pi_1 &b) j.
        {
          match &d with | e | kj end.
          - leibniz (symm &e) in |- *.
            ipso &bk.
          - ipso (Ordered.transitivity (\pi_1 &b) &k &j &bk &kj).
        }
        ipso (node_right &j &l &b &r &bj).
      }
      let proof ih := &IHr &or &k' &v.
      divide et impera.
      * intro y.
        match (modus aequans &ih, &y) with | f rest end.
        match &rest with | le gaps end.
        leibniz (symm (&same &k' &le)) in &f.
        lemma gaps'
          : \forall (j : &K),
              &R j &k' -> Closure.Reflexive &R &k j
              -> Map.Ordered.tree.find j (Tree.Binary.Node &l &b &r) = None.
        {
          intros j a d.
          leibniz (&same &j &d) in |- *.
          ipso (&gaps &j &a &d).
        }
        ipso (&f \conj (&le \conj &gaps')).
      * intro h.
        match &h with | f rest end.
        match &rest with | le gaps end.
        leibniz (&same &k' &le) in &f.
        lemma gaps'
          : \forall (j : &K),
              &R j &k' -> Closure.Reflexive &R &k j -> Map.Ordered.tree.find j &r = None.
        {
          intros j a d.
          leibniz (symm (&same &j &d)) in |- *.
          ipso (&gaps &j &a &d).
        }
        ipso (modus aequans &ih, (&f \conj (&le \conj &gaps'))).
Qed.

Module ceiling. (* Map.Ordered.Law.ceiling *)

Module absence. (* Map.Ordered.Law.ceiling.absence *)

(* Map.Ordered.Law.ceiling.absence.specification *)
Theorem specification
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (k : K) (m : T K V),
      ceiling k m = None \Biconditional (\forall (j : K) (w : V), find j m = Some w -> R j k).
Proof.
  intros K E R O V EV RV OV k m.
  match &m with | introduction t q end.
  ipso (ceiling_absence &k _ (Law1.assertion.search _ &q)).
Qed.

End absence. (* Map.Ordered.Law.ceiling.absence *)

(* Map.Ordered.Law.ceiling.specification *)
Theorem specification
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (k : K) (k' : K) (v : V) (m : T K V),
      ceiling k m = Some (k' \product v)
      \Biconditional find k' m = Some v
          \Conjunction Closure.Reflexive R k k'
          \Conjunction (\forall (j : K), R j k' -> Closure.Reflexive R k j -> find j m = None).
Proof.
  intros K E R O V EV RV OV k k' v m.
  match &m with | introduction t q end.
  ipso (ceiling_specification &k _ (Law1.assertion.search _ &q) &k' &v).
Qed.

End ceiling. (* Map.Ordered.Law.ceiling *)

Module minimum. (* Map.Ordered.Law.minimum *)

Module absence. (* Map.Ordered.Law.minimum.absence *)

(* Map.Ordered.Law.minimum.absence.specification *)
Theorem specification
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (m : T K V),
      minimum m = None \Biconditional (\forall (k : K), find k m = None).
Proof.
  intros K E R O V EV RV OV m.
  let proof b := Tree.Bst.Law.minimum.absence.specification
    (&m \into Tree.Canonical (&K \Product &V) \into Tree.Binary (&K \Product &V)).
  divide et impera.
  - intros n k.
    let proof none := modus aequans &b, &n.
    match (find &k &m) with | | v end |- f.
    + quod idem est.
    + ex (&none (&k \product &v) (modus aequans (contained &k &v &m), &f)) quodlibet.
  - intro h.
    lemma empty
      : \forall (a : &K \Product &V),
          a \notin (&m \into Tree.Canonical (&K \Product &V) \into Tree.Binary (&K \Product &V)).
    {
      intros a c.
      match &a with | introduction k v end.
      let proof f := modus aequans (contained &k &v &m), &c.
      leibniz (&h &k) in &f.
      ex &f quodlibet.
    }
    ipso (modus aequans &b, &empty).
Qed.

End absence. (* Map.Ordered.Law.minimum.absence *)

(* Map.Ordered.Law.minimum.specification *)
Theorem specification
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (k : K) (v : V) (m : T K V),
      minimum m = Some (k \product v)
      \Biconditional find k m = Some v
          \Conjunction (\forall (j : K) (w : V), find j m = Some w -> Closure.Reflexive R k j).
Proof.
  intros K E R O V EV RV OV k v m.
  let proof b := Tree.Bst.Law.minimum.specification (&k \product &v)
    (&m \into Tree.Canonical (&K \Product &V) \into Tree.Binary (&K \Product &V))
    (Tree.Canonical.Law.conversion.order (&m \into Tree.Canonical (&K \Product &V))).
  divide et impera.
  - intro e.
    match (modus aequans &b, &e) with | c least end.
    let proof fk := modus aequans (contained &k &v &m), &c.
    lemma keys
      : \forall (j : &K) (w : &V), find j &m = Some w -> Closure.Reflexive &R &k j.
    {
      intros j w fj.
      let proof cj := modus aequans (contained &j &w &m), &fj.
      ipso (modus aequans (lexical &k &v &j &w &m &fk &fj), (&least (&j \product &w) &cj)).
    }
    conj &fk, &keys.
  - intro h.
    match &h with | fk least end.
    lemma pairs
      : \forall (p : &K \Product &V),
          p \in (&m \into Tree.Canonical (&K \Product &V) \into Tree.Binary (&K \Product &V))
          -> Closure.Reflexive (Product.Precedes &R &RV) (&k \product &v) p.
    {
      intros p c.
      match &p with | introduction j w end.
      let proof fj := modus aequans (contained &j &w &m), &c.
      ipso (modus aequans (lexical &k &v &j &w &m &fk &fj), (&least &j &w &fj)).
    }
    ipso (modus aequans &b, ((modus aequans (contained &k &v &m), &fk) \conj &pairs)).
Qed.

End minimum. (* Map.Ordered.Law.minimum *)

Module maximum. (* Map.Ordered.Law.maximum *)

Module absence. (* Map.Ordered.Law.maximum.absence *)

(* Map.Ordered.Law.maximum.absence.specification *)
Theorem specification
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (m : T K V),
      maximum m = None \Biconditional (\forall (k : K), find k m = None).
Proof.
  intros K E R O V EV RV OV m.
  let proof b := Tree.Bst.Law.maximum.absence.specification
    (&m \into Tree.Canonical (&K \Product &V) \into Tree.Binary (&K \Product &V)).
  divide et impera.
  - intros n k.
    let proof none := modus aequans &b, &n.
    match (find &k &m) with | | v end |- f.
    + quod idem est.
    + ex (&none (&k \product &v) (modus aequans (contained &k &v &m), &f)) quodlibet.
  - intro h.
    lemma empty
      : \forall (a : &K \Product &V),
          a \notin (&m \into Tree.Canonical (&K \Product &V) \into Tree.Binary (&K \Product &V)).
    {
      intros a c.
      match &a with | introduction k v end.
      let proof f := modus aequans (contained &k &v &m), &c.
      leibniz (&h &k) in &f.
      ex &f quodlibet.
    }
    ipso (modus aequans &b, &empty).
Qed.

End absence. (* Map.Ordered.Law.maximum.absence *)

(* Map.Ordered.Law.maximum.specification *)
Theorem specification
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (k : K) (v : V) (m : T K V),
      maximum m = Some (k \product v)
      \Biconditional find k m = Some v
          \Conjunction (\forall (j : K) (w : V), find j m = Some w -> Closure.Reflexive R j k).
Proof.
  intros K E R O V EV RV OV k v m.
  let proof b := Tree.Bst.Law.maximum.specification (&k \product &v)
    (&m \into Tree.Canonical (&K \Product &V) \into Tree.Binary (&K \Product &V))
    (Tree.Canonical.Law.conversion.order (&m \into Tree.Canonical (&K \Product &V))).
  divide et impera.
  - intro e.
    match (modus aequans &b, &e) with | c greatest end.
    let proof fk := modus aequans (contained &k &v &m), &c.
    lemma keys
      : \forall (j : &K) (w : &V), find j &m = Some w -> Closure.Reflexive &R j &k.
    {
      intros j w fj.
      let proof cj := modus aequans (contained &j &w &m), &fj.
      ipso (modus aequans (lexical &j &w &k &v &m &fj &fk), (&greatest (&j \product &w) &cj)).
    }
    conj &fk, &keys.
  - intro h.
    match &h with | fk greatest end.
    lemma pairs
      : \forall (p : &K \Product &V),
          p \in (&m \into Tree.Canonical (&K \Product &V) \into Tree.Binary (&K \Product &V))
          -> Closure.Reflexive (Product.Precedes &R &RV) p (&k \product &v).
    {
      intros p c.
      match &p with | introduction j w end.
      let proof fj := modus aequans (contained &j &w &m), &c.
      ipso (modus aequans (lexical &j &w &k &v &m &fj &fk), (&greatest &j &w &fj)).
    }
    ipso (modus aequans &b, ((modus aequans (contained &k &v &m), &fk) \conj &pairs)).
Qed.

End maximum. (* Map.Ordered.Law.maximum *)

Module iteration. (* Map.Ordered.Law.iteration *)

(* Map.Ordered.Law.iteration.specification *)
Theorem specification
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      (m : T K V),
      List.collect (Iterable.seed m) = m \into \List[K \Product V].
Proof.
  intros K E R O V EV RV OV m.
  ipso (List.Law.collection.identity (&m \into \List[&K \Product &V])).
Qed.

End iteration. (* Map.Ordered.Law.iteration *)

End Law2. (* Map.Ordered.Law *)

Module Law := Law1 <+ Law2. (* Map.Ordered.Law *)

End Ordered. (* Map.Ordered *)

#[export]
Abbreviation Ordered := Ordered.T.

End Map. (* Map *)

Export (notations) Map.Ordered.

#[export]
Existing Instance Map.Ordered.Map_Ordered_into_tree_canonical.

#[export]
Existing Instance Map.Ordered.Map_Ordered_into_list.

#[export]
Existing Instance Map.Ordered.List_into_map_ordered.

#[export]
Existing Instance Map.Ordered.Map_Ordered_iterable.

#[export]
Existing Instance Map.Ordered.Map_Ordered_sized.

#[export]
Existing Instance Map.Ordered.Map_Ordered_inclusion.

#[export]
Existing Instance Map.Ordered.Map_Ordered_emptiable.

(* Two maps are equal exactly when they hold the same pairs, which [==] decides. *)
#[export]
Instance Map_Ordered_comparable
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV},
      Comparable (Map.Ordered K V) :=
  \fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R)
    (V : \Universe) (EV : Comparable V) (RV : V -> V -> \Prop) (OV : Ordered RV) .
    ({| Setoid.Decidable.equal_to := @Map.Ordered.equal_to K E R O V EV RV OV
      ; Setoid.Decidable.reflection := @Map.Ordered.Law.equality.reflection K E R O V EV RV OV |}).

#[export]
Instance Map_Ordered_hash
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      {XK : Hash K} {XV : Hash V},
      Hash (Map.Ordered K V) :=
  \fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R)
    (V : \Universe) (EV : Comparable V) (RV : V -> V -> \Prop) (OV : Ordered RV)
    (XK : Hash K) (XV : Hash V) .
    ({| Hash.absorb :=
          \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . Map.Ordered.hash.absorb |}).

(* Maps are ordered by their pairs in order, lexicographically. *)
#[export]
Instance Map_Ordered_ordered
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV},
      Ordered (@Map.Ordered.Precedes K E R O V EV RV OV) :=
  \fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R)
    (V : \Universe) (EV : Comparable V) (RV : V -> V -> \Prop) (OV : Ordered RV) .
    ({| Ordered.precedes      := @Map.Ordered.precedes K E R O V EV RV OV
      ; Ordered.reflection    := Map.Ordered.Law.order.strict.reflection
      ; Ordered.irreflexivity := Map.Ordered.Law.order.strict.irreflexivity
      ; Ordered.transitivity  := Map.Ordered.Law.order.strict.transitivity
      ; Ordered.trichotomy    := Map.Ordered.Law.order.strict.trichotomy |}).

(* A map contains its keys. *)
#[export]
Existing Instance Map.Ordered.Map_Ordered_container.

(* One map is below another when its pairs are pairs of the other: a submap. *)
#[export]
Instance Map_Ordered_included_partial_order
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV},
      Order.Partial ((\included_in) : Map.Ordered K V -> Map.Ordered K V -> \Prop) :=
  \fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R)
    (V : \Universe) (EV : Comparable V) (RV : V -> V -> \Prop) (OV : Ordered RV) .
    ({| Order.Partial.pre_order :=
          {| Order.Pre.reflexivity :=
              {| Reflexive.reflexivity := Map.Ordered.Law.inclusion.reflexivity |}
          ; Order.Pre.transitivity :=
              {| Transitive.transitivity := Map.Ordered.Law.inclusion.transitivity |} |}
      ; Order.Partial.antisymmetry :=
          {| Antisymmetric.antisymmetry := Map.Ordered.Law.inclusion.antisymmetry |} |}).

(* The union by an associative [f] is a monoid, with the empty map as its identity. *)
#[export]
Instance Map_Ordered_union_monoid
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      {f : V -> V -> V} {S : Semi.Group f},
      Monoid (@Map.Ordered.union K E R O V EV RV OV f) \empty :=
  \fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R)
    (V : \Universe) (EV : Comparable V) (RV : V -> V -> \Prop) (OV : Ordered RV)
    (f : V -> V -> V) (S : Semi.Group f) .
    ({| Monoid.semi_group :=
          {| Semi.Group.associativity :=
              {| Associative.associativity := Map.Ordered.Law.union.associativity f |} |}
      ; Monoid.identity :=
          \fun (m : Map.Ordered K V) .
            (Map.Ordered.Law.union.left.identity f m)
              \conj (Map.Ordered.Law.union.right.identity f m) |}).

#[export]
Instance Map_Ordered_union_commutative
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      {f : V -> V -> V} {C : Commutative f},
      Commutative (@Map.Ordered.union K E R O V EV RV OV f) :=
  \fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R)
    (V : \Universe) (EV : Comparable V) (RV : V -> V -> \Prop) (OV : Ordered RV)
    (f : V -> V -> V) (C : Commutative f) .
    ({| Commutative.commutativity := Map.Ordered.Law.union.commutativity f |}).

#[export]
Instance Map_Ordered_union_abelian_monoid
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      {f : V -> V -> V} {S : Semi.Group f} {C : Commutative f},
      Monoid.Abelian (@Map.Ordered.union K E R O V EV RV OV f) \empty :=
  \fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R)
    (V : \Universe) (EV : Comparable V) (RV : V -> V -> \Prop) (OV : Ordered RV)
    (f : V -> V -> V) (S : Semi.Group f) (C : Commutative f) .
    ({| Monoid.Abelian.monoid := Map_Ordered_union_monoid
      ; Monoid.Abelian.commutativity := Map_Ordered_union_commutative |}).

#[export]
Instance Map_Ordered_union_idempotent
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      {f : V -> V -> V} {D : Idempotent f},
      Idempotent (@Map.Ordered.union K E R O V EV RV OV f) :=
  \fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R)
    (V : \Universe) (EV : Comparable V) (RV : V -> V -> \Prop) (OV : Ordered RV)
    (f : V -> V -> V) (D : Idempotent f) .
    ({| Idempotent.idempotence := Map.Ordered.Law.union.idempotence f |}).

(* The intersection by an associative [f] is a semigroup; it has no identity, since no map
 * holds every key.
 *)
#[export]
Instance Map_Ordered_intersection_semi_group
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      {f : V -> V -> V} {S : Semi.Group f},
      Semi.Group (@Map.Ordered.intersection K E R O V EV RV OV f) :=
  \fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R)
    (V : \Universe) (EV : Comparable V) (RV : V -> V -> \Prop) (OV : Ordered RV)
    (f : V -> V -> V) (S : Semi.Group f) .
    ({| Semi.Group.associativity :=
          {| Associative.associativity := Map.Ordered.Law.intersection.associativity f |} |}).

#[export]
Instance Map_Ordered_intersection_commutative
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      {f : V -> V -> V} {C : Commutative f},
      Commutative (@Map.Ordered.intersection K E R O V EV RV OV f) :=
  \fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R)
    (V : \Universe) (EV : Comparable V) (RV : V -> V -> \Prop) (OV : Ordered RV)
    (f : V -> V -> V) (C : Commutative f) .
    ({| Commutative.commutativity := Map.Ordered.Law.intersection.commutativity f |}).

#[export]
Instance Map_Ordered_intersection_idempotent
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      {f : V -> V -> V} {D : Idempotent f},
      Idempotent (@Map.Ordered.intersection K E R O V EV RV OV f) :=
  \fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R)
    (V : \Universe) (EV : Comparable V) (RV : V -> V -> \Prop) (OV : Ordered RV)
    (f : V -> V -> V) (D : Idempotent f) .
    ({| Idempotent.idempotence := Map.Ordered.Law.intersection.idempotence f |}).

(* The empty map annihilates an intersection by any [f]. *)
#[export]
Instance Map_Ordered_intersection_annihilative
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      {f : V -> V -> V},
      Annihilative (@Map.Ordered.intersection K E R O V EV RV OV f) \empty :=
  \fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R)
    (V : \Universe) (EV : Comparable V) (RV : V -> V -> \Prop) (OV : Ordered RV)
    (f : V -> V -> V) .
    ({| Annihilative.annihilativity := Map.Ordered.Law.intersection.annihilativity f |}).

(* [keys.menge] carries a union of maps, by any [f], to the union of their keys. *)
#[export]
Instance Map_Ordered_keys_menge_union_monoid_homomorphism
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      {f : V -> V -> V},
      Monoid.Homomorphism (@Map.Ordered.union K E R O V EV RV OV f) \empty
        (@Menge.Ordered.union K E R O) \empty Map.Ordered.keys.menge :=
  \fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R)
    (V : \Universe) (EV : Comparable V) (RV : V -> V -> \Prop) (OV : Ordered RV)
    (f : V -> V -> V) .
    ({| Monoid.Homomorphism.semi_group_homomorphism :=
          {| Semi.Group.Homomorphism.preservation := Map.Ordered.Law.keys.menge.union f |}
      ; Monoid.Homomorphism.unitality := Map.Ordered.Law.empty.keys.menge V |}).

(* [keys.menge] carries an intersection of maps, by any [f], to the intersection of their
 * keys.
 *)
#[export]
Instance Map_Ordered_keys_menge_intersection_semi_group_homomorphism
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {V : \Universe} {EV : Comparable V} {RV : V -> V -> \Prop} {OV : Ordered RV}
      {f : V -> V -> V},
      Semi.Group.Homomorphism (@Map.Ordered.intersection K E R O V EV RV OV f)
        (@Menge.Ordered.intersection K E R O) Map.Ordered.keys.menge :=
  \fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R)
    (V : \Universe) (EV : Comparable V) (RV : V -> V -> \Prop) (OV : Ordered RV)
    (f : V -> V -> V) .
    ({| Semi.Group.Homomorphism.preservation := Map.Ordered.Law.keys.menge.intersection f |}).
