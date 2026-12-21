(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Tactic.EX_FALSO_QUODLIBET.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Collection.Tree.
From Principia Require Import Types.Former.Assert.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Into.
From Principia Require Import Types.Typeclass.Iterable.
From Principia Require Import Types.Typeclass.Membership.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Sized.

Module Tree. (* Tree *)

(* A search tree is a [Tree.Binary] whose elements stand in order: at every
 * node the left subtree holds what is below the node's element, and the
 * right subtree what is above it. The module adds no type: it holds that
 * rule as a proposition, and the operations that rely on it.
 *)
Module Bst. (* Tree.Bst *)

Module Proposition. (* Tree.Bst.Proposition *)

(* A node speaks of its whole subtrees, through [Tree.Binary.Proposition.All], and not
 * of its two children alone: a child below its parent may still have a
 * descendant above it.
 *)
(* Tree.Bst.Proposition.Ordered *)
(* [\forall {A : \Universe}, (A -> A -> \Prop) -> Tree.Binary A -> \Prop] *)
Fixpoint Ordered {A : \Universe} (R : A -> A -> \Prop) (t : Tree.Binary A) : \Prop :=
  match t with
  | Tree.Binary.Leaf       => \Verum
  | Tree.Binary.Node l a r =>
      Tree.Binary.Proposition.All (\fun (b : A) . R b a) l
      \Conjunction Tree.Binary.Proposition.All (\fun (b : A) . R a b) r
      \Conjunction Ordered R l
      \Conjunction Ordered R r
  end.

End Proposition. (* Tree.Bst.Proposition *)

Module test. (* Tree.Bst.test *)

(* The test that a tree is ordered, answered as a [Bool]: at every node each element of the
 * left subtree precedes the node's, and the node's precedes each element of the
 * right subtree.
 *)
(* Tree.Bst.test.ordered *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered.Ordered R -> Tree.Binary A -> \Bool]
 *)
Definition ordered
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (t : Tree.Binary A) .
  (fix go (t : Tree.Binary A) (k : \Bool -> \Bool) : \Bool :=
    match t with
    | Tree.Binary.Leaf       => k true
    | Tree.Binary.Node l a r =>
        go l (\fun (x : \Bool) . go r (\fun (y : \Bool) .
          k ((Tree.Binary.test.all (\fun (b : A) . (b \precedes a)) l)
            \and ((Tree.Binary.test.all (\fun (b : A) . (a \precedes b)) r) \and (x \and y)))))
    end)
    t (\identity).

#[global]
Arguments ordered : simpl never.

End test. (* Tree.Bst.test *)

(* [a <=> b] picks one subtree at each node, so the search follows one path
 * and never reads the other subtree. Its answer is the tree's membership
 * only where the tree is [Proposition.Ordered].
 *)
(* Tree.Bst.belongs_to *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered.Ordered R -> A -> Tree.Binary A -> \Bool]
 *)
Fixpoint belongs_to {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
  (a : A) (t : Tree.Binary A) : \Bool :=
  match t with
  | Tree.Binary.Leaf       => false
  | Tree.Binary.Node l b r =>
      match (a <=> b) with
      | Comparison.Less    => belongs_to a l
      | Comparison.Equal   => true
      | Comparison.Greater => belongs_to a r
      end
  end.

(* [insert] walks the path [belongs_to] walks and puts [a] at the leaf it
 * ends on. An element the tree already holds is not added again, so the
 * tree holds each element once.
 *)
(* Tree.Bst.insert *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered.Ordered R -> A -> Tree.Binary A -> Tree.Binary A]
 *)
Definition insert
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (a : A) (t : Tree.Binary A) .
  (fix go (t : Tree.Binary A) (k : Tree.Binary A -> Tree.Binary A) : Tree.Binary A :=
    match t with
    | Tree.Binary.Leaf       => k (Tree.Binary.Node Tree.Binary.Leaf a Tree.Binary.Leaf)
    | Tree.Binary.Node l b r =>
        match (a <=> b) with
        | Comparison.Less    => go l (\fun (l' : Tree.Binary A) . k (Tree.Binary.Node l' b r))
        | Comparison.Equal   => k (Tree.Binary.Node l b r)
        | Comparison.Greater => go r (k \compose Tree.Binary.Node l b)
        end
    end)
    t (\identity).

#[global]
Arguments insert : simpl never.

Module get. (* Tree.Bst.get *)

(* The first element in order, the leftmost one; [None] on a leaf. *)
(* Tree.Bst.get.minimum *)
(* [\forall {A : \Universe}, Tree.Binary A -> Option A] *)
Definition minimum := \fun {A : \Universe} (t : Tree.Binary A) .
  (fix go (t : Tree.Binary A) (best : Option A) : Option A :=
    match t with
    | Tree.Binary.Leaf       => best
    | Tree.Binary.Node l a _ => go l (Some a)
    end)
    t None.

#[global]
Arguments minimum : simpl never.

(* The last element in order, the rightmost one; [None] on a leaf. *)
(* Tree.Bst.get.maximum *)
(* [\forall {A : \Universe}, Tree.Binary A -> Option A] *)
Definition maximum := \fun {A : \Universe} (t : Tree.Binary A) .
  (fix go (t : Tree.Binary A) (best : Option A) : Option A :=
    match t with
    | Tree.Binary.Leaf       => best
    | Tree.Binary.Node _ a r => go r (Some a)
    end)
    t None.

#[global]
Arguments maximum : simpl never.

End get. (* Tree.Bst.get *)

Module remove. (* Tree.Bst.remove *)

(* The tree without its first element in order, the leftmost one; a leaf stays a leaf. *)
(* Tree.Bst.remove.minimum *)
(* [\forall {A : \Universe}, Tree.Binary A -> Tree.Binary A] *)
Definition minimum := \fun {A : \Universe} (t : Tree.Binary A) .
  (fix go (t : Tree.Binary A) (k : Tree.Binary A -> Tree.Binary A) : Tree.Binary A :=
    match t with
    | Tree.Binary.Leaf                      => k Tree.Binary.Leaf
    | Tree.Binary.Node Tree.Binary.Leaf _ r => k r
    | Tree.Binary.Node l a r                =>
        go l (\fun (l' : Tree.Binary A) . k (Tree.Binary.Node l' a r))
    end)
    t (\identity).

#[global]
Arguments minimum : simpl never.

(* The tree without its last element in order, the rightmost one; a leaf stays a leaf. *)
(* Tree.Bst.remove.maximum *)
(* [\forall {A : \Universe}, Tree.Binary A -> Tree.Binary A] *)
Definition maximum := \fun {A : \Universe} (t : Tree.Binary A) .
  (fix go (t : Tree.Binary A) (k : Tree.Binary A -> Tree.Binary A) : Tree.Binary A :=
    match t with
    | Tree.Binary.Leaf                      => k Tree.Binary.Leaf
    | Tree.Binary.Node l _ Tree.Binary.Leaf => k l
    | Tree.Binary.Node l a r                => go r (k \compose Tree.Binary.Node l a)
    end)
    t (\identity).

#[global]
Arguments maximum : simpl never.

End remove. (* Tree.Bst.remove *)

(* One tree out of two, for an [l] that lies wholly below [r]: the smallest
 * element of [r] becomes the root, the one element that may stand between
 * the two.
 *)
(* Tree.Bst.join *)
(* [\forall {A : \Universe}, Tree.Binary A -> Tree.Binary A -> Tree.Binary A] *)
Definition join := \fun {A : \Universe} (l : Tree.Binary A) (r : Tree.Binary A) .
  match get.minimum r with
  | None   => l
  | Some m => Tree.Binary.Node l m (remove.minimum r)
  end.

(* [remove] walks the path [belongs_to] walks. Where it finds [a], the node
 * goes and its two subtrees are joined.
 *)
(* Tree.Bst.remove *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered.Ordered R -> A -> Tree.Binary A -> Tree.Binary A]
 *)
Definition remove
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (a : A) (t : Tree.Binary A) .
  (fix go (t : Tree.Binary A) (k : Tree.Binary A -> Tree.Binary A) : Tree.Binary A :=
    match t with
    | Tree.Binary.Leaf       => k Tree.Binary.Leaf
    | Tree.Binary.Node l b r =>
        match (a <=> b) with
        | Comparison.Less    => go l (\fun (l' : Tree.Binary A) . k (Tree.Binary.Node l' b r))
        | Comparison.Equal   => k (join l r)
        | Comparison.Greater => go r (k \compose Tree.Binary.Node l b)
        end
    end)
    t (\identity).

#[global]
Arguments remove : simpl never.

(* The greatest element at or below [a], found on the one path that [(<=>) a] picks; [None]
 * where every element is above [a].
 *)
(* Tree.Bst.floor *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered.Ordered R -> A -> Tree.Binary A -> Option A]
 *)
Definition floor
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (a : A) (t : Tree.Binary A) .
  (fix go (t : Tree.Binary A) (best : Option A) : Option A :=
    match t with
    | Tree.Binary.Leaf       => best
    | Tree.Binary.Node l b r =>
        match (a <=> b) with
        | Comparison.Less    => go l best
        | Comparison.Equal   => Some b
        | Comparison.Greater => go r (Some b)
        end
    end)
    t None.

#[global]
Arguments floor : simpl never.

(* The least element at or above [a], found on the one path that [(<=>) a] picks; [None]
 * where every element is below [a].
 *)
(* Tree.Bst.ceiling *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered.Ordered R -> A -> Tree.Binary A -> Option A]
 *)
Definition ceiling
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (a : A) (t : Tree.Binary A) .
  (fix go (t : Tree.Binary A) (best : Option A) : Option A :=
    match t with
    | Tree.Binary.Leaf       => best
    | Tree.Binary.Node l b r =>
        match (a <=> b) with
        | Comparison.Less    => go l (Some b)
        | Comparison.Equal   => Some b
        | Comparison.Greater => go r best
        end
    end)
    t None.

#[global]
Arguments ceiling : simpl never.

Module Law. (* Tree.Bst.Law *)

Module order. (* Tree.Bst.Law.order *)

(* The loop of [test.ordered] hands the answer [test.ordered] gives to its continuation. *)
#[local]
Lemma loop
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (t : Tree.Binary A) (k : \Bool -> \Bool),
      (fix go (t : Tree.Binary A) (k : \Bool -> \Bool) : \Bool :=
        match t with
        | Tree.Binary.Leaf       => k true
        | Tree.Binary.Node l a r =>
            go l (\fun (x : \Bool) . go r (\fun (y : \Bool) .
              k ((Tree.Binary.test.all (\fun (b : A) . (b \precedes a)) l)
                \and ((Tree.Binary.test.all (\fun (b : A) . (a \precedes b)) r) \and (x \and y)))))
        end)
        t k
      = k (test.ordered t).
Proof.
  intros A E R O t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) end by Tree.Binary.induction;
    intro k; try? [quod idem est].
  ipso (trans (trans (IHl _), (IHr _)), (symm (congru k, (trans (IHl _), (IHr _))))).
Qed.

Module case. (* Tree.Bst.Law.order.case *)

(* Tree.Bst.Law.order.case.base *)
Theorem base
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R},
      test.ordered (@Tree.Binary.Leaf A) = true.
Proof.
  intros A E R O.
  quod idem est.
Qed.

(* Tree.Bst.Law.order.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (l : Tree.Binary A) (a : A) (r : Tree.Binary A),
      test.ordered (Tree.Binary.Node l a r)
      = (Tree.Binary.test.all (\fun (b : A) . (b \precedes a)) l)
        \and ((Tree.Binary.test.all (\fun (b : A) . (a \precedes b)) r)
          \and ((test.ordered l) \and (test.ordered r))).
Proof.
  intros A E R O l a r.
  ipso (trans (order.loop l _), (order.loop r _)).
Qed.

End case. (* Tree.Bst.Law.order.case *)

(* Tree.Bst.Law.order.reflection *)
Theorem reflection
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (t : Tree.Binary A), Assert (test.ordered t) \Biconditional Proposition.Ordered R t.
Proof.
  intros A E R O t.
  lemma equal : \forall (x : A) (y : A), Assert (x \precedes y) \Biconditional R x y.
  {
    intros x y.
    ipso (Biconditional.Law.transitivity (Assert.Law.specification _) (Ordered.reflection x y)).
  }
  match t with | Leaf | Node (l by IHl) a (r by IHr) end by Tree.Binary.induction.
  - leibniz (@order.case.base A E R O) in |- *.
    simpl.
    ipso (Biconditional.Law.reflexivity _).
  - leibniz (order.case.recurrence l a r) in |- *.
    simpl.
    divide et impera.
    + intro h.
      modus aequans (Assert.Law.conjunction _ _), h |- h1.
      match h1 with | hb h2 end.
      modus aequans (Assert.Law.conjunction _ _), h2 |- h3.
      match h3 with | ha h4 end.
      modus aequans (Assert.Law.conjunction _ _), h4 |- h5.
      match h5 with | ol or end.
      modus aequans (Tree.Binary.Law.quantification.all.reflection _ l), hb |- bl.
      modus aequans (Tree.Binary.Law.quantification.all.reflection _ r), ha |- ar.
      let proof facto
        := (Tree.Binary.Law.quantification.all.monotonicity
              (\fun (x : A) . Biconditional.Law.forward.elimination (equal x a)) bl) \conj
            ((Tree.Binary.Law.quantification.all.monotonicity
                (\fun (x : A) . Biconditional.Law.forward.elimination (equal a x)) ar) \conj
              ((modus aequans IHl, ol) \conj (modus aequans IHr, or))).
      ipso facto.
    + intro h.
      match h with | bl h2 end.
      match h2 with | ar h3 end.
      match h3 with | ol or end.
      let proof bl'
        := Tree.Binary.Law.quantification.all.monotonicity
            (\fun (x : A) . Biconditional.Law.backward.elimination (equal x a)) bl.
      let proof ar'
        := Tree.Binary.Law.quantification.all.monotonicity
            (\fun (x : A) . Biconditional.Law.backward.elimination (equal a x)) ar.
      modus aequans (Tree.Binary.Law.quantification.all.reflection _ l), bl' |- hb.
      modus aequans (Tree.Binary.Law.quantification.all.reflection _ r), ar' |- ha.
      modus aequans IHl, ol |- il.
      modus aequans IHr, or |- ir.
      modus aequans (Assert.Law.conjunction _ _), (il \conj ir) |- h5.
      modus aequans (Assert.Law.conjunction _ _), (ha \conj h5) |- h4.
      ipso (modus aequans (Assert.Law.conjunction _ _), (hb \conj h4)).
Qed.

(* An ordered tree lists its elements in increasing order. *)
(* Tree.Bst.Law.order.sortedness *)
Theorem sortedness
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (t : Tree.Binary A),
        Proposition.Ordered R t -> List.Proposition.Sorted R (t \into \List[A]).
Proof.
  intros A E R O t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) end by Tree.Binary.induction.
  - intro o.
    simpl.
    ipso \verum.
  - intro o.
    let proof o0 := simpl o.
    match o0 with | al rest end.
    match rest with | ar rest' end.
    match rest' with | ol or end.
    modus aequans (Tree.Binary.Law.conversion.all _ _), al |- below.
    modus aequans (Tree.Binary.Law.conversion.all _ _), ar |- above.
    leibniz (Tree.Binary.Law.conversion.into.list.case.recurrence l a r) in |- *.
    let proof facto
      := List.Law.sortedness.concatenation
          R Ordered.transitivity (l \into \List[A]) a
          (r \into \List[A]) (IHl ol) (IHr or) below above.
    ipso facto.
Qed.

(* A tree is ordered exactly when it lists its elements in increasing order. *)
(* Tree.Bst.Law.order.characterization *)
Theorem characterization
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (t : Tree.Binary A),
        Proposition.Ordered R t \Biconditional List.Proposition.Sorted R (t \into \List[A]).
Proof.
  intros A E R O t.
  lemma backward
    : \forall (u : Tree.Binary A),
        List.Proposition.Sorted R (u \into \List[A]) -> Proposition.Ordered R u.
  {
    intro u.
    match u with | Leaf | Node (l by IHl) a (r by IHr) end by Tree.Binary.induction.
    - intro s.
      apply \delta-reduction Proposition.Ordered to |- *.
      apply \iota-reduction to |- *.
      apply \beta-reduction to |- *.
      apply \iota-reduction to |- *.
      ipso \verum.
    - intro s.
      leibniz (Tree.Binary.Law.conversion.into.list.case.recurrence l a r) in s.
      let proof parts := List.Law.sortedness.decomposition R _ a _ s.
      match parts with | sl rest end.
      match rest with | sr rest' end.
      match rest' with | al ar end.
      modus aequans (Tree.Binary.Law.conversion.all _ l), al |- below.
      modus aequans (Tree.Binary.Law.conversion.all _ r), ar |- above.
      simpl.
      ipso (below \conj above \conj (IHl sl) \conj (IHr sr)).
  }
  ipso ((order.sortedness t) \iff (backward t)).
Qed.

End order. (* Tree.Bst.Law.order *)

Module search. (* Tree.Bst.Law.search *)

(* Tree.Bst.Law.search.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (a : A) (t : Tree.Binary A),
        Proposition.Ordered R t -> (belongs_to a t = true \Biconditional Tree.Binary.Proposition.BelongsTo a t).
Proof.
  intros A E R O a t.
  match t with | Leaf | Node (l by IHl) b (r by IHr) end by Tree.Binary.induction.
  - intro o.
    simpl.
    divide et impera.
    + quod est absurdum.
    + intro f.
      ex f quodlibet.
  - intro o.
    simpl o.
    match o with | below o1 end.
    match o1 with | above o2 end.
    match o2 with | lower upper end.
    modus ponens IHl, lower |- left.
    modus ponens IHr, upper |- right.
    simpl.
    match (a <=> b) with | Less | Equal | Greater end |- c.
    (* [a] is below [b]: it is in the left subtree or nowhere. *)
    + modus aequans (Ordered.Law.comparison.strict.specification a b), c |- ab.
      divide et impera.
      * intro e.
        modus aequans left, e |- m.
        disj m, _.
      * intro h.
        leibniz (Tree.Binary.Law.membership.case.recurrence a l b r) in h.
        match h with | m | h' end.
        -- ipso (modus aequans left, m).
        --
          match h' with | e | m end.
          ++
            leibniz e in ab.
            ex (Ordered.irreflexivity b ab) quodlibet.
          ++
            modus aequans
              (Tree.Binary.Law.quantification.all.specification (\fun (x : A) . R b x) r),
              above
              |- each.
            let proof ba
              : R b a
              := each a m.
            ex (Order.Partial.Strict.Law.asymmetry a b ab ba) quodlibet.
    (* [a] is [b]: it is found at this node. *)
    + modus aequans (Ordered.Law.comparison.equality.specification a b), c |- e.
      divide et impera.
      * intro h.
        ipso (_ \disj (e \disj _)).
      * intro h.
        quod idem est.
    (* [a] is above [b]: it is in the right subtree or nowhere. *)
    + modus aequans
        (Ordered.Law.comparison.strict.transposition.specification a b), c |- ba.
      divide et impera.
      * intro e.
        modus aequans right, e |- m.
        ipso (_ \disj (_ \disj m)).
      * intro h.
        leibniz (Tree.Binary.Law.membership.case.recurrence a l b r) in h.
        match h with | m | h' end.
        --
          modus aequans
          (Tree.Binary.Law.quantification.all.specification (\fun (x : A) . R x b) l),
          below
          |- each.
          let proof ab
            : R a b
            := each a m.
          ex (Order.Partial.Strict.Law.asymmetry a b ab ba) quodlibet.
        --
          match h' with | e | m end.
          ++
            leibniz e in ba.
            ex (Ordered.irreflexivity b ba) quodlibet.
          ++ ipso (modus aequans right, m).
Qed.

End search. (* Tree.Bst.Law.search *)

Module insertion. (* Tree.Bst.Law.insertion *)

(* The loop of [insert] hands the tree [insert] builds to its continuation. *)
#[local]
Lemma loop
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (a : A) (t : Tree.Binary A) (k : Tree.Binary A -> Tree.Binary A),
      (fix go (t : Tree.Binary A) (k : Tree.Binary A -> Tree.Binary A) : Tree.Binary A :=
        match t with
        | Tree.Binary.Leaf       => k (Tree.Binary.Node Tree.Binary.Leaf a Tree.Binary.Leaf)
        | Tree.Binary.Node l b r =>
            match (a <=> b) with
            | Comparison.Less    => go l (\fun (l' : Tree.Binary A) . k (Tree.Binary.Node l' b r))
            | Comparison.Equal   => k (Tree.Binary.Node l b r)
            | Comparison.Greater => go r (k \compose Tree.Binary.Node l b)
            end
        end)
        t k
      = k (insert a t).
Proof.
  intros A E R O a t.
  match t with | Leaf | Node (l by IHl) b (r by IHr) end by Tree.Binary.induction;
    intro k; try? [quod idem est].
  apply \delta-reduction insert to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  match (a <=> b) with | | | end.
  - ipso (trans (IHl _), (symm (congru k, (IHl _)))).
  - quod idem est.
  - ipso (trans (IHr _), (symm (congru k, (IHr _)))).
Qed.

Module case. (* Tree.Bst.Law.insertion.case *)

(* Tree.Bst.Law.insertion.case.base *)
Theorem base
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (a : A),
      insert a (@Tree.Binary.Leaf A) = Tree.Binary.Node Tree.Binary.Leaf a Tree.Binary.Leaf.
Proof.
  intros A E R O a.
  quod idem est.
Qed.

(* Tree.Bst.Law.insertion.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (a : A) (l : Tree.Binary A) (b : A) (r : Tree.Binary A),
      insert a (Tree.Binary.Node l b r)
      = match (a <=> b) with
        | Comparison.Less    => Tree.Binary.Node (insert a l) b r
        | Comparison.Equal   => Tree.Binary.Node l b r
        | Comparison.Greater => Tree.Binary.Node l b (insert a r)
        end.
Proof.
  intros A E R O a l b r.
  apply \delta-reduction insert to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  match (a <=> b) with | | | end.
  - ipso (insertion.loop a l _).
  - quod idem est.
  - ipso (insertion.loop a r _).
Qed.

End case. (* Tree.Bst.Law.insertion.case *)

(* A predicate holds of every element after [insert] exactly when it holds
 * of the new element and of every element before.
 *)
(* Tree.Bst.Law.insertion.all *)
Theorem all
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (P : A -> \Prop) (a : A) (t : Tree.Binary A),
        Tree.Binary.Proposition.All P (insert a t) \Biconditional P a \Conjunction Tree.Binary.Proposition.All P t.
Proof.
  intros A E R O P a t.
  match t with | Leaf | Node (l by IHl) b (r by IHr) end by Tree.Binary.induction.
  - leibniz (insertion.case.base a) in |- *.
    apply \delta-reduction Tree.Binary.Proposition.All to |- *.
    apply \iota-reduction to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    divide et impera.
    + intro h.
      match h with | v h' end.
      match h' with | pa v' end.
      ipso (pa \conj \verum).
    + intro h.
      match h with | pa v end.
      ipso (\verum \conj (pa \conj \verum)).
  - leibniz (insertion.case.recurrence a l b r) in |- *.
    simpl.
    match (a <=> b) with | Less | Equal | Greater end |- c.
    + simpl.
      divide et impera.
      * intro h.
        match h with | inserted rest end.
        modus aequans IHl, inserted |- both.
        match both with | pa pl end.
        ipso (pa \conj (pl \conj rest)).
      * intro h.
        match h with | pa h' end.
        match h' with | pl rest end.
        modus aequans IHl, (pa \conj pl) |- inserted.
        conj inserted, rest.
    (* [a] is [b], already in the tree: [P a] is [P b]. *)
    + modus aequans (Ordered.Law.comparison.equality.specification a b), c |- e.
      simpl.
      divide et impera.
      * intro h.
        match h with | pl h' end.
        match h' with | pb pr end.
        lemma pa : P a.
        {
          leibniz e in |- *.
          ipso pb.
        }
        ipso (pa \conj (pl \conj (pb \conj pr))).
      * intro h.
        match h with | pa rest end.
        ipso rest.
    + simpl.
      divide et impera.
      * intro h.
        match h with | pl h' end.
        match h' with | pb inserted end.
        modus aequans IHr, inserted |- both.
        match both with | pa pr end.
        ipso (pa \conj (pl \conj (pb \conj pr))).
      * intro h.
        match h with | pa h1 end.
        match h1 with | pl h2 end.
        match h2 with | pb pr end.
        modus aequans IHr, (pa \conj pr) |- inserted.
        ipso (pl \conj (pb \conj inserted)).
Qed.

(* This law asks for no ordered tree: [insert] adds [a] and loses nothing
 * on any tree.
 *)
(* Tree.Bst.Law.insertion.membership *)
Theorem membership
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (a : A) (b : A) (t : Tree.Binary A),
        Tree.Binary.Proposition.BelongsTo b (insert a t)
          \Biconditional b = a \Disjunction Tree.Binary.Proposition.BelongsTo b t.
Proof.
  intros A E R O a b t.
  match t with | Leaf | Node (l by IHl) c (r by IHr) end by Tree.Binary.induction.
  - leibniz (insertion.case.base a) in |- *.
    leibniz
      -> (Tree.Binary.Law.membership.case.recurrence b Tree.Binary.Leaf a Tree.Binary.Leaf),
      -> (Tree.Binary.Law.membership.case.base b)
      in |- *.
    divide et impera.
    + intro h.
      match h with | f | h' end; try? [quod est absurdum].
      match h' with | e | f end; try? [quod est absurdum].
      disj e, _.
    + intro h.
      match h with | e | f end; try? [quod est absurdum].
      ipso (_ \disj (e \disj _)).
  - leibniz (insertion.case.recurrence a l c r) in |- *.
    match (a <=> c) with | Less | Equal | Greater end |- k.
    + divide et impera.
      * intro h.
        leibniz (Tree.Binary.Law.membership.case.recurrence b (insert a l) c r) in h.
        match h with | m | rest end.
        --
          modus aequans IHl, m |- found.
          match found with | e | m' end.
          ++ disj e, _.
          ++ ipso (_ \disj (m' \disj _)).
        -- ipso (_ \disj (_ \disj rest)).
      * intro h.
        match h with | e | h' end.
        --
          modus aequans IHl, (e \disj _) |- m.
          disj m, _.
        --
          leibniz (Tree.Binary.Law.membership.case.recurrence b l c r) in h'.
          match h' with | m | rest end.
          ++
            modus aequans IHl, (_ \disj m) |- m'.
            disj m', _.
          ++ disj _, rest.
    (* [a] is [c], already in the tree: [b = a] is [b = c]. *)
    + modus aequans (Ordered.Law.comparison.equality.specification a c), k |- ac.
      divide et impera.
      * intro h.
        disj _, h.
      * intro h.
        match h with | e | present end.
        --
          trans e, ac |- bc.
          ipso (_ \disj (bc \disj _)).
        -- ipso present.
    + divide et impera.
      * intro h.
        leibniz (Tree.Binary.Law.membership.case.recurrence b l c (insert a r)) in h.
        match h with | m | h' end.
        -- ipso (_ \disj (m \disj _)).
        --
          match h' with | e | m end.
          ++ ipso (_ \disj (_ \disj (e \disj _))).
          ++
            modus aequans IHr, m |- found.
            match found with | e | m' end.
            ** disj e, _.
            ** ipso (_ \disj (_ \disj (_ \disj m'))).
      * intro h.
        match h with | e | h1 end.
        --
          modus aequans IHr, (e \disj _) |- m.
          ipso (_ \disj (_ \disj m)).
        --
          leibniz (Tree.Binary.Law.membership.case.recurrence b l c r) in h1.
          match h1 with | m | h2 end.
          ++ disj m, _.
          ++
            match h2 with | e | m end.
            ** ipso (_ \disj (e \disj _)).
            **
              modus aequans IHr, (_ \disj m) |- m'.
              ipso (_ \disj (_ \disj m')).
Qed.

(* Tree.Bst.Law.insertion.preservation *)
Theorem preservation
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (a : A) (t : Tree.Binary A), Proposition.Ordered R t -> Proposition.Ordered R (insert a t).
Proof.
  intros A E R O a t.
  match t with | Leaf | Node (l by IHl) b (r by IHr) end by Tree.Binary.induction.
  - intro o.
    leibniz (insertion.case.base a) in |- *.
    apply \delta-reduction Proposition.Ordered, Tree.Binary.Proposition.All to |- *.
    apply \iota-reduction to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    ipso (\verum \conj (\verum \conj (\verum \conj \verum))).
  - intro o.
    simpl o.
    match o with | below o1 end.
    match o1 with | above o2 end.
    match o2 with | lower upper end.
    leibniz (insertion.case.recurrence a l b r) in |- *.
    match (a <=> b) with | Less | Equal | Greater end |- c.
    (* [a] goes into the left subtree, and is below [b] as all of it is. *)
    + modus aequans (Ordered.Law.comparison.strict.specification a b), c |- ab.
      simpl.
      let proof spec
        : Tree.Binary.Proposition.All (\fun (x : A) . R x b) (insert a l)
          \Biconditional R a b \Conjunction Tree.Binary.Proposition.All (\fun (x : A) . R x b) l
        := insertion.all (\fun (x : A) . R x b) a l.
      modus aequans spec, (ab \conj below) |- inserted.
      modus ponens IHl, lower |- kept.
      ipso (inserted \conj (above \conj (kept \conj upper))).
    + simpl.
      ipso (below \conj (above \conj (lower \conj upper))).
    (* [a] goes into the right subtree, and is above [b] as all of it is. *)
    + modus aequans
        (Ordered.Law.comparison.strict.transposition.specification a b), c |- ba.
      simpl.
      let proof spec
        : Tree.Binary.Proposition.All (\fun (x : A) . R b x) (insert a r)
          \Biconditional R b a \Conjunction Tree.Binary.Proposition.All (\fun (x : A) . R b x) r
        := insertion.all (\fun (x : A) . R b x) a r.
      modus aequans spec, (ba \conj above) |- inserted.
      modus ponens IHr, upper |- kept.
      ipso (below \conj (inserted \conj (lower \conj kept))).
Qed.

End insertion. (* Tree.Bst.Law.insertion *)

(* The order of a tree taken apart at its root. *)
(* Tree.Bst.Law.order_decomposition *)
#[local]
Lemma order_decomposition
  : \forall {A : \Universe} {R : A -> A -> \Prop} (l : Tree.Binary A) (b : A) (r : Tree.Binary A),
      Proposition.Ordered R (Tree.Binary.Node l b r)
      -> (\forall (c : A), Tree.Binary.Proposition.BelongsTo c l -> R c b)
        \Conjunction (\forall (c : A), Tree.Binary.Proposition.BelongsTo c r -> R b c)
        \Conjunction Proposition.Ordered R l
        \Conjunction Proposition.Ordered R r.
Proof.
  intros A R l b r o.
  simpl o.
  match o with | al rest end.
  match rest with | ar rest' end.
  match rest' with | ol or end.
  modus aequans (Tree.Binary.Law.quantification.all.specification _ _), al |- below.
  modus aequans (Tree.Binary.Law.quantification.all.specification _ _), ar |- above.
  ipso (below \conj (above \conj (ol \conj or))).
Qed.

(* What is below [y] is not at or above it. *)
(* Tree.Bst.Law.closure_exclusion *)
#[local]
Lemma closure_exclusion
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R},
      \forall (x : A) (y : A), R x y -> \neg Closure.Reflexive R y x.
Proof.
  intros A E R O x y g.
  unfold (\neg _) in |- *.
  intro d.
  match d with | e | g' end.
  - leibniz e in g.
    ex (Ordered.irreflexivity x g) quodlibet.
  - ex (Order.Partial.Strict.Law.asymmetry x y g g') quodlibet.
Qed.

(* What is not at or below [x] is above it. *)
(* Tree.Bst.Law.closure_complement *)
#[local]
Lemma closure_complement
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R},
      \forall (x : A) (y : A), \neg Closure.Reflexive R y x -> R x y.
Proof.
  intros A E R O x y n.
  match (Ordered.trichotomy x y) with | g | d end.
  - ipso g.
  - lemma reflexive : Closure.Reflexive R y x.
    {
      match d with | e | g end.
      * ipso (Closure.Reflexive.Same (symm e)).
      * ipso (Closure.Reflexive.Step g).
    }
    ex (n reflexive) quodlibet.
Qed.

Module getting. (* Tree.Bst.Law.getting *)

Module minimum. (* Tree.Bst.Law.getting.minimum *)

(* The loop of [get.minimum] answers what [get.minimum] answers, and [best] on a leaf. *)
#[local]
Lemma loop
  : \forall {A : \Universe} (t : Tree.Binary A) (best : Option A),
      (fix go (t : Tree.Binary A) (best : Option A) : Option A :=
        match t with
        | Tree.Binary.Leaf       => best
        | Tree.Binary.Node l a _ => go l (Some a)
        end)
        t best
      = match get.minimum t with
        | None   => best
        | Some m => Some m
        end.
Proof.
  intros A t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) end by Tree.Binary.induction;
    intro best; try? [quod idem est].
  apply \delta-reduction get.minimum to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  leibniz (IHl (Some a)) in |- *.
  match (get.minimum l) with | None | Some m end; quod idem est.
Qed.

Module case. (* Tree.Bst.Law.getting.minimum.case *)

(* Tree.Bst.Law.getting.minimum.case.base *)
Theorem base : \forall {A : \Universe}, get.minimum (@Tree.Binary.Leaf A) = None.
Proof.
  intro A.
  quod idem est.
Qed.

(* Tree.Bst.Law.getting.minimum.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (l : Tree.Binary A) (a : A) (r : Tree.Binary A),
      get.minimum (Tree.Binary.Node l a r)
      = match get.minimum l with
        | None   => Some a
        | Some m => Some m
        end.
Proof.
  intros A l a r.
  ipso (getting.minimum.loop l (Some a)).
Qed.

End case. (* Tree.Bst.Law.getting.minimum.case *)

Module absence. (* Tree.Bst.Law.getting.minimum.absence *)

(* Tree.Bst.Law.getting.minimum.absence.specification *)
Theorem specification
  : \forall {A : \Universe} (t : Tree.Binary A),
      get.minimum t = None \Biconditional (\forall (a : A), \neg (Tree.Binary.Proposition.BelongsTo a t)).
Proof.
  intros A t.
  match t with | Leaf | Node l x r end.
  - divide et impera.
    + quod est absurdum.
    + intro n.
      quod idem est.
  - leibniz (getting.minimum.case.recurrence l x r) in |- *.
    divide et impera.
    + match (get.minimum l) with | None | Some y end |- found; intro e; ex e quodlibet.
    + intro n.
      ex (n x (_ \disj ((refl x) \disj _))) quodlibet.
Qed.

End absence. (* Tree.Bst.Law.getting.minimum.absence *)

(* Tree.Bst.Law.getting.minimum.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (a : A) (t : Tree.Binary A),
        Proposition.Ordered R t
        -> (get.minimum t = Some a
            \Biconditional Tree.Binary.Proposition.BelongsTo a t
                \Conjunction (\forall (b : A), Tree.Binary.Proposition.BelongsTo b t
                  -> Closure.Reflexive R a b)).
Proof.
  intros A E R O a t.
  extro a.
  match t with | Leaf | Node (l by IHl) x (r by IHr) end by Tree.Binary.induction.
  - intros a o.
    divide et impera.
    + quod est absurdum.
    + intro d.
      match d with | m least end.
      ex m quodlibet.
  - intros a o.
    match (order_decomposition l x r o) with | below rest end.
    match rest with | above rest' end.
    match rest' with | ol or end.
    leibniz (getting.minimum.case.recurrence l x r) in |- *.
    match (get.minimum l) with | None | Some y end |- found.
    + modus aequans (getting.minimum.absence.specification l), found |- empty.
      divide et impera.
      * intro e.
        let proof xa := Option.Law.some.injectivity e.
        leibniz (symm xa) in |- *.
        lemma least
          : \forall (b : A),
              Tree.Binary.Proposition.BelongsTo b (Tree.Binary.Node l x r) -> Closure.Reflexive R x b.
        {
          intros b m.
          leibniz (Tree.Binary.Law.membership.case.recurrence b l x r) in m.
          match m with | mb | m' end.
          - ex (empty b mb) quodlibet.
          - match m' with | same | mr end.
            + leibniz same in |- *.
              ipso (Closure.Reflexive.Same (refl x)).
            + ipso (Closure.Reflexive.Step (above b mr)).
        }
        ipso ((_ \disj ((refl x) \disj _)) \conj least).
      * intro d.
        match d with | m least end.
        leibniz (Tree.Binary.Law.membership.case.recurrence a l x r) in m.
        match m with | ml | m' end.
        -- ex (empty a ml) quodlibet.
        --
          match m' with | same | mr end.
          ++
            leibniz same in |- *.
            quod idem est.
          ++
            let proof ax := least x (_ \disj ((refl x) \disj _)).
            ex (closure_exclusion x a (above a mr) ax) quodlibet.
    + let proof inner := modus aequans (IHl y ol), (refl (Some y)).
      match inner with | my below' end.
      divide et impera.
      * intro e.
        let proof ya := Option.Law.some.injectivity e.
        leibniz (symm ya) in |- *.
        lemma least
          : \forall (b : A),
              Tree.Binary.Proposition.BelongsTo b (Tree.Binary.Node l x r) -> Closure.Reflexive R y b.
        {
          intros b m.
          leibniz (Tree.Binary.Law.membership.case.recurrence b l x r) in m.
          match m with | mb | m' end.
          - ipso (below' b mb).
          - match m' with | same | mr end.
            + leibniz same in |- *.
              ipso (Closure.Reflexive.Step (below y my)).
            + let proof yx := below y my.
              let proof xb := above b mr.
              let proof yb := Ordered.transitivity y x b yx xb.
              ipso (Closure.Reflexive.Step yb).
        }
        ipso ((my \disj _) \conj least).
      * intro d.
        match d with | m least end.
        leibniz (Tree.Binary.Law.membership.case.recurrence a l x r) in m.
        match m with | ml | m' end.
        --
          lemma inside
            : \forall (b : A), Tree.Binary.Proposition.BelongsTo b l -> Closure.Reflexive R a b.
          {
            intros b mb.
            ipso (least b (mb \disj _)).
          }
          ipso (modus aequans (IHl a ol), (ml \conj inside)).
        --
          match m' with | same | mr end.
          ++
            leibniz same in least.
            let proof xy := least y (my \disj _).
            ex (closure_exclusion y x (below y my) xy) quodlibet.
          ++
            let proof ay := least y (my \disj _).
            let proof ya := Ordered.transitivity y x a (below y my) (above a mr).
            ex (closure_exclusion y a ya ay) quodlibet.
Qed.

End minimum. (* Tree.Bst.Law.getting.minimum *)

Module maximum. (* Tree.Bst.Law.getting.maximum *)

(* The loop of [get.maximum] answers what [get.maximum] answers, and [best] on a leaf. *)
#[local]
Lemma loop
  : \forall {A : \Universe} (t : Tree.Binary A) (best : Option A),
      (fix go (t : Tree.Binary A) (best : Option A) : Option A :=
        match t with
        | Tree.Binary.Leaf       => best
        | Tree.Binary.Node _ a r => go r (Some a)
        end)
        t best
      = match get.maximum t with
        | None   => best
        | Some m => Some m
        end.
Proof.
  intros A t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) end by Tree.Binary.induction;
    intro best; try? [quod idem est].
  apply \delta-reduction get.maximum to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  leibniz (IHr (Some a)) in |- *.
  match (get.maximum r) with | None | Some m end; quod idem est.
Qed.

Module case. (* Tree.Bst.Law.getting.maximum.case *)

(* Tree.Bst.Law.getting.maximum.case.base *)
Theorem base : \forall {A : \Universe}, get.maximum (@Tree.Binary.Leaf A) = None.
Proof.
  intro A.
  quod idem est.
Qed.

(* Tree.Bst.Law.getting.maximum.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (l : Tree.Binary A) (a : A) (r : Tree.Binary A),
      get.maximum (Tree.Binary.Node l a r)
      = match get.maximum r with
        | None   => Some a
        | Some m => Some m
        end.
Proof.
  intros A l a r.
  ipso (getting.maximum.loop r (Some a)).
Qed.

End case. (* Tree.Bst.Law.getting.maximum.case *)

Module absence. (* Tree.Bst.Law.getting.maximum.absence *)

(* Tree.Bst.Law.getting.maximum.absence.specification *)
Theorem specification
  : \forall {A : \Universe} (t : Tree.Binary A),
      get.maximum t = None \Biconditional (\forall (a : A), \neg (Tree.Binary.Proposition.BelongsTo a t)).
Proof.
  intros A t.
  match t with | Leaf | Node l x r end.
  - divide et impera.
    + quod est absurdum.
    + intro n.
      quod idem est.
  - leibniz (getting.maximum.case.recurrence l x r) in |- *.
    divide et impera.
    + match (get.maximum r) with | None | Some y end |- found; intro e; ex e quodlibet.
    + intro n.
      ex (n x (_ \disj ((refl x) \disj _))) quodlibet.
Qed.

End absence. (* Tree.Bst.Law.getting.maximum.absence *)

(* Tree.Bst.Law.getting.maximum.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (a : A) (t : Tree.Binary A),
        Proposition.Ordered R t
        -> (get.maximum t = Some a
            \Biconditional Tree.Binary.Proposition.BelongsTo a t
                \Conjunction (\forall (b : A), Tree.Binary.Proposition.BelongsTo b t
                  -> Closure.Reflexive R b a)).
Proof.
  intros A E R O a t.
  extro a.
  match t with | Leaf | Node (l by IHl) x (r by IHr) end by Tree.Binary.induction.
  - intros a o.
    divide et impera.
    + quod est absurdum.
    + intro d.
      match d with | m greatest end.
      ex m quodlibet.
  - intros a o.
    match (order_decomposition l x r o) with | below rest end.
    match rest with | above rest' end.
    match rest' with | ol or end.
    leibniz (getting.maximum.case.recurrence l x r) in |- *.
    match (get.maximum r) with | None | Some y end |- found.
    + modus aequans (getting.maximum.absence.specification r), found |- empty.
      divide et impera.
      * intro e.
        let proof xa := Option.Law.some.injectivity e.
        leibniz (symm xa) in |- *.
        lemma greatest
          : \forall (b : A),
              Tree.Binary.Proposition.BelongsTo b (Tree.Binary.Node l x r) -> Closure.Reflexive R b x.
        {
          intros b m.
          leibniz (Tree.Binary.Law.membership.case.recurrence b l x r) in m.
          match m with | mb | m' end.
          - ipso (Closure.Reflexive.Step (below b mb)).
          - match m' with | same | mr end.
            + leibniz same in |- *.
              ipso (Closure.Reflexive.Same (refl x)).
            + ex (empty b mr) quodlibet.
        }
        ipso ((_ \disj ((refl x) \disj _)) \conj greatest).
      * intro d.
        match d with | m greatest end.
        leibniz (Tree.Binary.Law.membership.case.recurrence a l x r) in m.
        match m with | ml | m' end.
        --
          let proof xa := greatest x (_ \disj ((refl x) \disj _)).
          ex (closure_exclusion a x (below a ml) xa) quodlibet.
        --
          match m' with | same | mr end.
          ++
            leibniz same in |- *.
            quod idem est.
          ++ ex (empty a mr) quodlibet.
    + let proof inner := modus aequans (IHr y or), (refl (Some y)).
      match inner with | my above' end.
      divide et impera.
      * intro e.
        let proof ya := Option.Law.some.injectivity e.
        leibniz (symm ya) in |- *.
        lemma greatest
          : \forall (b : A),
              Tree.Binary.Proposition.BelongsTo b (Tree.Binary.Node l x r) -> Closure.Reflexive R b y.
        {
          intros b m.
          leibniz (Tree.Binary.Law.membership.case.recurrence b l x r) in m.
          match m with | mb | m' end.
          - let proof facto := Ordered.transitivity b x y (below b mb) (above y my).
            ipso (Closure.Reflexive.Step facto).
          - match m' with | same | mr end.
            + leibniz same in |- *.
              ipso (Closure.Reflexive.Step (above y my)).
            + ipso (above' b mr).
        }
        ipso ((_ \disj (_ \disj my)) \conj greatest).
      * intro d.
        match d with | m greatest end.
        leibniz (Tree.Binary.Law.membership.case.recurrence a l x r) in m.
        match m with | ml | m' end.
        --
          let proof ya := greatest y (_ \disj (_ \disj my)).
          let proof ay := Ordered.transitivity a x y (below a ml) (above y my).
          ex (closure_exclusion a y ay ya) quodlibet.
        --
          match m' with | same | mr end.
          ++
            leibniz same in greatest.
            let proof yx := greatest y (_ \disj (_ \disj my)).
            ex (closure_exclusion x y (above y my) yx) quodlibet.
          ++
            lemma inside
              : \forall (b : A), Tree.Binary.Proposition.BelongsTo b r -> Closure.Reflexive R b a.
            {
              intros b mb.
              ipso (greatest b (_ \disj (_ \disj mb))).
            }
            ipso (modus aequans (IHr a or), (mr \conj inside)).
Qed.

End maximum. (* Tree.Bst.Law.getting.maximum *)

End getting. (* Tree.Bst.Law.getting *)

Module removing1. (* Tree.Bst.Law.removing *)

Module minimum. (* Tree.Bst.Law.removing.minimum *)

(* The loop of [remove.minimum] hands the tree [remove.minimum] leaves to its continuation. *)
#[local]
Lemma loop
  : \forall {A : \Universe} (t : Tree.Binary A) (k : Tree.Binary A -> Tree.Binary A),
      (fix go (t : Tree.Binary A) (k : Tree.Binary A -> Tree.Binary A) : Tree.Binary A :=
        match t with
        | Tree.Binary.Leaf                      => k Tree.Binary.Leaf
        | Tree.Binary.Node Tree.Binary.Leaf _ r => k r
        | Tree.Binary.Node l a r                =>
            go l (\fun (l' : Tree.Binary A) . k (Tree.Binary.Node l' a r))
        end)
        t k
      = k (remove.minimum t).
Proof.
  intros A t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) end by Tree.Binary.induction;
    intro k; try? [quod idem est].
  match l with | Leaf | Node ll la lr end; try? [quod idem est].
  ipso
    (trans (IHl (\fun (l' : Tree.Binary A) . k (Tree.Binary.Node l' a r))),
      (symm (congru k, (IHl (\fun (l' : Tree.Binary A) . (\identity) (Tree.Binary.Node l' a r)))))).

Qed.

Module case. (* Tree.Bst.Law.removing.minimum.case *)

(* Tree.Bst.Law.removing.minimum.case.base *)
Theorem base
  : \forall {A : \Universe}, remove.minimum (@Tree.Binary.Leaf A) = Tree.Binary.Leaf.
Proof.
  intro A.
  quod idem est.
Qed.

(* Tree.Bst.Law.removing.minimum.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (l : Tree.Binary A) (a : A) (r : Tree.Binary A),
      remove.minimum (Tree.Binary.Node l a r)
      = match get.minimum l with
        | None   => r
        | Some _ => Tree.Binary.Node (remove.minimum l) a r
        end.
Proof.
  intros A l a r.
  match l with | Leaf | Node ll la lr end.
  - quod idem est.
  - leibniz (getting.minimum.case.recurrence ll la lr) in |- *.
    let proof facto
      := removing1.minimum.loop (Tree.Binary.Node ll la lr)
          (\fun (l' : Tree.Binary A) . Tree.Binary.Node l' a r).
    match (get.minimum ll) with | None | Some x end; ipso facto.
Qed.

End case. (* Tree.Bst.Law.removing.minimum.case *)

(* This law asks for no ordered tree: on any tree, the first element in order and the tree
 * that is left hold what the tree held.
 *)
(* Tree.Bst.Law.removing.minimum.membership *)
Theorem membership
  : \forall {A : \Universe} (t : Tree.Binary A) (m : A),
      get.minimum t = Some m ->
      \forall (b : A),
        Tree.Binary.Proposition.BelongsTo b t \Biconditional b = m \Disjunction Tree.Binary.Proposition.BelongsTo b (remove.minimum t).
Proof.
  intros A t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) end by Tree.Binary.induction.
  - quod est absurdum.
  - intros m.
    leibniz
      -> (getting.minimum.case.recurrence l a r),
      -> (removing1.minimum.case.recurrence l a r)
      in |- *.
    match (get.minimum l) with | None | Some m' end |- found.
    + intros e b.
      let proof am := Option.Law.some.injectivity e.
      leibniz (symm am) in |- *.
      modus aequans (getting.minimum.absence.specification l), found |- empty.
      divide et impera.
      * intro h.
        leibniz (Tree.Binary.Law.membership.case.recurrence b l a r) in h.
        match h with | inside | h' end.
        -- ex (empty b inside) quodlibet.
        -- ipso h'.
      * intro h.
        leibniz (Tree.Binary.Law.membership.case.recurrence b l a r) in |- *.
        disj _, h.
    + intros e b.
      let proof mm := Option.Law.some.injectivity e.
      leibniz (symm mm) in |- *.
      let proof spec := IHl m' (refl (Some m')) b.
      divide et impera.
      * intro h.
        leibniz (Tree.Binary.Law.membership.case.recurrence b l a r) in h.
        match h with | inside | others end.
        --
          modus aequans spec, inside |- d.
          match d with | least | kept end.
          ++ disj least, _.
          ++ ipso (_ \disj (kept \disj _)).
        -- ipso (_ \disj (_ \disj others)).
      * intro h.
        match h with | least | h' end.
        --
          modus aequans spec, (least \disj _) |- inside.
          disj inside, _.
        --
          leibniz (Tree.Binary.Law.membership.case.recurrence b (remove.minimum l) a r) in h'.
          match h' with | kept | others end.
          ++
            modus aequans spec, (_ \disj kept) |- inside.
            disj inside, _.
          ++ disj _, others.
Qed.

(* Transitivity is the one property of [R] this law reads, so it takes
 * that alone and no comparison.
 *)
(* Tree.Bst.Law.removing.minimum.minimality *)
Theorem minimality
  : \forall {A : \Universe} {R : A -> A -> \Prop},
      (\forall (x : A) (y : A) (z : A), R x y -> R y z -> R x z) ->
      \forall (t : Tree.Binary A) (m : A),
        Proposition.Ordered R t -> get.minimum t = Some m ->
        Tree.Binary.Proposition.All (\fun (b : A) . R m b) (remove.minimum t).
Proof.
  intros A R transitive t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) end by Tree.Binary.induction.
  - quod est absurdum.
  - intros m o.
    simpl o.
    match o with | below o1 end.
    match o1 with | above o2 end.
    match o2 with | lower upper end.
    leibniz
      -> (getting.minimum.case.recurrence l a r),
      -> (removing1.minimum.case.recurrence l a r)
      in |- *.
    match (get.minimum l) with | None | Some m' end |- found.
    + intro e.
      let proof am := Option.Law.some.injectivity e.
      leibniz (symm am) in |- *.
      ipso above.
    (* The first element is in the left subtree, so it is below [a],
     * and through [a] below all of the right subtree.
     *)
    + intro e.
      let proof mm := Option.Law.some.injectivity e.
      leibniz (symm mm) in |- *.
      simpl.
      let proof smaller := IHl m' lower (refl (Some m')).
      lemma inside : Tree.Binary.Proposition.BelongsTo m' l.
      {
        modus aequans
          (removing1.minimum.membership l m' found m'), ((refl m') \disj _)
          |- member.
        ipso member.
      }
      modus aequans
        (Tree.Binary.Law.quantification.all.specification (\fun (b : A) . R b a) l), below
        |- each.
      let proof ma
        : R m' a
        := each m' inside.
      lemma beyond : Tree.Binary.Proposition.All (\fun (b : A) . R m' b) r.
      {
        let proof facto
          := Tree.Binary.Law.quantification.all.monotonicity
              (\fun (b : A) (ab : R a b) . transitive m' a b ma ab) above.
        ipso facto.
      }
      ipso (smaller \conj (ma \conj beyond)).
Qed.

(* Tree.Bst.Law.removing.minimum.preservation *)
Theorem preservation
  : \forall {A : \Universe} {R : A -> A -> \Prop} (t : Tree.Binary A),
      Proposition.Ordered R t -> Proposition.Ordered R (remove.minimum t).
Proof.
  intros A R t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) end by Tree.Binary.induction.
  - intro o.
    ipso o.
  - intro o.
    simpl o.
    match o with | below o1 end.
    match o1 with | above o2 end.
    match o2 with | lower upper end.
    leibniz (removing1.minimum.case.recurrence l a r) in |- *.
    match (get.minimum l) with | None | Some m' end |- found.
    + ipso upper.
    (* What is left of the left subtree was in it, so it is still below [a]. *)
    + simpl.
      let proof kept := IHl lower.
      modus aequans
        (Tree.Binary.Law.quantification.all.specification (\fun (b : A) . R b a) l), below
        |- each.
      lemma every : \forall (x : A), Tree.Binary.Proposition.BelongsTo x (remove.minimum l) -> R x a.
      {
        intros x member.
        modus aequans (removing1.minimum.membership l m' found x), (_ \disj member) |-
          inside.
        ipso (each x inside).
      }
      let proof after
        : Tree.Binary.Proposition.All (\fun (b : A) . R b a) (remove.minimum l)
          \Biconditional (\forall (x : A), Tree.Binary.Proposition.BelongsTo x (remove.minimum l) -> R x a)
        := Tree.Binary.Law.quantification.all.specification
            (\fun (b : A) . R b a) (remove.minimum l).
      modus aequans after, every |- smaller.
      ipso (smaller \conj (above \conj (kept \conj upper))).
Qed.

End minimum. (* Tree.Bst.Law.removing.minimum *)

Module maximum. (* Tree.Bst.Law.removing.maximum *)

(* The loop of [remove.maximum] hands the tree [remove.maximum] leaves to its continuation. *)
#[local]
Lemma loop
  : \forall {A : \Universe} (t : Tree.Binary A) (k : Tree.Binary A -> Tree.Binary A),
      (fix go (t : Tree.Binary A) (k : Tree.Binary A -> Tree.Binary A) : Tree.Binary A :=
        match t with
        | Tree.Binary.Leaf                      => k Tree.Binary.Leaf
        | Tree.Binary.Node l _ Tree.Binary.Leaf => k l
        | Tree.Binary.Node l a r                => go r (k \compose Tree.Binary.Node l a)
        end)
        t k
      = k (remove.maximum t).
Proof.
  intros A t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) end by Tree.Binary.induction;
    intro k; try? [quod idem est].
  match r with | Leaf | Node rl ra rr end; try? [quod idem est].
  ipso
    (trans (IHr (k \compose Tree.Binary.Node l a)),
      (symm (congru k, (IHr ((\identity) \compose Tree.Binary.Node l a))))).

Qed.

Module case. (* Tree.Bst.Law.removing.maximum.case *)

(* Tree.Bst.Law.removing.maximum.case.base *)
Theorem base
  : \forall {A : \Universe}, remove.maximum (@Tree.Binary.Leaf A) = Tree.Binary.Leaf.
Proof.
  intro A.
  quod idem est.
Qed.

(* Tree.Bst.Law.removing.maximum.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (l : Tree.Binary A) (a : A) (r : Tree.Binary A),
      remove.maximum (Tree.Binary.Node l a r)
      = match get.maximum r with
        | None   => l
        | Some _ => Tree.Binary.Node l a (remove.maximum r)
        end.
Proof.
  intros A l a r.
  match r with | Leaf | Node rl ra rr end.
  - quod idem est.
  - leibniz (getting.maximum.case.recurrence rl ra rr) in |- *.
    let proof facto
      := removing1.maximum.loop (Tree.Binary.Node rl ra rr) (Tree.Binary.Node l a).
    match (get.maximum rr) with | None | Some x end; ipso facto.
Qed.

End case. (* Tree.Bst.Law.removing.maximum.case *)

(* This law asks for no ordered tree: on any tree, the last element in order and the tree
 * that is left hold what the tree held.
 *)
(* Tree.Bst.Law.removing.maximum.membership *)
Theorem membership
  : \forall {A : \Universe} (t : Tree.Binary A) (m : A),
      get.maximum t = Some m ->
      \forall (b : A),
        Tree.Binary.Proposition.BelongsTo b t \Biconditional b = m \Disjunction Tree.Binary.Proposition.BelongsTo b (remove.maximum t).
Proof.
  intros A t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) end by Tree.Binary.induction.
  - quod est absurdum.
  - intros m.
    leibniz
      -> (getting.maximum.case.recurrence l a r),
      -> (removing1.maximum.case.recurrence l a r)
      in |- *.
    match (get.maximum r) with | None | Some m' end |- found.
    + intros e b.
      let proof am := Option.Law.some.injectivity e.
      leibniz (symm am) in |- *.
      modus aequans (getting.maximum.absence.specification r), found |- empty.
      divide et impera.
      * intro h.
        leibniz (Tree.Binary.Law.membership.case.recurrence b l a r) in h.
        match h with | inside | h' end.
        -- ipso (_ \disj inside).
        -- match h' with | here | beyond end.
           ++ disj here, _.
           ++ ex (empty b beyond) quodlibet.
      * intro h.
        leibniz (Tree.Binary.Law.membership.case.recurrence b l a r) in |- *.
        match h with | here | inside end.
        -- ipso (_ \disj (here \disj _)).
        -- disj inside, _.
    + intros e b.
      let proof mm := Option.Law.some.injectivity e.
      leibniz (symm mm) in |- *.
      let proof spec := IHr m' (refl (Some m')) b.
      divide et impera.
      * intro h.
        leibniz (Tree.Binary.Law.membership.case.recurrence b l a r) in h.
        match h with | inside | h' end.
        -- ipso (_ \disj (inside \disj _)).
        -- match h' with | here | beyond end.
           ++ ipso (_ \disj (_ \disj (here \disj _))).
           ++
             modus aequans spec, beyond |- d.
             match d with | greatest | kept end.
             ** disj greatest, _.
             ** ipso (_ \disj (_ \disj (_ \disj kept))).
      * intro h.
        match h with | greatest | h' end.
        --
          modus aequans spec, (greatest \disj _) |- beyond.
          ipso (_ \disj (_ \disj beyond)).
        --
          leibniz (Tree.Binary.Law.membership.case.recurrence b l a (remove.maximum r)) in h'.
          match h' with | inside | h'' end.
          ++ disj inside, _.
          ++
            match h'' with | here | kept end.
            ** ipso (_ \disj (here \disj _)).
            **
              modus aequans spec, (_ \disj kept) |- beyond.
              ipso (_ \disj (_ \disj beyond)).
Qed.

(* Transitivity is the one property of [R] this law reads, so it takes
 * that alone and no comparison.
 *)
(* Tree.Bst.Law.removing.maximum.maximality *)
Theorem maximality
  : \forall {A : \Universe} {R : A -> A -> \Prop},
      (\forall (x : A) (y : A) (z : A), R x y -> R y z -> R x z) ->
      \forall (t : Tree.Binary A) (m : A),
        Proposition.Ordered R t -> get.maximum t = Some m ->
        Tree.Binary.Proposition.All (\fun (b : A) . R b m) (remove.maximum t).
Proof.
  intros A R transitive t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) end by Tree.Binary.induction.
  - quod est absurdum.
  - intros m o.
    simpl o.
    match o with | below o1 end.
    match o1 with | above o2 end.
    match o2 with | lower upper end.
    leibniz
      -> (getting.maximum.case.recurrence l a r),
      -> (removing1.maximum.case.recurrence l a r)
      in |- *.
    match (get.maximum r) with | None | Some m' end |- found.
    + intro e.
      let proof am := Option.Law.some.injectivity e.
      leibniz (symm am) in |- *.
      ipso below.
    (* The last element is in the right subtree, so it is above [a],
     * and through [a] above all of the left subtree.
     *)
    + intro e.
      let proof mm := Option.Law.some.injectivity e.
      leibniz (symm mm) in |- *.
      simpl.
      let proof larger := IHr m' upper (refl (Some m')).
      lemma inside : Tree.Binary.Proposition.BelongsTo m' r.
      {
        modus aequans
          (removing1.maximum.membership r m' found m'), ((refl m') \disj _)
          |- member.
        ipso member.
      }
      modus aequans
        (Tree.Binary.Law.quantification.all.specification (\fun (b : A) . R a b) r), above
        |- each.
      let proof am
        : R a m'
        := each m' inside.
      lemma beyond : Tree.Binary.Proposition.All (\fun (b : A) . R b m') l.
      {
        let proof facto
          := Tree.Binary.Law.quantification.all.monotonicity
              (\fun (b : A) (ba : R b a) . transitive b a m' ba am) below.
        ipso facto.
      }
      ipso (beyond \conj (am \conj larger)).
Qed.

(* Tree.Bst.Law.removing.maximum.preservation *)
Theorem preservation
  : \forall {A : \Universe} {R : A -> A -> \Prop} (t : Tree.Binary A),
      Proposition.Ordered R t -> Proposition.Ordered R (remove.maximum t).
Proof.
  intros A R t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) end by Tree.Binary.induction.
  - intro o.
    ipso o.
  - intro o.
    simpl o.
    match o with | below o1 end.
    match o1 with | above o2 end.
    match o2 with | lower upper end.
    leibniz (removing1.maximum.case.recurrence l a r) in |- *.
    match (get.maximum r) with | None | Some m' end |- found.
    + ipso lower.
    (* What is left of the right subtree was in it, so it is still above [a]. *)
    + simpl.
      let proof kept := IHr upper.
      modus aequans
        (Tree.Binary.Law.quantification.all.specification (\fun (b : A) . R a b) r), above
        |- each.
      lemma every : \forall (x : A), Tree.Binary.Proposition.BelongsTo x (remove.maximum r) -> R a x.
      {
        intros x member.
        modus aequans (removing1.maximum.membership r m' found x), (_ \disj member) |-
          inside.
        ipso (each x inside).
      }
      let proof after
        : Tree.Binary.Proposition.All (\fun (b : A) . R a b) (remove.maximum r)
          \Biconditional (\forall (x : A), Tree.Binary.Proposition.BelongsTo x (remove.maximum r) -> R a x)
        := Tree.Binary.Law.quantification.all.specification
            (\fun (b : A) . R a b) (remove.maximum r).
      modus aequans after, every |- larger.
      ipso (below \conj (larger \conj (lower \conj kept))).
Qed.

End maximum. (* Tree.Bst.Law.removing.maximum *)

End removing1. (* Tree.Bst.Law.removing *)

Module joining. (* Tree.Bst.Law.joining *)

(* Tree.Bst.Law.joining.membership *)
Theorem membership
  : \forall {A : \Universe} (l : Tree.Binary A) (r : Tree.Binary A) (b : A),
      Tree.Binary.Proposition.BelongsTo b (join l r)
        \Biconditional Tree.Binary.Proposition.BelongsTo b l \Disjunction Tree.Binary.Proposition.BelongsTo b r.
Proof.
  intros A l r b.
  unfold join in |- *.
  match (get.minimum r) with | None | Some m end |- found.
  - modus aequans (getting.minimum.absence.specification r), found |- empty.
    divide et impera.
    + intro h.
      disj h, _.
    + intro h.
      match h with | inside | beyond end.
      * ipso inside.
      * ex (empty b beyond) quodlibet.
  - let proof spec := removing1.minimum.membership r m found b.
    divide et impera.
    + intro h.
      leibniz (Tree.Binary.Law.membership.case.recurrence b l m (remove.minimum r)) in h.
      match h with | inside | rest end.
      * disj inside, _.
      * ipso (_ \disj (modus aequans spec, rest)).
    + intro h.
      match h with | inside | beyond end.
      * disj inside, _.
      * modus aequans spec, beyond |- rest.
        disj _, rest.
Qed.

(* [b] stands between the two trees: every element of [l] is below it, and
 * every element of [r] above it.
 *)
(* Tree.Bst.Law.joining.preservation *)
Theorem preservation
  : \forall {A : \Universe} {R : A -> A -> \Prop},
      (\forall (x : A) (y : A) (z : A), R x y -> R y z -> R x z) ->
      \forall (b : A) (l : Tree.Binary A) (r : Tree.Binary A),
        Tree.Binary.Proposition.All (\fun (x : A) . R x b) l ->
        Tree.Binary.Proposition.All (\fun (x : A) . R b x) r ->
        Proposition.Ordered R l -> Proposition.Ordered R r -> Proposition.Ordered R (join l r).
Proof.
  intros A R transitive b l r below above lower upper.
  unfold join in |- *.
  match (get.minimum r) with | None | Some m end |- found.
  - ipso lower.
  - simpl.
    lemma inside : Tree.Binary.Proposition.BelongsTo m r.
    {
      modus aequans
        (removing1.minimum.membership r m found m), ((refl m) \disj _)
        |- member.
      ipso member.
    }
    modus aequans
      (Tree.Binary.Law.quantification.all.specification (\fun (x : A) . R b x) r), above
      |- each.
    let proof bm
      : R b m
      := each m inside.
    lemma smaller : Tree.Binary.Proposition.All (\fun (x : A) . R x m) l.
    {
      let proof facto
        := Tree.Binary.Law.quantification.all.monotonicity
            (\fun (x : A) (xb : R x b) . transitive x b m xb bm) below.
      ipso facto.
    }
    let proof larger := removing1.minimum.minimality transitive r m upper found.
    let proof kept := removing1.minimum.preservation r upper.
    ipso (smaller \conj (larger \conj (lower \conj kept))).
Qed.

End joining. (* Tree.Bst.Law.joining *)

Module removing2. (* Tree.Bst.Law.removing *)

(* The loop of [remove] hands the tree [remove] leaves to its continuation. *)
#[local]
Lemma loop
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (a : A) (t : Tree.Binary A) (k : Tree.Binary A -> Tree.Binary A),
      (fix go (t : Tree.Binary A) (k : Tree.Binary A -> Tree.Binary A) : Tree.Binary A :=
        match t with
        | Tree.Binary.Leaf       => k Tree.Binary.Leaf
        | Tree.Binary.Node l b r =>
            match (a <=> b) with
            | Comparison.Less    => go l (\fun (l' : Tree.Binary A) . k (Tree.Binary.Node l' b r))
            | Comparison.Equal   => k (join l r)
            | Comparison.Greater => go r (k \compose Tree.Binary.Node l b)
            end
        end)
        t k
      = k (remove a t).
Proof.
  intros A E R O a t.
  match t with | Leaf | Node (l by IHl) b (r by IHr) end by Tree.Binary.induction;
    intro k; try? [quod idem est].
  apply \delta-reduction remove to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  match (a <=> b) with | | | end.
  - ipso (trans (IHl _), (symm (congru k, (IHl _)))).
  - quod idem est.
  - ipso (trans (IHr _), (symm (congru k, (IHr _)))).
Qed.

Module case. (* Tree.Bst.Law.removing.case *)

(* Tree.Bst.Law.removing.case.base *)
Theorem base
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (a : A),
      remove a (@Tree.Binary.Leaf A) = Tree.Binary.Leaf.
Proof.
  intros A E R O a.
  quod idem est.
Qed.

(* Tree.Bst.Law.removing.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (a : A) (l : Tree.Binary A) (b : A) (r : Tree.Binary A),
      remove a (Tree.Binary.Node l b r)
      = match (a <=> b) with
        | Comparison.Less    => Tree.Binary.Node (remove a l) b r
        | Comparison.Equal   => join l r
        | Comparison.Greater => Tree.Binary.Node l b (remove a r)
        end.
Proof.
  intros A E R O a l b r.
  apply \delta-reduction remove to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  match (a <=> b) with | | | end.
  - ipso (removing2.loop a l _).
  - quod idem est.
  - ipso (removing2.loop a r _).
Qed.

End case. (* Tree.Bst.Law.removing.case *)

(* Tree.Bst.Law.removing.membership *)
Theorem membership
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (a : A) (b : A) (t : Tree.Binary A),
        Proposition.Ordered R t ->
        (Tree.Binary.Proposition.BelongsTo b (remove a t)
          \Biconditional Tree.Binary.Proposition.BelongsTo b t \Conjunction (\neg (b = a))).
Proof.
  intros A E R O a b t.
  match t with | Leaf | Node (l by IHl) c (r by IHr) end by Tree.Binary.induction.
  - intro o.
    divide et impera.
    + quod est absurdum.
    + intro h.
      match h with | f differs end.
      ex f quodlibet.
  - intro o.
    simpl o.
    match o with | below o1 end.
    match o1 with | above o2 end.
    match o2 with | lower upper end.
    modus ponens IHl, lower |- left.
    modus ponens IHr, upper |- right.
    modus aequans
      (Tree.Binary.Law.quantification.all.specification (\fun (x : A) . R x c) l), below
      |- under.
    modus aequans
      (Tree.Binary.Law.quantification.all.specification (\fun (x : A) . R c x) r), above
      |- over.
    leibniz (removing2.case.recurrence a l c r) in |- *.
    match (a <=> c) with | Less | Equal | Greater end |- k.
    (* [a] is below [c]: it is removed from the left subtree. *)
    + modus aequans (Ordered.Law.comparison.strict.specification a c), k |- ac.
      divide et impera.
      * intro h.
        leibniz (Tree.Binary.Law.membership.case.recurrence b (remove a l) c r) in h.
        match h with | m | h' end.
        --
          modus aequans left, m |- both.
          match both with | inside differs end.
          ipso ((inside \disj _) \conj differs).
        --
          match h' with | e | m end.
          ++
            lemma differs : \neg (b = a).
            {
              intro ba.
              leibniz (symm ba) in ac.
              leibniz e in ac.
              ex (Ordered.irreflexivity c ac) quodlibet.
            }
            ipso ((_ \disj (e \disj _)) \conj differs).
          ++
            lemma differs : \neg (b = a).
            {
              intro ba.
              let proof cb
                : R c b
                := over b m.
              leibniz ba in cb.
              ex (Order.Partial.Strict.Law.asymmetry a c ac cb) quodlibet.
            }
            ipso ((_ \disj (_ \disj m)) \conj differs).
      * intro h.
        match h with | present differs end.
        leibniz (Tree.Binary.Law.membership.case.recurrence b l c r) in present.
        match present with | m | rest end.
        --
          modus aequans left, (m \conj differs) |- kept.
          disj kept, _.
        -- disj _, rest.
    (* [a] is [c]: the node goes, and its two subtrees are joined. *)
    + modus aequans (Ordered.Law.comparison.equality.specification a c), k |- ac.
      let proof joined := joining.membership l r b.
      divide et impera.
      * intro h.
        modus aequans joined, h |- either.
        match either with | m | m end.
        --
          lemma differs : \neg (b = a).
          {
            intro ba.
            let proof bc
              : R b c
              := under b m.
            leibniz ba in bc.
            leibniz ac in bc.
            ex (Ordered.irreflexivity c bc) quodlibet.
          }
          ipso ((m \disj _) \conj differs).
        --
          lemma differs : \neg (b = a).
          {
            intro ba.
            let proof cb
              : R c b
              := over b m.
            leibniz ba in cb.
            leibniz ac in cb.
            ex (Ordered.irreflexivity c cb) quodlibet.
          }
          ipso ((_ \disj (_ \disj m)) \conj differs).
      * intro h.
        match h with | present differs end.
        leibniz (Tree.Binary.Law.membership.case.recurrence b l c r) in present.
        match present with | m | rest end.
        -- ipso (modus aequans joined, (m \disj _)).
        --
          match rest with | e | m end.
          ++
            trans e, (symm ac) |- ba.
            ex (differs ba) quodlibet.
          ++ ipso (modus aequans joined, (_ \disj m)).
    (* [a] is above [c]: it is removed from the right subtree. *)
    + modus aequans
        (Ordered.Law.comparison.strict.transposition.specification a c), k |- ca.
      divide et impera.
      * intro h.
        leibniz (Tree.Binary.Law.membership.case.recurrence b l c (remove a r)) in h.
        match h with | m | h' end.
        --
          lemma differs : \neg (b = a).
          {
            intro ba.
            let proof bc
              : R b c
              := under b m.
            leibniz ba in bc.
            ex (Order.Partial.Strict.Law.asymmetry a c bc ca) quodlibet.
          }
          ipso ((m \disj _) \conj differs).
        --
          match h' with | e | m end.
          ++
            lemma differs : \neg (b = a).
            {
              intro ba.
              leibniz (symm ba) in ca.
              leibniz e in ca.
              ex (Ordered.irreflexivity c ca) quodlibet.
            }
            ipso ((_ \disj (e \disj _)) \conj differs).
          ++
            modus aequans right, m |- both.
            match both with | inside differs end.
            ipso ((_ \disj (_ \disj inside)) \conj differs).
      * intro h.
        match h with | present differs end.
        leibniz (Tree.Binary.Law.membership.case.recurrence b l c r) in present.
        match present with | m | rest end.
        -- disj m, _.
        --
          match rest with | e | m end.
          ++ ipso (_ \disj (e \disj _)).
          ++
            modus aequans right, (m \conj differs) |- kept.
            ipso (_ \disj (_ \disj kept)).
Qed.

(* Tree.Bst.Law.removing.preservation *)
Theorem preservation
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (a : A) (t : Tree.Binary A), Proposition.Ordered R t -> Proposition.Ordered R (remove a t).
Proof.
  intros A E R O a t.
  match t with | Leaf | Node (l by IHl) c (r by IHr) end by Tree.Binary.induction.
  - intro o.
    leibniz (removing2.case.base a) in |- *.
    apply \delta-reduction Proposition.Ordered to |- *.
    apply \iota-reduction to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    ipso \verum.
  - intro o.
    simpl o.
    match o with | below o1 end.
    match o1 with | above o2 end.
    match o2 with | lower upper end.
    leibniz (removing2.case.recurrence a l c r) in |- *.
    match (a <=> c) with | Less | Equal | Greater end |- k.
    (* What is left of the left subtree was in it, so it is still below [c]. *)
    + simpl.
      modus ponens IHl, lower |- kept.
      modus aequans
        (Tree.Binary.Law.quantification.all.specification (\fun (x : A) . R x c) l), below
        |- under.
      lemma every : \forall (x : A), Tree.Binary.Proposition.BelongsTo x (remove a l) -> R x c.
      {
        intros x member.
        modus aequans (removing2.membership a x l lower), member |- both.
        match both with | inside differs end.
        ipso (under x inside).
      }
      let proof after
        : Tree.Binary.Proposition.All (\fun (x : A) . R x c) (remove a l)
          \Biconditional (\forall (x : A), Tree.Binary.Proposition.BelongsTo x (remove a l) -> R x c)
        := Tree.Binary.Law.quantification.all.specification
          (\fun (x : A) . R x c) (remove a l).
      modus aequans after, every |- smaller.
      ipso (smaller \conj (above \conj (kept \conj upper))).
    + let proof facto
        := joining.preservation
            (\fun (x : A) (y : A) (z : A) . Ordered.transitivity x y z)
            c l r below above lower upper.
      ipso facto.
    (* What is left of the right subtree was in it, so it is still above [c]. *)
    + simpl.
      modus ponens IHr, upper |- kept.
      modus aequans
        (Tree.Binary.Law.quantification.all.specification (\fun (x : A) . R c x) r), above
        |- over.
      lemma every : \forall (x : A), Tree.Binary.Proposition.BelongsTo x (remove a r) -> R c x.
      {
        intros x member.
        modus aequans (removing2.membership a x r upper), member |- both.
        match both with | inside differs end.
        ipso (over x inside).
      }
      let proof after
        : Tree.Binary.Proposition.All (\fun (x : A) . R c x) (remove a r)
          \Biconditional (\forall (x : A), Tree.Binary.Proposition.BelongsTo x (remove a r) -> R c x)
        := Tree.Binary.Law.quantification.all.specification
          (\fun (x : A) . R c x) (remove a r).
      modus aequans after, every |- larger.
      ipso (below \conj (larger \conj (lower \conj kept))).
Qed.

End removing2. (* Tree.Bst.Law.removing *)

Module removing := removing1 <+ removing2. (* Tree.Bst.Law.removing *)

Module floor. (* Tree.Bst.Law.floor *)

(* The loop of [floor] answers what [floor] answers, and [best] where [floor] finds nothing. *)
#[local]
Lemma loop
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (a : A) (t : Tree.Binary A) (best : Option A),
      (fix go (t : Tree.Binary A) (best : Option A) : Option A :=
        match t with
        | Tree.Binary.Leaf       => best
        | Tree.Binary.Node l b r =>
            match (a <=> b) with
            | Comparison.Less    => go l best
            | Comparison.Equal   => Some b
            | Comparison.Greater => go r (Some b)
            end
        end)
        t best
      = match floor a t with
        | None   => best
        | Some c => Some c
        end.
Proof.
  intros A E R O a t.
  match t with | Leaf | Node (l by IHl) b (r by IHr) end by Tree.Binary.induction;
    intro best; try? [quod idem est].
  apply \delta-reduction floor to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  match (a <=> b) with | | | end.
  - leibniz
      -> (IHl best),
      -> (IHl None)
      in |- *.
    match (floor a l) with | None | Some c end; quod idem est.
  - quod idem est.
  - leibniz (IHr (Some b)) in |- *.
    match (floor a r) with | None | Some c end; quod idem est.
Qed.

Module case. (* Tree.Bst.Law.floor.case *)

(* Tree.Bst.Law.floor.case.base *)
Theorem base
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (a : A),
      floor a (@Tree.Binary.Leaf A) = None.
Proof.
  intros A E R O a.
  quod idem est.
Qed.

(* Tree.Bst.Law.floor.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (a : A) (l : Tree.Binary A) (b : A) (r : Tree.Binary A),
      floor a (Tree.Binary.Node l b r)
      = match (a <=> b) with
        | Comparison.Less    => floor a l
        | Comparison.Equal   => Some b
        | Comparison.Greater =>
            match floor a r with
            | None   => Some b
            | Some c => Some c
            end
        end.
Proof.
  intros A E R O a l b r.
  apply \delta-reduction floor to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  match (a <=> b) with | | | end; try? [quod idem est].
  ipso (floor.loop a r (Some b)).
Qed.

End case. (* Tree.Bst.Law.floor.case *)

Module absence. (* Tree.Bst.Law.floor.absence *)

(* Tree.Bst.Law.floor.absence.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (k : A) (t : Tree.Binary A),
        Proposition.Ordered R t
        -> (floor k t = None \Biconditional (\forall (a : A), Tree.Binary.Proposition.BelongsTo a t -> R k a)).
Proof.
  intros A E R O k t.
  match t with | Leaf | Node (l by IHl) x (r by IHr) end by Tree.Binary.induction.
  - intro o.
    divide et impera.
    + quod est absurdum.
    + intro above.
      quod idem est.
  - intro o.
    match (order_decomposition l x r o) with | below rest end.
    match rest with | above rest' end.
    match rest' with | ol or end.
    leibniz (floor.case.recurrence k l x r) in |- *.
    match (k <=> x) with | Less | Equal | Greater end |- c.
    + let proof kx := modus aequans (Ordered.Law.comparison.strict.specification k x), c.
      divide et impera.
      * intros e a m.
        leibniz (Tree.Binary.Law.membership.case.recurrence a l x r) in m.
        match m with | ml | m' end.
        --
          modus aequans (IHl ol), e |- every.
          ipso (every a ml).
        --
          match m' with | same | mr end.
          ++
            leibniz same in |- *.
            ipso kx.
          ++
            let proof facto := Ordered.transitivity k x a kx (above a mr).
            ipso facto.
      * intro every.
        lemma left : \forall (a : A), Tree.Binary.Proposition.BelongsTo a l -> R k a.
        {
          intros a m.
          ipso (every a (m \disj _)).
        }
        ipso (modus aequans (IHl ol), left).
    + let proof kx := modus aequans (Ordered.Law.comparison.equality.specification k x), c.
      divide et impera.
      * quod est absurdum.
      * intro every.
        let proof g := every x (_ \disj ((refl x) \disj _)).
        leibniz (symm kx) in g.
        ex (Ordered.irreflexivity k g) quodlibet.
    + let proof xk
        := modus aequans (Ordered.Law.comparison.strict.transposition.specification k x), c.
      divide et impera.
      * match (floor k r) with | None | Some y end |- found;
          intro e; ex e quodlibet.
      * intro every.
        let proof g := every x (_ \disj ((refl x) \disj _)).
        ex (Order.Partial.Strict.Law.asymmetry k x g xk) quodlibet.
Qed.

End absence. (* Tree.Bst.Law.floor.absence *)

(* Tree.Bst.Law.floor.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (k : A) (a : A) (t : Tree.Binary A),
        Proposition.Ordered R t
        -> (floor k t = Some a
            \Biconditional Tree.Binary.Proposition.BelongsTo a t
                \Conjunction Closure.Reflexive R a k
                \Conjunction (\forall (b : A),
                                Tree.Binary.Proposition.BelongsTo b t -> R a b -> \neg Closure.Reflexive R b k)).
Proof.
  intros A E R O k a t.
  match t with | Leaf | Node (l by IHl) x (r by IHr) end by Tree.Binary.induction.
  - intro o.
    divide et impera.
    + quod est absurdum.
    + intro d.
      match d with | m rest end.
      ex m quodlibet.
  - intro o.
    match (order_decomposition l x r o) with | below rest end.
    match rest with | above rest' end.
    match rest' with | ol or end.
    leibniz (floor.case.recurrence k l x r) in |- *.
    match (k <=> x) with | Less | Equal | Greater end |- c.
    + let proof kx := modus aequans (Ordered.Law.comparison.strict.specification k x), c.
      divide et impera.
      * intro e.
        modus aequans (IHl ol), e |- found.
        match found with | ml rest2 end.
        match rest2 with | ak between end.
        lemma beyond
          : \forall (b : A),
              Tree.Binary.Proposition.BelongsTo b (Tree.Binary.Node l x r)
              -> R a b -> \neg Closure.Reflexive R b k.
        {
          intros b m g.
          leibniz (Tree.Binary.Law.membership.case.recurrence b l x r) in m.
          match m with | mb | m' end.
          - ipso (between b mb g).
          - match m' with | same | mb end.
            + leibniz same in |- *.
              ipso (closure_exclusion k x kx).
            + let proof kb := Ordered.transitivity k x b kx (above b mb).
              ipso (closure_exclusion k b kb).
        }
        ipso ((ml \disj _) \conj (ak \conj beyond)).
      * intro d.
        match d with | m rest2 end.
        match rest2 with | ak between end.
        leibniz (Tree.Binary.Law.membership.case.recurrence a l x r) in m.
        match m with | ml | m' end.
        --
          lemma inside
            : \forall (b : A),
                Tree.Binary.Proposition.BelongsTo b l -> R a b -> \neg Closure.Reflexive R b k.
          {
            intros b mb g.
            ipso (between b (mb \disj _) g).
          }
          let proof facto := modus aequans (IHl ol), (ml \conj (ak \conj inside)).
          ipso facto.
        --
          match m' with | same | mr end.
          ++
            leibniz same in ak.
            ex (closure_exclusion k x kx ak) quodlibet.
          ++
            let proof ka := Ordered.transitivity k x a kx (above a mr).
            ex (closure_exclusion k a ka ak) quodlibet.
    + let proof kx := modus aequans (Ordered.Law.comparison.equality.specification k x), c.
      lemma xk : Closure.Reflexive R x k.
      {
        ipso (Closure.Reflexive.Same (symm kx)).
      }
      divide et impera.
      * intro e.
        let proof xa := Option.Law.some.injectivity e.
        leibniz (symm xa) in |- *.
        lemma beyond
          : \forall (b : A),
              Tree.Binary.Proposition.BelongsTo b (Tree.Binary.Node l x r)
              -> R x b -> \neg Closure.Reflexive R b k.
        {
          intros b m g.
          leibniz (symm kx) in g.
          ipso (closure_exclusion k b g).
        }
        ipso ((_ \disj ((refl x) \disj _)) \conj (xk \conj beyond)).
      * intro d.
        match d with | m rest2 end.
        match rest2 with | ak between end.
        leibniz (Tree.Binary.Law.membership.case.recurrence a l x r) in m.
        match m with | ml | m' end.
        -- ex (between x (_ \disj ((refl x) \disj _)) (below a ml) xk) quodlibet.
        --
          match m' with | same | mr end.
          ++
            leibniz same in |- *.
            quod idem est.
          ++
            leibniz kx in ak.
            ex (closure_exclusion x a (above a mr) ak) quodlibet.
    + let proof xk
        := modus aequans (Ordered.Law.comparison.strict.transposition.specification k x), c.
      divide et impera.
      * match (floor k r) with | None | Some y end |- found.
        --
          intro e.
          let proof xa := Option.Law.some.injectivity e.
          leibniz (symm xa) in |- *.
          modus aequans (floor.absence.specification k r or), found |- higher.
          lemma beyond
            : \forall (b : A),
                Tree.Binary.Proposition.BelongsTo b (Tree.Binary.Node l x r)
                -> R x b -> \neg Closure.Reflexive R b k.
          {
            intros b m g.
            leibniz (Tree.Binary.Law.membership.case.recurrence b l x r) in m.
            match m with | mb | m' end.
            - let proof bx := below b mb.
              ex (Order.Partial.Strict.Law.asymmetry b x bx g) quodlibet.
            - match m' with | same | mr end.
              + leibniz same in g.
                ex (Ordered.irreflexivity x g) quodlibet.
              + ipso (closure_exclusion k b (higher b mr)).
          }
          ipso ((_ \disj ((refl x) \disj _)) \conj ((Closure.Reflexive.Step xk) \conj beyond)).
        --
          intro e.
          modus aequans (IHr or), e |- inner.
          match inner with | mr rest2 end.
          match rest2 with | ak between end.
          lemma beyond
            : \forall (b : A),
                Tree.Binary.Proposition.BelongsTo b (Tree.Binary.Node l x r)
                -> R a b -> \neg Closure.Reflexive R b k.
          {
            intros b m g.
            leibniz (Tree.Binary.Law.membership.case.recurrence b l x r) in m.
            match m with | mb | m' end.
            - let proof bx := below b mb.
              let proof xa := above a mr.
              let proof under := Ordered.transitivity b x a bx xa.
              ex (Order.Partial.Strict.Law.asymmetry a b g under) quodlibet.
            - match m' with | same | mb end.
              + leibniz same in g.
                let proof xa := above a mr.
                ex (Order.Partial.Strict.Law.asymmetry a x g xa) quodlibet.
              + ipso (between b mb g).
          }
          ipso ((_ \disj (_ \disj mr)) \conj (ak \conj beyond)).
      * intro d.
        match d with | m rest2 end.
        match rest2 with | ak between end.
        leibniz (Tree.Binary.Law.membership.case.recurrence a l x r) in m.
        match m with | ml | m' end.
        --
          let proof xk' := between x (_ \disj ((refl x) \disj _)) (below a ml).
          ex (xk' (Closure.Reflexive.Step xk)) quodlibet.
        --
          match m' with | same | mr end.
          ++
            leibniz same in between |- *.
            lemma higher : \forall (b : A), Tree.Binary.Proposition.BelongsTo b r -> R k b.
            {
              intros b mb.
              let proof n := between b (_ \disj (_ \disj mb)) (above b mb).
              ipso (closure_complement k b n).
            }
            modus aequans (floor.absence.specification k r or), higher |- none.
            leibniz none in |- *.
            quod idem est.
          ++
            lemma inside
              : \forall (b : A),
                  Tree.Binary.Proposition.BelongsTo b r -> R a b -> \neg Closure.Reflexive R b k.
            {
              intros b mb g.
              ipso (between b (_ \disj (_ \disj mb)) g).
            }
            modus aequans (IHr or), (mr \conj (ak \conj inside)) |- found.
            leibniz found in |- *.
            quod idem est.
Qed.

End floor. (* Tree.Bst.Law.floor *)

Module ceiling. (* Tree.Bst.Law.ceiling *)

(* The loop of [ceiling] answers what [ceiling] answers, and [best] where [ceiling] finds
 * nothing.
 *)
#[local]
Lemma loop
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (a : A) (t : Tree.Binary A) (best : Option A),
      (fix go (t : Tree.Binary A) (best : Option A) : Option A :=
        match t with
        | Tree.Binary.Leaf       => best
        | Tree.Binary.Node l b r =>
            match (a <=> b) with
            | Comparison.Less    => go l (Some b)
            | Comparison.Equal   => Some b
            | Comparison.Greater => go r best
            end
        end)
        t best
      = match ceiling a t with
        | None   => best
        | Some c => Some c
        end.
Proof.
  intros A E R O a t.
  match t with | Leaf | Node (l by IHl) b (r by IHr) end by Tree.Binary.induction;
    intro best; try? [quod idem est].
  apply \delta-reduction ceiling to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  match (a <=> b) with | | | end.
  - leibniz (IHl (Some b)) in |- *.
    match (ceiling a l) with | None | Some c end; quod idem est.
  - quod idem est.
  - leibniz
      -> (IHr best),
      -> (IHr None)
      in |- *.
    match (ceiling a r) with | None | Some c end; quod idem est.
Qed.

Module case. (* Tree.Bst.Law.ceiling.case *)

(* Tree.Bst.Law.ceiling.case.base *)
Theorem base
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (a : A),
      ceiling a (@Tree.Binary.Leaf A) = None.
Proof.
  intros A E R O a.
  quod idem est.
Qed.

(* Tree.Bst.Law.ceiling.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (a : A) (l : Tree.Binary A) (b : A) (r : Tree.Binary A),
      ceiling a (Tree.Binary.Node l b r)
      = match (a <=> b) with
        | Comparison.Less    =>
            match ceiling a l with
            | None   => Some b
            | Some c => Some c
            end
        | Comparison.Equal   => Some b
        | Comparison.Greater => ceiling a r
        end.
Proof.
  intros A E R O a l b r.
  apply \delta-reduction ceiling to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  match (a <=> b) with | | | end; try? [quod idem est].
  ipso (ceiling.loop a l (Some b)).
Qed.

End case. (* Tree.Bst.Law.ceiling.case *)

Module absence. (* Tree.Bst.Law.ceiling.absence *)

(* Tree.Bst.Law.ceiling.absence.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (k : A) (t : Tree.Binary A),
        Proposition.Ordered R t
        -> (ceiling k t = None \Biconditional (\forall (a : A), Tree.Binary.Proposition.BelongsTo a t -> R a k)).
Proof.
  intros A E R O k t.
  match t with | Leaf | Node (l by IHl) x (r by IHr) end by Tree.Binary.induction.
  - intro o.
    divide et impera.
    + quod est absurdum.
    + intro below.
      quod idem est.
  - intro o.
    match (order_decomposition l x r o) with | below rest end.
    match rest with | above rest' end.
    match rest' with | ol or end.
    leibniz (ceiling.case.recurrence k l x r) in |- *.
    match (k <=> x) with | Less | Equal | Greater end |- c.
    + let proof kx := modus aequans (Ordered.Law.comparison.strict.specification k x), c.
      divide et impera.
      * match (ceiling k l) with | None | Some y end |- found;
          intro e; ex e quodlibet.
      * intro every.
        let proof g := every x (_ \disj ((refl x) \disj _)).
        ex (Order.Partial.Strict.Law.asymmetry k x kx g) quodlibet.
    + let proof kx := modus aequans (Ordered.Law.comparison.equality.specification k x), c.
      divide et impera.
      * quod est absurdum.
      * intro every.
        let proof g := every x (_ \disj ((refl x) \disj _)).
        leibniz (symm kx) in g.
        ex (Ordered.irreflexivity k g) quodlibet.
    + let proof xk
        := modus aequans (Ordered.Law.comparison.strict.transposition.specification k x), c.
      divide et impera.
      * intros e a m.
        leibniz (Tree.Binary.Law.membership.case.recurrence a l x r) in m.
        match m with | ml | m' end.
        --
          let proof facto := Ordered.transitivity a x k (below a ml) xk.
          ipso facto.
        --
          match m' with | same | mr end.
          ++
            leibniz same in |- *.
            ipso xk.
          ++
            modus aequans (IHr or), e |- every.
            ipso (every a mr).
      * intro every.
        lemma right : \forall (a : A), Tree.Binary.Proposition.BelongsTo a r -> R a k.
        {
          intros a m.
          ipso (every a (_ \disj (_ \disj m))).
        }
        ipso (modus aequans (IHr or), right).
Qed.

End absence. (* Tree.Bst.Law.ceiling.absence *)

(* Tree.Bst.Law.ceiling.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (k : A) (a : A) (t : Tree.Binary A),
        Proposition.Ordered R t
        -> (ceiling k t = Some a
            \Biconditional Tree.Binary.Proposition.BelongsTo a t
                \Conjunction Closure.Reflexive R k a
                \Conjunction (\forall (b : A),
                                Tree.Binary.Proposition.BelongsTo b t -> R b a -> \neg Closure.Reflexive R k b)).
Proof.
  intros A E R O k a t.
  match t with | Leaf | Node (l by IHl) x (r by IHr) end by Tree.Binary.induction.
  - intro o.
    divide et impera.
    + quod est absurdum.
    + intro d.
      match d with | m rest end.
      ex m quodlibet.
  - intro o.
    match (order_decomposition l x r o) with | below rest end.
    match rest with | above rest' end.
    match rest' with | ol or end.
    leibniz (ceiling.case.recurrence k l x r) in |- *.
    match (k <=> x) with | Less | Equal | Greater end |- c.
    + let proof kx := modus aequans (Ordered.Law.comparison.strict.specification k x), c.
      divide et impera.
      * match (ceiling k l) with | None | Some y end |- found.
        --
          intro e.
          let proof xa := Option.Law.some.injectivity e.
          leibniz (symm xa) in |- *.
          modus aequans (ceiling.absence.specification k l ol), found |- lower.
          lemma beyond
            : \forall (b : A),
                Tree.Binary.Proposition.BelongsTo b (Tree.Binary.Node l x r)
                -> R b x -> \neg Closure.Reflexive R k b.
          {
            intros b m g.
            leibniz (Tree.Binary.Law.membership.case.recurrence b l x r) in m.
            match m with | mb | m' end.
            - ipso (closure_exclusion b k (lower b mb)).
            - match m' with | same | mr end.
              + leibniz same in g.
                ex (Ordered.irreflexivity x g) quodlibet.
              + let proof xb := above b mr.
                ex (Order.Partial.Strict.Law.asymmetry x b xb g) quodlibet.
          }
          ipso ((_ \disj ((refl x) \disj _)) \conj ((Closure.Reflexive.Step kx) \conj beyond)).
        --
          intro e.
          modus aequans (IHl ol), e |- inner.
          match inner with | ml rest2 end.
          match rest2 with | ak between end.
          lemma beyond
            : \forall (b : A),
                Tree.Binary.Proposition.BelongsTo b (Tree.Binary.Node l x r)
                -> R b a -> \neg Closure.Reflexive R k b.
          {
            intros b m g.
            leibniz (Tree.Binary.Law.membership.case.recurrence b l x r) in m.
            match m with | mb | m' end.
            - ipso (between b mb g).
            - match m' with | same | mb end.
              + leibniz same in g.
                let proof ax := below a ml.
                ex (Order.Partial.Strict.Law.asymmetry x a g ax) quodlibet.
              + let proof ax := below a ml.
                let proof xb := above b mb.
                let proof over := Ordered.transitivity a x b ax xb.
                ex (Order.Partial.Strict.Law.asymmetry b a g over) quodlibet.
          }
          ipso ((ml \disj _) \conj (ak \conj beyond)).
      * intro d.
        match d with | m rest2 end.
        match rest2 with | ak between end.
        leibniz (Tree.Binary.Law.membership.case.recurrence a l x r) in m.
        match m with | ml | m' end.
        --
          lemma inside
            : \forall (b : A),
                Tree.Binary.Proposition.BelongsTo b l -> R b a -> \neg Closure.Reflexive R k b.
          {
            intros b mb g.
            ipso (between b (mb \disj _) g).
          }
          modus aequans (IHl ol), (ml \conj (ak \conj inside)) |- found.
          leibniz found in |- *.
          quod idem est.
        --
          match m' with | same | mr end.
          ++
            leibniz same in between |- *.
            lemma lower : \forall (b : A), Tree.Binary.Proposition.BelongsTo b l -> R b k.
            {
              intros b mb.
              let proof n := between b (mb \disj _) (below b mb).
              ipso (closure_complement b k n).
            }
            modus aequans (ceiling.absence.specification k l ol), lower |- none.
            leibniz none in |- *.
            quod idem est.
          ++
            let proof kx' := between x (_ \disj ((refl x) \disj _)) (above a mr).
            ex (kx' (Closure.Reflexive.Step kx)) quodlibet.
    + let proof kx := modus aequans (Ordered.Law.comparison.equality.specification k x), c.
      lemma kx' : Closure.Reflexive R k x.
      {
        ipso (Closure.Reflexive.Same kx).
      }
      divide et impera.
      * intro e.
        let proof xa := Option.Law.some.injectivity e.
        leibniz (symm xa) in |- *.
        lemma beyond
          : \forall (b : A),
              Tree.Binary.Proposition.BelongsTo b (Tree.Binary.Node l x r)
              -> R b x -> \neg Closure.Reflexive R k b.
        {
          intros b m g.
          leibniz (symm kx) in g.
          ipso (closure_exclusion b k g).
        }
        ipso ((_ \disj ((refl x) \disj _)) \conj (kx' \conj beyond)).
      * intro d.
        match d with | m rest2 end.
        match rest2 with | ak between end.
        leibniz (Tree.Binary.Law.membership.case.recurrence a l x r) in m.
        match m with | ml | m' end.
        --
          leibniz kx in ak.
          ex (closure_exclusion a x (below a ml) ak) quodlibet.
        --
          match m' with | same | mr end.
          ++
            leibniz same in |- *.
            quod idem est.
          ++ ex (between x (_ \disj ((refl x) \disj _)) (above a mr) kx') quodlibet.
    + let proof xk
        := modus aequans (Ordered.Law.comparison.strict.transposition.specification k x), c.
      divide et impera.
      * intro e.
        modus aequans (IHr or), e |- inner.
        match inner with | mr rest2 end.
        match rest2 with | ak between end.
        lemma beyond
          : \forall (b : A),
              Tree.Binary.Proposition.BelongsTo b (Tree.Binary.Node l x r)
              -> R b a -> \neg Closure.Reflexive R k b.
        {
          intros b m g.
          leibniz (Tree.Binary.Law.membership.case.recurrence b l x r) in m.
          match m with | mb | m' end.
          - let proof bk := Ordered.transitivity b x k (below b mb) xk.
            ipso (closure_exclusion b k bk).
          - match m' with | same | mb end.
            + leibniz same in |- *.
              ipso (closure_exclusion x k xk).
            + ipso (between b mb g).
        }
        ipso ((_ \disj (_ \disj mr)) \conj (ak \conj beyond)).
      * intro d.
        match d with | m rest2 end.
        match rest2 with | ak between end.
        leibniz (Tree.Binary.Law.membership.case.recurrence a l x r) in m.
        match m with | ml | m' end.
        --
          let proof ak' := Ordered.transitivity a x k (below a ml) xk.
          ex (closure_exclusion a k ak' ak) quodlibet.
        --
          match m' with | same | mr end.
          ++
            leibniz same in ak.
            ex (closure_exclusion x k xk ak) quodlibet.
          ++
            lemma inside
              : \forall (b : A),
                  Tree.Binary.Proposition.BelongsTo b r -> R b a -> \neg Closure.Reflexive R k b.
            {
              intros b mb g.
              ipso (between b (_ \disj (_ \disj mb)) g).
            }
            let proof facto := modus aequans (IHr or), (mr \conj (ak \conj inside)).
            ipso facto.
Qed.

End ceiling. (* Tree.Bst.Law.ceiling *)

End Law. (* Tree.Bst.Law *)

End Bst. (* Tree.Bst *)

End Tree. (* Tree *)
