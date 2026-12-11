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
From Principia Require Import Types.Typeclass.Container.
From Principia Require Import Types.Typeclass.Iterable.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Sized.

Module Tree. (* Tree *)

(* A search tree is a [Tree.Binary] whose elements stand in order: at every
 * node the left subtree holds what is below the node's element, and the
 * right subtree what is above it. The module adds no type: it holds that
 * rule as a proposition, and the operations that rely on it.
 *)
Module Bst. (* Tree.Bst *)

(* A node speaks of its whole subtrees, through [Tree.Binary.All], and not
 * of its two children alone: a child below its parent may still have a
 * descendant above it.
 *)
(* Tree.Bst.Ordered *)
(* [\forall {A : \Universe}, (A -> A -> \Prop) -> Tree.Binary A -> \Prop] *)
Fixpoint Ordered {A : \Universe} (lt : A -> A -> \Prop) (t : Tree.Binary A) : \Prop :=
  match t with
  | Tree.Binary.Leaf       => \Verum
  | Tree.Binary.Node l a r =>
      Tree.Binary.All (fun (b : A) . lt b a) l
      \Conjunction Tree.Binary.All (fun (b : A) . lt a b) r
      \Conjunction Ordered lt l
      \Conjunction Ordered lt r
  end.

Module test. (* Tree.Bst.test *)

(* The test that a tree is ordered, answered as a [Bool]: at every node each element of the
 * left subtree is less than the node's, and the node's is less than each element of the
 * right subtree.
 *)
(* Tree.Bst.test.ordered *)
(* [\forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop},
 *    Ordered.Ordered lt -> Tree.Binary A -> Bool]
 *)
Fixpoint ordered {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop} {O : Ordered.Ordered lt}
  (t : Tree.Binary A) : Bool :=
  match t with
  | Tree.Binary.Leaf       => true
  | Tree.Binary.Node l a r =>
      (Tree.Binary.all
          (fun (b : A) . (b \less_than a))
          l) \and
        ((Tree.Binary.all
            (fun (b : A) . (a \less_than b))
            r) \and
          ((ordered l) \and (ordered r)))
  end.

(* [a <=> b] picks one subtree at each node, so the search follows one path
 * and never reads the other subtree. Its answer is the tree's membership
 * only where the tree is [Ordered].
 *)
(* Tree.Bst.test.member *)
(* [\forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop},
 *    Ordered.Ordered lt -> A -> Tree.Binary A -> Bool]
 *)
Fixpoint member {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop} {O : Ordered.Ordered lt}
  (a : A) (t : Tree.Binary A) : Bool :=
  match t with
  | Tree.Binary.Leaf       => false
  | Tree.Binary.Node l b r =>
      match (a <=> b) with
      | Comparison.Less    => member a l
      | Comparison.Equal   => true
      | Comparison.Greater => member a r
      end
  end.

End test. (* Tree.Bst.test *)

(* [insert] walks the path [test.member] walks and puts [a] at the leaf it
 * ends on. An element the tree already holds is not added again, so the
 * tree holds each element once.
 *)
(* Tree.Bst.insert *)
(* [\forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop},
 *    Ordered.Ordered lt -> A -> Tree.Binary A -> Tree.Binary A]
 *)
Fixpoint insert {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop} {O : Ordered.Ordered lt}
  (a : A) (t : Tree.Binary A)
  : Tree.Binary A :=
  match t with
  | Tree.Binary.Leaf       => Tree.Binary.Node Tree.Binary.Leaf a Tree.Binary.Leaf
  | Tree.Binary.Node l b r =>
      match (a <=> b) with
      | Comparison.Less    => Tree.Binary.Node (insert a l) b r
      | Comparison.Equal   => Tree.Binary.Node l b r
      | Comparison.Greater => Tree.Binary.Node l b (insert a r)
      end
  end.

Module pop. (* Tree.Bst.pop *)

(* The smallest element of an ordered tree is its leftmost one.
 * [pop.minimum] answers with it and with the tree that is left, and with
 * [None] on a leaf.
 *)
(* Tree.Bst.pop.minimum *)
(* [\forall {A : \Universe}, Tree.Binary A -> Option (A \Product Tree.Binary A)] *)
Fixpoint minimum {A : \Universe} (t : Tree.Binary A) : Option (A \Product Tree.Binary A) :=
  match t with
  | Tree.Binary.Leaf       => None
  | Tree.Binary.Node l a r =>
      match minimum l with
      | None         => Some (a \product r)
      | Some (m \product l') => Some (m \product (Tree.Binary.Node l' a r))
      end
  end.

End pop. (* Tree.Bst.pop *)

(* One tree out of two, for an [l] that lies wholly below [r]: the smallest
 * element of [r] becomes the root, the one element that may stand between
 * the two.
 *)
(* Tree.Bst.join *)
(* [\forall {A : \Universe}, Tree.Binary A -> Tree.Binary A -> Tree.Binary A] *)
Definition join := fun {A : \Universe} (l : Tree.Binary A) (r : Tree.Binary A) .
  match pop.minimum r with
  | None                 => l
  | Some (m \product r') => Tree.Binary.Node l m r'
  end.

(* [remove] walks the path [test.member] walks. Where it finds [a], the node
 * goes and its two subtrees are joined.
 *)
(* Tree.Bst.remove *)
(* [\forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop},
 *    Ordered.Ordered lt -> A -> Tree.Binary A -> Tree.Binary A]
 *)
Fixpoint remove {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop} {O : Ordered.Ordered lt}
  (a : A) (t : Tree.Binary A)
  : Tree.Binary A :=
  match t with
  | Tree.Binary.Leaf       => Tree.Binary.Leaf
  | Tree.Binary.Node l b r =>
      match (a <=> b) with
      | Comparison.Less    => Tree.Binary.Node (remove a l) b r
      | Comparison.Equal   => join l r
      | Comparison.Greater => Tree.Binary.Node l b (remove a r)
      end
  end.

(* The first element in order, the leftmost one; [None] on a leaf. *)
(* Tree.Bst.minimum *)
(* [\forall {A : \Universe}, Tree.Binary A -> Option A] *)
Fixpoint minimum {A : \Universe} (t : Tree.Binary A) : Option A :=
  match t with
  | Tree.Binary.Leaf       => None
  | Tree.Binary.Node l a _ =>
      match minimum l with
      | None   => Some a
      | Some m => Some m
      end
  end.

(* The last element in order, the rightmost one; [None] on a leaf. *)
(* Tree.Bst.maximum *)
(* [\forall {A : \Universe}, Tree.Binary A -> Option A] *)
Fixpoint maximum {A : \Universe} (t : Tree.Binary A) : Option A :=
  match t with
  | Tree.Binary.Leaf       => None
  | Tree.Binary.Node _ a r =>
      match maximum r with
      | None   => Some a
      | Some m => Some m
      end
  end.

(* The greatest element at or below [a], found on the one path that [(<=>) a] picks; [None]
 * where every element is above [a].
 *)
(* Tree.Bst.floor *)
(* [\forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop},
 *    Ordered.Ordered lt -> A -> Tree.Binary A -> Option A]
 *)
Fixpoint floor {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop} {O : Ordered.Ordered lt}
  (a : A) (t : Tree.Binary A) : Option A :=
  match t with
  | Tree.Binary.Leaf       => None
  | Tree.Binary.Node l b r =>
      match (a <=> b) with
      | Comparison.Less    => floor a l
      | Comparison.Equal   => Some b
      | Comparison.Greater =>
          match floor a r with
          | None   => Some b
          | Some c => Some c
          end
      end
  end.

(* The least element at or above [a], found on the one path that [(<=>) a] picks; [None]
 * where every element is below [a].
 *)
(* Tree.Bst.ceiling *)
(* [\forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop},
 *    Ordered.Ordered lt -> A -> Tree.Binary A -> Option A]
 *)
Fixpoint ceiling {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop} {O : Ordered.Ordered lt}
  (a : A) (t : Tree.Binary A) : Option A :=
  match t with
  | Tree.Binary.Leaf       => None
  | Tree.Binary.Node l b r =>
      match (a <=> b) with
      | Comparison.Less    =>
          match ceiling a l with
          | None   => Some b
          | Some c => Some c
          end
      | Comparison.Equal   => Some b
      | Comparison.Greater => ceiling a r
      end
  end.

Module Law. (* Tree.Bst.Law *)

Module order. (* Tree.Bst.Law.order *)

(* Tree.Bst.Law.order.reflection *)
Theorem reflection
  : \forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop} {O : Ordered.Ordered lt}
      (t : Tree.Binary A), Assert (test.ordered t) \Biconditional Ordered lt t.
Proof.
  intros A E lt O t.
  lemma equal : \forall (x : &A) (y : &A), Assert (x \less_than y) \Biconditional &lt x y.
  {
    intros x y.
    ipso (Biconditional.Law.transitivity (Assert.Law.specification _) (Ordered.reflection &x &y)).
  }
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction.
  - simpl in |- *.
    ipso (Biconditional.Law.reflexivity _).
  - simpl in |- *.
    divide et impera.
    + intro h.
      modus aequans (Assert.Law.conjunction _ _), &h |- h1.
      match &h1 with | hb h2 end.
      modus aequans (Assert.Law.conjunction _ _), &h2 |- h3.
      match &h3 with | ha h4 end.
      modus aequans (Assert.Law.conjunction _ _), &h4 |- h5.
      match &h5 with | ol or end.
      modus aequans (Tree.Binary.Law.quantification.all.reflection _ &l), &hb |- bl.
      modus aequans (Tree.Binary.Law.quantification.all.reflection _ &r), &ha |- ar.
      let proof facto
        := (Tree.Binary.Law.quantification.all.monotonicity
              (fun (x : &A) . Biconditional.Law.forward.elimination (&equal x &a)) &bl) \conj
            ((Tree.Binary.Law.quantification.all.monotonicity
                (fun (x : &A) . Biconditional.Law.forward.elimination (&equal &a x)) &ar) \conj
              ((modus aequans &IHl, &ol) \conj (modus aequans &IHr, &or))).
      ipso facto.
    + intro h.
      match &h with | bl h2 end.
      match &h2 with | ar h3 end.
      match &h3 with | ol or end.
      let proof bl'
        := Tree.Binary.Law.quantification.all.monotonicity
            (fun (x : &A) . Biconditional.Law.backward.elimination (&equal x &a)) &bl.
      let proof ar'
        := Tree.Binary.Law.quantification.all.monotonicity
            (fun (x : &A) . Biconditional.Law.backward.elimination (&equal &a x)) &ar.
      modus aequans (Tree.Binary.Law.quantification.all.reflection _ &l), &bl' |- hb.
      modus aequans (Tree.Binary.Law.quantification.all.reflection _ &r), &ar' |- ha.
      modus aequans &IHl, &ol |- il.
      modus aequans &IHr, &or |- ir.
      modus aequans (Assert.Law.conjunction _ _), (&il \conj &ir) |- h5.
      modus aequans (Assert.Law.conjunction _ _), (&ha \conj &h5) |- h4.
      ipso (modus aequans (Assert.Law.conjunction _ _), (&hb \conj &h4)).
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Tree.Bst.Law.order.reflection) :: known ().

(* An ordered tree lists its elements in increasing order. *)
(* Tree.Bst.Law.order.sortedness *)
Theorem sortedness
  : \forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop} {O : Ordered.Ordered lt}
      (t : Tree.Binary A),
        Ordered lt t -> List.Sorted (\less_than) (Tree.Binary.convert.into.list t).
Proof.
  intros A E lt O t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction.
  - intro o.
    simpl in |- *.
    ipso I.
  - intro o.
    let proof o0 := simpl &o.
    match &o0 with | al rest end.
    match &rest with | ar rest' end.
    match &rest' with | ol or end.
    modus aequans (Tree.Binary.Law.conversion.all _ _), &al |- al'.
    modus aequans (Tree.Binary.Law.conversion.all _ _), &ar |- ar'.
    lemma below
      : List.All
          (fun (x : &A) . (x \less_than &a) = true) (Tree.Binary.convert.into.list &l).
    {
      let proof facto
        := List.Law.quantification.all.monotonicity
            (fun (x : &A) (h : &lt x &a) . modus aequans (Ordered.reflection x &a), h)
            &al'.
      ipso facto.
    }
    lemma above
      : List.All
          (fun (x : &A) . (&a \less_than x) = true) (Tree.Binary.convert.into.list &r).
    {
      let proof facto
        := List.Law.quantification.all.monotonicity
            (fun (x : &A) (h : &lt &a x) . modus aequans (Ordered.reflection &a x), h)
            &ar'.
      ipso facto.
    }
    simpl in |- *.
    let proof facto
      := List.Law.sortedness.concatenation
          (\less_than) Ordered.Law.order.strict.transitivity (Tree.Binary.convert.into.list &l) &a
          (Tree.Binary.convert.into.list &r) (&IHl &ol) (&IHr &or) &below &above.
    ipso facto.
Qed.

(* A tree is ordered exactly when it lists its elements in increasing order. *)
(* Tree.Bst.Law.order.characterization *)
Theorem characterization
  : \forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop} {O : Ordered.Ordered lt}
      (t : Tree.Binary A),
        Ordered lt t \Biconditional List.Sorted (\less_than) (Tree.Binary.convert.into.list t).
Proof.
  intros A E lt O t.
  lemma backward
    : \forall (u : Tree.Binary &A),
        List.Sorted (\less_than) (Tree.Binary.convert.into.list u) -> Ordered &lt u.
  {
    intro u.
    match &u with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction.
    - intro s.
      simpl in |- *.
      ipso I.
    - intro s.
      let proof s0 := simpl &s.
      let proof parts := List.Law.sortedness.decomposition (\less_than) _ &a _ &s0.
      match &parts with | sl rest end.
      match &rest with | sr rest' end.
      match &rest' with | al ar end.
      let proof al'
        := List.Law.quantification.all.monotonicity
            (fun (b : &A) (h : (b \less_than &a) = true) . modus aequans (Ordered.reflection b &a), h)
            &al.
      let proof ar'
        := List.Law.quantification.all.monotonicity
            (fun (b : &A) (h : (&a \less_than b) = true) . modus aequans (Ordered.reflection &a b), h)
            &ar.
      modus aequans (Tree.Binary.Law.conversion.all _ &l), &al' |- below.
      modus aequans (Tree.Binary.Law.conversion.all _ &r), &ar' |- above.
      simpl in |- *.
      ipso (&below \conj &above \conj (&IHl &sl) \conj (&IHr &sr)).
  }
  ipso ((order.sortedness &t) \iff (&backward &t)).
Qed.

End order. (* Tree.Bst.Law.order *)

Module search. (* Tree.Bst.Law.search *)

(* Tree.Bst.Law.search.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop} {O : Ordered.Ordered lt}
      (a : A) (t : Tree.Binary A),
        Ordered lt t -> (test.member a t = true \Biconditional Tree.Binary.Contains a t).
Proof.
  intros A E lt O a t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) end per Tree.Binary.induction.
  - intro o.
    simpl in |- *.
    divide et impera.
    + quod est absurdum.
    + intro f.
      ex &f quodlibet.
  - intro o.
    simpl in &o.
    match &o with | below o1 end.
    match &o1 with | above o2 end.
    match &o2 with | lower upper end.
    modus ponens &IHl, &lower |- left.
    modus ponens &IHr, &upper |- right.
    simpl in |- *.
    match (&a <=> &b) with | Less | Equal | Greater end |- c.
    (* [a] is below [b]: it is in the left subtree or nowhere. *)
    + modus aequans (Ordered.Law.comparison.strict.specification &a &b), &c |- ab.
      divide et impera.
      * intro e.
        modus aequans &left, &e |- m.
        disj &m, _.
      * intro h.
        match &h with | m | h' end.
        -- ipso (modus aequans &left, &m).
        --
          match &h' with | e | m end.
          ++
            leibniz &e in &ab.
            ex (Ordered.irreflexivity &b &ab) quodlibet.
          ++
            modus aequans
              (Tree.Binary.Law.quantification.all.specification (fun (x : &A) . &lt &b x) &r),
              &above
              |- each.
            let proof ba
              : &lt &b &a
              := &each &a &m.
            ex (Order.Partial.Strict.Law.asymmetry &a &b &ab &ba) quodlibet.
    (* [a] is [b]: it is found at this node. *)
    + modus aequans (Ordered.Law.comparison.equality.specification &a &b), &c |- e.
      divide et impera.
      * intro h.
        ipso (_ \disj (&e \disj _)).
      * intro h.
        quod idem est.
    (* [a] is above [b]: it is in the right subtree or nowhere. *)
    + modus aequans
        (Ordered.Law.comparison.strict.transposition.specification &a &b), &c |- ba.
      divide et impera.
      * intro e.
        modus aequans &right, &e |- m.
        ipso (_ \disj (_ \disj &m)).
      * intro h.
        match &h with | m | h' end.
        --
          modus aequans
          (Tree.Binary.Law.quantification.all.specification (fun (x : &A) . &lt x &b) &l),
          &below
          |- each.
          let proof ab
            : &lt &a &b
            := &each &a &m.
          ex (Order.Partial.Strict.Law.asymmetry &a &b &ab &ba) quodlibet.
        --
          match &h' with | e | m end.
          ++
            leibniz &e in &ba.
            ex (Ordered.irreflexivity &b &ba) quodlibet.
          ++ ipso (modus aequans &right, &m).
Qed.

End search. (* Tree.Bst.Law.search *)

Module insertion. (* Tree.Bst.Law.insertion *)

(* A predicate holds of every element after [insert] exactly when it holds
 * of the new element and of every element before.
 *)
(* Tree.Bst.Law.insertion.all *)
Theorem all
  : \forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop} {O : Ordered.Ordered lt}
      (P : A -> \Prop) (a : A) (t : Tree.Binary A),
        Tree.Binary.All P (insert a t) \Biconditional P a \Conjunction Tree.Binary.All P t.
Proof.
  intros A E lt O P a t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) end per Tree.Binary.induction.
  - simpl in |- *.
    divide et impera.
    + intro h.
      match &h with | v h' end.
      match &h' with | pa v' end.
      ipso (&pa \conj I).
    + intro h.
      match &h with | pa v end.
      ipso (I \conj (&pa \conj I)).
  - simpl in |- *.
    match (&a <=> &b) with | Less | Equal | Greater end |- c.
    + simpl in |- *.
      divide et impera.
      * intro h.
        match &h with | inserted rest end.
        modus aequans &IHl, &inserted |- both.
        match &both with | pa pl end.
        ipso (&pa \conj (&pl \conj &rest)).
      * intro h.
        match &h with | pa h' end.
        match &h' with | pl rest end.
        modus aequans &IHl, (&pa \conj &pl) |- inserted.
        conj &inserted, &rest.
    (* [a] is [b], already in the tree: [P a] is [P b]. *)
    + modus aequans (Ordered.Law.comparison.equality.specification &a &b), &c |- e.
      simpl in |- *.
      divide et impera.
      * intro h.
        match &h with | pl h' end.
        match &h' with | pb pr end.
        lemma pa : &P &a.
        {
          leibniz &e in |- *.
          ipso &pb.
        }
        ipso (&pa \conj (&pl \conj (&pb \conj &pr))).
      * intro h.
        match &h with | pa rest end.
        ipso &rest.
    + simpl in |- *.
      divide et impera.
      * intro h.
        match &h with | pl h' end.
        match &h' with | pb inserted end.
        modus aequans &IHr, &inserted |- both.
        match &both with | pa pr end.
        ipso (&pa \conj (&pl \conj (&pb \conj &pr))).
      * intro h.
        match &h with | pa h1 end.
        match &h1 with | pl h2 end.
        match &h2 with | pb pr end.
        modus aequans &IHr, (&pa \conj &pr) |- inserted.
        ipso (&pl \conj (&pb \conj &inserted)).
Qed.

(* This law asks for no ordered tree: [insert] adds [a] and loses nothing
 * on any tree.
 *)
(* Tree.Bst.Law.insertion.membership *)
Theorem membership
  : \forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop} {O : Ordered.Ordered lt}
      (a : A) (b : A) (t : Tree.Binary A),
        Tree.Binary.Contains b (insert a t) \Biconditional b = a \Disjunction Tree.Binary.Contains b t.
Proof.
  intros A E lt O a b t.
  match &t with | Leaf | Node (l by IHl) c (r by IHr) end per Tree.Binary.induction.
  - simpl in |- *.
    divide et impera.
    + intro h.
      match &h with | f | h' end; try? [quod est absurdum].
      match &h' with | e | f end; try? [quod est absurdum].
      disj &e, _.
    + intro h.
      match &h with | e | f end; try? [quod est absurdum].
      ipso (_ \disj (&e \disj _)).
  - simpl in |- *.
    match (&a <=> &c) with | Less | Equal | Greater end |- k.
    + simpl in |- *.
      divide et impera.
      * intro h.
        match &h with | m | rest end.
        --
          modus aequans &IHl, &m |- found.
          match &found with | e | m' end.
          ++ disj &e, _.
          ++ ipso (_ \disj (&m' \disj _)).
        -- ipso (_ \disj (_ \disj &rest)).
      * intro h.
        match &h with | e | h' end.
        --
          modus aequans &IHl, (&e \disj _) |- m.
          disj &m, _.
        --
          match &h' with | m | rest end.
          ++
            modus aequans &IHl, (_ \disj &m) |- m'.
            disj &m', _.
          ++ disj _, &rest.
    (* [a] is [c], already in the tree: [b = a] is [b = c]. *)
    + modus aequans (Ordered.Law.comparison.equality.specification &a &c), &k |- ac.
      simpl in |- *.
      divide et impera.
      * intro h.
        disj _, &h.
      * intro h.
        match &h with | e | present end.
        --
          trans &e, &ac |- bc.
          ipso (_ \disj (&bc \disj _)).
        -- ipso &present.
    + simpl in |- *.
      divide et impera.
      * intro h.
        match &h with | m | h' end.
        -- ipso (_ \disj (&m \disj _)).
        --
          match &h' with | e | m end.
          ++ ipso (_ \disj (_ \disj (&e \disj _))).
          ++
            modus aequans &IHr, &m |- found.
            match &found with | e | m' end.
            ** disj &e, _.
            ** ipso (_ \disj (_ \disj (_ \disj &m'))).
      * intro h.
        match &h with | e | h1 end.
        --
          modus aequans &IHr, (&e \disj _) |- m.
          ipso (_ \disj (_ \disj &m)).
        --
          match &h1 with | m | h2 end.
          ++ disj &m, _.
          ++
            match &h2 with | e | m end.
            ** ipso (_ \disj (&e \disj _)).
            **
              modus aequans &IHr, (_ \disj &m) |- m'.
              ipso (_ \disj (_ \disj &m')).
Qed.

(* Tree.Bst.Law.insertion.preservation *)
Theorem preservation
  : \forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop} {O : Ordered.Ordered lt}
      (a : A) (t : Tree.Binary A), Ordered lt t -> Ordered lt (insert a t).
Proof.
  intros A E lt O a t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) end per Tree.Binary.induction.
  - intro o.
    simpl in |- *.
    ipso (I \conj (I \conj (I \conj I))).
  - intro o.
    simpl in &o.
    match &o with | below o1 end.
    match &o1 with | above o2 end.
    match &o2 with | lower upper end.
    simpl in |- *.
    match (&a <=> &b) with | Less | Equal | Greater end |- c.
    (* [a] goes into the left subtree, and is below [b] as all of it is. *)
    + modus aequans (Ordered.Law.comparison.strict.specification &a &b), &c |- ab.
      simpl in |- *.
      let proof spec
        : Tree.Binary.All (fun (x : &A) . &lt x &b) (insert &a &l)
          \Biconditional &lt &a &b \Conjunction Tree.Binary.All (fun (x : &A) . &lt x &b) &l
        := insertion.all (fun (x : &A) . &lt x &b) &a &l.
      modus aequans &spec, (&ab \conj &below) |- inserted.
      modus ponens &IHl, &lower |- kept.
      ipso (&inserted \conj (&above \conj (&kept \conj &upper))).
    + simpl in |- *.
      ipso (&below \conj (&above \conj (&lower \conj &upper))).
    (* [a] goes into the right subtree, and is above [b] as all of it is. *)
    + modus aequans
        (Ordered.Law.comparison.strict.transposition.specification &a &b), &c |- ba.
      simpl in |- *.
      let proof spec
        : Tree.Binary.All (fun (x : &A) . &lt &b x) (insert &a &r)
          \Biconditional &lt &b &a \Conjunction Tree.Binary.All (fun (x : &A) . &lt &b x) &r
        := insertion.all (fun (x : &A) . &lt &b x) &a &r.
      modus aequans &spec, (&ba \conj &above) |- inserted.
      modus ponens &IHr, &upper |- kept.
      ipso (&below \conj (&inserted \conj (&lower \conj &kept))).
Qed.

End insertion. (* Tree.Bst.Law.insertion *)

Module popping. (* Tree.Bst.Law.popping *)

Module minimum. (* Tree.Bst.Law.popping.minimum *)

Module absence. (* Tree.Bst.Law.popping.minimum.absence *)

(* Tree.Bst.Law.popping.minimum.absence.specification *)
Theorem specification
  : \forall {A : \Universe} (t : Tree.Binary A), pop.minimum t = None \Biconditional t = Tree.Binary.Leaf.
Proof.
  intros A t.
  divide et impera.
  - match &t with | Leaf | Node l a r end.
    + intro e.
      quod idem est.
    + simpl in |- *.
      match (pop.minimum &l) with | None | Some p end |- found.
      * quod est absurdum.
      * match &p with | m l' end.
        quod est absurdum.
  - intro e.
    leibniz &e in |- *.
    quod idem est.
Qed.

End absence. (* Tree.Bst.Law.popping.minimum.absence *)

(* This law asks for no ordered tree: on any tree, the element taken out
 * and the tree that is left hold what the tree held.
 *)
(* Tree.Bst.Law.popping.minimum.membership *)
Theorem membership
  : \forall {A : \Universe} (t : Tree.Binary A) (m : A) (rest : Tree.Binary A),
      pop.minimum t = Some (m \product rest) ->
      \forall (b : A), Tree.Binary.Contains b t \Biconditional b = m \Disjunction Tree.Binary.Contains b rest.
Proof.
  intros A t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction.
  - quod est absurdum.
  - intros m rest.
    simpl in |- *.
    match (pop.minimum &l) with | None | Some p end |- found.
    + intros e b.
      modus aequans (popping.minimum.absence.specification &l), &found |- empty.
      match (Product.Law.introduction.injectivity (Option.Law.some.injectivity &e)) with | am rr end.
      leibniz &empty in |- *.
      leibniz <- &am, <- &rr in |- *.
      simpl in |- *.
      divide et impera.
      * intro h.
        match &h with | f | h' end; try? [quod est absurdum].
        ipso &h'.
      * intro h.
        disj _, &h.
    + match &p with | m' l' end.
      intros e b.
      match (Product.Law.introduction.injectivity (Option.Law.some.injectivity &e)) with | mm nr end.
      leibniz <- &mm, <- &nr in |- *.
      simpl in |- *.
      let proof spec := &IHl &m' &l' (refl (Some (&m' \product &l'))) &b.
      divide et impera.
      * intro h.
        match &h with | inside | others end.
        --
          modus aequans &spec, &inside |- d.
          match &d with | least | kept end.
          ++ disj &least, _.
          ++ ipso (_ \disj (&kept \disj _)).
        -- ipso (_ \disj (_ \disj &others)).
      * intro h.
        match &h with | least | h' end.
        --
          modus aequans &spec, (&least \disj _) |- inside.
          disj &inside, _.
        --
          match &h' with | kept | others end.
          ++
            modus aequans &spec, (_ \disj &kept) |- inside.
            disj &inside, _.
          ++ disj _, &others.
Qed.

(* Transitivity is the one property of [lt] this law reads, so it takes
 * that alone and no comparison.
 *)
(* Tree.Bst.Law.popping.minimum.minimality *)
Theorem minimality
  : \forall {A : \Universe} {lt : A -> A -> \Prop},
      (\forall (x : A) (y : A) (z : A), lt x y -> lt y z -> lt x z) ->
      \forall (t : Tree.Binary A) (m : A) (rest : Tree.Binary A),
        Ordered lt t -> pop.minimum t = Some (m \product rest) ->
        Tree.Binary.All (fun (b : A) . lt m b) rest.
Proof.
  intros A lt transitive t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction.
  - quod est absurdum.
  - intros m rest o.
    simpl in &o.
    match &o with | below o1 end.
    match &o1 with | above o2 end.
    match &o2 with | lower upper end.
    simpl in |- *.
    match (pop.minimum &l) with | None | Some p end |- found.
    + intro e.
      match (Product.Law.introduction.injectivity (Option.Law.some.injectivity &e)) with | am rr end.
      leibniz <- &am, <- &rr in |- *.
      ipso &above.
    (* The element taken out is in the left subtree, so it is below [a],
     * and through [a] below all of the right subtree.
     *)
    + match &p with | m' l' end.
      intro e.
      match (Product.Law.introduction.injectivity (Option.Law.some.injectivity &e)) with | mm nr end.
      leibniz <- &mm, <- &nr in |- *.
      simpl in |- *.
      let proof smaller := &IHl &m' &l' &lower (refl (Some (&m' \product &l'))).
      lemma inside : Tree.Binary.Contains &m' &l.
      {
        modus aequans
          (popping.minimum.membership &l &m' &l' &found &m'), ((refl &m') \disj _)
          |- member.
        ipso &member.
      }
      modus aequans
        (Tree.Binary.Law.quantification.all.specification (fun (b : &A) . &lt b &a) &l), &below
        |- each.
      let proof ma
        : &lt &m' &a
        := &each &m' &inside.
      lemma beyond : Tree.Binary.All (fun (b : &A) . &lt &m' b) &r.
      {
        let proof facto
          := Tree.Binary.Law.quantification.all.monotonicity
              (fun (b : &A) (ab : &lt &a b) . &transitive &m' &a b &ma ab) &above.
        ipso facto.
      }
      ipso (&smaller \conj (&ma \conj &beyond)).
Qed.

(* Tree.Bst.Law.popping.minimum.preservation *)
Theorem preservation
  : \forall {A : \Universe} {lt : A -> A -> \Prop} (t : Tree.Binary A) (m : A) (rest : Tree.Binary A),
      Ordered lt t -> pop.minimum t = Some (m \product rest) -> Ordered lt rest.
Proof.
  intros A lt t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction.
  - quod est absurdum.
  - intros m rest o.
    simpl in &o.
    match &o with | below o1 end.
    match &o1 with | above o2 end.
    match &o2 with | lower upper end.
    simpl in |- *.
    match (pop.minimum &l) with | None | Some p end |- found.
    + intro e.
      match (Product.Law.introduction.injectivity (Option.Law.some.injectivity &e)) with | am rr end.
      leibniz <- &rr in |- *.
      ipso &upper.
    (* What is left of the left subtree was in it, so it is still below [a]. *)
    + match &p with | m' l' end.
      intro e.
      match (Product.Law.introduction.injectivity (Option.Law.some.injectivity &e)) with | mm nr end.
      leibniz <- &nr in |- *.
      simpl in |- *.
      let proof kept := &IHl &m' &l' &lower (refl (Some (&m' \product &l'))).
      modus aequans
        (Tree.Binary.Law.quantification.all.specification (fun (b : &A) . &lt b &a) &l), &below
        |- each.
      lemma every : \forall (x : &A), Tree.Binary.Contains x &l' -> &lt x &a.
      {
        intros x member.
        modus aequans (popping.minimum.membership &l &m' &l' &found &x), (_ \disj &member) |- inside.
        ipso (&each &x &inside).
      }
      let proof after
        : Tree.Binary.All (fun (b : &A) . &lt b &a) &l'
          \Biconditional (\forall (x : &A), Tree.Binary.Contains x &l' -> &lt x &a)
        := Tree.Binary.Law.quantification.all.specification (fun (b : &A) . &lt b &a) &l'.
      modus aequans &after, &every |- smaller.
      ipso (&smaller \conj (&above \conj (&kept \conj &upper))).
Qed.

End minimum. (* Tree.Bst.Law.popping.minimum *)

End popping. (* Tree.Bst.Law.popping *)

Module joining. (* Tree.Bst.Law.joining *)

(* Tree.Bst.Law.joining.membership *)
Theorem membership
  : \forall {A : \Universe} (l : Tree.Binary A) (r : Tree.Binary A) (b : A),
      Tree.Binary.Contains b (join l r) \Biconditional Tree.Binary.Contains b l \Disjunction Tree.Binary.Contains b r.
Proof.
  intros A l r b.
  simpl join in |- *.
  match (pop.minimum &r) with | None | Some p end |- found.
  - modus aequans (popping.minimum.absence.specification &r), &found |- empty.
    leibniz &empty in |- *.
    simpl in |- *.
    divide et impera.
    + intro h.
      disj &h, _.
    + intro h.
      match &h with | m | f end; try? [quod est absurdum].
      ipso &m.
  - match &p with | m r' end.
    simpl in |- *.
    let proof spec := popping.minimum.membership &r &m &r' &found &b.
    divide et impera.
    + intro h.
      match &h with | inside | rest end.
      * disj &inside, _.
      * ipso (_ \disj (modus aequans &spec, &rest)).
    + intro h.
      match &h with | inside | beyond end.
      * disj &inside, _.
      * modus aequans &spec, &beyond |- rest.
        disj _, &rest.
Qed.

(* [b] stands between the two trees: every element of [l] is below it, and
 * every element of [r] above it.
 *)
(* Tree.Bst.Law.joining.preservation *)
Theorem preservation
  : \forall {A : \Universe} {lt : A -> A -> \Prop},
      (\forall (x : A) (y : A) (z : A), lt x y -> lt y z -> lt x z) ->
      \forall (b : A) (l : Tree.Binary A) (r : Tree.Binary A),
        Tree.Binary.All (fun (x : A) . lt x b) l ->
        Tree.Binary.All (fun (x : A) . lt b x) r ->
        Ordered lt l -> Ordered lt r -> Ordered lt (join l r).
Proof.
  intros A lt transitive b l r below above lower upper.
  simpl join in |- *.
  match (pop.minimum &r) with | None | Some p end |- found.
  - ipso &lower.
  - match &p with | m r' end.
    simpl in |- *.
    lemma inside : Tree.Binary.Contains &m &r.
    {
      modus aequans
        (popping.minimum.membership &r &m &r' &found &m), ((refl &m) \disj _)
        |- member.
      ipso &member.
    }
    modus aequans
      (Tree.Binary.Law.quantification.all.specification (fun (x : &A) . &lt &b x) &r), &above
      |- each.
    let proof bm
      : &lt &b &m
      := &each &m &inside.
    lemma smaller : Tree.Binary.All (fun (x : &A) . &lt x &m) &l.
    {
      let proof facto
        := Tree.Binary.Law.quantification.all.monotonicity
            (fun (x : &A) (xb : &lt x &b) . &transitive x &b &m xb &bm) &below.
      ipso facto.
    }
    let proof larger := popping.minimum.minimality &transitive &r &m &r' &upper &found.
    let proof kept := popping.minimum.preservation &r &m &r' &upper &found.
    ipso (&smaller \conj (&larger \conj (&lower \conj &kept))).
Qed.

End joining. (* Tree.Bst.Law.joining *)

Module removal. (* Tree.Bst.Law.removal *)

(* Tree.Bst.Law.removal.membership *)
Theorem membership
  : \forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop} {O : Ordered.Ordered lt}
      (a : A) (b : A) (t : Tree.Binary A),
        Ordered lt t ->
        (Tree.Binary.Contains b (remove a t) \Biconditional Tree.Binary.Contains b t \Conjunction (\neg (b = a))).
Proof.
  intros A E lt O a b t.
  match &t with | Leaf | Node (l by IHl) c (r by IHr) end per Tree.Binary.induction.
  - intro o.
    simpl in |- *.
    divide et impera.
    + quod est absurdum.
    + intro h.
      match &h with | f differs end.
      ex &f quodlibet.
  - intro o.
    simpl in &o.
    match &o with | below o1 end.
    match &o1 with | above o2 end.
    match &o2 with | lower upper end.
    modus ponens &IHl, &lower |- left.
    modus ponens &IHr, &upper |- right.
    modus aequans
      (Tree.Binary.Law.quantification.all.specification (fun (x : &A) . &lt x &c) &l), &below
      |- under.
    modus aequans
      (Tree.Binary.Law.quantification.all.specification (fun (x : &A) . &lt &c x) &r), &above
      |- over.
    simpl in |- *.
    match (&a <=> &c) with | Less | Equal | Greater end |- k.
    (* [a] is below [c]: it is removed from the left subtree. *)
    + modus aequans (Ordered.Law.comparison.strict.specification &a &c), &k |- ac.
      simpl in |- *.
      divide et impera.
      * intro h.
        match &h with | m | h' end.
        --
          modus aequans &left, &m |- both.
          match &both with | inside differs end.
          ipso ((&inside \disj _) \conj &differs).
        --
          match &h' with | e | m end.
          ++
            lemma differs : \neg (&b = &a).
            {
              simpl (\neg _) in |- *.
              intro ba.
              leibniz <- &ba in &ac.
              leibniz &e in &ac.
              ex (Ordered.irreflexivity &c &ac) quodlibet.
            }
            ipso ((_ \disj (&e \disj _)) \conj &differs).
          ++
            lemma differs : \neg (&b = &a).
            {
              simpl (\neg _) in |- *.
              intro ba.
              let proof cb
                : &lt &c &b
                := &over &b &m.
              leibniz &ba in &cb.
              ex (Order.Partial.Strict.Law.asymmetry &a &c &ac &cb) quodlibet.
            }
            ipso ((_ \disj (_ \disj &m)) \conj &differs).
      * intro h.
        match &h with | present differs end.
        match &present with | m | rest end.
        --
          modus aequans &left, (&m \conj &differs) |- kept.
          disj &kept, _.
        -- disj _, &rest.
    (* [a] is [c]: the node goes, and its two subtrees are joined. *)
    + modus aequans (Ordered.Law.comparison.equality.specification &a &c), &k |- ac.
      let proof joined := joining.membership &l &r &b.
      divide et impera.
      * intro h.
        modus aequans &joined, &h |- either.
        match &either with | m | m end.
        --
          lemma differs : \neg (&b = &a).
          {
            simpl (\neg _) in |- *.
            intro ba.
            let proof bc
              : &lt &b &c
              := &under &b &m.
            leibniz &ba in &bc.
            leibniz &ac in &bc.
            ex (Ordered.irreflexivity &c &bc) quodlibet.
          }
          ipso ((&m \disj _) \conj &differs).
        --
          lemma differs : \neg (&b = &a).
          {
            simpl (\neg _) in |- *.
            intro ba.
            let proof cb
              : &lt &c &b
              := &over &b &m.
            leibniz &ba in &cb.
            leibniz &ac in &cb.
            ex (Ordered.irreflexivity &c &cb) quodlibet.
          }
          ipso ((_ \disj (_ \disj &m)) \conj &differs).
      * intro h.
        match &h with | present differs end.
        match &present with | m | rest end.
        -- ipso (modus aequans &joined, (&m \disj _)).
        --
          match &rest with | e | m end.
          ++
            trans &e, (symm &ac) |- ba.
            ex (&differs &ba) quodlibet.
          ++ ipso (modus aequans &joined, (_ \disj &m)).
    (* [a] is above [c]: it is removed from the right subtree. *)
    + modus aequans
        (Ordered.Law.comparison.strict.transposition.specification &a &c), &k |- ca.
      simpl in |- *.
      divide et impera.
      * intro h.
        match &h with | m | h' end.
        --
          lemma differs : \neg (&b = &a).
          {
            simpl (\neg _) in |- *.
            intro ba.
            let proof bc
              : &lt &b &c
              := &under &b &m.
            leibniz &ba in &bc.
            ex (Order.Partial.Strict.Law.asymmetry &a &c &bc &ca) quodlibet.
          }
          ipso ((&m \disj _) \conj &differs).
        --
          match &h' with | e | m end.
          ++
            lemma differs : \neg (&b = &a).
            {
              simpl (\neg _) in |- *.
              intro ba.
              leibniz <- &ba in &ca.
              leibniz &e in &ca.
              ex (Ordered.irreflexivity &c &ca) quodlibet.
            }
            ipso ((_ \disj (&e \disj _)) \conj &differs).
          ++
            modus aequans &right, &m |- both.
            match &both with | inside differs end.
            ipso ((_ \disj (_ \disj &inside)) \conj &differs).
      * intro h.
        match &h with | present differs end.
        match &present with | m | rest end.
        -- disj &m, _.
        --
          match &rest with | e | m end.
          ++ ipso (_ \disj (&e \disj _)).
          ++
            modus aequans &right, (&m \conj &differs) |- kept.
            ipso (_ \disj (_ \disj &kept)).
Qed.

(* Tree.Bst.Law.removal.preservation *)
Theorem preservation
  : \forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop} {O : Ordered.Ordered lt}
      (a : A) (t : Tree.Binary A), Ordered lt t -> Ordered lt (remove a t).
Proof.
  intros A E lt O a t.
  match &t with | Leaf | Node (l by IHl) c (r by IHr) end per Tree.Binary.induction.
  - intro o.
    simpl in |- *.
    ipso I.
  - intro o.
    simpl in &o.
    match &o with | below o1 end.
    match &o1 with | above o2 end.
    match &o2 with | lower upper end.
    simpl in |- *.
    match (&a <=> &c) with | Less | Equal | Greater end |- k.
    (* What is left of the left subtree was in it, so it is still below [c]. *)
    + simpl in |- *.
      modus ponens &IHl, &lower |- kept.
      modus aequans
        (Tree.Binary.Law.quantification.all.specification (fun (x : &A) . &lt x &c) &l), &below
        |- under.
      lemma every : \forall (x : &A), Tree.Binary.Contains x (remove &a &l) -> &lt x &c.
      {
        intros x member.
        modus aequans (removal.membership &a &x &l &lower), &member |- both.
        match &both with | inside differs end.
        ipso (&under &x &inside).
      }
      let proof after
        : Tree.Binary.All (fun (x : &A) . &lt x &c) (remove &a &l)
          \Biconditional (\forall (x : &A), Tree.Binary.Contains x (remove &a &l) -> &lt x &c)
        := Tree.Binary.Law.quantification.all.specification
          (fun (x : &A) . &lt x &c) (remove &a &l).
      modus aequans &after, &every |- smaller.
      ipso (&smaller \conj (&above \conj (&kept \conj &upper))).
    + let proof facto
        := joining.preservation
            (fun (x : &A) (y : &A) (z : &A) . Ordered.transitivity x y z)
            &c &l &r &below &above &lower &upper.
      ipso facto.
    (* What is left of the right subtree was in it, so it is still above [c]. *)
    + simpl in |- *.
      modus ponens &IHr, &upper |- kept.
      modus aequans
        (Tree.Binary.Law.quantification.all.specification (fun (x : &A) . &lt &c x) &r), &above
        |- over.
      lemma every : \forall (x : &A), Tree.Binary.Contains x (remove &a &r) -> &lt &c x.
      {
        intros x member.
        modus aequans (removal.membership &a &x &r &upper), &member |- both.
        match &both with | inside differs end.
        ipso (&over &x &inside).
      }
      let proof after
        : Tree.Binary.All (fun (x : &A) . &lt &c x) (remove &a &r)
          \Biconditional (\forall (x : &A), Tree.Binary.Contains x (remove &a &r) -> &lt &c x)
        := Tree.Binary.Law.quantification.all.specification
          (fun (x : &A) . &lt &c x) (remove &a &r).
      modus aequans &after, &every |- larger.
      ipso (&below \conj (&larger \conj (&lower \conj &kept))).
Qed.

End removal. (* Tree.Bst.Law.removal *)

(* The order of a tree taken apart at its root. *)
(* Tree.Bst.Law.order_decomposition *)
Local Lemma order_decomposition
  : \forall {A : \Universe} {lt : A -> A -> \Prop} (l : Tree.Binary A) (b : A) (r : Tree.Binary A),
      Ordered lt (Tree.Binary.Node l b r)
      -> (\forall (c : A), Tree.Binary.Contains c l -> lt c b)
        \Conjunction (\forall (c : A), Tree.Binary.Contains c r -> lt b c)
        \Conjunction Ordered lt l
        \Conjunction Ordered lt r.
Proof.
  intros A lt l b r o.
  simpl in &o.
  match &o with | al rest end.
  match &rest with | ar rest' end.
  match &rest' with | ol or end.
  modus aequans (Tree.Binary.Law.quantification.all.specification _ _), &al |- below.
  modus aequans (Tree.Binary.Law.quantification.all.specification _ _), &ar |- above.
  ipso (&below \conj (&above \conj (&ol \conj &or))).
Qed.

(* What is below [y] is not at or above it. *)
(* Tree.Bst.Law.closure_exclusion *)
Local Lemma closure_exclusion
  : \forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop} {O : Ordered.Ordered lt},
      \forall (x : A) (y : A), lt x y -> \neg Closure.Reflexive lt y x.
Proof.
  intros A E lt O x y g.
  simpl (\neg _) in |- *.
  simpl Closure.Reflexive in |- *.
  intro d.
  match &d with | e | g' end.
  - leibniz &e in &g.
    ex (Ordered.irreflexivity &x &g) quodlibet.
  - ex (Order.Partial.Strict.Law.asymmetry &x &y &g &g') quodlibet.
Qed.

(* What is not at or below [x] is above it. *)
(* Tree.Bst.Law.closure_complement *)
Local Lemma closure_complement
  : \forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop} {O : Ordered.Ordered lt},
      \forall (x : A) (y : A), \neg Closure.Reflexive lt y x -> lt x y.
Proof.
  intros A E lt O x y n.
  match (Ordered.trichotomy &x &y) with | g | d end.
  - ipso &g.
  - lemma reflexive : Closure.Reflexive &lt &y &x.
    {
      simpl Closure.Reflexive in |- *.
      match &d with | e | g end.
      * ipso ((symm &e) \disj _).
      * disj _, &g.
    }
    ex (&n &reflexive) quodlibet.
Qed.

Module minimum. (* Tree.Bst.Law.minimum *)

Module absence. (* Tree.Bst.Law.minimum.absence *)

(* Tree.Bst.Law.minimum.absence.specification *)
Theorem specification
  : \forall {A : \Universe} (t : Tree.Binary A),
      minimum t = None \Biconditional (\forall (a : A), \neg Tree.Binary.Contains a t).
Proof.
  intros A t.
  match &t with | Leaf | Node l x r end.
  - simpl in |- *.
    divide et impera.
    + quod est absurdum.
    + intro n.
      quod idem est.
  - simpl in |- *.
    divide et impera.
    + match (minimum &l) with | None | Some y end |- found; intro e; ex &e quodlibet.
    + intro n.
      ex (&n &x (_ \disj ((refl &x) \disj _))) quodlibet.
Qed.

End absence. (* Tree.Bst.Law.minimum.absence *)

(* Tree.Bst.Law.minimum.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop} {O : Ordered.Ordered lt}
      (a : A) (t : Tree.Binary A),
        Ordered lt t
        -> (minimum t = Some a
            \Biconditional Tree.Binary.Contains a t
                \Conjunction (\forall (b : A), Tree.Binary.Contains b t -> Closure.Reflexive lt a b)).
Proof.
  intros A E lt O a t.
  extro &a.
  match &t with | Leaf | Node (l by IHl) x (r by IHr) end per Tree.Binary.induction.
  - intros a o.
    divide et impera.
    + quod est absurdum.
    + intro d.
      match &d with | m least end.
      ex &m quodlibet.
  - intros a o.
    match (order_decomposition &l &x &r &o) with | below rest end.
    match &rest with | above rest' end.
    match &rest' with | ol or end.
    simpl in |- *.
    match (minimum &l) with | None | Some y end |- found.
    + modus aequans (minimum.absence.specification &l), &found |- empty.
      divide et impera.
      * intro e.
        let proof xa := Option.Law.some.injectivity &e.
        leibniz <- &xa in |- *.
        lemma least
          : \forall (b : &A),
              Tree.Binary.Contains b (Tree.Binary.Node &l &x &r) -> Closure.Reflexive &lt &x b.
        {
          intros b m.
          simpl in &m.
          simpl Closure.Reflexive in |- *.
          match &m with | mb | m' end.
          - ex (&empty &b &mb) quodlibet.
          - match &m' with | same | mr end.
            + leibniz &same in |- *.
              ipso ((refl &x) \disj _).
            + ipso (_ \disj (&above &b &mr)).
        }
        ipso ((_ \disj ((refl &x) \disj _)) \conj &least).
      * intro d.
        match &d with | m least end.
        match &m with | ml | m' end.
        -- ex (&empty &a &ml) quodlibet.
        --
          match &m' with | same | mr end.
          ++
            leibniz &same in |- *.
            quod idem est.
          ++
            let proof ax := &least &x (_ \disj ((refl &x) \disj _)).
            ex (closure_exclusion &x &a (&above &a &mr) &ax) quodlibet.
    + let proof inner := modus aequans (&IHl &y &ol), (refl (Some &y)).
      match &inner with | my below' end.
      divide et impera.
      * intro e.
        let proof ya := Option.Law.some.injectivity &e.
        leibniz <- &ya in |- *.
        lemma least
          : \forall (b : &A),
              Tree.Binary.Contains b (Tree.Binary.Node &l &x &r) -> Closure.Reflexive &lt &y b.
        {
          intros b m.
          simpl in &m.
          match &m with | mb | m' end.
          - ipso (&below' &b &mb).
          - simpl Closure.Reflexive in |- *.
            match &m' with | same | mr end.
            + leibniz &same in |- *.
              ipso (_ \disj (&below &y &my)).
            + let proof yx := &below &y &my.
              let proof xb := &above &b &mr.
              let proof yb := Ordered.transitivity &y &x &b &yx &xb.
              disj _, &yb.
        }
        ipso ((&my \disj _) \conj &least).
      * intro d.
        match &d with | m least end.
        match &m with | ml | m' end.
        --
          lemma inside
            : \forall (b : &A), Tree.Binary.Contains b &l -> Closure.Reflexive &lt &a b.
          {
            intros b mb.
            ipso (&least &b (&mb \disj _)).
          }
          ipso (modus aequans (&IHl &a &ol), (&ml \conj &inside)).
        --
          match &m' with | same | mr end.
          ++
            leibniz &same in &least.
            let proof xy := &least &y (&my \disj _).
            ex (closure_exclusion &y &x (&below &y &my) &xy) quodlibet.
          ++
            let proof ay := &least &y (&my \disj _).
            let proof ya := Ordered.transitivity &y &x &a (&below &y &my) (&above &a &mr).
            ex (closure_exclusion &y &a &ya &ay) quodlibet.
Qed.

End minimum. (* Tree.Bst.Law.minimum *)

Module maximum. (* Tree.Bst.Law.maximum *)

Module absence. (* Tree.Bst.Law.maximum.absence *)

(* Tree.Bst.Law.maximum.absence.specification *)
Theorem specification
  : \forall {A : \Universe} (t : Tree.Binary A),
      maximum t = None \Biconditional (\forall (a : A), \neg Tree.Binary.Contains a t).
Proof.
  intros A t.
  match &t with | Leaf | Node l x r end.
  - simpl in |- *.
    divide et impera.
    + quod est absurdum.
    + intro n.
      quod idem est.
  - simpl in |- *.
    divide et impera.
    + match (maximum &r) with | None | Some y end |- found; intro e; ex &e quodlibet.
    + intro n.
      ex (&n &x (_ \disj ((refl &x) \disj _))) quodlibet.
Qed.

End absence. (* Tree.Bst.Law.maximum.absence *)

(* Tree.Bst.Law.maximum.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop} {O : Ordered.Ordered lt}
      (a : A) (t : Tree.Binary A),
        Ordered lt t
        -> (maximum t = Some a
            \Biconditional Tree.Binary.Contains a t
                \Conjunction (\forall (b : A), Tree.Binary.Contains b t -> Closure.Reflexive lt b a)).
Proof.
  intros A E lt O a t.
  extro &a.
  match &t with | Leaf | Node (l by IHl) x (r by IHr) end per Tree.Binary.induction.
  - intros a o.
    divide et impera.
    + quod est absurdum.
    + intro d.
      match &d with | m greatest end.
      ex &m quodlibet.
  - intros a o.
    match (order_decomposition &l &x &r &o) with | below rest end.
    match &rest with | above rest' end.
    match &rest' with | ol or end.
    simpl in |- *.
    match (maximum &r) with | None | Some y end |- found.
    + modus aequans (maximum.absence.specification &r), &found |- empty.
      divide et impera.
      * intro e.
        let proof xa := Option.Law.some.injectivity &e.
        leibniz <- &xa in |- *.
        lemma greatest
          : \forall (b : &A),
              Tree.Binary.Contains b (Tree.Binary.Node &l &x &r) -> Closure.Reflexive &lt b &x.
        {
          intros b m.
          simpl in &m.
          simpl Closure.Reflexive in |- *.
          match &m with | mb | m' end.
          - ipso (_ \disj (&below &b &mb)).
          - match &m' with | same | mr end.
            + leibniz &same in |- *.
              ipso ((refl &x) \disj _).
            + ex (&empty &b &mr) quodlibet.
        }
        ipso ((_ \disj ((refl &x) \disj _)) \conj &greatest).
      * intro d.
        match &d with | m greatest end.
        match &m with | ml | m' end.
        --
          let proof xa := &greatest &x (_ \disj ((refl &x) \disj _)).
          ex (closure_exclusion &a &x (&below &a &ml) &xa) quodlibet.
        --
          match &m' with | same | mr end.
          ++
            leibniz &same in |- *.
            quod idem est.
          ++ ex (&empty &a &mr) quodlibet.
    + let proof inner := modus aequans (&IHr &y &or), (refl (Some &y)).
      match &inner with | my above' end.
      divide et impera.
      * intro e.
        let proof ya := Option.Law.some.injectivity &e.
        leibniz <- &ya in |- *.
        lemma greatest
          : \forall (b : &A),
              Tree.Binary.Contains b (Tree.Binary.Node &l &x &r) -> Closure.Reflexive &lt b &y.
        {
          intros b m.
          simpl in &m.
          match &m with | mb | m' end.
          - simpl Closure.Reflexive in |- *.
            let proof by' := Ordered.transitivity &b &x &y (&below &b &mb) (&above &y &my).
            disj _, &by'.
          - match &m' with | same | mr end.
            + simpl Closure.Reflexive in |- *.
              leibniz &same in |- *.
              ipso (_ \disj (&above &y &my)).
            + ipso (&above' &b &mr).
        }
        ipso ((_ \disj (_ \disj &my)) \conj &greatest).
      * intro d.
        match &d with | m greatest end.
        match &m with | ml | m' end.
        --
          let proof ya := &greatest &y (_ \disj (_ \disj &my)).
          let proof ay := Ordered.transitivity &a &x &y (&below &a &ml) (&above &y &my).
          ex (closure_exclusion &a &y &ay &ya) quodlibet.
        --
          match &m' with | same | mr end.
          ++
            leibniz &same in &greatest.
            let proof yx := &greatest &y (_ \disj (_ \disj &my)).
            ex (closure_exclusion &x &y (&above &y &my) &yx) quodlibet.
          ++
            lemma inside
              : \forall (b : &A), Tree.Binary.Contains b &r -> Closure.Reflexive &lt b &a.
            {
              intros b mb.
              ipso (&greatest &b (_ \disj (_ \disj &mb))).
            }
            ipso (modus aequans (&IHr &a &or), (&mr \conj &inside)).
Qed.

End maximum. (* Tree.Bst.Law.maximum *)

Module floor. (* Tree.Bst.Law.floor *)

Module absence. (* Tree.Bst.Law.floor.absence *)

(* Tree.Bst.Law.floor.absence.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop} {O : Ordered.Ordered lt}
      (k : A) (t : Tree.Binary A),
        Ordered lt t
        -> (floor k t = None \Biconditional (\forall (a : A), Tree.Binary.Contains a t -> lt k a)).
Proof.
  intros A E lt O k t.
  match &t with | Leaf | Node (l by IHl) x (r by IHr) end per Tree.Binary.induction.
  - intro o.
    divide et impera.
    + quod est absurdum.
    + intro above.
      quod idem est.
  - intro o.
    match (order_decomposition &l &x &r &o) with | below rest end.
    match &rest with | above rest' end.
    match &rest' with | ol or end.
    simpl in |- *.
    match (&k <=> &x) with | Less | Equal | Greater end |- c.
    + let proof kx := modus aequans (Ordered.Law.comparison.strict.specification &k &x), &c.
      divide et impera.
      * intros e a m.
        match &m with | ml | m' end.
        --
          modus aequans (&IHl &ol), &e |- every.
          ipso (&every &a &ml).
        --
          match &m' with | same | mr end.
          ++
            leibniz &same in |- *.
            ipso &kx.
          ++
            let proof facto := Ordered.transitivity &k &x &a &kx (&above &a &mr).
            ipso facto.
      * intro every.
        lemma left : \forall (a : &A), Tree.Binary.Contains a &l -> &lt &k a.
        {
          intros a m.
          ipso (&every &a (&m \disj _)).
        }
        ipso (modus aequans (&IHl &ol), &left).
    + let proof kx := modus aequans (Ordered.Law.comparison.equality.specification &k &x), &c.
      divide et impera.
      * quod est absurdum.
      * intro every.
        let proof g := &every &x (_ \disj ((refl &x) \disj _)).
        leibniz <- &kx in &g.
        ex (Ordered.irreflexivity &k &g) quodlibet.
    + let proof xk
        := modus aequans (Ordered.Law.comparison.strict.transposition.specification &k &x), &c.
      divide et impera.
      * match (floor &k &r) with | None | Some y end |- found;
          intro e; ex &e quodlibet.
      * intro every.
        let proof g := &every &x (_ \disj ((refl &x) \disj _)).
        ex (Order.Partial.Strict.Law.asymmetry &k &x &g &xk) quodlibet.
Qed.

End absence. (* Tree.Bst.Law.floor.absence *)

(* Tree.Bst.Law.floor.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop} {O : Ordered.Ordered lt}
      (k : A) (a : A) (t : Tree.Binary A),
        Ordered lt t
        -> (floor k t = Some a
            \Biconditional Tree.Binary.Contains a t
                \Conjunction Closure.Reflexive lt a k
                \Conjunction (\forall (b : A),
                                Tree.Binary.Contains b t -> lt a b -> \neg Closure.Reflexive lt b k)).
Proof.
  intros A E lt O k a t.
  match &t with | Leaf | Node (l by IHl) x (r by IHr) end per Tree.Binary.induction.
  - intro o.
    divide et impera.
    + quod est absurdum.
    + intro d.
      match &d with | m rest end.
      ex &m quodlibet.
  - intro o.
    match (order_decomposition &l &x &r &o) with | below rest end.
    match &rest with | above rest' end.
    match &rest' with | ol or end.
    simpl in |- *.
    match (&k <=> &x) with | Less | Equal | Greater end |- c.
    + let proof kx := modus aequans (Ordered.Law.comparison.strict.specification &k &x), &c.
      divide et impera.
      * intro e.
        modus aequans (&IHl &ol), &e |- found.
        match &found with | ml rest2 end.
        match &rest2 with | ak between end.
        lemma beyond
          : \forall (b : &A),
              Tree.Binary.Contains b (Tree.Binary.Node &l &x &r)
              -> &lt &a b -> \neg Closure.Reflexive &lt b &k.
        {
          intros b m g.
          simpl in &m.
          match &m with | mb | m' end.
          - ipso (&between &b &mb &g).
          - match &m' with | same | mb end.
            + leibniz &same in |- *.
              ipso (closure_exclusion &k &x &kx).
            + let proof kb := Ordered.transitivity &k &x &b &kx (&above &b &mb).
              ipso (closure_exclusion &k &b &kb).
        }
        ipso ((&ml \disj _) \conj (&ak \conj &beyond)).
      * intro d.
        match &d with | m rest2 end.
        match &rest2 with | ak between end.
        match &m with | ml | m' end.
        --
          lemma inside
            : \forall (b : &A),
                Tree.Binary.Contains b &l -> &lt &a b -> \neg Closure.Reflexive &lt b &k.
          {
            intros b mb g.
            ipso (&between &b (&mb \disj _) &g).
          }
          let proof facto := modus aequans (&IHl &ol), (&ml \conj (&ak \conj &inside)).
          ipso facto.
        --
          match &m' with | same | mr end.
          ++
            leibniz &same in &ak.
            ex (closure_exclusion &k &x &kx &ak) quodlibet.
          ++
            let proof ka := Ordered.transitivity &k &x &a &kx (&above &a &mr).
            ex (closure_exclusion &k &a &ka &ak) quodlibet.
    + let proof kx := modus aequans (Ordered.Law.comparison.equality.specification &k &x), &c.
      lemma xk : Closure.Reflexive &lt &x &k.
      {
        simpl Closure.Reflexive in |- *.
        ipso ((symm &kx) \disj _).
      }
      divide et impera.
      * intro e.
        let proof xa := Option.Law.some.injectivity &e.
        leibniz <- &xa in |- *.
        lemma beyond
          : \forall (b : &A),
              Tree.Binary.Contains b (Tree.Binary.Node &l &x &r)
              -> &lt &x b -> \neg Closure.Reflexive &lt b &k.
        {
          intros b m g.
          leibniz <- &kx in &g.
          ipso (closure_exclusion &k &b &g).
        }
        ipso ((_ \disj ((refl &x) \disj _)) \conj (&xk \conj &beyond)).
      * intro d.
        match &d with | m rest2 end.
        match &rest2 with | ak between end.
        match &m with | ml | m' end.
        -- ex (&between &x (_ \disj ((refl &x) \disj _)) (&below &a &ml) &xk) quodlibet.
        --
          match &m' with | same | mr end.
          ++
            leibniz &same in |- *.
            quod idem est.
          ++
            leibniz &kx in &ak.
            ex (closure_exclusion &x &a (&above &a &mr) &ak) quodlibet.
    + let proof xk
        := modus aequans (Ordered.Law.comparison.strict.transposition.specification &k &x), &c.
      divide et impera.
      * match (floor &k &r) with | None | Some y end |- found.
        --
          intro e.
          let proof xa := Option.Law.some.injectivity &e.
          leibniz <- &xa in |- *.
          modus aequans (floor.absence.specification &k &r &or), &found |- higher.
          lemma beyond
            : \forall (b : &A),
                Tree.Binary.Contains b (Tree.Binary.Node &l &x &r)
                -> &lt &x b -> \neg Closure.Reflexive &lt b &k.
          {
            intros b m g.
            simpl in &m.
            match &m with | mb | m' end.
            - let proof bx := &below &b &mb.
              ex (Order.Partial.Strict.Law.asymmetry &b &x &bx &g) quodlibet.
            - match &m' with | same | mr end.
              + leibniz &same in &g.
                ex (Ordered.irreflexivity &x &g) quodlibet.
              + ipso (closure_exclusion &k &b (&higher &b &mr)).
          }
          ipso ((_ \disj ((refl &x) \disj _)) \conj ((_ \disj &xk) \conj &beyond)).
        --
          intro e.
          modus aequans (&IHr &or), &e |- inner.
          match &inner with | mr rest2 end.
          match &rest2 with | ak between end.
          lemma beyond
            : \forall (b : &A),
                Tree.Binary.Contains b (Tree.Binary.Node &l &x &r)
                -> &lt &a b -> \neg Closure.Reflexive &lt b &k.
          {
            intros b m g.
            simpl in &m.
            match &m with | mb | m' end.
            - let proof bx := &below &b &mb.
              let proof xa := &above &a &mr.
              let proof under := Ordered.transitivity &b &x &a &bx &xa.
              ex (Order.Partial.Strict.Law.asymmetry &a &b &g &under) quodlibet.
            - match &m' with | same | mb end.
              + leibniz &same in &g.
                let proof xa := &above &a &mr.
                ex (Order.Partial.Strict.Law.asymmetry &a &x &g &xa) quodlibet.
              + ipso (&between &b &mb &g).
          }
          ipso ((_ \disj (_ \disj &mr)) \conj (&ak \conj &beyond)).
      * intro d.
        match &d with | m rest2 end.
        match &rest2 with | ak between end.
        match &m with | ml | m' end.
        --
          let proof xk' := &between &x (_ \disj ((refl &x) \disj _)) (&below &a &ml).
          ex (&xk' (_ \disj &xk)) quodlibet.
        --
          match &m' with | same | mr end.
          ++
            leibniz &same in &between |- *.
            lemma higher : \forall (b : &A), Tree.Binary.Contains b &r -> &lt &k b.
            {
              intros b mb.
              let proof n := &between &b (_ \disj (_ \disj &mb)) (&above &b &mb).
              ipso (closure_complement &k &b &n).
            }
            modus aequans (floor.absence.specification &k &r &or), &higher |- none.
            leibniz &none in |- *.
            quod idem est.
          ++
            lemma inside
              : \forall (b : &A),
                  Tree.Binary.Contains b &r -> &lt &a b -> \neg Closure.Reflexive &lt b &k.
            {
              intros b mb g.
              ipso (&between &b (_ \disj (_ \disj &mb)) &g).
            }
            modus aequans (&IHr &or), (&mr \conj (&ak \conj &inside)) |- found.
            leibniz &found in |- *.
            quod idem est.
Qed.

End floor. (* Tree.Bst.Law.floor *)

Module ceiling. (* Tree.Bst.Law.ceiling *)

Module absence. (* Tree.Bst.Law.ceiling.absence *)

(* Tree.Bst.Law.ceiling.absence.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop} {O : Ordered.Ordered lt}
      (k : A) (t : Tree.Binary A),
        Ordered lt t
        -> (ceiling k t = None \Biconditional (\forall (a : A), Tree.Binary.Contains a t -> lt a k)).
Proof.
  intros A E lt O k t.
  match &t with | Leaf | Node (l by IHl) x (r by IHr) end per Tree.Binary.induction.
  - intro o.
    divide et impera.
    + quod est absurdum.
    + intro below.
      quod idem est.
  - intro o.
    match (order_decomposition &l &x &r &o) with | below rest end.
    match &rest with | above rest' end.
    match &rest' with | ol or end.
    simpl in |- *.
    match (&k <=> &x) with | Less | Equal | Greater end |- c.
    + let proof kx := modus aequans (Ordered.Law.comparison.strict.specification &k &x), &c.
      divide et impera.
      * match (ceiling &k &l) with | None | Some y end |- found;
          intro e; ex &e quodlibet.
      * intro every.
        let proof g := &every &x (_ \disj ((refl &x) \disj _)).
        ex (Order.Partial.Strict.Law.asymmetry &k &x &kx &g) quodlibet.
    + let proof kx := modus aequans (Ordered.Law.comparison.equality.specification &k &x), &c.
      divide et impera.
      * quod est absurdum.
      * intro every.
        let proof g := &every &x (_ \disj ((refl &x) \disj _)).
        leibniz <- &kx in &g.
        ex (Ordered.irreflexivity &k &g) quodlibet.
    + let proof xk
        := modus aequans (Ordered.Law.comparison.strict.transposition.specification &k &x), &c.
      divide et impera.
      * intros e a m.
        match &m with | ml | m' end.
        --
          let proof facto := Ordered.transitivity &a &x &k (&below &a &ml) &xk.
          ipso facto.
        --
          match &m' with | same | mr end.
          ++
            leibniz &same in |- *.
            ipso &xk.
          ++
            modus aequans (&IHr &or), &e |- every.
            ipso (&every &a &mr).
      * intro every.
        lemma right : \forall (a : &A), Tree.Binary.Contains a &r -> &lt a &k.
        {
          intros a m.
          ipso (&every &a (_ \disj (_ \disj &m))).
        }
        ipso (modus aequans (&IHr &or), &right).
Qed.

End absence. (* Tree.Bst.Law.ceiling.absence *)

(* Tree.Bst.Law.ceiling.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop} {O : Ordered.Ordered lt}
      (k : A) (a : A) (t : Tree.Binary A),
        Ordered lt t
        -> (ceiling k t = Some a
            \Biconditional Tree.Binary.Contains a t
                \Conjunction Closure.Reflexive lt k a
                \Conjunction (\forall (b : A),
                                Tree.Binary.Contains b t -> lt b a -> \neg Closure.Reflexive lt k b)).
Proof.
  intros A E lt O k a t.
  match &t with | Leaf | Node (l by IHl) x (r by IHr) end per Tree.Binary.induction.
  - intro o.
    divide et impera.
    + quod est absurdum.
    + intro d.
      match &d with | m rest end.
      ex &m quodlibet.
  - intro o.
    match (order_decomposition &l &x &r &o) with | below rest end.
    match &rest with | above rest' end.
    match &rest' with | ol or end.
    simpl in |- *.
    match (&k <=> &x) with | Less | Equal | Greater end |- c.
    + let proof kx := modus aequans (Ordered.Law.comparison.strict.specification &k &x), &c.
      divide et impera.
      * match (ceiling &k &l) with | None | Some y end |- found.
        --
          intro e.
          let proof xa := Option.Law.some.injectivity &e.
          leibniz <- &xa in |- *.
          modus aequans (ceiling.absence.specification &k &l &ol), &found |- lower.
          lemma beyond
            : \forall (b : &A),
                Tree.Binary.Contains b (Tree.Binary.Node &l &x &r)
                -> &lt b &x -> \neg Closure.Reflexive &lt &k b.
          {
            intros b m g.
            simpl in &m.
            match &m with | mb | m' end.
            - ipso (closure_exclusion &b &k (&lower &b &mb)).
            - match &m' with | same | mr end.
              + leibniz &same in &g.
                ex (Ordered.irreflexivity &x &g) quodlibet.
              + let proof xb := &above &b &mr.
                ex (Order.Partial.Strict.Law.asymmetry &x &b &xb &g) quodlibet.
          }
          ipso ((_ \disj ((refl &x) \disj _)) \conj ((_ \disj &kx) \conj &beyond)).
        --
          intro e.
          modus aequans (&IHl &ol), &e |- inner.
          match &inner with | ml rest2 end.
          match &rest2 with | ak between end.
          lemma beyond
            : \forall (b : &A),
                Tree.Binary.Contains b (Tree.Binary.Node &l &x &r)
                -> &lt b &a -> \neg Closure.Reflexive &lt &k b.
          {
            intros b m g.
            simpl in &m.
            match &m with | mb | m' end.
            - ipso (&between &b &mb &g).
            - match &m' with | same | mb end.
              + leibniz &same in &g.
                let proof ax := &below &a &ml.
                ex (Order.Partial.Strict.Law.asymmetry &x &a &g &ax) quodlibet.
              + let proof ax := &below &a &ml.
                let proof xb := &above &b &mb.
                let proof over := Ordered.transitivity &a &x &b &ax &xb.
                ex (Order.Partial.Strict.Law.asymmetry &b &a &g &over) quodlibet.
          }
          ipso ((&ml \disj _) \conj (&ak \conj &beyond)).
      * intro d.
        match &d with | m rest2 end.
        match &rest2 with | ak between end.
        match &m with | ml | m' end.
        --
          lemma inside
            : \forall (b : &A),
                Tree.Binary.Contains b &l -> &lt b &a -> \neg Closure.Reflexive &lt &k b.
          {
            intros b mb g.
            ipso (&between &b (&mb \disj _) &g).
          }
          modus aequans (&IHl &ol), (&ml \conj (&ak \conj &inside)) |- found.
          leibniz &found in |- *.
          quod idem est.
        --
          match &m' with | same | mr end.
          ++
            leibniz &same in &between |- *.
            lemma lower : \forall (b : &A), Tree.Binary.Contains b &l -> &lt b &k.
            {
              intros b mb.
              let proof n := &between &b (&mb \disj _) (&below &b &mb).
              ipso (closure_complement &b &k &n).
            }
            modus aequans (ceiling.absence.specification &k &l &ol), &lower |- none.
            leibniz &none in |- *.
            quod idem est.
          ++
            let proof kx' := &between &x (_ \disj ((refl &x) \disj _)) (&above &a &mr).
            ex (&kx' (_ \disj &kx)) quodlibet.
    + let proof kx := modus aequans (Ordered.Law.comparison.equality.specification &k &x), &c.
      lemma kx' : Closure.Reflexive &lt &k &x.
      {
        simpl Closure.Reflexive in |- *.
        disj &kx, _.
      }
      divide et impera.
      * intro e.
        let proof xa := Option.Law.some.injectivity &e.
        leibniz <- &xa in |- *.
        lemma beyond
          : \forall (b : &A),
              Tree.Binary.Contains b (Tree.Binary.Node &l &x &r)
              -> &lt b &x -> \neg Closure.Reflexive &lt &k b.
        {
          intros b m g.
          leibniz <- &kx in &g.
          ipso (closure_exclusion &b &k &g).
        }
        ipso ((_ \disj ((refl &x) \disj _)) \conj (&kx' \conj &beyond)).
      * intro d.
        match &d with | m rest2 end.
        match &rest2 with | ak between end.
        match &m with | ml | m' end.
        --
          leibniz &kx in &ak.
          ex (closure_exclusion &a &x (&below &a &ml) &ak) quodlibet.
        --
          match &m' with | same | mr end.
          ++
            leibniz &same in |- *.
            quod idem est.
          ++ ex (&between &x (_ \disj ((refl &x) \disj _)) (&above &a &mr) &kx') quodlibet.
    + let proof xk
        := modus aequans (Ordered.Law.comparison.strict.transposition.specification &k &x), &c.
      divide et impera.
      * intro e.
        modus aequans (&IHr &or), &e |- inner.
        match &inner with | mr rest2 end.
        match &rest2 with | ak between end.
        lemma beyond
          : \forall (b : &A),
              Tree.Binary.Contains b (Tree.Binary.Node &l &x &r)
              -> &lt b &a -> \neg Closure.Reflexive &lt &k b.
        {
          intros b m g.
          simpl in &m.
          match &m with | mb | m' end.
          - let proof bk := Ordered.transitivity &b &x &k (&below &b &mb) &xk.
            ipso (closure_exclusion &b &k &bk).
          - match &m' with | same | mb end.
            + leibniz &same in |- *.
              ipso (closure_exclusion &x &k &xk).
            + ipso (&between &b &mb &g).
        }
        ipso ((_ \disj (_ \disj &mr)) \conj (&ak \conj &beyond)).
      * intro d.
        match &d with | m rest2 end.
        match &rest2 with | ak between end.
        match &m with | ml | m' end.
        --
          let proof ak' := Ordered.transitivity &a &x &k (&below &a &ml) &xk.
          ex (closure_exclusion &a &k &ak' &ak) quodlibet.
        --
          match &m' with | same | mr end.
          ++
            leibniz &same in &ak.
            ex (closure_exclusion &x &k &xk &ak) quodlibet.
          ++
            lemma inside
              : \forall (b : &A),
                  Tree.Binary.Contains b &r -> &lt b &a -> \neg Closure.Reflexive &lt &k b.
            {
              intros b mb g.
              ipso (&between &b (_ \disj (_ \disj &mb)) &g).
            }
            let proof facto := modus aequans (&IHr &or), (&mr \conj (&ak \conj &inside)).
            ipso facto.
Qed.

End ceiling. (* Tree.Bst.Law.ceiling *)

End Law. (* Tree.Bst.Law *)

End Bst. (* Tree.Bst *)

End Tree. (* Tree *)
