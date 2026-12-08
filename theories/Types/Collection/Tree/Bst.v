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
(* [forall {A : Type}, (A -> A -> Prop) -> Tree.Binary A -> Prop] *)
Fixpoint Ordered {A : Type} (lt : A -> A -> Prop) (t : Tree.Binary A) : Prop :=
  match t with
  | Tree.Binary.Leaf       => Verum
  | Tree.Binary.Node l a r =>
      Tree.Binary.All (fun (b : A) . lt b a) l
      /\ Tree.Binary.All (fun (b : A) . lt a b) r
      /\ Ordered lt l
      /\ Ordered lt r
  end.

Module test. (* Tree.Bst.test *)

(* The test that a tree is ordered by [compare], answered as a [Bool]: at every
 * node each element of the left subtree compares [Less] with the node's, and
 * the node's compares [Less] with each element of the right subtree.
 *)
(* Tree.Bst.test.ordered *)
(* [forall {A : Type}, (A -> A -> Comparison) -> Tree.Binary A -> Bool] *)
Fixpoint ordered {A : Type} (compare : A -> A -> Comparison) (t : Tree.Binary A) : Bool :=
  match t with
  | Tree.Binary.Leaf       => true
  | Tree.Binary.Node l a r =>
      Bool.and
        (Tree.Binary.all
          (fun (b : A) .
            match compare b a with
            | Comparison.Less    => true
            | Comparison.Equal   => false
            | Comparison.Greater => false
            end)
          l)
        (Bool.and
          (Tree.Binary.all
            (fun (b : A) .
              match compare a b with
              | Comparison.Less    => true
              | Comparison.Equal   => false
              | Comparison.Greater => false
              end)
            r)
          (Bool.and (ordered compare l) (ordered compare r)))
  end.

(* [compare a b] picks one subtree at each node, so the search follows one path
 * and never reads the other subtree. Its answer is the tree's membership
 * only where the tree is [Ordered].
 *)
(* Tree.Bst.test.member *)
(* [forall {A : Type}, (A -> A -> Comparison) -> A -> Tree.Binary A -> Bool] *)
Fixpoint member {A : Type} (compare : A -> A -> Comparison) (a : A) (t : Tree.Binary A) : Bool :=
  match t with
  | Tree.Binary.Leaf       => false
  | Tree.Binary.Node l b r =>
      match compare a b with
      | Comparison.Less    => member compare a l
      | Comparison.Equal   => true
      | Comparison.Greater => member compare a r
      end
  end.

End test. (* Tree.Bst.test *)

(* [insert] walks the path [test.member] walks and puts [a] at the leaf it
 * ends on. An element the tree already holds is not added again, so the
 * tree holds each element once.
 *)
(* Tree.Bst.insert *)
(* [forall {A : Type}, (A -> A -> Comparison) -> A -> Tree.Binary A -> Tree.Binary A] *)
Fixpoint insert {A : Type} (compare : A -> A -> Comparison) (a : A) (t : Tree.Binary A)
  : Tree.Binary A :=
  match t with
  | Tree.Binary.Leaf       => Tree.Binary.Node Tree.Binary.Leaf a Tree.Binary.Leaf
  | Tree.Binary.Node l b r =>
      match compare a b with
      | Comparison.Less    => Tree.Binary.Node (insert compare a l) b r
      | Comparison.Equal   => Tree.Binary.Node l b r
      | Comparison.Greater => Tree.Binary.Node l b (insert compare a r)
      end
  end.

Local Open Scope principia_product_scope.

Module pop. (* Tree.Bst.pop *)

(* The smallest element of an ordered tree is its leftmost one.
 * [pop.minimum] answers with it and with the tree that is left, and with
 * [None] on a leaf.
 *)
(* Tree.Bst.pop.minimum *)
(* [forall {A : Type}, Tree.Binary A -> Option (A * Tree.Binary A)] *)
Fixpoint minimum {A : Type} (t : Tree.Binary A) : Option (A * Tree.Binary A) :=
  match t with
  | Tree.Binary.Leaf       => None
  | Tree.Binary.Node l a r =>
      match minimum l with
      | None         => Some (a, r)
      | Some (m, l') => Some (m, Tree.Binary.Node l' a r)
      end
  end.

End pop. (* Tree.Bst.pop *)

(* One tree out of two, for an [l] that lies wholly below [r]: the smallest
 * element of [r] becomes the root, the one element that may stand between
 * the two.
 *)
(* Tree.Bst.join *)
(* [forall {A : Type}, Tree.Binary A -> Tree.Binary A -> Tree.Binary A] *)
Definition join := fun {A : Type} (l : Tree.Binary A) (r : Tree.Binary A) .
  match pop.minimum r with
  | None         => l
  | Some (m, r') => Tree.Binary.Node l m r'
  end.

(* [remove] walks the path [test.member] walks. Where it finds [a], the node
 * goes and its two subtrees are joined.
 *)
(* Tree.Bst.remove *)
(* [forall {A : Type}, (A -> A -> Comparison) -> A -> Tree.Binary A -> Tree.Binary A] *)
Fixpoint remove {A : Type} (compare : A -> A -> Comparison) (a : A) (t : Tree.Binary A)
  : Tree.Binary A :=
  match t with
  | Tree.Binary.Leaf       => Tree.Binary.Leaf
  | Tree.Binary.Node l b r =>
      match compare a b with
      | Comparison.Less    => Tree.Binary.Node (remove compare a l) b r
      | Comparison.Equal   => join l r
      | Comparison.Greater => Tree.Binary.Node l b (remove compare a r)
      end
  end.

Module Law. (* Tree.Bst.Law *)

Module order. (* Tree.Bst.Law.order *)

(* Tree.Bst.Law.order.reflection *)
Theorem reflection
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
      Ordered.T compare lt ->
      forall (t : Tree.Binary A), Assert (test.ordered compare t) <-> Ordered lt t.
Proof.
  intros A compare lt C t.
  (* The test at each node answers [true] exactly for [Less], which is [lt]. *)
  lemma equal
    : forall (x : &A) (y : &A),
        Assert
          (match &compare x y with
           | Comparison.Less    => true
           | Comparison.Equal   => false
           | Comparison.Greater => false
           end)
        <-> &lt x y.
  {
    intros x y.
    match (&compare &x &y) with | | | end |- c.
    - simpl in |- *.
      divide et impera.
      + intro v.
        let proof facto := modus aequans (Ordered.Law.comparison.strict.specification &x &y), &c.
        ipso facto.
      + intro h.
        ipso I.
    - simpl in |- *.
      divide et impera.
      + intro f.
        ex &f quodlibet.
      + intro h.
        modus aequans (Ordered.Law.comparison.equality.specification &x &y), &c |- e.
        leibniz &e in &h.
        ex (Ordered.Law.order.strict.irreflexivity &y &h) quodlibet.
    - simpl in |- *.
      divide et impera.
      + intro f.
        ex &f quodlibet.
      + intro h.
        modus aequans
          (Ordered.Law.comparison.strict.transposition.specification &x &y), &c |- yx.
        ex (Order.Partial.Strict.Law.asymmetry &x &y &h &yx) quodlibet.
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
        := conjoin
            (Tree.Binary.Law.quantification.all.monotonicity
              (fun (x : &A) . Biconditional.Law.forward.elimination (&equal x &a)) &bl),
            (conjoin
              (Tree.Binary.Law.quantification.all.monotonicity
                (fun (x : &A) . Biconditional.Law.forward.elimination (&equal &a x)) &ar),
              (conjoin (modus aequans &IHl, &ol), (modus aequans &IHr, &or))).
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
      modus aequans (Assert.Law.conjunction _ _), (conjoin &il, &ir) |- h5.
      modus aequans (Assert.Law.conjunction _ _), (conjoin &ha, &h5) |- h4.
      ipso (modus aequans (Assert.Law.conjunction _ _), (conjoin &hb, &h4)).
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Tree.Bst.Law.order.reflection) :: known ().

(* An ordered tree lists its elements in increasing order. *)
(* Tree.Bst.Law.order.sortedness *)
Theorem sortedness
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
      Ordered.T compare lt ->
      forall (t : Tree.Binary A),
        Ordered lt t -> List.Sorted (Ordered.less_than compare) (Tree.Binary.convert.into.list t).
Proof.
  intros A compare lt C t.
  lemma transitive
    : forall (a : &A) (b : &A) (c : &A),
        Ordered.less_than &compare a b = true -> Ordered.less_than &compare b c = true ->
        Ordered.less_than &compare a c = true.
  {
    intros a b c ab bc.
    modus aequans (Ordered.Law.order.strict.reflection &a &b), &ab |- ab'.
    modus aequans (Ordered.Law.order.strict.reflection &b &c), &bc |- bc'.
    let proof facto
      := modus aequans
          (Ordered.Law.order.strict.reflection &a &c), (Ordered.transitivity &a &b &c &ab' &bc').
    ipso facto.
  }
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
          (fun (x : &A) . Ordered.less_than &compare x &a = true) (Tree.Binary.convert.into.list &l).
    {
      let proof facto
        := List.Law.quantification.all.monotonicity
            (fun (x : &A) (h : &lt x &a) . modus aequans (Ordered.Law.order.strict.reflection x &a), h)
            &al'.
      ipso facto.
    }
    lemma above
      : List.All
          (fun (x : &A) . Ordered.less_than &compare &a x = true) (Tree.Binary.convert.into.list &r).
    {
      let proof facto
        := List.Law.quantification.all.monotonicity
            (fun (x : &A) (h : &lt &a x) . modus aequans (Ordered.Law.order.strict.reflection &a x), h)
            &ar'.
      ipso facto.
    }
    simpl in |- *.
    let proof facto
      := List.Law.sortedness.concatenation
          (Ordered.less_than &compare) &transitive (Tree.Binary.convert.into.list &l) &a
          (Tree.Binary.convert.into.list &r) (&IHl &ol) (&IHr &or) &below &above.
    ipso facto.
Qed.

End order. (* Tree.Bst.Law.order *)

Module search. (* Tree.Bst.Law.search *)

(* Tree.Bst.Law.search.specification *)
Theorem specification
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
      Ordered.T compare lt ->
      forall (a : A) (t : Tree.Binary A),
        Ordered lt t -> (test.member compare a t = true <-> Tree.Binary.Contains a t).
Proof.
  intros A compare lt C a t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) end per Tree.Binary.induction.
  - intro o.
    simpl in |- *.
    divide et impera.
    + intro e.
      ex &e quodlibet.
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
    match (&compare &a &b) with | | | end |- c.
    (* [a] is below [b]: it is in the left subtree or nowhere. *)
    + modus aequans (Ordered.Law.comparison.strict.specification &a &b), &c |- ab.
      divide et impera.
      * intro e.
        modus aequans &left, &e |- m.
        ipso (disjoin &m, _).
      * intro h.
        match &h with | m | h' end.
        -- ipso (modus aequans &left, &m).
        --
          match &h' with | e | m end.
          ++
            leibniz &e in &ab.
            ex (Ordered.Law.order.strict.irreflexivity &b &ab) quodlibet.
          ++
            modus aequans
              (Tree.Binary.Law.quantification.all.specification (fun (x : &A) . &lt &b x) &r),
              &above
              |- each.
            let proof ba : &lt &b &a := &each &a &m.
            ex (Order.Partial.Strict.Law.asymmetry &a &b &ab &ba) quodlibet.
    (* [a] is [b]: it is found at this node. *)
    + modus aequans (Ordered.Law.comparison.equality.specification &a &b), &c |- e.
      divide et impera.
      * intro h.
        ipso (disjoin _, (disjoin &e, _)).
      * intro h.
        quod idem est.
    (* [a] is above [b]: it is in the right subtree or nowhere. *)
    + modus aequans
        (Ordered.Law.comparison.strict.transposition.specification &a &b), &c |- ba.
      divide et impera.
      * intro e.
        modus aequans &right, &e |- m.
        ipso (disjoin _, (disjoin _, &m)).
      * intro h.
        match &h with | m | h' end.
        --
          modus aequans
          (Tree.Binary.Law.quantification.all.specification (fun (x : &A) . &lt x &b) &l),
          &below
          |- each.
          let proof ab : &lt &a &b := &each &a &m.
          ex (Order.Partial.Strict.Law.asymmetry &a &b &ab &ba) quodlibet.
        --
          match &h' with | e | m end.
          ++
            leibniz &e in &ba.
            ex (Ordered.Law.order.strict.irreflexivity &b &ba) quodlibet.
          ++ ipso (modus aequans &right, &m).
Qed.

End search. (* Tree.Bst.Law.search *)

Module insertion. (* Tree.Bst.Law.insertion *)

(* A predicate holds of every element after [insert] exactly when it holds
 * of the new element and of every element before.
 *)
(* Tree.Bst.Law.insertion.all *)
Theorem all
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
      Ordered.T compare lt ->
      forall (P : A -> Prop) (a : A) (t : Tree.Binary A),
        Tree.Binary.All P (insert compare a t) <-> P a /\ Tree.Binary.All P t.
Proof.
  intros A compare lt C P a t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) end per Tree.Binary.induction.
  - simpl in |- *.
    divide et impera.
    + intro h.
      match &h with | v h' end.
      match &h' with | pa v' end.
      ipso (conjoin &pa, I).
    + intro h.
      match &h with | pa v end.
      ipso (conjoin I, (conjoin &pa, I)).
  - simpl in |- *.
    match (&compare &a &b) with | | | end |- c.
    + simpl in |- *.
      divide et impera.
      * intro h.
        match &h with | inserted rest end.
        modus aequans &IHl, &inserted |- both.
        match &both with | pa pl end.
        ipso (conjoin &pa, (conjoin &pl, &rest)).
      * intro h.
        match &h with | pa h' end.
        match &h' with | pl rest end.
        modus aequans &IHl, (conjoin &pa, &pl) |- inserted.
        ipso (conjoin &inserted, &rest).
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
        ipso (conjoin &pa, (conjoin &pl, (conjoin &pb, &pr))).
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
        ipso (conjoin &pa, (conjoin &pl, (conjoin &pb, &pr))).
      * intro h.
        match &h with | pa h1 end.
        match &h1 with | pl h2 end.
        match &h2 with | pb pr end.
        modus aequans &IHr, (conjoin &pa, &pr) |- inserted.
        ipso (conjoin &pl, (conjoin &pb, &inserted)).
Qed.

(* This law asks for no ordered tree: [insert] adds [a] and loses nothing
 * on any tree.
 *)
(* Tree.Bst.Law.insertion.membership *)
Theorem membership
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
      Ordered.T compare lt ->
      forall (a : A) (b : A) (t : Tree.Binary A),
        Tree.Binary.Contains b (insert compare a t) <-> b = a \/ Tree.Binary.Contains b t.
Proof.
  intros A compare lt C a b t.
  match &t with | Leaf | Node (l by IHl) c (r by IHr) end per Tree.Binary.induction.
  - simpl in |- *.
    divide et impera.
    + intro h.
      match &h with | f | h' end; try? [quod est absurdum].
      match &h' with | e | f end; try? [quod est absurdum].
      ipso (disjoin &e, _).
    + intro h.
      match &h with | e | f end; try? [quod est absurdum].
      ipso (disjoin _, (disjoin &e, _)).
  - simpl in |- *.
    match (&compare &a &c) with | | | end |- k.
    + simpl in |- *.
      divide et impera.
      * intro h.
        match &h with | m | rest end.
        --
          modus aequans &IHl, &m |- found.
          match &found with | e | m' end.
          ++ ipso (disjoin &e, _).
          ++ ipso (disjoin _, (disjoin &m', _)).
        -- ipso (disjoin _, (disjoin _, &rest)).
      * intro h.
        match &h with | e | h' end.
        --
          modus aequans &IHl, (disjoin &e, _) |- m.
          ipso (disjoin &m, _).
        --
          match &h' with | m | rest end.
          ++
            modus aequans &IHl, (disjoin _, &m) |- m'.
            ipso (disjoin &m', _).
          ++ ipso (disjoin _, &rest).
    (* [a] is [c], already in the tree: [b = a] is [b = c]. *)
    + modus aequans (Ordered.Law.comparison.equality.specification &a &c), &k |- ac.
      simpl in |- *.
      divide et impera.
      * intro h.
        ipso (disjoin _, &h).
      * intro h.
        match &h with | e | present end.
        --
          trans &e, &ac |- bc.
          ipso (disjoin _, (disjoin &bc, _)).
        -- ipso &present.
    + simpl in |- *.
      divide et impera.
      * intro h.
        match &h with | m | h' end.
        -- ipso (disjoin _, (disjoin &m, _)).
        --
          match &h' with | e | m end.
          ++ ipso (disjoin _, (disjoin _, (disjoin &e, _))).
          ++
            modus aequans &IHr, &m |- found.
            match &found with | e | m' end.
            ** ipso (disjoin &e, _).
            ** ipso (disjoin _, (disjoin _, (disjoin _, &m'))).
      * intro h.
        match &h with | e | h1 end.
        --
          modus aequans &IHr, (disjoin &e, _) |- m.
          ipso (disjoin _, (disjoin _, &m)).
        --
          match &h1 with | m | h2 end.
          ++ ipso (disjoin &m, _).
          ++
            match &h2 with | e | m end.
            ** ipso (disjoin _, (disjoin &e, _)).
            **
              modus aequans &IHr, (disjoin _, &m) |- m'.
              ipso (disjoin _, (disjoin _, &m')).
Qed.

(* Tree.Bst.Law.insertion.preservation *)
Theorem preservation
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
      Ordered.T compare lt ->
      forall (a : A) (t : Tree.Binary A), Ordered lt t -> Ordered lt (insert compare a t).
Proof.
  intros A compare lt C a t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) end per Tree.Binary.induction.
  - intro o.
    simpl in |- *.
    ipso (conjoin I, (conjoin I, (conjoin I, I))).
  - intro o.
    simpl in &o.
    match &o with | below o1 end.
    match &o1 with | above o2 end.
    match &o2 with | lower upper end.
    simpl in |- *.
    match (&compare &a &b) with | | | end |- c.
    (* [a] goes into the left subtree, and is below [b] as all of it is. *)
    + modus aequans (Ordered.Law.comparison.strict.specification &a &b), &c |- ab.
      simpl in |- *.
      let proof spec
        : Tree.Binary.All (fun (x : &A) . &lt x &b) (insert &compare &a &l)
          <-> &lt &a &b /\ Tree.Binary.All (fun (x : &A) . &lt x &b) &l
        := insertion.all &C (fun (x : &A) . &lt x &b) &a &l.
      modus aequans &spec, (conjoin &ab, &below) |- inserted.
      modus ponens &IHl, &lower |- kept.
      ipso (conjoin &inserted, (conjoin &above, (conjoin &kept, &upper))).
    + simpl in |- *.
      ipso (conjoin &below, (conjoin &above, (conjoin &lower, &upper))).
    (* [a] goes into the right subtree, and is above [b] as all of it is. *)
    + modus aequans
        (Ordered.Law.comparison.strict.transposition.specification &a &b), &c |- ba.
      simpl in |- *.
      let proof spec
        : Tree.Binary.All (fun (x : &A) . &lt &b x) (insert &compare &a &r)
          <-> &lt &b &a /\ Tree.Binary.All (fun (x : &A) . &lt &b x) &r
        := insertion.all &C (fun (x : &A) . &lt &b x) &a &r.
      modus aequans &spec, (conjoin &ba, &above) |- inserted.
      modus ponens &IHr, &upper |- kept.
      ipso (conjoin &below, (conjoin &inserted, (conjoin &lower, &kept))).
Qed.

End insertion. (* Tree.Bst.Law.insertion *)

Module popping. (* Tree.Bst.Law.popping *)

Module minimum. (* Tree.Bst.Law.popping.minimum *)

Module absence. (* Tree.Bst.Law.popping.minimum.absence *)

(* Tree.Bst.Law.popping.minimum.absence.specification *)
Theorem specification
  : forall {A : Type} (t : Tree.Binary A), pop.minimum t = None <-> t = Tree.Binary.Leaf.
Proof.
  intros A t.
  divide et impera.
  - match &t with | Leaf | Node l a r end.
    + intro e.
      quod idem est.
    + simpl in |- *.
      match (pop.minimum &l) with | None | Some p end |- found.
      * intro e.
        ex &e quodlibet.
      * match &p with | m l' end.
        intro e.
        ex &e quodlibet.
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
  : forall {A : Type} (t : Tree.Binary A) (m : A) (rest : Tree.Binary A),
      pop.minimum t = Some (m, rest) ->
      forall (b : A), Tree.Binary.Contains b t <-> b = m \/ Tree.Binary.Contains b rest.
Proof.
  intros A t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction.
  - intros m rest e b.
    ex &e quodlibet.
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
        ipso (disjoin _, &h).
    + match &p with | m' l' end.
      intros e b.
      match (Product.Law.introduction.injectivity (Option.Law.some.injectivity &e)) with | mm nr end.
      leibniz <- &mm, <- &nr in |- *.
      simpl in |- *.
      let proof spec := &IHl &m' &l' (refl (Some (&m', &l'))) &b.
      divide et impera.
      * intro h.
        match &h with | inside | others end.
        --
          modus aequans &spec, &inside |- d.
          match &d with | least | kept end.
          ++ ipso (disjoin &least, _).
          ++ ipso (disjoin _, (disjoin &kept, _)).
        -- ipso (disjoin _, (disjoin _, &others)).
      * intro h.
        match &h with | least | h' end.
        --
          modus aequans &spec, (disjoin &least, _) |- inside.
          ipso (disjoin &inside, _).
        --
          match &h' with | kept | others end.
          ++
            modus aequans &spec, (disjoin _, &kept) |- inside.
            ipso (disjoin &inside, _).
          ++ ipso (disjoin _, &others).
Qed.

(* Transitivity is the one property of [lt] this law reads, so it takes
 * that alone and no comparison.
 *)
(* Tree.Bst.Law.popping.minimum.minimality *)
Theorem minimality
  : forall {A : Type} {lt : A -> A -> Prop},
      (forall (x : A) (y : A) (z : A), lt x y -> lt y z -> lt x z) ->
      forall (t : Tree.Binary A) (m : A) (rest : Tree.Binary A),
        Ordered lt t -> pop.minimum t = Some (m, rest) ->
        Tree.Binary.All (fun (b : A) . lt m b) rest.
Proof.
  intros A lt transitive t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction.
  - intros m rest o e.
    ex &e quodlibet.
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
      let proof smaller := &IHl &m' &l' &lower (refl (Some (&m', &l'))).
      lemma inside : Tree.Binary.Contains &m' &l.
      {
        modus aequans
          (popping.minimum.membership &l &m' &l' &found &m'), (disjoin (refl &m'), _)
          |- member.
        ipso &member.
      }
      modus aequans
        (Tree.Binary.Law.quantification.all.specification (fun (b : &A) . &lt b &a) &l), &below
        |- each.
      let proof ma : &lt &m' &a := &each &m' &inside.
      lemma beyond : Tree.Binary.All (fun (b : &A) . &lt &m' b) &r.
      {
        let proof facto
          := Tree.Binary.Law.quantification.all.monotonicity
              (fun (b : &A) (ab : &lt &a b) . &transitive &m' &a b &ma ab) &above.
        ipso facto.
      }
      ipso (conjoin &smaller, (conjoin &ma, &beyond)).
Qed.

(* Tree.Bst.Law.popping.minimum.preservation *)
Theorem preservation
  : forall {A : Type} {lt : A -> A -> Prop} (t : Tree.Binary A) (m : A) (rest : Tree.Binary A),
      Ordered lt t -> pop.minimum t = Some (m, rest) -> Ordered lt rest.
Proof.
  intros A lt t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction.
  - intros m rest o e.
    ex &e quodlibet.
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
      let proof kept := &IHl &m' &l' &lower (refl (Some (&m', &l'))).
      modus aequans
        (Tree.Binary.Law.quantification.all.specification (fun (b : &A) . &lt b &a) &l), &below
        |- each.
      lemma every : forall (x : &A), Tree.Binary.Contains x &l' -> &lt x &a.
      {
        intros x member.
        modus aequans (popping.minimum.membership &l &m' &l' &found &x), (disjoin _, &member) |- inside.
        ipso (&each &x &inside).
      }
      let proof after
        : Tree.Binary.All (fun (b : &A) . &lt b &a) &l'
          <-> (forall (x : &A), Tree.Binary.Contains x &l' -> &lt x &a)
        := Tree.Binary.Law.quantification.all.specification (fun (b : &A) . &lt b &a) &l'.
      modus aequans &after, &every |- smaller.
      ipso (conjoin &smaller, (conjoin &above, (conjoin &kept, &upper))).
Qed.

End minimum. (* Tree.Bst.Law.popping.minimum *)

End popping. (* Tree.Bst.Law.popping *)

Module joining. (* Tree.Bst.Law.joining *)

(* Tree.Bst.Law.joining.membership *)
Theorem membership
  : forall {A : Type} (l : Tree.Binary A) (r : Tree.Binary A) (b : A),
      Tree.Binary.Contains b (join l r) <-> Tree.Binary.Contains b l \/ Tree.Binary.Contains b r.
Proof.
  intros A l r b.
  simpl join in |- *.
  match (pop.minimum &r) with | None | Some p end |- found.
  - modus aequans (popping.minimum.absence.specification &r), &found |- empty.
    leibniz &empty in |- *.
    simpl in |- *.
    divide et impera.
    + intro h.
      ipso (disjoin &h, _).
    + intro h.
      match &h with | m | f end; try? [quod est absurdum].
      ipso &m.
  - match &p with | m r' end.
    simpl in |- *.
    let proof spec := popping.minimum.membership &r &m &r' &found &b.
    divide et impera.
    + intro h.
      match &h with | inside | rest end.
      * ipso (disjoin &inside, _).
      * ipso (disjoin _, (modus aequans &spec, &rest)).
    + intro h.
      match &h with | inside | beyond end.
      * ipso (disjoin &inside, _).
      * modus aequans &spec, &beyond |- rest.
        ipso (disjoin _, &rest).
Qed.

(* [b] stands between the two trees: every element of [l] is below it, and
 * every element of [r] above it.
 *)
(* Tree.Bst.Law.joining.preservation *)
Theorem preservation
  : forall {A : Type} {lt : A -> A -> Prop},
      (forall (x : A) (y : A) (z : A), lt x y -> lt y z -> lt x z) ->
      forall (b : A) (l : Tree.Binary A) (r : Tree.Binary A),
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
        (popping.minimum.membership &r &m &r' &found &m), (disjoin (refl &m), _)
        |- member.
      ipso &member.
    }
    modus aequans
      (Tree.Binary.Law.quantification.all.specification (fun (x : &A) . &lt &b x) &r), &above
      |- each.
    let proof bm : &lt &b &m := &each &m &inside.
    lemma smaller : Tree.Binary.All (fun (x : &A) . &lt x &m) &l.
    {
      let proof facto
        := Tree.Binary.Law.quantification.all.monotonicity
            (fun (x : &A) (xb : &lt x &b) . &transitive x &b &m xb &bm) &below.
      ipso facto.
    }
    let proof larger := popping.minimum.minimality &transitive &r &m &r' &upper &found.
    let proof kept := popping.minimum.preservation &r &m &r' &upper &found.
    ipso (conjoin &smaller, (conjoin &larger, (conjoin &lower, &kept))).
Qed.

End joining. (* Tree.Bst.Law.joining *)

Module removal. (* Tree.Bst.Law.removal *)

(* Tree.Bst.Law.removal.membership *)
Theorem membership
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
      Ordered.T compare lt ->
      forall (a : A) (b : A) (t : Tree.Binary A),
        Ordered lt t ->
        (Tree.Binary.Contains b (remove compare a t) <-> Tree.Binary.Contains b t /\ ~ (b = a)).
Proof.
  intros A compare lt C a b t.
  match &t with | Leaf | Node (l by IHl) c (r by IHr) end per Tree.Binary.induction.
  - intro o.
    simpl in |- *.
    divide et impera.
    + intro f.
      ex &f quodlibet.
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
    match (&compare &a &c) with | | | end |- k.
    (* [a] is below [c]: it is removed from the left subtree. *)
    + modus aequans (Ordered.Law.comparison.strict.specification &a &c), &k |- ac.
      simpl in |- *.
      divide et impera.
      * intro h.
        match &h with | m | h' end.
        --
          modus aequans &left, &m |- both.
          match &both with | inside differs end.
          ipso (conjoin (disjoin &inside, _), &differs).
        --
          match &h' with | e | m end.
          ++
            lemma differs : ~ (&b = &a).
            {
              simpl (~ _) in |- *.
              intro ba.
              leibniz <- &ba in &ac.
              leibniz &e in &ac.
              ex (Ordered.Law.order.strict.irreflexivity &c &ac) quodlibet.
            }
            ipso (conjoin (disjoin _, (disjoin &e, _)), &differs).
          ++
            lemma differs : ~ (&b = &a).
            {
              simpl (~ _) in |- *.
              intro ba.
              let proof cb : &lt &c &b := &over &b &m.
              leibniz &ba in &cb.
              ex (Order.Partial.Strict.Law.asymmetry &a &c &ac &cb) quodlibet.
            }
            ipso (conjoin (disjoin _, (disjoin _, &m)), &differs).
      * intro h.
        match &h with | present differs end.
        match &present with | m | rest end.
        --
          modus aequans &left, (conjoin &m, &differs) |- kept.
          ipso (disjoin &kept, _).
        -- ipso (disjoin _, &rest).
    (* [a] is [c]: the node goes, and its two subtrees are joined. *)
    + modus aequans (Ordered.Law.comparison.equality.specification &a &c), &k |- ac.
      let proof joined := joining.membership &l &r &b.
      divide et impera.
      * intro h.
        modus aequans &joined, &h |- either.
        match &either with | m | m end.
        --
          lemma differs : ~ (&b = &a).
          {
            simpl (~ _) in |- *.
            intro ba.
            let proof bc : &lt &b &c := &under &b &m.
            leibniz &ba in &bc.
            leibniz &ac in &bc.
            ex (Ordered.Law.order.strict.irreflexivity &c &bc) quodlibet.
          }
          ipso (conjoin (disjoin &m, _), &differs).
        --
          lemma differs : ~ (&b = &a).
          {
            simpl (~ _) in |- *.
            intro ba.
            let proof cb : &lt &c &b := &over &b &m.
            leibniz &ba in &cb.
            leibniz &ac in &cb.
            ex (Ordered.Law.order.strict.irreflexivity &c &cb) quodlibet.
          }
          ipso (conjoin (disjoin _, (disjoin _, &m)), &differs).
      * intro h.
        match &h with | present differs end.
        match &present with | m | rest end.
        -- ipso (modus aequans &joined, (disjoin &m, _)).
        --
          match &rest with | e | m end.
          ++
            trans &e, (symm &ac) |- ba.
            ex (&differs &ba) quodlibet.
          ++ ipso (modus aequans &joined, (disjoin _, &m)).
    (* [a] is above [c]: it is removed from the right subtree. *)
    + modus aequans
        (Ordered.Law.comparison.strict.transposition.specification &a &c), &k |- ca.
      simpl in |- *.
      divide et impera.
      * intro h.
        match &h with | m | h' end.
        --
          lemma differs : ~ (&b = &a).
          {
            simpl (~ _) in |- *.
            intro ba.
            let proof bc : &lt &b &c := &under &b &m.
            leibniz &ba in &bc.
            ex (Order.Partial.Strict.Law.asymmetry &a &c &bc &ca) quodlibet.
          }
          ipso (conjoin (disjoin &m, _), &differs).
        --
          match &h' with | e | m end.
          ++
            lemma differs : ~ (&b = &a).
            {
              simpl (~ _) in |- *.
              intro ba.
              leibniz <- &ba in &ca.
              leibniz &e in &ca.
              ex (Ordered.Law.order.strict.irreflexivity &c &ca) quodlibet.
            }
            ipso (conjoin (disjoin _, (disjoin &e, _)), &differs).
          ++
            modus aequans &right, &m |- both.
            match &both with | inside differs end.
            ipso (conjoin (disjoin _, (disjoin _, &inside)), &differs).
      * intro h.
        match &h with | present differs end.
        match &present with | m | rest end.
        -- ipso (disjoin &m, _).
        --
          match &rest with | e | m end.
          ++ ipso (disjoin _, (disjoin &e, _)).
          ++
            modus aequans &right, (conjoin &m, &differs) |- kept.
            ipso (disjoin _, (disjoin _, &kept)).
Qed.

(* Tree.Bst.Law.removal.preservation *)
Theorem preservation
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
      Ordered.T compare lt ->
      forall (a : A) (t : Tree.Binary A), Ordered lt t -> Ordered lt (remove compare a t).
Proof.
  intros A compare lt C a t.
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
    match (&compare &a &c) with | | | end |- k.
    (* What is left of the left subtree was in it, so it is still below [c]. *)
    + simpl in |- *.
      modus ponens &IHl, &lower |- kept.
      modus aequans
        (Tree.Binary.Law.quantification.all.specification (fun (x : &A) . &lt x &c) &l), &below
        |- under.
      lemma every : forall (x : &A), Tree.Binary.Contains x (remove &compare &a &l) -> &lt x &c.
      {
        intros x member.
        modus aequans (removal.membership &C &a &x &l &lower), &member |- both.
        match &both with | inside differs end.
        ipso (&under &x &inside).
      }
      let proof after
        : Tree.Binary.All (fun (x : &A) . &lt x &c) (remove &compare &a &l)
          <-> (forall (x : &A), Tree.Binary.Contains x (remove &compare &a &l) -> &lt x &c)
        := Tree.Binary.Law.quantification.all.specification
          (fun (x : &A) . &lt x &c) (remove &compare &a &l).
      modus aequans &after, &every |- smaller.
      ipso (conjoin &smaller, (conjoin &above, (conjoin &kept, &upper))).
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
      lemma every : forall (x : &A), Tree.Binary.Contains x (remove &compare &a &r) -> &lt &c x.
      {
        intros x member.
        modus aequans (removal.membership &C &a &x &r &upper), &member |- both.
        match &both with | inside differs end.
        ipso (&over &x &inside).
      }
      let proof after
        : Tree.Binary.All (fun (x : &A) . &lt &c x) (remove &compare &a &r)
          <-> (forall (x : &A), Tree.Binary.Contains x (remove &compare &a &r) -> &lt &c x)
        := Tree.Binary.Law.quantification.all.specification
          (fun (x : &A) . &lt &c x) (remove &compare &a &r).
      modus aequans &after, &every |- larger.
      ipso (conjoin &below, (conjoin &larger, (conjoin &lower, &kept))).
Qed.

End removal. (* Tree.Bst.Law.removal *)

End Law. (* Tree.Bst.Law *)

End Bst. (* Tree.Bst *)

End Tree. (* Tree *)
