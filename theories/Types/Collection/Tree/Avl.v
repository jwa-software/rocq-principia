(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Tactic.EX_FALSO_QUODLIBET.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Collection.Tree.
From Principia Require Import Types.Collection.Tree.Bst.
From Principia Require Import Types.Former.Assert.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Number.Nat0.Fast.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Container.
From Principia Require Import Types.Typeclass.Iterable.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Sized.

Local Unset Elimination Schemes.

Module Tree. (* Tree *)

(* An AVL tree is a binary tree that stores at each node the height of the
 * subtree there, and keeps the heights of every node's two subtrees within
 * one of each other, so that a path from the root is short.
 *)
Module Avl. (* Tree.Avl *)

(* A node holds its left subtree, its element, its right subtree, and last
 * the height of the subtree it roots.
 *)
(* Tree.Avl.T *)
Inductive T (A : Type) : Type :=
  | Leaf : T A
  | Node : T A -> A -> T A -> Nat0.Fast -> T A.

Arguments Leaf {A}.
Arguments Node {A} l a r h.

Abbreviation Avl := T.

Local Open Scope principia_nat0_fast_scope.

(* The eliminator that [match ... per] takes, written out. Each hypothesis
 * stands right after the subtree it is about.
 *)
(* Tree.Avl.induction *)
Definition induction
  : forall (A : Type) (P : Avl A -> Prop),
      P Leaf ->
      (forall (l : Avl A), P l ->
        forall (a : A) (r : Avl A), P r -> forall (h : Nat0.Fast), P (Node l a r h)) ->
      (forall (t : Avl A), P t)
  := fun (A : Type) (P : Avl A -> Prop) (base : P Leaf)
      (step : forall (l : Avl A), P l ->
        forall (a : A) (r : Avl A), P r -> forall (h : Nat0.Fast), P (Node l a r h)) .
      fix go (t : Avl A) : P t :=
        match t with
        | Leaf         => base
        | Node l a r h => step l (go l) a r (go r) h
        end.

(* The stored height, read in one step; a leaf has height zero. *)
(* Tree.Avl.height *)
(* [forall {A : Type}, Avl A -> Nat0.Fast] *)
Definition height := fun {A : Type} (t : Avl A) .
  match t with
  | Tree.Avl.Leaf         => Nat0.Fast.Zero
  | Tree.Avl.Node _ _ _ h => h
  end.

(* A node over [l] and [r] whose stored height is one above the higher of
 * the two.
 *)
(* Tree.Avl.node *)
(* [forall {A : Type}, Avl A -> A -> Avl A -> Avl A] *)
Definition node := fun {A : Type} (l : Avl A) (a : A) (r : Avl A) .
  Tree.Avl.Node l a r (++ (Nat0.Fast.max (height l) (height r))).

Module convert. (* Tree.Avl.convert *)

Module into. (* Tree.Avl.convert.into *)

(* The same tree without its heights. *)
(* Tree.Avl.convert.into.tree *)
(* [forall {A : Type}, Avl A -> Tree.Binary A] *)
Fixpoint tree {A : Type} (t : Avl A) : Tree.Binary A :=
  match t with
  | Tree.Avl.Leaf         => Tree.Binary.Leaf
  | Tree.Avl.Node l a r _ => Tree.Binary.Node (tree l) a (tree r)
  end.

End into. (* Tree.Avl.convert.into *)

End convert. (* Tree.Avl.convert *)

(* [a] is an element of [t], read on the tree without its heights. *)
(* Tree.Avl.Contains *)
(* [forall {A : Type}, A -> Avl A -> Prop] *)
Definition Contains := fun {A : Type} (a : A) (t : Avl A) .
  Tree.Binary.Contains a (convert.into.tree t).

(* Every stored height is right: at each node, one above the higher of the
 * heights its two subtrees store. A tree built by hand may store any number,
 * so this is a proposition about a tree, not a property of the type; with
 * it, the stored height is the height of [convert.into.tree], by
 * [measurement.specification].
 *)
(* Tree.Avl.Measured *)
(* [forall {A : Type}, Avl A -> Prop] *)
Fixpoint Measured {A : Type} (t : Avl A) : Prop :=
  match t with
  | Tree.Avl.Leaf         => Verum
  | Tree.Avl.Node l _ r h => h = ++ (Nat0.Fast.max (height l) (height r)) /\ Measured l /\ Measured r
  end.

(* At each node the heights of the two subtrees are equal or one apart. Each
 * case is an equation, so that a proof meets no inequality.
 *)
(* Tree.Avl.Balanced *)
(* [forall {A : Type}, Avl A -> Prop] *)
Fixpoint Balanced {A : Type} (t : Avl A) : Prop :=
  match t with
  | Tree.Avl.Leaf         => Verum
  | Tree.Avl.Node l _ r _ =>
      (height l = height r \/ height l = ++ (height r) \/ height r = ++ (height l))
      /\ Balanced l
      /\ Balanced r
  end.

(* The order of a search tree, read on the tree without its heights: at
 * every node the left subtree holds what is below the node's element, and
 * the right subtree what is above it.
 *)
(* Tree.Avl.Ordered *)
(* [forall {A : Type}, (A -> A -> Prop) -> Avl A -> Prop] *)
Definition Ordered := fun {A : Type} (lt : A -> A -> Prop) (t : Avl A) .
  Tree.Bst.Ordered lt (convert.into.tree t).

Module test. (* Tree.Avl.test *)

(* The test that a tree is [Measured], answered as a [Bool]. *)
(* Tree.Avl.test.measured *)
(* [forall {A : Type}, Avl A -> Bool] *)
Fixpoint measured {A : Type} (t : Avl A) : Bool :=
  match t with
  | Tree.Avl.Leaf         => true
  | Tree.Avl.Node l _ r h =>
      Bool.and
        (Nat0.Fast.equal_to h (++ (Nat0.Fast.max (height l) (height r))))
        (Bool.and (measured l) (measured r))
  end.

(* The test that a tree is [Balanced], answered as a [Bool]. *)
(* Tree.Avl.test.balanced *)
(* [forall {A : Type}, Avl A -> Bool] *)
Fixpoint balanced {A : Type} (t : Avl A) : Bool :=
  match t with
  | Tree.Avl.Leaf         => true
  | Tree.Avl.Node l _ r _ =>
      Bool.and
        (Bool.or
          (Nat0.Fast.equal_to (height l) (height r))
          (Bool.or (Nat0.Fast.equal_to (height l) (++ (height r))) (Nat0.Fast.equal_to (height r) (++ (height l)))))
        (Bool.and (balanced l) (balanced r))
  end.

(* The test that a tree is ordered by [compare], read on the tree without its
 * heights.
 *)
(* Tree.Avl.test.ordered *)
(* [forall {A : Type}, (A -> A -> Comparison) -> Avl A -> Bool] *)
Definition ordered := fun {A : Type} (compare : A -> A -> Comparison) (t : Avl A) .
  Tree.Bst.test.ordered compare (convert.into.tree t).

(* The three tests at once: a tree that passes is one that [insert] and
 * [remove] keep in shape.
 *)
(* Tree.Avl.test.valid *)
(* [forall {A : Type}, (A -> A -> Comparison) -> Avl A -> Bool] *)
Definition valid := fun {A : Type} (compare : A -> A -> Comparison) (t : Avl A) .
  Bool.and (test.measured t) (Bool.and (test.balanced t) (test.ordered compare t)).

(* [compare a b] picks one subtree at each node, so the search follows one path
 * from the root down. Its answer is the tree's membership only where the
 * tree is [Ordered].
 *)
(* Tree.Avl.test.member *)
(* [forall {A : Type}, (A -> A -> Comparison) -> A -> Avl A -> Bool] *)
Fixpoint member {A : Type} (compare : A -> A -> Comparison) (a : A) (t : Avl A) : Bool :=
  match t with
  | Tree.Avl.Leaf         => false
  | Tree.Avl.Node l b r _ =>
      match compare a b with
      | Comparison.Less    => member compare a l
      | Comparison.Equal   => true
      | Comparison.Greater => member compare a r
      end
  end.

End test. (* Tree.Avl.test *)

(* The same shape and the same stored heights, and [tester] passes the two
 * elements at each node. [tester] is bound outside the [fix], so the
 * recursion carries the two trees only.
 *)
(* Tree.Avl.equal_to *)
(* [forall {A : Type}, (A -> A -> Bool) -> Avl A -> Avl A -> Bool] *)
Definition equal_to := fun {A : Type} (tester : A -> A -> Bool) .
  fix go (t : Avl A) (u : Avl A) : Bool :=
    match t, u with
    | Leaf,             Leaf             => true
    | Node l1 a1 r1 h1, Node l2 a2 r2 h2 =>
        (go l1 l2 && (tester a1 a2 && (go r1 r2 && Nat0.Fast.equal_to h1 h2)))%bool
    | _,                _                => false
    end.

Module rotate. (* Tree.Avl.rotate *)

(* A node whose left subtree stands two above its right one, rebuilt one
 * level lower on the left. Where the left subtree's own right subtree is the
 * higher, its root comes up to the top: a double rotation. Otherwise the
 * left subtree's root does: a single one.
 *)
(* Tree.Avl.rotate.right *)
(* [forall {A : Type}, Avl A -> A -> Avl A -> Avl A] *)
Definition right := fun {A : Type} (l : Avl A) (a : A) (r : Avl A) .
  match l with
  | Tree.Avl.Leaf           => node l a r
  | Tree.Avl.Node ll b lr _ =>
      match Nat0.Fast.equal_to (height lr) (++ (height ll)) with
      | true  =>
          match lr with
          | Tree.Avl.Leaf             => node l a r
          | Tree.Avl.Node lrl c lrr _ => node (node ll b lrl) c (node lrr a r)
          end
      | false => node ll b (node lr a r)
      end
  end.

(* The mirror of [rotate.right], for a right subtree two above the left. *)
(* Tree.Avl.rotate.left *)
(* [forall {A : Type}, Avl A -> A -> Avl A -> Avl A] *)
Definition left := fun {A : Type} (l : Avl A) (a : A) (r : Avl A) .
  match r with
  | Tree.Avl.Leaf           => node l a r
  | Tree.Avl.Node rl b rr _ =>
      match Nat0.Fast.equal_to (height rl) (++ (height rr)) with
      | true  =>
          match rl with
          | Tree.Avl.Leaf             => node l a r
          | Tree.Avl.Node rll c rlr _ => node (node l a rll) c (node rlr b rr)
          end
      | false => node (node l a rl) b rr
      end
  end.

End rotate. (* Tree.Avl.rotate *)

(* A node over [l] and [r] whose heights may be two apart: the higher side is
 * rotated down, and otherwise the node is built as it stands.
 *)
(* Tree.Avl.balance *)
(* [forall {A : Type}, Avl A -> A -> Avl A -> Avl A] *)
Definition balance := fun {A : Type} (l : Avl A) (a : A) (r : Avl A) .
  match Nat0.Fast.equal_to (height l) (++ (++ (height r))) with
  | true  => rotate.right l a r
  | false =>
      match Nat0.Fast.equal_to (height r) (++ (++ (height l))) with
      | true  => rotate.left l a r
      | false => node l a r
      end
  end.

(* [insert] walks the path that the comparison picks, puts [a] at the leaf
 * it ends on, and rebalances each node on the way back up. An element the
 * tree already holds is not added again.
 *)
(* Tree.Avl.insert *)
(* [forall {A : Type}, (A -> A -> Comparison) -> A -> Avl A -> Avl A] *)
Fixpoint insert {A : Type} (compare : A -> A -> Comparison) (a : A) (t : Avl A) : Avl A :=
  match t with
  | Tree.Avl.Leaf         => node Tree.Avl.Leaf a Tree.Avl.Leaf
  | Tree.Avl.Node l b r h =>
      match compare a b with
      | Comparison.Less    => balance (insert compare a l) b r
      | Comparison.Equal   => Tree.Avl.Node l b r h
      | Comparison.Greater => balance l b (insert compare a r)
      end
  end.

Module pop. (* Tree.Avl.pop *)

(* The first element in order, the leftmost one, paired with the tree that
 * is left, each node on the way back up rebalanced; [None] on a leaf. On an
 * [Ordered] tree the first element is the smallest, by
 * [popping.minimum.minimality].
 *)
(* Tree.Avl.pop.minimum *)
(* [forall {A : Type}, Avl A -> Option (Product A (Avl A))] *)
Fixpoint minimum {A : Type} (t : Avl A) : Option (Product A (Avl A)) :=
  match t with
  | Tree.Avl.Leaf         => None
  | Tree.Avl.Node l a r _ =>
      match minimum l with
      | None                             => Some (Product.introduction a r)
      | Some (Product.introduction m l') => Some (Product.introduction m (balance l' a r))
      end
  end.

End pop. (* Tree.Avl.pop *)

(* One tree out of two, for an [l] that lies wholly below [r]: the smallest
 * element of [r] becomes the root, the one element that may stand between
 * the two.
 *)
(* Tree.Avl.join *)
(* [forall {A : Type}, Avl A -> Avl A -> Avl A] *)
Definition join := fun {A : Type} (l : Avl A) (r : Avl A) .
  match pop.minimum r with
  | None                             => l
  | Some (Product.introduction m r') => balance l m r'
  end.

(* [remove] walks the path that the comparison picks. Where it finds [a],
 * the node goes and its two subtrees are joined; each node on the way back
 * up is rebalanced.
 *)
(* Tree.Avl.remove *)
(* [forall {A : Type}, (A -> A -> Comparison) -> A -> Avl A -> Avl A] *)
Fixpoint remove {A : Type} (compare : A -> A -> Comparison) (a : A) (t : Avl A) : Avl A :=
  match t with
  | Tree.Avl.Leaf         => Tree.Avl.Leaf
  | Tree.Avl.Node l b r _ =>
      match compare a b with
      | Comparison.Less    => balance (remove compare a l) b r
      | Comparison.Equal   => join l r
      | Comparison.Greater => balance l b (remove compare a r)
      end
  end.

(* [map] applies [f] to every element and keeps the shape and the stored
 * heights.
 *)
(* Tree.Avl.map *)
(* [forall {A : Type} {B : Type}, (A -> B) -> Avl A -> Avl B] *)
Fixpoint map {A : Type} {B : Type} (f : A -> B) (t : Avl A) : Avl B :=
  match t with
  | Tree.Avl.Leaf         => Tree.Avl.Leaf
  | Tree.Avl.Node l a r h => Tree.Avl.Node (map f l) (f a) (map f r) h
  end.

(* The first element in order, the leftmost one; [None] on a leaf. *)
(* Tree.Avl.minimum *)
(* [forall {A : Type}, Avl A -> Option A] *)
Fixpoint minimum {A : Type} (t : Avl A) : Option A :=
  match t with
  | Tree.Avl.Leaf         => None
  | Tree.Avl.Node l a _ _ =>
      match minimum l with
      | None   => Some a
      | Some m => Some m
      end
  end.

(* The last element in order, the rightmost one; [None] on a leaf. *)
(* Tree.Avl.maximum *)
(* [forall {A : Type}, Avl A -> Option A] *)
Fixpoint maximum {A : Type} (t : Avl A) : Option A :=
  match t with
  | Tree.Avl.Leaf         => None
  | Tree.Avl.Node _ a r _ =>
      match maximum r with
      | None   => Some a
      | Some m => Some m
      end
  end.

(* The element whose key is the greatest at or below [k], found on the one
 * path that [compare k] picks; [None] where every key is above [k].
 *)
(* Tree.Avl.floor *)
(* [forall {A : Type} {K : Type}, (K -> K -> Comparison) -> (A -> K) -> K -> Avl A -> Option A] *)
Fixpoint floor {A : Type} {K : Type} (compare : K -> K -> Comparison) (key : A -> K) (k : K)
  (t : Avl A) : Option A :=
  match t with
  | Tree.Avl.Leaf         => None
  | Tree.Avl.Node l b r _ =>
      match compare k (key b) with
      | Comparison.Less    => floor compare key k l
      | Comparison.Equal   => Some b
      | Comparison.Greater =>
          match floor compare key k r with
          | None   => Some b
          | Some c => Some c
          end
      end
  end.

(* The element whose key is the least at or above [k], found on the one
 * path that [compare k] picks; [None] where every key is below [k].
 *)
(* Tree.Avl.ceiling *)
(* [forall {A : Type} {K : Type}, (K -> K -> Comparison) -> (A -> K) -> K -> Avl A -> Option A] *)
Fixpoint ceiling {A : Type} {K : Type} (compare : K -> K -> Comparison) (key : A -> K) (k : K)
  (t : Avl A) : Option A :=
  match t with
  | Tree.Avl.Leaf         => None
  | Tree.Avl.Node l b r _ =>
      match compare k (key b) with
      | Comparison.Less    =>
          match ceiling compare key k l with
          | None   => Some b
          | Some c => Some c
          end
      | Comparison.Equal   => Some b
      | Comparison.Greater => ceiling compare key k r
      end
  end.

Module link. (* Tree.Avl.link *)

(* [l], then [a], then [r], for an [l] more than one level above [r]: the
 * walk goes down the right side of [l] to a subtree no more than one level
 * above [r], puts the node over it there, and rebalances each node on the
 * way back up.
 *)
(* Tree.Avl.link.right *)
(* [forall {A : Type}, Avl A -> A -> Avl A -> Avl A] *)
Fixpoint right {A : Type} (l : Avl A) (a : A) (r : Avl A) : Avl A :=
  match Nat0.Fast.compare (++ (height r)) (height l) with
  | Comparison.Less    =>
      match l with
      | Tree.Avl.Leaf           => node l a r
      | Tree.Avl.Node ll b lr _ => Tree.Avl.balance ll b (right lr a r)
      end
  | Comparison.Equal   => node l a r
  | Comparison.Greater => node l a r
  end.

(* The mirror of [link.right], for an [r] more than one level above [l]. *)
(* Tree.Avl.link.left *)
(* [forall {A : Type}, Avl A -> A -> Avl A -> Avl A] *)
Fixpoint left {A : Type} (l : Avl A) (a : A) (r : Avl A) : Avl A :=
  match Nat0.Fast.compare (++ (height l)) (height r) with
  | Comparison.Less    =>
      match r with
      | Tree.Avl.Leaf           => node l a r
      | Tree.Avl.Node rl b rr _ => Tree.Avl.balance (left l a rl) b rr
      end
  | Comparison.Equal   => node l a r
  | Comparison.Greater => node l a r
  end.

End link. (* Tree.Avl.link *)

(* One tree of the elements of [l], then [a], then those of [r], whatever
 * the heights of [l] and [r]: the walk goes down the higher of the two
 * only, so it takes as many steps as the heights differ.
 *)
(* Tree.Avl.link *)
(* [forall {A : Type}, Avl A -> A -> Avl A -> Avl A] *)
Definition link := fun {A : Type} (l : Avl A) (a : A) (r : Avl A) .
  match Nat0.Fast.compare (height l) (height r) with
  | Comparison.Less    => link.left l a r
  | Comparison.Equal   => link.right l a r
  | Comparison.Greater => link.right l a r
  end.

(* The elements whose key is below [k], the element whose key is [k] if
 * there is one, and the elements whose key is above [k]. The walk follows
 * the one path that [compare k] picks and joins the pieces with [link] on
 * the way back up.
 *)
(* Tree.Avl.split *)
(* [forall {A : Type} {K : Type},
 *   (K -> K -> Comparison) -> (A -> K) -> K -> Avl A
 *   -> Product (Avl A) (Product (Option A) (Avl A))]
 *)
Fixpoint split {A : Type} {K : Type} (compare : K -> K -> Comparison) (key : A -> K) (k : K)
  (t : Avl A) : Product (Avl A) (Product (Option A) (Avl A)) :=
  match t with
  | Tree.Avl.Leaf         =>
      Product.introduction Tree.Avl.Leaf (Product.introduction None Tree.Avl.Leaf)
  | Tree.Avl.Node l b r _ =>
      match compare k (key b) with
      | Comparison.Less    =>
          match split compare key k l with
          | Product.introduction below (Product.introduction middle above) =>
              Product.introduction below (Product.introduction middle (link above b r))
          end
      | Comparison.Equal   => Product.introduction l (Product.introduction (Some b) r)
      | Comparison.Greater =>
          match split compare key k r with
          | Product.introduction below (Product.introduction middle above) =>
              Product.introduction (link l b below) (Product.introduction middle above)
          end
      end
  end.

(* A tree walks as the list of its elements in order, its heights left out. *)
Instance Tree_Avl_iterable
  : forall {A : Type}, Iterable (Avl A) A :=
  fun (A : Type) .
    ({| Iterable.State := List A
      ; Iterable.seed := fun (t : Avl A) . Tree.Binary.convert.into.list (convert.into.tree t)
      ; Iterable.iterator :=
          {| Iterator.next := fun (l : List A) . List.pop l ; Iterator.wf := List.wf |} |}).

Module Law. (* Tree.Avl.Law *)

Module construction. (* Tree.Avl.Law.construction *)

(* Tree.Avl.Law.construction.measurement *)
Theorem measurement
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Measured l -> Measured r -> Measured (node l a r).
Proof.
  intros A l a r ml mr.
  simpl node in |- *.
  simpl in |- *.
  ipso (conjoin (refl _), (conjoin &ml, &mr)).
Qed.

End construction. (* Tree.Avl.Law.construction *)

Module measurement. (* Tree.Avl.Law.measurement *)

(* Tree.Avl.Law.measurement.specification *)
Theorem specification
  : forall {A : Type} (t : Avl A), Measured t -> height t = Tree.Binary.height (convert.into.tree t).
Proof.
  intros A t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) h end per Tree.Avl.induction.
  - intro m.
    quod idem est.
  - intro m.
    let proof m0 := simpl &m.
    match &m0 with | e m' end.
    match &m' with | ml mr end.
    modus ponens &IHl, &ml |- el.
    modus ponens &IHr, &mr |- er.
    simpl in |- *.
    leibniz &e, &el, &er in |- *.
    quod idem est.
Qed.

(* Tree.Avl.Law.measurement.reflection *)
Theorem reflection
  : forall {A : Type} (t : Avl A), Assert (test.measured t) <-> Measured t.
Proof.
  intros A t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) h end per Tree.Avl.induction.
  - simpl in |- *.
    ipso (Biconditional.Law.reflexivity _).
  - simpl in |- *.
    let proof q
      := Biconditional.Law.transitivity
          (Assert.Law.specification (Nat0.Fast.equal_to &h (++ (Nat0.Fast.max (height &l) (height &r)))))
          (Ordered.Law.comparison.equality.reflection
            &h (++ (Nat0.Fast.max (height &l) (height &r)))).
    divide et impera.
    + intro w.
      modus aequans (Assert.Law.conjunction _ _), &w |- w1.
      match &w1 with | he w2 end.
      modus aequans (Assert.Law.conjunction _ _), &w2 |- w3.
      match &w3 with | ml mr end.
      let proof facto
        := conjoin (modus aequans &q, &he),
            (conjoin (modus aequans &IHl, &ml), (modus aequans &IHr, &mr)).
      ipso facto.
    + intro w.
      match &w with | e w2 end.
      match &w2 with | ml mr end.
      modus aequans &q, &e |- he.
      modus aequans &IHl, &ml |- il.
      modus aequans &IHr, &mr |- ir.
      modus aequans (Assert.Law.conjunction _ _), (conjoin &il, &ir) |- w3.
      ipso (modus aequans (Assert.Law.conjunction _ _), (conjoin &he, &w3)).
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Tree.Avl.Law.measurement.reflection) :: known ().

End measurement. (* Tree.Avl.Law.measurement *)

(* The laws of the rule [Balanced], under a noun of their own: [balance]
 * and [balancing] are the operation and its laws.
 *)
Module equilibrium. (* Tree.Avl.Law.equilibrium *)

(* Tree.Avl.Law.equilibrium.reflection *)
Theorem reflection
  : forall {A : Type} (t : Avl A), Assert (test.balanced t) <-> Balanced t.
Proof.
  intros A t.
  lemma equation
    : forall (m : Nat0.Fast) (n : Nat0.Fast), Assert (Nat0.Fast.equal_to m n) <-> m = n.
  {
    intros m n.
    let proof facto
      := Biconditional.Law.transitivity
          (Assert.Law.specification (Nat0.Fast.equal_to &m &n))
          (Ordered.Law.comparison.equality.reflection &m &n).
    ipso facto.
  }
  match &t with | Leaf | Node (l by IHl) a (r by IHr) h end per Tree.Avl.induction.
  - simpl in |- *.
    ipso (Biconditional.Law.reflexivity _).
  - simpl in |- *.
    lemma rel
      : Assert
          (Bool.or
            (Nat0.Fast.equal_to (height &l) (height &r))
            (Bool.or
              (Nat0.Fast.equal_to (height &l) (++ (height &r)))
              (Nat0.Fast.equal_to (height &r) (++ (height &l)))))
        <-> height &l = height &r
          \/ height &l = ++ (height &r)
          \/ height &r = ++ (height &l).
    {
      let proof d1
        := Assert.Law.disjunction
            (Nat0.Fast.equal_to (height &l) (height &r))
            (Bool.or
              (Nat0.Fast.equal_to (height &l) (++ (height &r)))
              (Nat0.Fast.equal_to (height &r) (++ (height &l)))).
      let proof d2
        := Assert.Law.disjunction
            (Nat0.Fast.equal_to (height &l) (++ (height &r)))
            (Nat0.Fast.equal_to (height &r) (++ (height &l))).
      divide et impera.
      - intro w.
        modus aequans &d1, &w |- w1.
        match &w1 with | e | w2 end.
        + ipso (disjoin (modus aequans (&equation _ _), &e), _).
        + modus aequans &d2, &w2 |- w3.
          match &w3 with | e | e end.
          * ipso (disjoin _, (disjoin (modus aequans (&equation _ _), &e), _)).
          * ipso (disjoin _, (disjoin _, (modus aequans (&equation _ _), &e))).
      - intro w.
        match &w with | e | w2 end.
        + modus aequans (&equation (height &l) (height &r)), &e |- t.
          modus aequans &d1, (disjoin &t, _) |- done.
          ipso &done.
        + match &w2 with | e | e end.
          * modus aequans (&equation (height &l) (++ (height &r))), &e |- t.
            modus aequans &d2, (disjoin &t, _) |- t'.
            modus aequans &d1, (disjoin _, &t') |- done.
            ipso &done.
          * modus aequans (&equation (height &r) (++ (height &l))), &e |- t.
            modus aequans &d2, (disjoin _, &t) |- t'.
            modus aequans &d1, (disjoin _, &t') |- done.
            ipso &done.
    }
    divide et impera.
    + intro w.
      modus aequans (Assert.Law.conjunction _ _), &w |- w1.
      match &w1 with | hr w2 end.
      modus aequans (Assert.Law.conjunction _ _), &w2 |- w3.
      match &w3 with | bl br end.
      let proof facto
        := conjoin (modus aequans &rel, &hr),
            (conjoin (modus aequans &IHl, &bl), (modus aequans &IHr, &br)).
      ipso facto.
    + intro w.
      match &w with | e w2 end.
      match &w2 with | bl br end.
      modus aequans &rel, &e |- hr.
      modus aequans &IHl, &bl |- il.
      modus aequans &IHr, &br |- ir.
      modus aequans (Assert.Law.conjunction _ _), (conjoin &il, &ir) |- w3.
      ipso (modus aequans (Assert.Law.conjunction _ _), (conjoin &hr, &w3)).
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Tree.Avl.Law.equilibrium.reflection) :: known ().

End equilibrium. (* Tree.Avl.Law.equilibrium *)

Module order. (* Tree.Avl.Law.order *)

(* Tree.Avl.Law.order.reflection *)
Theorem reflection
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
      Ordered.T compare lt ->
      forall (t : Avl A), Assert (test.ordered compare t) <-> Ordered lt t.
Proof.
  intros A compare lt C t.
  ipso (Tree.Bst.Law.order.reflection &C (convert.into.tree &t)).
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Tree.Avl.Law.order.reflection) :: known ().

End order. (* Tree.Avl.Law.order *)

Module validity. (* Tree.Avl.Law.validity *)

(* Tree.Avl.Law.validity.reflection *)
Theorem reflection
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
      Ordered.T compare lt ->
      forall (t : Avl A),
        Assert (test.valid compare t) <-> Measured t /\ Balanced t /\ Ordered lt t.
Proof.
  intros A compare lt C t.
  let proof qm := measurement.reflection &t.
  let proof qb := equilibrium.reflection &t.
  let proof qo := order.reflection &C &t.
  simpl test.valid in |- *.
  divide et impera.
  - intro w.
    modus aequans (Assert.Law.conjunction _ _), &w |- w1.
    match &w1 with | m w2 end.
    modus aequans (Assert.Law.conjunction _ _), &w2 |- w3.
    match &w3 with | b o end.
    let proof facto
      := conjoin (modus aequans &qm, &m),
          (conjoin (modus aequans &qb, &b), (modus aequans &qo, &o)).
    ipso facto.
  - intro w.
    match &w with | m w2 end.
    match &w2 with | b o end.
    modus aequans &qm, &m |- am.
    modus aequans &qb, &b |- ab.
    modus aequans &qo, &o |- ao.
    modus aequans (Assert.Law.conjunction _ _), (conjoin &ab, &ao) |- w3.
    ipso (modus aequans (Assert.Law.conjunction _ _), (conjoin &am, &w3)).
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Tree.Avl.Law.validity.reflection) :: known ().

End validity. (* Tree.Avl.Law.validity *)

Module search. (* Tree.Avl.Law.search *)

(* Tree.Avl.Law.search.specification *)
Theorem specification
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
      Ordered.T compare lt ->
      forall (a : A) (t : Avl A),
        Ordered lt t -> (test.member compare a t = true <-> Tree.Binary.Contains a (convert.into.tree t)).
Proof.
  intros A compare lt C a t.
  lemma same : test.member &compare &a &t = Tree.Bst.test.member &compare &a (convert.into.tree &t).
  {
    match &t with | Leaf | Node (l by IHl) b (r by IHr) h end per Tree.Avl.induction;
      try? [quod idem est].
    simpl in |- *.
    match (&compare &a &b) with | | | end |- c.
    - ipso &IHl.
    - quod idem est.
    - ipso &IHr.
  }
  intro o.
  leibniz &same in |- *.
  ipso (Tree.Bst.Law.search.specification &C &a (convert.into.tree &t) &o).
Qed.

End search. (* Tree.Avl.Law.search *)

(* Laws of [Nat0] stated for [Nat0.Fast], which the proofs below share. *)
(* Tree.Avl.Law.incrementation_injectivity *)
Local Lemma incrementation_injectivity
  : forall (m : Nat0.Fast) (n : Nat0.Fast), ++ m = ++ n -> m = n.
Proof.
  intros m n e.
  mutatis mutandis in &e |- *.
  ipso (Nat0.Law.incrementation.injectivity &e).
Qed.

(* Tree.Avl.Law.incrementation_order_extensivity *)
Local Lemma incrementation_order_extensivity : forall (n : Nat0.Fast), n < ++ n.
Proof.
  intros n.
  mutatis mutandis in |- *.
  ipso (Nat0.Law.incrementation.order.extensivity _).
Qed.

(* Tree.Avl.Law.incrementation_order_positivity *)
Local Lemma incrementation_order_positivity : forall (n : Nat0.Fast), 0 < ++ n.
Proof.
  intros n.
  mutatis mutandis in |- *.
  ipso (Nat0.Law.incrementation.order.positivity _).
Qed.

(* Tree.Avl.Law.order_strict_distinction *)
Local Lemma order_strict_distinction : forall (m : Nat0.Fast) (n : Nat0.Fast), m < n -> ~ (m = n).
Proof.
  intros m n lt.
  mutatis mutandis in &lt |- *.
  ipso (Nat0.Law.order.strict.distinction &lt).
Qed.

(* Tree.Avl.Law.incrementation_order_twice *)
Local Lemma incrementation_order_twice : forall (n : Nat0.Fast), n < ++ (++ n).
Proof.
  intros n.
  let proof facto
    := Ordered.transitivity &n (++ &n) (++ (++ &n))
        (incrementation_order_extensivity &n) (incrementation_order_extensivity (++ &n)).
  ipso facto.
Qed.

(* Tree.Avl.Law.incrementation_order_thrice *)
Local Lemma incrementation_order_thrice : forall (n : Nat0.Fast), n < ++ (++ (++ n)).
Proof.
  intros n.
  let proof facto
    := Ordered.transitivity &n (++ &n) (++ (++ (++ &n)))
        (incrementation_order_extensivity &n) (incrementation_order_twice (++ &n)).
  ipso facto.
Qed.

(* Tree.Avl.Law.maximum_incrementation_left *)
Local Lemma maximum_incrementation_left
  : forall (n : Nat0.Fast), Nat0.Fast.max (++ n) n = ++ n.
Proof.
  intros n.
  lemma r : Closure.Reflexive Nat0.Fast.LessThan &n (++ &n).
  {
    simpl Closure.Reflexive in |- *.
    ipso (disjoin _, (incrementation_order_extensivity &n)).
  }
  ipso (modus aequans (Ordered.Law.maximum.specification (++ &n) &n), &r).
Qed.

(* Tree.Avl.Law.maximum_incrementation_right *)
Local Lemma maximum_incrementation_right
  : forall (n : Nat0.Fast), Nat0.Fast.max n (++ n) = ++ n.
Proof.
  intros n.
  leibniz (Ordered.Law.maximum.commutativity &n (++ &n)) in |- *.
  ipso (maximum_incrementation_left &n).
Qed.

Module rotation. (* Tree.Avl.Law.rotation *)

Module right. (* Tree.Avl.Law.rotation.right *)

(* A rotation keeps the elements in their order from left to right, so the
 * two lists [Tree.Binary.convert.into.list] reads are the same;
 * [membership] and [size] both go through them.
 *)
(* Tree.Avl.Law.rotation.right.sequence *)
Lemma sequence
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Tree.Binary.convert.into.list (convert.into.tree (rotate.right l a r))
      = Tree.Binary.convert.into.list (convert.into.tree (node l a r)).
Proof.
  intros A l a r.
  simpl rotate.right in |- *.
  match &l with | Leaf | Node ll c lr hl end; try? [quod idem est].
  match (Nat0.Fast.equal_to (height &lr) (++ (height &ll))) with | | end |- t.
  - match &lr with | Leaf | Node lrl d lrr hlr end; try? [quod idem est].
    simpl node in |- *.
    simpl in |- *.
    leibniz
      (List.Law.concatenation.associativity
        (Tree.Binary.convert.into.list (convert.into.tree &ll))
        (List.Cons &c (Tree.Binary.convert.into.list (convert.into.tree &lrl)))
        (List.Cons &d
          (List.concat
            (Tree.Binary.convert.into.list (convert.into.tree &lrr))
            (List.Cons &a (Tree.Binary.convert.into.list (convert.into.tree &r))))))
      in |- *.
    leibniz
      (List.Law.concatenation.associativity
        (Tree.Binary.convert.into.list (convert.into.tree &ll))
        (List.Cons &c
          (List.concat
            (Tree.Binary.convert.into.list (convert.into.tree &lrl))
            (List.Cons &d (Tree.Binary.convert.into.list (convert.into.tree &lrr)))))
        (List.Cons &a (Tree.Binary.convert.into.list (convert.into.tree &r))))
      in |- *.
    simpl in |- *.
    leibniz
      (List.Law.concatenation.associativity
        (Tree.Binary.convert.into.list (convert.into.tree &lrl))
        (List.Cons &d (Tree.Binary.convert.into.list (convert.into.tree &lrr)))
        (List.Cons &a (Tree.Binary.convert.into.list (convert.into.tree &r))))
      in |- *.
    quod idem est.
  - simpl node in |- *.
    simpl in |- *.
    leibniz
      (List.Law.concatenation.associativity
        (Tree.Binary.convert.into.list (convert.into.tree &ll))
        (List.Cons &c (Tree.Binary.convert.into.list (convert.into.tree &lr)))
        (List.Cons &a (Tree.Binary.convert.into.list (convert.into.tree &r))))
      in |- *.
    quod idem est.
Qed.

(* Tree.Avl.Law.rotation.right.membership *)
Theorem membership
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A) (b : A),
      Tree.Binary.Contains b (convert.into.tree (rotate.right l a r))
      <-> Tree.Binary.Contains b (convert.into.tree (node l a r)).
Proof.
  intros A l a r b.
  let proof here := Tree.Binary.Law.conversion.membership &b (convert.into.tree (rotate.right &l &a &r)).
  let proof there := Tree.Binary.Law.conversion.membership &b (convert.into.tree (node &l &a &r)).
  leibniz (rotation.right.sequence &l &a &r) in &here.
  ipso (Biconditional.Law.transitivity &here (Biconditional.Law.symmetry &there)).
Qed.

(* Tree.Avl.Law.rotation.right.size *)
Theorem size
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Tree.Binary.size (convert.into.tree (rotate.right l a r)) = Tree.Binary.size (convert.into.tree (node l a r)).
Proof.
  intros A l a r.
  leibniz
    <- (Tree.Binary.Law.conversion.size (convert.into.tree (rotate.right &l &a &r))),
    <- (Tree.Binary.Law.conversion.size (convert.into.tree (node &l &a &r)))
    in |- *.
  leibniz (rotation.right.sequence &l &a &r) in |- *.
  quod idem est.
Qed.

(* A subtree that moves to a new parent is below or above it by
 * transitivity, through the element it was compared with before.
 *)
(* Tree.Avl.Law.rotation.right.order *)
Theorem order
  : forall {A : Type} {lt : A -> A -> Prop},
      (forall (x : A) (y : A) (z : A), lt x y -> lt y z -> lt x z) ->
      forall (l : Avl A) (a : A) (r : Avl A),
        Ordered lt (node l a r) -> Ordered lt (rotate.right l a r).
Proof.
  intros A lt tr l a r o.
  simpl Ordered, node in &o.
  simpl Ordered, rotate.right in |- *.
  let proof o0 := simpl &o.
  match &o0 with | below o1 end.
  match &o1 with | above o2 end.
  match &o2 with | ordl ordr end.
  match &l with | Leaf | Node ll c lr hl end.
  - ipso &o.
  - simpl in &below.
    match &below with | bll b1 end.
    match &b1 with | ca blr end.
    simpl in &ordl.
    match &ordl with | cll c1 end.
    match &c1 with | clr c2 end.
    match &c2 with | oll olr end.
    match (Nat0.Fast.equal_to (height &lr) (++ (height &ll))) with | | end |- t.
    + match &lr with | Leaf | Node lrl d lrr hlr end.
      * ipso &o.
      * simpl in &blr.
        match &blr with | blrl b2 end.
        match &b2 with | da blrr end.
        simpl in &clr.
        match &clr with | clrl c3 end.
        match &c3 with | cd clrr end.
        simpl in &olr.
        match &olr with | dlrl d1 end.
        match &d1 with | dlrr d2 end.
        match &d2 with | olrl olrr end.
        let proof dll
          := Tree.Binary.Law.quantification.all.monotonicity
              (fun (x : &A) (h : &lt x &c) . &tr x &c &d h &cd) &cll.
        let proof dr
          := Tree.Binary.Law.quantification.all.monotonicity
              (fun (x : &A) (h : &lt &a x) . &tr &d &a x &da h) &above.
        simpl node in |- *.
        simpl in |- *.
        let proof facto
          := conjoin (conjoin &dll, (conjoin &cd, &dlrl)),
              (conjoin (conjoin &dlrr, (conjoin &da, &dr)),
                (conjoin (conjoin &cll, (conjoin &clrl, (conjoin &oll, &olrl))),
                  (conjoin &blrr, (conjoin &above, (conjoin &olrr, &ordr))))).
        ipso facto.
    + let proof cr
        := Tree.Binary.Law.quantification.all.monotonicity
            (fun (x : &A) (h : &lt &a x) . &tr &c &a x &ca h) &above.
      simpl node in |- *.
      simpl in |- *.
      let proof facto
        := conjoin &cll,
            (conjoin (conjoin &clr, (conjoin &ca, &cr)),
              (conjoin &oll, (conjoin &blr, (conjoin &above, (conjoin &olr, &ordr))))).
      ipso facto.
Qed.

(* Tree.Avl.Law.rotation.right.measurement *)
Theorem measurement
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Measured l -> Measured r -> Measured (rotate.right l a r).
Proof.
  intros A l a r ml mr.
  simpl rotate.right in |- *.
  match &l with | Leaf | Node ll b lr hl end.
  - ipso (construction.measurement _ _ _ &ml &mr).
  - let proof ml0 := simpl &ml.
    match &ml0 with | _ ml' end.
    match &ml' with | mll mlr end.
    match (Nat0.Fast.equal_to (height &lr) (++ (height &ll))) with | | end |- t.
    + match &lr with | Leaf | Node lrl c lrr hlr end.
      * ipso (construction.measurement _ _ _ &ml &mr).
      * let proof mlr0 := simpl &mlr.
        match &mlr0 with | _ mlr' end.
        match &mlr' with | mlrl mlrr end.
        ipso
          (construction.measurement _ _ _
            (construction.measurement _ _ _ &mll &mlrl)
            (construction.measurement _ _ _ &mlrr &mr)).
    + ipso (construction.measurement _ _ _ &mll (construction.measurement _ _ _ &mlr &mr)).
Qed.

(* Each case of [Balanced l] fixes the heights of [l]'s subtrees in terms of
 * [height r]; every height of the result is then rewritten into one number,
 * and each balance condition closes as an equation of that number.
 *)
(* Tree.Avl.Law.rotation.right.balance *)
Theorem balance
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Measured l -> Balanced l -> Balanced r ->
      height l = ++ (++ (height r)) -> Balanced (rotate.right l a r).
Proof.
  intros A l a r ml bl br h.
  match &l with | Leaf | Node ll b lr hl end.
  - ex (order_strict_distinction _ _ (incrementation_order_positivity _) &h) quodlibet.
  - let proof ml0 := simpl &ml.
    match &ml0 with | hm ml' end.
    match &ml' with | mll mlr end.
    let proof bl0 := simpl &bl.
    match &bl0 with | rel bl' end.
    match &bl' with | bll blr end.
    simpl in &h.
    leibniz &hm in &h.
    let proof mx := incrementation_injectivity _ _ &h.
    simpl rotate.right in |- *.
    match &rel with | e | rel' end.
    (* The subtrees of [l] are equally high: a single rotation. *)
    + leibniz <- &e in &mx.
      leibniz (Ordered.Law.maximum.idempotence (height &ll)) in &mx.
      match (Nat0.Fast.equal_to (height &lr) (++ (height &ll))) with | | end |- t.
      * modus aequans
          (Ordered.Law.comparison.equality.reflection (height &lr) (++ (height &ll))), &t
          |- e'.
        leibniz <- &e in &e'.
        ex (order_strict_distinction _ _ (incrementation_order_extensivity _) &e') quodlibet.
      * simpl node in |- *.
        simpl in |- *.
        leibniz <- &e in |- *.
        leibniz &mx in |- *.
        leibniz (maximum_incrementation_left (height &r)) in |- *.
        ipso
          (conjoin (disjoin _, (disjoin _, (refl _))),
            (conjoin &bll,
              (conjoin (disjoin _, (disjoin (refl _), _)), (conjoin &blr, &br)))).
    + match &rel' with | e | e end.
      (* The left subtree of [l] is the higher: a single rotation. *)
      * leibniz &e in &mx.
        leibniz
          (maximum_incrementation_left (height &lr))
          in &mx.
        let proof mx2 := incrementation_injectivity _ _ &mx.
        match (Nat0.Fast.equal_to (height &lr) (++ (height &ll))) with | | end |- t.
        --
          modus aequans
          (Ordered.Law.comparison.equality.reflection (height &lr) (++ (height &ll))), &t
          |- e'.
          leibniz &e in &e'.
          ex (order_strict_distinction _ _ (incrementation_order_twice _) &e') quodlibet.
        --
          simpl node in |- *.
          simpl in |- *.
          leibniz &e in |- *.
          leibniz &mx2 in |- *.
          leibniz (Ordered.Law.maximum.idempotence (height &r)) in |- *.
          ipso
            (conjoin (disjoin (refl _), _),
              (conjoin &bll,
                (conjoin (disjoin (refl _), _), (conjoin &blr, &br)))).
      (* The right subtree of [l] is the higher: a double rotation. *)
      * leibniz &e in &mx.
        leibniz (Ordered.Law.maximum.commutativity (height &ll) (++ (height &ll))) in &mx.
        leibniz
          (maximum_incrementation_left (height &ll))
          in &mx.
        let proof mx2 := incrementation_injectivity _ _ &mx.
        match (Nat0.Fast.equal_to (height &lr) (++ (height &ll))) with | | end |- t.
        --
          match &lr with | Leaf | Node lrl c lrr hlr end.
          ++ ex (order_strict_distinction _ _ (incrementation_order_positivity _) &e) quodlibet.
          ++
            let proof mlr0 := simpl &mlr.
            match &mlr0 with | hm2 mlr' end.
            match &mlr' with | mlrl mlrr end.
            let proof blr0 := simpl &blr.
            match &blr0 with | rel2 blr' end.
            match &blr' with | blrl blrr end.
            simpl in &e.
            leibniz &hm2 in &e.
            let proof mx3 := incrementation_injectivity _ _ &e.
            simpl node in |- *.
            simpl in |- *.
            match &rel2 with | e3 | rel3 end.
            **
              leibniz <- &e3 in &mx3.
              leibniz (Ordered.Law.maximum.idempotence (height &lrl)) in &mx3.
              leibniz <- &e3 in |- *.
              leibniz &mx3 in |- *.
              leibniz &mx2 in |- *.
              leibniz (Ordered.Law.maximum.idempotence (height &r)) in |- *.
              ipso
                (conjoin (disjoin (refl _), _),
                  (conjoin
                    (conjoin (disjoin (refl _), _), (conjoin &bll, &blrl)),
                    (conjoin (disjoin (refl _), _), (conjoin &blrr, &br)))).
            **
              match &rel3 with | e3 | e3 end.
              --- leibniz &e3 in &mx3.
                  leibniz
                    (maximum_incrementation_left (height &lrr))
                    in &mx3.
                  trans (symm &mx2), (symm &mx3) |- hr.
                  leibniz &e3 in |- *.
                  leibniz (symm &mx3) in |- *.
                  leibniz &hr in |- *.
                  leibniz (Ordered.Law.maximum.idempotence (++ (height &lrr))) in |- *.
                  leibniz
                    (Ordered.Law.maximum.commutativity (height &lrr) (++ (height &lrr)))
                    in |- *.
                  leibniz (maximum_incrementation_left (height &lrr)) in |- *.
                  ipso
                    (conjoin (disjoin (refl _), _),
                      (conjoin
                        (conjoin (disjoin (refl _), _), (conjoin &bll, &blrl)),
                        (conjoin (disjoin _, (disjoin _, (refl _))),
                          (conjoin &blrr, &br)))).
              --- leibniz &e3 in &mx3.
                  leibniz
                    (Ordered.Law.maximum.commutativity (height &lrl) (++ (height &lrl)))
                    in &mx3.
                  leibniz
                    (maximum_incrementation_left (height &lrl))
                    in &mx3.
                  trans (symm &mx2), (symm &mx3) |- hr.
                  leibniz &e3 in |- *.
                  leibniz (symm &mx3) in |- *.
                  leibniz &hr in |- *.
                  leibniz (maximum_incrementation_left (height &lrl)) in |- *.
                  leibniz (Ordered.Law.maximum.idempotence (++ (height &lrl))) in |- *.
                  ipso
                    (conjoin (disjoin (refl _), _),
                      (conjoin
                        (conjoin (disjoin _, (disjoin (refl _), _)),
                          (conjoin &bll, &blrl)),
                        (conjoin (disjoin (refl _), _), (conjoin &blrr, &br)))).
        --
          modus aequans
          (Ordered.Law.comparison.equality.reflection (height &lr) (++ (height &ll))), &e
          |- t'.
          leibniz &t' in &t.
          ex &t quodlibet.
Qed.

(* The result is as high as [l], or one higher when the two subtrees of [l]
 * were equally high.
 *)
(* Tree.Avl.Law.rotation.right.growth *)
Theorem growth
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Measured l -> Balanced l -> height l = ++ (++ (height r)) ->
      height (rotate.right l a r) = height l \/ height (rotate.right l a r) = ++ (height l).
Proof.
  intros A l a r ml bl h.
  match &l with | Leaf | Node ll b lr hl end.
  - ex (order_strict_distinction _ _ (incrementation_order_positivity _) &h) quodlibet.
  - let proof ml0 := simpl &ml.
    match &ml0 with | hm ml' end.
    match &ml' with | mll mlr end.
    let proof bl0 := simpl &bl.
    match &bl0 with | rel bl' end.
    match &bl' with | bll blr end.
    simpl in &h.
    leibniz &hm in &h.
    let proof mx := incrementation_injectivity _ _ &h.
    simpl rotate.right in |- *.
    match &rel with | e | rel' end.
    + leibniz <- &e in &mx.
      leibniz (Ordered.Law.maximum.idempotence (height &ll)) in &mx.
      match (Nat0.Fast.equal_to (height &lr) (++ (height &ll))) with | | end |- t.
      * modus aequans
          (Ordered.Law.comparison.equality.reflection (height &lr) (++ (height &ll))), &t
          |- e'.
        leibniz <- &e in &e'.
        ex (order_strict_distinction _ _ (incrementation_order_extensivity _) &e') quodlibet.
      * simpl node in |- *.
        leibniz &hm in |- *.
        simpl in |- *.
        leibniz <- &e in |- *.
        leibniz &mx in |- *.
        leibniz (maximum_incrementation_left (height &r)) in |- *.
        leibniz (Ordered.Law.maximum.idempotence (++ (height &r))) in |- *.
        leibniz (Ordered.Law.maximum.commutativity (++ (height &r)) (++ (++ (height &r)))) in |- *.
        leibniz (maximum_incrementation_left (++ (height &r))) in |- *.
        ipso (disjoin _, (refl _)).
    + match &rel' with | e | e end.
      * leibniz &e in &mx.
        leibniz
          (maximum_incrementation_left (height &lr))
          in &mx.
        let proof mx2 := incrementation_injectivity _ _ &mx.
        match (Nat0.Fast.equal_to (height &lr) (++ (height &ll))) with | | end |- t.
        --
          modus aequans
          (Ordered.Law.comparison.equality.reflection (height &lr) (++ (height &ll))), &t
          |- e'.
          leibniz &e in &e'.
          ex (order_strict_distinction _ _ (incrementation_order_twice _) &e') quodlibet.
        --
          simpl node in |- *.
          leibniz &hm in |- *.
          simpl in |- *.
          leibniz &e in |- *.
          leibniz &mx2 in |- *.
          leibniz (Ordered.Law.maximum.idempotence (height &r)) in |- *.
          leibniz (Ordered.Law.maximum.idempotence (++ (height &r))) in |- *.
          leibniz (maximum_incrementation_left (height &r)) in |- *.
          ipso (disjoin (refl _), _).
      * leibniz &e in &mx.
        leibniz (Ordered.Law.maximum.commutativity (height &ll) (++ (height &ll))) in &mx.
        leibniz
          (maximum_incrementation_left (height &ll))
          in &mx.
        let proof mx2 := incrementation_injectivity _ _ &mx.
        match (Nat0.Fast.equal_to (height &lr) (++ (height &ll))) with | | end |- t.
        --
          match &lr with | Leaf | Node lrl c lrr hlr end.
          ++ ex (order_strict_distinction _ _ (incrementation_order_positivity _) &e) quodlibet.
          ++
            let proof mlr0 := simpl &mlr.
            match &mlr0 with | hm2 mlr' end.
            let proof blr0 := simpl &blr.
            match &blr0 with | rel2 blr' end.
            simpl in &e.
            simpl node in |- *.
            leibniz &hm in |- *.
            simpl in |- *.
            leibniz &e in |- *.
            leibniz (Ordered.Law.maximum.commutativity (height &ll) (++ (height &ll))) in |- *.
            leibniz (maximum_incrementation_left (height &ll)) in |- *.
            leibniz &hm2 in &e.
            let proof mx3 := incrementation_injectivity _ _ &e.
            match &rel2 with | e3 | rel3 end.
            **
              leibniz <- &e3 in &mx3.
              leibniz (Ordered.Law.maximum.idempotence (height &lrl)) in &mx3.
              leibniz <- &e3 in |- *.
              leibniz &mx3 in |- *.
              leibniz &mx2 in |- *.
              leibniz (Ordered.Law.maximum.idempotence (height &r)) in |- *.
              leibniz (Ordered.Law.maximum.idempotence (++ (height &r))) in |- *.
              ipso (disjoin (refl _), _).
            **
              match &rel3 with | e3 | e3 end.
              --- leibniz &e3 in &mx3.
                  leibniz
                    (maximum_incrementation_left (height &lrr))
                    in &mx3.
                  trans (symm &mx2), (symm &mx3) |- hr.
                  leibniz &e3 in |- *.
                  leibniz (symm &mx3) in |- *.
                  leibniz &hr in |- *.
                  leibniz (Ordered.Law.maximum.idempotence (++ (height &lrr))) in |- *.
                  leibniz
                    (Ordered.Law.maximum.commutativity (height &lrr) (++ (height &lrr)))
                    in |- *.
                  leibniz (maximum_incrementation_left (height &lrr)) in |- *.
                  leibniz (Ordered.Law.maximum.idempotence (++ (++ (height &lrr)))) in |- *.
                  ipso (disjoin (refl _), _).
              --- leibniz &e3 in &mx3.
                  leibniz
                    (Ordered.Law.maximum.commutativity (height &lrl) (++ (height &lrl)))
                    in &mx3.
                  leibniz
                    (maximum_incrementation_left (height &lrl))
                    in &mx3.
                  trans (symm &mx2), (symm &mx3) |- hr.
                  leibniz &e3 in |- *.
                  leibniz (symm &mx3) in |- *.
                  leibniz &hr in |- *.
                  leibniz (maximum_incrementation_left (height &lrl)) in |- *.
                  leibniz (Ordered.Law.maximum.idempotence (++ (height &lrl))) in |- *.
                  leibniz (Ordered.Law.maximum.idempotence (++ (++ (height &lrl)))) in |- *.
                  ipso (disjoin (refl _), _).
        --
          modus aequans
          (Ordered.Law.comparison.equality.reflection (height &lr) (++ (height &ll))), &e
          |- t'.
          leibniz &t' in &t.
          ex &t quodlibet.
Qed.

End right. (* Tree.Avl.Law.rotation.right *)

Module left. (* Tree.Avl.Law.rotation.left *)

(* Tree.Avl.Law.rotation.left.sequence *)
Lemma sequence
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Tree.Binary.convert.into.list (convert.into.tree (rotate.left l a r))
      = Tree.Binary.convert.into.list (convert.into.tree (node l a r)).
Proof.
  intros A l a r.
  simpl rotate.left in |- *.
  match &r with | Leaf | Node rl c rr hr end; try? [quod idem est].
  match (Nat0.Fast.equal_to (height &rl) (++ (height &rr))) with | | end |- t.
  - match &rl with | Leaf | Node rll d rlr hrl end; try? [quod idem est].
    simpl node in |- *.
    simpl in |- *.
    leibniz
      (List.Law.concatenation.associativity
        (Tree.Binary.convert.into.list (convert.into.tree &l))
        (List.Cons &a (Tree.Binary.convert.into.list (convert.into.tree &rll)))
        (List.Cons &d
          (List.concat
            (Tree.Binary.convert.into.list (convert.into.tree &rlr))
            (List.Cons &c (Tree.Binary.convert.into.list (convert.into.tree &rr))))))
      in |- *.
    leibniz
      (List.Law.concatenation.associativity
        (Tree.Binary.convert.into.list (convert.into.tree &rll))
        (List.Cons &d (Tree.Binary.convert.into.list (convert.into.tree &rlr)))
        (List.Cons &c (Tree.Binary.convert.into.list (convert.into.tree &rr))))
      in |- *.
    quod idem est.
  - simpl node in |- *.
    simpl in |- *.
    leibniz
      (List.Law.concatenation.associativity
        (Tree.Binary.convert.into.list (convert.into.tree &l))
        (List.Cons &a (Tree.Binary.convert.into.list (convert.into.tree &rl)))
        (List.Cons &c (Tree.Binary.convert.into.list (convert.into.tree &rr))))
      in |- *.
    quod idem est.
Qed.

(* Tree.Avl.Law.rotation.left.membership *)
Theorem membership
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A) (b : A),
      Tree.Binary.Contains b (convert.into.tree (rotate.left l a r))
      <-> Tree.Binary.Contains b (convert.into.tree (node l a r)).
Proof.
  intros A l a r b.
  let proof here := Tree.Binary.Law.conversion.membership &b (convert.into.tree (rotate.left &l &a &r)).
  let proof there := Tree.Binary.Law.conversion.membership &b (convert.into.tree (node &l &a &r)).
  leibniz (rotation.left.sequence &l &a &r) in &here.
  ipso (Biconditional.Law.transitivity &here (Biconditional.Law.symmetry &there)).
Qed.

(* Tree.Avl.Law.rotation.left.size *)
Theorem size
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Tree.Binary.size (convert.into.tree (rotate.left l a r)) = Tree.Binary.size (convert.into.tree (node l a r)).
Proof.
  intros A l a r.
  leibniz
    <- (Tree.Binary.Law.conversion.size (convert.into.tree (rotate.left &l &a &r))),
    <- (Tree.Binary.Law.conversion.size (convert.into.tree (node &l &a &r)))
    in |- *.
  leibniz (rotation.left.sequence &l &a &r) in |- *.
  quod idem est.
Qed.

(* Tree.Avl.Law.rotation.left.order *)
Theorem order
  : forall {A : Type} {lt : A -> A -> Prop},
      (forall (x : A) (y : A) (z : A), lt x y -> lt y z -> lt x z) ->
      forall (l : Avl A) (a : A) (r : Avl A),
        Ordered lt (node l a r) -> Ordered lt (rotate.left l a r).
Proof.
  intros A lt tr l a r o.
  simpl Ordered, node in &o.
  simpl Ordered, rotate.left in |- *.
  let proof o0 := simpl &o.
  match &o0 with | below o1 end.
  match &o1 with | above o2 end.
  match &o2 with | ordl ordr end.
  match &r with | Leaf | Node rl c rr hr end.
  - ipso &o.
  - simpl in &above.
    match &above with | arl a1 end.
    match &a1 with | ac arr end.
    simpl in &ordr.
    match &ordr with | crl c1 end.
    match &c1 with | crr c2 end.
    match &c2 with | orl orr end.
    match (Nat0.Fast.equal_to (height &rl) (++ (height &rr))) with | | end |- t.
    + match &rl with | Leaf | Node rll d rlr hrl end.
      * ipso &o.
      * simpl in &arl.
        match &arl with | arll a2 end.
        match &a2 with | ad arlr end.
        simpl in &crl.
        match &crl with | crll c3 end.
        match &c3 with | dc crlr end.
        simpl in &orl.
        match &orl with | drll d1 end.
        match &d1 with | drlr d2 end.
        match &d2 with | orll orlr end.
        let proof dl
          := Tree.Binary.Law.quantification.all.monotonicity
              (fun (x : &A) (h : &lt x &a) . &tr x &a &d h &ad) &below.
        let proof drr
          := Tree.Binary.Law.quantification.all.monotonicity
              (fun (x : &A) (h : &lt &c x) . &tr &d &c x &dc h) &crr.
        simpl node in |- *.
        simpl in |- *.
        let proof facto
          := conjoin (conjoin &dl, (conjoin &ad, &drll)),
              (conjoin (conjoin &drlr, (conjoin &dc, &drr)),
                (conjoin (conjoin &below, (conjoin &arll, (conjoin &ordl, &orll))),
                  (conjoin &crlr, (conjoin &crr, (conjoin &orlr, &orr))))).
        ipso facto.
    + let proof cl
        := Tree.Binary.Law.quantification.all.monotonicity
            (fun (x : &A) (h : &lt x &a) . &tr x &a &c h &ac) &below.
      simpl node in |- *.
      simpl in |- *.
      let proof facto
        := conjoin (conjoin &cl, (conjoin &ac, &crl)),
            (conjoin &crr,
              (conjoin (conjoin &below, (conjoin &arl, (conjoin &ordl, &orl))), &orr)).
      ipso facto.
Qed.

(* Tree.Avl.Law.rotation.left.measurement *)
Theorem measurement
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Measured l -> Measured r -> Measured (rotate.left l a r).
Proof.
  intros A l a r ml mr.
  simpl rotate.left in |- *.
  match &r with | Leaf | Node rl b rr hr end.
  - ipso (construction.measurement _ _ _ &ml &mr).
  - let proof mr0 := simpl &mr.
    match &mr0 with | _ mr' end.
    match &mr' with | mrl mrr end.
    match (Nat0.Fast.equal_to (height &rl) (++ (height &rr))) with | | end |- t.
    + match &rl with | Leaf | Node rll c rlr hrl end.
      * ipso (construction.measurement _ _ _ &ml &mr).
      * let proof mrl0 := simpl &mrl.
        match &mrl0 with | _ mrl' end.
        match &mrl' with | mrll mrlr end.
        ipso
          (construction.measurement _ _ _
            (construction.measurement _ _ _ &ml &mrll)
            (construction.measurement _ _ _ &mrlr &mrr)).
    + ipso (construction.measurement _ _ _ (construction.measurement _ _ _ &ml &mrl) &mrr).
Qed.

(* Tree.Avl.Law.rotation.left.balance *)
Theorem balance
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Measured r -> Balanced l -> Balanced r ->
      height r = ++ (++ (height l)) -> Balanced (rotate.left l a r).
Proof.
  intros A l a r mr bl br h.
  match &r with | Leaf | Node rl b rr hr end.
  - ex (order_strict_distinction _ _ (incrementation_order_positivity _) &h) quodlibet.
  - let proof mr0 := simpl &mr.
    match &mr0 with | hm mr' end.
    match &mr' with | mrl mrr end.
    let proof br0 := simpl &br.
    match &br0 with | rel br' end.
    match &br' with | brl brr end.
    simpl in &h.
    leibniz &hm in &h.
    let proof mx := incrementation_injectivity _ _ &h.
    simpl rotate.left in |- *.
    match &rel with | e | rel' end.
    (* The subtrees of [r] are equally high: a single rotation. *)
    + leibniz &e in &mx.
      leibniz (Ordered.Law.maximum.idempotence (height &rr)) in &mx.
      match (Nat0.Fast.equal_to (height &rl) (++ (height &rr))) with | | end |- t.
      * modus aequans
          (Ordered.Law.comparison.equality.reflection (height &rl) (++ (height &rr))), &t
          |- e'.
        leibniz &e in &e'.
        ex (order_strict_distinction _ _ (incrementation_order_extensivity _) &e') quodlibet.
      * simpl node in |- *.
        simpl in |- *.
        leibniz &e in |- *.
        leibniz &mx in |- *.
        leibniz (Ordered.Law.maximum.commutativity (height &l) (++ (height &l))) in |- *.
        leibniz (maximum_incrementation_left (height &l)) in |- *.
        ipso
          (conjoin (disjoin _, (disjoin (refl _), _)),
            (conjoin
              (conjoin (disjoin _, (disjoin _, (refl _))), (conjoin &bl, &brl)),
              &brr)).
    + match &rel' with | e | e end.
      (* The left subtree of [r] is the higher: a double rotation. *)
      * leibniz &e in &mx.
        leibniz
          (maximum_incrementation_left (height &rr))
          in &mx.
        let proof mx2 := incrementation_injectivity _ _ &mx.
        match (Nat0.Fast.equal_to (height &rl) (++ (height &rr))) with | | end |- t.
        --
          match &rl with | Leaf | Node rll c rlr hrl end.
          ++ ex (order_strict_distinction _ _ (incrementation_order_positivity _) &e) quodlibet.
          ++
            let proof mrl0 := simpl &mrl.
            match &mrl0 with | hm2 mrl' end.
            match &mrl' with | mrll mrlr end.
            let proof brl0 := simpl &brl.
            match &brl0 with | rel2 brl' end.
            match &brl' with | brll brlr end.
            simpl in &e.
            leibniz &hm2 in &e.
            let proof mx3 := incrementation_injectivity _ _ &e.
            simpl node in |- *.
            simpl in |- *.
            match &rel2 with | e3 | rel3 end.
            **
              leibniz <- &e3 in &mx3.
              leibniz (Ordered.Law.maximum.idempotence (height &rll)) in &mx3.
              leibniz <- &e3 in |- *.
              leibniz &mx3 in |- *.
              leibniz &mx2 in |- *.
              leibniz (Ordered.Law.maximum.idempotence (height &l)) in |- *.
              ipso
                (conjoin (disjoin (refl _), _),
                  (conjoin
                    (conjoin (disjoin (refl _), _), (conjoin &bl, &brll)),
                    (conjoin (disjoin (refl _), _), (conjoin &brlr, &brr)))).
            **
              match &rel3 with | e3 | e3 end.
              --- leibniz &e3 in &mx3.
                  leibniz
                    (maximum_incrementation_left (height &rlr))
                    in &mx3.
                  trans (symm &mx2), (symm &mx3) |- hx.
                  leibniz &e3 in |- *.
                  leibniz (symm &mx3) in |- *.
                  leibniz &hx in |- *.
                  leibniz (Ordered.Law.maximum.idempotence (++ (height &rlr))) in |- *.
                  leibniz
                    (Ordered.Law.maximum.commutativity (height &rlr) (++ (height &rlr)))
                    in |- *.
                  leibniz (maximum_incrementation_left (height &rlr)) in |- *.
                  ipso
                    (conjoin (disjoin (refl _), _),
                      (conjoin
                        (conjoin (disjoin (refl _), _), (conjoin &bl, &brll)),
                        (conjoin (disjoin _, (disjoin _, (refl _))),
                          (conjoin &brlr, &brr)))).
              --- leibniz &e3 in &mx3.
                  leibniz
                    (Ordered.Law.maximum.commutativity (height &rll) (++ (height &rll)))
                    in &mx3.
                  leibniz
                    (maximum_incrementation_left (height &rll))
                    in &mx3.
                  trans (symm &mx2), (symm &mx3) |- hx.
                  leibniz &e3 in |- *.
                  leibniz (symm &mx3) in |- *.
                  leibniz &hx in |- *.
                  leibniz (maximum_incrementation_left (height &rll)) in |- *.
                  leibniz (Ordered.Law.maximum.idempotence (++ (height &rll))) in |- *.
                  ipso
                    (conjoin (disjoin (refl _), _),
                      (conjoin
                        (conjoin (disjoin _, (disjoin (refl _), _)),
                          (conjoin &bl, &brll)),
                        (conjoin (disjoin (refl _), _), (conjoin &brlr, &brr)))).
        --
          modus aequans
          (Ordered.Law.comparison.equality.reflection (height &rl) (++ (height &rr))), &e
          |- t'.
          leibniz &t' in &t.
          ex &t quodlibet.
      (* The right subtree of [r] is the higher: a single rotation. *)
      * leibniz &e in &mx.
        leibniz (Ordered.Law.maximum.commutativity (height &rl) (++ (height &rl))) in &mx.
        leibniz
          (maximum_incrementation_left (height &rl))
          in &mx.
        let proof mx2 := incrementation_injectivity _ _ &mx.
        match (Nat0.Fast.equal_to (height &rl) (++ (height &rr))) with | | end |- t.
        --
          modus aequans
          (Ordered.Law.comparison.equality.reflection (height &rl) (++ (height &rr))), &t
          |- e'.
          leibniz &e in &e'.
          ex (order_strict_distinction _ _ (incrementation_order_twice _) &e') quodlibet.
        --
          simpl node in |- *.
          simpl in |- *.
          leibniz &e in |- *.
          leibniz &mx2 in |- *.
          leibniz (Ordered.Law.maximum.idempotence (height &l)) in |- *.
          ipso
            (conjoin (disjoin (refl _), _),
              (conjoin
                (conjoin (disjoin (refl _), _), (conjoin &bl, &brl)),
                &brr)).
Qed.

(* Tree.Avl.Law.rotation.left.growth *)
Theorem growth
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Measured r -> Balanced r -> height r = ++ (++ (height l)) ->
      height (rotate.left l a r) = height r \/ height (rotate.left l a r) = ++ (height r).
Proof.
  intros A l a r mr br h.
  match &r with | Leaf | Node rl b rr hr end.
  - ex (order_strict_distinction _ _ (incrementation_order_positivity _) &h) quodlibet.
  - let proof mr0 := simpl &mr.
    match &mr0 with | hm mr' end.
    match &mr' with | mrl mrr end.
    let proof br0 := simpl &br.
    match &br0 with | rel br' end.
    match &br' with | brl brr end.
    simpl in &h.
    leibniz &hm in &h.
    let proof mx := incrementation_injectivity _ _ &h.
    simpl rotate.left in |- *.
    match &rel with | e | rel' end.
    + leibniz &e in &mx.
      leibniz (Ordered.Law.maximum.idempotence (height &rr)) in &mx.
      match (Nat0.Fast.equal_to (height &rl) (++ (height &rr))) with | | end |- t.
      * modus aequans
          (Ordered.Law.comparison.equality.reflection (height &rl) (++ (height &rr))), &t
          |- e'.
        leibniz &e in &e'.
        ex (order_strict_distinction _ _ (incrementation_order_extensivity _) &e') quodlibet.
      * simpl node in |- *.
        leibniz &hm in |- *.
        simpl in |- *.
        leibniz &e in |- *.
        leibniz &mx in |- *.
        leibniz (Ordered.Law.maximum.commutativity (height &l) (++ (height &l))) in |- *.
        leibniz (maximum_incrementation_left (height &l)) in |- *.
        leibniz (Ordered.Law.maximum.idempotence (++ (height &l))) in |- *.
        leibniz (maximum_incrementation_left (++ (height &l))) in |- *.
        ipso (disjoin _, (refl _)).
    + match &rel' with | e | e end.
      * leibniz &e in &mx.
        leibniz
          (maximum_incrementation_left (height &rr))
          in &mx.
        let proof mx2 := incrementation_injectivity _ _ &mx.
        match (Nat0.Fast.equal_to (height &rl) (++ (height &rr))) with | | end |- t.
        --
          match &rl with | Leaf | Node rll c rlr hrl end.
          ++ ex (order_strict_distinction _ _ (incrementation_order_positivity _) &e) quodlibet.
          ++
            let proof mrl0 := simpl &mrl.
            match &mrl0 with | hm2 mrl' end.
            let proof brl0 := simpl &brl.
            match &brl0 with | rel2 brl' end.
            simpl in &e.
            simpl node in |- *.
            leibniz &hm in |- *.
            simpl in |- *.
            leibniz &e in |- *.
            leibniz (maximum_incrementation_left (height &rr)) in |- *.
            leibniz &hm2 in &e.
            let proof mx3 := incrementation_injectivity _ _ &e.
            match &rel2 with | e3 | rel3 end.
            **
              leibniz <- &e3 in &mx3.
              leibniz (Ordered.Law.maximum.idempotence (height &rll)) in &mx3.
              leibniz <- &e3 in |- *.
              leibniz &mx3 in |- *.
              leibniz &mx2 in |- *.
              leibniz (Ordered.Law.maximum.idempotence (height &l)) in |- *.
              leibniz (Ordered.Law.maximum.idempotence (++ (height &l))) in |- *.
              ipso (disjoin (refl _), _).
            **
              match &rel3 with | e3 | e3 end.
              --- leibniz &e3 in &mx3.
                  leibniz
                    (maximum_incrementation_left (height &rlr))
                    in &mx3.
                  trans (symm &mx2), (symm &mx3) |- hx.
                  leibniz &e3 in |- *.
                  leibniz (symm &mx3) in |- *.
                  leibniz &hx in |- *.
                  leibniz (Ordered.Law.maximum.idempotence (++ (height &rlr))) in |- *.
                  leibniz
                    (Ordered.Law.maximum.commutativity (height &rlr) (++ (height &rlr)))
                    in |- *.
                  leibniz (maximum_incrementation_left (height &rlr)) in |- *.
                  leibniz (Ordered.Law.maximum.idempotence (++ (++ (height &rlr)))) in |- *.
                  ipso (disjoin (refl _), _).
              --- leibniz &e3 in &mx3.
                  leibniz
                    (Ordered.Law.maximum.commutativity (height &rll) (++ (height &rll)))
                    in &mx3.
                  leibniz
                    (maximum_incrementation_left (height &rll))
                    in &mx3.
                  trans (symm &mx2), (symm &mx3) |- hx.
                  leibniz &e3 in |- *.
                  leibniz (symm &mx3) in |- *.
                  leibniz &hx in |- *.
                  leibniz (maximum_incrementation_left (height &rll)) in |- *.
                  leibniz (Ordered.Law.maximum.idempotence (++ (height &rll))) in |- *.
                  leibniz (Ordered.Law.maximum.idempotence (++ (++ (height &rll)))) in |- *.
                  ipso (disjoin (refl _), _).
        --
          modus aequans
          (Ordered.Law.comparison.equality.reflection (height &rl) (++ (height &rr))), &e
          |- t'.
          leibniz &t' in &t.
          ex &t quodlibet.
      * leibniz &e in &mx.
        leibniz (Ordered.Law.maximum.commutativity (height &rl) (++ (height &rl))) in &mx.
        leibniz
          (maximum_incrementation_left (height &rl))
          in &mx.
        let proof mx2 := incrementation_injectivity _ _ &mx.
        match (Nat0.Fast.equal_to (height &rl) (++ (height &rr))) with | | end |- t.
        --
          modus aequans
          (Ordered.Law.comparison.equality.reflection (height &rl) (++ (height &rr))), &t
          |- e'.
          leibniz &e in &e'.
          ex (order_strict_distinction _ _ (incrementation_order_twice _) &e') quodlibet.
        --
          simpl node in |- *.
          leibniz &hm in |- *.
          simpl in |- *.
          leibniz &e in |- *.
          leibniz &mx2 in |- *.
          leibniz (Ordered.Law.maximum.idempotence (height &l)) in |- *.
          leibniz (Ordered.Law.maximum.idempotence (++ (height &l))) in |- *.
          leibniz (Ordered.Law.maximum.commutativity (height &l) (++ (height &l))) in |- *.
          leibniz (maximum_incrementation_left (height &l)) in |- *.
          ipso (disjoin (refl _), _).
Qed.

End left. (* Tree.Avl.Law.rotation.left *)

End rotation. (* Tree.Avl.Law.rotation *)

Module balancing. (* Tree.Avl.Law.balancing *)

(* Tree.Avl.Law.balancing.measurement *)
Theorem measurement
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Measured l -> Measured r -> Measured (balance l a r).
Proof.
  intros A l a r ml mr.
  simpl balance in |- *.
  match (Nat0.Fast.equal_to (height &l) (++ (++ (height &r)))) with | | end |- t1.
  - ipso (rotation.right.measurement &l &a &r &ml &mr).
  - match (Nat0.Fast.equal_to (height &r) (++ (++ (height &l)))) with | | end |- t2.
    + ipso (rotation.left.measurement &l &a &r &ml &mr).
    + ipso (construction.measurement &l &a &r &ml &mr).
Qed.

(* The heights of [l] and [r] may be up to two apart, as they are just
 * after one of them grew or shrank by one.
 *)
(* Tree.Avl.Law.balancing.balance *)
Theorem balance
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Measured l -> Measured r -> Balanced l -> Balanced r ->
      height l = height r
        \/ height l = ++ (height r)
        \/ height r = ++ (height l)
        \/ height l = ++ (++ (height r))
        \/ height r = ++ (++ (height l)) ->
      Balanced (balance l a r).
Proof.
  intros A l a r ml mr bl br near.
  simpl balance in |- *.
  match (Nat0.Fast.equal_to (height &l) (++ (++ (height &r)))) with | | end |- t1.
  - modus aequans
      (Ordered.Law.comparison.equality.reflection (height &l) (++ (++ (height &r)))), &t1
      |- e.
    ipso (rotation.right.balance &l &a &r &ml &bl &br &e).
  - match (Nat0.Fast.equal_to (height &r) (++ (++ (height &l)))) with | | end |- t2.
    + modus aequans
        (Ordered.Law.comparison.equality.reflection (height &r) (++ (++ (height &l)))), &t2
        |- e.
      ipso (rotation.left.balance &l &a &r &mr &bl &br &e).
    + lemma rel
      : height &l = height &r \/ height &l = ++ (height &r) \/ height &r = ++ (height &l).
      {
        match &near with | e | n1 end.
        - ipso (disjoin &e, _).
        - match &n1 with | e | n2 end.
          + ipso (disjoin _, (disjoin &e, _)).
          + match &n2 with | e | n3 end.
            * ipso (disjoin _, (disjoin _, &e)).
            * match &n3 with | e | e end.
              --
                modus aequans
                (Ordered.Law.comparison.equality.reflection
                  (height &l) (++ (++ (height &r)))),
                &e
                |- t.
                leibniz &t in &t1.
                ex &t1 quodlibet.
              --
                modus aequans
                (Ordered.Law.comparison.equality.reflection
                  (height &r) (++ (++ (height &l)))),
                &e
                |- t.
                leibniz &t in &t2.
                ex &t2 quodlibet.
      }
      simpl node in |- *.
      simpl in |- *.
      ipso (conjoin &rel, (conjoin &bl, &br)).
Qed.

(* Tree.Avl.Law.balancing.membership *)
Theorem membership
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A) (b : A),
      Tree.Binary.Contains b (convert.into.tree (Tree.Avl.balance l a r))
      <-> Tree.Binary.Contains b (convert.into.tree (node l a r)).
Proof.
  intros A l a r b.
  simpl Tree.Avl.balance in |- *.
  match (Nat0.Fast.equal_to (height &l) (++ (++ (height &r)))) with | | end |- t1.
  - ipso (rotation.right.membership &l &a &r &b).
  - match (Nat0.Fast.equal_to (height &r) (++ (++ (height &l)))) with | | end |- t2.
    + ipso (rotation.left.membership &l &a &r &b).
    + ipso (Biconditional.Law.reflexivity _).
Qed.

(* Tree.Avl.Law.balancing.order *)
Theorem order
  : forall {A : Type} {lt : A -> A -> Prop},
      (forall (x : A) (y : A) (z : A), lt x y -> lt y z -> lt x z) ->
      forall (l : Avl A) (a : A) (r : Avl A),
        Ordered lt (node l a r) -> Ordered lt (Tree.Avl.balance l a r).
Proof.
  intros A lt tr l a r o.
  simpl Tree.Avl.balance in |- *.
  match (Nat0.Fast.equal_to (height &l) (++ (++ (height &r)))) with | | end |- t1.
  - ipso (rotation.right.order &tr &l &a &r &o).
  - match (Nat0.Fast.equal_to (height &r) (++ (++ (height &l)))) with | | end |- t2.
    + ipso (rotation.left.order &tr &l &a &r &o).
    + ipso &o.
Qed.

(* Tree.Avl.Law.balancing.size *)
Theorem size
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Tree.Binary.size (convert.into.tree (Tree.Avl.balance l a r)) = Tree.Binary.size (convert.into.tree (node l a r)).
Proof.
  intros A l a r.
  simpl Tree.Avl.balance in |- *.
  match (Nat0.Fast.equal_to (height &l) (++ (++ (height &r)))) with | | end |- t1.
  - ipso (rotation.right.size &l &a &r).
  - match (Nat0.Fast.equal_to (height &r) (++ (++ (height &l)))) with | | end |- t2;
      try? [quod idem est].
    ipso (rotation.left.size &l &a &r).
Qed.

Module shrinkage. (* Tree.Avl.Law.balancing.shrinkage *)

(* [h] is the height the left subtree had before it lost one level or none,
 * and [l] is what it became: the result is as high as a node over the old
 * subtree and [r], or one lower.
 *)
(* Tree.Avl.Law.balancing.shrinkage.left *)
Lemma left
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A) (h : Nat0.Fast),
      Measured r -> Balanced r ->
      h = height r \/ h = ++ (height r) \/ height r = ++ h ->
      height l = h \/ ++ (height l) = h ->
      height (Tree.Avl.balance l a r) = ++ (Nat0.Fast.max h (height r))
      \/ ++ (height (Tree.Avl.balance l a r)) = ++ (Nat0.Fast.max h (height r)).
Proof.
  intros A l a r h mr br rel g.
  simpl Tree.Avl.balance in |- *.
  match (Nat0.Fast.equal_to (height &l) (++ (++ (height &r)))) with | | end |- t1.
  - modus aequans
      (Ordered.Law.comparison.equality.reflection (height &l) (++ (++ (height &r)))), &t1
      |- e1.
    match &rel with | q | rel' end.
    + match &g with | k | k end.
      * leibniz &k, &q in &e1.
        ex (order_strict_distinction _ _ (incrementation_order_twice _) &e1) quodlibet.
      * trans (symm &q), (symm &k) |- rx.
        leibniz &rx in &e1.
        ex (order_strict_distinction _ _ (incrementation_order_thrice _) &e1) quodlibet.
    + match &rel' with | q | q end.
      * match &g with | k | k end.
        --
          leibniz &k, &q in &e1.
          let proof e1' := incrementation_injectivity _ _ &e1.
          ex (order_strict_distinction _ _ (incrementation_order_extensivity _) &e1') quodlibet.
        --
          let proof xr := incrementation_injectivity _ _ (trans &k, &q).
          leibniz &xr in &e1.
          ex (order_strict_distinction _ _ (incrementation_order_twice _) &e1) quodlibet.
      * match &g with | k | k end.
        --
          leibniz &k, &q in &e1.
          ex (order_strict_distinction _ _ (incrementation_order_thrice _) &e1) quodlibet.
        --
          leibniz (symm &k) in &q.
          leibniz &q in &e1.
          ex
            (order_strict_distinction _ _
              (Nat0.Fast.Law.order.strict.transitivity
                (incrementation_order_extensivity _)
                (incrementation_order_thrice _))
              &e1)
            quodlibet.
  - match (Nat0.Fast.equal_to (height &r) (++ (++ (height &l)))) with | | end |- t2.
    + modus aequans
        (Ordered.Law.comparison.equality.reflection (height &r) (++ (++ (height &l)))), &t2
        |- e2.
      match &rel with | q | rel' end.
      * match &g with | k | k end.
        --
          leibniz &k, &q in &e2.
          ex (order_strict_distinction _ _ (incrementation_order_twice _) &e2) quodlibet.
        --
          trans (symm &q), (symm &k) |- rx.
          leibniz &rx in &e2.
          let proof e2' := incrementation_injectivity _ _ &e2.
          ex (order_strict_distinction _ _ (incrementation_order_extensivity _) &e2') quodlibet.
      * match &rel' with | q | q end.
        --
          match &g with | k | k end.
          ++
            leibniz &k, &q in &e2.
            ex (order_strict_distinction _ _ (incrementation_order_thrice _) &e2) quodlibet.
          ++
            let proof xr := incrementation_injectivity _ _ (trans &k, &q).
            leibniz &xr in &e2.
            ex (order_strict_distinction _ _ (incrementation_order_twice _) &e2) quodlibet.
        --
          match &g with | k | k end.
          ++
            leibniz &k, &q in &e2.
            let proof e2' := incrementation_injectivity _ _ &e2.
            ex
              (order_strict_distinction _ _ (incrementation_order_extensivity _) &e2')
              quodlibet.
          (* The right subtree is now two above the left: a rotation. *)
          ++
            let proof gr := rotation.left.growth &l &a &r &mr &br &e2.
            leibniz &q in |- *.
            leibniz (Ordered.Law.maximum.commutativity &h (++ &h)) in |- *.
            leibniz (maximum_incrementation_left &h) in |- *.
            leibniz &q in &gr.
            match &gr with | u | u end.
            ** ipso (disjoin _, (congru Nat0.Fast.increment, &u)).
            ** ipso (disjoin &u, _).
    + simpl node in |- *.
      simpl in |- *.
      match &rel with | q | rel' end.
      * match &g with | k | k end.
        --
          leibniz &k in |- *.
          ipso (disjoin (refl _), _).
        --
          trans (symm &q), (symm &k) |- rx.
          leibniz &q in |- *.
          leibniz &rx in |- *.
          leibniz (Ordered.Law.maximum.commutativity (height &l) (++ (height &l))) in |- *.
          leibniz (maximum_incrementation_left (height &l)) in |- *.
          leibniz (Ordered.Law.maximum.idempotence (++ (height &l))) in |- *.
          ipso (disjoin (refl _), _).
      * match &rel' with | q | q end.
        --
          match &g with | k | k end.
          ++
            leibniz &k in |- *.
            ipso (disjoin (refl _), _).
          ++
            let proof xr := incrementation_injectivity _ _ (trans &k, &q).
            leibniz &xr, &q in |- *.
            leibniz (Ordered.Law.maximum.idempotence (height &r)) in |- *.
            leibniz (maximum_incrementation_left (height &r)) in |- *.
            ipso (disjoin _, (refl _)).
        --
          match &g with | k | k end.
          ++
            leibniz &k in |- *.
            ipso (disjoin (refl _), _).
          ++
            leibniz (symm &k) in &q.
            modus aequans
              (Ordered.Law.comparison.equality.reflection (height &r) (++ (++ (height &l)))),
              &q
              |- t.
            leibniz &t in &t2.
            ex &t2 quodlibet.
Qed.

(* The mirror of [balancing.shrinkage.left], for the right subtree. *)
(* Tree.Avl.Law.balancing.shrinkage.right *)
Lemma right
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A) (h : Nat0.Fast),
      Measured l -> Balanced l ->
      height l = h \/ height l = ++ h \/ h = ++ (height l) ->
      height r = h \/ ++ (height r) = h ->
      height (Tree.Avl.balance l a r) = ++ (Nat0.Fast.max (height l) h)
      \/ ++ (height (Tree.Avl.balance l a r)) = ++ (Nat0.Fast.max (height l) h).
Proof.
  intros A l a r h ml bl rel g.
  simpl Tree.Avl.balance in |- *.
  match (Nat0.Fast.equal_to (height &l) (++ (++ (height &r)))) with | | end |- t1.
  - modus aequans
      (Ordered.Law.comparison.equality.reflection (height &l) (++ (++ (height &r)))), &t1
      |- e1.
    match &rel with | q | rel' end.
    + match &g with | k | k end.
      * leibniz &k in &e1.
        leibniz <- &q in &e1.
        ex (order_strict_distinction _ _ (incrementation_order_twice _) &e1) quodlibet.
      * trans &q, (symm &k) |- ly.
        leibniz &ly in &e1.
        let proof e1' := incrementation_injectivity _ _ &e1.
        ex (order_strict_distinction _ _ (incrementation_order_extensivity _) &e1') quodlibet.
    + match &rel' with | q | q end.
      * match &g with | k | k end.
        --
          leibniz &k, &q in &e1.
          let proof e1' := incrementation_injectivity _ _ &e1.
          ex (order_strict_distinction _ _ (incrementation_order_extensivity _) &e1') quodlibet.
        (* The left subtree is now two above the right: a rotation. *)
        --
          let proof gr := rotation.right.growth &l &a &r &ml &bl &e1.
          leibniz &q in |- *.
          leibniz (maximum_incrementation_left &h) in |- *.
          leibniz &q in &gr.
          match &gr with | u | u end.
          ++ ipso (disjoin _, (congru Nat0.Fast.increment, &u)).
          ++ ipso (disjoin &u, _).
      * match &g with | k | k end.
        --
          leibniz &k, &q in &e1.
          ex (order_strict_distinction _ _ (incrementation_order_thrice _) &e1) quodlibet.
        --
          let proof yl := incrementation_injectivity _ _ (trans &k, &q).
          leibniz &yl in &e1.
          ex (order_strict_distinction _ _ (incrementation_order_twice _) &e1) quodlibet.
  - match (Nat0.Fast.equal_to (height &r) (++ (++ (height &l)))) with | | end |- t2.
    + modus aequans
        (Ordered.Law.comparison.equality.reflection (height &r) (++ (++ (height &l)))), &t2
        |- e2.
      match &rel with | q | rel' end.
      * match &g with | k | k end.
        --
          leibniz &k in &e2.
          leibniz <- &q in &e2.
          ex (order_strict_distinction _ _ (incrementation_order_twice _) &e2) quodlibet.
        --
          trans &q, (symm &k) |- ly.
          leibniz &ly in &e2.
          ex (order_strict_distinction _ _ (incrementation_order_thrice _) &e2) quodlibet.
      * match &rel' with | q | q end.
        --
          match &g with | k | k end.
          ++
            leibniz &k, &q in &e2.
            ex (order_strict_distinction _ _ (incrementation_order_thrice _) &e2) quodlibet.
          ++
            leibniz (symm &k) in &q.
            modus aequans
              (Ordered.Law.comparison.equality.reflection (height &l) (++ (++ (height &r)))),
              &q
              |- t.
            leibniz &t in &t1.
            ex &t1 quodlibet.
        --
          match &g with | k | k end.
          ++
            leibniz &k, &q in &e2.
            let proof e2' := incrementation_injectivity _ _ &e2.
            ex
              (order_strict_distinction _ _ (incrementation_order_extensivity _) &e2')
              quodlibet.
          ++
            let proof yl := incrementation_injectivity _ _ (trans &k, &q).
            leibniz &yl in &e2.
            ex (order_strict_distinction _ _ (incrementation_order_twice _) &e2) quodlibet.
    + simpl node in |- *.
      simpl in |- *.
      match &rel with | q | rel' end.
      * match &g with | k | k end.
        --
          leibniz &k in |- *.
          ipso (disjoin (refl _), _).
        --
          trans &q, (symm &k) |- ly.
          leibniz (symm &k) in |- *.
          leibniz &ly in |- *.
          leibniz (maximum_incrementation_left (height &r)) in |- *.
          leibniz (Ordered.Law.maximum.idempotence (++ (height &r))) in |- *.
          ipso (disjoin (refl _), _).
      * match &rel' with | q | q end.
        --
          match &g with | k | k end.
          ++
            leibniz &k in |- *.
            ipso (disjoin (refl _), _).
          ++
            leibniz (symm &k) in &q.
            modus aequans
              (Ordered.Law.comparison.equality.reflection (height &l) (++ (++ (height &r)))),
              &q
              |- t.
            leibniz &t in &t1.
            ex &t1 quodlibet.
        --
          match &g with | k | k end.
          ++
            leibniz &k in |- *.
            ipso (disjoin (refl _), _).
          ++
            let proof yl := incrementation_injectivity _ _ (trans &k, &q).
            leibniz &yl in |- *.
            leibniz &q in |- *.
            leibniz (Ordered.Law.maximum.idempotence (height &l)) in |- *.
            leibniz (Ordered.Law.maximum.commutativity (height &l) (++ (height &l))) in |- *.
            leibniz (maximum_incrementation_left (height &l)) in |- *.
            ipso (disjoin _, (refl _)).
Qed.

End shrinkage. (* Tree.Avl.Law.balancing.shrinkage *)

End balancing. (* Tree.Avl.Law.balancing *)

Module insertion. (* Tree.Avl.Law.insertion *)

(* This law asks for no ordered tree: [insert] adds [a] and loses nothing
 * on any tree.
 *)
(* Tree.Avl.Law.insertion.membership *)
Theorem membership
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
      Ordered.T compare lt ->
      forall (a : A) (b : A) (t : Avl A),
        Tree.Binary.Contains b (convert.into.tree (insert compare a t))
        <-> b = a \/ Tree.Binary.Contains b (convert.into.tree t).
Proof.
  intros A compare lt C a b t.
  match &t with | Leaf | Node (l by IHl) c (r by IHr) n end per Tree.Avl.induction.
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
    + let proof bm := balancing.membership (insert &compare &a &l) &c &r &b.
      simpl node in &bm.
      simpl in &bm.
      lemma shift
        : (Tree.Binary.Contains &b (convert.into.tree (insert &compare &a &l))
            \/ &b = &c
            \/ Tree.Binary.Contains &b (convert.into.tree &r))
          <-> &b = &a
            \/ Tree.Binary.Contains &b (convert.into.tree &l)
            \/ &b = &c
            \/ Tree.Binary.Contains &b (convert.into.tree &r).
      {
        divide et impera.
        - intro h.
          match &h with | m | rest end.
          + modus aequans &IHl, &m |- found.
            match &found with | e | m' end.
            * ipso (disjoin &e, _).
            * ipso (disjoin _, (disjoin &m', _)).
          + ipso (disjoin _, (disjoin _, &rest)).
        - intro h.
          match &h with | e | h' end.
          + modus aequans &IHl, (disjoin &e, _) |- m.
            ipso (disjoin &m, _).
          + match &h' with | m | rest end.
            * modus aequans &IHl, (disjoin _, &m) |- m'.
              ipso (disjoin &m', _).
            * ipso (disjoin _, &rest).
      }
      ipso (Biconditional.Law.transitivity &bm &shift).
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
    + let proof bm := balancing.membership &l &c (insert &compare &a &r) &b.
      simpl node in &bm.
      simpl in &bm.
      lemma shift
        : (Tree.Binary.Contains &b (convert.into.tree &l)
            \/ &b = &c
            \/ Tree.Binary.Contains &b (convert.into.tree (insert &compare &a &r)))
          <-> &b = &a
            \/ Tree.Binary.Contains &b (convert.into.tree &l)
            \/ &b = &c
            \/ Tree.Binary.Contains &b (convert.into.tree &r).
      {
        divide et impera.
        - intro h.
          match &h with | m | h' end.
          + ipso (disjoin _, (disjoin &m, _)).
          + match &h' with | e | m end.
            * ipso (disjoin _, (disjoin _, (disjoin &e, _))).
            * modus aequans &IHr, &m |- found.
              match &found with | e | m' end.
              -- ipso (disjoin &e, _).
              -- ipso (disjoin _, (disjoin _, (disjoin _, &m'))).
        - intro h.
          match &h with | e | h1 end.
          + modus aequans &IHr, (disjoin &e, _) |- m.
            ipso (disjoin _, (disjoin _, &m)).
          + match &h1 with | m | h2 end.
            * ipso (disjoin &m, _).
            * match &h2 with | e | m end.
              -- ipso (disjoin _, (disjoin &e, _)).
              --
                modus aequans &IHr, (disjoin _, &m) |- m'.
                ipso (disjoin _, (disjoin _, &m')).
      }
      ipso (Biconditional.Law.transitivity &bm &shift).
Qed.

Module preservation. (* Tree.Avl.Law.insertion.preservation *)

(* Tree.Avl.Law.insertion.preservation.measurement *)
Theorem measurement
  : forall {A : Type} (compare : A -> A -> Comparison) (a : A) (t : Avl A),
      Measured t -> Measured (insert compare a t).
Proof.
  intros A compare a t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) h end per Tree.Avl.induction.
  - intro m.
    ipso (construction.measurement Tree.Avl.Leaf &a Tree.Avl.Leaf I I).
  - intro m.
    let proof m0 := simpl &m.
    match &m0 with | _ m' end.
    match &m' with | ml mr end.
    simpl in |- *.
    match (&compare &a &b) with | | | end |- c.
    + modus ponens &IHl, &ml |- ml'.
      ipso (balancing.measurement (insert &compare &a &l) &b &r &ml' &mr).
    + ipso &m.
    + modus ponens &IHr, &mr |- mr'.
      ipso (balancing.measurement &l &b (insert &compare &a &r) &ml &mr').
Qed.

(* Tree.Avl.Law.insertion.preservation.order *)
Theorem order
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
      Ordered.T compare lt ->
      forall (a : A) (t : Avl A), Ordered lt t -> Ordered lt (insert compare a t).
Proof.
  intros A compare lt C a t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) h end per Tree.Avl.induction.
  - intro o.
    simpl Ordered in |- *.
    simpl in |- *.
    ipso (conjoin I, (conjoin I, (conjoin I, I))).
  - intro o.
    simpl Ordered in &o.
    let proof o0 := simpl &o.
    match &o0 with | below o1 end.
    match &o1 with | above o2 end.
    match &o2 with | ordl ordr end.
    simpl Ordered in |- *.
    simpl in |- *.
    match (&compare &a &b) with | | | end |- c.
    (* [a] goes into the left subtree, and is below [b] as all of it is. *)
    + modus aequans (Ordered.Law.comparison.strict.specification &a &b), &c |- ab.
      modus ponens &IHl, &ordl |- kept.
      lemma each
        : forall (x : &A), Tree.Binary.Contains x (convert.into.tree (insert &compare &a &l)) -> &lt x &b.
      {
        intros x m.
        modus aequans (insertion.membership &C &a &x &l), &m |- w.
        match &w with | e | m' end.
        - leibniz &e in |- *.
          ipso &ab.
        - modus aequans
            (Tree.Binary.Law.quantification.all.specification (fun (y : &A) . &lt y &b) (convert.into.tree &l)),
            &below
            |- under.
          ipso (&under &x &m').
      }
      modus aequans
        (Tree.Binary.Law.quantification.all.specification
          (fun (y : &A) . &lt y &b) (convert.into.tree (insert &compare &a &l))),
        &each
        |- inserted.
      lemma on : Ordered &lt (node (insert &compare &a &l) &b &r).
      {
        simpl Ordered, node in |- *.
        simpl in |- *.
        ipso (conjoin &inserted, (conjoin &above, (conjoin &kept, &ordr))).
      }
      let proof facto
        := balancing.order
            (fun (x : &A) (y : &A) (z : &A) . Ordered.transitivity x y z)
            (insert &compare &a &l) &b &r &on.
      ipso facto.
    + ipso &o.
    (* [a] goes into the right subtree, and is above [b] as all of it is. *)
    + modus aequans
        (Ordered.Law.comparison.strict.transposition.specification &a &b), &c |- ba.
      modus ponens &IHr, &ordr |- kept.
      lemma each
        : forall (x : &A), Tree.Binary.Contains x (convert.into.tree (insert &compare &a &r)) -> &lt &b x.
      {
        intros x m.
        modus aequans (insertion.membership &C &a &x &r), &m |- w.
        match &w with | e | m' end.
        - leibniz &e in |- *.
          ipso &ba.
        - modus aequans
            (Tree.Binary.Law.quantification.all.specification (fun (y : &A) . &lt &b y) (convert.into.tree &r)),
            &above
            |- over.
          ipso (&over &x &m').
      }
      modus aequans
        (Tree.Binary.Law.quantification.all.specification
          (fun (y : &A) . &lt &b y) (convert.into.tree (insert &compare &a &r))),
        &each
        |- inserted.
      lemma on : Ordered &lt (node &l &b (insert &compare &a &r)).
      {
        simpl Ordered, node in |- *.
        simpl in |- *.
        ipso (conjoin &below, (conjoin &inserted, (conjoin &ordl, &kept))).
      }
      let proof facto
        := balancing.order
            (fun (x : &A) (y : &A) (z : &A) . Ordered.transitivity x y z)
            &l &b (insert &compare &a &r) &on.
      ipso facto.
Qed.

(* The balance of [insert compare a t] and its height are proved by one
 * induction: [balance] needs the subtree it receives to be at most two
 * apart from its sibling, which is what the height bound says, and the
 * height bound reads the rotation laws, which need that subtree balanced.
 *)
(* Tree.Avl.Law.insertion.preservation.invariance *)
Lemma invariance
  : forall {A : Type} (compare : A -> A -> Comparison) (a : A) (t : Avl A),
      Measured t -> Balanced t ->
        Balanced (insert compare a t)
        /\ (height (insert compare a t) = height t \/ height (insert compare a t) = ++ (height t)).
Proof.
  intros A compare a t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) h end per Tree.Avl.induction.
  - intros m bt.
    simpl in |- *.
    ipso
      (conjoin
        (conjoin (disjoin (refl _), _), (conjoin I, I)),
        (disjoin _, (refl _))).
  - intros m bt.
    let proof m0 := simpl &m.
    match &m0 with | e m' end.
    match &m' with | ml mr end.
    let proof b0 := simpl &bt.
    match &b0 with | rel b' end.
    match &b' with | bl br end.
    simpl in |- *.
    match (&compare &a &b) with | | | end |- c.
    (* [a] goes into the left subtree. *)
    + modus ponens &IHl, &ml |- IHl'.
      modus ponens &IHl', &bl |- ih.
      match &ih with | bl' g end.
      let proof ml' := insertion.preservation.measurement &compare &a &l &ml.
      lemma near
        : height (insert &compare &a &l) = height &r
          \/ height (insert &compare &a &l) = ++ (height &r)
          \/ height &r = ++ (height (insert &compare &a &l))
          \/ height (insert &compare &a &l) = ++ (++ (height &r))
          \/ height &r = ++ (++ (height (insert &compare &a &l))).
      {
        match &rel with | q | rel' end.
        - match &g with | k | k end.
          + ipso (disjoin (trans &k, &q), _).
          + leibniz &q in &k.
            ipso (disjoin _, (disjoin &k, _)).
        - match &rel' with | q | q end.
          + match &g with | k | k end.
            * ipso (disjoin _, (disjoin (trans &k, &q), _)).
            * leibniz &q in &k.
              ipso (disjoin _, (disjoin _, (disjoin _, (disjoin &k, _)))).
          + match &g with | k | k end.
            * leibniz <- &k in &q.
              ipso (disjoin _, (disjoin _, (disjoin &q, _))).
            * ipso (disjoin (trans &k, (symm &q)), _).
      }
      divide et impera.
      * let proof facto := balancing.balance (insert &compare &a &l) &b &r &ml' &mr &bl' &br &near.
        ipso facto.
      * leibniz &e in |- *.
        simpl balance in |- *.
        match (Nat0.Fast.equal_to (height (insert &compare &a &l)) (++ (++ (height &r)))) with | | end |- t1.
        --
          modus aequans
          (Ordered.Law.comparison.equality.reflection
            (height (insert &compare &a &l)) (++ (++ (height &r)))),
          &t1
          |- e1.
          match &rel with | q | rel' end.
          ++
            match &g with | k | k end.
            **
              leibniz &k, &q in &e1.
              ex (order_strict_distinction _ _ (incrementation_order_twice _) &e1) quodlibet.
            **
              leibniz &k in &e1.
              let proof e1' := incrementation_injectivity _ _ &e1.
              leibniz &q in &e1'.
              ex (order_strict_distinction _ _ (incrementation_order_extensivity _) &e1')
                quodlibet.
          ++
            match &rel' with | q | q end.
            **
              match &g with | k | k end.
              --- leibniz &k, &q in &e1.
                  let proof e1' := incrementation_injectivity _ _ &e1.
                  ex (order_strict_distinction _ _ (incrementation_order_extensivity _) &e1')
                    quodlibet.
              --- leibniz &q in |- *.
                  leibniz (maximum_incrementation_left (height &r)) in |- *.
                  leibniz <- &e1 in |- *.
                  let proof facto
                    := rotation.right.growth (insert &compare &a &l) &b &r &ml' &bl' &e1.
                  ipso facto.
            **
              match &g with | k | k end.
              --- leibniz &k, &q in &e1.
                  ex (order_strict_distinction _ _ (incrementation_order_thrice _) &e1) quodlibet.
              --- leibniz &k in &e1.
                  let proof e1' := incrementation_injectivity _ _ &e1.
                  leibniz &q in &e1'.
                  ex (order_strict_distinction _ _ (incrementation_order_twice _) &e1') quodlibet.
        --
          match (Nat0.Fast.equal_to (height &r) (++ (++ (height (insert &compare &a &l))))) with | | end |- t2.
          ++
            modus aequans
              (Ordered.Law.comparison.equality.reflection
                (height &r) (++ (++ (height (insert &compare &a &l))))),
              &t2
              |- e2.
            match &rel with | q | rel' end.
            **
              match &g with | k | k end.
              --- leibniz &k, &q in &e2.
                  ex (order_strict_distinction _ _ (incrementation_order_twice _) &e2) quodlibet.
              --- leibniz &k, &q in &e2.
                  ex (order_strict_distinction _ _ (incrementation_order_thrice _) &e2) quodlibet.
            **
              match &rel' with | q | q end.
              --- match &g with | k | k end.
                  +++ leibniz &k, &q in &e2.
                      ex
                        (order_strict_distinction _ _ (incrementation_order_thrice _) &e2)
                        quodlibet.
                  +++ leibniz &q in &k.
                      modus aequans
                        (Ordered.Law.comparison.equality.reflection
                          (height (insert &compare &a &l)) (++ (++ (height &r)))),
                        &k
                        |- t.
                      leibniz &t in &t1.
                      ex &t1 quodlibet.
              --- match &g with | k | k end.
                  +++ leibniz &k, &q in &e2.
                      let proof e2' := incrementation_injectivity _ _ &e2.
                      ex
                        (order_strict_distinction _ _
                          (incrementation_order_extensivity _) &e2')
                        quodlibet.
                  +++ leibniz &k, &q in &e2.
                      let proof e2' := incrementation_injectivity _ _ &e2.
                      ex
                        (order_strict_distinction _ _ (incrementation_order_twice _) &e2')
                        quodlibet.
          ++
            simpl node in |- *.
            simpl in |- *.
            match &rel with | q | rel' end.
            **
              match &g with | k | k end.
              --- leibniz &k in |- *.
                  ipso (disjoin (refl _), _).
              --- leibniz &k in |- *.
                  leibniz &q in |- *.
                  leibniz (maximum_incrementation_left (height &r)) in |- *.
                  leibniz (Ordered.Law.maximum.idempotence (height &r)) in |- *.
                  ipso (disjoin _, (refl _)).
            **
              match &rel' with | q | q end.
              --- match &g with | k | k end.
                  +++ leibniz &k in |- *.
                      ipso (disjoin (refl _), _).
                  +++ leibniz &q in &k.
                      modus aequans
                        (Ordered.Law.comparison.equality.reflection
                          (height (insert &compare &a &l)) (++ (++ (height &r)))),
                        &k
                        |- t.
                      leibniz &t in &t1.
                      ex &t1 quodlibet.
              --- match &g with | k | k end.
                  +++ leibniz &k in |- *.
                      ipso (disjoin (refl _), _).
                  +++ leibniz &k in |- *.
                      leibniz &q in |- *.
                      leibniz (Ordered.Law.maximum.idempotence (++ (height &l))) in |- *.
                      leibniz
                        (Ordered.Law.maximum.commutativity (height &l) (++ (height &l)))
                        in |- *.
                      leibniz (maximum_incrementation_left (height &l)) in |- *.
                      ipso (disjoin (refl _), _).
    (* [a] is [b], already in the tree: nothing changes. *)
    + simpl in |- *.
      ipso (conjoin &bt, (disjoin (refl _), _)).
    (* [a] goes into the right subtree. *)
    + modus ponens &IHr, &mr |- IHr'.
      modus ponens &IHr', &br |- ih.
      match &ih with | br' g end.
      let proof mr' := insertion.preservation.measurement &compare &a &r &mr.
      lemma near
        : height &l = height (insert &compare &a &r)
          \/ height &l = ++ (height (insert &compare &a &r))
          \/ height (insert &compare &a &r) = ++ (height &l)
          \/ height &l = ++ (++ (height (insert &compare &a &r)))
          \/ height (insert &compare &a &r) = ++ (++ (height &l)).
      {
        match &rel with | q | rel' end.
        - match &g with | k | k end.
          + ipso (disjoin (trans &q, (symm &k)), _).
          + leibniz <- &q in &k.
            ipso (disjoin _, (disjoin _, (disjoin &k, _))).
        - match &rel' with | q | q end.
          + match &g with | k | k end.
            * leibniz <- &k in &q.
              ipso (disjoin _, (disjoin &q, _)).
            * ipso (disjoin (trans &q, (symm &k)), _).
          + match &g with | k | k end.
            * ipso (disjoin _, (disjoin _, (disjoin (trans &k, &q), _))).
            * leibniz &q in &k.
              ipso (disjoin _, (disjoin _, (disjoin _, (disjoin _, &k)))).
      }
      divide et impera.
      * let proof facto := balancing.balance &l &b (insert &compare &a &r) &ml &mr' &bl &br' &near.
        ipso facto.
      * leibniz &e in |- *.
        simpl balance in |- *.
        match (Nat0.Fast.equal_to (height &l) (++ (++ (height (insert &compare &a &r))))) with | | end |- t1.
        --
          modus aequans
          (Ordered.Law.comparison.equality.reflection
            (height &l) (++ (++ (height (insert &compare &a &r))))),
          &t1
          |- e1.
          match &rel with | q | rel' end.
          ++
            match &g with | k | k end.
            **
              leibniz &k in &e1.
              leibniz <- &q in &e1.
              ex (order_strict_distinction _ _ (incrementation_order_twice _) &e1) quodlibet.
            **
              leibniz &k in &e1.
              leibniz <- &q in &e1.
              ex (order_strict_distinction _ _ (incrementation_order_thrice _) &e1) quodlibet.
          ++
            match &rel' with | q | q end.
            **
              match &g with | k | k end.
              --- leibniz &k, &q in &e1.
                  let proof e1' := incrementation_injectivity _ _ &e1.
                  ex (order_strict_distinction _ _ (incrementation_order_extensivity _) &e1')
                    quodlibet.
              --- leibniz &k, &q in &e1.
                  let proof e1' := incrementation_injectivity _ _ &e1.
                  ex (order_strict_distinction _ _ (incrementation_order_twice _) &e1') quodlibet.
            **
              match &g with | k | k end.
              --- leibniz &k, &q in &e1.
                  ex (order_strict_distinction _ _ (incrementation_order_thrice _) &e1) quodlibet.
              --- leibniz &k, &q in &e1.
                  ex
                    (order_strict_distinction _ _
                      (Nat0.Fast.Law.order.strict.transitivity
                        (incrementation_order_extensivity _)
                        (incrementation_order_thrice _))
                      &e1)
                    quodlibet.
        --
          match (Nat0.Fast.equal_to (height (insert &compare &a &r)) (++ (++ (height &l)))) with | | end |- t2.
          ++
            modus aequans
              (Ordered.Law.comparison.equality.reflection
                (height (insert &compare &a &r)) (++ (++ (height &l)))),
              &t2
              |- e2.
            match &rel with | q | rel' end.
            **
              match &g with | k | k end.
              --- leibniz &k in &e2.
                  leibniz <- &q in &e2.
                  ex (order_strict_distinction _ _ (incrementation_order_twice _) &e2) quodlibet.
              --- leibniz &k in &e2.
                  let proof e2' := incrementation_injectivity _ _ &e2.
                  leibniz <- &q in &e2'.
                  ex (order_strict_distinction _ _ (incrementation_order_extensivity _) &e2')
                    quodlibet.
            **
              match &rel' with | q | q end.
              --- match &g with | k | k end.
                  +++ leibniz &k in &e2.
                      leibniz &q in &e2.
                      ex
                        (order_strict_distinction _ _ (incrementation_order_thrice _) &e2)
                        quodlibet.
                  +++ leibniz &k in &e2.
                      let proof e2' := incrementation_injectivity _ _ &e2.
                      leibniz &q in &e2'.
                      ex
                        (order_strict_distinction _ _ (incrementation_order_twice _) &e2')
                        quodlibet.
              --- match &g with | k | k end.
                  +++ leibniz &k in &e2.
                      leibniz &q in &e2.
                      let proof e2' := incrementation_injectivity _ _ &e2.
                      ex
                        (order_strict_distinction _ _
                          (incrementation_order_extensivity _) &e2')
                        quodlibet.
                  +++ leibniz &q in |- *.
                      leibniz
                        (Ordered.Law.maximum.commutativity (height &l) (++ (height &l)))
                        in |- *.
                      leibniz (maximum_incrementation_left (height &l)) in |- *.
                      leibniz <- &e2 in |- *.
                      let proof facto
                        := rotation.left.growth &l &b (insert &compare &a &r) &mr' &br' &e2.
                      ipso facto.
          ++
            simpl node in |- *.
            simpl in |- *.
            match &rel with | q | rel' end.
            **
              match &g with | k | k end.
              --- leibniz &k in |- *.
                  ipso (disjoin (refl _), _).
              --- leibniz &k in |- *.
                  leibniz &q in |- *.
                  leibniz
                    (Ordered.Law.maximum.commutativity (height &r) (++ (height &r)))
                    in |- *.
                  leibniz (maximum_incrementation_left (height &r)) in |- *.
                  leibniz (Ordered.Law.maximum.idempotence (height &r)) in |- *.
                  ipso (disjoin _, (refl _)).
            **
              match &rel' with | q | q end.
              --- match &g with | k | k end.
                  +++ leibniz &k in |- *.
                      ipso (disjoin (refl _), _).
                  +++ leibniz &k in |- *.
                      leibniz &q in |- *.
                      leibniz (Ordered.Law.maximum.idempotence (++ (height &r))) in |- *.
                      leibniz (maximum_incrementation_left (height &r)) in |- *.
                      ipso (disjoin (refl _), _).
              --- match &g with | k | k end.
                  +++ leibniz &k in |- *.
                      ipso (disjoin (refl _), _).
                  +++ leibniz &q in &k.
                      modus aequans
                        (Ordered.Law.comparison.equality.reflection
                          (height (insert &compare &a &r)) (++ (++ (height &l)))),
                        &k
                        |- t.
                      leibniz &t in &t2.
                      ex &t2 quodlibet.
Qed.

(* Tree.Avl.Law.insertion.preservation.balance *)
Theorem balance
  : forall {A : Type} (compare : A -> A -> Comparison) (a : A) (t : Avl A),
      Measured t -> Balanced t -> Balanced (insert compare a t).
Proof.
  intros A compare a t m bt.
  match (insertion.preservation.invariance &compare &a &t &m &bt) with | kept _ end.
  ipso &kept.
Qed.

End preservation. (* Tree.Avl.Law.insertion.preservation *)

(* Tree.Avl.Law.insertion.growth *)
Theorem growth
  : forall {A : Type} (compare : A -> A -> Comparison) (a : A) (t : Avl A),
      Measured t -> Balanced t ->
      height (insert compare a t) = height t \/ height (insert compare a t) = ++ (height t).
Proof.
  intros A compare a t m bt.
  match (insertion.preservation.invariance &compare &a &t &m &bt) with | _ grown end.
  ipso &grown.
Qed.

(* [test.member] and [insert] walk the same path, so the size laws read the
 * tree's shape alone and ask for no ordered tree.
 *)
Module size. (* Tree.Avl.Law.insertion.size *)

(* Tree.Avl.Law.insertion.size.growth *)
Theorem growth
  : forall {A : Type} (compare : A -> A -> Comparison) (a : A) (t : Avl A),
      test.member compare a t = false ->
      Tree.Binary.size (convert.into.tree (insert compare a t)) = ++ (Tree.Binary.size (convert.into.tree t)).
Proof.
  intros A compare a t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) n end per Tree.Avl.induction.
  - intro e.
    quod idem est.
  - intro e.
    simpl in &e.
    simpl in |- *.
    match (&compare &a &b) with | | | end |- c.
    + leibniz (balancing.size (insert &compare &a &l) &b &r) in |- *.
      simpl node in |- *.
      simpl in |- *.
      leibniz (&IHl &e) in |- *.
      mutatis mutandis in |- *.
      let x := Nat0.Fast.convert.into.nat0 (Tree.Binary.size (convert.into.tree &l)) in |- *.
      let y := Nat0.Fast.convert.into.nat0 (Tree.Binary.size (convert.into.tree &r)) in |- *.
      leibniz (Nat0.Law.incrementation.specification &x),
              (Nat0.Law.addition.associativity 1%n0 &x &y),
              <- (Nat0.Law.incrementation.specification (&x + &y)%n0) in |- *.
      quod idem est.
    + ex &e quodlibet.
    + leibniz (balancing.size &l &b (insert &compare &a &r)) in |- *.
      simpl node in |- *.
      simpl in |- *.
      leibniz (&IHr &e) in |- *.
      mutatis mutandis in |- *.
      let x := Nat0.Fast.convert.into.nat0 (Tree.Binary.size (convert.into.tree &l)) in |- *.
      let y := Nat0.Fast.convert.into.nat0 (Tree.Binary.size (convert.into.tree &r)) in |- *.
      leibniz (Nat0.Law.incrementation.specification &y),
              (Nat0.Law.addition.left.commutativity &x 1%n0 &y),
              <- (Nat0.Law.incrementation.specification (&x + &y)%n0) in |- *.
      quod idem est.
Qed.

(* Tree.Avl.Law.insertion.size.invariance *)
Theorem invariance
  : forall {A : Type} (compare : A -> A -> Comparison) (a : A) (t : Avl A),
      test.member compare a t = true ->
      Tree.Binary.size (convert.into.tree (insert compare a t)) = Tree.Binary.size (convert.into.tree t).
Proof.
  intros A compare a t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) n end per Tree.Avl.induction.
  - intro e.
    ex &e quodlibet.
  - intro e.
    simpl in &e.
    simpl in |- *.
    match (&compare &a &b) with | | | end |- c.
    + leibniz (balancing.size (insert &compare &a &l) &b &r) in |- *.
      simpl node in |- *.
      simpl in |- *.
      leibniz (&IHl &e) in |- *.
      quod idem est.
    + quod idem est.
    + leibniz (balancing.size &l &b (insert &compare &a &r)) in |- *.
      simpl node in |- *.
      simpl in |- *.
      leibniz (&IHr &e) in |- *.
      quod idem est.
Qed.

End size. (* Tree.Avl.Law.insertion.size *)

End insertion. (* Tree.Avl.Law.insertion *)

Module popping. (* Tree.Avl.Law.popping *)

Module minimum. (* Tree.Avl.Law.popping.minimum *)

Module absence. (* Tree.Avl.Law.popping.minimum.absence *)

(* Tree.Avl.Law.popping.minimum.absence.specification *)
Theorem specification
  : forall {A : Type} (t : Avl A), pop.minimum t = None <-> t = Tree.Avl.Leaf.
Proof.
  intros A t.
  divide et impera.
  - match &t with | Leaf | Node l a r h end.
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

End absence. (* Tree.Avl.Law.popping.minimum.absence *)

(* This law asks for no ordered tree: on any tree, the element taken out
 * and the tree that is left hold what the tree held.
 *)
(* Tree.Avl.Law.popping.minimum.membership *)
Theorem membership
  : forall {A : Type} (t : Avl A) (m : A) (rest : Avl A),
      pop.minimum t = Some (Product.introduction m rest) ->
      forall (b : A),
        Tree.Binary.Contains b (convert.into.tree t) <-> b = m \/ Tree.Binary.Contains b (convert.into.tree rest).
Proof.
  intros A t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) n end per Tree.Avl.induction.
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
      let proof bm := balancing.membership &l' &a &r &b.
      simpl node in &bm.
      simpl in &bm.
      let proof spec
        := &IHl &m' &l' (refl (Some (Product.introduction &m' &l'))) &b.
      divide et impera.
      * intro h.
        match &h with | inside | others end.
        --
          modus aequans &spec, &inside |- d.
          match &d with | least | kept end.
          ++ ipso (disjoin &least, _).
          ++
            modus aequans &bm, (disjoin &kept, _) |- now.
            ipso (disjoin _, &now).
        --
          modus aequans &bm, (disjoin _, &others) |- now.
          ipso (disjoin _, &now).
      * intro h.
        match &h with | least | h' end.
        --
          modus aequans &spec, (disjoin &least, _) |- inside.
          ipso (disjoin &inside, _).
        --
          modus aequans &bm, &h' |- h''.
          match &h'' with | kept | others end.
          ++
            modus aequans &spec, (disjoin _, &kept) |- inside.
            ipso (disjoin &inside, _).
          ++ ipso (disjoin _, &others).
Qed.

(* Transitivity is the one property of [lt] this law reads, so it takes
 * that alone and no comparison.
 *)
(* Tree.Avl.Law.popping.minimum.minimality *)
Theorem minimality
  : forall {A : Type} {lt : A -> A -> Prop},
      (forall (x : A) (y : A) (z : A), lt x y -> lt y z -> lt x z) ->
      forall (t : Avl A) (m : A) (rest : Avl A),
        Ordered lt t -> pop.minimum t = Some (Product.introduction m rest) ->
        Tree.Binary.All (fun (b : A) . lt m b) (convert.into.tree rest).
Proof.
  intros A lt transitive t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) h end per Tree.Avl.induction.
  - intros m rest o e.
    ex &e quodlibet.
  - intros m rest o.
    simpl Ordered in &o.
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
      let proof smaller
        := &IHl &m' &l' &lower (refl (Some (Product.introduction &m' &l'))).
      lemma inside : Tree.Binary.Contains &m' (convert.into.tree &l).
      {
        modus aequans
          (popping.minimum.membership &l &m' &l' &found &m'), (disjoin (refl &m'), _)
          |- member.
        ipso &member.
      }
      modus aequans
        (Tree.Binary.Law.quantification.all.specification (fun (b : &A) . &lt b &a) (convert.into.tree &l)),
        &below
        |- each.
      let proof ma : &lt &m' &a := &each &m' &inside.
      lemma beyond : Tree.Binary.All (fun (b : &A) . &lt &m' b) (convert.into.tree &r).
      {
        let proof facto
          := Tree.Binary.Law.quantification.all.monotonicity
              (fun (b : &A) (ab : &lt &a b) . &transitive &m' &a b &ma ab) &above.
        ipso facto.
      }
      lemma whole : Tree.Binary.All (fun (b : &A) . &lt &m' b) (convert.into.tree (node &l' &a &r)).
      {
        simpl node in |- *.
        simpl in |- *.
        ipso (conjoin &smaller, (conjoin &ma, &beyond)).
      }
      modus aequans
        (Tree.Binary.Law.quantification.all.specification
          (fun (b : &A) . &lt &m' b) (convert.into.tree (node &l' &a &r))),
        &whole
        |- every.
      lemma moved
        : forall (x : &A), Tree.Binary.Contains x (convert.into.tree (balance &l' &a &r)) -> &lt &m' x.
      {
        intros x member.
        modus aequans (balancing.membership &l' &a &r &x), &member |- there.
        ipso (&every &x &there).
      }
      modus aequans
        (Tree.Binary.Law.quantification.all.specification
          (fun (b : &A) . &lt &m' b) (convert.into.tree (balance &l' &a &r))),
        &moved
        |- done.
      ipso &done.
Qed.

Module preservation. (* Tree.Avl.Law.popping.minimum.preservation *)

(* What is left of the left subtree was in it, so it is still below [a]. *)
(* Tree.Avl.Law.popping.minimum.preservation.order *)
Theorem order
  : forall {A : Type} {lt : A -> A -> Prop},
      (forall (x : A) (y : A) (z : A), lt x y -> lt y z -> lt x z) ->
      forall (t : Avl A) (m : A) (rest : Avl A),
        Ordered lt t -> pop.minimum t = Some (Product.introduction m rest) -> Ordered lt rest.
Proof.
  intros A lt transitive t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) h end per Tree.Avl.induction.
  - intros m rest o e.
    ex &e quodlibet.
  - intros m rest o.
    simpl Ordered in &o.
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
    + match &p with | m' l' end.
      intro e.
      match (Product.Law.introduction.injectivity (Option.Law.some.injectivity &e)) with | mm nr end.
      leibniz <- &nr in |- *.
      let proof kept
        := &IHl &m' &l' &lower (refl (Some (Product.introduction &m' &l'))).
      modus aequans
        (Tree.Binary.Law.quantification.all.specification (fun (b : &A) . &lt b &a) (convert.into.tree &l)),
        &below
        |- each.
      lemma every : forall (x : &A), Tree.Binary.Contains x (convert.into.tree &l') -> &lt x &a.
      {
        intros x member.
        modus aequans (popping.minimum.membership &l &m' &l' &found &x), (disjoin _, &member)
          |- inside.
        ipso (&each &x &inside).
      }
      modus aequans
        (Tree.Binary.Law.quantification.all.specification (fun (b : &A) . &lt b &a) (convert.into.tree &l')),
        &every
        |- smaller.
      lemma on : Ordered &lt (node &l' &a &r).
      {
        simpl Ordered, node in |- *.
        simpl in |- *.
        ipso (conjoin &smaller, (conjoin &above, (conjoin &kept, &upper))).
      }
      ipso (balancing.order &transitive &l' &a &r &on).
Qed.

(* Tree.Avl.Law.popping.minimum.preservation.measurement *)
Theorem measurement
  : forall {A : Type} (t : Avl A) (m : A) (rest : Avl A),
      Measured t -> pop.minimum t = Some (Product.introduction m rest) -> Measured rest.
Proof.
  intros A t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) h end per Tree.Avl.induction.
  - intros m rest mt e.
    ex &e quodlibet.
  - intros m rest mt.
    let proof m0 := simpl &mt.
    match &m0 with | _ m' end.
    match &m' with | ml mr end.
    simpl in |- *.
    match (pop.minimum &l) with | None | Some p end |- found.
    + intro e.
      match (Product.Law.introduction.injectivity (Option.Law.some.injectivity &e)) with | am rr end.
      leibniz <- &rr in |- *.
      ipso &mr.
    + match &p with | m'' l' end.
      intro e.
      match (Product.Law.introduction.injectivity (Option.Law.some.injectivity &e)) with | mm nr end.
      leibniz <- &nr in |- *.
      let proof ml'
        := &IHl &m'' &l' &ml (refl (Some (Product.introduction &m'' &l'))).
      ipso (balancing.measurement &l' &a &r &ml' &mr).
Qed.

(* The balance of what [pop.minimum] leaves and its height are proved by one
 * induction, as for [insert]: the height bound keeps the two subtrees of
 * each rebuilt node within [balance]'s reach.
 *)
(* Tree.Avl.Law.popping.minimum.preservation.invariance *)
Lemma invariance
  : forall {A : Type} (t : Avl A) (m : A) (rest : Avl A),
      Measured t -> Balanced t -> pop.minimum t = Some (Product.introduction m rest) ->
      Balanced rest /\ (height rest = height t \/ ++ (height rest) = height t).
Proof.
  intros A t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) h end per Tree.Avl.induction.
  - intros m rest mt bt e.
    ex &e quodlibet.
  - intros m rest mt bt.
    let proof m0 := simpl &mt.
    match &m0 with | e m' end.
    match &m' with | ml mr end.
    let proof b0 := simpl &bt.
    match &b0 with | rel b' end.
    match &b' with | bl br end.
    simpl in |- *.
    match (pop.minimum &l) with | None | Some p end |- found.
    + intro e'.
      modus aequans (popping.minimum.absence.specification &l), &found |- empty.
      match (Product.Law.introduction.injectivity (Option.Law.some.injectivity &e')) with | am rr end.
      leibniz <- &rr in |- *.
      divide et impera.
      * ipso &br.
      * leibniz &e in |- *.
        leibniz &empty in |- *.
        let proof z : height (@Tree.Avl.Leaf &A) = Nat0.Fast.Zero := refl _.
        leibniz &z in |- *.
        match (Nat0.Fast.Law.maximum.identity (height &r)) with | left _ end.
        leibniz &left in |- *.
        ipso (disjoin _, (refl _)).
    + match &p with | m'' l' end.
      intro e'.
      match (Product.Law.introduction.injectivity (Option.Law.some.injectivity &e')) with | mm nr end.
      leibniz <- &nr in |- *.
      let proof ml' := popping.minimum.preservation.measurement &l &m'' &l' &ml &found.
      let proof ih
        := &IHl &m'' &l' &ml &bl (refl (Some (Product.introduction &m'' &l'))).
      match &ih with | bl' g end.
      lemma near
        : height &l' = height &r
          \/ height &l' = ++ (height &r)
          \/ height &r = ++ (height &l')
          \/ height &l' = ++ (++ (height &r))
          \/ height &r = ++ (++ (height &l')).
      {
        match &rel with | q | rel' end.
        - match &g with | k | k end.
          + ipso (disjoin (trans &k, &q), _).
          + ipso (disjoin _, (disjoin _, (disjoin (symm (trans &k, &q)), _))).
        - match &rel' with | q | q end.
          + match &g with | k | k end.
            * ipso (disjoin _, (disjoin (trans &k, &q), _)).
            * ipso (disjoin (incrementation_injectivity _ _ (trans &k, &q)), _).
          + match &g with | k | k end.
            * leibniz <- &k in &q.
              ipso (disjoin _, (disjoin _, (disjoin &q, _))).
            * leibniz (symm &k) in &q.
              ipso (disjoin _, (disjoin _, (disjoin _, (disjoin _, &q)))).
      }
      divide et impera.
      * ipso (balancing.balance &l' &a &r &ml' &mr &bl' &br &near).
      * leibniz &e in |- *.
        ipso (balancing.shrinkage.left &l' &a &r (height &l) &mr &br &rel &g).
Qed.

(* Tree.Avl.Law.popping.minimum.preservation.balance *)
Theorem balance
  : forall {A : Type} (t : Avl A) (m : A) (rest : Avl A),
      Measured t -> Balanced t -> pop.minimum t = Some (Product.introduction m rest) ->
      Balanced rest.
Proof.
  intros A t m rest mt bt e.
  match (popping.minimum.preservation.invariance &t &m &rest &mt &bt &e) with | kept _ end.
  ipso &kept.
Qed.

End preservation. (* Tree.Avl.Law.popping.minimum.preservation *)

(* Tree.Avl.Law.popping.minimum.shrinkage *)
Theorem shrinkage
  : forall {A : Type} (t : Avl A) (m : A) (rest : Avl A),
      Measured t -> Balanced t -> pop.minimum t = Some (Product.introduction m rest) ->
      height rest = height t \/ ++ (height rest) = height t.
Proof.
  intros A t m rest mt bt e.
  match (popping.minimum.preservation.invariance &t &m &rest &mt &bt &e) with | _ shrunk end.
  ipso &shrunk.
Qed.

(* Tree.Avl.Law.popping.minimum.size *)
Theorem size
  : forall {A : Type} (t : Avl A) (m : A) (rest : Avl A),
      pop.minimum t = Some (Product.introduction m rest) ->
      ++ (Tree.Binary.size (convert.into.tree rest)) = Tree.Binary.size (convert.into.tree t).
Proof.
  intros A t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) n end per Tree.Avl.induction.
  - intros m rest e.
    ex &e quodlibet.
  - intros m rest.
    simpl in |- *.
    match (pop.minimum &l) with | None | Some p end |- found.
    + intro e.
      modus aequans (popping.minimum.absence.specification &l), &found |- empty.
      match (Product.Law.introduction.injectivity (Option.Law.some.injectivity &e)) with | am rr end.
      leibniz &empty, <- &rr in |- *.
      quod idem est.
    + match &p with | m' l' end.
      intro e.
      match (Product.Law.introduction.injectivity (Option.Law.some.injectivity &e)) with | mm nr end.
      let proof spec
        := &IHl &m' &l' (refl (Some (Product.introduction &m' &l'))).
      leibniz <- &nr, (balancing.size &l' &a &r) in |- *.
      simpl node in |- *.
      simpl in |- *.
      leibniz <- &spec in |- *.
      mutatis mutandis in |- *.
      let x := Nat0.Fast.convert.into.nat0 (Tree.Binary.size (convert.into.tree &l')) in |- *.
      let y := Nat0.Fast.convert.into.nat0 (Tree.Binary.size (convert.into.tree &r)) in |- *.
      leibniz (Nat0.Law.incrementation.specification &x),
              (Nat0.Law.addition.associativity 1%n0 &x &y),
              <- (Nat0.Law.incrementation.specification (&x + &y)%n0) in |- *.
      quod idem est.
Qed.

End minimum. (* Tree.Avl.Law.popping.minimum *)

End popping. (* Tree.Avl.Law.popping *)

Module joining. (* Tree.Avl.Law.joining *)

(* Tree.Avl.Law.joining.membership *)
Theorem membership
  : forall {A : Type} (l : Avl A) (r : Avl A) (b : A),
      Tree.Binary.Contains b (convert.into.tree (join l r))
      <-> Tree.Binary.Contains b (convert.into.tree l) \/ Tree.Binary.Contains b (convert.into.tree r).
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
    let proof bm := balancing.membership &l &m &r' &b.
    simpl node in &bm.
    simpl in &bm.
    let proof spec := popping.minimum.membership &r &m &r' &found &b.
    divide et impera.
    + intro h.
      modus aequans &bm, &h |- h'.
      match &h' with | inside | rest end.
      * ipso (disjoin &inside, _).
      * ipso (disjoin _, (modus aequans &spec, &rest)).
    + intro h.
      match &h with | inside | beyond end.
      * modus aequans &bm, (disjoin &inside, _) |- now.
        ipso &now.
      * modus aequans &spec, &beyond |- rest.
        modus aequans &bm, (disjoin _, &rest) |- now.
        ipso &now.
Qed.

(* Tree.Avl.Law.joining.size *)
Theorem size
  : forall {A : Type} (l : Avl A) (r : Avl A),
      Tree.Binary.size (convert.into.tree (join l r))
      = Tree.Binary.size (convert.into.tree l) + Tree.Binary.size (convert.into.tree r).
Proof.
  intros A l r.
  simpl join in |- *.
  match (pop.minimum &r) with | None | Some p end |- found.
  - modus aequans (popping.minimum.absence.specification &r), &found |- empty.
    leibniz &empty in |- *.
    simpl in |- *.
    match (Nat0.Fast.Law.addition.identity (Tree.Binary.size (convert.into.tree &l))) with | _ ri end.
    leibniz &ri in |- *.
    quod idem est.
  - match &p with | m r' end.
    let proof spec := popping.minimum.size &r &m &r' &found.
    leibniz (balancing.size &l &m &r') in |- *.
    simpl node in |- *.
    simpl in |- *.
    leibniz <- &spec in |- *.
    mutatis mutandis in |- *.
    let x := Nat0.Fast.convert.into.nat0 (Tree.Binary.size (convert.into.tree &l)) in |- *.
    let y := Nat0.Fast.convert.into.nat0 (Tree.Binary.size (convert.into.tree &r')) in |- *.
    leibniz (Nat0.Law.incrementation.specification &y),
            (Nat0.Law.addition.left.commutativity &x 1%n0 &y),
            <- (Nat0.Law.incrementation.specification (&x + &y)%n0) in |- *.
    quod idem est.
Qed.

Module preservation. (* Tree.Avl.Law.joining.preservation *)

(* [b] stands between the two trees: every element of [l] is below it, and
 * every element of [r] above it.
 *)
(* Tree.Avl.Law.joining.preservation.order *)
Theorem order
  : forall {A : Type} {lt : A -> A -> Prop},
      (forall (x : A) (y : A) (z : A), lt x y -> lt y z -> lt x z) ->
      forall (b : A) (l : Avl A) (r : Avl A),
        Tree.Binary.All (fun (x : A) . lt x b) (convert.into.tree l) ->
        Tree.Binary.All (fun (x : A) . lt b x) (convert.into.tree r) ->
        Ordered lt l -> Ordered lt r -> Ordered lt (join l r).
Proof.
  intros A lt transitive b l r below above lower upper.
  simpl join in |- *.
  match (pop.minimum &r) with | None | Some p end |- found.
  - ipso &lower.
  - match &p with | m r' end.
    lemma inside : Tree.Binary.Contains &m (convert.into.tree &r).
    {
      modus aequans
        (popping.minimum.membership &r &m &r' &found &m), (disjoin (refl &m), _)
        |- member.
      ipso &member.
    }
    modus aequans
      (Tree.Binary.Law.quantification.all.specification (fun (x : &A) . &lt &b x) (convert.into.tree &r)),
      &above
      |- each.
    let proof bm : &lt &b &m := &each &m &inside.
    lemma smaller : Tree.Binary.All (fun (x : &A) . &lt x &m) (convert.into.tree &l).
    {
      let proof facto
        := Tree.Binary.Law.quantification.all.monotonicity
            (fun (x : &A) (xb : &lt x &b) . &transitive x &b &m xb &bm) &below.
      ipso facto.
    }
    let proof larger := popping.minimum.minimality &transitive &r &m &r' &upper &found.
    let proof kept := popping.minimum.preservation.order &transitive &r &m &r' &upper &found.
    lemma on : Ordered &lt (node &l &m &r').
    {
      simpl Ordered, node in |- *.
      simpl in |- *.
      ipso (conjoin &smaller, (conjoin &larger, (conjoin &lower, &kept))).
    }
    ipso (balancing.order &transitive &l &m &r' &on).
Qed.

(* Tree.Avl.Law.joining.preservation.measurement *)
Theorem measurement
  : forall {A : Type} (l : Avl A) (r : Avl A),
      Measured l -> Measured r -> Measured (join l r).
Proof.
  intros A l r ml mr.
  simpl join in |- *.
  match (pop.minimum &r) with | None | Some p end |- found.
  - ipso &ml.
  - match &p with | m r' end.
    let proof facto
      := balancing.measurement &l &m &r'
          &ml (popping.minimum.preservation.measurement &r &m &r' &mr &found).
    ipso facto.
Qed.

(* The two trees are within one level of each other, as the subtrees of a
 * balanced node are.
 *)
(* Tree.Avl.Law.joining.preservation.balance *)
Theorem balance
  : forall {A : Type} (l : Avl A) (r : Avl A),
      Measured l -> Measured r -> Balanced l -> Balanced r ->
      height l = height r \/ height l = ++ (height r) \/ height r = ++ (height l) ->
      Balanced (join l r).
Proof.
  intros A l r ml mr bl br rel.
  simpl join in |- *.
  match (pop.minimum &r) with | None | Some p end |- found.
  - ipso &bl.
  - match &p with | m r' end.
    let proof mr' := popping.minimum.preservation.measurement &r &m &r' &mr &found.
    let proof inv := popping.minimum.preservation.invariance &r &m &r' &mr &br &found.
    match &inv with | br' g end.
    lemma near
      : height &l = height &r'
        \/ height &l = ++ (height &r')
        \/ height &r' = ++ (height &l)
        \/ height &l = ++ (++ (height &r'))
        \/ height &r' = ++ (++ (height &l)).
    {
      match &rel with | q | rel' end.
      - match &g with | k | k end.
        + ipso (disjoin (trans &q, (symm &k)), _).
        + ipso (disjoin _, (disjoin (trans &q, (symm &k)), _)).
      - match &rel' with | q | q end.
        + match &g with | k | k end.
          * leibniz <- &k in &q.
            ipso (disjoin _, (disjoin &q, _)).
          * leibniz (symm &k) in &q.
            ipso (disjoin _, (disjoin _, (disjoin _, (disjoin &q, _)))).
        + match &g with | k | k end.
          * ipso (disjoin _, (disjoin _, (disjoin (trans &k, &q), _))).
          * ipso (disjoin (symm (incrementation_injectivity _ _ (trans &k, &q))), _).
    }
    ipso (balancing.balance &l &m &r' &ml &mr' &bl &br' &near).
Qed.

End preservation. (* Tree.Avl.Law.joining.preservation *)

End joining. (* Tree.Avl.Law.joining *)

(* Laws of [Nat0] stated for [Nat0.Fast], and facts on heights, which the
 * laws of [link] share.
 *)
(* Tree.Avl.Law.incrementation_order_discreteness *)
Local Lemma incrementation_order_discreteness
  : forall (m : Nat0.Fast) (n : Nat0.Fast), m < ++ n -> m <= n.
Proof.
  intros m n h.
  mutatis mutandis in &h |- *.
  let n' := Nat0.Fast.convert.into.nat0 &n in *.
  let m' := Nat0.Fast.convert.into.nat0 &m in *.
  leibniz
    (Nat0.Law.incrementation.specification &n'),
    (Nat0.Law.addition.commutativity (Nat0.Positive Nat.One) &n')
    in &h.
  ipso (modus aequans (Nat0.Law.order.discreteness &m' &n'), &h).
Qed.

(* Tree.Avl.Law.strict_decision *)
Local Lemma strict_decision : forall (m : Nat0.Fast) (n : Nat0.Fast), m < n \/ ~ (m < n).
Proof.
  intros m n.
  match (Nat0.Fast.compare &m &n) with | | | end |- c.
  - ipso (disjoin (modus aequans (Ordered.Law.comparison.strict.specification &m &n), &c), _).
  - let proof e := modus aequans (Ordered.Law.comparison.equality.specification &m &n), &c.
    lemma n' : ~ (&m < &n).
    {
      simpl (~ _) in |- *.
      intro g.
      leibniz &e in &g.
      ex (Ordered.Law.order.strict.irreflexivity &n &g) quodlibet.
    }
    ipso (disjoin _, &n').
  - let proof g' := modus aequans (Ordered.Law.comparison.strict.transposition.specification &m &n), &c.
    ipso (disjoin _, (Order.Partial.Strict.Law.asymmetry &n &m &g')).
Qed.

(* Tree.Avl.Law.zero_exclusion *)
Local Lemma zero_exclusion : forall (n : Nat0.Fast), ~ (++ n < 0).
Proof.
  intros n.
  simpl (~ _) in |- *.
  intro g.
  let proof z := Ordered.transitivity 0 (++ &n) 0 (incrementation_order_positivity &n) &g.
  ex (Ordered.Law.order.strict.irreflexivity 0 &z) quodlibet.
Qed.

(* What is not below [z] and not more than one above it is [z] or one above. *)
(* Tree.Avl.Law.closeness *)
Local Lemma closeness
  : forall (z : Nat0.Fast) (w : Nat0.Fast), z <= w -> ~ (++ z < w) -> w = z \/ w = ++ z.
Proof.
  intros z w le n.
  match (Nat0.Fast.compare (++ &z) &w) with | | | end |- c.
  - let proof g := modus aequans (Ordered.Law.comparison.strict.specification (++ &z) &w), &c.
    ex (&n &g) quodlibet.
  - let proof e := modus aequans (Ordered.Law.comparison.equality.specification (++ &z) &w), &c.
    ipso (disjoin _, (symm &e)).
  - let proof g
      := modus aequans (Ordered.Law.comparison.strict.transposition.specification (++ &z) &w), &c.
    let proof wz := incrementation_order_discreteness &w &z &g.
    simpl (_ <= _), Closure.Reflexive in &wz, &le.
    match &wz with | e | s end.
    + ipso (disjoin &e, _).
    + match &le with | e' | s' end.
      * ipso (disjoin (symm &e'), _).
      * ex (Order.Partial.Strict.Law.asymmetry &w &z &s &s') quodlibet.
Qed.

(* A tree more than one level above [z] whose root has the children [x] and
 * [y], equal or one apart, has a [y] no lower than [z].
 *)
(* Tree.Avl.Law.descent_bound *)
Local Lemma descent_bound
  : forall (x : Nat0.Fast) (y : Nat0.Fast) (z : Nat0.Fast),
      x = y \/ x = ++ y \/ y = ++ x -> ++ z < ++ (Nat0.Fast.max x y) -> z <= y.
Proof.
  intros x y z rel g.
  let proof g' := incrementation_order_discreteness (++ &z) (Nat0.Fast.max &x &y) &g.
  lemma zm : &z < Nat0.Fast.max &x &y.
  {
    simpl (_ <= _), Closure.Reflexive in &g'.
    match &g' with | e | s end.
    - leibniz <- &e in |- *.
      ipso (incrementation_order_extensivity &z).
    - let proof zz := incrementation_order_extensivity &z.
      ipso (Ordered.transitivity &z (++ &z) (Nat0.Fast.max &x &y) &zz &s).
  }
  simpl (_ <= _), Closure.Reflexive in |- *.
  match &rel with | e | rel' end.
  - leibniz &e, (Ordered.Law.maximum.idempotence &y) in &zm.
    ipso (disjoin _, &zm).
  - match &rel' with | e | e end.
    + leibniz &e in &zm.
      let proof m1 := maximum_incrementation_left &y.
      let proof m2 := maximum_incrementation_right &y.
      leibniz &m1 in &zm.
      ipso (incrementation_order_discreteness &z &y &zm).
    + leibniz &e in &zm.
      let proof m1 := maximum_incrementation_left &x.
      let proof m2 := maximum_incrementation_right &x.
      leibniz &m2 in &zm.
      leibniz <- &e in &zm.
      ipso (disjoin _, &zm).
Qed.

(* Heights two apart are none of equal and one apart. *)
(* Tree.Avl.Law.gap_exclusion *)
Local Lemma gap_exclusion
  : forall (m : Nat0.Fast) (n : Nat0.Fast),
      m = ++ (++ n) -> m = n \/ m = ++ n \/ n = ++ m -> Falsum.
Proof.
  intros m n e rel.
  match &rel with | f | rel' end.
  - leibniz &f in &e.
    ex (order_strict_distinction &n (++ (++ &n)) (incrementation_order_twice &n) &e) quodlibet.
  - match &rel' with | f | f end.
    + leibniz &f in &e.
      let proof e' := incrementation_injectivity &n (++ &n) &e.
      ex (order_strict_distinction &n (++ &n) (incrementation_order_extensivity &n) &e') quodlibet.
    + leibniz &f in &e.
      let proof three
        := Ordered.transitivity &m (++ &m) (++ (++ (++ &m)))
            (incrementation_order_extensivity &m) (incrementation_order_twice (++ &m)).
      ex (order_strict_distinction &m (++ (++ (++ &m))) &three &e) quodlibet.
Qed.

(* Tree.Avl.Law.node_height *)
Local Lemma node_height
  : forall {A : Type} (p : Avl A) (b : A) (q : Avl A),
      height (node p b q) = ++ (Nat0.Fast.max (height p) (height q)).
Proof.
  intros A p b q.
  quod idem est.
Qed.

(* Tree.Avl.Law.balance_as_node *)
Local Lemma balance_as_node
  : forall {A : Type} (p : Avl A) (b : A) (q : Avl A),
      height p = height q \/ height p = ++ (height q) \/ height q = ++ (height p)
      -> Tree.Avl.balance p b q = node p b q.
Proof.
  intros A p b q rel.
  simpl Tree.Avl.balance in |- *.
  match (Nat0.Fast.equal_to (height &p) (++ (++ (height &q)))) with | | end |- t1.
  - let proof e1
      := modus aequans
          (Ordered.Law.comparison.equality.reflection (height &p) (++ (++ (height &q)))), &t1.
    ex (gap_exclusion (height &p) (height &q) &e1 &rel) quodlibet.
  - match (Nat0.Fast.equal_to (height &q) (++ (++ (height &p)))) with | | end |- t2;
      try? [quod idem est].
    let proof e2
      := modus aequans
          (Ordered.Law.comparison.equality.reflection (height &q) (++ (++ (height &p)))), &t2.
    lemma flipped
      : height &q = height &p \/ height &q = ++ (height &p) \/ height &p = ++ (height &q).
    {
      match &rel with | f | rel' end.
      - ipso (disjoin (symm &f), _).
      - match &rel' with | f | f end.
        + ipso (disjoin _, (disjoin _, &f)).
        + ipso (disjoin _, (disjoin &f, _)).
    }
    ex (gap_exclusion (height &q) (height &p) &e2 &flipped) quodlibet.
Qed.

(* Tree.Avl.Law.balance_as_rotation_left *)
Local Lemma balance_as_rotation_left
  : forall {A : Type} (p : Avl A) (b : A) (q : Avl A),
      height q = ++ (++ (height p)) -> Tree.Avl.balance p b q = rotate.left p b q.
Proof.
  intros A p b q e.
  simpl Tree.Avl.balance in |- *.
  match (Nat0.Fast.equal_to (height &p) (++ (++ (height &q)))) with | | end |- t1.
  - let proof e1
      := modus aequans
          (Ordered.Law.comparison.equality.reflection (height &p) (++ (++ (height &q)))), &t1.
    let proof pq := incrementation_order_twice (height &q).
    leibniz <- &e1 in &pq.
    let proof qp := incrementation_order_twice (height &p).
    leibniz <- &e in &qp.
    ex (Order.Partial.Strict.Law.asymmetry (height &q) (height &p) &pq &qp) quodlibet.
  - match (Nat0.Fast.equal_to (height &q) (++ (++ (height &p)))) with | | end |- t2;
      try? [quod idem est].
    let proof n
      := modus aequans
          (Ordered.Law.comparison.equality.refutation (height &q) (++ (++ (height &p)))), &t2.
    ex (&n &e) quodlibet.
Qed.

(* Tree.Avl.Law.balance_as_rotation_right *)
Local Lemma balance_as_rotation_right
  : forall {A : Type} (p : Avl A) (b : A) (q : Avl A),
      height p = ++ (++ (height q)) -> Tree.Avl.balance p b q = rotate.right p b q.
Proof.
  intros A p b q e.
  simpl Tree.Avl.balance in |- *.
  match (Nat0.Fast.equal_to (height &p) (++ (++ (height &q)))) with | | end |- t1;
    try? [quod idem est].
  let proof n
    := modus aequans
        (Ordered.Law.comparison.equality.refutation (height &p) (++ (++ (height &q)))), &t1.
  ex (&n &e) quodlibet.
Qed.

(* [balance] over a [p] at most one away from [y] and a [q] at [y] or one
 * above: the result is balanced, and as high as a node over [p] and a tree
 * of height [y], or one higher.
 *)
(* Tree.Avl.Law.rebalance_right *)
Local Lemma rebalance_right
  : forall {A : Type} (p : Avl A) (b : A) (q : Avl A) (y : Nat0.Fast),
      Measured p -> Measured q -> Balanced p -> Balanced q ->
      height p = y \/ height p = ++ y \/ y = ++ (height p) ->
      height q = y \/ height q = ++ y ->
      Balanced (Tree.Avl.balance p b q)
      /\ (height (Tree.Avl.balance p b q) = ++ (Nat0.Fast.max (height p) y)
          \/ height (Tree.Avl.balance p b q) = ++ (++ (Nat0.Fast.max (height p) y))).
Proof.
  intros A p b q y mp mq bp bq rp rq.
  let proof m1 := maximum_incrementation_left (height &p).
  let proof m2 := maximum_incrementation_right (height &p).
  match &rp with | e | rp' end.
  - match &rq with | f | f end.
    + let proof rel : height &p = height &q := trans &e, (symm &f).
      let proof bal := balancing.balance &p &b &q &mp &mq &bp &bq (disjoin &rel, _).
      lemma hb : height (Tree.Avl.balance &p &b &q) = ++ (Nat0.Fast.max (height &p) &y).
      {
        leibniz
          (balance_as_node &p &b &q (disjoin &rel, _)), (node_height &p &b &q), &f
          in |- *.
        quod idem est.
      }
      ipso (conjoin &bal, (disjoin &hb, _)).
    + lemma rel : height &q = ++ (height &p).
      {
        leibniz &f, <- &e in |- *.
        quod idem est.
      }
      let proof bal
        := balancing.balance &p &b &q &mp &mq &bp &bq (disjoin _, (disjoin _, (disjoin &rel, _))).
      lemma hb : height (Tree.Avl.balance &p &b &q) = ++ (++ (Nat0.Fast.max (height &p) &y)).
      {
        leibniz
          (balance_as_node &p &b &q (disjoin _, (disjoin _, &rel))), (node_height &p &b &q)
          in |- *.
        leibniz &rel, <- &e, &m2, (Ordered.Law.maximum.idempotence (height &p)) in |- *.
        quod idem est.
      }
      ipso (conjoin &bal, (disjoin _, &hb)).
  - match &rp' with | e | e end.
    + match &rq with | f | f end.
      * lemma rel : height &p = ++ (height &q).
        {
          leibniz &e, &f in |- *.
          quod idem est.
        }
        let proof bal := balancing.balance &p &b &q &mp &mq &bp &bq (disjoin _, (disjoin &rel, _)).
        lemma hb : height (Tree.Avl.balance &p &b &q) = ++ (Nat0.Fast.max (height &p) &y).
        {
          leibniz
            (balance_as_node &p &b &q (disjoin _, (disjoin &rel, _))), (node_height &p &b &q)
            in |- *.
          leibniz &f in |- *.
          quod idem est.
        }
        ipso (conjoin &bal, (disjoin &hb, _)).
      * let proof rel : height &p = height &q := trans &e, (symm &f).
        let proof bal := balancing.balance &p &b &q &mp &mq &bp &bq (disjoin &rel, _).
        lemma hb : height (Tree.Avl.balance &p &b &q) = ++ (Nat0.Fast.max (height &p) &y).
        {
          leibniz (balance_as_node &p &b &q (disjoin &rel, _)), (node_height &p &b &q) in |- *.
          leibniz &e, &f, (Ordered.Law.maximum.idempotence (++ &y)) in |- *.
          let proof n1 := maximum_incrementation_left &y.
          let proof n2 := maximum_incrementation_right &y.
          leibniz &n1 in |- *.
          quod idem est.
        }
        ipso (conjoin &bal, (disjoin &hb, _)).
    + match &rq with | f | f end.
      * let proof rel : height &q = ++ (height &p) := trans &f, &e.
        let proof bal
          := balancing.balance &p &b &q &mp &mq &bp &bq (disjoin _, (disjoin _, (disjoin &rel, _))).
        lemma hb : height (Tree.Avl.balance &p &b &q) = ++ (Nat0.Fast.max (height &p) &y).
        {
          leibniz
            (balance_as_node &p &b &q (disjoin _, (disjoin _, &rel))), (node_height &p &b &q)
            in |- *.
          leibniz &rel, &e in |- *.
          quod idem est.
        }
        ipso (conjoin &bal, (disjoin &hb, _)).
      * let proof gap : height &q = ++ (++ (height &p))
          := trans &f, (congru Nat0.Fast.increment, &e).
        let proof bal
          := balancing.balance
              &p &b &q &mp &mq &bp &bq (disjoin _, (disjoin _, (disjoin _, (disjoin _, &gap)))).
        let proof growth := rotation.left.growth &p &b &q &mq &bq &gap.
        leibniz (balance_as_rotation_left &p &b &q &gap), &e, &m2 in |- *.
        leibniz (balance_as_rotation_left &p &b &q &gap) in &bal.
        leibniz &gap in &growth.
        ipso (conjoin &bal, &growth).
Qed.

(* The mirror of [rebalance_right], over a [q] at most one away from [y] and
 * a [p] at [y] or one above.
 *)
(* Tree.Avl.Law.rebalance_left *)
Local Lemma rebalance_left
  : forall {A : Type} (p : Avl A) (b : A) (q : Avl A) (y : Nat0.Fast),
      Measured p -> Measured q -> Balanced p -> Balanced q ->
      y = height q \/ y = ++ (height q) \/ height q = ++ y ->
      height p = y \/ height p = ++ y ->
      Balanced (Tree.Avl.balance p b q)
      /\ (height (Tree.Avl.balance p b q) = ++ (Nat0.Fast.max y (height q))
          \/ height (Tree.Avl.balance p b q) = ++ (++ (Nat0.Fast.max y (height q)))).
Proof.
  intros A p b q y mp mq bp bq rq rp.
  let proof m1 := maximum_incrementation_left (height &q).
  let proof m2 := maximum_incrementation_right (height &q).
  match &rq with | e | rq' end.
  - match &rp with | f | f end.
    + let proof rel : height &p = height &q := trans &f, &e.
      let proof bal := balancing.balance &p &b &q &mp &mq &bp &bq (disjoin &rel, _).
      lemma hb : height (Tree.Avl.balance &p &b &q) = ++ (Nat0.Fast.max &y (height &q)).
      {
        leibniz
          (balance_as_node &p &b &q (disjoin &rel, _)), (node_height &p &b &q), &f
          in |- *.
        quod idem est.
      }
      ipso (conjoin &bal, (disjoin &hb, _)).
    + lemma rel : height &p = ++ (height &q).
      {
        leibniz &f, &e in |- *.
        quod idem est.
      }
      let proof bal := balancing.balance &p &b &q &mp &mq &bp &bq (disjoin _, (disjoin &rel, _)).
      lemma hb : height (Tree.Avl.balance &p &b &q) = ++ (++ (Nat0.Fast.max &y (height &q))).
      {
        leibniz
          (balance_as_node &p &b &q (disjoin _, (disjoin &rel, _))), (node_height &p &b &q)
          in |- *.
        leibniz &rel, &e, &m1, (Ordered.Law.maximum.idempotence (height &q)) in |- *.
        quod idem est.
      }
      ipso (conjoin &bal, (disjoin _, &hb)).
  - match &rq' with | e | e end.
    + match &rp with | f | f end.
      * let proof rel : height &p = ++ (height &q) := trans &f, &e.
        let proof bal := balancing.balance &p &b &q &mp &mq &bp &bq (disjoin _, (disjoin &rel, _)).
        lemma hb : height (Tree.Avl.balance &p &b &q) = ++ (Nat0.Fast.max &y (height &q)).
        {
          leibniz
            (balance_as_node &p &b &q (disjoin _, (disjoin &rel, _))), (node_height &p &b &q)
            in |- *.
          leibniz &f in |- *.
          quod idem est.
        }
        ipso (conjoin &bal, (disjoin &hb, _)).
      * let proof gap : height &p = ++ (++ (height &q))
          := trans &f, (congru Nat0.Fast.increment, &e).
        let proof bal
          := balancing.balance
              &p &b &q &mp &mq &bp &bq (disjoin _, (disjoin _, (disjoin _, (disjoin &gap, _)))).
        let proof growth := rotation.right.growth &p &b &q &mp &bp &gap.
        leibniz (balance_as_rotation_right &p &b &q &gap), &e, &m1 in |- *.
        leibniz (balance_as_rotation_right &p &b &q &gap) in &bal.
        leibniz &gap in &growth.
        ipso (conjoin &bal, &growth).
    + match &rp with | f | f end.
      * lemma rel : height &q = ++ (height &p).
        {
          leibniz &e, &f in |- *.
          quod idem est.
        }
        let proof bal
          := balancing.balance &p &b &q &mp &mq &bp &bq (disjoin _, (disjoin _, (disjoin &rel, _))).
        lemma hb : height (Tree.Avl.balance &p &b &q) = ++ (Nat0.Fast.max &y (height &q)).
        {
          leibniz
            (balance_as_node &p &b &q (disjoin _, (disjoin _, &rel))), (node_height &p &b &q)
            in |- *.
          leibniz &f in |- *.
          quod idem est.
        }
        ipso (conjoin &bal, (disjoin &hb, _)).
      * let proof rel : height &p = height &q := trans &f, (symm &e).
        let proof bal := balancing.balance &p &b &q &mp &mq &bp &bq (disjoin &rel, _).
        lemma hb : height (Tree.Avl.balance &p &b &q) = ++ (Nat0.Fast.max &y (height &q)).
        {
          leibniz (balance_as_node &p &b &q (disjoin &rel, _)), (node_height &p &b &q) in |- *.
          leibniz &f, &e, (Ordered.Law.maximum.idempotence (++ &y)) in |- *.
          let proof n1 := maximum_incrementation_left &y.
          let proof n2 := maximum_incrementation_right &y.
          leibniz &n2 in |- *.
          quod idem est.
        }
        ipso (conjoin &bal, (disjoin &hb, _)).
Qed.

(* One step of [link.right] down a node, and its end. *)
(* Tree.Avl.Law.link_right_descent *)
Local Lemma link_right_descent
  : forall {A : Type} (ll : Avl A) (b : A) (lr : Avl A) (h : Nat0.Fast) (a : A) (r : Avl A),
      ++ (height r) < h
      -> link.right (Tree.Avl.Node ll b lr h) a r = Tree.Avl.balance ll b (link.right lr a r).
Proof.
  intros A ll b lr h a r g.
  let proof c := modus aequans (Ordered.Law.comparison.strict.specification (++ (height &r)) &h), &g.
  simpl in |- *.
  leibniz &c in |- *.
  quod idem est.
Qed.

(* Tree.Avl.Law.link_right_stop *)
Local Lemma link_right_stop
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      ~ (++ (height r) < height l) -> link.right l a r = node l a r.
Proof.
  intros A l a r n.
  match &l with | Leaf | Node ll b lr h end.
  - simpl in |- *.
    match (Nat0.Fast.compare (++ (height &r)) 0) with | | | end; quod idem est.
  - simpl in |- *.
    match (Nat0.Fast.compare (++ (height &r)) &h) with | | | end |- c; try? [quod idem est].
    let proof g
      := modus aequans (Ordered.Law.comparison.strict.specification (++ (height &r)) &h), &c.
    ex (&n &g) quodlibet.
Qed.

(* Tree.Avl.Law.link_left_descent *)
Local Lemma link_left_descent
  : forall {A : Type} (l : Avl A) (a : A) (rl : Avl A) (b : A) (rr : Avl A) (h : Nat0.Fast),
      ++ (height l) < h
      -> link.left l a (Tree.Avl.Node rl b rr h) = Tree.Avl.balance (link.left l a rl) b rr.
Proof.
  intros A l a rl b rr h g.
  let proof c := modus aequans (Ordered.Law.comparison.strict.specification (++ (height &l)) &h), &g.
  simpl in |- *.
  leibniz &c in |- *.
  quod idem est.
Qed.

(* Tree.Avl.Law.link_left_stop *)
Local Lemma link_left_stop
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      ~ (++ (height l) < height r) -> link.left l a r = node l a r.
Proof.
  intros A l a r n.
  match &r with | Leaf | Node rl b rr h end.
  - simpl in |- *.
    match (Nat0.Fast.compare (++ (height &l)) 0) with | | | end; quod idem est.
  - simpl in |- *.
    match (Nat0.Fast.compare (++ (height &l)) &h) with | | | end |- c; try? [quod idem est].
    let proof g
      := modus aequans (Ordered.Law.comparison.strict.specification (++ (height &l)) &h), &c.
    ex (&n &g) quodlibet.
Qed.

(* A node where [link.right] stops: no rotation, one level above [l]. *)
(* Tree.Avl.Law.link_base_right *)
Local Lemma link_base_right
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Balanced l -> Balanced r -> height r <= height l -> ~ (++ (height r) < height l) ->
      Balanced (node l a r)
      /\ (height (node l a r) = height l \/ height (node l a r) = ++ (height l)).
Proof.
  intros A l a r bl br le n.
  let proof rel := closeness (height &r) (height &l) &le &n.
  lemma rel3 : height &l = height &r \/ height &l = ++ (height &r) \/ height &r = ++ (height &l).
  {
    match &rel with | e | e end.
    - ipso (disjoin &e, _).
    - ipso (disjoin _, (disjoin &e, _)).
  }
  lemma hn : height (node &l &a &r) = ++ (height &l).
  {
    let proof m := modus aequans (Ordered.Law.maximum.specification (height &l) (height &r)), &le.
    leibniz (node_height &l &a &r), &m in |- *.
    quod idem est.
  }
  ipso (conjoin (conjoin &rel3, (conjoin &bl, &br)), (disjoin _, &hn)).
Qed.

(* Tree.Avl.Law.link_base_left *)
Local Lemma link_base_left
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Balanced l -> Balanced r -> height l <= height r -> ~ (++ (height l) < height r) ->
      Balanced (node l a r)
      /\ (height (node l a r) = height r \/ height (node l a r) = ++ (height r)).
Proof.
  intros A l a r bl br le n.
  let proof rel := closeness (height &l) (height &r) &le &n.
  lemma rel3 : height &l = height &r \/ height &l = ++ (height &r) \/ height &r = ++ (height &l).
  {
    match &rel with | e | e end.
    - ipso (disjoin (symm &e), _).
    - ipso (disjoin _, (disjoin _, &e)).
  }
  lemma hn : height (node &l &a &r) = ++ (height &r).
  {
    let proof m := modus aequans (Ordered.Law.maximum.specification (height &r) (height &l)), &le.
    leibniz
      (node_height &l &a &r), (Ordered.Law.maximum.commutativity (height &l) (height &r)), &m
      in |- *.
    quod idem est.
  }
  ipso (conjoin (conjoin &rel3, (conjoin &bl, &br)), (disjoin _, &hn)).
Qed.

(* Three ways of grouping one disjunction, which the membership laws of
 * [link] share.
 *)
(* Tree.Avl.Law.regrouping *)
Local Lemma regrouping
  : forall (P : Prop) (Q : Prop) (R : Prop) (S : Prop) (T : Prop),
      P \/ Q \/ (R \/ S \/ T) <-> (P \/ Q \/ R) \/ S \/ T.
Proof.
  intros P Q R S T.
  divide et impera.
  - intro d.
    match &d with | p | d' end.
    + ipso (disjoin (disjoin &p, _), _).
    + match &d' with | q | d'' end.
      * ipso (disjoin (disjoin _, (disjoin &q, _)), _).
      * match &d'' with | r | rest end.
        -- ipso (disjoin (disjoin _, (disjoin _, &r)), _).
        -- ipso (disjoin _, &rest).
  - intro d.
    match &d with | d' | rest end.
    + match &d' with | p | d'' end.
      * ipso (disjoin &p, _).
      * match &d'' with | q | r end.
        -- ipso (disjoin _, (disjoin &q, _)).
        -- ipso (disjoin _, (disjoin _, (disjoin &r, _))).
    + ipso (disjoin _, (disjoin _, (disjoin _, &rest))).
Qed.

(* Tree.Avl.Law.disjunction_last_congruence *)
Local Lemma disjunction_last_congruence
  : forall (P : Prop) (Q : Prop) (R : Prop) (R' : Prop),
      (R <-> R') -> (P \/ Q \/ R <-> P \/ Q \/ R').
Proof.
  intros P Q R R' e.
  divide et impera.
  - intro d.
    match &d with | p | d' end.
    + ipso (disjoin &p, _).
    + match &d' with | q | r end.
      * ipso (disjoin _, (disjoin &q, _)).
      * ipso (disjoin _, (disjoin _, (modus aequans &e, &r))).
  - intro d.
    match &d with | p | d' end.
    + ipso (disjoin &p, _).
    + match &d' with | q | r end.
      * ipso (disjoin _, (disjoin &q, _)).
      * ipso (disjoin _, (disjoin _, (modus aequans &e, &r))).
Qed.

(* Tree.Avl.Law.disjunction_first_congruence *)
Local Lemma disjunction_first_congruence
  : forall (P : Prop) (P' : Prop) (Q : Prop) (R : Prop),
      (P <-> P') -> (P \/ Q \/ R <-> P' \/ Q \/ R).
Proof.
  intros P P' Q R e.
  divide et impera.
  - intro d.
    match &d with | p | d' end.
    + ipso (disjoin (modus aequans &e, &p), _).
    + ipso (disjoin _, &d').
  - intro d.
    match &d with | p | d' end.
    + ipso (disjoin (modus aequans &e, &p), _).
    + ipso (disjoin _, &d').
Qed.

Module linking. (* Tree.Avl.Law.linking *)

Module right. (* Tree.Avl.Law.linking.right *)

(* Tree.Avl.Law.linking.right.membership *)
Theorem membership
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A) (c : A),
      Tree.Binary.Contains c (convert.into.tree (link.right l a r))
      <-> Tree.Binary.Contains c (convert.into.tree (node l a r)).
Proof.
  intros A l a r c.
  match &l with | Leaf | Node (ll by IHll) b (lr by IHlr) h end per Tree.Avl.induction.
  - match (strict_decision (++ (height &r)) 0) with | g | n end.
    + ex (zero_exclusion (height &r) &g) quodlibet.
    + leibniz (link_right_stop Tree.Avl.Leaf &a &r &n) in |- *.
      ipso (Biconditional.Law.reflexivity _).
  - match (strict_decision (++ (height &r)) &h) with | g | n end.
    + leibniz (link_right_descent &ll &b &lr &h &a &r &g) in |- *.
      let proof outer := balancing.membership &ll &b (link.right &lr &a &r) &c.
      let proof middle
        := disjunction_last_congruence
            (Tree.Binary.Contains &c (convert.into.tree &ll)) (&c = &b) _ _ &IHlr.
      let proof regrouped
        := regrouping
            (Tree.Binary.Contains &c (convert.into.tree &ll)) (&c = &b)
            (Tree.Binary.Contains &c (convert.into.tree &lr)) (&c = &a)
            (Tree.Binary.Contains &c (convert.into.tree &r)).
      let proof facto
        := Biconditional.Law.transitivity &outer (Biconditional.Law.transitivity &middle &regrouped).
      ipso facto.
    + leibniz (link_right_stop (Tree.Avl.Node &ll &b &lr &h) &a &r &n) in |- *.
      ipso (Biconditional.Law.reflexivity _).
Qed.

(* Tree.Avl.Law.linking.right.measurement *)
Theorem measurement
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Measured l -> Measured r -> Measured (link.right l a r).
Proof.
  intros A l a r.
  match &l with | Leaf | Node (ll by IHll) b (lr by IHlr) h end per Tree.Avl.induction.
  - intros ml mr.
    match (strict_decision (++ (height &r)) 0) with | g | n end.
    + ex (zero_exclusion (height &r) &g) quodlibet.
    + leibniz (link_right_stop Tree.Avl.Leaf &a &r &n) in |- *.
      ipso (construction.measurement Tree.Avl.Leaf &a &r &ml &mr).
  - intros ml mr.
    match (strict_decision (++ (height &r)) &h) with | g | n end.
    + leibniz (link_right_descent &ll &b &lr &h &a &r &g) in |- *.
      simpl in &ml.
      match &ml with | mh rest end.
      match &rest with | mll mlr end.
      let proof facto := balancing.measurement &ll &b (link.right &lr &a &r) &mll (&IHlr &mlr &mr).
      ipso facto.
    + leibniz (link_right_stop (Tree.Avl.Node &ll &b &lr &h) &a &r &n) in |- *.
      let proof facto := construction.measurement (Tree.Avl.Node &ll &b &lr &h) &a &r &ml &mr.
      ipso facto.
Qed.

(* [link.right] on an [l] no lower than [r] gives a balanced tree as high as
 * [l] or one higher.
 *)
(* Tree.Avl.Law.linking.right.invariance *)
Lemma invariance
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Measured l -> Measured r -> Balanced l -> Balanced r -> height r <= height l ->
      Balanced (link.right l a r)
      /\ (height (link.right l a r) = height l \/ height (link.right l a r) = ++ (height l)).
Proof.
  intros A l a r.
  match &l with | Leaf | Node (ll by IHll) b (lr by IHlr) h end per Tree.Avl.induction.
  - intros ml mr bl br le.
    match (strict_decision (++ (height &r)) 0) with | g | n end.
    + ex (zero_exclusion (height &r) &g) quodlibet.
    + leibniz (link_right_stop Tree.Avl.Leaf &a &r &n) in |- *.
      ipso (link_base_right Tree.Avl.Leaf &a &r &bl &br &le &n).
  - intros ml mr bl br le.
    match (strict_decision (++ (height &r)) &h) with | g | n end.
    + leibniz (link_right_descent &ll &b &lr &h &a &r &g) in |- *.
      simpl in &ml, &bl.
      match &ml with | mh rest end.
      match &rest with | mll mlr end.
      match &bl with | rel rest' end.
      match &rest' with | bll blr end.
      leibniz &mh in &g |- *.
      let proof zy := descent_bound (height &ll) (height &lr) (height &r) &rel &g.
      let proof inner := &IHlr &mlr &mr &blr &br &zy.
      match &inner with | bt ht end.
      let proof mt := linking.right.measurement &lr &a &r &mlr &mr.
      let proof facto
        := rebalance_right &ll &b (link.right &lr &a &r) (height &lr) &mll &mt &bll &bt &rel &ht.
      ipso facto.
    + leibniz (link_right_stop (Tree.Avl.Node &ll &b &lr &h) &a &r &n) in |- *.
      ipso (link_base_right (Tree.Avl.Node &ll &b &lr &h) &a &r &bl &br &le &n).
Qed.

(* Tree.Avl.Law.linking.right.order *)
Theorem order
  : forall {A : Type} {lt : A -> A -> Prop},
      (forall (x : A) (y : A) (z : A), lt x y -> lt y z -> lt x z) ->
      forall (l : Avl A) (a : A) (r : Avl A),
        Ordered lt (node l a r) -> Ordered lt (link.right l a r).
Proof.
  intros A lt transitive l a r.
  match &l with | Leaf | Node (ll by IHll) b (lr by IHlr) h end per Tree.Avl.induction.
  - intro o.
    match (strict_decision (++ (height &r)) 0) with | g | n end.
    + ex (zero_exclusion (height &r) &g) quodlibet.
    + leibniz (link_right_stop Tree.Avl.Leaf &a &r &n) in |- *.
      ipso &o.
  - intro o.
    match (strict_decision (++ (height &r)) &h) with | g | n end.
    + leibniz (link_right_descent &ll &b &lr &h &a &r &g) in |- *.
      simpl Tree.Avl.Ordered in &o.
      simpl in &o.
      match &o with | below rest end.
      match &below with | below_ll rest1 end.
      match &rest1 with | ba below_lr end.
      match &rest with | above rest2 end.
      match &rest2 with | ol orr end.
      match &ol with | ll_b rest3 end.
      match &rest3 with | b_lr rest4 end.
      match &rest4 with | oll olr end.
      lemma inner : Ordered &lt (node &lr &a &r).
      {
        ipso (conjoin &below_lr, (conjoin &above, (conjoin &olr, &orr))).
      }
      let proof ot := &IHlr &inner.
      modus aequans (Tree.Binary.Law.quantification.all.specification _ _), &b_lr |- b_lr'.
      modus aequans (Tree.Binary.Law.quantification.all.specification _ _), &above |- above'.
      lemma after
        : forall (c : &A),
            Tree.Binary.Contains c (convert.into.tree (link.right &lr &a &r)) -> &lt &b c.
      {
        intros c m.
        modus aequans (linking.right.membership &lr &a &r &c), &m |- m'.
        simpl in &m'.
        match &m' with | mlr | m'' end.
        - ipso (&b_lr' &c &mlr).
        - match &m'' with | e | mr end.
          + leibniz &e in |- *.
            ipso &ba.
          + ipso (&transitive &b &a &c &ba (&above' &c &mr)).
      }
      let proof after' := modus aequans (Tree.Binary.Law.quantification.all.specification _ _), &after.
      let proof facto
        := balancing.order
            &transitive &ll &b (link.right &lr &a &r)
            (conjoin &ll_b, (conjoin &after', (conjoin &oll, &ot))).
      ipso facto.
    + leibniz (link_right_stop (Tree.Avl.Node &ll &b &lr &h) &a &r &n) in |- *.
      ipso &o.
Qed.

End right. (* Tree.Avl.Law.linking.right *)

Module left. (* Tree.Avl.Law.linking.left *)

(* Tree.Avl.Law.linking.left.membership *)
Theorem membership
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A) (c : A),
      Tree.Binary.Contains c (convert.into.tree (link.left l a r))
      <-> Tree.Binary.Contains c (convert.into.tree (node l a r)).
Proof.
  intros A l a r c.
  match &r with | Leaf | Node (rl by IHrl) b (rr by IHrr) h end per Tree.Avl.induction.
  - match (strict_decision (++ (height &l)) 0) with | g | n end.
    + ex (zero_exclusion (height &l) &g) quodlibet.
    + leibniz (link_left_stop &l &a Tree.Avl.Leaf &n) in |- *.
      ipso (Biconditional.Law.reflexivity _).
  - match (strict_decision (++ (height &l)) &h) with | g | n end.
    + leibniz (link_left_descent &l &a &rl &b &rr &h &g) in |- *.
      let proof outer := balancing.membership (link.left &l &a &rl) &b &rr &c.
      let proof middle
        := disjunction_first_congruence
            _ _ (&c = &b) (Tree.Binary.Contains &c (convert.into.tree &rr)) &IHrl.
      let proof regrouped
        := Biconditional.Law.symmetry
            (regrouping
              (Tree.Binary.Contains &c (convert.into.tree &l)) (&c = &a)
              (Tree.Binary.Contains &c (convert.into.tree &rl)) (&c = &b)
              (Tree.Binary.Contains &c (convert.into.tree &rr))).
      let proof facto
        := Biconditional.Law.transitivity &outer (Biconditional.Law.transitivity &middle &regrouped).
      ipso facto.
    + leibniz (link_left_stop &l &a (Tree.Avl.Node &rl &b &rr &h) &n) in |- *.
      ipso (Biconditional.Law.reflexivity _).
Qed.

(* Tree.Avl.Law.linking.left.measurement *)
Theorem measurement
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Measured l -> Measured r -> Measured (link.left l a r).
Proof.
  intros A l a r.
  match &r with | Leaf | Node (rl by IHrl) b (rr by IHrr) h end per Tree.Avl.induction.
  - intros ml mr.
    match (strict_decision (++ (height &l)) 0) with | g | n end.
    + ex (zero_exclusion (height &l) &g) quodlibet.
    + leibniz (link_left_stop &l &a Tree.Avl.Leaf &n) in |- *.
      ipso (construction.measurement &l &a Tree.Avl.Leaf &ml &mr).
  - intros ml mr.
    match (strict_decision (++ (height &l)) &h) with | g | n end.
    + leibniz (link_left_descent &l &a &rl &b &rr &h &g) in |- *.
      simpl in &mr.
      match &mr with | mh rest end.
      match &rest with | mrl mrr end.
      let proof facto := balancing.measurement (link.left &l &a &rl) &b &rr (&IHrl &ml &mrl) &mrr.
      ipso facto.
    + leibniz (link_left_stop &l &a (Tree.Avl.Node &rl &b &rr &h) &n) in |- *.
      let proof facto := construction.measurement &l &a (Tree.Avl.Node &rl &b &rr &h) &ml &mr.
      ipso facto.
Qed.

(* The mirror of [linking.right.invariance], on an [r] no lower than [l]. *)
(* Tree.Avl.Law.linking.left.invariance *)
Lemma invariance
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Measured l -> Measured r -> Balanced l -> Balanced r -> height l <= height r ->
      Balanced (link.left l a r)
      /\ (height (link.left l a r) = height r \/ height (link.left l a r) = ++ (height r)).
Proof.
  intros A l a r.
  match &r with | Leaf | Node (rl by IHrl) b (rr by IHrr) h end per Tree.Avl.induction.
  - intros ml mr bl br le.
    match (strict_decision (++ (height &l)) 0) with | g | n end.
    + ex (zero_exclusion (height &l) &g) quodlibet.
    + leibniz (link_left_stop &l &a Tree.Avl.Leaf &n) in |- *.
      ipso (link_base_left &l &a Tree.Avl.Leaf &bl &br &le &n).
  - intros ml mr bl br le.
    match (strict_decision (++ (height &l)) &h) with | g | n end.
    + leibniz (link_left_descent &l &a &rl &b &rr &h &g) in |- *.
      simpl in &mr, &br.
      match &mr with | mh rest end.
      match &rest with | mrl mrr end.
      match &br with | rel rest' end.
      match &rest' with | brl brr end.
      leibniz &mh, (Ordered.Law.maximum.commutativity (height &rl) (height &rr)) in &g.
      lemma flipped
        : height &rr = height &rl \/ height &rr = ++ (height &rl) \/ height &rl = ++ (height &rr).
      {
        match &rel with | e | rel' end.
        - ipso (disjoin (symm &e), _).
        - match &rel' with | e | e end.
          + ipso (disjoin _, (disjoin _, &e)).
          + ipso (disjoin _, (disjoin &e, _)).
      }
      let proof zy := descent_bound (height &rr) (height &rl) (height &l) &flipped &g.
      let proof inner := &IHrl &ml &mrl &bl &brl &zy.
      match &inner with | bt ht end.
      let proof mt := linking.left.measurement &l &a &rl &ml &mrl.
      leibniz &mh in |- *.
      let proof facto
        := rebalance_left (link.left &l &a &rl) &b &rr (height &rl) &mt &mrr &bt &brr &rel &ht.
      ipso facto.
    + leibniz (link_left_stop &l &a (Tree.Avl.Node &rl &b &rr &h) &n) in |- *.
      ipso (link_base_left &l &a (Tree.Avl.Node &rl &b &rr &h) &bl &br &le &n).
Qed.

(* Tree.Avl.Law.linking.left.order *)
Theorem order
  : forall {A : Type} {lt : A -> A -> Prop},
      (forall (x : A) (y : A) (z : A), lt x y -> lt y z -> lt x z) ->
      forall (l : Avl A) (a : A) (r : Avl A),
        Ordered lt (node l a r) -> Ordered lt (link.left l a r).
Proof.
  intros A lt transitive l a r.
  match &r with | Leaf | Node (rl by IHrl) b (rr by IHrr) h end per Tree.Avl.induction.
  - intro o.
    match (strict_decision (++ (height &l)) 0) with | g | n end.
    + ex (zero_exclusion (height &l) &g) quodlibet.
    + leibniz (link_left_stop &l &a Tree.Avl.Leaf &n) in |- *.
      ipso &o.
  - intro o.
    match (strict_decision (++ (height &l)) &h) with | g | n end.
    + leibniz (link_left_descent &l &a &rl &b &rr &h &g) in |- *.
      simpl Tree.Avl.Ordered in &o.
      simpl in &o.
      match &o with | below rest end.
      match &rest with | above rest1 end.
      match &above with | above_rl rest2 end.
      match &rest2 with | ab above_rr end.
      match &rest1 with | ol orr end.
      match &orr with | rl_b rest3 end.
      match &rest3 with | b_rr rest4 end.
      match &rest4 with | orl orr' end.
      lemma inner : Ordered &lt (node &l &a &rl).
      {
        ipso (conjoin &below, (conjoin &above_rl, (conjoin &ol, &orl))).
      }
      let proof ot := &IHrl &inner.
      modus aequans (Tree.Binary.Law.quantification.all.specification _ _), &rl_b |- rl_b'.
      modus aequans (Tree.Binary.Law.quantification.all.specification _ _), &below |- below'.
      lemma before
        : forall (c : &A),
            Tree.Binary.Contains c (convert.into.tree (link.left &l &a &rl)) -> &lt c &b.
      {
        intros c m.
        modus aequans (linking.left.membership &l &a &rl &c), &m |- m'.
        simpl in &m'.
        match &m' with | ml | m'' end.
        - ipso (&transitive &c &a &b (&below' &c &ml) &ab).
        - match &m'' with | e | mrl end.
          + leibniz &e in |- *.
            ipso &ab.
          + ipso (&rl_b' &c &mrl).
      }
      let proof before'
        := modus aequans (Tree.Binary.Law.quantification.all.specification _ _), &before.
      let proof facto
        := balancing.order
            &transitive (link.left &l &a &rl) &b &rr
            (conjoin &before', (conjoin &b_rr, (conjoin &ot, &orr'))).
      ipso facto.
    + leibniz (link_left_stop &l &a (Tree.Avl.Node &rl &b &rr &h) &n) in |- *.
      ipso &o.
Qed.

End left. (* Tree.Avl.Law.linking.left *)

(* [link] is [link.left] or [link.right] by the heights, each of whose
 * results is balanced and as high as the higher input or one higher.
 *)
(* Tree.Avl.Law.linking.link_invariance *)
Local Lemma link_invariance
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Measured l -> Measured r -> Balanced l -> Balanced r ->
      Balanced (link l a r)
      /\ (height (link l a r) = Nat0.Fast.max (height l) (height r)
          \/ height (link l a r) = ++ (Nat0.Fast.max (height l) (height r))).
Proof.
  intros A l a r ml mr bl br.
  simpl link in |- *.
  match (Nat0.Fast.compare (height &l) (height &r)) with | | | end |- c.
  - let proof g
      := modus aequans (Ordered.Law.comparison.strict.specification (height &l) (height &r)), &c.
    lemma le : height &l <= height &r.
    {
      simpl (_ <= _), Closure.Reflexive in |- *.
      ipso (disjoin _, &g).
    }
    let proof m := modus aequans (Ordered.Law.maximum.specification (height &r) (height &l)), &le.
    leibniz (Ordered.Law.maximum.commutativity (height &l) (height &r)), &m in |- *.
    ipso (linking.left.invariance &l &a &r &ml &mr &bl &br &le).
  - let proof e
      := modus aequans (Ordered.Law.comparison.equality.specification (height &l) (height &r)), &c.
    lemma le : height &r <= height &l.
    {
      simpl (_ <= _), Closure.Reflexive in |- *.
      ipso (disjoin (symm &e), _).
    }
    let proof m := modus aequans (Ordered.Law.maximum.specification (height &l) (height &r)), &le.
    leibniz &m in |- *.
    ipso (linking.right.invariance &l &a &r &ml &mr &bl &br &le).
  - let proof g
      := modus aequans
          (Ordered.Law.comparison.strict.transposition.specification (height &l) (height &r)), &c.
    lemma le : height &r <= height &l.
    {
      simpl (_ <= _), Closure.Reflexive in |- *.
      ipso (disjoin _, &g).
    }
    let proof m := modus aequans (Ordered.Law.maximum.specification (height &l) (height &r)), &le.
    leibniz &m in |- *.
    ipso (linking.right.invariance &l &a &r &ml &mr &bl &br &le).
Qed.

(* Tree.Avl.Law.linking.membership *)
Theorem membership
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A) (c : A),
      Tree.Binary.Contains c (convert.into.tree (link l a r))
      <-> Tree.Binary.Contains c (convert.into.tree (node l a r)).
Proof.
  intros A l a r c.
  simpl link in |- *.
  match (Nat0.Fast.compare (height &l) (height &r)) with | | | end.
  - ipso (linking.left.membership &l &a &r &c).
  - ipso (linking.right.membership &l &a &r &c).
  - ipso (linking.right.membership &l &a &r &c).
Qed.

Module preservation. (* Tree.Avl.Law.linking.preservation *)

(* Tree.Avl.Law.linking.preservation.order *)
Theorem order
  : forall {A : Type} {lt : A -> A -> Prop},
      (forall (x : A) (y : A) (z : A), lt x y -> lt y z -> lt x z) ->
      forall (l : Avl A) (a : A) (r : Avl A),
        Ordered lt (node l a r) -> Ordered lt (link l a r).
Proof.
  intros A lt transitive l a r o.
  simpl link in |- *.
  match (Nat0.Fast.compare (height &l) (height &r)) with | | | end.
  - ipso (linking.left.order &transitive &l &a &r &o).
  - ipso (linking.right.order &transitive &l &a &r &o).
  - ipso (linking.right.order &transitive &l &a &r &o).
Qed.

(* Tree.Avl.Law.linking.preservation.measurement *)
Theorem measurement
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Measured l -> Measured r -> Measured (link l a r).
Proof.
  intros A l a r ml mr.
  simpl link in |- *.
  match (Nat0.Fast.compare (height &l) (height &r)) with | | | end.
  - ipso (linking.left.measurement &l &a &r &ml &mr).
  - ipso (linking.right.measurement &l &a &r &ml &mr).
  - ipso (linking.right.measurement &l &a &r &ml &mr).
Qed.

(* Tree.Avl.Law.linking.preservation.balance *)
Theorem balance
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Measured l -> Measured r -> Balanced l -> Balanced r -> Balanced (link l a r).
Proof.
  intros A l a r ml mr bl br.
  match (linking.link_invariance &l &a &r &ml &mr &bl &br) with | bal h end.
  ipso &bal.
Qed.

End preservation. (* Tree.Avl.Law.linking.preservation *)

(* As high as the higher of [l] and [r], or one higher. *)
(* Tree.Avl.Law.linking.height *)
Theorem height
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Measured l -> Measured r -> Balanced l -> Balanced r ->
      height (link l a r) = Nat0.Fast.max (height l) (height r)
      \/ height (link l a r) = ++ (Nat0.Fast.max (height l) (height r)).
Proof.
  intros A l a r ml mr bl br.
  match (linking.link_invariance &l &a &r &ml &mr &bl &br) with | bal h end.
  ipso &h.
Qed.

End linking. (* Tree.Avl.Law.linking *)

Module removal. (* Tree.Avl.Law.removal *)

(* Tree.Avl.Law.removal.membership *)
Theorem membership
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
      Ordered.T compare lt ->
      forall (a : A) (b : A) (t : Avl A),
        Ordered lt t ->
        (Tree.Binary.Contains b (convert.into.tree (remove compare a t))
          <-> Tree.Binary.Contains b (convert.into.tree t) /\ ~ (b = a)).
Proof.
  intros A compare lt C a b t.
  match &t with | Leaf | Node (l by IHl) c (r by IHr) n end per Tree.Avl.induction.
  - intro o.
    simpl in |- *.
    divide et impera.
    + intro f.
      ex &f quodlibet.
    + intro h.
      match &h with | f differs end.
      ex &f quodlibet.
  - intro o.
    simpl Ordered in &o.
    simpl in &o.
    match &o with | below o1 end.
    match &o1 with | above o2 end.
    match &o2 with | lower upper end.
    modus ponens &IHl, &lower |- left.
    modus ponens &IHr, &upper |- right.
    modus aequans
      (Tree.Binary.Law.quantification.all.specification (fun (x : &A) . &lt x &c) (convert.into.tree &l)),
      &below
      |- under.
    modus aequans
      (Tree.Binary.Law.quantification.all.specification (fun (x : &A) . &lt &c x) (convert.into.tree &r)),
      &above
      |- over.
    simpl in |- *.
    match (&compare &a &c) with | | | end |- k.
    (* [a] is below [c]: it is removed from the left subtree. *)
    + modus aequans (Ordered.Law.comparison.strict.specification &a &c), &k |- ac.
      let proof bm := balancing.membership (remove &compare &a &l) &c &r &b.
      simpl node in &bm.
      simpl in &bm.
      lemma shift
        : (Tree.Binary.Contains &b (convert.into.tree (remove &compare &a &l))
            \/ &b = &c
            \/ Tree.Binary.Contains &b (convert.into.tree &r))
          <-> (Tree.Binary.Contains &b (convert.into.tree &l)
                \/ &b = &c
                \/ Tree.Binary.Contains &b (convert.into.tree &r))
              /\ ~ (&b = &a).
      {
        divide et impera.
        - intro h.
          match &h with | m | h' end.
          + modus aequans &left, &m |- both.
            match &both with | inside differs end.
            ipso (conjoin (disjoin &inside, _), &differs).
          + match &h' with | e | m end.
            * lemma differs : ~ (&b = &a).
              {
                simpl (~ _) in |- *.
                intro ba.
                leibniz <- &ba in &ac.
                leibniz &e in &ac.
                ex (Ordered.Law.order.strict.irreflexivity &c &ac) quodlibet.
              }
              ipso (conjoin (disjoin _, (disjoin &e, _)), &differs).
            * lemma differs : ~ (&b = &a).
              {
                simpl (~ _) in |- *.
                intro ba.
                let proof cb : &lt &c &b := &over &b &m.
                leibniz &ba in &cb.
                ex (Order.Partial.Strict.Law.asymmetry &a &c &ac &cb) quodlibet.
              }
              ipso (conjoin (disjoin _, (disjoin _, &m)), &differs).
        - intro h.
          match &h with | present differs end.
          match &present with | m | rest end.
          + modus aequans &left, (conjoin &m, &differs) |- kept.
            ipso (disjoin &kept, _).
          + ipso (disjoin _, &rest).
      }
      ipso (Biconditional.Law.transitivity &bm &shift).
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
      let proof bm := balancing.membership &l &c (remove &compare &a &r) &b.
      simpl node in &bm.
      simpl in &bm.
      lemma shift
        : (Tree.Binary.Contains &b (convert.into.tree &l)
            \/ &b = &c
            \/ Tree.Binary.Contains &b (convert.into.tree (remove &compare &a &r)))
          <-> (Tree.Binary.Contains &b (convert.into.tree &l)
                \/ &b = &c
                \/ Tree.Binary.Contains &b (convert.into.tree &r))
              /\ ~ (&b = &a).
      {
        divide et impera.
        - intro h.
          match &h with | m | h' end.
          + lemma differs : ~ (&b = &a).
            {
              simpl (~ _) in |- *.
              intro ba.
              let proof bc : &lt &b &c := &under &b &m.
              leibniz &ba in &bc.
              ex (Order.Partial.Strict.Law.asymmetry &a &c &bc &ca) quodlibet.
            }
            ipso (conjoin (disjoin &m, _), &differs).
          + match &h' with | e | m end.
            * lemma differs : ~ (&b = &a).
              {
                simpl (~ _) in |- *.
                intro ba.
                leibniz <- &ba in &ca.
                leibniz &e in &ca.
                ex (Ordered.Law.order.strict.irreflexivity &c &ca) quodlibet.
              }
              ipso (conjoin (disjoin _, (disjoin &e, _)), &differs).
            * modus aequans &right, &m |- both.
              match &both with | inside differs end.
              ipso (conjoin (disjoin _, (disjoin _, &inside)), &differs).
        - intro h.
          match &h with | present differs end.
          match &present with | m | rest end.
          + ipso (disjoin &m, _).
          + match &rest with | e | m end.
            * ipso (disjoin _, (disjoin &e, _)).
            * modus aequans &right, (conjoin &m, &differs) |- kept.
              ipso (disjoin _, (disjoin _, &kept)).
      }
      ipso (Biconditional.Law.transitivity &bm &shift).
Qed.

Module preservation. (* Tree.Avl.Law.removal.preservation *)

(* Tree.Avl.Law.removal.preservation.order *)
Theorem order
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
      Ordered.T compare lt ->
      forall (a : A) (t : Avl A), Ordered lt t -> Ordered lt (remove compare a t).
Proof.
  intros A compare lt C a t.
  match &t with | Leaf | Node (l by IHl) c (r by IHr) n end per Tree.Avl.induction.
  - intro o.
    ipso I.
  - intro o.
    simpl Ordered in &o.
    let proof o0 := simpl &o.
    match &o0 with | below o1 end.
    match &o1 with | above o2 end.
    match &o2 with | lower upper end.
    simpl in |- *.
    match (&compare &a &c) with | | | end |- k.
    (* What is left of the left subtree was in it, so it is still below [c]. *)
    + modus ponens &IHl, &lower |- kept.
      modus aequans
        (Tree.Binary.Law.quantification.all.specification (fun (x : &A) . &lt x &c) (convert.into.tree &l)),
        &below
        |- under.
      lemma every
        : forall (x : &A), Tree.Binary.Contains x (convert.into.tree (remove &compare &a &l)) -> &lt x &c.
      {
        intros x member.
        modus aequans (removal.membership &C &a &x &l &lower), &member |- both.
        match &both with | inside differs end.
        ipso (&under &x &inside).
      }
      modus aequans
        (Tree.Binary.Law.quantification.all.specification
          (fun (x : &A) . &lt x &c) (convert.into.tree (remove &compare &a &l))),
        &every
        |- smaller.
      lemma on : Ordered &lt (node (remove &compare &a &l) &c &r).
      {
        simpl Ordered, node in |- *.
        simpl in |- *.
        ipso (conjoin &smaller, (conjoin &above, (conjoin &kept, &upper))).
      }
      let proof facto
        := balancing.order
            (fun (x : &A) (y : &A) (z : &A) . Ordered.transitivity x y z)
            (remove &compare &a &l) &c &r &on.
      ipso facto.
    + let proof facto
        := joining.preservation.order
            (fun (x : &A) (y : &A) (z : &A) . Ordered.transitivity x y z)
            &c &l &r &below &above &lower &upper.
      ipso facto.
    (* What is left of the right subtree was in it, so it is still above [c]. *)
    + modus ponens &IHr, &upper |- kept.
      modus aequans
        (Tree.Binary.Law.quantification.all.specification (fun (x : &A) . &lt &c x) (convert.into.tree &r)),
        &above
        |- over.
      lemma every
        : forall (x : &A), Tree.Binary.Contains x (convert.into.tree (remove &compare &a &r)) -> &lt &c x.
      {
        intros x member.
        modus aequans (removal.membership &C &a &x &r &upper), &member |- both.
        match &both with | inside differs end.
        ipso (&over &x &inside).
      }
      modus aequans
        (Tree.Binary.Law.quantification.all.specification
          (fun (x : &A) . &lt &c x) (convert.into.tree (remove &compare &a &r))),
        &every
        |- larger.
      lemma on : Ordered &lt (node &l &c (remove &compare &a &r)).
      {
        simpl Ordered, node in |- *.
        simpl in |- *.
        ipso (conjoin &below, (conjoin &larger, (conjoin &lower, &kept))).
      }
      let proof facto
        := balancing.order
            (fun (x : &A) (y : &A) (z : &A) . Ordered.transitivity x y z)
            &l &c (remove &compare &a &r) &on.
      ipso facto.
Qed.

(* Tree.Avl.Law.removal.preservation.measurement *)
Theorem measurement
  : forall {A : Type} (compare : A -> A -> Comparison) (a : A) (t : Avl A),
      Measured t -> Measured (remove compare a t).
Proof.
  intros A compare a t.
  match &t with | Leaf | Node (l by IHl) c (r by IHr) n end per Tree.Avl.induction.
  - intro m.
    ipso I.
  - intro m.
    let proof m0 := simpl &m.
    match &m0 with | _ m' end.
    match &m' with | ml mr end.
    simpl in |- *.
    match (&compare &a &c) with | | | end |- k.
    + modus ponens &IHl, &ml |- ml'.
      ipso (balancing.measurement (remove &compare &a &l) &c &r &ml' &mr).
    + ipso (joining.preservation.measurement &l &r &ml &mr).
    + modus ponens &IHr, &mr |- mr'.
      ipso (balancing.measurement &l &c (remove &compare &a &r) &ml &mr').
Qed.

(* The balance of [remove compare a t] and its height are proved by one
 * induction, as for [insert]: the height bound keeps the two subtrees of
 * each rebuilt node within [balance]'s reach.
 *)
(* Tree.Avl.Law.removal.preservation.invariance *)
Lemma invariance
  : forall {A : Type} (compare : A -> A -> Comparison) (a : A) (t : Avl A),
      Measured t -> Balanced t ->
        Balanced (remove compare a t)
        /\ (height (remove compare a t) = height t \/ ++ (height (remove compare a t)) = height t).
Proof.
  intros A compare a t.
  match &t with | Leaf | Node (l by IHl) c (r by IHr) h end per Tree.Avl.induction.
  - intros mt bt.
    ipso (conjoin I, (disjoin (refl _), _)).
  - intros mt bt.
    let proof m0 := simpl &mt.
    match &m0 with | e m' end.
    match &m' with | ml mr end.
    let proof b0 := simpl &bt.
    match &b0 with | rel b' end.
    match &b' with | bl br end.
    simpl in |- *.
    match (&compare &a &c) with | | | end |- k.
    (* [a] is removed from the left subtree. *)
    + modus ponens &IHl, &ml |- IHl'.
      modus ponens &IHl', &bl |- ih.
      match &ih with | bl' g end.
      let proof ml' := removal.preservation.measurement &compare &a &l &ml.
      lemma near
        : height (remove &compare &a &l) = height &r
          \/ height (remove &compare &a &l) = ++ (height &r)
          \/ height &r = ++ (height (remove &compare &a &l))
          \/ height (remove &compare &a &l) = ++ (++ (height &r))
          \/ height &r = ++ (++ (height (remove &compare &a &l))).
      {
        match &rel with | q | rel' end.
        - match &g with | k' | k' end.
          + ipso (disjoin (trans &k', &q), _).
          + ipso (disjoin _, (disjoin _, (disjoin (symm (trans &k', &q)), _))).
        - match &rel' with | q | q end.
          + match &g with | k' | k' end.
            * ipso (disjoin _, (disjoin (trans &k', &q), _)).
            * ipso (disjoin (incrementation_injectivity _ _ (trans &k', &q)), _).
          + match &g with | k' | k' end.
            * leibniz <- &k' in &q.
              ipso (disjoin _, (disjoin _, (disjoin &q, _))).
            * leibniz (symm &k') in &q.
              ipso (disjoin _, (disjoin _, (disjoin _, (disjoin _, &q)))).
      }
      divide et impera.
      * let proof facto := balancing.balance (remove &compare &a &l) &c &r &ml' &mr &bl' &br &near.
        ipso facto.
      * leibniz &e in |- *.
        let proof facto
          := balancing.shrinkage.left (remove &compare &a &l) &c &r (height &l) &mr &br &rel &g.
        ipso facto.
    (* [a] is [c]: the node goes, and its two subtrees are joined. *)
    + divide et impera.
      * ipso (joining.preservation.balance &l &r &ml &mr &bl &br &rel).
      * leibniz &e in |- *.
        simpl join in |- *.
        match (pop.minimum &r) with | None | Some p end |- found.
        --
          modus aequans (popping.minimum.absence.specification &r), &found |- empty.
          leibniz &empty in |- *.
          let proof z : height (@Tree.Avl.Leaf &A) = Nat0.Fast.Zero := refl _.
          leibniz &z in |- *.
          match (Nat0.Fast.Law.maximum.identity (height &l)) with | _ right end.
          leibniz &right in |- *.
          ipso (disjoin _, (refl _)).
        --
          match &p with | m r' end.
          let proof inv := popping.minimum.preservation.invariance &r &m &r' &mr &br &found.
          match &inv with | br' g end.
          let proof facto := balancing.shrinkage.right &l &m &r' (height &r) &ml &bl &rel &g.
          ipso facto.
    (* [a] is removed from the right subtree. *)
    + modus ponens &IHr, &mr |- IHr'.
      modus ponens &IHr', &br |- ih.
      match &ih with | br' g end.
      let proof mr' := removal.preservation.measurement &compare &a &r &mr.
      lemma near
        : height &l = height (remove &compare &a &r)
          \/ height &l = ++ (height (remove &compare &a &r))
          \/ height (remove &compare &a &r) = ++ (height &l)
          \/ height &l = ++ (++ (height (remove &compare &a &r)))
          \/ height (remove &compare &a &r) = ++ (++ (height &l)).
      {
        match &rel with | q | rel' end.
        - match &g with | k' | k' end.
          + ipso (disjoin (trans &q, (symm &k')), _).
          + ipso (disjoin _, (disjoin (trans &q, (symm &k')), _)).
        - match &rel' with | q | q end.
          + match &g with | k' | k' end.
            * leibniz <- &k' in &q.
              ipso (disjoin _, (disjoin &q, _)).
            * leibniz (symm &k') in &q.
              ipso (disjoin _, (disjoin _, (disjoin _, (disjoin &q, _)))).
          + match &g with | k' | k' end.
            * ipso (disjoin _, (disjoin _, (disjoin (trans &k', &q), _))).
            * ipso (disjoin (symm (incrementation_injectivity _ _ (trans &k', &q))), _).
      }
      divide et impera.
      * let proof facto := balancing.balance &l &c (remove &compare &a &r) &ml &mr' &bl &br' &near.
        ipso facto.
      * leibniz &e in |- *.
        let proof facto
          := balancing.shrinkage.right &l &c (remove &compare &a &r) (height &r) &ml &bl &rel &g.
        ipso facto.
Qed.

(* Tree.Avl.Law.removal.preservation.balance *)
Theorem balance
  : forall {A : Type} (compare : A -> A -> Comparison) (a : A) (t : Avl A),
      Measured t -> Balanced t -> Balanced (remove compare a t).
Proof.
  intros A compare a t m bt.
  match (removal.preservation.invariance &compare &a &t &m &bt) with | kept _ end.
  ipso &kept.
Qed.

End preservation. (* Tree.Avl.Law.removal.preservation *)

(* Tree.Avl.Law.removal.shrinkage *)
Theorem shrinkage
  : forall {A : Type} (compare : A -> A -> Comparison) (a : A) (t : Avl A),
      Measured t -> Balanced t ->
      height (remove compare a t) = height t \/ ++ (height (remove compare a t)) = height t.
Proof.
  intros A compare a t m bt.
  match (removal.preservation.invariance &compare &a &t &m &bt) with | _ shrunk end.
  ipso &shrunk.
Qed.

(* [test.member] and [remove] walk the same path, so the size laws read the
 * tree's shape alone and ask for no ordered tree.
 *)
Module size. (* Tree.Avl.Law.removal.size *)

(* Tree.Avl.Law.removal.size.shrinkage *)
Theorem shrinkage
  : forall {A : Type} (compare : A -> A -> Comparison) (a : A) (t : Avl A),
      test.member compare a t = true ->
      ++ (Tree.Binary.size (convert.into.tree (remove compare a t))) = Tree.Binary.size (convert.into.tree t).
Proof.
  intros A compare a t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) n end per Tree.Avl.induction.
  - intro e.
    ex &e quodlibet.
  - intro e.
    simpl in &e.
    simpl in |- *.
    match (&compare &a &b) with | | | end |- c.
    + leibniz (balancing.size (remove &compare &a &l) &b &r) in |- *.
      simpl node in |- *.
      simpl in |- *.
      leibniz <- (&IHl &e) in |- *.
      mutatis mutandis in |- *.
      let x := Nat0.Fast.convert.into.nat0 (Tree.Binary.size (convert.into.tree (remove &compare &a &l)))
        in |- *.
      let y := Nat0.Fast.convert.into.nat0 (Tree.Binary.size (convert.into.tree &r)) in |- *.
      leibniz (Nat0.Law.incrementation.specification &x),
              (Nat0.Law.addition.associativity 1%n0 &x &y),
              <- (Nat0.Law.incrementation.specification (&x + &y)%n0) in |- *.
      quod idem est.
    + leibniz (joining.size &l &r) in |- *.
      quod idem est.
    + leibniz (balancing.size &l &b (remove &compare &a &r)) in |- *.
      simpl node in |- *.
      simpl in |- *.
      leibniz <- (&IHr &e) in |- *.
      mutatis mutandis in |- *.
      let x := Nat0.Fast.convert.into.nat0 (Tree.Binary.size (convert.into.tree &l)) in |- *.
      let y := Nat0.Fast.convert.into.nat0 (Tree.Binary.size (convert.into.tree (remove &compare &a &r)))
        in |- *.
      leibniz (Nat0.Law.incrementation.specification &y),
              (Nat0.Law.addition.left.commutativity &x 1%n0 &y),
              <- (Nat0.Law.incrementation.specification (&x + &y)%n0) in |- *.
      quod idem est.
Qed.

(* Tree.Avl.Law.removal.size.invariance *)
Theorem invariance
  : forall {A : Type} (compare : A -> A -> Comparison) (a : A) (t : Avl A),
      test.member compare a t = false ->
      Tree.Binary.size (convert.into.tree (remove compare a t)) = Tree.Binary.size (convert.into.tree t).
Proof.
  intros A compare a t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) n end per Tree.Avl.induction.
  - intro e.
    quod idem est.
  - intro e.
    simpl in &e.
    simpl in |- *.
    match (&compare &a &b) with | | | end |- c.
    + leibniz (balancing.size (remove &compare &a &l) &b &r) in |- *.
      simpl node in |- *.
      simpl in |- *.
      leibniz (&IHl &e) in |- *.
      quod idem est.
    + ex &e quodlibet.
    + leibniz (balancing.size &l &b (remove &compare &a &r)) in |- *.
      simpl node in |- *.
      simpl in |- *.
      leibniz (&IHr &e) in |- *.
      quod idem est.
Qed.

End size. (* Tree.Avl.Law.removal.size *)

End removal. (* Tree.Avl.Law.removal *)

(* [map] keeps every stored height, and the operations below choose their
 * branch by heights alone, so each of them takes the same branch on a tree
 * and on its image.
 *)
Module mapping. (* Tree.Avl.Law.mapping *)

Module invariance. (* Tree.Avl.Law.mapping.invariance *)

(* Tree.Avl.Law.mapping.invariance.height *)
Theorem height
  : forall {A : Type} {B : Type} (f : A -> B) (t : Avl A), height (map f t) = height t.
Proof.
  intros A B f t.
  match &t with | Leaf | Node l a r h end; quod idem est.
Qed.

End invariance. (* Tree.Avl.Law.mapping.invariance *)

Module commutation. (* Tree.Avl.Law.mapping.commutation *)

(* Tree.Avl.Law.mapping.commutation.construction *)
Theorem construction
  : forall {A : Type} {B : Type} (f : A -> B) (l : Avl A) (a : A) (r : Avl A),
      map f (node l a r) = node (map f l) (f a) (map f r).
Proof.
  intros A B f l a r.
  simpl node in |- *.
  simpl in |- *.
  leibniz (mapping.invariance.height &f &l), (mapping.invariance.height &f &r) in |- *.
  quod idem est.
Qed.

Module rotation. (* Tree.Avl.Law.mapping.commutation.rotation *)

(* Tree.Avl.Law.mapping.commutation.rotation.right *)
Theorem right
  : forall {A : Type} {B : Type} (f : A -> B) (l : Avl A) (a : A) (r : Avl A),
      map f (rotate.right l a r) = rotate.right (map f l) (f a) (map f r).
Proof.
  intros A B f l a r.
  simpl rotate.right in |- *.
  match &l with | Leaf | Node ll b lr hl end.
  - simpl in |- *.
    simpl node in |- *.
    simpl in |- *.
    leibniz (mapping.invariance.height &f &r) in |- *.
    quod idem est.
  - simpl in |- *.
    leibniz (mapping.invariance.height &f &lr), (mapping.invariance.height &f &ll) in |- *.
    match (Nat0.Fast.equal_to (height &lr) (++ (height &ll))) with | | end.
    + match &lr with | Leaf | Node lrl c lrr hlr end.
      * simpl in |- *.
        simpl node in |- *.
        simpl in |- *.
        leibniz (mapping.invariance.height &f &r) in |- *.
        quod idem est.
      * simpl in |- *.
        simpl node in |- *.
        simpl in |- *.
        leibniz
          (mapping.invariance.height &f &ll), (mapping.invariance.height &f &lrl),
          (mapping.invariance.height &f &lrr), (mapping.invariance.height &f &r)
          in |- *.
        quod idem est.
    + simpl in |- *.
      simpl node in |- *.
      simpl in |- *.
      leibniz
        (mapping.invariance.height &f &ll), (mapping.invariance.height &f &lr),
        (mapping.invariance.height &f &r)
        in |- *.
      quod idem est.
Qed.

(* Tree.Avl.Law.mapping.commutation.rotation.left *)
Theorem left
  : forall {A : Type} {B : Type} (f : A -> B) (l : Avl A) (a : A) (r : Avl A),
      map f (rotate.left l a r) = rotate.left (map f l) (f a) (map f r).
Proof.
  intros A B f l a r.
  simpl rotate.left in |- *.
  match &r with | Leaf | Node rl b rr hr end.
  - simpl in |- *.
    simpl node in |- *.
    simpl in |- *.
    leibniz (mapping.invariance.height &f &l) in |- *.
    quod idem est.
  - simpl in |- *.
    leibniz (mapping.invariance.height &f &rl), (mapping.invariance.height &f &rr) in |- *.
    match (Nat0.Fast.equal_to (height &rl) (++ (height &rr))) with | | end.
    + match &rl with | Leaf | Node rll c rlr hrl end.
      * simpl in |- *.
        simpl node in |- *.
        simpl in |- *.
        leibniz (mapping.invariance.height &f &l) in |- *.
        quod idem est.
      * simpl in |- *.
        simpl node in |- *.
        simpl in |- *.
        leibniz
          (mapping.invariance.height &f &l), (mapping.invariance.height &f &rll),
          (mapping.invariance.height &f &rlr), (mapping.invariance.height &f &rr)
          in |- *.
        quod idem est.
    + simpl in |- *.
      simpl node in |- *.
      simpl in |- *.
      leibniz
        (mapping.invariance.height &f &l), (mapping.invariance.height &f &rl),
        (mapping.invariance.height &f &rr)
        in |- *.
      quod idem est.
Qed.

End rotation. (* Tree.Avl.Law.mapping.commutation.rotation *)

(* Tree.Avl.Law.mapping.commutation.balancing *)
Theorem balancing
  : forall {A : Type} {B : Type} (f : A -> B) (l : Avl A) (a : A) (r : Avl A),
      map f (balance l a r) = balance (map f l) (f a) (map f r).
Proof.
  intros A B f l a r.
  simpl balance in |- *.
  leibniz (mapping.invariance.height &f &l), (mapping.invariance.height &f &r) in |- *.
  match (Nat0.Fast.equal_to (height &l) (++ (++ (height &r)))) with | | end.
  - ipso (mapping.commutation.rotation.right &f &l &a &r).
  - match (Nat0.Fast.equal_to (height &r) (++ (++ (height &l)))) with | | end.
    + ipso (mapping.commutation.rotation.left &f &l &a &r).
    + ipso (mapping.commutation.construction &f &l &a &r).
Qed.

Module popping. (* Tree.Avl.Law.mapping.commutation.popping *)

(* Tree.Avl.Law.mapping.commutation.popping.minimum *)
Theorem minimum
  : forall {A : Type} {B : Type} (f : A -> B) (t : Avl A),
      pop.minimum (map f t) = Option.map (Product.map.both f (map f)) (pop.minimum t).
Proof.
  intros A B f t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) h end per Tree.Avl.induction;
    try? [quod idem est].
  simpl in |- *.
  leibniz &IHl in |- *.
  match (pop.minimum &l) with | | p end; try? [quod idem est].
  match &p with | introduction m l' end.
  simpl in |- *.
  leibniz (mapping.commutation.balancing &f &l' &a &r) in |- *.
  quod idem est.
Qed.

End popping. (* Tree.Avl.Law.mapping.commutation.popping *)

(* Tree.Avl.Law.mapping.commutation.joining *)
Theorem joining
  : forall {A : Type} {B : Type} (f : A -> B) (l : Avl A) (r : Avl A),
      map f (join l r) = join (map f l) (map f r).
Proof.
  intros A B f l r.
  simpl join in |- *.
  leibniz (mapping.commutation.popping.minimum &f &r) in |- *.
  match (pop.minimum &r) with | | p end; try? [quod idem est].
  match &p with | introduction m r' end.
  simpl in |- *.
  ipso (mapping.commutation.balancing &f &l &m &r').
Qed.

(* [map] keeps every height, so [link.right] takes the same steps on the
 * mapped trees.
 *)
(* Tree.Avl.Law.mapping.commutation.link_right_mapping *)
Local Lemma link_right_mapping
  : forall {A : Type} {B : Type} (f : A -> B) (l : Avl A) (a : A) (r : Avl A),
      map f (link.right l a r) = link.right (map f l) (f a) (map f r).
Proof.
  intros A B f l a r.
  match &l with | Leaf | Node (ll by IHll) b (lr by IHlr) h end per Tree.Avl.induction.
  - match (strict_decision (++ (height &r)) 0) with | g | n end.
    + ex (zero_exclusion (height &r) &g) quodlibet.
    + lemma n' : ~ (++ (height (map &f &r)) < height (map &f (@Tree.Avl.Leaf &A))).
      {
        leibniz (mapping.invariance.height &f &r) in |- *.
        ipso &n.
      }
      leibniz
        (link_right_stop Tree.Avl.Leaf &a &r &n),
        (link_right_stop (map &f Tree.Avl.Leaf) (&f &a) (map &f &r) &n'),
        (mapping.commutation.construction &f Tree.Avl.Leaf &a &r)
        in |- *.
      quod idem est.
  - lemma shape
      : map &f (Tree.Avl.Node &ll &b &lr &h) = Tree.Avl.Node (map &f &ll) (&f &b) (map &f &lr) &h.
    {
      quod idem est.
    }
    leibniz &shape in |- *.
    match (strict_decision (++ (height &r)) &h) with | g | n end.
    + lemma g' : ++ (height (map &f &r)) < &h.
      {
        leibniz (mapping.invariance.height &f &r) in |- *.
        ipso &g.
      }
      leibniz
        (link_right_descent &ll &b &lr &h &a &r &g),
        (link_right_descent (map &f &ll) (&f &b) (map &f &lr) &h (&f &a) (map &f &r) &g'),
        (mapping.commutation.balancing &f &ll &b (link.right &lr &a &r)),
        &IHlr
        in |- *.
      quod idem est.
    + lemma n'
        : ~ (++ (height (map &f &r))
              < height (Tree.Avl.Node (map &f &ll) (&f &b) (map &f &lr) &h)).
      {
        leibniz (mapping.invariance.height &f &r) in |- *.
        ipso &n.
      }
      leibniz
        (link_right_stop (Tree.Avl.Node &ll &b &lr &h) &a &r &n),
        (link_right_stop
          (Tree.Avl.Node (map &f &ll) (&f &b) (map &f &lr) &h) (&f &a) (map &f &r) &n'),
        (mapping.commutation.construction &f (Tree.Avl.Node &ll &b &lr &h) &a &r),
        &shape
        in |- *.
      quod idem est.
Qed.

(* Tree.Avl.Law.mapping.commutation.link_left_mapping *)
Local Lemma link_left_mapping
  : forall {A : Type} {B : Type} (f : A -> B) (l : Avl A) (a : A) (r : Avl A),
      map f (link.left l a r) = link.left (map f l) (f a) (map f r).
Proof.
  intros A B f l a r.
  match &r with | Leaf | Node (rl by IHrl) b (rr by IHrr) h end per Tree.Avl.induction.
  - match (strict_decision (++ (height &l)) 0) with | g | n end.
    + ex (zero_exclusion (height &l) &g) quodlibet.
    + lemma n' : ~ (++ (height (map &f &l)) < height (map &f (@Tree.Avl.Leaf &A))).
      {
        leibniz (mapping.invariance.height &f &l) in |- *.
        ipso &n.
      }
      leibniz
        (link_left_stop &l &a Tree.Avl.Leaf &n),
        (link_left_stop (map &f &l) (&f &a) (map &f Tree.Avl.Leaf) &n'),
        (mapping.commutation.construction &f &l &a Tree.Avl.Leaf)
        in |- *.
      quod idem est.
  - lemma shape
      : map &f (Tree.Avl.Node &rl &b &rr &h) = Tree.Avl.Node (map &f &rl) (&f &b) (map &f &rr) &h.
    {
      quod idem est.
    }
    leibniz &shape in |- *.
    match (strict_decision (++ (height &l)) &h) with | g | n end.
    + lemma g' : ++ (height (map &f &l)) < &h.
      {
        leibniz (mapping.invariance.height &f &l) in |- *.
        ipso &g.
      }
      leibniz
        (link_left_descent &l &a &rl &b &rr &h &g),
        (link_left_descent (map &f &l) (&f &a) (map &f &rl) (&f &b) (map &f &rr) &h &g'),
        (mapping.commutation.balancing &f (link.left &l &a &rl) &b &rr),
        &IHrl
        in |- *.
      quod idem est.
    + lemma n'
        : ~ (++ (height (map &f &l))
              < height (Tree.Avl.Node (map &f &rl) (&f &b) (map &f &rr) &h)).
      {
        leibniz (mapping.invariance.height &f &l) in |- *.
        ipso &n.
      }
      leibniz
        (link_left_stop &l &a (Tree.Avl.Node &rl &b &rr &h) &n),
        (link_left_stop
          (map &f &l) (&f &a) (Tree.Avl.Node (map &f &rl) (&f &b) (map &f &rr) &h) &n'),
        (mapping.commutation.construction &f &l &a (Tree.Avl.Node &rl &b &rr &h)),
        &shape
        in |- *.
      quod idem est.
Qed.

(* Tree.Avl.Law.mapping.commutation.linking *)
Theorem linking
  : forall {A : Type} {B : Type} (f : A -> B) (l : Avl A) (a : A) (r : Avl A),
      map f (link l a r) = link (map f l) (f a) (map f r).
Proof.
  intros A B f l a r.
  simpl link in |- *.
  leibniz (mapping.invariance.height &f &l), (mapping.invariance.height &f &r) in |- *.
  match (Nat0.Fast.compare (height &l) (height &r)) with | | | end.
  - ipso (link_left_mapping &f &l &a &r).
  - ipso (link_right_mapping &f &l &a &r).
  - ipso (link_right_mapping &f &l &a &r).
Qed.

(* [split] reads an element through [key], so the mapped tree is split
 * through [key] after [f].
 *)
(* Tree.Avl.Law.mapping.commutation.splitting *)
Theorem splitting
  : forall {A : Type} {B : Type} {K : Type} (compare : K -> K -> Comparison) (key : B -> K)
      (f : A -> B) (k : K) (t : Avl A),
      split compare key k (map f t)
      = Product.map.both (map f) (Product.map.both (Option.map f) (map f))
          (split compare (fun (a : A) . key (f a)) k t).
Proof.
  intros A B K compare key f k t.
  match &t with | Leaf | Node (l by IHl) x (r by IHr) h end per Tree.Avl.induction;
    try? [quod idem est].
  simpl in |- *.
  match (&compare &k (&key (&f &x))) with | | | end.
  - leibniz &IHl in |- *.
    match (split &compare (fun (a : &A) . &key (&f a)) &k &l) with | introduction s1 rest end.
    match &rest with | introduction mid s2 end.
    simpl in |- *.
    leibniz (mapping.commutation.linking &f &s2 &x &r) in |- *.
    quod idem est.
  - quod idem est.
  - leibniz &IHr in |- *.
    match (split &compare (fun (a : &A) . &key (&f a)) &k &r) with | introduction s1 rest end.
    match &rest with | introduction mid s2 end.
    simpl in |- *.
    leibniz (mapping.commutation.linking &f &l &x &s1) in |- *.
    quod idem est.
Qed.

Module conversion. (* Tree.Avl.Law.mapping.commutation.conversion *)

(* Tree.Avl.Law.mapping.commutation.conversion.tree *)
Theorem tree
  : forall {A : Type} {B : Type} (f : A -> B) (t : Avl A),
      convert.into.tree (map f t) = Tree.Binary.map f (convert.into.tree t).
Proof.
  intros A B f t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) h end per Tree.Avl.induction;
    try? [quod idem est].
  simpl in |- *.
  leibniz &IHl, &IHr in |- *.
  quod idem est.
Qed.

End conversion. (* Tree.Avl.Law.mapping.commutation.conversion *)

End commutation. (* Tree.Avl.Law.mapping.commutation *)

Module preservation. (* Tree.Avl.Law.mapping.preservation *)

(* Tree.Avl.Law.mapping.preservation.measurement *)
Theorem measurement
  : forall {A : Type} {B : Type} (f : A -> B) (t : Avl A), Measured t -> Measured (map f t).
Proof.
  intros A B f t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) h end per Tree.Avl.induction.
  - intro m.
    simpl in |- *.
    ipso I.
  - intro m.
    let proof m0 := simpl &m.
    match &m0 with | e m' end.
    match &m' with | ml mr end.
    simpl in |- *.
    leibniz (mapping.invariance.height &f &l), (mapping.invariance.height &f &r) in |- *.
    ipso (conjoin &e, (conjoin (&IHl &ml), (&IHr &mr))).
Qed.

(* Tree.Avl.Law.mapping.preservation.balance *)
Theorem balance
  : forall {A : Type} {B : Type} (f : A -> B) (t : Avl A), Balanced t -> Balanced (map f t).
Proof.
  intros A B f t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) h end per Tree.Avl.induction.
  - intro b.
    simpl in |- *.
    ipso I.
  - intro b.
    let proof b0 := simpl &b.
    match &b0 with | e b' end.
    match &b' with | bl br end.
    simpl in |- *.
    leibniz (mapping.invariance.height &f &l), (mapping.invariance.height &f &r) in |- *.
    ipso (conjoin &e, (conjoin (&IHl &bl), (&IHr &br))).
Qed.

(* Tree.Avl.Law.mapping.preservation.size *)
Theorem size
  : forall {A : Type} {B : Type} (f : A -> B) (t : Avl A),
      Tree.Binary.size (convert.into.tree (map f t)) = Tree.Binary.size (convert.into.tree t).
Proof.
  intros A B f t.
  leibniz (mapping.commutation.conversion.tree &f &t) in |- *.
  ipso (Tree.Binary.Law.mapping.preservation.size &f (convert.into.tree &t)).
Qed.

(* One direction only, as for [Tree.Binary.map]: where [f] sends two
 * elements to one, [f a] is a member through either of them.
 *)
(* Tree.Avl.Law.mapping.preservation.membership *)
Theorem membership
  : forall {A : Type} {B : Type} (f : A -> B) (a : A) (t : Avl A),
      Tree.Binary.Contains a (convert.into.tree t)
      -> Tree.Binary.Contains (f a) (convert.into.tree (map f t)).
Proof.
  intros A B f a t c.
  leibniz (mapping.commutation.conversion.tree &f &t) in |- *.
  let proof facto := Tree.Binary.Law.mapping.preservation.membership &f &a (convert.into.tree &t) &c.
  ipso facto.
Qed.

End preservation. (* Tree.Avl.Law.mapping.preservation *)

(* Tree.Avl.Law.mapping.identity *)
Theorem identity
  : forall {A : Type} (t : Avl A), map (fun (a : A) . a) t = t.
Proof.
  intros A t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) h end per Tree.Avl.induction;
    try? [quod idem est].
  simpl in |- *.
  leibniz &IHl, &IHr in |- *.
  quod idem est.
Qed.

(* Tree.Avl.Law.mapping.composition *)
Theorem composition
  : forall {A : Type} {B : Type} {C : Type} (f : A -> B) (g : B -> C) (t : Avl A),
      map g (map f t) = map (fun (a : A) . g (f a)) t.
Proof.
  intros A B C f g t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) h end per Tree.Avl.induction;
    try? [quod idem est].
  simpl in |- *.
  leibniz &IHl, &IHr in |- *.
  quod idem est.
Qed.

(* Tree.Avl.Law.mapping.extensionality *)
Theorem extensionality
  : forall {A : Type} {B : Type} (f : A -> B) (g : A -> B) (t : Avl A),
      (forall (a : A), f a = g a) -> map f t = map g t.
Proof.
  intros A B f g t e.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) h end per Tree.Avl.induction;
    try? [quod idem est].
  simpl in |- *.
  leibniz &IHl, &IHr, (&e &a) in |- *.
  quod idem est.
Qed.

End mapping. (* Tree.Avl.Law.mapping *)

Module equality. (* Tree.Avl.Law.equality *)

(* Tree.Avl.Law.equality.reflection *)
Theorem reflection
  : forall {A : Type} {C : Comparable A} (t : Avl A) (u : Avl A),
      equal_to Comparable.equal_to t u = true <-> t = u.
Proof.
  intros A C t u.
  divide et impera.
  - extro &u.
    match &t with | Leaf | Node (l by IHl) a (r by IHr) h end per Tree.Avl.induction.
    + intros u e.
      match &u with | | l2 a2 r2 h2 end; try? [quod est absurdum].
      quod idem est.
    + intros u e.
      match &u with | | l2 a2 r2 h2 end; try? [quod est absurdum].
      simpl in &e.
      modus aequans (Bool.Law.conjunction.truth.specification _ _), &e |- s1.
      match &s1 with | el rest1 end.
      modus aequans (Bool.Law.conjunction.truth.specification _ _), &rest1 |- s2.
      match &s2 with | ea rest2 end.
      modus aequans (Bool.Law.conjunction.truth.specification _ _), &rest2 |- s3.
      match &s3 with | er eh end.
      let proof ra : Comparable.equal_to &a &a2 = true <-> &a = &a2 := Comparable.reflection &a &a2.
      let proof rh : Nat0.Fast.equal_to &h &h2 = true <-> &h = &h2
        := Ordered.Law.comparison.equality.reflection &h &h2.
      leibniz
        (&IHl &l2 &el), (modus aequans &ra, &ea), (&IHr &r2 &er), (modus aequans &rh, &eh)
        in |- *.
      quod idem est.
  - intro e.
    leibniz <- &e in |- *.
    rm &e.
    match &t with | Leaf | Node (l by IHl) a (r by IHr) h end per Tree.Avl.induction;
      try? [quod idem est].
    let proof ra : Comparable.equal_to &a &a = true <-> &a = &a := Comparable.reflection &a &a.
    let proof ta := modus aequans &ra, (Identity.reflexivity &a).
    let proof rh : Nat0.Fast.equal_to &h &h = true <-> &h = &h
      := Ordered.Law.comparison.equality.reflection &h &h.
    let proof th := modus aequans &rh, (Identity.reflexivity &h).
    let proof part3 := conjoin &IHr, &th.
    modus aequans
      (Bool.Law.conjunction.truth.specification (equal_to Comparable.equal_to &r &r) (Nat0.Fast.equal_to &h &h)),
      &part3 |- test3.
    let proof part2 := conjoin &ta, &test3.
    modus aequans
      (Bool.Law.conjunction.truth.specification
        (Comparable.equal_to &a &a) (Bool.and (equal_to Comparable.equal_to &r &r) (Nat0.Fast.equal_to &h &h))),
      &part2 |- test2.
    let proof part1 := conjoin &IHl, &test2.
    modus aequans
      (Bool.Law.conjunction.truth.specification
        (equal_to Comparable.equal_to &l &l)
        (Bool.and
          (Comparable.equal_to &a &a)
          (Bool.and (equal_to Comparable.equal_to &r &r) (Nat0.Fast.equal_to &h &h)))),
      &part1 |- whole.
    ipso &whole.
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Tree.Avl.Law.equality.reflection) :: known ().

End equality. (* Tree.Avl.Law.equality *)

(* The order of a tree read through [key], taken apart at its root, which the
 * laws of the four lookups share.
 *)
(* Tree.Avl.Law.order_decomposition *)
Local Lemma order_decomposition
  : forall {A : Type} {K : Type} {lt : K -> K -> Prop} (key : A -> K) (l : Avl A) (b : A)
      (r : Avl A) (h : Nat0.Fast),
      Ordered lt (map key (Tree.Avl.Node l b r h))
      -> (forall (c : A), Tree.Binary.Contains c (convert.into.tree l) -> lt (key c) (key b))
        /\ (forall (c : A), Tree.Binary.Contains c (convert.into.tree r) -> lt (key b) (key c))
        /\ Ordered lt (map key l)
        /\ Ordered lt (map key r).
Proof.
  intros A K lt key l b r h o.
  simpl Tree.Avl.Ordered in &o.
  simpl in &o.
  match &o with | al rest end.
  match &rest with | ar rest' end.
  match &rest' with | ol or end.
  modus aequans (Tree.Binary.Law.quantification.all.specification _ _), &al |- below.
  modus aequans (Tree.Binary.Law.quantification.all.specification _ _), &ar |- above.
  lemma left
    : forall (c : &A), Tree.Binary.Contains c (convert.into.tree &l) -> &lt (&key c) (&key &b).
  {
    intros c m.
    ipso (&below (&key c) (mapping.preservation.membership &key c &l &m)).
  }
  lemma right
    : forall (c : &A), Tree.Binary.Contains c (convert.into.tree &r) -> &lt (&key &b) (&key c).
  {
    intros c m.
    ipso (&above (&key c) (mapping.preservation.membership &key c &r &m)).
  }
  ipso (conjoin &left, (conjoin &right, (conjoin &ol, &or))).
Qed.

(* What is below [y] is not at or above it. *)
(* Tree.Avl.Law.closure_exclusion *)
Local Lemma closure_exclusion
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
      Ordered.T compare lt -> forall (x : K) (y : K), lt x y -> ~ Closure.Reflexive lt y x.
Proof.
  intros K compare lt C x y g.
  simpl (~ _) in |- *.
  simpl Closure.Reflexive in |- *.
  intro d.
  match &d with | e | g' end.
  - leibniz &e in &g.
    ex (Ordered.Law.order.strict.irreflexivity &x &g) quodlibet.
  - ex (Order.Partial.Strict.Law.asymmetry &x &y &g &g') quodlibet.
Qed.

(* What is not at or below [x] is above it, [compare] deciding which. *)
(* Tree.Avl.Law.closure_complement *)
Local Lemma closure_complement
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
      Ordered.T compare lt -> forall (x : K) (y : K), ~ Closure.Reflexive lt y x -> lt x y.
Proof.
  intros K compare lt C x y n.
  match (Ordered.Law.order.strict.trichotomy &x &y) with | g | d end.
  - ipso &g.
  - lemma reflexive : Closure.Reflexive &lt &y &x.
    {
      simpl Closure.Reflexive in |- *.
      match &d with | e | g end.
      * ipso (disjoin (symm &e), _).
      * ipso (disjoin _, &g).
    }
    ex (&n &reflexive) quodlibet.
Qed.

Module minimum. (* Tree.Avl.Law.minimum *)

Module absence. (* Tree.Avl.Law.minimum.absence *)

(* Tree.Avl.Law.minimum.absence.specification *)
Theorem specification
  : forall {A : Type} (t : Avl A),
      minimum t = None <-> (forall (a : A), ~ Tree.Binary.Contains a (convert.into.tree t)).
Proof.
  intros A t.
  match &t with | Leaf | Node l x r h end.
  - simpl in |- *.
    divide et impera.
    + intros e a.
      simpl (~ _) in |- *.
      intro m.
      ex &m quodlibet.
    + intro n.
      quod idem est.
  - simpl in |- *.
    divide et impera.
    + match (minimum &l) with | None | Some y end |- found; intro e; ex &e quodlibet.
    + intro n.
      ex (&n &x (disjoin _, (disjoin (refl &x), _))) quodlibet.
Qed.

End absence. (* Tree.Avl.Law.minimum.absence *)

(* Tree.Avl.Law.minimum.specification *)
Theorem specification
  : forall {A : Type} {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
      Ordered.T compare lt ->
      forall (key : A -> K) (a : A) (t : Avl A),
        Ordered lt (map key t)
        -> (minimum t = Some a
            <-> Tree.Binary.Contains a (convert.into.tree t)
                /\ (forall (b : A),
                      Tree.Binary.Contains b (convert.into.tree t)
                      -> Closure.Reflexive lt (key a) (key b))).
Proof.
  intros A K compare lt C key a t.
  extro &a.
  match &t with | Leaf | Node (l by IHl) x (r by IHr) h end per Tree.Avl.induction.
  - intros a o.
    divide et impera.
    + intro e.
      ex &e quodlibet.
    + intro d.
      match &d with | m least end.
      ex &m quodlibet.
  - intros a o.
    match (order_decomposition &key &l &x &r &h &o) with | below rest end.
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
          : forall (b : &A),
              Tree.Binary.Contains b (convert.into.tree (Tree.Avl.Node &l &x &r &h))
              -> Closure.Reflexive &lt (&key &x) (&key b).
        {
          intros b m.
          simpl in &m.
          simpl Closure.Reflexive in |- *.
          match &m with | mb | m' end.
          - ex (&empty &b &mb) quodlibet.
          - match &m' with | same | mr end.
            + leibniz &same in |- *.
              ipso (disjoin (refl (&key &x)), _).
            + ipso (disjoin _, (&above &b &mr)).
        }
        ipso (conjoin (disjoin _, (disjoin (refl &x), _)), &least).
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
            let proof ax := &least &x (disjoin _, (disjoin (refl &x), _)).
            ex (closure_exclusion &C (&key &x) (&key &a) (&above &a &mr) &ax) quodlibet.
    + let proof inner := modus aequans (&IHl &y &ol), (refl (Some &y)).
      match &inner with | my below' end.
      divide et impera.
      * intro e.
        let proof ya := Option.Law.some.injectivity &e.
        leibniz <- &ya in |- *.
        lemma least
          : forall (b : &A),
              Tree.Binary.Contains b (convert.into.tree (Tree.Avl.Node &l &x &r &h))
              -> Closure.Reflexive &lt (&key &y) (&key b).
        {
          intros b m.
          simpl in &m.
          match &m with | mb | m' end.
          - ipso (&below' &b &mb).
          - simpl Closure.Reflexive in |- *.
            match &m' with | same | mr end.
            + leibniz &same in |- *.
              ipso (disjoin _, (&below &y &my)).
            + let proof yx := &below &y &my.
              let proof xb := &above &b &mr.
              let proof yb := Ordered.transitivity (&key &y) (&key &x) (&key &b) &yx &xb.
              ipso (disjoin _, &yb).
        }
        ipso (conjoin (disjoin &my, _), &least).
      * intro d.
        match &d with | m least end.
        match &m with | ml | m' end.
        --
          lemma inside
          : forall (b : &A),
              Tree.Binary.Contains b (convert.into.tree &l)
              -> Closure.Reflexive &lt (&key &a) (&key b).
          {
            intros b mb.
            ipso (&least &b (disjoin &mb, _)).
          }
          ipso (modus aequans (&IHl &a &ol), (conjoin &ml, &inside)).
        --
          match &m' with | same | mr end.
          ++
            leibniz &same in &least.
            let proof xy := &least &y (disjoin &my, _).
            ex (closure_exclusion &C (&key &y) (&key &x) (&below &y &my) &xy) quodlibet.
          ++
            let proof ay := &least &y (disjoin &my, _).
            let proof ya
              := Ordered.transitivity (&key &y) (&key &x) (&key &a) (&below &y &my) (&above &a &mr).
            ex (closure_exclusion &C (&key &y) (&key &a) &ya &ay) quodlibet.
Qed.

End minimum. (* Tree.Avl.Law.minimum *)

Module maximum. (* Tree.Avl.Law.maximum *)

Module absence. (* Tree.Avl.Law.maximum.absence *)

(* Tree.Avl.Law.maximum.absence.specification *)
Theorem specification
  : forall {A : Type} (t : Avl A),
      maximum t = None <-> (forall (a : A), ~ Tree.Binary.Contains a (convert.into.tree t)).
Proof.
  intros A t.
  match &t with | Leaf | Node l x r h end.
  - simpl in |- *.
    divide et impera.
    + intros e a.
      simpl (~ _) in |- *.
      intro m.
      ex &m quodlibet.
    + intro n.
      quod idem est.
  - simpl in |- *.
    divide et impera.
    + match (maximum &r) with | None | Some y end |- found; intro e; ex &e quodlibet.
    + intro n.
      ex (&n &x (disjoin _, (disjoin (refl &x), _))) quodlibet.
Qed.

End absence. (* Tree.Avl.Law.maximum.absence *)

(* Tree.Avl.Law.maximum.specification *)
Theorem specification
  : forall {A : Type} {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
      Ordered.T compare lt ->
      forall (key : A -> K) (a : A) (t : Avl A),
        Ordered lt (map key t)
        -> (maximum t = Some a
            <-> Tree.Binary.Contains a (convert.into.tree t)
                /\ (forall (b : A),
                      Tree.Binary.Contains b (convert.into.tree t)
                      -> Closure.Reflexive lt (key b) (key a))).
Proof.
  intros A K compare lt C key a t.
  extro &a.
  match &t with | Leaf | Node (l by IHl) x (r by IHr) h end per Tree.Avl.induction.
  - intros a o.
    divide et impera.
    + intro e.
      ex &e quodlibet.
    + intro d.
      match &d with | m greatest end.
      ex &m quodlibet.
  - intros a o.
    match (order_decomposition &key &l &x &r &h &o) with | below rest end.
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
          : forall (b : &A),
              Tree.Binary.Contains b (convert.into.tree (Tree.Avl.Node &l &x &r &h))
              -> Closure.Reflexive &lt (&key b) (&key &x).
        {
          intros b m.
          simpl in &m.
          simpl Closure.Reflexive in |- *.
          match &m with | mb | m' end.
          - ipso (disjoin _, (&below &b &mb)).
          - match &m' with | same | mr end.
            + leibniz &same in |- *.
              ipso (disjoin (refl (&key &x)), _).
            + ex (&empty &b &mr) quodlibet.
        }
        ipso (conjoin (disjoin _, (disjoin (refl &x), _)), &greatest).
      * intro d.
        match &d with | m greatest end.
        match &m with | ml | m' end.
        --
          let proof xa := &greatest &x (disjoin _, (disjoin (refl &x), _)).
          ex (closure_exclusion &C (&key &a) (&key &x) (&below &a &ml) &xa) quodlibet.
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
          : forall (b : &A),
              Tree.Binary.Contains b (convert.into.tree (Tree.Avl.Node &l &x &r &h))
              -> Closure.Reflexive &lt (&key b) (&key &y).
        {
          intros b m.
          simpl in &m.
          match &m with | mb | m' end.
          - simpl Closure.Reflexive in |- *.
            let proof by'
              := Ordered.transitivity (&key &b) (&key &x) (&key &y) (&below &b &mb) (&above &y &my).
            ipso (disjoin _, &by').
          - match &m' with | same | mr end.
            + simpl Closure.Reflexive in |- *.
              leibniz &same in |- *.
              ipso (disjoin _, (&above &y &my)).
            + ipso (&above' &b &mr).
        }
        ipso (conjoin (disjoin _, (disjoin _, &my)), &greatest).
      * intro d.
        match &d with | m greatest end.
        match &m with | ml | m' end.
        --
          let proof ya := &greatest &y (disjoin _, (disjoin _, &my)).
          let proof ay
            := Ordered.transitivity (&key &a) (&key &x) (&key &y) (&below &a &ml) (&above &y &my).
          ex (closure_exclusion &C (&key &a) (&key &y) &ay &ya) quodlibet.
        --
          match &m' with | same | mr end.
          ++
            leibniz &same in &greatest.
            let proof yx := &greatest &y (disjoin _, (disjoin _, &my)).
            ex (closure_exclusion &C (&key &x) (&key &y) (&above &y &my) &yx) quodlibet.
          ++
            lemma inside
            : forall (b : &A),
                Tree.Binary.Contains b (convert.into.tree &r)
                -> Closure.Reflexive &lt (&key b) (&key &a).
            {
              intros b mb.
              ipso (&greatest &b (disjoin _, (disjoin _, &mb))).
            }
            ipso (modus aequans (&IHr &a &or), (conjoin &mr, &inside)).
Qed.

End maximum. (* Tree.Avl.Law.maximum *)

Module floor. (* Tree.Avl.Law.floor *)

Module absence. (* Tree.Avl.Law.floor.absence *)

(* Tree.Avl.Law.floor.absence.specification *)
Theorem specification
  : forall {A : Type} {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
      Ordered.T compare lt ->
      forall (key : A -> K) (k : K) (t : Avl A),
        Ordered lt (map key t)
        -> (floor compare key k t = None
            <-> (forall (a : A), Tree.Binary.Contains a (convert.into.tree t) -> lt k (key a))).
Proof.
  intros A K compare lt C key k t.
  match &t with | Leaf | Node (l by IHl) x (r by IHr) h end per Tree.Avl.induction.
  - intro o.
    divide et impera.
    + intros e a m.
      ex &m quodlibet.
    + intro above.
      quod idem est.
  - intro o.
    match (order_decomposition &key &l &x &r &h &o) with | below rest end.
    match &rest with | above rest' end.
    match &rest' with | ol or end.
    simpl in |- *.
    match (&compare &k (&key &x)) with | | | end |- c.
    + let proof kx := modus aequans (Ordered.Law.comparison.strict.specification &k (&key &x)), &c.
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
            let proof facto := Ordered.transitivity &k (&key &x) (&key &a) &kx (&above &a &mr).
            ipso facto.
      * intro every.
        lemma left
          : forall (a : &A), Tree.Binary.Contains a (convert.into.tree &l) -> &lt &k (&key a).
        {
          intros a m.
          ipso (&every &a (disjoin &m, _)).
        }
        ipso (modus aequans (&IHl &ol), &left).
    + let proof kx := modus aequans (Ordered.Law.comparison.equality.specification &k (&key &x)), &c.
      divide et impera.
      * intro e.
        ex &e quodlibet.
      * intro every.
        let proof g := &every &x (disjoin _, (disjoin (refl &x), _)).
        leibniz <- &kx in &g.
        ex (Ordered.Law.order.strict.irreflexivity &k &g) quodlibet.
    + let proof xk
        := modus aequans (Ordered.Law.comparison.strict.transposition.specification &k (&key &x)), &c.
      divide et impera.
      * match (floor &compare &key &k &r) with | None | Some y end |- found;
          intro e; ex &e quodlibet.
      * intro every.
        let proof g := &every &x (disjoin _, (disjoin (refl &x), _)).
        ex (Order.Partial.Strict.Law.asymmetry &k (&key &x) &g &xk) quodlibet.
Qed.

End absence. (* Tree.Avl.Law.floor.absence *)

(* Tree.Avl.Law.floor.specification *)
Theorem specification
  : forall {A : Type} {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
      Ordered.T compare lt ->
      forall (key : A -> K) (k : K) (a : A) (t : Avl A),
        Ordered lt (map key t)
        -> (floor compare key k t = Some a
            <-> Tree.Binary.Contains a (convert.into.tree t)
                /\ Closure.Reflexive lt (key a) k
                /\ (forall (b : A),
                      Tree.Binary.Contains b (convert.into.tree t)
                      -> lt (key a) (key b) -> ~ Closure.Reflexive lt (key b) k)).
Proof.
  intros A K compare lt C key k a t.
  match &t with | Leaf | Node (l by IHl) x (r by IHr) h end per Tree.Avl.induction.
  - intro o.
    divide et impera.
    + intro e.
      ex &e quodlibet.
    + intro d.
      match &d with | m rest end.
      ex &m quodlibet.
  - intro o.
    match (order_decomposition &key &l &x &r &h &o) with | below rest end.
    match &rest with | above rest' end.
    match &rest' with | ol or end.
    simpl in |- *.
    match (&compare &k (&key &x)) with | | | end |- c.
    + let proof kx := modus aequans (Ordered.Law.comparison.strict.specification &k (&key &x)), &c.
      divide et impera.
      * intro e.
        modus aequans (&IHl &ol), &e |- found.
        match &found with | ml rest2 end.
        match &rest2 with | ak between end.
        lemma beyond
          : forall (b : &A),
              Tree.Binary.Contains b (convert.into.tree (Tree.Avl.Node &l &x &r &h))
              -> &lt (&key &a) (&key b) -> ~ Closure.Reflexive &lt (&key b) &k.
        {
          intros b m g.
          simpl in &m.
          match &m with | mb | m' end.
          - ipso (&between &b &mb &g).
          - match &m' with | same | mb end.
            + leibniz &same in |- *.
              ipso (closure_exclusion &C &k (&key &x) &kx).
            + let proof kb := Ordered.transitivity &k (&key &x) (&key &b) &kx (&above &b &mb).
              ipso (closure_exclusion &C &k (&key &b) &kb).
        }
        ipso (conjoin (disjoin &ml, _), (conjoin &ak, &beyond)).
      * intro d.
        match &d with | m rest2 end.
        match &rest2 with | ak between end.
        match &m with | ml | m' end.
        --
          lemma inside
          : forall (b : &A),
              Tree.Binary.Contains b (convert.into.tree &l)
              -> &lt (&key &a) (&key b) -> ~ Closure.Reflexive &lt (&key b) &k.
          {
            intros b mb g.
            ipso (&between &b (disjoin &mb, _) &g).
          }
          let proof facto := modus aequans (&IHl &ol), (conjoin &ml, (conjoin &ak, &inside)).
          ipso facto.
        --
          match &m' with | same | mr end.
          ++
            leibniz &same in &ak.
            ex (closure_exclusion &C &k (&key &x) &kx &ak) quodlibet.
          ++
            let proof ka := Ordered.transitivity &k (&key &x) (&key &a) &kx (&above &a &mr).
            ex (closure_exclusion &C &k (&key &a) &ka &ak) quodlibet.
    + let proof kx := modus aequans (Ordered.Law.comparison.equality.specification &k (&key &x)), &c.
      lemma xk : Closure.Reflexive &lt (&key &x) &k.
      {
        simpl Closure.Reflexive in |- *.
        ipso (disjoin (symm &kx), _).
      }
      divide et impera.
      * intro e.
        let proof xa := Option.Law.some.injectivity &e.
        leibniz <- &xa in |- *.
        lemma beyond
          : forall (b : &A),
              Tree.Binary.Contains b (convert.into.tree (Tree.Avl.Node &l &x &r &h))
              -> &lt (&key &x) (&key b) -> ~ Closure.Reflexive &lt (&key b) &k.
        {
          intros b m g.
          leibniz <- &kx in &g.
          ipso (closure_exclusion &C &k (&key &b) &g).
        }
        ipso (conjoin (disjoin _, (disjoin (refl &x), _)), (conjoin &xk, &beyond)).
      * intro d.
        match &d with | m rest2 end.
        match &rest2 with | ak between end.
        match &m with | ml | m' end.
        -- ex (&between &x (disjoin _, (disjoin (refl &x), _)) (&below &a &ml) &xk) quodlibet.
        --
          match &m' with | same | mr end.
          ++
            leibniz &same in |- *.
            quod idem est.
          ++
            leibniz &kx in &ak.
            ex (closure_exclusion &C (&key &x) (&key &a) (&above &a &mr) &ak) quodlibet.
    + let proof xk
        := modus aequans (Ordered.Law.comparison.strict.transposition.specification &k (&key &x)), &c.
      divide et impera.
      * match (floor &compare &key &k &r) with | None | Some y end |- found.
        --
          intro e.
          let proof xa := Option.Law.some.injectivity &e.
          leibniz <- &xa in |- *.
          modus aequans (floor.absence.specification &C &key &k &r &or), &found |- higher.
          lemma beyond
            : forall (b : &A),
                Tree.Binary.Contains b (convert.into.tree (Tree.Avl.Node &l &x &r &h))
                -> &lt (&key &x) (&key b) -> ~ Closure.Reflexive &lt (&key b) &k.
          {
            intros b m g.
            simpl in &m.
            match &m with | mb | m' end.
            - let proof bx := &below &b &mb.
              ex (Order.Partial.Strict.Law.asymmetry (&key &b) (&key &x) &bx &g) quodlibet.
            - match &m' with | same | mr end.
              + leibniz &same in &g.
                ex (Ordered.Law.order.strict.irreflexivity (&key &x) &g) quodlibet.
              + ipso (closure_exclusion &C &k (&key &b) (&higher &b &mr)).
          }
          ipso (conjoin (disjoin _, (disjoin (refl &x), _)), (conjoin (disjoin _, &xk), &beyond)).
        --
          intro e.
          modus aequans (&IHr &or), &e |- inner.
          match &inner with | mr rest2 end.
          match &rest2 with | ak between end.
          lemma beyond
            : forall (b : &A),
                Tree.Binary.Contains b (convert.into.tree (Tree.Avl.Node &l &x &r &h))
                -> &lt (&key &a) (&key b) -> ~ Closure.Reflexive &lt (&key b) &k.
          {
            intros b m g.
            simpl in &m.
            match &m with | mb | m' end.
            - let proof bx := &below &b &mb.
              let proof xa := &above &a &mr.
              let proof under := Ordered.transitivity (&key &b) (&key &x) (&key &a) &bx &xa.
              ex (Order.Partial.Strict.Law.asymmetry (&key &a) (&key &b) &g &under) quodlibet.
            - match &m' with | same | mb end.
              + leibniz &same in &g.
                let proof xa := &above &a &mr.
                ex (Order.Partial.Strict.Law.asymmetry (&key &a) (&key &x) &g &xa) quodlibet.
              + ipso (&between &b &mb &g).
          }
          ipso (conjoin (disjoin _, (disjoin _, &mr)), (conjoin &ak, &beyond)).
      * intro d.
        match &d with | m rest2 end.
        match &rest2 with | ak between end.
        match &m with | ml | m' end.
        --
          let proof xk' := &between &x (disjoin _, (disjoin (refl &x), _)) (&below &a &ml).
          ex (&xk' (disjoin _, &xk)) quodlibet.
        --
          match &m' with | same | mr end.
          ++
            leibniz &same in &between |- *.
            lemma higher
              : forall (b : &A), Tree.Binary.Contains b (convert.into.tree &r) -> &lt &k (&key b).
            {
              intros b mb.
              let proof n := &between &b (disjoin _, (disjoin _, &mb)) (&above &b &mb).
              ipso (closure_complement &C &k (&key &b) &n).
            }
            modus aequans (floor.absence.specification &C &key &k &r &or), &higher |- none.
            leibniz &none in |- *.
            quod idem est.
          ++
            lemma inside
            : forall (b : &A),
                Tree.Binary.Contains b (convert.into.tree &r)
                -> &lt (&key &a) (&key b) -> ~ Closure.Reflexive &lt (&key b) &k.
            {
              intros b mb g.
              ipso (&between &b (disjoin _, (disjoin _, &mb)) &g).
            }
            modus aequans (&IHr &or), (conjoin &mr, (conjoin &ak, &inside)) |- found.
            leibniz &found in |- *.
            quod idem est.
Qed.

End floor. (* Tree.Avl.Law.floor *)

Module ceiling. (* Tree.Avl.Law.ceiling *)

Module absence. (* Tree.Avl.Law.ceiling.absence *)

(* Tree.Avl.Law.ceiling.absence.specification *)
Theorem specification
  : forall {A : Type} {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
      Ordered.T compare lt ->
      forall (key : A -> K) (k : K) (t : Avl A),
        Ordered lt (map key t)
        -> (ceiling compare key k t = None
            <-> (forall (a : A), Tree.Binary.Contains a (convert.into.tree t) -> lt (key a) k)).
Proof.
  intros A K compare lt C key k t.
  match &t with | Leaf | Node (l by IHl) x (r by IHr) h end per Tree.Avl.induction.
  - intro o.
    divide et impera.
    + intros e a m.
      ex &m quodlibet.
    + intro below.
      quod idem est.
  - intro o.
    match (order_decomposition &key &l &x &r &h &o) with | below rest end.
    match &rest with | above rest' end.
    match &rest' with | ol or end.
    simpl in |- *.
    match (&compare &k (&key &x)) with | | | end |- c.
    + let proof kx := modus aequans (Ordered.Law.comparison.strict.specification &k (&key &x)), &c.
      divide et impera.
      * match (ceiling &compare &key &k &l) with | None | Some y end |- found;
          intro e; ex &e quodlibet.
      * intro every.
        let proof g := &every &x (disjoin _, (disjoin (refl &x), _)).
        ex (Order.Partial.Strict.Law.asymmetry &k (&key &x) &kx &g) quodlibet.
    + let proof kx := modus aequans (Ordered.Law.comparison.equality.specification &k (&key &x)), &c.
      divide et impera.
      * intro e.
        ex &e quodlibet.
      * intro every.
        let proof g := &every &x (disjoin _, (disjoin (refl &x), _)).
        leibniz <- &kx in &g.
        ex (Ordered.Law.order.strict.irreflexivity &k &g) quodlibet.
    + let proof xk
        := modus aequans (Ordered.Law.comparison.strict.transposition.specification &k (&key &x)), &c.
      divide et impera.
      * intros e a m.
        match &m with | ml | m' end.
        --
          let proof facto := Ordered.transitivity (&key &a) (&key &x) &k (&below &a &ml) &xk.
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
        lemma right
          : forall (a : &A), Tree.Binary.Contains a (convert.into.tree &r) -> &lt (&key a) &k.
        {
          intros a m.
          ipso (&every &a (disjoin _, (disjoin _, &m))).
        }
        ipso (modus aequans (&IHr &or), &right).
Qed.

End absence. (* Tree.Avl.Law.ceiling.absence *)

(* Tree.Avl.Law.ceiling.specification *)
Theorem specification
  : forall {A : Type} {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
      Ordered.T compare lt ->
      forall (key : A -> K) (k : K) (a : A) (t : Avl A),
        Ordered lt (map key t)
        -> (ceiling compare key k t = Some a
            <-> Tree.Binary.Contains a (convert.into.tree t)
                /\ Closure.Reflexive lt k (key a)
                /\ (forall (b : A),
                      Tree.Binary.Contains b (convert.into.tree t)
                      -> lt (key b) (key a) -> ~ Closure.Reflexive lt k (key b))).
Proof.
  intros A K compare lt C key k a t.
  match &t with | Leaf | Node (l by IHl) x (r by IHr) h end per Tree.Avl.induction.
  - intro o.
    divide et impera.
    + intro e.
      ex &e quodlibet.
    + intro d.
      match &d with | m rest end.
      ex &m quodlibet.
  - intro o.
    match (order_decomposition &key &l &x &r &h &o) with | below rest end.
    match &rest with | above rest' end.
    match &rest' with | ol or end.
    simpl in |- *.
    match (&compare &k (&key &x)) with | | | end |- c.
    + let proof kx := modus aequans (Ordered.Law.comparison.strict.specification &k (&key &x)), &c.
      divide et impera.
      * match (ceiling &compare &key &k &l) with | None | Some y end |- found.
        --
          intro e.
          let proof xa := Option.Law.some.injectivity &e.
          leibniz <- &xa in |- *.
          modus aequans (ceiling.absence.specification &C &key &k &l &ol), &found |- lower.
          lemma beyond
            : forall (b : &A),
                Tree.Binary.Contains b (convert.into.tree (Tree.Avl.Node &l &x &r &h))
                -> &lt (&key b) (&key &x) -> ~ Closure.Reflexive &lt &k (&key b).
          {
            intros b m g.
            simpl in &m.
            match &m with | mb | m' end.
            - ipso (closure_exclusion &C (&key &b) &k (&lower &b &mb)).
            - match &m' with | same | mr end.
              + leibniz &same in &g.
                ex (Ordered.Law.order.strict.irreflexivity (&key &x) &g) quodlibet.
              + let proof xb := &above &b &mr.
                ex (Order.Partial.Strict.Law.asymmetry (&key &x) (&key &b) &xb &g) quodlibet.
          }
          ipso (conjoin (disjoin _, (disjoin (refl &x), _)), (conjoin (disjoin _, &kx), &beyond)).
        --
          intro e.
          modus aequans (&IHl &ol), &e |- inner.
          match &inner with | ml rest2 end.
          match &rest2 with | ak between end.
          lemma beyond
            : forall (b : &A),
                Tree.Binary.Contains b (convert.into.tree (Tree.Avl.Node &l &x &r &h))
                -> &lt (&key b) (&key &a) -> ~ Closure.Reflexive &lt &k (&key b).
          {
            intros b m g.
            simpl in &m.
            match &m with | mb | m' end.
            - ipso (&between &b &mb &g).
            - match &m' with | same | mb end.
              + leibniz &same in &g.
                let proof ax := &below &a &ml.
                ex (Order.Partial.Strict.Law.asymmetry (&key &x) (&key &a) &g &ax) quodlibet.
              + let proof ax := &below &a &ml.
                let proof xb := &above &b &mb.
                let proof over := Ordered.transitivity (&key &a) (&key &x) (&key &b) &ax &xb.
                ex (Order.Partial.Strict.Law.asymmetry (&key &b) (&key &a) &g &over) quodlibet.
          }
          ipso (conjoin (disjoin &ml, _), (conjoin &ak, &beyond)).
      * intro d.
        match &d with | m rest2 end.
        match &rest2 with | ak between end.
        match &m with | ml | m' end.
        --
          lemma inside
          : forall (b : &A),
              Tree.Binary.Contains b (convert.into.tree &l)
              -> &lt (&key b) (&key &a) -> ~ Closure.Reflexive &lt &k (&key b).
          {
            intros b mb g.
            ipso (&between &b (disjoin &mb, _) &g).
          }
          modus aequans (&IHl &ol), (conjoin &ml, (conjoin &ak, &inside)) |- found.
          leibniz &found in |- *.
          quod idem est.
        --
          match &m' with | same | mr end.
          ++
            leibniz &same in &between |- *.
            lemma lower
              : forall (b : &A), Tree.Binary.Contains b (convert.into.tree &l) -> &lt (&key b) &k.
            {
              intros b mb.
              let proof n := &between &b (disjoin &mb, _) (&below &b &mb).
              ipso (closure_complement &C (&key &b) &k &n).
            }
            modus aequans (ceiling.absence.specification &C &key &k &l &ol), &lower |- none.
            leibniz &none in |- *.
            quod idem est.
          ++
            let proof kx' := &between &x (disjoin _, (disjoin (refl &x), _)) (&above &a &mr).
            ex (&kx' (disjoin _, &kx)) quodlibet.
    + let proof kx := modus aequans (Ordered.Law.comparison.equality.specification &k (&key &x)), &c.
      lemma kx' : Closure.Reflexive &lt &k (&key &x).
      {
        simpl Closure.Reflexive in |- *.
        ipso (disjoin &kx, _).
      }
      divide et impera.
      * intro e.
        let proof xa := Option.Law.some.injectivity &e.
        leibniz <- &xa in |- *.
        lemma beyond
          : forall (b : &A),
              Tree.Binary.Contains b (convert.into.tree (Tree.Avl.Node &l &x &r &h))
              -> &lt (&key b) (&key &x) -> ~ Closure.Reflexive &lt &k (&key b).
        {
          intros b m g.
          leibniz <- &kx in &g.
          ipso (closure_exclusion &C (&key &b) &k &g).
        }
        ipso (conjoin (disjoin _, (disjoin (refl &x), _)), (conjoin &kx', &beyond)).
      * intro d.
        match &d with | m rest2 end.
        match &rest2 with | ak between end.
        match &m with | ml | m' end.
        --
          leibniz &kx in &ak.
          ex (closure_exclusion &C (&key &a) (&key &x) (&below &a &ml) &ak) quodlibet.
        --
          match &m' with | same | mr end.
          ++
            leibniz &same in |- *.
            quod idem est.
          ++ ex (&between &x (disjoin _, (disjoin (refl &x), _)) (&above &a &mr) &kx') quodlibet.
    + let proof xk
        := modus aequans (Ordered.Law.comparison.strict.transposition.specification &k (&key &x)), &c.
      divide et impera.
      * intro e.
        modus aequans (&IHr &or), &e |- inner.
        match &inner with | mr rest2 end.
        match &rest2 with | ak between end.
        lemma beyond
          : forall (b : &A),
              Tree.Binary.Contains b (convert.into.tree (Tree.Avl.Node &l &x &r &h))
              -> &lt (&key b) (&key &a) -> ~ Closure.Reflexive &lt &k (&key b).
        {
          intros b m g.
          simpl in &m.
          match &m with | mb | m' end.
          - let proof bk := Ordered.transitivity (&key &b) (&key &x) &k (&below &b &mb) &xk.
            ipso (closure_exclusion &C (&key &b) &k &bk).
          - match &m' with | same | mb end.
            + leibniz &same in |- *.
              ipso (closure_exclusion &C (&key &x) &k &xk).
            + ipso (&between &b &mb &g).
        }
        ipso (conjoin (disjoin _, (disjoin _, &mr)), (conjoin &ak, &beyond)).
      * intro d.
        match &d with | m rest2 end.
        match &rest2 with | ak between end.
        match &m with | ml | m' end.
        --
          let proof ak' := Ordered.transitivity (&key &a) (&key &x) &k (&below &a &ml) &xk.
          ex (closure_exclusion &C (&key &a) &k &ak' &ak) quodlibet.
        --
          match &m' with | same | mr end.
          ++
            leibniz &same in &ak.
            ex (closure_exclusion &C (&key &x) &k &xk &ak) quodlibet.
          ++
            lemma inside
            : forall (b : &A),
                Tree.Binary.Contains b (convert.into.tree &r)
                -> &lt (&key b) (&key &a) -> ~ Closure.Reflexive &lt &k (&key b).
            {
              intros b mb g.
              ipso (&between &b (disjoin _, (disjoin _, &mb)) &g).
            }
            let proof facto := modus aequans (&IHr &or), (conjoin &mr, (conjoin &ak, &inside)).
            ipso facto.
Qed.

End ceiling. (* Tree.Avl.Law.ceiling *)

(* What holds of [f c] for every element [c] holds of every element of the
 * mapped tree.
 *)
(* Tree.Avl.Law.all_mapping *)
Local Lemma all_mapping
  : forall {A : Type} {B : Type} (f : A -> B) (P : B -> Prop) (t : Avl A),
      (forall (c : A), Tree.Binary.Contains c (convert.into.tree t) -> P (f c))
      -> Tree.Binary.All P (convert.into.tree (map f t)).
Proof.
  intros A B f P t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) h end per Tree.Avl.induction.
  - intro every.
    ipso I.
  - intro every.
    lemma left : forall (c : &A), Tree.Binary.Contains c (convert.into.tree &l) -> &P (&f c).
    {
      intros c m.
      ipso (&every &c (disjoin &m, _)).
    }
    lemma right : forall (c : &A), Tree.Binary.Contains c (convert.into.tree &r) -> &P (&f c).
    {
      intros c m.
      ipso (&every &c (disjoin _, (disjoin _, &m))).
    }
    let proof pb := &every &b (disjoin _, (disjoin (refl &b), _)).
    ipso (conjoin (&IHl &left), (conjoin &pb, (&IHr &right))).
Qed.

Module splitting. (* Tree.Avl.Law.splitting *)

(* Tree.Avl.Law.splitting.below *)
Theorem below
  : forall {A : Type} {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
      Ordered.T compare lt ->
      forall (key : A -> K) (k : K) (t : Avl A) (c : A),
        Ordered lt (map key t)
        -> (Tree.Binary.Contains c (convert.into.tree (Product.first (split compare key k t)))
            <-> Tree.Binary.Contains c (convert.into.tree t) /\ lt (key c) k).
Proof.
  intros A K compare lt C key k t c.
  match &t with | Leaf | Node (l by IHl) x (r by IHr) h end per Tree.Avl.induction.
  - intro o.
    divide et impera.
    + intro m.
      ex &m quodlibet.
    + intro d.
      match &d with | m g end.
      ex &m quodlibet.
  - intro o.
    match (order_decomposition &key &l &x &r &h &o) with | below rest end.
    match &rest with | above rest' end.
    match &rest' with | ol or end.
    simpl in |- *.
    match (&compare &k (&key &x)) with | | | end |- cmp.
    + let proof kx := modus aequans (Ordered.Law.comparison.strict.specification &k (&key &x)), &cmp.
      let proof ih := &IHl &ol.
      match (split &compare &key &k &l) with | introduction s1 rest2 end.
      match &rest2 with | introduction mid s2 end.
      simpl in &ih |- *.
      divide et impera.
      * intro ms.
        modus aequans &ih, &ms |- d.
        match &d with | ml g end.
        ipso (conjoin (disjoin &ml, _), &g).
      * intro d.
        match &d with | m g end.
        match &m with | ml | m' end.
        -- ipso (modus aequans &ih, (conjoin &ml, &g)).
        --
          match &m' with | e | mr end.
          ++
            leibniz &e in &g.
            ex (Order.Partial.Strict.Law.asymmetry (&key &x) &k &g &kx) quodlibet.
          ++
            let proof kc := Ordered.transitivity &k (&key &x) (&key &c) &kx (&above &c &mr).
            ex (Order.Partial.Strict.Law.asymmetry (&key &c) &k &g &kc) quodlibet.
    + let proof kx := modus aequans (Ordered.Law.comparison.equality.specification &k (&key &x)), &cmp.
      divide et impera.
      * intro ml.
        let proof cx := &below &c &ml.
        leibniz <- &kx in &cx.
        ipso (conjoin (disjoin &ml, _), &cx).
      * intro d.
        match &d with | m g end.
        match &m with | ml | m' end.
        -- ipso &ml.
        --
          match &m' with | e | mr end.
          ++
            leibniz &e, &kx in &g.
            ex (Ordered.Law.order.strict.irreflexivity (&key &x) &g) quodlibet.
          ++
            leibniz &kx in &g.
            ex (Order.Partial.Strict.Law.asymmetry (&key &c) (&key &x) &g (&above &c &mr)) quodlibet.
    + let proof xk
        := modus aequans (Ordered.Law.comparison.strict.transposition.specification &k (&key &x)), &cmp.
      let proof ih := &IHr &or.
      match (split &compare &key &k &r) with | introduction s1 rest2 end.
      match &rest2 with | introduction mid s2 end.
      simpl in &ih |- *.
      let proof lm := linking.membership &l &x &s1 &c.
      divide et impera.
      * intro ml'.
        modus aequans &lm, &ml' |- d.
        simpl in &d.
        match &d with | ml | d' end.
        --
          let proof ck := Ordered.transitivity (&key &c) (&key &x) &k (&below &c &ml) &xk.
          ipso (conjoin (disjoin &ml, _), &ck).
        --
          match &d' with | e | ms end.
          ++
            leibniz &e in |- *.
            ipso (conjoin (disjoin _, (disjoin (refl &x), _)), &xk).
          ++
            modus aequans &ih, &ms |- d''.
            match &d'' with | mr g end.
            ipso (conjoin (disjoin _, (disjoin _, &mr)), &g).
      * intro d.
        match &d with | m g end.
        match &m with | ml | m' end.
        -- ipso (Biconditional.Law.backward.elimination &lm (disjoin &ml, _)).
        --
          match &m' with | e | mr end.
          ++
            let proof facto := Biconditional.Law.backward.elimination &lm (disjoin _, (disjoin &e, _)).
            ipso facto.
          ++
            let proof ms := modus aequans &ih, (conjoin &mr, &g).
            let proof facto := Biconditional.Law.backward.elimination &lm (disjoin _, (disjoin _, &ms)).
            ipso facto.
Qed.

(* Tree.Avl.Law.splitting.middle *)
Theorem middle
  : forall {A : Type} {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
      Ordered.T compare lt ->
      forall (key : A -> K) (k : K) (t : Avl A) (b : A),
        Ordered lt (map key t)
        -> (Product.first (Product.second (split compare key k t)) = Some b
            <-> Tree.Binary.Contains b (convert.into.tree t) /\ key b = k).
Proof.
  intros A K compare lt C key k t b.
  match &t with | Leaf | Node (l by IHl) x (r by IHr) h end per Tree.Avl.induction.
  - intro o.
    divide et impera.
    + intro e.
      ex &e quodlibet.
    + intro d.
      match &d with | m e end.
      ex &m quodlibet.
  - intro o.
    match (order_decomposition &key &l &x &r &h &o) with | below rest end.
    match &rest with | above rest' end.
    match &rest' with | ol or end.
    simpl in |- *.
    match (&compare &k (&key &x)) with | | | end |- cmp.
    + let proof kx := modus aequans (Ordered.Law.comparison.strict.specification &k (&key &x)), &cmp.
      let proof ih := &IHl &ol.
      match (split &compare &key &k &l) with | introduction s1 rest2 end.
      match &rest2 with | introduction mid s2 end.
      simpl in &ih |- *.
      divide et impera.
      * intro e.
        modus aequans &ih, &e |- d.
        match &d with | ml f end.
        ipso (conjoin (disjoin &ml, _), &f).
      * intro d.
        match &d with | m f end.
        match &m with | ml | m' end.
        -- ipso (modus aequans &ih, (conjoin &ml, &f)).
        --
          match &m' with | e | mr end.
          ++
            leibniz &e in &f.
            leibniz &f in &kx.
            ex (Ordered.Law.order.strict.irreflexivity &k &kx) quodlibet.
          ++
            let proof xb := &above &b &mr.
            leibniz &f in &xb.
            ex (Order.Partial.Strict.Law.asymmetry &k (&key &x) &kx &xb) quodlibet.
    + let proof kx := modus aequans (Ordered.Law.comparison.equality.specification &k (&key &x)), &cmp.
      divide et impera.
      * intro e.
        let proof xb := Option.Law.some.injectivity &e.
        leibniz <- &xb in |- *.
        ipso (conjoin (disjoin _, (disjoin (refl &x), _)), (symm &kx)).
      * intro d.
        match &d with | m f end.
        match &m with | ml | m' end.
        --
          let proof bx := &below &b &ml.
          leibniz &f, &kx in &bx.
          ex (Ordered.Law.order.strict.irreflexivity (&key &x) &bx) quodlibet.
        --
          match &m' with | e | mr end.
          ++
            leibniz &e in |- *.
            quod idem est.
          ++
            let proof xb := &above &b &mr.
            leibniz &f, &kx in &xb.
            ex (Ordered.Law.order.strict.irreflexivity (&key &x) &xb) quodlibet.
    + let proof xk
        := modus aequans (Ordered.Law.comparison.strict.transposition.specification &k (&key &x)), &cmp.
      let proof ih := &IHr &or.
      match (split &compare &key &k &r) with | introduction s1 rest2 end.
      match &rest2 with | introduction mid s2 end.
      simpl in &ih |- *.
      divide et impera.
      * intro e.
        modus aequans &ih, &e |- d.
        match &d with | mr f end.
        ipso (conjoin (disjoin _, (disjoin _, &mr)), &f).
      * intro d.
        match &d with | m f end.
        match &m with | ml | m' end.
        --
          let proof bx := &below &b &ml.
          leibniz &f in &bx.
          ex (Order.Partial.Strict.Law.asymmetry &k (&key &x) &bx &xk) quodlibet.
        --
          match &m' with | e | mr end.
          ++
            leibniz &e in &f.
            leibniz &f in &xk.
            ex (Ordered.Law.order.strict.irreflexivity &k &xk) quodlibet.
          ++ ipso (modus aequans &ih, (conjoin &mr, &f)).
Qed.

(* Tree.Avl.Law.splitting.above *)
Theorem above
  : forall {A : Type} {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
      Ordered.T compare lt ->
      forall (key : A -> K) (k : K) (t : Avl A) (c : A),
        Ordered lt (map key t)
        -> (Tree.Binary.Contains c
              (convert.into.tree (Product.second (Product.second (split compare key k t))))
            <-> Tree.Binary.Contains c (convert.into.tree t) /\ lt k (key c)).
Proof.
  intros A K compare lt C key k t c.
  match &t with | Leaf | Node (l by IHl) x (r by IHr) h end per Tree.Avl.induction.
  - intro o.
    divide et impera.
    + intro m.
      ex &m quodlibet.
    + intro d.
      match &d with | m g end.
      ex &m quodlibet.
  - intro o.
    match (order_decomposition &key &l &x &r &h &o) with | below rest end.
    match &rest with | above rest' end.
    match &rest' with | ol or end.
    simpl in |- *.
    match (&compare &k (&key &x)) with | | | end |- cmp.
    + let proof kx := modus aequans (Ordered.Law.comparison.strict.specification &k (&key &x)), &cmp.
      let proof ih := &IHl &ol.
      match (split &compare &key &k &l) with | introduction s1 rest2 end.
      match &rest2 with | introduction mid s2 end.
      simpl in &ih |- *.
      let proof lm := linking.membership &s2 &x &r &c.
      divide et impera.
      * intro ml'.
        modus aequans &lm, &ml' |- d.
        simpl in &d.
        match &d with | ms | d' end.
        --
          modus aequans &ih, &ms |- d''.
          match &d'' with | ml g end.
          ipso (conjoin (disjoin &ml, _), &g).
        --
          match &d' with | e | mr end.
          ++
            leibniz &e in |- *.
            ipso (conjoin (disjoin _, (disjoin (refl &x), _)), &kx).
          ++
            let proof kc := Ordered.transitivity &k (&key &x) (&key &c) &kx (&above &c &mr).
            ipso (conjoin (disjoin _, (disjoin _, &mr)), &kc).
      * intro d.
        match &d with | m g end.
        match &m with | ml | m' end.
        --
          let proof ms := modus aequans &ih, (conjoin &ml, &g).
          ipso (Biconditional.Law.backward.elimination &lm (disjoin &ms, _)).
        --
          match &m' with | e | mr end.
          ++
            let proof facto := Biconditional.Law.backward.elimination &lm (disjoin _, (disjoin &e, _)).
            ipso facto.
          ++
            let proof facto
              := Biconditional.Law.backward.elimination &lm (disjoin _, (disjoin _, &mr)).
            ipso facto.
    + let proof kx := modus aequans (Ordered.Law.comparison.equality.specification &k (&key &x)), &cmp.
      divide et impera.
      * intro mr.
        let proof xc := &above &c &mr.
        leibniz <- &kx in &xc.
        ipso (conjoin (disjoin _, (disjoin _, &mr)), &xc).
      * intro d.
        match &d with | m g end.
        match &m with | ml | m' end.
        --
          leibniz &kx in &g.
          ex (Order.Partial.Strict.Law.asymmetry (&key &c) (&key &x) (&below &c &ml) &g) quodlibet.
        --
          match &m' with | e | mr end.
          ++
            leibniz &e, &kx in &g.
            ex (Ordered.Law.order.strict.irreflexivity (&key &x) &g) quodlibet.
          ++ ipso &mr.
    + let proof xk
        := modus aequans (Ordered.Law.comparison.strict.transposition.specification &k (&key &x)), &cmp.
      let proof ih := &IHr &or.
      match (split &compare &key &k &r) with | introduction s1 rest2 end.
      match &rest2 with | introduction mid s2 end.
      simpl in &ih |- *.
      divide et impera.
      * intro ms.
        modus aequans &ih, &ms |- d.
        match &d with | mr g end.
        ipso (conjoin (disjoin _, (disjoin _, &mr)), &g).
      * intro d.
        match &d with | m g end.
        match &m with | ml | m' end.
        --
          let proof ck := Ordered.transitivity (&key &c) (&key &x) &k (&below &c &ml) &xk.
          ex (Order.Partial.Strict.Law.asymmetry (&key &c) &k &ck &g) quodlibet.
        --
          match &m' with | e | mr end.
          ++
            leibniz &e in &g.
            ex (Order.Partial.Strict.Law.asymmetry (&key &x) &k &xk &g) quodlibet.
          ++ ipso (modus aequans &ih, (conjoin &mr, &g)).
Qed.

Module preservation. (* Tree.Avl.Law.splitting.preservation *)

(* Tree.Avl.Law.splitting.preservation.measurement *)
Theorem measurement
  : forall {A : Type} {K : Type} (compare : K -> K -> Comparison) (key : A -> K) (k : K)
      (t : Avl A),
      Measured t
      -> Measured (Product.first (split compare key k t))
        /\ Measured (Product.second (Product.second (split compare key k t))).
Proof.
  intros A K compare key k t.
  match &t with | Leaf | Node (l by IHl) x (r by IHr) h end per Tree.Avl.induction.
  - intro mt.
    ipso (conjoin I, I).
  - intro mt.
    simpl in &mt.
    match &mt with | mh rest end.
    match &rest with | ml mr end.
    simpl in |- *.
    match (&compare &k (&key &x)) with | | | end.
    + let proof ih := &IHl &ml.
      match (split &compare &key &k &l) with | introduction s1 rest2 end.
      match &rest2 with | introduction mid s2 end.
      simpl in &ih |- *.
      match &ih with | m1 m2 end.
      ipso (conjoin &m1, (linking.preservation.measurement &s2 &x &r &m2 &mr)).
    + ipso (conjoin &ml, &mr).
    + let proof ih := &IHr &mr.
      match (split &compare &key &k &r) with | introduction s1 rest2 end.
      match &rest2 with | introduction mid s2 end.
      simpl in &ih |- *.
      match &ih with | m1 m2 end.
      ipso (conjoin (linking.preservation.measurement &l &x &s1 &ml &m1), &m2).
Qed.

(* Tree.Avl.Law.splitting.preservation.balance *)
Theorem balance
  : forall {A : Type} {K : Type} (compare : K -> K -> Comparison) (key : A -> K) (k : K)
      (t : Avl A),
      Measured t -> Balanced t
      -> Balanced (Product.first (split compare key k t))
        /\ Balanced (Product.second (Product.second (split compare key k t))).
Proof.
  intros A K compare key k t.
  match &t with | Leaf | Node (l by IHl) x (r by IHr) h end per Tree.Avl.induction.
  - intros mt bt.
    ipso (conjoin I, I).
  - intros mt bt.
    simpl in &mt, &bt.
    match &mt with | mh rest end.
    match &rest with | ml mr end.
    match &bt with | rel rest' end.
    match &rest' with | bl br end.
    simpl in |- *.
    match (&compare &k (&key &x)) with | | | end.
    + let proof ih := &IHl &ml &bl.
      let proof ms := splitting.preservation.measurement &compare &key &k &l &ml.
      match (split &compare &key &k &l) with | introduction s1 rest2 end.
      match &rest2 with | introduction mid s2 end.
      simpl in &ih, &ms |- *.
      match &ih with | b1 b2 end.
      match &ms with | m1 m2 end.
      let proof facto := conjoin &b1, (linking.preservation.balance &s2 &x &r &m2 &mr &b2 &br).
      ipso facto.
    + ipso (conjoin &bl, &br).
    + let proof ih := &IHr &mr &br.
      let proof ms := splitting.preservation.measurement &compare &key &k &r &mr.
      match (split &compare &key &k &r) with | introduction s1 rest2 end.
      match &rest2 with | introduction mid s2 end.
      simpl in &ih, &ms |- *.
      match &ih with | b1 b2 end.
      match &ms with | m1 m2 end.
      let proof facto := conjoin (linking.preservation.balance &l &x &s1 &ml &m1 &bl &b1), &b2.
      ipso facto.
Qed.

(* Tree.Avl.Law.splitting.preservation.order *)
Theorem order
  : forall {A : Type} {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
      Ordered.T compare lt ->
      forall (key : A -> K) (k : K) (t : Avl A),
        Ordered lt (map key t)
        -> Ordered lt (map key (Product.first (split compare key k t)))
          /\ Ordered lt (map key (Product.second (Product.second (split compare key k t)))).
Proof.
  intros A K compare lt C key k t.
  let proof transitive : forall (x : &K) (y : &K) (z : &K), &lt x y -> &lt y z -> &lt x z
    := Ordered.transitivity.
  match &t with | Leaf | Node (l by IHl) x (r by IHr) h end per Tree.Avl.induction.
  - intro o.
    ipso (conjoin I, I).
  - intro o.
    match (order_decomposition &key &l &x &r &h &o) with | below rest end.
    match &rest with | above rest' end.
    match &rest' with | ol or end.
    simpl in |- *.
    match (&compare &k (&key &x)) with | | | end.
    + let proof ih := &IHl &ol.
      lemma sub
        : forall (c : &A),
            Tree.Binary.Contains c
              (convert.into.tree (Product.second (Product.second (split &compare &key &k &l))))
            -> Tree.Binary.Contains c (convert.into.tree &l).
      {
        intros c m.
        modus aequans (splitting.above &C &key &k &l &c &ol), &m |- d.
        match &d with | ml g end.
        ipso &ml.
      }
      match (split &compare &key &k &l) with | introduction s1 rest2 end.
      match &rest2 with | introduction mid s2 end.
      simpl in &ih, &sub |- *.
      match &ih with | o1 o2 end.
      leibniz (mapping.commutation.linking &key &s2 &x &r) in |- *.
      let proof left
        := all_mapping &key (fun (y : &K) . &lt y (&key &x)) &s2
            (fun (c : &A) (m : Tree.Binary.Contains c (convert.into.tree &s2)) .
              &below c (&sub c &m)).
      let proof right := all_mapping &key (fun (y : &K) . &lt (&key &x) y) &r &above.
      let proof joined
        := linking.preservation.order
            &transitive (map &key &s2) (&key &x) (map &key &r)
            (conjoin &left, (conjoin &right, (conjoin &o2, &or))).
      ipso (conjoin &o1, &joined).
    + ipso (conjoin &ol, &or).
    + let proof ih := &IHr &or.
      lemma sub
        : forall (c : &A),
            Tree.Binary.Contains c (convert.into.tree (Product.first (split &compare &key &k &r)))
            -> Tree.Binary.Contains c (convert.into.tree &r).
      {
        intros c m.
        modus aequans (splitting.below &C &key &k &r &c &or), &m |- d.
        match &d with | mr g end.
        ipso &mr.
      }
      match (split &compare &key &k &r) with | introduction s1 rest2 end.
      match &rest2 with | introduction mid s2 end.
      simpl in &ih, &sub |- *.
      match &ih with | o1 o2 end.
      leibniz (mapping.commutation.linking &key &l &x &s1) in |- *.
      let proof left := all_mapping &key (fun (y : &K) . &lt y (&key &x)) &l &below.
      let proof right
        := all_mapping &key (fun (y : &K) . &lt (&key &x) y) &s1
            (fun (c : &A) (m : Tree.Binary.Contains c (convert.into.tree &s1)) .
              &above c (&sub c &m)).
      let proof joined
        := linking.preservation.order
            &transitive (map &key &l) (&key &x) (map &key &s1)
            (conjoin &left, (conjoin &right, (conjoin &ol, &o1))).
      ipso (conjoin &joined, &o2).
Qed.

End preservation. (* Tree.Avl.Law.splitting.preservation *)

End splitting. (* Tree.Avl.Law.splitting *)

Module iteration. (* Tree.Avl.Law.iteration *)

(* Tree.Avl.Law.iteration.specification *)
Theorem specification
  : forall {A : Type} (t : Avl A),
      List.convert.from.iterator (Iterable.seed t)
      = Tree.Binary.convert.into.list (convert.into.tree t).
Proof.
  intros A t.
  let proof facto
    := List.Law.conversion.iterator.identity (Tree.Binary.convert.into.list (convert.into.tree &t)).
  ipso facto.
Qed.

End iteration. (* Tree.Avl.Law.iteration *)

End Law. (* Tree.Avl.Law *)

(* A tree tells its values apart when its elements do. *)
Instance Avl_comparable
  : forall {A : Type} {C : Comparable A}, Comparable (Avl A) :=
  fun (A : Type) (C : Comparable A) .
    ({| Comparable.equal_to := equal_to Comparable.equal_to
      ; Comparable.reflection := Tree.Avl.Law.equality.reflection |}).

End Avl. (* Tree.Avl *)

Abbreviation Avl := Avl.T.

End Tree. (* Tree *)

Existing Instance Tree.Avl.Avl_comparable.

Existing Instance Tree.Avl.Tree_Avl_iterable.

Instance Tree_Avl_sized
  : forall {A : Type}, Sized (Tree.Avl A) :=
  fun (A : Type) .
    ({| Sized.cardinality :=
          fun (t : Tree.Avl A) . Tree.Binary.size (Tree.Avl.convert.into.tree t) |}).

Instance Tree_Avl_container
  : forall {A : Type}, Container (Tree.Avl A) A :=
  fun (A : Type) . ({| Container.Contains := @Tree.Avl.Contains A |}).
