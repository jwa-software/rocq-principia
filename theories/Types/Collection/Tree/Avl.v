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
From Principia Require Import Types.Typeclass.Add.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.
From Principia Require Import Types.Typeclass.Increment.
From Principia Require Import Types.Typeclass.Into.
From Principia Require Import Types.Typeclass.Iterable.
From Principia Require Import Types.Typeclass.Membership.
From Principia Require Import Types.Typeclass.Or.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Sized.

#[local]
Unset Elimination Schemes.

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
Inductive T (A : \Universe) : \Universe :=
  | Leaf : T A
  | Node : T A -> A -> T A -> \Nat0.Fast -> T A.

#[global]
Arguments Leaf {A}.
#[global]
Arguments Node {A} l a r h.

#[export]
Abbreviation Avl := T.

#[local]
Open Scope principia_nat0_fast_scope.

(* The eliminator that [match ... by] takes, written out. Each hypothesis
 * stands right after the subtree it is about.
 *)
(* Tree.Avl.induction *)
Definition induction
  : \forall (A : \Universe) (P : Avl A -> \Prop),
      P Leaf ->
      (\forall (l : Avl A), P l ->
        \forall (a : A) (r : Avl A), P r -> \forall (h : \Nat0.Fast), P (Node l a r h)) ->
      (\forall (t : Avl A), P t)
  := \fun (A : \Universe) (P : Avl A -> \Prop) (base : P Leaf)
      (step : \forall (l : Avl A), P l ->
        \forall (a : A) (r : Avl A), P r -> \forall (h : \Nat0.Fast), P (Node l a r h)) .
      fix go (t : Avl A) : P t :=
        match t with
        | Leaf         => base
        | Node l a r h => step l (go l) a r (go r) h
        end.

(* The stored height, read in one step; a leaf has height zero. *)
(* Tree.Avl.height *)
(* [\forall {A : \Universe}, Avl A -> \Nat0.Fast] *)
Definition height := \fun {A : \Universe} (t : Avl A) .
  match t with
  | Tree.Avl.Leaf         => Nat0.Fast.Zero
  | Tree.Avl.Node _ _ _ h => h
  end.

(* A node over [l] and [r] whose stored height is one above the higher of
 * the two.
 *)
(* Tree.Avl.node *)
(* [\forall {A : \Universe}, Avl A -> A -> Avl A -> Avl A] *)
Definition node := \fun {A : \Universe} (l : Avl A) (a : A) (r : Avl A) .
  Tree.Avl.Node l a r (\increment (\max (height l) (height r))).

(* The same tree without its heights. *)
#[export]
Instance Tree_Avl_into_tree
  : \forall {A : \Universe}, Avl A \Into Tree.Binary A :=
  \fun (A : \Universe) .
    ({| Into.into :=
        \fun (t : Avl A) .
          (fix tree (t : Avl A) : Tree.Binary A :=
            match t with
            | Tree.Avl.Leaf         => Tree.Binary.Leaf
            | Tree.Avl.Node l a r _ => Tree.Binary.Node (tree l) a (tree r)
            end)
            t |}).

Module Proposition. (* Tree.Avl.Proposition *)

(* [a] is an element of [t], read on the tree without its heights. *)
(* Tree.Avl.Proposition.BelongsTo *)
(* [\forall {A : \Universe}, A -> Avl A -> \Prop] *)
Definition BelongsTo :=
  \fun {A : \Universe} (a : A) (t : Avl A) .
    Tree.Binary.Proposition.BelongsTo a (t \into Tree.Binary A).

#[global]
Arguments BelongsTo : simpl never.

(* Every stored height is right: at each node, one above the higher of the
 * heights its two subtrees store. A tree built by hand may store any number,
 * so this is a proposition about a tree, not a property of the type; with
 * it, the stored height is the height of the tree without its heights, by
 * [measurement.specification].
 *)
(* Tree.Avl.Proposition.Measured *)
(* [\forall {A : \Universe}, Avl A -> \Prop] *)
Fixpoint Measured {A : \Universe} (t : Avl A) : \Prop :=
  match t with
  | Tree.Avl.Leaf         => \Verum
  | Tree.Avl.Node l _ r h => h = (\increment (\max (height l) (height r))) \Conjunction Measured l
    \Conjunction Measured r
  end.

(* At each node the heights of the two subtrees are equal or one apart. Each
 * case is an equation, so that a proof meets no inequality.
 *)
(* Tree.Avl.Proposition.Balanced *)
(* [\forall {A : \Universe}, Avl A -> \Prop] *)
Fixpoint Balanced {A : \Universe} (t : Avl A) : \Prop :=
  match t with
  | Tree.Avl.Leaf         => \Verum
  | Tree.Avl.Node l _ r _ =>
      (height l = height r \Disjunction height l = (\increment (height r))
        \Disjunction height r = (\increment (height l)))
      \Conjunction Balanced l
      \Conjunction Balanced r
  end.

(* The order of a search tree, read on the tree without its heights: at
 * every node the left subtree holds what is below the node's element, and
 * the right subtree what is above it.
 *)
(* Tree.Avl.Proposition.Ordered *)
(* [\forall {A : \Universe}, (A -> A -> \Prop) -> Avl A -> \Prop] *)
Definition Ordered := \fun {A : \Universe} (R : A -> A -> \Prop) (t : Avl A) .
  Tree.Bst.Proposition.Ordered R (t \into Tree.Binary A).

End Proposition. (* Tree.Avl.Proposition *)

Module test. (* Tree.Avl.test *)

(* The test that a tree is [Proposition.Measured], answered as a [Bool]. *)
(* Tree.Avl.test.measured *)
(* [\forall {A : \Universe}, Avl A -> \Bool] *)
Fixpoint measured {A : \Universe} (t : Avl A) : \Bool :=
  match t with
  | Tree.Avl.Leaf         => true
  | Tree.Avl.Node l _ r h =>
      (h == (\increment (\max (height l) (height r)))) \and
        ((measured l) \and (measured r))
  end.

(* The test that a tree is [Proposition.Balanced], answered as a [Bool]. *)
(* Tree.Avl.test.balanced *)
(* [\forall {A : \Universe}, Avl A -> \Bool] *)
Fixpoint balanced {A : \Universe} (t : Avl A) : \Bool :=
  match t with
  | Tree.Avl.Leaf         => true
  | Tree.Avl.Node l _ r _ =>
      (((height l) == (height r)) \or
          (((height l) == (\increment (height r)))
            \or ((height r) == (\increment (height l))))) \and
        ((balanced l) \and (balanced r))
  end.

(* The test that a tree is ordered, read on the tree without its heights. *)
(* Tree.Avl.test.ordered *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered.Ordered R -> Avl A -> \Bool]
 *)
Definition ordered
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
    (t : Avl A) .
  Tree.Bst.test.ordered (t \into Tree.Binary A).

(* The three tests at once: a tree that passes is one that [insert] and
 * [remove] keep in shape.
 *)
(* Tree.Avl.test.valid *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered.Ordered R -> Avl A -> \Bool]
 *)
Definition valid
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
    (t : Avl A) .
  (test.measured t) \and ((test.balanced t) \and (test.ordered t)).

End test. (* Tree.Avl.test *)

(* [a <=> b] picks one subtree at each node, so the search follows one path
 * from the root down. Its answer is the tree's membership only where the
 * tree is [Proposition.Ordered].
 *)
(* Tree.Avl.belongs_to *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered.Ordered R -> A -> Avl A -> \Bool]
 *)
Fixpoint belongs_to {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
  (a : A) (t : Avl A) : \Bool :=
  match t with
  | Tree.Avl.Leaf         => false
  | Tree.Avl.Node l b r _ =>
      match (a <=> b) with
      | Comparison.Less    => belongs_to a l
      | Comparison.Equal   => true
      | Comparison.Greater => belongs_to a r
      end
  end.

#[export]
Instance Tree_Avl_membership
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R},
      Membership (Avl A) A :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered.Ordered R) .
    ({| Membership.belongs_to := @belongs_to A E R O |}).

(* The same shape and the same stored heights, and [tester] passes the two
 * elements at each node. [tester] is bound outside the [fix], so the
 * recursion carries the two trees only.
 *)
(* Tree.Avl.equal_to *)
(* [\forall {A : \Universe}, (A -> A -> \Bool) -> Avl A -> Avl A -> \Bool] *)
Definition equal_to := \fun {A : \Universe} (tester : A -> A -> \Bool) .
  fix go (t : Avl A) (u : Avl A) : \Bool :=
    match t, u with
    | Leaf,             Leaf             => true
    | Node l1 a1 r1 h1, Node l2 a2 r2 h2 =>
        (go l1 l2 \and (tester a1 a2 \and (go r1 r2 \and (h1 == h2))))
    | _,                _                => false
    end.

Module hash. (* Tree.Avl.hash *)

(* [t] read into a hasher as [Tree.Binary.hash.absorb] reads a tree, each
 * node followed by its height by [Nat0.Fast.hash.absorb], since [equal_to]
 * compares the heights too.
 *)
(* Tree.Avl.hash.absorb *)
(* [\forall {A : \Universe} {S : \Universe} {Code : \Universe},
 *    Hasher S Code -> (A -> S -> S) -> Avl A -> S -> S]
 *)
Definition absorb := \fun {A : \Universe} {S : \Universe} {Code : \Universe} {H : Hasher S Code}
                    (absorber : A -> S -> S) .
  fix go (t : Avl A) (s : S) : S :=
    match t with
    | Leaf         => Hasher.absorb false s
    | Node l a r h => Nat0.Fast.hash.absorb h (go r (absorber a (go l (Hasher.absorb true s))))
    end.

End hash. (* Tree.Avl.hash *)

Module rotate. (* Tree.Avl.rotate *)

(* A node whose left subtree stands two above its right one, rebuilt one
 * level lower on the left. Where the left subtree's own right subtree is the
 * higher, its root comes up to the top: a double rotation. Otherwise the
 * left subtree's root does: a single one.
 *)
(* Tree.Avl.rotate.right *)
(* [\forall {A : \Universe}, Avl A -> A -> Avl A -> Avl A] *)
Definition right := \fun {A : \Universe} (l : Avl A) (a : A) (r : Avl A) .
  match l with
  | Tree.Avl.Leaf           => node l a r
  | Tree.Avl.Node ll b lr _ =>
      match ((height lr) == (\increment (height ll))) with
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
(* [\forall {A : \Universe}, Avl A -> A -> Avl A -> Avl A] *)
Definition left := \fun {A : \Universe} (l : Avl A) (a : A) (r : Avl A) .
  match r with
  | Tree.Avl.Leaf           => node l a r
  | Tree.Avl.Node rl b rr _ =>
      match ((height rl) == (\increment (height rr))) with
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
(* [\forall {A : \Universe}, Avl A -> A -> Avl A -> Avl A] *)
Definition balance := \fun {A : \Universe} (l : Avl A) (a : A) (r : Avl A) .
  match ((height l) == (\increment (\increment (height r)))) with
  | true  => rotate.right l a r
  | false =>
      match ((height r) == (\increment (\increment (height l)))) with
      | true  => rotate.left l a r
      | false => node l a r
      end
  end.

(* [insert] walks the path that the comparison picks, puts [a] at the leaf
 * it ends on, and rebalances each node on the way back up. An element the
 * tree already holds is not added again.
 *)
(* Tree.Avl.insert *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered.Ordered R -> A -> Avl A -> Avl A]
 *)
Fixpoint insert {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
  (a : A) (t : Avl A) : Avl A :=
  match t with
  | Tree.Avl.Leaf         => node Tree.Avl.Leaf a Tree.Avl.Leaf
  | Tree.Avl.Node l b r h =>
      match (a <=> b) with
      | Comparison.Less    => balance (insert a l) b r
      | Comparison.Equal   => Tree.Avl.Node l b r h
      | Comparison.Greater => balance l b (insert a r)
      end
  end.

Module get. (* Tree.Avl.get *)

(* The first element in order, the leftmost one; [None] on a leaf. *)
(* Tree.Avl.get.minimum *)
(* [\forall {A : \Universe}, Avl A -> Option A] *)
Fixpoint minimum {A : \Universe} (t : Avl A) : Option A :=
  match t with
  | Tree.Avl.Leaf         => None
  | Tree.Avl.Node l a _ _ =>
      match minimum l with
      | None   => Some a
      | Some m => Some m
      end
  end.

(* The last element in order, the rightmost one; [None] on a leaf. *)
(* Tree.Avl.get.maximum *)
(* [\forall {A : \Universe}, Avl A -> Option A] *)
Fixpoint maximum {A : \Universe} (t : Avl A) : Option A :=
  match t with
  | Tree.Avl.Leaf         => None
  | Tree.Avl.Node _ a r _ =>
      match maximum r with
      | None   => Some a
      | Some m => Some m
      end
  end.

End get. (* Tree.Avl.get *)

Module remove. (* Tree.Avl.remove *)

(* The tree without its first element in order, the leftmost one, each node on the way back up
 * rebalanced; a leaf stays a leaf.
 *)
(* Tree.Avl.remove.minimum *)
(* [\forall {A : \Universe}, Avl A -> Avl A] *)
Fixpoint minimum {A : \Universe} (t : Avl A) : Avl A :=
  match t with
  | Tree.Avl.Leaf                     => Tree.Avl.Leaf
  | Tree.Avl.Node Tree.Avl.Leaf _ r _ => r
  | Tree.Avl.Node l a r _             => balance (minimum l) a r
  end.

#[global]
Arguments minimum : simpl never.

(* The tree without its last element in order, the rightmost one, each node on the way back up
 * rebalanced; a leaf stays a leaf.
 *)
(* Tree.Avl.remove.maximum *)
(* [\forall {A : \Universe}, Avl A -> Avl A] *)
Fixpoint maximum {A : \Universe} (t : Avl A) : Avl A :=
  match t with
  | Tree.Avl.Leaf                     => Tree.Avl.Leaf
  | Tree.Avl.Node l _ Tree.Avl.Leaf _ => l
  | Tree.Avl.Node l a r _             => balance l a (maximum r)
  end.

#[global]
Arguments maximum : simpl never.

End remove. (* Tree.Avl.remove *)

(* One tree out of two, for an [l] that lies wholly below [r]: the smallest
 * element of [r] becomes the root, the one element that may stand between
 * the two.
 *)
(* Tree.Avl.join *)
(* [\forall {A : \Universe}, Avl A -> Avl A -> Avl A] *)
Definition join := \fun {A : \Universe} (l : Avl A) (r : Avl A) .
  match get.minimum r with
  | None   => l
  | Some m => balance l m (remove.minimum r)
  end.

(* [remove] walks the path that the comparison picks. Where it finds [a],
 * the node goes and its two subtrees are joined; each node on the way back
 * up is rebalanced.
 *)
(* Tree.Avl.remove *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered.Ordered R -> A -> Avl A -> Avl A]
 *)
Fixpoint remove {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
  (a : A) (t : Avl A) : Avl A :=
  match t with
  | Tree.Avl.Leaf         => Tree.Avl.Leaf
  | Tree.Avl.Node l b r _ =>
      match (a <=> b) with
      | Comparison.Less    => balance (remove a l) b r
      | Comparison.Equal   => join l r
      | Comparison.Greater => balance l b (remove a r)
      end
  end.

(* [map] applies [f] to every element and keeps the shape and the stored
 * heights.
 *)
(* Tree.Avl.map *)
(* [\forall {A : \Universe} {B : \Universe}, (A -> B) -> Avl A -> Avl B] *)
Fixpoint map {A : \Universe} {B : \Universe} (f : A -> B) (t : Avl A) : Avl B :=
  match t with
  | Tree.Avl.Leaf         => Tree.Avl.Leaf
  | Tree.Avl.Node l a r h => Tree.Avl.Node (map f l) (f a) (map f r) h
  end.

(* The element whose key is the greatest at or below [k], found on the one
 * path that [(<=>) k] picks; [None] where every key is above [k].
 *)
(* Tree.Avl.floor *)
(* [\forall {A : \Universe} {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *    Ordered.Ordered R -> (A -> K) -> K -> Avl A -> Option A]
 *)
Fixpoint floor {A : \Universe} {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
  {O : Ordered.Ordered R} (key : A -> K) (k : K) (t : Avl A) : Option A :=
  match t with
  | Tree.Avl.Leaf         => None
  | Tree.Avl.Node l b r _ =>
      match (k <=> (key b)) with
      | Comparison.Less    => floor key k l
      | Comparison.Equal   => Some b
      | Comparison.Greater =>
          match floor key k r with
          | None   => Some b
          | Some c => Some c
          end
      end
  end.

(* The element whose key is the least at or above [k], found on the one
 * path that [(<=>) k] picks; [None] where every key is below [k].
 *)
(* Tree.Avl.ceiling *)
(* [\forall {A : \Universe} {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *    Ordered.Ordered R -> (A -> K) -> K -> Avl A -> Option A]
 *)
Fixpoint ceiling {A : \Universe} {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
  {O : Ordered.Ordered R} (key : A -> K) (k : K) (t : Avl A) : Option A :=
  match t with
  | Tree.Avl.Leaf         => None
  | Tree.Avl.Node l b r _ =>
      match (k <=> (key b)) with
      | Comparison.Less    =>
          match ceiling key k l with
          | None   => Some b
          | Some c => Some c
          end
      | Comparison.Equal   => Some b
      | Comparison.Greater => ceiling key k r
      end
  end.

Module link. (* Tree.Avl.link *)

(* [l], then [a], then [r], for an [l] more than one level above [r]: the
 * walk goes down the right side of [l] to a subtree no more than one level
 * above [r], puts the node over it there, and rebalances each node on the
 * way back up.
 *)
(* Tree.Avl.link.right *)
(* [\forall {A : \Universe}, Avl A -> A -> Avl A -> Avl A] *)
Fixpoint right {A : \Universe} (l : Avl A) (a : A) (r : Avl A) : Avl A :=
  match ((\increment (height r)) <=> (height l)) with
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
(* [\forall {A : \Universe}, Avl A -> A -> Avl A -> Avl A] *)
Fixpoint left {A : \Universe} (l : Avl A) (a : A) (r : Avl A) : Avl A :=
  match ((\increment (height l)) <=> (height r)) with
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
(* [\forall {A : \Universe}, Avl A -> A -> Avl A -> Avl A] *)
Definition link := \fun {A : \Universe} (l : Avl A) (a : A) (r : Avl A) .
  match ((height l) <=> (height r)) with
  | Comparison.Less    => link.left l a r
  | Comparison.Equal   => link.right l a r
  | Comparison.Greater => link.right l a r
  end.

(* The elements whose key is below [k], the element whose key is [k] if
 * there is one, and the elements whose key is above [k]. The walk follows
 * the one path that [(<=>) k] picks and joins the pieces with [link] on
 * the way back up.
 *)
(* Tree.Avl.split *)
(* [\forall {A : \Universe} {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *    Ordered.Ordered R -> (A -> K) -> K -> Avl A
 *    -> (Avl A) \Product ((Option A) \Product (Avl A))]
 *)
Fixpoint split {A : \Universe} {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
  {O : Ordered.Ordered R} (key : A -> K) (k : K) (t : Avl A)
  : (Avl A) \Product ((Option A) \Product (Avl A)) :=
  match t with
  | Tree.Avl.Leaf         =>
      (Tree.Avl.Leaf \product (None \product Tree.Avl.Leaf))
  | Tree.Avl.Node l b r _ =>
      match (k <=> (key b)) with
      | Comparison.Less    =>
          match split key k l with
          | below \product (middle \product above) =>
              (below \product (middle \product (link above b r)))
          end
      | Comparison.Equal   => (l \product ((Some b) \product r))
      | Comparison.Greater =>
          match split key k r with
          | below \product (middle \product above) =>
              ((link l b below) \product (middle \product above))
          end
      end
  end.

(* A tree walks as the list of its elements in order, its heights left out. *)
#[export]
Instance Tree_Avl_iterable
  : \forall {A : \Universe}, Iterable (Avl A) A :=
  \fun (A : \Universe) .
    ({| Iterable.State := \List[A]
      ; Iterable.seed := \fun (t : Avl A) . t \into Tree.Binary A \into \List[A]
      ; Iterable.iterator :=
          {| Iterator.curr := \fun (l : \List[A]) . List.head l
           ; Iterator.next := \fun (l : \List[A]) . List.pop l
           ; Iterator.wf   := List.wf |} |}).

Module Law. (* Tree.Avl.Law *)

Module conversion. (* Tree.Avl.Law.conversion *)

Module into. (* Tree.Avl.Law.conversion.into *)

Module tree. (* Tree.Avl.Law.conversion.into.tree *)

Module case. (* Tree.Avl.Law.conversion.into.tree.case *)

(* Tree.Avl.Law.conversion.into.tree.case.base *)
Theorem base
  : \forall {A : \Universe}, (Tree.Avl.Leaf : Avl A) \into Tree.Binary A = Tree.Binary.Leaf.
Proof.
  intro A.
  quod idem est.
Qed.

(* Tree.Avl.Law.conversion.into.tree.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (l : Avl A) (a : A) (r : Avl A) (h : \Nat0.Fast),
      (Tree.Avl.Node l a r h) \into Tree.Binary A
      = Tree.Binary.Node (l \into Tree.Binary A) a (r \into Tree.Binary A).
Proof.
  intros A l a r h.
  quod idem est.
Qed.

End case. (* Tree.Avl.Law.conversion.into.tree.case *)

End tree. (* Tree.Avl.Law.conversion.into.tree *)

End into. (* Tree.Avl.Law.conversion.into *)

Module membership. (* Tree.Avl.Law.conversion.membership *)

Module case. (* Tree.Avl.Law.conversion.membership.case *)

(* Tree.Avl.Law.conversion.membership.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (a : A) (l : Avl A) (b : A) (r : Avl A) (h : \Nat0.Fast),
      (Tree.Binary.Proposition.BelongsTo a ((Tree.Avl.Node l b r h) \into Tree.Binary A))
      = (Tree.Binary.Proposition.BelongsTo a (l \into Tree.Binary A) \Disjunction a = b
          \Disjunction Tree.Binary.Proposition.BelongsTo a (r \into Tree.Binary A)).
Proof.
  intros A a l b r h.
  quod idem est.
Qed.

End case. (* Tree.Avl.Law.conversion.membership.case *)

(* Tree.Avl.Law.conversion.membership.construction *)
Theorem construction
  : \forall {A : \Universe} (a : A) (l : Avl A) (b : A) (r : Avl A),
      (Tree.Binary.Proposition.BelongsTo a ((node l b r) \into Tree.Binary A))
      = (Tree.Binary.Proposition.BelongsTo a (l \into Tree.Binary A) \Disjunction a = b
          \Disjunction Tree.Binary.Proposition.BelongsTo a (r \into Tree.Binary A)).
Proof.
  intros A a l b r.
  quod idem est.
Qed.

End membership. (* Tree.Avl.Law.conversion.membership *)

End conversion. (* Tree.Avl.Law.conversion *)

Module membership. (* Tree.Avl.Law.membership *)

(* Tree.Avl.Law.membership.specification *)
Theorem specification
  : \forall {A : \Universe} (a : A) (t : Avl A),
      Proposition.BelongsTo a t \Biconditional Tree.Binary.Proposition.BelongsTo a (t \into Tree.Binary A).
Proof.
  intros A a t.
  ipso (Biconditional.Law.reflexivity _).
Qed.

End membership. (* Tree.Avl.Law.membership *)

(* The height of a node's binary tree, from its subtrees'. *)
#[local]
Lemma height_node
  : \forall {A : \Universe} (l : Avl A) (a : A) (r : Avl A) (h : \Nat0.Fast),
      Tree.Binary.height ((Tree.Avl.Node l a r h) \into Tree.Binary A)
      = \increment
          (\max (Tree.Binary.height (l \into Tree.Binary A))
            (Tree.Binary.height (r \into Tree.Binary A))).
Proof.
  intros A l a r h.
  ipso
    (Tree.Binary.Law.height.case.recurrence
      (l \into Tree.Binary A) a (r \into Tree.Binary A)).
Qed.

Module construction. (* Tree.Avl.Law.construction *)

(* Tree.Avl.Law.construction.measurement *)
Theorem measurement
  : \forall {A : \Universe} (l : Avl A) (a : A) (r : Avl A),
      Proposition.Measured l -> Proposition.Measured r -> Proposition.Measured (node l a r).
Proof.
  intros A l a r ml mr.
  unfold node in |- *.
  simpl.
  ipso ((refl _) \conj (ml \conj mr)).
Qed.

End construction. (* Tree.Avl.Law.construction *)

Module measurement. (* Tree.Avl.Law.measurement *)

(* Tree.Avl.Law.measurement.specification *)
Theorem specification
  : \forall {A : \Universe} (t : Avl A),
    Proposition.Measured t -> height t = Tree.Binary.height (t \into Tree.Binary A).
Proof.
  intros A t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) h end by Tree.Avl.induction.
  - intro m.
    quod idem est.
  - intro m.
    let proof m0 := simpl m.
    match m0 with | e m' end.
    match m' with | ml mr end.
    modus ponens IHl, ml |- el.
    modus ponens IHr, mr |- er.
    leibniz (height_node l a r h) in |- *.
    simpl.
    leibniz
      -> e,
      -> el,
      -> er
      in |- *.
    quod idem est.
Qed.

(* Tree.Avl.Law.measurement.reflection *)
Theorem reflection
  : \forall {A : \Universe} (t : Avl A), Assert (test.measured t) \Biconditional Proposition.Measured t.
Proof.
  intros A t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) h end by Tree.Avl.induction.
  - simpl.
    ipso (Biconditional.Law.reflexivity _).
  - simpl.
    let proof q
      := Biconditional.Law.transitivity
          (Assert.Law.specification (h == (\increment (\max (height l) (height r)))))
          (Setoid.Decidable.reflection
            h (\increment (\max (height l) (height r)))).
    divide et impera.
    + intro w.
      modus aequans (Assert.Law.conjunction _ _), w |- w1.
      match w1 with | he w2 end.
      modus aequans (Assert.Law.conjunction _ _), w2 |- w3.
      match w3 with | ml mr end.
      let proof facto
        := (modus aequans q, he) \conj
            ((modus aequans IHl, ml) \conj (modus aequans IHr, mr)).
      ipso facto.
    + intro w.
      match w with | e w2 end.
      match w2 with | ml mr end.
      modus aequans q, e |- he.
      modus aequans IHl, ml |- il.
      modus aequans IHr, mr |- ir.
      modus aequans (Assert.Law.conjunction _ _), (il \conj ir) |- w3.
      ipso (modus aequans (Assert.Law.conjunction _ _), (he \conj w3)).
Qed.

End measurement. (* Tree.Avl.Law.measurement *)

(* The laws of the rule [Proposition.Balanced], under a noun of their own: [balance]
 * and [balancing] are the operation and its laws.
 *)
Module equilibrium. (* Tree.Avl.Law.equilibrium *)

(* Tree.Avl.Law.equilibrium.reflection *)
Theorem reflection
  : \forall {A : \Universe} (t : Avl A), Assert (test.balanced t) \Biconditional Proposition.Balanced t.
Proof.
  intros A t.
  lemma equation
    : \forall (m : \Nat0.Fast) (n : \Nat0.Fast), Assert (m == n) \Biconditional m = n.
  {
    intros m n.
    let proof facto
      := Biconditional.Law.transitivity
          (Assert.Law.specification (m == n))
          (Setoid.Decidable.reflection m n).
    ipso facto.
  }
  match t with | Leaf | Node (l by IHl) a (r by IHr) h end by Tree.Avl.induction.
  - simpl.
    ipso (Biconditional.Law.reflexivity _).
  - simpl.
    lemma rel
      : Assert
          (((height l) == (height r)) \or
            (((height l) == (\increment (height r))) \or
              ((height r) == (\increment (height l)))))
        \Biconditional height l = height r
          \Disjunction height l = (\increment (height r))
          \Disjunction height r = (\increment (height l)).
    {
      let proof d1
        := Assert.Law.disjunction
            ((height l) == (height r))
            (((height l) == (\increment (height r))) \or
              ((height r) == (\increment (height l)))).
      let proof d2
        := Assert.Law.disjunction
            ((height l) == (\increment (height r)))
            ((height r) == (\increment (height l))).
      divide et impera.
      - intro w.
        modus aequans d1, w |- w1.
        match w1 with | e | w2 end.
        + ipso ((modus aequans (equation _ _), e) \disj _).
        + modus aequans d2, w2 |- w3.
          match w3 with | e | e end.
          * ipso (_ \disj ((modus aequans (equation _ _), e) \disj _)).
          * ipso (_ \disj (_ \disj (modus aequans (equation _ _), e))).
      - intro w.
        match w with | e | w2 end.
        + modus aequans (equation (height l) (height r)), e |- t.
          modus aequans d1, (t \disj _) |- done.
          ipso done.
        + match w2 with | e | e end.
          * modus aequans (equation (height l) (\increment (height r))), e |- t.
            modus aequans d2, (t \disj _) |- t'.
            modus aequans d1, (_ \disj t') |- done.
            ipso done.
          * modus aequans (equation (height r) (\increment (height l))), e |- t.
            modus aequans d2, (_ \disj t) |- t'.
            modus aequans d1, (_ \disj t') |- done.
            ipso done.
    }
    divide et impera.
    + intro w.
      modus aequans (Assert.Law.conjunction _ _), w |- w1.
      match w1 with | hr w2 end.
      modus aequans (Assert.Law.conjunction _ _), w2 |- w3.
      match w3 with | bl br end.
      let proof facto
        := (modus aequans rel, hr) \conj
            ((modus aequans IHl, bl) \conj (modus aequans IHr, br)).
      ipso facto.
    + intro w.
      match w with | e w2 end.
      match w2 with | bl br end.
      modus aequans rel, e |- hr.
      modus aequans IHl, bl |- il.
      modus aequans IHr, br |- ir.
      modus aequans (Assert.Law.conjunction _ _), (il \conj ir) |- w3.
      ipso (modus aequans (Assert.Law.conjunction _ _), (hr \conj w3)).
Qed.

End equilibrium. (* Tree.Avl.Law.equilibrium *)

Module order. (* Tree.Avl.Law.order *)

(* Tree.Avl.Law.order.reflection *)
Theorem reflection
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (t : Avl A), Assert (test.ordered t) \Biconditional Proposition.Ordered R t.
Proof.
  intros A E R O t.
  ipso (Tree.Bst.Law.order.reflection (t \into Tree.Binary A)).
Qed.

End order. (* Tree.Avl.Law.order *)

Module validity. (* Tree.Avl.Law.validity *)

(* Tree.Avl.Law.validity.reflection *)
Theorem reflection
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (t : Avl A),
        Assert (test.valid t)
          \Biconditional Proposition.Measured t \Conjunction Proposition.Balanced t \Conjunction Proposition.Ordered R t.
Proof.
  intros A E R O t.
  let proof qm := measurement.reflection t.
  let proof qb := equilibrium.reflection t.
  let proof qo := order.reflection t.
  unfold test.valid in |- *.
  divide et impera.
  - intro w.
    modus aequans (Assert.Law.conjunction _ _), w |- w1.
    match w1 with | m w2 end.
    modus aequans (Assert.Law.conjunction _ _), w2 |- w3.
    match w3 with | b o end.
    let proof facto
      := (modus aequans qm, m) \conj
          ((modus aequans qb, b) \conj (modus aequans qo, o)).
    ipso facto.
  - intro w.
    match w with | m w2 end.
    match w2 with | b o end.
    modus aequans qm, m |- am.
    modus aequans qb, b |- ab.
    modus aequans qo, o |- ao.
    modus aequans (Assert.Law.conjunction _ _), (ab \conj ao) |- w3.
    ipso (modus aequans (Assert.Law.conjunction _ _), (am \conj w3)).
Qed.

End validity. (* Tree.Avl.Law.validity *)

Module search. (* Tree.Avl.Law.search *)

(* Tree.Avl.Law.search.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (a : A) (t : Avl A),
        Proposition.Ordered R t
          -> ((a \belongs_to t) = true \Biconditional Tree.Binary.Proposition.BelongsTo a (t \into Tree.Binary A)).
Proof.
  intros A E R O a t.
  lemma same : (a \belongs_to t) = Tree.Bst.belongs_to a (t \into Tree.Binary A).
  {
    match t with | Leaf | Node (l by IHl) b (r by IHr) h end by Tree.Avl.induction;
      try? [quod idem est].
    unfold (_ \belongs_to _) in |- *.
    simpl.
    match (a <=> b) with | Less | Equal | Greater end |- c.
    - ipso IHl.
    - quod idem est.
    - ipso IHr.
  }
  intro o.
  leibniz same in |- *.
  ipso (Tree.Bst.Law.search.specification a (t \into Tree.Binary A) o).
Qed.

End search. (* Tree.Avl.Law.search *)

(* Laws of [Nat0] stated for [Nat0.Fast], which the proofs below share. *)
(* Tree.Avl.Law.incrementation_injectivity *)
#[local]
Lemma incrementation_injectivity
  : \forall (m : \Nat0.Fast) (n : \Nat0.Fast), (\increment m) = (\increment n) -> m = n.
Proof.
  intros m n e.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in e |- *.
  ipso (Nat0.Law.incrementation.injectivity e).
Qed.

(* Tree.Avl.Law.incrementation_order_extensivity *)
#[local]
Lemma incrementation_order_extensivity : \forall (n : \Nat0.Fast), n < (\increment n).
Proof.
  intros n.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
  ipso (Nat0.Law.incrementation.order.extensivity _).
Qed.

(* Tree.Avl.Law.incrementation_order_positivity *)
#[local]
Lemma incrementation_order_positivity : \forall (n : \Nat0.Fast), 0 < (\increment n).
Proof.
  intros n.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
  ipso (Nat0.Law.incrementation.order.positivity _).
Qed.

(* Tree.Avl.Law.order_strict_distinction *)
#[local]
Lemma order_strict_distinction : \forall (m : \Nat0.Fast) (n : \Nat0.Fast), m < n -> \neg (m = n).
Proof.
  intros m n lt.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in lt |- *.
  ipso (Nat0.Law.order.strict.distinction lt).
Qed.

(* Tree.Avl.Law.incrementation_order_twice *)
#[local]
Lemma incrementation_order_twice : \forall (n : \Nat0.Fast), n < (\increment (\increment n)).
Proof.
  intros n.
  let proof facto
    := Ordered.transitivity n (\increment n) (\increment (\increment n))
        (incrementation_order_extensivity n) (incrementation_order_extensivity (\increment n)).
  ipso facto.
Qed.

(* Tree.Avl.Law.incrementation_order_thrice *)
#[local]
Lemma incrementation_order_thrice : \forall (n : \Nat0.Fast),
  n < (\increment (\increment (\increment n))).
Proof.
  intros n.
  let proof facto
    := Ordered.transitivity n (\increment n) (\increment (\increment (\increment n)))
        (incrementation_order_extensivity n) (incrementation_order_twice (\increment n)).
  ipso facto.
Qed.

(* Tree.Avl.Law.maximum_incrementation_left *)
#[local]
Lemma maximum_incrementation_left
  : \forall (n : \Nat0.Fast), \max (\increment n) n = (\increment n).
Proof.
  intros n.
  lemma r : Closure.Reflexive Nat0.Fast.Proposition.LessThan n (\increment n).
  {
    ipso (Closure.Reflexive.Step (incrementation_order_extensivity n)).
  }
  ipso (modus aequans (Ordered.Law.maximum.specification (\increment n) n), r).
Qed.

(* Tree.Avl.Law.maximum_incrementation_right *)
#[local]
Lemma maximum_incrementation_right
  : \forall (n : \Nat0.Fast), \max n (\increment n) = (\increment n).
Proof.
  intros n.
  leibniz (Ordered.Law.maximum.commutativity n (\increment n)) in |- *.
  ipso (maximum_incrementation_left n).
Qed.

Module rotation. (* Tree.Avl.Law.rotation *)

Module right. (* Tree.Avl.Law.rotation.right *)

(* A rotation keeps the elements in their order from left to right, so the
 * two lists the conversion of a binary tree to a list reads are the same;
 * [membership] and [size] both go through them.
 *)
(* Tree.Avl.Law.rotation.right.sequence *)
Lemma sequence
  : \forall {A : \Universe} (l : Avl A) (a : A) (r : Avl A),
      (rotate.right l a r) \into Tree.Binary A \into \List[A]
      = (node l a r) \into Tree.Binary A \into \List[A].
Proof.
  intros A l a r.
  apply \delta-reduction rotate.right to |- *.
  apply \beta-reduction to |- *.
  match l with | Leaf | Node ll c lr hl end; try? [quod idem est].
  match ((height lr) == (\increment (height ll))) with | | end.
  - match lr with | Leaf | Node lrl d lrr hlr end; quod idem est.
  - quod idem est.
Qed.

(* Tree.Avl.Law.rotation.right.membership *)
Theorem membership
  : \forall {A : \Universe} (l : Avl A) (a : A) (r : Avl A) (b : A),
      Tree.Binary.Proposition.BelongsTo b ((rotate.right l a r) \into Tree.Binary A)
      \Biconditional Tree.Binary.Proposition.BelongsTo b ((node l a r) \into Tree.Binary A).
Proof.
  intros A l a r b.
  let proof here
    := Tree.Binary.Law.conversion.membership b ((rotate.right l a r) \into Tree.Binary A).
  let proof there := Tree.Binary.Law.conversion.membership b ((node l a r) \into Tree.Binary A).
  leibniz (rotation.right.sequence l a r) in here.
  ipso (Biconditional.Law.transitivity here (Biconditional.Law.symmetry there)).
Qed.

(* Tree.Avl.Law.rotation.right.size *)
Theorem size
  : \forall {A : \Universe} (l : Avl A) (a : A) (r : Avl A),
      \cardinality ((rotate.right l a r) \into Tree.Binary A)
        = \cardinality ((node l a r) \into Tree.Binary A).
Proof.
  intros A l a r.
  leibniz
    <- (Tree.Binary.Law.conversion.size ((rotate.right l a r) \into Tree.Binary A)),
    <- (Tree.Binary.Law.conversion.size ((node l a r) \into Tree.Binary A))
    in |- *.
  leibniz (rotation.right.sequence l a r) in |- *.
  quod idem est.
Qed.

(* A subtree that moves to a new parent is below or above it by
 * transitivity, through the element it was compared with before.
 *)
(* Tree.Avl.Law.rotation.right.order *)
Theorem order
  : \forall {A : \Universe} {R : A -> A -> \Prop},
      (\forall (x : A) (y : A) (z : A), R x y -> R y z -> R x z) ->
      \forall (l : Avl A) (a : A) (r : Avl A),
        Proposition.Ordered R (node l a r) -> Proposition.Ordered R (rotate.right l a r).
Proof.
  intros A R tr l a r o.
  unfold Proposition.Ordered, node in o.
  unfold Proposition.Ordered, rotate.right in |- *.
  let proof o0 := simpl o.
  match o0 with | below o1 end.
  match o1 with | above o2 end.
  match o2 with | ordl ordr end.
  match l with | Leaf | Node ll c lr hl end.
  - ipso o.
  - simpl below.
    match below with | bll b1 end.
    match b1 with | ca blr end.
    simpl ordl.
    match ordl with | cll c1 end.
    match c1 with | clr c2 end.
    match c2 with | oll olr end.
    match ((height lr) == (\increment (height ll))) with | | end |- t.
    + match lr with | Leaf | Node lrl d lrr hlr end.
      * ipso o.
      * simpl blr.
        match blr with | blrl b2 end.
        match b2 with | da blrr end.
        simpl clr.
        match clr with | clrl c3 end.
        match c3 with | cd clrr end.
        simpl olr.
        match olr with | dlrl d1 end.
        match d1 with | dlrr d2 end.
        match d2 with | olrl olrr end.
        let proof dll
          := Tree.Binary.Law.quantification.all.monotonicity
              (\fun (x : A) (h : R x c) . tr x c d h cd) cll.
        let proof dr
          := Tree.Binary.Law.quantification.all.monotonicity
              (\fun (x : A) (h : R a x) . tr d a x da h) above.
        unfold node in |- *.
        simpl.
        let proof facto
          := (dll \conj (cd \conj dlrl)) \conj
              ((dlrr \conj (da \conj dr)) \conj
                ((cll \conj (clrl \conj (oll \conj olrl))) \conj
                  (blrr \conj (above \conj (olrr \conj ordr))))).
        ipso facto.
    + let proof cr
        := Tree.Binary.Law.quantification.all.monotonicity
            (\fun (x : A) (h : R a x) . tr c a x ca h) above.
      unfold node in |- *.
      simpl.
      let proof facto
        := cll \conj
            ((clr \conj (ca \conj cr)) \conj
              (oll \conj (blr \conj (above \conj (olr \conj ordr))))).
      ipso facto.
Qed.

(* Tree.Avl.Law.rotation.right.measurement *)
Theorem measurement
  : \forall {A : \Universe} (l : Avl A) (a : A) (r : Avl A),
      Proposition.Measured l -> Proposition.Measured r -> Proposition.Measured (rotate.right l a r).
Proof.
  intros A l a r ml mr.
  unfold rotate.right in |- *.
  match l with | Leaf | Node ll b lr hl end.
  - ipso (construction.measurement _ _ _ ml mr).
  - let proof ml0 := simpl ml.
    match ml0 with | _ ml' end.
    match ml' with | mll mlr end.
    match ((height lr) == (\increment (height ll))) with | | end |- t.
    + match lr with | Leaf | Node lrl c lrr hlr end.
      * ipso (construction.measurement _ _ _ ml mr).
      * let proof mlr0 := simpl mlr.
        match mlr0 with | _ mlr' end.
        match mlr' with | mlrl mlrr end.
        ipso
          (construction.measurement _ _ _
            (construction.measurement _ _ _ mll mlrl)
            (construction.measurement _ _ _ mlrr mr)).
    + ipso (construction.measurement _ _ _ mll (construction.measurement _ _ _ mlr mr)).
Qed.

(* Each case of [Proposition.Balanced l] fixes the heights of [l]'s subtrees in terms of
 * [height r]; every height of the result is then rewritten into one number,
 * and each balance condition closes as an equation of that number.
 *)
(* Tree.Avl.Law.rotation.right.balance *)
Theorem balance
  : \forall {A : \Universe} (l : Avl A) (a : A) (r : Avl A),
      Proposition.Measured l -> Proposition.Balanced l -> Proposition.Balanced r ->
      height l = (\increment (\increment (height r))) -> Proposition.Balanced (rotate.right l a r).
Proof.
  intros A l a r ml bl br h.
  match l with | Leaf | Node ll b lr hl end.
  - ex (order_strict_distinction _ _ (incrementation_order_positivity _) h) quodlibet.
  - let proof ml0 := simpl ml.
    match ml0 with | hm ml' end.
    match ml' with | mll mlr end.
    let proof bl0 := simpl bl.
    match bl0 with | rel bl' end.
    match bl' with | bll blr end.
    simpl h.
    leibniz hm in h.
    let proof mx := incrementation_injectivity _ _ h.
    unfold rotate.right in |- *.
    match rel with | e | rel' end.
    (* The subtrees of [l] are equally high: a single rotation. *)
    + leibniz (symm e) in mx.
      leibniz (Ordered.Law.maximum.idempotence (height ll)) in mx.
      match ((height lr) == (\increment (height ll))) with | | end |- t.
      * modus aequans
          (Setoid.Decidable.reflection (height lr) (\increment (height ll))), t
          |- e'.
        leibniz (symm e) in e'.
        ex (order_strict_distinction _ _ (incrementation_order_extensivity _) e') quodlibet.
      * unfold node in |- *.
        simpl.
        leibniz (symm e) in |- *.
        leibniz mx in |- *.
        leibniz (maximum_incrementation_left (height r)) in |- *.
        ipso
          ((_ \disj (_ \disj (refl _))) \conj
            (bll \conj
              ((_ \disj ((refl _) \disj _)) \conj (blr \conj br)))).
    + match rel' with | e | e end.
      (* The left subtree of [l] is the higher: a single rotation. *)
      * leibniz e in mx.
        leibniz
          (maximum_incrementation_left (height lr))
          in mx.
        let proof mx2 := incrementation_injectivity _ _ mx.
        match ((height lr) == (\increment (height ll))) with | | end |- t.
        --
          modus aequans
          (Setoid.Decidable.reflection (height lr) (\increment (height ll))), t
          |- e'.
          leibniz e in e'.
          ex (order_strict_distinction _ _ (incrementation_order_twice _) e') quodlibet.
        --
          unfold node in |- *.
          simpl.
          leibniz e in |- *.
          leibniz mx2 in |- *.
          leibniz (Ordered.Law.maximum.idempotence (height r)) in |- *.
          ipso
            (((refl _) \disj _) \conj
              (bll \conj
                (((refl _) \disj _) \conj (blr \conj br)))).
      (* The right subtree of [l] is the higher: a double rotation. *)
      * leibniz e in mx.
        leibniz (Ordered.Law.maximum.commutativity (height ll) (\increment (height ll))) in mx.
        leibniz
          (maximum_incrementation_left (height ll))
          in mx.
        let proof mx2 := incrementation_injectivity _ _ mx.
        match ((height lr) == (\increment (height ll))) with | | end |- t.
        --
          match lr with | Leaf | Node lrl c lrr hlr end.
          ++ ex (order_strict_distinction _ _ (incrementation_order_positivity _) e) quodlibet.
          ++
            let proof mlr0 := simpl mlr.
            match mlr0 with | hm2 mlr' end.
            match mlr' with | mlrl mlrr end.
            let proof blr0 := simpl blr.
            match blr0 with | rel2 blr' end.
            match blr' with | blrl blrr end.
            simpl e.
            leibniz hm2 in e.
            let proof mx3 := incrementation_injectivity _ _ e.
            unfold node in |- *.
            simpl.
            match rel2 with | e3 | rel3 end.
            **
              leibniz (symm e3) in mx3.
              leibniz (Ordered.Law.maximum.idempotence (height lrl)) in mx3.
              leibniz (symm e3) in |- *.
              leibniz mx3 in |- *.
              leibniz mx2 in |- *.
              leibniz (Ordered.Law.maximum.idempotence (height r)) in |- *.
              ipso
                (((refl _) \disj _) \conj
                  ((((refl _) \disj _) \conj (bll \conj blrl)) \conj
                    (((refl _) \disj _) \conj (blrr \conj br)))).
            **
              match rel3 with | e3 | e3 end.
              --- leibniz e3 in mx3.
                  leibniz
                    (maximum_incrementation_left (height lrr))
                    in mx3.
                  trans (symm mx2), (symm mx3) |- hr.
                  leibniz e3 in |- *.
                  leibniz (symm mx3) in |- *.
                  leibniz hr in |- *.
                  leibniz (Ordered.Law.maximum.idempotence (\increment (height lrr))) in |- *.
                  leibniz
                    (Ordered.Law.maximum.commutativity (height lrr) (\increment (height lrr)))
                    in |- *.
                  leibniz (maximum_incrementation_left (height lrr)) in |- *.
                  ipso
                    (((refl _) \disj _) \conj
                      ((((refl _) \disj _) \conj (bll \conj blrl)) \conj
                        ((_ \disj (_ \disj (refl _))) \conj
                          (blrr \conj br)))).
              --- leibniz e3 in mx3.
                  leibniz
                    (Ordered.Law.maximum.commutativity (height lrl) (\increment (height lrl)))
                    in mx3.
                  leibniz
                    (maximum_incrementation_left (height lrl))
                    in mx3.
                  trans (symm mx2), (symm mx3) |- hr.
                  leibniz e3 in |- *.
                  leibniz (symm mx3) in |- *.
                  leibniz hr in |- *.
                  leibniz (maximum_incrementation_left (height lrl)) in |- *.
                  leibniz (Ordered.Law.maximum.idempotence (\increment (height lrl))) in |- *.
                  ipso
                    (((refl _) \disj _) \conj
                      (((_ \disj ((refl _) \disj _)) \conj
                          (bll \conj blrl)) \conj
                        (((refl _) \disj _) \conj (blrr \conj br)))).
        --
          modus aequans
          (Setoid.Decidable.reflection (height lr) (\increment (height ll))), e
          |- t'.
          leibniz t' in t.
          ex t quodlibet.
Qed.

(* The result is as high as [l], or one higher when the two subtrees of [l]
 * were equally high.
 *)
(* Tree.Avl.Law.rotation.right.growth *)
Theorem growth
  : \forall {A : \Universe} (l : Avl A) (a : A) (r : Avl A),
      Proposition.Measured l -> Proposition.Balanced l -> height l = (\increment (\increment (height r))) ->
      height (rotate.right l a r) = height l
        \Disjunction height (rotate.right l a r) = (\increment (height l)).
Proof.
  intros A l a r ml bl h.
  match l with | Leaf | Node ll b lr hl end.
  - ex (order_strict_distinction _ _ (incrementation_order_positivity _) h) quodlibet.
  - let proof ml0 := simpl ml.
    match ml0 with | hm ml' end.
    match ml' with | mll mlr end.
    let proof bl0 := simpl bl.
    match bl0 with | rel bl' end.
    match bl' with | bll blr end.
    simpl h.
    leibniz hm in h.
    let proof mx := incrementation_injectivity _ _ h.
    unfold rotate.right in |- *.
    match rel with | e | rel' end.
    + leibniz (symm e) in mx.
      leibniz (Ordered.Law.maximum.idempotence (height ll)) in mx.
      match ((height lr) == (\increment (height ll))) with | | end |- t.
      * modus aequans
          (Setoid.Decidable.reflection (height lr) (\increment (height ll))), t
          |- e'.
        leibniz (symm e) in e'.
        ex (order_strict_distinction _ _ (incrementation_order_extensivity _) e') quodlibet.
      * unfold node in |- *.
        leibniz hm in |- *.
        simpl.
        leibniz (symm e) in |- *.
        leibniz mx in |- *.
        leibniz (maximum_incrementation_left (height r)) in |- *.
        leibniz (Ordered.Law.maximum.idempotence (\increment (height r))) in |- *.
        leibniz (Ordered.Law.maximum.commutativity (\increment (height r))
          (\increment (\increment (height r)))) in |- *.
        leibniz (maximum_incrementation_left (\increment (height r))) in |- *.
        ipso (_ \disj (refl _)).
    + match rel' with | e | e end.
      * leibniz e in mx.
        leibniz
          (maximum_incrementation_left (height lr))
          in mx.
        let proof mx2 := incrementation_injectivity _ _ mx.
        match ((height lr) == (\increment (height ll))) with | | end |- t.
        --
          modus aequans
          (Setoid.Decidable.reflection (height lr) (\increment (height ll))), t
          |- e'.
          leibniz e in e'.
          ex (order_strict_distinction _ _ (incrementation_order_twice _) e') quodlibet.
        --
          unfold node in |- *.
          leibniz hm in |- *.
          simpl.
          leibniz e in |- *.
          leibniz mx2 in |- *.
          leibniz (Ordered.Law.maximum.idempotence (height r)) in |- *.
          leibniz (Ordered.Law.maximum.idempotence (\increment (height r))) in |- *.
          leibniz (maximum_incrementation_left (height r)) in |- *.
          ipso ((refl _) \disj _).
      * leibniz e in mx.
        leibniz (Ordered.Law.maximum.commutativity (height ll) (\increment (height ll))) in mx.
        leibniz
          (maximum_incrementation_left (height ll))
          in mx.
        let proof mx2 := incrementation_injectivity _ _ mx.
        match ((height lr) == (\increment (height ll))) with | | end |- t.
        --
          match lr with | Leaf | Node lrl c lrr hlr end.
          ++ ex (order_strict_distinction _ _ (incrementation_order_positivity _) e) quodlibet.
          ++
            let proof mlr0 := simpl mlr.
            match mlr0 with | hm2 mlr' end.
            let proof blr0 := simpl blr.
            match blr0 with | rel2 blr' end.
            simpl e.
            unfold node in |- *.
            leibniz hm in |- *.
            simpl.
            leibniz e in |- *.
            leibniz (Ordered.Law.maximum.commutativity (height ll)
              (\increment (height ll))) in |- *.
            leibniz (maximum_incrementation_left (height ll)) in |- *.
            leibniz hm2 in e.
            let proof mx3 := incrementation_injectivity _ _ e.
            match rel2 with | e3 | rel3 end.
            **
              leibniz (symm e3) in mx3.
              leibniz (Ordered.Law.maximum.idempotence (height lrl)) in mx3.
              leibniz (symm e3) in |- *.
              leibniz mx3 in |- *.
              leibniz mx2 in |- *.
              leibniz (Ordered.Law.maximum.idempotence (height r)) in |- *.
              leibniz (Ordered.Law.maximum.idempotence (\increment (height r))) in |- *.
              ipso ((refl _) \disj _).
            **
              match rel3 with | e3 | e3 end.
              --- leibniz e3 in mx3.
                  leibniz
                    (maximum_incrementation_left (height lrr))
                    in mx3.
                  trans (symm mx2), (symm mx3) |- hr.
                  leibniz e3 in |- *.
                  leibniz (symm mx3) in |- *.
                  leibniz hr in |- *.
                  leibniz (Ordered.Law.maximum.idempotence (\increment (height lrr))) in |- *.
                  leibniz
                    (Ordered.Law.maximum.commutativity (height lrr) (\increment (height lrr)))
                    in |- *.
                  leibniz (maximum_incrementation_left (height lrr)) in |- *.
                  leibniz (Ordered.Law.maximum.idempotence
                    (\increment (\increment (height lrr)))) in |- *.
                  ipso ((refl _) \disj _).
              --- leibniz e3 in mx3.
                  leibniz
                    (Ordered.Law.maximum.commutativity (height lrl) (\increment (height lrl)))
                    in mx3.
                  leibniz
                    (maximum_incrementation_left (height lrl))
                    in mx3.
                  trans (symm mx2), (symm mx3) |- hr.
                  leibniz e3 in |- *.
                  leibniz (symm mx3) in |- *.
                  leibniz hr in |- *.
                  leibniz (maximum_incrementation_left (height lrl)) in |- *.
                  leibniz (Ordered.Law.maximum.idempotence (\increment (height lrl))) in |- *.
                  leibniz (Ordered.Law.maximum.idempotence
                    (\increment (\increment (height lrl)))) in |- *.
                  ipso ((refl _) \disj _).
        --
          modus aequans
          (Setoid.Decidable.reflection (height lr) (\increment (height ll))), e
          |- t'.
          leibniz t' in t.
          ex t quodlibet.
Qed.

End right. (* Tree.Avl.Law.rotation.right *)

Module left. (* Tree.Avl.Law.rotation.left *)

(* Tree.Avl.Law.rotation.left.sequence *)
Lemma sequence
  : \forall {A : \Universe} (l : Avl A) (a : A) (r : Avl A),
      (rotate.left l a r) \into Tree.Binary A \into \List[A]
      = (node l a r) \into Tree.Binary A \into \List[A].
Proof.
  intros A l a r.
  apply \delta-reduction rotate.left to |- *.
  apply \beta-reduction to |- *.
  match r with | Leaf | Node rl c rr hr end; try? [quod idem est].
  match ((height rl) == (\increment (height rr))) with | | end.
  - match rl with | Leaf | Node rll d rlr hrl end; quod idem est.
  - quod idem est.
Qed.

(* Tree.Avl.Law.rotation.left.membership *)
Theorem membership
  : \forall {A : \Universe} (l : Avl A) (a : A) (r : Avl A) (b : A),
      Tree.Binary.Proposition.BelongsTo b ((rotate.left l a r) \into Tree.Binary A)
      \Biconditional Tree.Binary.Proposition.BelongsTo b ((node l a r) \into Tree.Binary A).
Proof.
  intros A l a r b.
  let proof here
    := Tree.Binary.Law.conversion.membership b ((rotate.left l a r) \into Tree.Binary A).
  let proof there := Tree.Binary.Law.conversion.membership b ((node l a r) \into Tree.Binary A).
  leibniz (rotation.left.sequence l a r) in here.
  ipso (Biconditional.Law.transitivity here (Biconditional.Law.symmetry there)).
Qed.

(* Tree.Avl.Law.rotation.left.size *)
Theorem size
  : \forall {A : \Universe} (l : Avl A) (a : A) (r : Avl A),
      \cardinality ((rotate.left l a r) \into Tree.Binary A)
        = \cardinality ((node l a r) \into Tree.Binary A).
Proof.
  intros A l a r.
  leibniz
    <- (Tree.Binary.Law.conversion.size ((rotate.left l a r) \into Tree.Binary A)),
    <- (Tree.Binary.Law.conversion.size ((node l a r) \into Tree.Binary A))
    in |- *.
  leibniz (rotation.left.sequence l a r) in |- *.
  quod idem est.
Qed.

(* Tree.Avl.Law.rotation.left.order *)
Theorem order
  : \forall {A : \Universe} {R : A -> A -> \Prop},
      (\forall (x : A) (y : A) (z : A), R x y -> R y z -> R x z) ->
      \forall (l : Avl A) (a : A) (r : Avl A),
        Proposition.Ordered R (node l a r) -> Proposition.Ordered R (rotate.left l a r).
Proof.
  intros A R tr l a r o.
  unfold Proposition.Ordered, node in o.
  unfold Proposition.Ordered, rotate.left in |- *.
  let proof o0 := simpl o.
  match o0 with | below o1 end.
  match o1 with | above o2 end.
  match o2 with | ordl ordr end.
  match r with | Leaf | Node rl c rr hr end.
  - ipso o.
  - simpl above.
    match above with | arl a1 end.
    match a1 with | ac arr end.
    simpl ordr.
    match ordr with | crl c1 end.
    match c1 with | crr c2 end.
    match c2 with | orl orr end.
    match ((height rl) == (\increment (height rr))) with | | end |- t.
    + match rl with | Leaf | Node rll d rlr hrl end.
      * ipso o.
      * simpl arl.
        match arl with | arll a2 end.
        match a2 with | ad arlr end.
        simpl crl.
        match crl with | crll c3 end.
        match c3 with | dc crlr end.
        simpl orl.
        match orl with | drll d1 end.
        match d1 with | drlr d2 end.
        match d2 with | orll orlr end.
        let proof dl
          := Tree.Binary.Law.quantification.all.monotonicity
              (\fun (x : A) (h : R x a) . tr x a d h ad) below.
        let proof drr
          := Tree.Binary.Law.quantification.all.monotonicity
              (\fun (x : A) (h : R c x) . tr d c x dc h) crr.
        unfold node in |- *.
        simpl.
        let proof facto
          := (dl \conj (ad \conj drll)) \conj
              ((drlr \conj (dc \conj drr)) \conj
                ((below \conj (arll \conj (ordl \conj orll))) \conj
                  (crlr \conj (crr \conj (orlr \conj orr))))).
        ipso facto.
    + let proof cl
        := Tree.Binary.Law.quantification.all.monotonicity
            (\fun (x : A) (h : R x a) . tr x a c h ac) below.
      unfold node in |- *.
      simpl.
      let proof facto
        := (cl \conj (ac \conj crl)) \conj
            (crr \conj
              ((below \conj (arl \conj (ordl \conj orl))) \conj orr)).
      ipso facto.
Qed.

(* Tree.Avl.Law.rotation.left.measurement *)
Theorem measurement
  : \forall {A : \Universe} (l : Avl A) (a : A) (r : Avl A),
      Proposition.Measured l -> Proposition.Measured r -> Proposition.Measured (rotate.left l a r).
Proof.
  intros A l a r ml mr.
  unfold rotate.left in |- *.
  match r with | Leaf | Node rl b rr hr end.
  - ipso (construction.measurement _ _ _ ml mr).
  - let proof mr0 := simpl mr.
    match mr0 with | _ mr' end.
    match mr' with | mrl mrr end.
    match ((height rl) == (\increment (height rr))) with | | end |- t.
    + match rl with | Leaf | Node rll c rlr hrl end.
      * ipso (construction.measurement _ _ _ ml mr).
      * let proof mrl0 := simpl mrl.
        match mrl0 with | _ mrl' end.
        match mrl' with | mrll mrlr end.
        ipso
          (construction.measurement _ _ _
            (construction.measurement _ _ _ ml mrll)
            (construction.measurement _ _ _ mrlr mrr)).
    + ipso (construction.measurement _ _ _ (construction.measurement _ _ _ ml mrl) mrr).
Qed.

(* Tree.Avl.Law.rotation.left.balance *)
Theorem balance
  : \forall {A : \Universe} (l : Avl A) (a : A) (r : Avl A),
      Proposition.Measured r -> Proposition.Balanced l -> Proposition.Balanced r ->
      height r = (\increment (\increment (height l))) -> Proposition.Balanced (rotate.left l a r).
Proof.
  intros A l a r mr bl br h.
  match r with | Leaf | Node rl b rr hr end.
  - ex (order_strict_distinction _ _ (incrementation_order_positivity _) h) quodlibet.
  - let proof mr0 := simpl mr.
    match mr0 with | hm mr' end.
    match mr' with | mrl mrr end.
    let proof br0 := simpl br.
    match br0 with | rel br' end.
    match br' with | brl brr end.
    simpl h.
    leibniz hm in h.
    let proof mx := incrementation_injectivity _ _ h.
    unfold rotate.left in |- *.
    match rel with | e | rel' end.
    (* The subtrees of [r] are equally high: a single rotation. *)
    + leibniz e in mx.
      leibniz (Ordered.Law.maximum.idempotence (height rr)) in mx.
      match ((height rl) == (\increment (height rr))) with | | end |- t.
      * modus aequans
          (Setoid.Decidable.reflection (height rl) (\increment (height rr))), t
          |- e'.
        leibniz e in e'.
        ex (order_strict_distinction _ _ (incrementation_order_extensivity _) e') quodlibet.
      * unfold node in |- *.
        simpl.
        leibniz e in |- *.
        leibniz mx in |- *.
        leibniz (Ordered.Law.maximum.commutativity (height l) (\increment (height l))) in |- *.
        leibniz (maximum_incrementation_left (height l)) in |- *.
        ipso
          ((_ \disj ((refl _) \disj _)) \conj
            (((_ \disj (_ \disj (refl _))) \conj (bl \conj brl)) \conj
              brr)).
    + match rel' with | e | e end.
      (* The left subtree of [r] is the higher: a double rotation. *)
      * leibniz e in mx.
        leibniz
          (maximum_incrementation_left (height rr))
          in mx.
        let proof mx2 := incrementation_injectivity _ _ mx.
        match ((height rl) == (\increment (height rr))) with | | end |- t.
        --
          match rl with | Leaf | Node rll c rlr hrl end.
          ++ ex (order_strict_distinction _ _ (incrementation_order_positivity _) e) quodlibet.
          ++
            let proof mrl0 := simpl mrl.
            match mrl0 with | hm2 mrl' end.
            match mrl' with | mrll mrlr end.
            let proof brl0 := simpl brl.
            match brl0 with | rel2 brl' end.
            match brl' with | brll brlr end.
            simpl e.
            leibniz hm2 in e.
            let proof mx3 := incrementation_injectivity _ _ e.
            unfold node in |- *.
            simpl.
            match rel2 with | e3 | rel3 end.
            **
              leibniz (symm e3) in mx3.
              leibniz (Ordered.Law.maximum.idempotence (height rll)) in mx3.
              leibniz (symm e3) in |- *.
              leibniz mx3 in |- *.
              leibniz mx2 in |- *.
              leibniz (Ordered.Law.maximum.idempotence (height l)) in |- *.
              ipso
                (((refl _) \disj _) \conj
                  ((((refl _) \disj _) \conj (bl \conj brll)) \conj
                    (((refl _) \disj _) \conj (brlr \conj brr)))).
            **
              match rel3 with | e3 | e3 end.
              --- leibniz e3 in mx3.
                  leibniz
                    (maximum_incrementation_left (height rlr))
                    in mx3.
                  trans (symm mx2), (symm mx3) |- hx.
                  leibniz e3 in |- *.
                  leibniz (symm mx3) in |- *.
                  leibniz hx in |- *.
                  leibniz (Ordered.Law.maximum.idempotence (\increment (height rlr))) in |- *.
                  leibniz
                    (Ordered.Law.maximum.commutativity (height rlr) (\increment (height rlr)))
                    in |- *.
                  leibniz (maximum_incrementation_left (height rlr)) in |- *.
                  ipso
                    (((refl _) \disj _) \conj
                      ((((refl _) \disj _) \conj (bl \conj brll)) \conj
                        ((_ \disj (_ \disj (refl _))) \conj
                          (brlr \conj brr)))).
              --- leibniz e3 in mx3.
                  leibniz
                    (Ordered.Law.maximum.commutativity (height rll) (\increment (height rll)))
                    in mx3.
                  leibniz
                    (maximum_incrementation_left (height rll))
                    in mx3.
                  trans (symm mx2), (symm mx3) |- hx.
                  leibniz e3 in |- *.
                  leibniz (symm mx3) in |- *.
                  leibniz hx in |- *.
                  leibniz (maximum_incrementation_left (height rll)) in |- *.
                  leibniz (Ordered.Law.maximum.idempotence (\increment (height rll))) in |- *.
                  ipso
                    (((refl _) \disj _) \conj
                      (((_ \disj ((refl _) \disj _)) \conj
                          (bl \conj brll)) \conj
                        (((refl _) \disj _) \conj (brlr \conj brr)))).
        --
          modus aequans
          (Setoid.Decidable.reflection (height rl) (\increment (height rr))), e
          |- t'.
          leibniz t' in t.
          ex t quodlibet.
      (* The right subtree of [r] is the higher: a single rotation. *)
      * leibniz e in mx.
        leibniz (Ordered.Law.maximum.commutativity (height rl) (\increment (height rl))) in mx.
        leibniz
          (maximum_incrementation_left (height rl))
          in mx.
        let proof mx2 := incrementation_injectivity _ _ mx.
        match ((height rl) == (\increment (height rr))) with | | end |- t.
        --
          modus aequans
          (Setoid.Decidable.reflection (height rl) (\increment (height rr))), t
          |- e'.
          leibniz e in e'.
          ex (order_strict_distinction _ _ (incrementation_order_twice _) e') quodlibet.
        --
          unfold node in |- *.
          simpl.
          leibniz e in |- *.
          leibniz mx2 in |- *.
          leibniz (Ordered.Law.maximum.idempotence (height l)) in |- *.
          ipso
            (((refl _) \disj _) \conj
              ((((refl _) \disj _) \conj (bl \conj brl)) \conj
                brr)).
Qed.

(* Tree.Avl.Law.rotation.left.growth *)
Theorem growth
  : \forall {A : \Universe} (l : Avl A) (a : A) (r : Avl A),
      Proposition.Measured r -> Proposition.Balanced r -> height r = (\increment (\increment (height l))) ->
      height (rotate.left l a r) = height r
        \Disjunction height (rotate.left l a r) = (\increment (height r)).
Proof.
  intros A l a r mr br h.
  match r with | Leaf | Node rl b rr hr end.
  - ex (order_strict_distinction _ _ (incrementation_order_positivity _) h) quodlibet.
  - let proof mr0 := simpl mr.
    match mr0 with | hm mr' end.
    match mr' with | mrl mrr end.
    let proof br0 := simpl br.
    match br0 with | rel br' end.
    match br' with | brl brr end.
    simpl h.
    leibniz hm in h.
    let proof mx := incrementation_injectivity _ _ h.
    unfold rotate.left in |- *.
    match rel with | e | rel' end.
    + leibniz e in mx.
      leibniz (Ordered.Law.maximum.idempotence (height rr)) in mx.
      match ((height rl) == (\increment (height rr))) with | | end |- t.
      * modus aequans
          (Setoid.Decidable.reflection (height rl) (\increment (height rr))), t
          |- e'.
        leibniz e in e'.
        ex (order_strict_distinction _ _ (incrementation_order_extensivity _) e') quodlibet.
      * unfold node in |- *.
        leibniz hm in |- *.
        simpl.
        leibniz e in |- *.
        leibniz mx in |- *.
        leibniz (Ordered.Law.maximum.commutativity (height l) (\increment (height l))) in |- *.
        leibniz (maximum_incrementation_left (height l)) in |- *.
        leibniz (Ordered.Law.maximum.idempotence (\increment (height l))) in |- *.
        leibniz (maximum_incrementation_left (\increment (height l))) in |- *.
        ipso (_ \disj (refl _)).
    + match rel' with | e | e end.
      * leibniz e in mx.
        leibniz
          (maximum_incrementation_left (height rr))
          in mx.
        let proof mx2 := incrementation_injectivity _ _ mx.
        match ((height rl) == (\increment (height rr))) with | | end |- t.
        --
          match rl with | Leaf | Node rll c rlr hrl end.
          ++ ex (order_strict_distinction _ _ (incrementation_order_positivity _) e) quodlibet.
          ++
            let proof mrl0 := simpl mrl.
            match mrl0 with | hm2 mrl' end.
            let proof brl0 := simpl brl.
            match brl0 with | rel2 brl' end.
            simpl e.
            unfold node in |- *.
            leibniz hm in |- *.
            simpl.
            leibniz e in |- *.
            leibniz (maximum_incrementation_left (height rr)) in |- *.
            leibniz hm2 in e.
            let proof mx3 := incrementation_injectivity _ _ e.
            match rel2 with | e3 | rel3 end.
            **
              leibniz (symm e3) in mx3.
              leibniz (Ordered.Law.maximum.idempotence (height rll)) in mx3.
              leibniz (symm e3) in |- *.
              leibniz mx3 in |- *.
              leibniz mx2 in |- *.
              leibniz (Ordered.Law.maximum.idempotence (height l)) in |- *.
              leibniz (Ordered.Law.maximum.idempotence (\increment (height l))) in |- *.
              ipso ((refl _) \disj _).
            **
              match rel3 with | e3 | e3 end.
              --- leibniz e3 in mx3.
                  leibniz
                    (maximum_incrementation_left (height rlr))
                    in mx3.
                  trans (symm mx2), (symm mx3) |- hx.
                  leibniz e3 in |- *.
                  leibniz (symm mx3) in |- *.
                  leibniz hx in |- *.
                  leibniz (Ordered.Law.maximum.idempotence (\increment (height rlr))) in |- *.
                  leibniz
                    (Ordered.Law.maximum.commutativity (height rlr) (\increment (height rlr)))
                    in |- *.
                  leibniz (maximum_incrementation_left (height rlr)) in |- *.
                  leibniz (Ordered.Law.maximum.idempotence
                    (\increment (\increment (height rlr)))) in |- *.
                  ipso ((refl _) \disj _).
              --- leibniz e3 in mx3.
                  leibniz
                    (Ordered.Law.maximum.commutativity (height rll) (\increment (height rll)))
                    in mx3.
                  leibniz
                    (maximum_incrementation_left (height rll))
                    in mx3.
                  trans (symm mx2), (symm mx3) |- hx.
                  leibniz e3 in |- *.
                  leibniz (symm mx3) in |- *.
                  leibniz hx in |- *.
                  leibniz (maximum_incrementation_left (height rll)) in |- *.
                  leibniz (Ordered.Law.maximum.idempotence (\increment (height rll))) in |- *.
                  leibniz (Ordered.Law.maximum.idempotence
                    (\increment (\increment (height rll)))) in |- *.
                  ipso ((refl _) \disj _).
        --
          modus aequans
          (Setoid.Decidable.reflection (height rl) (\increment (height rr))), e
          |- t'.
          leibniz t' in t.
          ex t quodlibet.
      * leibniz e in mx.
        leibniz (Ordered.Law.maximum.commutativity (height rl) (\increment (height rl))) in mx.
        leibniz
          (maximum_incrementation_left (height rl))
          in mx.
        let proof mx2 := incrementation_injectivity _ _ mx.
        match ((height rl) == (\increment (height rr))) with | | end |- t.
        --
          modus aequans
          (Setoid.Decidable.reflection (height rl) (\increment (height rr))), t
          |- e'.
          leibniz e in e'.
          ex (order_strict_distinction _ _ (incrementation_order_twice _) e') quodlibet.
        --
          unfold node in |- *.
          leibniz hm in |- *.
          simpl.
          leibniz e in |- *.
          leibniz mx2 in |- *.
          leibniz (Ordered.Law.maximum.idempotence (height l)) in |- *.
          leibniz (Ordered.Law.maximum.idempotence (\increment (height l))) in |- *.
          leibniz (Ordered.Law.maximum.commutativity (height l) (\increment (height l))) in |- *.
          leibniz (maximum_incrementation_left (height l)) in |- *.
          ipso ((refl _) \disj _).
Qed.

End left. (* Tree.Avl.Law.rotation.left *)

End rotation. (* Tree.Avl.Law.rotation *)

Module balancing. (* Tree.Avl.Law.balancing *)

(* Tree.Avl.Law.balancing.measurement *)
Theorem measurement
  : \forall {A : \Universe} (l : Avl A) (a : A) (r : Avl A),
      Proposition.Measured l -> Proposition.Measured r -> Proposition.Measured (balance l a r).
Proof.
  intros A l a r ml mr.
  unfold balance in |- *.
  match ((height l) == (\increment (\increment (height r)))) with | | end |- t1.
  - ipso (rotation.right.measurement l a r ml mr).
  - match ((height r) == (\increment (\increment (height l)))) with | | end |- t2.
    + ipso (rotation.left.measurement l a r ml mr).
    + ipso (construction.measurement l a r ml mr).
Qed.

(* The heights of [l] and [r] may be up to two apart, as they are just
 * after one of them grew or shrank by one.
 *)
(* Tree.Avl.Law.balancing.balance *)
Theorem balance
  : \forall {A : \Universe} (l : Avl A) (a : A) (r : Avl A),
      Proposition.Measured l -> Proposition.Measured r -> Proposition.Balanced l -> Proposition.Balanced r ->
      height l = height r
        \Disjunction height l = (\increment (height r))
        \Disjunction height r = (\increment (height l))
        \Disjunction height l = (\increment (\increment (height r)))
        \Disjunction height r = (\increment (\increment (height l))) ->
      Proposition.Balanced (balance l a r).
Proof.
  intros A l a r ml mr bl br near.
  unfold balance in |- *.
  match ((height l) == (\increment (\increment (height r)))) with | | end |- t1.
  - modus aequans
      (Setoid.Decidable.reflection (height l) (\increment (\increment (height r)))), t1
      |- e.
    ipso (rotation.right.balance l a r ml bl br e).
  - match ((height r) == (\increment (\increment (height l)))) with | | end |- t2.
    + modus aequans
        (Setoid.Decidable.reflection (height r) (\increment (\increment (height l)))), t2
        |- e.
      ipso (rotation.left.balance l a r mr bl br e).
    + lemma rel
      : height l = height r \Disjunction height l = (\increment (height r))
        \Disjunction height r = (\increment (height l)).
      {
        match near with | e | n1 end.
        - disj e, _.
        - match n1 with | e | n2 end.
          + ipso (_ \disj (e \disj _)).
          + match n2 with | e | n3 end.
            * ipso (_ \disj (_ \disj e)).
            * match n3 with | e | e end.
              --
                modus aequans
                (Setoid.Decidable.reflection
                  (height l) (\increment (\increment (height r)))),
                e
                |- t.
                leibniz t in t1.
                ex t1 quodlibet.
              --
                modus aequans
                (Setoid.Decidable.reflection
                  (height r) (\increment (\increment (height l)))),
                e
                |- t.
                leibniz t in t2.
                ex t2 quodlibet.
      }
      unfold node in |- *.
      simpl.
      ipso (rel \conj (bl \conj br)).
Qed.

(* Tree.Avl.Law.balancing.membership *)
Theorem membership
  : \forall {A : \Universe} (l : Avl A) (a : A) (r : Avl A) (b : A),
      Tree.Binary.Proposition.BelongsTo b ((Tree.Avl.balance l a r) \into Tree.Binary A)
      \Biconditional Tree.Binary.Proposition.BelongsTo b ((node l a r) \into Tree.Binary A).
Proof.
  intros A l a r b.
  unfold Tree.Avl.balance in |- *.
  match ((height l) == (\increment (\increment (height r)))) with | | end |- t1.
  - ipso (rotation.right.membership l a r b).
  - match ((height r) == (\increment (\increment (height l)))) with | | end |- t2.
    + ipso (rotation.left.membership l a r b).
    + ipso (Biconditional.Law.reflexivity _).
Qed.

(* Tree.Avl.Law.balancing.order *)
Theorem order
  : \forall {A : \Universe} {R : A -> A -> \Prop},
      (\forall (x : A) (y : A) (z : A), R x y -> R y z -> R x z) ->
      \forall (l : Avl A) (a : A) (r : Avl A),
        Proposition.Ordered R (node l a r) -> Proposition.Ordered R (Tree.Avl.balance l a r).
Proof.
  intros A R tr l a r o.
  unfold Tree.Avl.balance in |- *.
  match ((height l) == (\increment (\increment (height r)))) with | | end |- t1.
  - ipso (rotation.right.order tr l a r o).
  - match ((height r) == (\increment (\increment (height l)))) with | | end |- t2.
    + ipso (rotation.left.order tr l a r o).
    + ipso o.
Qed.

(* Tree.Avl.Law.balancing.size *)
Theorem size
  : \forall {A : \Universe} (l : Avl A) (a : A) (r : Avl A),
      \cardinality ((Tree.Avl.balance l a r) \into Tree.Binary A)
        = \cardinality ((node l a r) \into Tree.Binary A).
Proof.
  intros A l a r.
  unfold Tree.Avl.balance in |- *.
  match ((height l) == (\increment (\increment (height r)))) with | | end |- t1.
  - ipso (rotation.right.size l a r).
  - match ((height r) == (\increment (\increment (height l)))) with | | end |- t2;
      try? [quod idem est].
    ipso (rotation.left.size l a r).
Qed.

Module shrinkage. (* Tree.Avl.Law.balancing.shrinkage *)

(* [h] is the height the left subtree had before it lost one level or none,
 * and [l] is what it became: the result is as high as a node over the old
 * subtree and [r], or one lower.
 *)
(* Tree.Avl.Law.balancing.shrinkage.left *)
Lemma left
  : \forall {A : \Universe} (l : Avl A) (a : A) (r : Avl A) (h : \Nat0.Fast),
      Proposition.Measured r -> Proposition.Balanced r ->
      h = height r \Disjunction h = (\increment (height r))
        \Disjunction height r = (\increment h) ->
      height l = h \Disjunction (\increment (height l)) = h ->
      height (Tree.Avl.balance l a r) = (\increment (\max h (height r)))
      \Disjunction (\increment (height (Tree.Avl.balance l a r)))
        = (\increment (\max h (height r))).
Proof.
  intros A l a r h mr br rel g.
  unfold Tree.Avl.balance in |- *.
  match ((height l) == (\increment (\increment (height r)))) with | | end |- t1.
  - modus aequans
      (Setoid.Decidable.reflection (height l) (\increment (\increment (height r)))), t1
      |- e1.
    match rel with | q | rel' end.
    + match g with | k | k end.
      * leibniz
          -> k,
          -> q
          in e1.
        ex (order_strict_distinction _ _ (incrementation_order_twice _) e1) quodlibet.
      * trans (symm q), (symm k) |- rx.
        leibniz rx in e1.
        ex (order_strict_distinction _ _ (incrementation_order_thrice _) e1) quodlibet.
    + match rel' with | q | q end.
      * match g with | k | k end.
        --
          leibniz
            -> k,
            -> q
            in e1.
          let proof e1' := incrementation_injectivity _ _ e1.
          ex (order_strict_distinction _ _ (incrementation_order_extensivity _) e1') quodlibet.
        --
          let proof xr := incrementation_injectivity _ _ (trans k, q).
          leibniz xr in e1.
          ex (order_strict_distinction _ _ (incrementation_order_twice _) e1) quodlibet.
      * match g with | k | k end.
        --
          leibniz
            -> k,
            -> q
            in e1.
          ex (order_strict_distinction _ _ (incrementation_order_thrice _) e1) quodlibet.
        --
          leibniz (symm k) in q.
          leibniz q in e1.
          ex
            (order_strict_distinction _ _
              (Nat0.Fast.Law.order.strict.transitivity
                (incrementation_order_extensivity _)
                (incrementation_order_thrice _))
              e1)
            quodlibet.
  - match ((height r) == (\increment (\increment (height l)))) with | | end |- t2.
    + modus aequans
        (Setoid.Decidable.reflection (height r) (\increment (\increment (height l)))), t2
        |- e2.
      match rel with | q | rel' end.
      * match g with | k | k end.
        --
          leibniz
            -> k,
            -> q
            in e2.
          ex (order_strict_distinction _ _ (incrementation_order_twice _) e2) quodlibet.
        --
          trans (symm q), (symm k) |- rx.
          leibniz rx in e2.
          let proof e2' := incrementation_injectivity _ _ e2.
          ex (order_strict_distinction _ _ (incrementation_order_extensivity _) e2') quodlibet.
      * match rel' with | q | q end.
        --
          match g with | k | k end.
          ++
            leibniz
              -> k,
              -> q
              in e2.
            ex (order_strict_distinction _ _ (incrementation_order_thrice _) e2) quodlibet.
          ++
            let proof xr := incrementation_injectivity _ _ (trans k, q).
            leibniz xr in e2.
            ex (order_strict_distinction _ _ (incrementation_order_twice _) e2) quodlibet.
        --
          match g with | k | k end.
          ++
            leibniz
              -> k,
              -> q
              in e2.
            let proof e2' := incrementation_injectivity _ _ e2.
            ex
              (order_strict_distinction _ _ (incrementation_order_extensivity _) e2')
              quodlibet.
          (* The right subtree is now two above the left: a rotation. *)
          ++
            let proof gr := rotation.left.growth l a r mr br e2.
            leibniz q in |- *.
            leibniz (Ordered.Law.maximum.commutativity h (\increment h)) in |- *.
            leibniz (maximum_incrementation_left h) in |- *.
            leibniz q in gr.
            match gr with | u | u end.
            ** ipso (_ \disj (congru (\increment), u)).
            ** disj u, _.
    + unfold node in |- *.
      simpl.
      match rel with | q | rel' end.
      * match g with | k | k end.
        --
          leibniz k in |- *.
          ipso ((refl _) \disj _).
        --
          trans (symm q), (symm k) |- rx.
          leibniz q in |- *.
          leibniz rx in |- *.
          leibniz (Ordered.Law.maximum.commutativity (height l) (\increment (height l))) in |- *.
          leibniz (maximum_incrementation_left (height l)) in |- *.
          leibniz (Ordered.Law.maximum.idempotence (\increment (height l))) in |- *.
          ipso ((refl _) \disj _).
      * match rel' with | q | q end.
        --
          match g with | k | k end.
          ++
            leibniz k in |- *.
            ipso ((refl _) \disj _).
          ++
            let proof xr := incrementation_injectivity _ _ (trans k, q).
            leibniz
              -> xr,
              -> q
              in |- *.
            leibniz (Ordered.Law.maximum.idempotence (height r)) in |- *.
            leibniz (maximum_incrementation_left (height r)) in |- *.
            ipso (_ \disj (refl _)).
        --
          match g with | k | k end.
          ++
            leibniz k in |- *.
            ipso ((refl _) \disj _).
          ++
            leibniz (symm k) in q.
            modus aequans
              (Setoid.Decidable.reflection (height r) (\increment (\increment (height l)))),
              q
              |- t.
            leibniz t in t2.
            ex t2 quodlibet.
Qed.

(* The mirror of [balancing.shrinkage.left], for the right subtree. *)
(* Tree.Avl.Law.balancing.shrinkage.right *)
Lemma right
  : \forall {A : \Universe} (l : Avl A) (a : A) (r : Avl A) (h : \Nat0.Fast),
      Proposition.Measured l -> Proposition.Balanced l ->
      height l = h \Disjunction height l = (\increment h)
        \Disjunction h = (\increment (height l)) ->
      height r = h \Disjunction (\increment (height r)) = h ->
      height (Tree.Avl.balance l a r) = (\increment (\max (height l) h))
      \Disjunction (\increment (height (Tree.Avl.balance l a r)))
        = (\increment (\max (height l) h)).
Proof.
  intros A l a r h ml bl rel g.
  unfold Tree.Avl.balance in |- *.
  match ((height l) == (\increment (\increment (height r)))) with | | end |- t1.
  - modus aequans
      (Setoid.Decidable.reflection (height l) (\increment (\increment (height r)))), t1
      |- e1.
    match rel with | q | rel' end.
    + match g with | k | k end.
      * leibniz k in e1.
        leibniz (symm q) in e1.
        ex (order_strict_distinction _ _ (incrementation_order_twice _) e1) quodlibet.
      * trans q, (symm k) |- ly.
        leibniz ly in e1.
        let proof e1' := incrementation_injectivity _ _ e1.
        ex (order_strict_distinction _ _ (incrementation_order_extensivity _) e1') quodlibet.
    + match rel' with | q | q end.
      * match g with | k | k end.
        --
          leibniz
            -> k,
            -> q
            in e1.
          let proof e1' := incrementation_injectivity _ _ e1.
          ex (order_strict_distinction _ _ (incrementation_order_extensivity _) e1') quodlibet.
        (* The left subtree is now two above the right: a rotation. *)
        --
          let proof gr := rotation.right.growth l a r ml bl e1.
          leibniz q in |- *.
          leibniz (maximum_incrementation_left h) in |- *.
          leibniz q in gr.
          match gr with | u | u end.
          ++ ipso (_ \disj (congru (\increment), u)).
          ++ disj u, _.
      * match g with | k | k end.
        --
          leibniz
            -> k,
            -> q
            in e1.
          ex (order_strict_distinction _ _ (incrementation_order_thrice _) e1) quodlibet.
        --
          let proof yl := incrementation_injectivity _ _ (trans k, q).
          leibniz yl in e1.
          ex (order_strict_distinction _ _ (incrementation_order_twice _) e1) quodlibet.
  - match ((height r) == (\increment (\increment (height l)))) with | | end |- t2.
    + modus aequans
        (Setoid.Decidable.reflection (height r) (\increment (\increment (height l)))), t2
        |- e2.
      match rel with | q | rel' end.
      * match g with | k | k end.
        --
          leibniz k in e2.
          leibniz (symm q) in e2.
          ex (order_strict_distinction _ _ (incrementation_order_twice _) e2) quodlibet.
        --
          trans q, (symm k) |- ly.
          leibniz ly in e2.
          ex (order_strict_distinction _ _ (incrementation_order_thrice _) e2) quodlibet.
      * match rel' with | q | q end.
        --
          match g with | k | k end.
          ++
            leibniz
              -> k,
              -> q
              in e2.
            ex (order_strict_distinction _ _ (incrementation_order_thrice _) e2) quodlibet.
          ++
            leibniz (symm k) in q.
            modus aequans
              (Setoid.Decidable.reflection (height l) (\increment (\increment (height r)))),
              q
              |- t.
            leibniz t in t1.
            ex t1 quodlibet.
        --
          match g with | k | k end.
          ++
            leibniz
              -> k,
              -> q
              in e2.
            let proof e2' := incrementation_injectivity _ _ e2.
            ex
              (order_strict_distinction _ _ (incrementation_order_extensivity _) e2')
              quodlibet.
          ++
            let proof yl := incrementation_injectivity _ _ (trans k, q).
            leibniz yl in e2.
            ex (order_strict_distinction _ _ (incrementation_order_twice _) e2) quodlibet.
    + unfold node in |- *.
      simpl.
      match rel with | q | rel' end.
      * match g with | k | k end.
        --
          leibniz k in |- *.
          ipso ((refl _) \disj _).
        --
          trans q, (symm k) |- ly.
          leibniz (symm k) in |- *.
          leibniz ly in |- *.
          leibniz (maximum_incrementation_left (height r)) in |- *.
          leibniz (Ordered.Law.maximum.idempotence (\increment (height r))) in |- *.
          ipso ((refl _) \disj _).
      * match rel' with | q | q end.
        --
          match g with | k | k end.
          ++
            leibniz k in |- *.
            ipso ((refl _) \disj _).
          ++
            leibniz (symm k) in q.
            modus aequans
              (Setoid.Decidable.reflection (height l) (\increment (\increment (height r)))),
              q
              |- t.
            leibniz t in t1.
            ex t1 quodlibet.
        --
          match g with | k | k end.
          ++
            leibniz k in |- *.
            ipso ((refl _) \disj _).
          ++
            let proof yl := incrementation_injectivity _ _ (trans k, q).
            leibniz yl in |- *.
            leibniz q in |- *.
            leibniz (Ordered.Law.maximum.idempotence (height l)) in |- *.
            leibniz (Ordered.Law.maximum.commutativity (height l)
              (\increment (height l))) in |- *.
            leibniz (maximum_incrementation_left (height l)) in |- *.
            ipso (_ \disj (refl _)).
Qed.

End shrinkage. (* Tree.Avl.Law.balancing.shrinkage *)

End balancing. (* Tree.Avl.Law.balancing *)

Module insertion. (* Tree.Avl.Law.insertion *)

(* This law asks for no ordered tree: [insert] adds [a] and loses nothing
 * on any tree.
 *)
(* Tree.Avl.Law.insertion.membership *)
Theorem membership
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (a : A) (b : A) (t : Avl A),
        Tree.Binary.Proposition.BelongsTo b ((insert a t) \into Tree.Binary A)
        \Biconditional b = a \Disjunction Tree.Binary.Proposition.BelongsTo b (t \into Tree.Binary A).
Proof.
  intros A E R O a b t.
  match t with | Leaf | Node (l by IHl) c (r by IHr) n end by Tree.Avl.induction.
  - simpl.
    divide et impera.
    + intro h.
      match h with | f | h' end; try? [quod est absurdum].
      match h' with | e | f end; try? [quod est absurdum].
      disj e, _.
    + intro h.
      match h with | e | f end; try? [quod est absurdum].
      ipso (_ \disj (e \disj _)).
  - simpl.
    match (a <=> c) with | Less | Equal | Greater end |- k.
    + let proof bm := balancing.membership (insert a l) c r b.
      unfold node in bm.
      lemma shift
        : (Tree.Binary.Proposition.BelongsTo b ((insert a l) \into Tree.Binary A)
            \Disjunction b = c
            \Disjunction Tree.Binary.Proposition.BelongsTo b (r \into Tree.Binary A))
          \Biconditional b = a
            \Disjunction Tree.Binary.Proposition.BelongsTo b (l \into Tree.Binary A)
            \Disjunction b = c
            \Disjunction Tree.Binary.Proposition.BelongsTo b (r \into Tree.Binary A).
      {
        divide et impera.
        - intro h.
          match h with | m | rest end.
          + modus aequans IHl, m |- found.
            match found with | e | m' end.
            * disj e, _.
            * ipso (_ \disj (m' \disj _)).
          + ipso (_ \disj (_ \disj rest)).
        - intro h.
          match h with | e | h' end.
          + modus aequans IHl, (e \disj _) |- m.
            disj m, _.
          + match h' with | m | rest end.
            * modus aequans IHl, (_ \disj m) |- m'.
              disj m', _.
            * disj _, rest.
      }
      ipso (Biconditional.Law.transitivity bm shift).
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
    + let proof bm := balancing.membership l c (insert a r) b.
      unfold node in bm.
      lemma shift
        : (Tree.Binary.Proposition.BelongsTo b (l \into Tree.Binary A)
            \Disjunction b = c
            \Disjunction Tree.Binary.Proposition.BelongsTo b ((insert a r) \into Tree.Binary A))
          \Biconditional b = a
            \Disjunction Tree.Binary.Proposition.BelongsTo b (l \into Tree.Binary A)
            \Disjunction b = c
            \Disjunction Tree.Binary.Proposition.BelongsTo b (r \into Tree.Binary A).
      {
        divide et impera.
        - intro h.
          match h with | m | h' end.
          + ipso (_ \disj (m \disj _)).
          + match h' with | e | m end.
            * ipso (_ \disj (_ \disj (e \disj _))).
            * modus aequans IHr, m |- found.
              match found with | e | m' end.
              -- disj e, _.
              -- ipso (_ \disj (_ \disj (_ \disj m'))).
        - intro h.
          match h with | e | h1 end.
          + modus aequans IHr, (e \disj _) |- m.
            ipso (_ \disj (_ \disj m)).
          + match h1 with | m | h2 end.
            * disj m, _.
            * match h2 with | e | m end.
              -- ipso (_ \disj (e \disj _)).
              --
                modus aequans IHr, (_ \disj m) |- m'.
                ipso (_ \disj (_ \disj m')).
      }
      ipso (Biconditional.Law.transitivity bm shift).
Qed.

Module preservation. (* Tree.Avl.Law.insertion.preservation *)

(* Tree.Avl.Law.insertion.preservation.measurement *)
Theorem measurement
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (a : A) (t : Avl A),
      Proposition.Measured t -> Proposition.Measured (insert a t).
Proof.
  intros A E R O a t.
  match t with | Leaf | Node (l by IHl) b (r by IHr) h end by Tree.Avl.induction.
  - intro m.
    ipso (construction.measurement Tree.Avl.Leaf a Tree.Avl.Leaf \verum \verum).
  - intro m.
    let proof m0 := simpl m.
    match m0 with | _ m' end.
    match m' with | ml mr end.
    simpl.
    match (a <=> b) with | Less | Equal | Greater end |- c.
    + modus ponens IHl, ml |- ml'.
      ipso (balancing.measurement (insert a l) b r ml' mr).
    + ipso m.
    + modus ponens IHr, mr |- mr'.
      ipso (balancing.measurement l b (insert a r) ml mr').
Qed.

(* Tree.Avl.Law.insertion.preservation.order *)
Theorem order
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (a : A) (t : Avl A), Proposition.Ordered R t -> Proposition.Ordered R (insert a t).
Proof.
  intros A E R O a t.
  match t with | Leaf | Node (l by IHl) b (r by IHr) h end by Tree.Avl.induction.
  - intro o.
    unfold Proposition.Ordered in |- *.
    simpl.
    ipso (\verum \conj (\verum \conj (\verum \conj \verum))).
  - intro o.
    unfold Proposition.Ordered in o.
    leibniz (Tree.Avl.Law.conversion.into.tree.case.recurrence l b r h) in o.
    let proof o0 := simpl o.
    match o0 with | below o1 end.
    match o1 with | above o2 end.
    match o2 with | ordl ordr end.
    unfold Proposition.Ordered in |- *.
    simpl.
    match (a <=> b) with | Less | Equal | Greater end |- c.
    (* [a] goes into the left subtree, and is below [b] as all of it is. *)
    + modus aequans (Ordered.Law.comparison.strict.specification a b), c |- ab.
      modus ponens IHl, ordl |- kept.
      lemma each
        : \forall (x : A), Tree.Binary.Proposition.BelongsTo x ((insert a l) \into Tree.Binary A) -> R x b.
      {
        intros x m.
        modus aequans (insertion.membership a x l), m |- w.
        match w with | e | m' end.
        - leibniz e in |- *.
          ipso ab.
        - modus aequans
            (Tree.Binary.Law.quantification.all.specification (\fun (y : A) . R y b)
              (l \into Tree.Binary A)),
            below
            |- under.
          ipso (under x m').
      }
      modus aequans
        (Tree.Binary.Law.quantification.all.specification
          (\fun (y : A) . R y b) ((insert a l) \into Tree.Binary A)),
        each
        |- inserted.
      lemma on : Proposition.Ordered R (node (insert a l) b r).
      {
        unfold Proposition.Ordered, node in |- *.
        simpl.
        ipso (inserted \conj (above \conj (kept \conj ordr))).
      }
      let proof facto
        := balancing.order
            (\fun (x : A) (y : A) (z : A) . Ordered.transitivity x y z)
            (insert a l) b r on.
      ipso facto.
    + ipso o.
    (* [a] goes into the right subtree, and is above [b] as all of it is. *)
    + modus aequans
        (Ordered.Law.comparison.strict.transposition.specification a b), c |- ba.
      modus ponens IHr, ordr |- kept.
      lemma each
        : \forall (x : A), Tree.Binary.Proposition.BelongsTo x ((insert a r) \into Tree.Binary A) -> R b x.
      {
        intros x m.
        modus aequans (insertion.membership a x r), m |- w.
        match w with | e | m' end.
        - leibniz e in |- *.
          ipso ba.
        - modus aequans
            (Tree.Binary.Law.quantification.all.specification (\fun (y : A) . R b y)
              (r \into Tree.Binary A)),
            above
            |- over.
          ipso (over x m').
      }
      modus aequans
        (Tree.Binary.Law.quantification.all.specification
          (\fun (y : A) . R b y) ((insert a r) \into Tree.Binary A)),
        each
        |- inserted.
      lemma on : Proposition.Ordered R (node l b (insert a r)).
      {
        unfold Proposition.Ordered, node in |- *.
        simpl.
        ipso (below \conj (inserted \conj (ordl \conj kept))).
      }
      let proof facto
        := balancing.order
            (\fun (x : A) (y : A) (z : A) . Ordered.transitivity x y z)
            l b (insert a r) on.
      ipso facto.
Qed.

(* The balance of [insert a t] and its height are proved by one
 * induction: [balance] needs the subtree it receives to be at most two
 * apart from its sibling, which is what the height bound says, and the
 * height bound reads the rotation laws, which need that subtree balanced.
 *)
(* Tree.Avl.Law.insertion.preservation.invariance *)
Lemma invariance
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (a : A) (t : Avl A),
      Proposition.Measured t -> Proposition.Balanced t ->
        Proposition.Balanced (insert a t)
        \Conjunction (height (insert a t) = height t
                      \Disjunction height (insert a t) = (\increment (height t))).
Proof.
  intros A E R O a t.
  match t with | Leaf | Node (l by IHl) b (r by IHr) h end by Tree.Avl.induction.
  - intros m bt.
    simpl.
    ipso
      ((((refl _) \disj _) \conj (\verum \conj \verum)) \conj
        (_ \disj (refl _))).
  - intros m bt.
    let proof m0 := simpl m.
    match m0 with | e m' end.
    match m' with | ml mr end.
    let proof b0 := simpl bt.
    match b0 with | rel b' end.
    match b' with | bl br end.
    simpl.
    match (a <=> b) with | Less | Equal | Greater end |- c.
    (* [a] goes into the left subtree. *)
    + modus ponens IHl, ml |- IHl'.
      modus ponens IHl', bl |- ih.
      match ih with | bl' g end.
      let proof ml' := insertion.preservation.measurement a l ml.
      lemma near
        : height (insert a l) = height r
          \Disjunction height (insert a l) = (\increment (height r))
          \Disjunction height r = (\increment (height (insert a l)))
          \Disjunction height (insert a l) = (\increment (\increment (height r)))
          \Disjunction height r = (\increment (\increment (height (insert a l)))).
      {
        match rel with | q | rel' end.
        - match g with | k | k end.
          + ipso ((trans k, q) \disj _).
          + leibniz q in k.
            ipso (_ \disj (k \disj _)).
        - match rel' with | q | q end.
          + match g with | k | k end.
            * ipso (_ \disj ((trans k, q) \disj _)).
            * leibniz q in k.
              ipso (_ \disj (_ \disj (_ \disj (k \disj _)))).
          + match g with | k | k end.
            * leibniz (symm k) in q.
              ipso (_ \disj (_ \disj (q \disj _))).
            * ipso ((trans k, (symm q)) \disj _).
      }
      divide et impera.
      * let proof facto := balancing.balance (insert a l) b r ml' mr bl' br near.
        ipso facto.
      * leibniz e in |- *.
        unfold balance in |- *.
        match ((height (insert a l)) == (\increment (\increment (height r)))) with
        | true
        | false
        end |- t1.
        --
          modus aequans
          (Setoid.Decidable.reflection
            (height (insert a l)) (\increment (\increment (height r)))),
          t1
          |- e1.
          match rel with | q | rel' end.
          ++
            match g with | k | k end.
            **
              leibniz
                -> k,
                -> q
                in e1.
              ex (order_strict_distinction _ _ (incrementation_order_twice _) e1) quodlibet.
            **
              leibniz k in e1.
              let proof e1' := incrementation_injectivity _ _ e1.
              leibniz q in e1'.
              ex (order_strict_distinction _ _ (incrementation_order_extensivity _) e1')
                quodlibet.
          ++
            match rel' with | q | q end.
            **
              match g with | k | k end.
              --- leibniz
                    -> k,
                    -> q
                    in e1.
                  let proof e1' := incrementation_injectivity _ _ e1.
                  ex (order_strict_distinction _ _ (incrementation_order_extensivity _) e1')
                    quodlibet.
              --- leibniz q in |- *.
                  leibniz (maximum_incrementation_left (height r)) in |- *.
                  leibniz (symm e1) in |- *.
                  let proof facto
                    := rotation.right.growth (insert a l) b r ml' bl' e1.
                  ipso facto.
            **
              match g with | k | k end.
              --- leibniz
                    -> k,
                    -> q
                    in e1.
                  ex (order_strict_distinction _ _ (incrementation_order_thrice _) e1) quodlibet.
              --- leibniz k in e1.
                  let proof e1' := incrementation_injectivity _ _ e1.
                  leibniz q in e1'.
                  ex (order_strict_distinction _ _ (incrementation_order_twice _) e1') quodlibet.
        --
          match ((height r) == (\increment (\increment (height (insert a l))))) with
          | true
          | false
          end |- t2.
          ++
            modus aequans
              (Setoid.Decidable.reflection
                (height r) (\increment (\increment (height (insert a l))))),
              t2
              |- e2.
            match rel with | q | rel' end.
            **
              match g with | k | k end.
              --- leibniz
                    -> k,
                    -> q
                    in e2.
                  ex (order_strict_distinction _ _ (incrementation_order_twice _) e2) quodlibet.
              --- leibniz
                    -> k,
                    -> q
                    in e2.
                  ex (order_strict_distinction _ _ (incrementation_order_thrice _) e2) quodlibet.
            **
              match rel' with | q | q end.
              --- match g with | k | k end.
                  +++ leibniz
                        -> k,
                        -> q
                        in e2.
                      ex
                        (order_strict_distinction _ _ (incrementation_order_thrice _) e2)
                        quodlibet.
                  +++ leibniz q in k.
                      modus aequans
                        (Setoid.Decidable.reflection
                          (height (insert a l)) (\increment (\increment (height r)))),
                        k
                        |- t.
                      leibniz t in t1.
                      ex t1 quodlibet.
              --- match g with | k | k end.
                  +++ leibniz
                        -> k,
                        -> q
                        in e2.
                      let proof e2' := incrementation_injectivity _ _ e2.
                      ex
                        (order_strict_distinction _ _
                          (incrementation_order_extensivity _) e2')
                        quodlibet.
                  +++ leibniz
                        -> k,
                        -> q
                        in e2.
                      let proof e2' := incrementation_injectivity _ _ e2.
                      ex
                        (order_strict_distinction _ _ (incrementation_order_twice _) e2')
                        quodlibet.
          ++
            unfold node in |- *.
            simpl.
            match rel with | q | rel' end.
            **
              match g with | k | k end.
              --- leibniz k in |- *.
                  ipso ((refl _) \disj _).
              --- leibniz k in |- *.
                  leibniz q in |- *.
                  leibniz (maximum_incrementation_left (height r)) in |- *.
                  leibniz (Ordered.Law.maximum.idempotence (height r)) in |- *.
                  ipso (_ \disj (refl _)).
            **
              match rel' with | q | q end.
              --- match g with | k | k end.
                  +++ leibniz k in |- *.
                      ipso ((refl _) \disj _).
                  +++ leibniz q in k.
                      modus aequans
                        (Setoid.Decidable.reflection
                          (height (insert a l)) (\increment (\increment (height r)))),
                        k
                        |- t.
                      leibniz t in t1.
                      ex t1 quodlibet.
              --- match g with | k | k end.
                  +++ leibniz k in |- *.
                      ipso ((refl _) \disj _).
                  +++ leibniz k in |- *.
                      leibniz q in |- *.
                      leibniz (Ordered.Law.maximum.idempotence (\increment (height l))) in |- *.
                      leibniz
                        (Ordered.Law.maximum.commutativity (height l) (\increment (height l)))
                        in |- *.
                      leibniz (maximum_incrementation_left (height l)) in |- *.
                      ipso ((refl _) \disj _).
    (* [a] is [b], already in the tree: nothing changes. *)
    + simpl.
      ipso (bt \conj ((refl _) \disj _)).
    (* [a] goes into the right subtree. *)
    + modus ponens IHr, mr |- IHr'.
      modus ponens IHr', br |- ih.
      match ih with | br' g end.
      let proof mr' := insertion.preservation.measurement a r mr.
      lemma near
        : height l = height (insert a r)
          \Disjunction height l = (\increment (height (insert a r)))
          \Disjunction height (insert a r) = (\increment (height l))
          \Disjunction height l = (\increment (\increment (height (insert a r))))
          \Disjunction height (insert a r) = (\increment (\increment (height l))).
      {
        match rel with | q | rel' end.
        - match g with | k | k end.
          + ipso ((trans q, (symm k)) \disj _).
          + leibniz (symm q) in k.
            ipso (_ \disj (_ \disj (k \disj _))).
        - match rel' with | q | q end.
          + match g with | k | k end.
            * leibniz (symm k) in q.
              ipso (_ \disj (q \disj _)).
            * ipso ((trans q, (symm k)) \disj _).
          + match g with | k | k end.
            * ipso (_ \disj (_ \disj ((trans k, q) \disj _))).
            * leibniz q in k.
              ipso (_ \disj (_ \disj (_ \disj (_ \disj k)))).
      }
      divide et impera.
      * let proof facto := balancing.balance l b (insert a r) ml mr' bl br' near.
        ipso facto.
      * leibniz e in |- *.
        unfold balance in |- *.
        match ((height l) == (\increment (\increment (height (insert a r))))) with
        | true
        | false
        end |- t1.
        --
          modus aequans
          (Setoid.Decidable.reflection
            (height l) (\increment (\increment (height (insert a r))))),
          t1
          |- e1.
          match rel with | q | rel' end.
          ++
            match g with | k | k end.
            **
              leibniz k in e1.
              leibniz (symm q) in e1.
              ex (order_strict_distinction _ _ (incrementation_order_twice _) e1) quodlibet.
            **
              leibniz k in e1.
              leibniz (symm q) in e1.
              ex (order_strict_distinction _ _ (incrementation_order_thrice _) e1) quodlibet.
          ++
            match rel' with | q | q end.
            **
              match g with | k | k end.
              --- leibniz
                    -> k,
                    -> q
                    in e1.
                  let proof e1' := incrementation_injectivity _ _ e1.
                  ex (order_strict_distinction _ _ (incrementation_order_extensivity _) e1')
                    quodlibet.
              --- leibniz
                    -> k,
                    -> q
                    in e1.
                  let proof e1' := incrementation_injectivity _ _ e1.
                  ex (order_strict_distinction _ _ (incrementation_order_twice _) e1') quodlibet.
            **
              match g with | k | k end.
              --- leibniz
                    -> k,
                    -> q
                    in e1.
                  ex (order_strict_distinction _ _ (incrementation_order_thrice _) e1) quodlibet.
              --- leibniz
                    -> k,
                    -> q
                    in e1.
                  ex
                    (order_strict_distinction _ _
                      (Nat0.Fast.Law.order.strict.transitivity
                        (incrementation_order_extensivity _)
                        (incrementation_order_thrice _))
                      e1)
                    quodlibet.
        --
          match ((height (insert a r)) == (\increment (\increment (height l)))) with
          | true
          | false
          end |- t2.
          ++
            modus aequans
              (Setoid.Decidable.reflection
                (height (insert a r)) (\increment (\increment (height l)))),
              t2
              |- e2.
            match rel with | q | rel' end.
            **
              match g with | k | k end.
              --- leibniz k in e2.
                  leibniz (symm q) in e2.
                  ex (order_strict_distinction _ _ (incrementation_order_twice _) e2) quodlibet.
              --- leibniz k in e2.
                  let proof e2' := incrementation_injectivity _ _ e2.
                  leibniz (symm q) in e2'.
                  ex (order_strict_distinction _ _ (incrementation_order_extensivity _) e2')
                    quodlibet.
            **
              match rel' with | q | q end.
              --- match g with | k | k end.
                  +++ leibniz k in e2.
                      leibniz q in e2.
                      ex
                        (order_strict_distinction _ _ (incrementation_order_thrice _) e2)
                        quodlibet.
                  +++ leibniz k in e2.
                      let proof e2' := incrementation_injectivity _ _ e2.
                      leibniz q in e2'.
                      ex
                        (order_strict_distinction _ _ (incrementation_order_twice _) e2')
                        quodlibet.
              --- match g with | k | k end.
                  +++ leibniz k in e2.
                      leibniz q in e2.
                      let proof e2' := incrementation_injectivity _ _ e2.
                      ex
                        (order_strict_distinction _ _
                          (incrementation_order_extensivity _) e2')
                        quodlibet.
                  +++ leibniz q in |- *.
                      leibniz
                        (Ordered.Law.maximum.commutativity (height l) (\increment (height l)))
                        in |- *.
                      leibniz (maximum_incrementation_left (height l)) in |- *.
                      leibniz (symm e2) in |- *.
                      let proof facto
                        := rotation.left.growth l b (insert a r) mr' br' e2.
                      ipso facto.
          ++
            unfold node in |- *.
            simpl.
            match rel with | q | rel' end.
            **
              match g with | k | k end.
              --- leibniz k in |- *.
                  ipso ((refl _) \disj _).
              --- leibniz k in |- *.
                  leibniz q in |- *.
                  leibniz
                    (Ordered.Law.maximum.commutativity (height r) (\increment (height r)))
                    in |- *.
                  leibniz (maximum_incrementation_left (height r)) in |- *.
                  leibniz (Ordered.Law.maximum.idempotence (height r)) in |- *.
                  ipso (_ \disj (refl _)).
            **
              match rel' with | q | q end.
              --- match g with | k | k end.
                  +++ leibniz k in |- *.
                      ipso ((refl _) \disj _).
                  +++ leibniz k in |- *.
                      leibniz q in |- *.
                      leibniz (Ordered.Law.maximum.idempotence (\increment (height r))) in |- *.
                      leibniz (maximum_incrementation_left (height r)) in |- *.
                      ipso ((refl _) \disj _).
              --- match g with | k | k end.
                  +++ leibniz k in |- *.
                      ipso ((refl _) \disj _).
                  +++ leibniz q in k.
                      modus aequans
                        (Setoid.Decidable.reflection
                          (height (insert a r)) (\increment (\increment (height l)))),
                        k
                        |- t.
                      leibniz t in t2.
                      ex t2 quodlibet.
Qed.

(* Tree.Avl.Law.insertion.preservation.balance *)
Theorem balance
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (a : A) (t : Avl A),
      Proposition.Measured t -> Proposition.Balanced t -> Proposition.Balanced (insert a t).
Proof.
  intros A E R O a t m bt.
  match (insertion.preservation.invariance a t m bt) with | kept _ end.
  ipso kept.
Qed.

End preservation. (* Tree.Avl.Law.insertion.preservation *)

(* Tree.Avl.Law.insertion.growth *)
Theorem growth
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (a : A) (t : Avl A),
      Proposition.Measured t -> Proposition.Balanced t ->
      height (insert a t) = height t \Disjunction height (insert a t) = (\increment (height t)).
Proof.
  intros A E R O a t m bt.
  match (insertion.preservation.invariance a t m bt) with | _ grown end.
  ipso grown.
Qed.

(* [belongs_to] and [insert] walk the same path, so the size laws read the
 * tree's shape alone and ask for no ordered tree.
 *)
Module size. (* Tree.Avl.Law.insertion.size *)

(* Tree.Avl.Law.insertion.size.growth *)
Theorem growth
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (a : A) (t : Avl A),
      (a \belongs_to t) = false ->
      \cardinality ((insert a t) \into Tree.Binary A)
        = (\increment (\cardinality (t \into Tree.Binary A))).
Proof.
  intros A E R O a t.
  match t with | Leaf | Node (l by IHl) b (r by IHr) n end by Tree.Avl.induction.
  - intro e.
    quod idem est.
  - intro e.
    unfold (_ \belongs_to _) in e.
    simpl e.
    simpl.
    match (a <=> b) with | Less | Equal | Greater end |- c.
    + let proof s := balancing.size (insert a l) b r.
      leibniz s in |- *.
      unfold node in |- *.
      leibniz
        -> (Tree.Avl.Law.conversion.into.tree.case.recurrence
              (insert a l) b r (\increment (\max (height (insert a l)) (height r)))),
        -> (Tree.Avl.Law.conversion.into.tree.case.recurrence l b r n)
        in |- *.
      leibniz
        -> (Tree.Binary.Law.size.case.recurrence
              ((insert a l) \into Tree.Binary A) b (r \into Tree.Binary A)),
        -> (Tree.Binary.Law.size.case.recurrence (l \into Tree.Binary A) b (r \into Tree.Binary A))
        in |- *.
      leibniz (IHl e) in |- *.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
      let x := (\cardinality (l \into Tree.Binary A)) \into \Nat0.
      let y := (\cardinality (r \into Tree.Binary A)) \into \Nat0.
      let &x in |- *.
      let &y in |- *.
      leibniz?
        (Nat0.Law.incrementation.specification x),
        (Nat0.Law.addition.associativity 1%n0 x y),
        (Nat0.Law.incrementation.specification (x \add y))
        in |- *.
      quod idem est.
    + ex e quodlibet.
    + let proof s := balancing.size l b (insert a r).
      leibniz s in |- *.
      unfold node in |- *.
      leibniz
        -> (Tree.Avl.Law.conversion.into.tree.case.recurrence
              l b (insert a r) (\increment (\max (height l) (height (insert a r))))),
        -> (Tree.Avl.Law.conversion.into.tree.case.recurrence l b r n)
        in |- *.
      leibniz
        -> (Tree.Binary.Law.size.case.recurrence
              (l \into Tree.Binary A) b ((insert a r) \into Tree.Binary A)),
        -> (Tree.Binary.Law.size.case.recurrence (l \into Tree.Binary A) b (r \into Tree.Binary A))
        in |- *.
      leibniz (IHr e) in |- *.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
      let x := (\cardinality (l \into Tree.Binary A)) \into \Nat0.
      let y := (\cardinality (r \into Tree.Binary A)) \into \Nat0.
      let &x in |- *.
      let &y in |- *.
      leibniz?
        (Nat0.Law.incrementation.specification y),
        (Nat0.Law.addition.left.commutativity x 1%n0 y),
        (Nat0.Law.incrementation.specification (x \add y))
        in |- *.
      quod idem est.
Qed.

(* Tree.Avl.Law.insertion.size.invariance *)
Theorem invariance
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (a : A) (t : Avl A),
      (a \belongs_to t) = true ->
      \cardinality ((insert a t) \into Tree.Binary A) = \cardinality (t \into Tree.Binary A).
Proof.
  intros A E R O a t.
  match t with | Leaf | Node (l by IHl) b (r by IHr) n end by Tree.Avl.induction.
  - quod est absurdum.
  - intro e.
    unfold (_ \belongs_to _) in e.
    simpl e.
    simpl.
    match (a <=> b) with | Less | Equal | Greater end |- c.
    + let proof s := balancing.size (insert a l) b r.
      leibniz s in |- *.
      unfold node in |- *.
      leibniz
        -> (Tree.Avl.Law.conversion.into.tree.case.recurrence
              (insert a l) b r (\increment (\max (height (insert a l)) (height r)))),
        -> (Tree.Avl.Law.conversion.into.tree.case.recurrence l b r n)
        in |- *.
      leibniz
        -> (Tree.Binary.Law.size.case.recurrence
              ((insert a l) \into Tree.Binary A) b (r \into Tree.Binary A)),
        -> (Tree.Binary.Law.size.case.recurrence (l \into Tree.Binary A) b (r \into Tree.Binary A))
        in |- *.
      leibniz (IHl e) in |- *.
      quod idem est.
    + quod idem est.
    + let proof s := balancing.size l b (insert a r).
      leibniz s in |- *.
      unfold node in |- *.
      leibniz
        -> (Tree.Avl.Law.conversion.into.tree.case.recurrence
              l b (insert a r) (\increment (\max (height l) (height (insert a r))))),
        -> (Tree.Avl.Law.conversion.into.tree.case.recurrence l b r n)
        in |- *.
      leibniz
        -> (Tree.Binary.Law.size.case.recurrence
              (l \into Tree.Binary A) b ((insert a r) \into Tree.Binary A)),
        -> (Tree.Binary.Law.size.case.recurrence (l \into Tree.Binary A) b (r \into Tree.Binary A))
        in |- *.
      leibniz (IHr e) in |- *.
      quod idem est.
Qed.

End size. (* Tree.Avl.Law.insertion.size *)

End insertion. (* Tree.Avl.Law.insertion *)

Module removing1. (* Tree.Avl.Law.removing *)

Module minimum. (* Tree.Avl.Law.removing.minimum *)

Module case. (* Tree.Avl.Law.removing.minimum.case *)

(* Tree.Avl.Law.removing.minimum.case.base *)
Theorem base : \forall {A : \Universe}, remove.minimum (@Tree.Avl.Leaf A) = Tree.Avl.Leaf.
Proof.
  intro A.
  quod idem est.
Qed.

(* Tree.Avl.Law.removing.minimum.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (l : Avl A) (a : A) (r : Avl A) (h : \Nat0.Fast),
      remove.minimum (Tree.Avl.Node l a r h)
      = match get.minimum l with
        | None   => r
        | Some _ => balance (remove.minimum l) a r
        end.
Proof.
  intros A l a r h.
  match l with | Leaf | Node ll la lr lh end.
  - quod idem est.
  - simpl.
    match (get.minimum ll) with | | x end; quod idem est.
Qed.

End case. (* Tree.Avl.Law.removing.minimum.case *)

(* This law asks for no ordered tree: on any tree, the first element in order and the tree
 * that is left hold what the tree held.
 *)
(* Tree.Avl.Law.removing.minimum.membership *)
Theorem membership
  : \forall {A : \Universe} (t : Avl A) (m : A),
      get.minimum t = Some m ->
      \forall (b : A),
        Tree.Binary.Proposition.BelongsTo b (t \into Tree.Binary A)
          \Biconditional b = m \Disjunction Tree.Binary.Proposition.BelongsTo b ((remove.minimum t) \into Tree.Binary A).
Proof.
  intros A t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) n end by Tree.Avl.induction.
  - quod est absurdum.
  - intros m.
    leibniz (removing1.minimum.case.recurrence l a r n) in |- *.
    simpl.
    match (get.minimum l) with | None | Some m' end |- found.
    + intros e b.
      lemma empty : l = Tree.Avl.Leaf.
      {
        match l with | Leaf | Node ll la lr ln end.
        - quod idem est.
        - simpl found.
          match (get.minimum ll) with | | x end; quod est absurdum.
      }
      let proof am := Option.Law.some.injectivity e.
      leibniz empty in |- *.
      leibniz (symm am) in |- *.
      divide et impera.
      * intro h.
        leibniz (Tree.Avl.Law.conversion.membership.case.recurrence b Leaf a r n) in h.
        match h with | f | h' end; try? [quod est absurdum].
        ipso h'.
      * intro h.
        disj _, h.
    + intros e b.
      let proof mm := Option.Law.some.injectivity e.
      leibniz (symm mm) in |- *.
      let proof bm := balancing.membership (remove.minimum l) a r b.
      unfold node in bm.
      let proof spec := IHl m' (refl (Some m')) b.
      divide et impera.
      * intro h.
        leibniz (Tree.Avl.Law.conversion.membership.case.recurrence b l a r n) in h.
        match h with | inside | others end.
        --
          modus aequans spec, inside |- d.
          match d with | least | kept end.
          ++ disj least, _.
          ++
            modus aequans bm, (kept \disj _) |- now.
            disj _, now.
        --
          modus aequans bm, (_ \disj others) |- now.
          disj _, now.
      * intro h.
        match h with | least | h' end.
        --
          modus aequans spec, (least \disj _) |- inside.
          disj inside, _.
        --
          modus aequans bm, h' |- h''.
          leibniz
            (Tree.Avl.Law.conversion.membership.case.recurrence
              b (remove.minimum l) a r
              ((\increment \max (height (remove.minimum l)) (height r))))
            in h''.
          match h'' with | kept | others end.
          ++
            modus aequans spec, (_ \disj kept) |- inside.
            disj inside, _.
          ++ disj _, others.
Qed.

(* Transitivity is the one property of [R] this law reads, so it takes
 * that alone and no comparison.
 *)
(* Tree.Avl.Law.removing.minimum.minimality *)
Theorem minimality
  : \forall {A : \Universe} {R : A -> A -> \Prop},
      (\forall (x : A) (y : A) (z : A), R x y -> R y z -> R x z) ->
      \forall (t : Avl A) (m : A),
        Proposition.Ordered R t -> get.minimum t = Some m ->
        Tree.Binary.Proposition.All (\fun (b : A) . R m b) ((remove.minimum t) \into Tree.Binary A).
Proof.
  intros A R transitive t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) h end by Tree.Avl.induction.
  - quod est absurdum.
  - intros m o.
    unfold Proposition.Ordered in o.
    leibniz (Tree.Avl.Law.conversion.into.tree.case.recurrence l a r h) in o.
    simpl o.
    match o with | below o1 end.
    match o1 with | above o2 end.
    match o2 with | lower upper end.
    leibniz (removing1.minimum.case.recurrence l a r h) in |- *.
    simpl.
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
      let proof smaller := IHl m' lower (refl (Some m')).
      lemma inside : Tree.Binary.Proposition.BelongsTo m' (l \into Tree.Binary A).
      {
        modus aequans
          (removing1.minimum.membership l m' found m'), ((refl m') \disj _)
          |- member.
        ipso member.
      }
      modus aequans
        (Tree.Binary.Law.quantification.all.specification (\fun (b : A) . R b a)
          (l \into Tree.Binary A)),
        below
        |- each.
      let proof ma
        : R m' a
        := each m' inside.
      lemma beyond : Tree.Binary.Proposition.All (\fun (b : A) . R m' b) (r \into Tree.Binary A).
      {
        let proof facto
          := Tree.Binary.Law.quantification.all.monotonicity
              (\fun (b : A) (ab : R a b) . transitive m' a b ma ab) above.
        ipso facto.
      }
      lemma whole
        : Tree.Binary.Proposition.All (\fun (b : A) . R m' b)
            ((node (remove.minimum l) a r) \into Tree.Binary A).
      {
        unfold node in |- *.
        simpl.
        ipso (smaller \conj (ma \conj beyond)).
      }
      modus aequans
        (Tree.Binary.Law.quantification.all.specification
          (\fun (b : A) . R m' b) ((node (remove.minimum l) a r) \into Tree.Binary A)),
        whole
        |- every.
      lemma moved
        : \forall (x : A),
          Tree.Binary.Proposition.BelongsTo x ((balance (remove.minimum l) a r) \into Tree.Binary A) -> R m' x.
      {
        intros x member.
        modus aequans (balancing.membership (remove.minimum l) a r x), member |- there.
        ipso (every x there).
      }
      modus aequans
        (Tree.Binary.Law.quantification.all.specification
          (\fun (b : A) . R m' b) ((balance (remove.minimum l) a r) \into Tree.Binary A)),
        moved
        |- done.
      ipso done.
Qed.

Module preservation. (* Tree.Avl.Law.removing.minimum.preservation *)

(* What is left of the left subtree was in it, so it is still below [a]. *)
(* Tree.Avl.Law.removing.minimum.preservation.order *)
Theorem order
  : \forall {A : \Universe} {R : A -> A -> \Prop},
      (\forall (x : A) (y : A) (z : A), R x y -> R y z -> R x z) ->
      \forall (t : Avl A),
        Proposition.Ordered R t -> Proposition.Ordered R (remove.minimum t).
Proof.
  intros A R transitive t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) h end by Tree.Avl.induction.
  - intro o.
    ipso o.
  - intro o.
    unfold Proposition.Ordered in o.
    leibniz (Tree.Avl.Law.conversion.into.tree.case.recurrence l a r h) in o.
    simpl o.
    match o with | below o1 end.
    match o1 with | above o2 end.
    match o2 with | lower upper end.
    leibniz (removing1.minimum.case.recurrence l a r h) in |- *.
    match (get.minimum l) with | None | Some m' end |- found.
    + ipso upper.
    + let proof kept := IHl lower.
      modus aequans
        (Tree.Binary.Law.quantification.all.specification (\fun (b : A) . R b a)
          (l \into Tree.Binary A)),
        below
        |- each.
      lemma every : \forall (x : A), Tree.Binary.Proposition.BelongsTo x ((remove.minimum l) \into Tree.Binary A) -> R x a.
      {
        intros x member.
        modus aequans (removing1.minimum.membership l m' found x), (_ \disj member)
          |- inside.
        ipso (each x inside).
      }
      modus aequans
        (Tree.Binary.Law.quantification.all.specification (\fun (b : A) . R b a)
          ((remove.minimum l) \into Tree.Binary A)),
        every
        |- smaller.
      lemma on : Proposition.Ordered R (node (remove.minimum l) a r).
      {
        unfold Proposition.Ordered, node in |- *.
        simpl.
        ipso (smaller \conj (above \conj (kept \conj upper))).
      }
      ipso (balancing.order transitive (remove.minimum l) a r on).
Qed.

(* Tree.Avl.Law.removing.minimum.preservation.measurement *)
Theorem measurement
  : \forall {A : \Universe} (t : Avl A),
      Proposition.Measured t -> Proposition.Measured (remove.minimum t).
Proof.
  intros A t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) h end by Tree.Avl.induction.
  - intro mt.
    ipso mt.
  - intro mt.
    let proof m0 := simpl mt.
    match m0 with | _ m' end.
    match m' with | ml mr end.
    leibniz (removing1.minimum.case.recurrence l a r h) in |- *.
    match (get.minimum l) with | None | Some x end |- found.
    + ipso mr.
    + let proof ml' := IHl ml.
      ipso (balancing.measurement (remove.minimum l) a r ml' mr).
Qed.

(* The balance of what [remove.minimum] leaves and its height are proved by one
 * induction, as for [insert]: the height bound keeps the two subtrees of
 * each rebuilt node within [balance]'s reach.
 *)
(* Tree.Avl.Law.removing.minimum.preservation.invariance *)
Lemma invariance
  : \forall {A : \Universe} (t : Avl A),
      Proposition.Measured t -> Proposition.Balanced t ->
      Proposition.Balanced (remove.minimum t)
        \Conjunction (height (remove.minimum t) = height t
                      \Disjunction (\increment (height (remove.minimum t))) = height t).
Proof.
  intros A t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) h end by Tree.Avl.induction.
  - intros mt bt.
    ipso (bt \conj ((refl _) \disj _)).
  - intros mt bt.
    let proof m0 := simpl mt.
    match m0 with | e m' end.
    match m' with | ml mr end.
    let proof b0 := simpl bt.
    match b0 with | rel b' end.
    match b' with | bl br end.
    leibniz (removing1.minimum.case.recurrence l a r h) in |- *.
    match (get.minimum l) with | None | Some x end |- found.
    + lemma empty : l = Tree.Avl.Leaf.
      {
        match l with | Leaf | Node ll la lr ln end.
        - quod idem est.
        - simpl found.
          match (get.minimum ll) with | | y end; quod est absurdum.
      }
      divide et impera.
      * ipso br.
      * leibniz e in |- *.
        leibniz empty in |- *.
        let proof z
          : height (@Tree.Avl.Leaf A) = Nat0.Fast.Zero
          := refl _.
        leibniz z in |- *.
        match (Nat0.Fast.Law.maximum.identity (height r)) with | left _ end.
        leibniz left in |- *.
        ipso (_ \disj (refl _)).
    + let proof ml' := removing1.minimum.preservation.measurement l ml.
      let proof ih := IHl ml bl.
      match ih with | bl' g end.
      lemma near
        : height (remove.minimum l) = height r
          \Disjunction height (remove.minimum l) = (\increment (height r))
          \Disjunction height r = (\increment (height (remove.minimum l)))
          \Disjunction height (remove.minimum l) = (\increment (\increment (height r)))
          \Disjunction height r = (\increment (\increment (height (remove.minimum l)))).
      {
        match rel with | q | rel' end.
        - match g with | k | k end.
          + ipso ((trans k, q) \disj _).
          + ipso (_ \disj (_ \disj ((symm (trans k, q)) \disj _))).
        - match rel' with | q | q end.
          + match g with | k | k end.
            * ipso (_ \disj ((trans k, q) \disj _)).
            * ipso ((incrementation_injectivity _ _ (trans k, q)) \disj _).
          + match g with | k | k end.
            * leibniz (symm k) in q.
              ipso (_ \disj (_ \disj (q \disj _))).
            * leibniz (symm k) in q.
              ipso (_ \disj (_ \disj (_ \disj (_ \disj q)))).
      }
      divide et impera.
      * ipso (balancing.balance (remove.minimum l) a r ml' mr bl' br near).
      * leibniz e in |- *.
        ipso (balancing.shrinkage.left (remove.minimum l) a r (height l) mr br rel g).
Qed.

(* Tree.Avl.Law.removing.minimum.preservation.balance *)
Theorem balance
  : \forall {A : \Universe} (t : Avl A),
      Proposition.Measured t -> Proposition.Balanced t -> Proposition.Balanced (remove.minimum t).
Proof.
  intros A t mt bt.
  match (removing1.minimum.preservation.invariance t mt bt) with | kept _ end.
  ipso kept.
Qed.

End preservation. (* Tree.Avl.Law.removing.minimum.preservation *)

(* Tree.Avl.Law.removing.minimum.shrinkage *)
Theorem shrinkage
  : \forall {A : \Universe} (t : Avl A),
      Proposition.Measured t -> Proposition.Balanced t ->
      height (remove.minimum t) = height t
      \Disjunction (\increment (height (remove.minimum t))) = height t.
Proof.
  intros A t mt bt.
  match (removing1.minimum.preservation.invariance t mt bt) with | _ shrunk end.
  ipso shrunk.
Qed.

(* Tree.Avl.Law.removing.minimum.size *)
Theorem size
  : \forall {A : \Universe} (t : Avl A) (m : A),
      get.minimum t = Some m ->
      (\increment (\cardinality ((remove.minimum t) \into Tree.Binary A)))
      = \cardinality (t \into Tree.Binary A).
Proof.
  intros A t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) n end by Tree.Avl.induction.
  - quod est absurdum.
  - intros m.
    leibniz (removing1.minimum.case.recurrence l a r n) in |- *.
    simpl.
    leibniz
      -> (Tree.Avl.Law.conversion.into.tree.case.recurrence l a r n),
      -> (Tree.Binary.Law.size.case.recurrence (l \into Tree.Binary A) a (r \into Tree.Binary A))
      in |- *.
    match (get.minimum l) with | None | Some m' end |- found.
    + intro e.
      lemma empty : l = Tree.Avl.Leaf.
      {
        match l with | Leaf | Node ll la lr ln end.
        - quod idem est.
        - simpl found.
          match (get.minimum ll) with | | y end; quod est absurdum.
      }
      leibniz empty in |- *.
      quod idem est.
    + intro e.
      let proof spec := IHl m' (refl (Some m')).
      let proof s := balancing.size (remove.minimum l) a r.
      leibniz s in |- *.
      unfold node in |- *.
      leibniz
        -> (Tree.Avl.Law.conversion.into.tree.case.recurrence
              (remove.minimum l) a r
              (\increment (\max (height (remove.minimum l)) (height r)))),
        -> (Tree.Binary.Law.size.case.recurrence
              ((remove.minimum l) \into Tree.Binary A) a (r \into Tree.Binary A))
        in |- *.
      leibniz (symm spec) in |- *.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
      let x := (\cardinality ((remove.minimum l) \into Tree.Binary A)) \into \Nat0.
      let y := (\cardinality (r \into Tree.Binary A)) \into \Nat0.
      let &x in |- *.
      let &y in |- *.
      leibniz?
        (Nat0.Law.incrementation.specification x),
        (Nat0.Law.addition.associativity 1%n0 x y),
        (Nat0.Law.incrementation.specification (x \add y))
        in |- *.
      quod idem est.
Qed.

End minimum. (* Tree.Avl.Law.removing.minimum *)

Module maximum. (* Tree.Avl.Law.removing.maximum *)

Module case. (* Tree.Avl.Law.removing.maximum.case *)

(* Tree.Avl.Law.removing.maximum.case.base *)
Theorem base : \forall {A : \Universe}, remove.maximum (@Tree.Avl.Leaf A) = Tree.Avl.Leaf.
Proof.
  intro A.
  quod idem est.
Qed.

(* Tree.Avl.Law.removing.maximum.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (l : Avl A) (a : A) (r : Avl A) (h : \Nat0.Fast),
      remove.maximum (Tree.Avl.Node l a r h)
      = match get.maximum r with
        | None   => l
        | Some _ => balance l a (remove.maximum r)
        end.
Proof.
  intros A l a r h.
  match r with | Leaf | Node rl ra rr rh end.
  - quod idem est.
  - simpl.
    match (get.maximum rr) with | | x end; quod idem est.
Qed.

End case. (* Tree.Avl.Law.removing.maximum.case *)

(* This law asks for no ordered tree: on any tree, the last element in order and the tree
 * that is left hold what the tree held.
 *)
(* Tree.Avl.Law.removing.maximum.membership *)
Theorem membership
  : \forall {A : \Universe} (t : Avl A) (m : A),
      get.maximum t = Some m ->
      \forall (b : A),
        Tree.Binary.Proposition.BelongsTo b (t \into Tree.Binary A)
          \Biconditional b = m \Disjunction Tree.Binary.Proposition.BelongsTo b ((remove.maximum t) \into Tree.Binary A).
Proof.
  intros A t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) n end by Tree.Avl.induction.
  - quod est absurdum.
  - intros m.
    leibniz (removing1.maximum.case.recurrence l a r n) in |- *.
    simpl.
    match (get.maximum r) with | None | Some m' end |- found.
    + intros e b.
      lemma empty : r = Tree.Avl.Leaf.
      {
        match r with | Leaf | Node rl ra rr rn end.
        - quod idem est.
        - simpl found.
          match (get.maximum rr) with | | x end; quod est absurdum.
      }
      let proof am := Option.Law.some.injectivity e.
      leibniz empty in |- *.
      leibniz (symm am) in |- *.
      divide et impera.
      * intro h.
        leibniz (Tree.Avl.Law.conversion.membership.case.recurrence b l a Leaf n) in h.
        match h with | inside | h' end.
        -- ipso (_ \disj inside).
        --
          match h' with | here | f end; try? [quod est absurdum].
          ipso (here \disj _).
      * intro h.
        leibniz (Tree.Avl.Law.conversion.membership.case.recurrence b l a Leaf n) in |- *.
        match h with | here | inside end.
        -- ipso (_ \disj (here \disj _)).
        -- disj inside, _.
    + intros e b.
      let proof mm := Option.Law.some.injectivity e.
      leibniz (symm mm) in |- *.
      let proof bm := balancing.membership l a (remove.maximum r) b.
      unfold node in bm.
      let proof spec := IHr m' (refl (Some m')) b.
      divide et impera.
      * intro h.
        leibniz (Tree.Avl.Law.conversion.membership.case.recurrence b l a r n) in h.
        match h with | inside | h' end.
        --
          modus aequans bm, (inside \disj _) |- now.
          disj _, now.
        --
          match h' with | here | beyond end.
          ++
            modus aequans bm, (_ \disj (here \disj _)) |- now.
            disj _, now.
          ++
            modus aequans spec, beyond |- d.
            match d with | greatest | kept end.
            ** disj greatest, _.
            **
              modus aequans bm, (_ \disj (_ \disj kept)) |- now.
              disj _, now.
      * intro h.
        match h with | greatest | h' end.
        --
          modus aequans spec, (greatest \disj _) |- beyond.
          ipso (_ \disj (_ \disj beyond)).
        --
          modus aequans bm, h' |- h''.
          leibniz
            (Tree.Avl.Law.conversion.membership.case.recurrence
              b l a (remove.maximum r)
              ((\increment \max (height l) (height (remove.maximum r)))))
            in h''.
          match h'' with | inside | h''' end.
          ++ disj inside, _.
          ++
            match h''' with | here | kept end.
            ** ipso (_ \disj (here \disj _)).
            **
              modus aequans spec, (_ \disj kept) |- beyond.
              ipso (_ \disj (_ \disj beyond)).
Qed.

(* Transitivity is the one property of [R] this law reads, so it takes
 * that alone and no comparison.
 *)
(* Tree.Avl.Law.removing.maximum.maximality *)
Theorem maximality
  : \forall {A : \Universe} {R : A -> A -> \Prop},
      (\forall (x : A) (y : A) (z : A), R x y -> R y z -> R x z) ->
      \forall (t : Avl A) (m : A),
        Proposition.Ordered R t -> get.maximum t = Some m ->
        Tree.Binary.Proposition.All (\fun (b : A) . R b m) ((remove.maximum t) \into Tree.Binary A).
Proof.
  intros A R transitive t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) h end by Tree.Avl.induction.
  - quod est absurdum.
  - intros m o.
    unfold Proposition.Ordered in o.
    leibniz (Tree.Avl.Law.conversion.into.tree.case.recurrence l a r h) in o.
    simpl o.
    match o with | below o1 end.
    match o1 with | above o2 end.
    match o2 with | lower upper end.
    leibniz (removing1.maximum.case.recurrence l a r h) in |- *.
    simpl.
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
      let proof larger := IHr m' upper (refl (Some m')).
      lemma inside : Tree.Binary.Proposition.BelongsTo m' (r \into Tree.Binary A).
      {
        modus aequans
          (removing1.maximum.membership r m' found m'), ((refl m') \disj _)
          |- member.
        ipso member.
      }
      modus aequans
        (Tree.Binary.Law.quantification.all.specification (\fun (b : A) . R a b)
          (r \into Tree.Binary A)),
        above
        |- each.
      let proof am
        : R a m'
        := each m' inside.
      lemma beyond : Tree.Binary.Proposition.All (\fun (b : A) . R b m') (l \into Tree.Binary A).
      {
        let proof facto
          := Tree.Binary.Law.quantification.all.monotonicity
              (\fun (b : A) (ba : R b a) . transitive b a m' ba am) below.
        ipso facto.
      }
      lemma whole
        : Tree.Binary.Proposition.All (\fun (b : A) . R b m')
            ((node l a (remove.maximum r)) \into Tree.Binary A).
      {
        unfold node in |- *.
        simpl.
        ipso (beyond \conj (am \conj larger)).
      }
      modus aequans
        (Tree.Binary.Law.quantification.all.specification
          (\fun (b : A) . R b m') ((node l a (remove.maximum r)) \into Tree.Binary A)),
        whole
        |- every.
      lemma moved
        : \forall (x : A),
          Tree.Binary.Proposition.BelongsTo x ((balance l a (remove.maximum r)) \into Tree.Binary A) -> R x m'.
      {
        intros x member.
        modus aequans (balancing.membership l a (remove.maximum r) x), member |- there.
        ipso (every x there).
      }
      modus aequans
        (Tree.Binary.Law.quantification.all.specification
          (\fun (b : A) . R b m') ((balance l a (remove.maximum r)) \into Tree.Binary A)),
        moved
        |- done.
      ipso done.
Qed.

Module preservation. (* Tree.Avl.Law.removing.maximum.preservation *)

(* What is left of the right subtree was in it, so it is still above [a]. *)
(* Tree.Avl.Law.removing.maximum.preservation.order *)
Theorem order
  : \forall {A : \Universe} {R : A -> A -> \Prop},
      (\forall (x : A) (y : A) (z : A), R x y -> R y z -> R x z) ->
      \forall (t : Avl A),
        Proposition.Ordered R t -> Proposition.Ordered R (remove.maximum t).
Proof.
  intros A R transitive t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) h end by Tree.Avl.induction.
  - intro o.
    ipso o.
  - intro o.
    unfold Proposition.Ordered in o.
    leibniz (Tree.Avl.Law.conversion.into.tree.case.recurrence l a r h) in o.
    simpl o.
    match o with | below o1 end.
    match o1 with | above o2 end.
    match o2 with | lower upper end.
    leibniz (removing1.maximum.case.recurrence l a r h) in |- *.
    match (get.maximum r) with | None | Some m' end |- found.
    + ipso lower.
    + let proof kept := IHr upper.
      modus aequans
        (Tree.Binary.Law.quantification.all.specification (\fun (b : A) . R a b)
          (r \into Tree.Binary A)),
        above
        |- each.
      lemma every : \forall (x : A), Tree.Binary.Proposition.BelongsTo x ((remove.maximum r) \into Tree.Binary A) -> R a x.
      {
        intros x member.
        modus aequans (removing1.maximum.membership r m' found x), (_ \disj member)
          |- inside.
        ipso (each x inside).
      }
      modus aequans
        (Tree.Binary.Law.quantification.all.specification (\fun (b : A) . R a b)
          ((remove.maximum r) \into Tree.Binary A)),
        every
        |- larger.
      lemma on : Proposition.Ordered R (node l a (remove.maximum r)).
      {
        unfold Proposition.Ordered, node in |- *.
        simpl.
        ipso (below \conj (larger \conj (lower \conj kept))).
      }
      ipso (balancing.order transitive l a (remove.maximum r) on).
Qed.

(* Tree.Avl.Law.removing.maximum.preservation.measurement *)
Theorem measurement
  : \forall {A : \Universe} (t : Avl A),
      Proposition.Measured t -> Proposition.Measured (remove.maximum t).
Proof.
  intros A t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) h end by Tree.Avl.induction.
  - intro mt.
    ipso mt.
  - intro mt.
    let proof m0 := simpl mt.
    match m0 with | _ m' end.
    match m' with | ml mr end.
    leibniz (removing1.maximum.case.recurrence l a r h) in |- *.
    match (get.maximum r) with | None | Some x end |- found.
    + ipso ml.
    + let proof mr' := IHr mr.
      ipso (balancing.measurement l a (remove.maximum r) ml mr').
Qed.

(* The balance of what [remove.maximum] leaves and its height are proved by one
 * induction, as for [remove.minimum].
 *)
(* Tree.Avl.Law.removing.maximum.preservation.invariance *)
Lemma invariance
  : \forall {A : \Universe} (t : Avl A),
      Proposition.Measured t -> Proposition.Balanced t ->
      Proposition.Balanced (remove.maximum t)
        \Conjunction (height (remove.maximum t) = height t
                      \Disjunction (\increment (height (remove.maximum t))) = height t).
Proof.
  intros A t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) h end by Tree.Avl.induction.
  - intros mt bt.
    ipso (bt \conj ((refl _) \disj _)).
  - intros mt bt.
    let proof m0 := simpl mt.
    match m0 with | e m' end.
    match m' with | ml mr end.
    let proof b0 := simpl bt.
    match b0 with | rel b' end.
    match b' with | bl br end.
    leibniz (removing1.maximum.case.recurrence l a r h) in |- *.
    match (get.maximum r) with | None | Some x end |- found.
    + lemma empty : r = Tree.Avl.Leaf.
      {
        match r with | Leaf | Node rl ra rr rn end.
        - quod idem est.
        - simpl found.
          match (get.maximum rr) with | | y end; quod est absurdum.
      }
      divide et impera.
      * ipso bl.
      * leibniz e in |- *.
        leibniz empty in |- *.
        let proof z
          : height (@Tree.Avl.Leaf A) = Nat0.Fast.Zero
          := refl _.
        leibniz z in |- *.
        match (Nat0.Fast.Law.maximum.identity (height l)) with | _ right end.
        leibniz right in |- *.
        ipso (_ \disj (refl _)).
    + let proof mr' := removing1.maximum.preservation.measurement r mr.
      let proof ih := IHr mr br.
      match ih with | br' g end.
      lemma near
        : height l = height (remove.maximum r)
          \Disjunction height l = (\increment (height (remove.maximum r)))
          \Disjunction height (remove.maximum r) = (\increment (height l))
          \Disjunction height l = (\increment (\increment (height (remove.maximum r))))
          \Disjunction height (remove.maximum r) = (\increment (\increment (height l))).
      {
        match rel with | q | rel' end.
        - match g with | k' | k' end.
          + ipso ((trans q, (symm k')) \disj _).
          + ipso (_ \disj ((trans q, (symm k')) \disj _)).
        - match rel' with | q | q end.
          + match g with | k' | k' end.
            * leibniz (symm k') in q.
              ipso (_ \disj (q \disj _)).
            * leibniz (symm k') in q.
              ipso (_ \disj (_ \disj (_ \disj (q \disj _)))).
          + match g with | k' | k' end.
            * ipso (_ \disj (_ \disj ((trans k', q) \disj _))).
            * ipso ((symm (incrementation_injectivity _ _ (trans k', q))) \disj _).
      }
      divide et impera.
      * ipso (balancing.balance l a (remove.maximum r) ml mr' bl br' near).
      * leibniz e in |- *.
        ipso (balancing.shrinkage.right l a (remove.maximum r) (height r) ml bl rel g).
Qed.

(* Tree.Avl.Law.removing.maximum.preservation.balance *)
Theorem balance
  : \forall {A : \Universe} (t : Avl A),
      Proposition.Measured t -> Proposition.Balanced t -> Proposition.Balanced (remove.maximum t).
Proof.
  intros A t mt bt.
  match (removing1.maximum.preservation.invariance t mt bt) with | kept _ end.
  ipso kept.
Qed.

End preservation. (* Tree.Avl.Law.removing.maximum.preservation *)

(* Tree.Avl.Law.removing.maximum.shrinkage *)
Theorem shrinkage
  : \forall {A : \Universe} (t : Avl A),
      Proposition.Measured t -> Proposition.Balanced t ->
      height (remove.maximum t) = height t
      \Disjunction (\increment (height (remove.maximum t))) = height t.
Proof.
  intros A t mt bt.
  match (removing1.maximum.preservation.invariance t mt bt) with | _ shrunk end.
  ipso shrunk.
Qed.

(* Tree.Avl.Law.removing.maximum.size *)
Theorem size
  : \forall {A : \Universe} (t : Avl A) (m : A),
      get.maximum t = Some m ->
      (\increment (\cardinality ((remove.maximum t) \into Tree.Binary A)))
      = \cardinality (t \into Tree.Binary A).
Proof.
  intros A t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) n end by Tree.Avl.induction.
  - quod est absurdum.
  - intros m.
    leibniz (removing1.maximum.case.recurrence l a r n) in |- *.
    simpl.
    leibniz
      -> (Tree.Avl.Law.conversion.into.tree.case.recurrence l a r n),
      -> (Tree.Binary.Law.size.case.recurrence (l \into Tree.Binary A) a (r \into Tree.Binary A))
      in |- *.
    match (get.maximum r) with | None | Some m' end |- found.
    + intro e.
      lemma empty : r = Tree.Avl.Leaf.
      {
        match r with | Leaf | Node rl ra rr rn end.
        - quod idem est.
        - simpl found.
          match (get.maximum rr) with | | y end; quod est absurdum.
      }
      leibniz empty in |- *.
      leibniz (Tree.Avl.Law.conversion.into.tree.case.base (A := A)) in |- *.
      leibniz (Tree.Binary.Law.size.case.base (A := A)) in |- *.
      match (Nat0.Fast.Law.addition.identity (\cardinality (l \into Tree.Binary A))) with | _ ri end.
      leibniz ri in |- *.
      quod idem est.
    + intro e.
      let proof spec := IHr m' (refl (Some m')).
      let proof s := balancing.size l a (remove.maximum r).
      leibniz s in |- *.
      unfold node in |- *.
      leibniz
        -> (Tree.Avl.Law.conversion.into.tree.case.recurrence
              l a (remove.maximum r)
              (\increment (\max (height l) (height (remove.maximum r))))),
        -> (Tree.Binary.Law.size.case.recurrence
              (l \into Tree.Binary A) a ((remove.maximum r) \into Tree.Binary A))
        in |- *.
      leibniz (symm spec) in |- *.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
      let x := (\cardinality (l \into Tree.Binary A)) \into \Nat0.
      let y := (\cardinality ((remove.maximum r) \into Tree.Binary A)) \into \Nat0.
      let &x in |- *.
      let &y in |- *.
      leibniz?
        (Nat0.Law.incrementation.specification y),
        (Nat0.Law.addition.left.commutativity x 1%n0 y),
        (Nat0.Law.incrementation.specification (x \add y))
        in |- *.
      quod idem est.
Qed.

End maximum. (* Tree.Avl.Law.removing.maximum *)

End removing1. (* Tree.Avl.Law.removing *)

Module joining. (* Tree.Avl.Law.joining *)

(* Tree.Avl.Law.joining.membership *)
Theorem membership
  : \forall {A : \Universe} (l : Avl A) (r : Avl A) (b : A),
      Tree.Binary.Proposition.BelongsTo b ((join l r) \into Tree.Binary A)
      \Biconditional Tree.Binary.Proposition.BelongsTo b (l \into Tree.Binary A)
        \Disjunction Tree.Binary.Proposition.BelongsTo b (r \into Tree.Binary A).
Proof.
  intros A l r b.
  unfold join in |- *.
  match (get.minimum r) with | None | Some m end |- found.
  - lemma empty : r = Tree.Avl.Leaf.
    {
      match r with | Leaf | Node rl ra rr rn end.
      - quod idem est.
      - simpl found.
        match (get.minimum rl) with | | y end; quod est absurdum.
    }
    leibniz empty in |- *.
    divide et impera.
    + intro h.
      disj h, _.
    + intro h.
      match h with | m | f end; try? [quod est absurdum].
      ipso m.
  - let r' := remove.minimum r in |- *.
    let proof bm := balancing.membership l m r' b.
    unfold node in bm.
    let proof spec := removing1.minimum.membership r m found b.
    divide et impera.
    + intro h.
      modus aequans bm, h |- h'.
      leibniz
        (Tree.Avl.Law.conversion.membership.case.recurrence
          b l m r' ((\increment \max (height l) (height r'))))
        in h'.
      match h' with | inside | rest end.
      * disj inside, _.
      * ipso (_ \disj (modus aequans spec, rest)).
    + intro h.
      match h with | inside | beyond end.
      * modus aequans bm, (inside \disj _) |- now.
        ipso now.
      * modus aequans spec, beyond |- rest.
        modus aequans bm, (_ \disj rest) |- now.
        ipso now.
Qed.

(* Tree.Avl.Law.joining.size *)
Theorem size
  : \forall {A : \Universe} (l : Avl A) (r : Avl A),
      \cardinality ((join l r) \into Tree.Binary A)
      = (\cardinality (l \into Tree.Binary A)) \add (\cardinality (r \into Tree.Binary A)).
Proof.
  intros A l r.
  unfold join in |- *.
  match (get.minimum r) with | None | Some m end |- found.
  - lemma empty : r = Tree.Avl.Leaf.
    {
      match r with | Leaf | Node rl ra rr rn end.
      - quod idem est.
      - simpl found.
        match (get.minimum rl) with | | y end; quod est absurdum.
    }
    leibniz empty in |- *.
    leibniz (Tree.Avl.Law.conversion.into.tree.case.base (A := A)) in |- *.
    leibniz (Tree.Binary.Law.size.case.base (A := A)) in |- *.
    match (Nat0.Fast.Law.addition.identity (\cardinality (l \into Tree.Binary A))) with | _ ri end.
    leibniz ri in |- *.
    quod idem est.
  - let r' := remove.minimum r in |- *.
    let proof spec := removing1.minimum.size r m found.
    leibniz (balancing.size l m r') in |- *.
    unfold node in |- *.
    leibniz
      (Tree.Avl.Law.conversion.into.tree.case.recurrence
        l m r' (\increment (\max (height l) (height r'))))
      in |- *.
    leibniz
      (Tree.Binary.Law.size.case.recurrence (l \into Tree.Binary A) m (r' \into Tree.Binary A))
      in |- *.
    leibniz (symm spec) in |- *.
    let &r' in |- *.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    let x := (\cardinality (l \into Tree.Binary A)) \into \Nat0.
    let y := (\cardinality (r' \into Tree.Binary A)) \into \Nat0.
    let &x in |- *.
    let &y in |- *.
    leibniz?
      (Nat0.Law.incrementation.specification y),
      (Nat0.Law.addition.left.commutativity x 1%n0 y),
      (Nat0.Law.incrementation.specification (x \add y))
      in |- *.
    quod idem est.
Qed.

Module preservation. (* Tree.Avl.Law.joining.preservation *)

(* [b] stands between the two trees: every element of [l] is below it, and
 * every element of [r] above it.
 *)
(* Tree.Avl.Law.joining.preservation.order *)
Theorem order
  : \forall {A : \Universe} {R : A -> A -> \Prop},
      (\forall (x : A) (y : A) (z : A), R x y -> R y z -> R x z) ->
      \forall (b : A) (l : Avl A) (r : Avl A),
        Tree.Binary.Proposition.All (\fun (x : A) . R x b) (l \into Tree.Binary A) ->
        Tree.Binary.Proposition.All (\fun (x : A) . R b x) (r \into Tree.Binary A) ->
        Proposition.Ordered R l -> Proposition.Ordered R r -> Proposition.Ordered R (join l r).
Proof.
  intros A R transitive b l r below above lower upper.
  unfold join in |- *.
  match (get.minimum r) with | None | Some m end |- found.
  - ipso lower.
  - let r' := remove.minimum r in |- *.
    lemma inside : Tree.Binary.Proposition.BelongsTo m (r \into Tree.Binary A).
    {
      modus aequans
        (removing1.minimum.membership r m found m), ((refl m) \disj _)
        |- member.
      ipso member.
    }
    modus aequans
      (Tree.Binary.Law.quantification.all.specification (\fun (x : A) . R b x)
        (r \into Tree.Binary A)),
      above
      |- each.
    let proof bm
      : R b m
      := each m inside.
    lemma smaller : Tree.Binary.Proposition.All (\fun (x : A) . R x m) (l \into Tree.Binary A).
    {
      let proof facto
        := Tree.Binary.Law.quantification.all.monotonicity
            (\fun (x : A) (xb : R x b) . transitive x b m xb bm) below.
      ipso facto.
    }
    let proof larger := removing1.minimum.minimality transitive r m upper found.
    let proof kept := removing1.minimum.preservation.order transitive r upper.
    lemma on : Proposition.Ordered R (node l m r').
    {
      unfold Proposition.Ordered, node in |- *.
      simpl.
      ipso (smaller \conj (larger \conj (lower \conj kept))).
    }
    ipso (balancing.order transitive l m r' on).
Qed.

(* Tree.Avl.Law.joining.preservation.measurement *)
Theorem measurement
  : \forall {A : \Universe} (l : Avl A) (r : Avl A),
      Proposition.Measured l -> Proposition.Measured r -> Proposition.Measured (join l r).
Proof.
  intros A l r ml mr.
  unfold join in |- *.
  match (get.minimum r) with | None | Some m end |- found.
  - ipso ml.
  - let r' := remove.minimum r in |- *.
    let proof facto
      := balancing.measurement l m r'
          ml (removing1.minimum.preservation.measurement r mr).
    ipso facto.
Qed.

(* The two trees are within one level of each other, as the subtrees of a
 * balanced node are.
 *)
(* Tree.Avl.Law.joining.preservation.balance *)
Theorem balance
  : \forall {A : \Universe} (l : Avl A) (r : Avl A),
      Proposition.Measured l -> Proposition.Measured r -> Proposition.Balanced l -> Proposition.Balanced r ->
      height l = height r \Disjunction height l = (\increment (height r))
        \Disjunction height r = (\increment (height l)) ->
      Proposition.Balanced (join l r).
Proof.
  intros A l r ml mr bl br rel.
  unfold join in |- *.
  match (get.minimum r) with | None | Some m end |- found.
  - ipso bl.
  - let r' := remove.minimum r in |- *.
    let proof mr' := removing1.minimum.preservation.measurement r mr.
    let proof inv := removing1.minimum.preservation.invariance r mr br.
    match inv with | br' g end.
    lemma near
      : height l = height r'
        \Disjunction height l = (\increment (height r'))
        \Disjunction height r' = (\increment (height l))
        \Disjunction height l = (\increment (\increment (height r')))
        \Disjunction height r' = (\increment (\increment (height l))).
    {
      match rel with | q | rel' end.
      - match g with | k | k end.
        + ipso ((trans q, (symm k)) \disj _).
        + ipso (_ \disj ((trans q, (symm k)) \disj _)).
      - match rel' with | q | q end.
        + match g with | k | k end.
          * leibniz (symm k) in q.
            ipso (_ \disj (q \disj _)).
          * leibniz (symm k) in q.
            ipso (_ \disj (_ \disj (_ \disj (q \disj _)))).
        + match g with | k | k end.
          * ipso (_ \disj (_ \disj ((trans k, q) \disj _))).
          * ipso ((symm (incrementation_injectivity _ _ (trans k, q))) \disj _).
    }
    ipso (balancing.balance l m r' ml mr' bl br' near).
Qed.

End preservation. (* Tree.Avl.Law.joining.preservation *)

End joining. (* Tree.Avl.Law.joining *)

(* Laws of [Nat0] stated for [Nat0.Fast], and facts on heights, which the
 * laws of [link] share.
 *)
(* Tree.Avl.Law.incrementation_order_discreteness *)
#[local]
Lemma incrementation_order_discreteness
  : \forall (m : \Nat0.Fast) (n : \Nat0.Fast), m < (\increment n) -> m <= n.
Proof.
  intros m n h.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in h |- *.
  let n' := n \into \Nat0 in *.
  let m' := m \into \Nat0 in *.
  leibniz
    -> (Nat0.Law.incrementation.specification n'),
    -> (Nat0.Law.addition.commutativity 1%n0 n')
    in h.
  ipso (modus aequans (Nat0.Law.order.discreteness m' n'), h).
Qed.

(* Tree.Avl.Law.strict_decision *)
#[local]
Lemma strict_decision : \forall (m : \Nat0.Fast) (n : \Nat0.Fast),
  m < n \Disjunction (\neg (m < n)).
Proof.
  intros m n.
  match (m <=> n) with | Less | Equal | Greater end |- c.
  - ipso ((modus aequans (Ordered.Law.comparison.strict.specification m n), c) \disj _).
  - let proof e := modus aequans (Ordered.Law.comparison.equality.specification m n), c.
    lemma n' : \neg (m < n).
    {
      intro g.
      leibniz e in g.
      ex (Ordered.irreflexivity n g) quodlibet.
    }
    disj _, n'.
  - let proof g'
      := modus aequans (Ordered.Law.comparison.strict.transposition.specification m n), c.
    ipso (_ \disj (Order.Partial.Strict.Law.asymmetry n m g')).
Qed.

(* Tree.Avl.Law.zero_exclusion *)
#[local]
Lemma zero_exclusion : \forall (n : \Nat0.Fast), \neg ((\increment n) < 0).
Proof.
  intros n.
  intro g.
  let proof z := Ordered.transitivity 0 (\increment n) 0 (incrementation_order_positivity n) g.
  ex (Ordered.irreflexivity 0 z) quodlibet.
Qed.

(* What is not below [z] and not more than one above it is [z] or one above. *)
(* Tree.Avl.Law.closeness *)
#[local]
Lemma closeness
  : \forall (z : \Nat0.Fast) (w : \Nat0.Fast),
    z <= w -> \neg ((\increment z) < w) -> w = z \Disjunction w = (\increment z).
Proof.
  intros z w le n.
  match ((\increment z) <=> w) with | Less | Equal | Greater end |- c.
  - let proof g
      := modus aequans (Ordered.Law.comparison.strict.specification (\increment z) w), c.
    ex (n g) quodlibet.
  - let proof e
      := modus aequans (Ordered.Law.comparison.equality.specification (\increment z) w), c.
    ipso (_ \disj (symm e)).
  - let proof g
      := modus aequans
        (Ordered.Law.comparison.strict.transposition.specification (\increment z) w), c.
    let proof wz := incrementation_order_discreteness w z g.
    unfold (_ <= _) in wz, le.
    match wz with | e | s end.
    + disj e, _.
    + match le with | e' | s' end.
      * ipso ((symm e') \disj _).
      * ex (Order.Partial.Strict.Law.asymmetry w z s s') quodlibet.
Qed.

(* A tree more than one level above [z] whose root has the children [x] and
 * [y], equal or one apart, has a [y] no lower than [z].
 *)
(* Tree.Avl.Law.descent_bound *)
#[local]
Lemma descent_bound
  : \forall (x : \Nat0.Fast) (y : \Nat0.Fast) (z : \Nat0.Fast),
      x = y \Disjunction x = (\increment y) \Disjunction y = (\increment x)
        -> (\increment z) < (\increment (\max x y)) -> z <= y.
Proof.
  intros x y z rel g.
  let proof g' := incrementation_order_discreteness (\increment z) (\max x y) g.
  lemma zm : z < (\max) x y.
  {
    unfold (_ <= _) in g'.
    match g' with | e | s end.
    - leibniz (symm e) in |- *.
      ipso (incrementation_order_extensivity z).
    - let proof zz := incrementation_order_extensivity z.
      ipso (Ordered.transitivity z (\increment z) (\max x y) zz s).
  }
  unfold (_ <= _) in |- *.
  match rel with | e | rel' end.
  - leibniz
      -> e,
      -> (Ordered.Law.maximum.idempotence y)
      in zm.
    ipso (Closure.Reflexive.Step zm).
  - match rel' with | e | e end.
    + leibniz e in zm.
      let proof m1 := maximum_incrementation_left y.
      let proof m2 := maximum_incrementation_right y.
      leibniz m1 in zm.
      ipso (incrementation_order_discreteness z y zm).
    + leibniz e in zm.
      let proof m1 := maximum_incrementation_left x.
      let proof m2 := maximum_incrementation_right x.
      leibniz m2 in zm.
      leibniz (symm e) in zm.
      ipso (Closure.Reflexive.Step zm).
Qed.

(* Heights two apart are none of equal and one apart. *)
(* Tree.Avl.Law.gap_exclusion *)
#[local]
Lemma gap_exclusion
  : \forall (m : \Nat0.Fast) (n : \Nat0.Fast),
      m = (\increment (\increment n))
        -> m = n \Disjunction m = (\increment n) \Disjunction n = (\increment m) -> \Falsum.
Proof.
  intros m n e rel.
  match rel with | f | rel' end.
  - leibniz f in e.
    ex (order_strict_distinction n (\increment (\increment n)) (incrementation_order_twice n)
      e) quodlibet.
  - match rel' with | f | f end.
    + leibniz f in e.
      let proof e' := incrementation_injectivity n (\increment n) e.
      ex (order_strict_distinction n (\increment n) (incrementation_order_extensivity n)
        e') quodlibet.
    + leibniz f in e.
      let proof three
        := Ordered.transitivity m (\increment m) (\increment (\increment (\increment m)))
            (incrementation_order_extensivity m) (incrementation_order_twice (\increment m)).
      ex (order_strict_distinction m (\increment (\increment (\increment m))) three
        e) quodlibet.
Qed.

(* Tree.Avl.Law.node_height *)
#[local]
Lemma node_height
  : \forall {A : \Universe} (p : Avl A) (b : A) (q : Avl A),
      height (node p b q) = (\increment (\max (height p) (height q))).
Proof.
  intros A p b q.
  quod idem est.
Qed.

(* Tree.Avl.Law.balance_as_node *)
#[local]
Lemma balance_as_node
  : \forall {A : \Universe} (p : Avl A) (b : A) (q : Avl A),
      height p = height q \Disjunction height p = (\increment (height q))
        \Disjunction height q = (\increment (height p))
      -> Tree.Avl.balance p b q = node p b q.
Proof.
  intros A p b q rel.
  unfold Tree.Avl.balance in |- *.
  match ((height p) == (\increment (\increment (height q)))) with | | end |- t1.
  - let proof e1
      := modus aequans
          (Setoid.Decidable.reflection (height p) (\increment (\increment (height q)))), t1.
    ex (gap_exclusion (height p) (height q) e1 rel) quodlibet.
  - match ((height q) == (\increment (\increment (height p)))) with | | end |- t2;
      try? [quod idem est].
    let proof e2
      := modus aequans
          (Setoid.Decidable.reflection (height q) (\increment (\increment (height p)))), t2.
    lemma flipped
      : height q = height p \Disjunction height q = (\increment (height p))
        \Disjunction height p = (\increment (height q)).
    {
      match rel with | f | rel' end.
      - ipso ((symm f) \disj _).
      - match rel' with | f | f end.
        + ipso (_ \disj (_ \disj f)).
        + ipso (_ \disj (f \disj _)).
    }
    ex (gap_exclusion (height q) (height p) e2 flipped) quodlibet.
Qed.

(* Tree.Avl.Law.balance_as_rotation_left *)
#[local]
Lemma balance_as_rotation_left
  : \forall {A : \Universe} (p : Avl A) (b : A) (q : Avl A),
      height q = (\increment (\increment (height p))) -> Tree.Avl.balance p b q = rotate.left p b q.
Proof.
  intros A p b q e.
  unfold Tree.Avl.balance in |- *.
  match ((height p) == (\increment (\increment (height q)))) with | | end |- t1.
  - let proof e1
      := modus aequans
          (Setoid.Decidable.reflection (height p) (\increment (\increment (height q)))), t1.
    let proof pq := incrementation_order_twice (height q).
    leibniz (symm e1) in pq.
    let proof qp := incrementation_order_twice (height p).
    leibniz (symm e) in qp.
    ex (Order.Partial.Strict.Law.asymmetry (height q) (height p) pq qp) quodlibet.
  - match ((height q) == (\increment (\increment (height p)))) with | | end |- t2;
      try? [quod idem est].
    let proof n
      := modus aequans
          (Setoid.Decidable.Law.equality.refutation (height q)
            (\increment (\increment (height p)))), t2.
    ex (n e) quodlibet.
Qed.

(* Tree.Avl.Law.balance_as_rotation_right *)
#[local]
Lemma balance_as_rotation_right
  : \forall {A : \Universe} (p : Avl A) (b : A) (q : Avl A),
      height p = (\increment (\increment (height q)))
        -> Tree.Avl.balance p b q = rotate.right p b q.
Proof.
  intros A p b q e.
  unfold Tree.Avl.balance in |- *.
  match ((height p) == (\increment (\increment (height q)))) with | | end |- t1;
    try? [quod idem est].
  let proof n
    := modus aequans
        (Setoid.Decidable.Law.equality.refutation (height p)
          (\increment (\increment (height q)))), t1.
  ex (n e) quodlibet.
Qed.

(* [balance] over a [p] at most one away from [y] and a [q] at [y] or one
 * above: the result is balanced, and as high as a node over [p] and a tree
 * of height [y], or one higher.
 *)
(* Tree.Avl.Law.rebalance_right *)
#[local]
Lemma rebalance_right
  : \forall {A : \Universe} (p : Avl A) (b : A) (q : Avl A) (y : \Nat0.Fast),
      Proposition.Measured p -> Proposition.Measured q -> Proposition.Balanced p -> Proposition.Balanced q ->
      height p = y \Disjunction height p = (\increment y)
        \Disjunction y = (\increment (height p)) ->
      height q = y \Disjunction height q = (\increment y) ->
      Proposition.Balanced (Tree.Avl.balance p b q)
      \Conjunction (height (Tree.Avl.balance p b q) = (\increment (\max (height p) y))
                    \Disjunction height (Tree.Avl.balance p b q)
                      = (\increment (\increment (\max (height p) y)))).
Proof.
  intros A p b q y mp mq bp bq rp rq.
  let proof m1 := maximum_incrementation_left (height p).
  let proof m2 := maximum_incrementation_right (height p).
  match rp with | e | rp' end.
  - match rq with | f | f end.
    + let proof rel
        : height p = height q
        := trans e, (symm f).
      let proof bal := balancing.balance p b q mp mq bp bq (rel \disj _).
      lemma hb : height (Tree.Avl.balance p b q) = (\increment (\max (height p) y)).
      {
        leibniz
          -> (balance_as_node p b q (rel \disj _)),
          -> (node_height p b q),
          -> f
          in |- *.
        quod idem est.
      }
      ipso (bal \conj (hb \disj _)).
    + lemma rel : height q = (\increment (height p)).
      {
        leibniz?
          f,
          e
          in |- *.
        quod idem est.
      }
      let proof bal
        := balancing.balance p b q mp mq bp bq (_ \disj (_ \disj (rel \disj _))).
      lemma hb : height (Tree.Avl.balance p b q)
        = (\increment (\increment (\max (height p) y))).
      {
        leibniz
          -> (balance_as_node p b q (_ \disj (_ \disj rel))),
          -> (node_height p b q)
          in |- *.
        leibniz rel in |- *.
        leibniz (symm e) in |- *.
        leibniz
          -> m2,
          -> (Ordered.Law.maximum.idempotence (height p))
          in |- *.
        quod idem est.
      }
      ipso (bal \conj (_ \disj hb)).
  - match rp' with | e | e end.
    + match rq with | f | f end.
      * lemma rel : height p = (\increment (height q)).
        {
          leibniz
            -> e,
            -> f
            in |- *.
          quod idem est.
        }
        let proof bal := balancing.balance p b q mp mq bp bq (_ \disj (rel \disj _)).
        lemma hb : height (Tree.Avl.balance p b q) = (\increment (\max (height p) y)).
        {
          leibniz
            -> (balance_as_node p b q (_ \disj (rel \disj _))),
            -> (node_height p b q)
            in |- *.
          leibniz f in |- *.
          quod idem est.
        }
        ipso (bal \conj (hb \disj _)).
      * let proof rel
          : height p = height q
          := trans e, (symm f).
        let proof bal := balancing.balance p b q mp mq bp bq (rel \disj _).
        lemma hb : height (Tree.Avl.balance p b q) = (\increment (\max (height p) y)).
        {
          leibniz
            -> (balance_as_node p b q (rel \disj _)),
            -> (node_height p b q)
            in |- *.
          leibniz
            -> e,
            -> f,
            -> (Ordered.Law.maximum.idempotence (\increment y))
            in |- *.
          let proof n1 := maximum_incrementation_left y.
          let proof n2 := maximum_incrementation_right y.
          leibniz n1 in |- *.
          quod idem est.
        }
        ipso (bal \conj (hb \disj _)).
    + match rq with | f | f end.
      * let proof rel
          : height q = (\increment (height p))
          := trans f, e.
        let proof bal
          := balancing.balance p b q mp mq bp bq (_ \disj (_ \disj (rel \disj _))).
        lemma hb : height (Tree.Avl.balance p b q) = (\increment (\max (height p) y)).
        {
          leibniz
            -> (balance_as_node p b q (_ \disj (_ \disj rel))),
            -> (node_height p b q)
            in |- *.
          leibniz
            -> rel,
            -> e
            in |- *.
          quod idem est.
        }
        ipso (bal \conj (hb \disj _)).
      * let proof gap
          : height q = (\increment (\increment (height p)))
          := trans f, (congru (\increment), e).
        let proof bal
          := balancing.balance
              p b q mp mq bp bq (_ \disj (_ \disj (_ \disj (_ \disj gap)))).
        let proof growth := rotation.left.growth p b q mq bq gap.
        leibniz
          -> (balance_as_rotation_left p b q gap),
          -> e,
          -> m2
          in |- *.
        leibniz (balance_as_rotation_left p b q gap) in bal.
        leibniz gap in growth.
        conj bal, growth.
Qed.

(* The mirror of [rebalance_right], over a [q] at most one away from [y] and
 * a [p] at [y] or one above.
 *)
(* Tree.Avl.Law.rebalance_left *)
#[local]
Lemma rebalance_left
  : \forall {A : \Universe} (p : Avl A) (b : A) (q : Avl A) (y : \Nat0.Fast),
      Proposition.Measured p -> Proposition.Measured q -> Proposition.Balanced p -> Proposition.Balanced q ->
      y = height q \Disjunction y = (\increment (height q))
        \Disjunction height q = (\increment y) ->
      height p = y \Disjunction height p = (\increment y) ->
      Proposition.Balanced (Tree.Avl.balance p b q)
      \Conjunction (height (Tree.Avl.balance p b q) = (\increment (\max y (height q)))
                    \Disjunction height (Tree.Avl.balance p b q)
                      = (\increment (\increment (\max y (height q))))).
Proof.
  intros A p b q y mp mq bp bq rq rp.
  let proof m1 := maximum_incrementation_left (height q).
  let proof m2 := maximum_incrementation_right (height q).
  match rq with | e | rq' end.
  - match rp with | f | f end.
    + let proof rel
        : height p = height q
        := trans f, e.
      let proof bal := balancing.balance p b q mp mq bp bq (rel \disj _).
      lemma hb : height (Tree.Avl.balance p b q) = (\increment (\max y (height q))).
      {
        leibniz
          -> (balance_as_node p b q (rel \disj _)),
          -> (node_height p b q),
          -> f
          in |- *.
        quod idem est.
      }
      ipso (bal \conj (hb \disj _)).
    + lemma rel : height p = (\increment (height q)).
      {
        leibniz
          -> f,
          -> e
          in |- *.
        quod idem est.
      }
      let proof bal := balancing.balance p b q mp mq bp bq (_ \disj (rel \disj _)).
      lemma hb : height (Tree.Avl.balance p b q)
        = (\increment (\increment (\max y (height q)))).
      {
        leibniz
          -> (balance_as_node p b q (_ \disj (rel \disj _))),
          -> (node_height p b q)
          in |- *.
        leibniz
          -> rel,
          -> e,
          -> m1,
          -> (Ordered.Law.maximum.idempotence (height q))
          in |- *.
        quod idem est.
      }
      ipso (bal \conj (_ \disj hb)).
  - match rq' with | e | e end.
    + match rp with | f | f end.
      * let proof rel
          : height p = (\increment (height q))
          := trans f, e.
        let proof bal := balancing.balance p b q mp mq bp bq (_ \disj (rel \disj _)).
        lemma hb : height (Tree.Avl.balance p b q) = (\increment (\max y (height q))).
        {
          leibniz
            -> (balance_as_node p b q (_ \disj (rel \disj _))),
            -> (node_height p b q)
            in |- *.
          leibniz f in |- *.
          quod idem est.
        }
        ipso (bal \conj (hb \disj _)).
      * let proof gap
          : height p = (\increment (\increment (height q)))
          := trans f, (congru (\increment), e).
        let proof bal
          := balancing.balance
              p b q mp mq bp bq (_ \disj (_ \disj (_ \disj (gap \disj _)))).
        let proof growth := rotation.right.growth p b q mp bp gap.
        leibniz
          -> (balance_as_rotation_right p b q gap),
          -> e,
          -> m1
          in |- *.
        leibniz (balance_as_rotation_right p b q gap) in bal.
        leibniz gap in growth.
        conj bal, growth.
    + match rp with | f | f end.
      * lemma rel : height q = (\increment (height p)).
        {
          leibniz
            -> e,
            -> f
            in |- *.
          quod idem est.
        }
        let proof bal
          := balancing.balance p b q mp mq bp bq (_ \disj (_ \disj (rel \disj _))).
        lemma hb : height (Tree.Avl.balance p b q) = (\increment (\max y (height q))).
        {
          leibniz
            -> (balance_as_node p b q (_ \disj (_ \disj rel))),
            -> (node_height p b q)
            in |- *.
          leibniz f in |- *.
          quod idem est.
        }
        ipso (bal \conj (hb \disj _)).
      * let proof rel
          : height p = height q
          := trans f, (symm e).
        let proof bal := balancing.balance p b q mp mq bp bq (rel \disj _).
        lemma hb : height (Tree.Avl.balance p b q) = (\increment (\max y (height q))).
        {
          leibniz
            -> (balance_as_node p b q (rel \disj _)),
            -> (node_height p b q)
            in |- *.
          leibniz
            -> f,
            -> e,
            -> (Ordered.Law.maximum.idempotence (\increment y))
            in |- *.
          let proof n1 := maximum_incrementation_left y.
          let proof n2 := maximum_incrementation_right y.
          leibniz n2 in |- *.
          quod idem est.
        }
        ipso (bal \conj (hb \disj _)).
Qed.

(* One step of [link.right] down a node, and its end. *)
(* Tree.Avl.Law.link_right_descent *)
#[local]
Lemma link_right_descent
  : \forall {A : \Universe} (ll : Avl A) (b : A) (lr : Avl A) (h : \Nat0.Fast) (a : A) (r : Avl A),
      (\increment (height r)) < h
      -> link.right (Tree.Avl.Node ll b lr h) a r = Tree.Avl.balance ll b (link.right lr a r).
Proof.
  intros A ll b lr h a r g.
  let proof c
    := modus aequans (Ordered.Law.comparison.strict.specification (\increment (height r)) h), g.
  simpl.
  leibniz c in |- *.
  quod idem est.
Qed.

(* Tree.Avl.Law.link_right_stop *)
#[local]
Lemma link_right_stop
  : \forall {A : \Universe} (l : Avl A) (a : A) (r : Avl A),
      \neg ((\increment (height r)) < height l) -> link.right l a r = node l a r.
Proof.
  intros A l a r n.
  match l with | Leaf | Node ll b lr h end.
  - simpl.
    match ((\increment (height r)) <=> 0) with | Less | Equal | Greater end; quod idem est.
  - simpl.
    match ((\increment (height r)) <=> h) with | Less | Equal | Greater end |- c;
      try? [quod idem est].
    let proof g
      := modus aequans
        (Ordered.Law.comparison.strict.specification (\increment (height r)) h), c.
    ex (n g) quodlibet.
Qed.

(* Tree.Avl.Law.link_left_descent *)
#[local]
Lemma link_left_descent
  : \forall {A : \Universe} (l : Avl A) (a : A) (rl : Avl A) (b : A) (rr : Avl A) (h : \Nat0.Fast),
      (\increment (height l)) < h
      -> link.left l a (Tree.Avl.Node rl b rr h) = Tree.Avl.balance (link.left l a rl) b rr.
Proof.
  intros A l a rl b rr h g.
  let proof c
    := modus aequans (Ordered.Law.comparison.strict.specification (\increment (height l)) h), g.
  simpl.
  leibniz c in |- *.
  quod idem est.
Qed.

(* Tree.Avl.Law.link_left_stop *)
#[local]
Lemma link_left_stop
  : \forall {A : \Universe} (l : Avl A) (a : A) (r : Avl A),
      \neg ((\increment (height l)) < height r) -> link.left l a r = node l a r.
Proof.
  intros A l a r n.
  match r with | Leaf | Node rl b rr h end.
  - simpl.
    match ((\increment (height l)) <=> 0) with | Less | Equal | Greater end; quod idem est.
  - simpl.
    match ((\increment (height l)) <=> h) with | Less | Equal | Greater end |- c;
      try? [quod idem est].
    let proof g
      := modus aequans
        (Ordered.Law.comparison.strict.specification (\increment (height l)) h), c.
    ex (n g) quodlibet.
Qed.

(* A node where [link.right] stops: no rotation, one level above [l]. *)
(* Tree.Avl.Law.link_base_right *)
#[local]
Lemma link_base_right
  : \forall {A : \Universe} (l : Avl A) (a : A) (r : Avl A),
      Proposition.Balanced l -> Proposition.Balanced r -> height r <= height l
        -> \neg ((\increment (height r)) < height l) ->
      Proposition.Balanced (node l a r)
      \Conjunction (height (node l a r) = height l
                    \Disjunction height (node l a r) = (\increment (height l))).
Proof.
  intros A l a r bl br le n.
  let proof rel := closeness (height r) (height l) le n.
  lemma rel3 : height l = height r \Disjunction height l = (\increment (height r))
    \Disjunction height r = (\increment (height l)).
  {
    match rel with | e | e end.
    - disj e, _.
    - ipso (_ \disj (e \disj _)).
  }
  lemma hn : height (node l a r) = (\increment (height l)).
  {
    let proof m := modus aequans (Ordered.Law.maximum.specification (height l) (height r)), le.
    leibniz
      -> (node_height l a r),
      -> m
      in |- *.
    quod idem est.
  }
  ipso ((rel3 \conj (bl \conj br)) \conj (_ \disj hn)).
Qed.

(* Tree.Avl.Law.link_base_left *)
#[local]
Lemma link_base_left
  : \forall {A : \Universe} (l : Avl A) (a : A) (r : Avl A),
      Proposition.Balanced l -> Proposition.Balanced r -> height l <= height r
        -> \neg ((\increment (height l)) < height r) ->
      Proposition.Balanced (node l a r)
      \Conjunction (height (node l a r) = height r
                    \Disjunction height (node l a r) = (\increment (height r))).
Proof.
  intros A l a r bl br le n.
  let proof rel := closeness (height l) (height r) le n.
  lemma rel3 : height l = height r \Disjunction height l = (\increment (height r))
    \Disjunction height r = (\increment (height l)).
  {
    match rel with | e | e end.
    - ipso ((symm e) \disj _).
    - ipso (_ \disj (_ \disj e)).
  }
  lemma hn : height (node l a r) = (\increment (height r)).
  {
    let proof m := modus aequans (Ordered.Law.maximum.specification (height r) (height l)), le.
    leibniz
      -> (node_height l a r),
      -> (Ordered.Law.maximum.commutativity (height l) (height r)),
      -> m
      in |- *.
    quod idem est.
  }
  ipso ((rel3 \conj (bl \conj br)) \conj (_ \disj hn)).
Qed.

(* Three ways of grouping one disjunction, which the membership laws of
 * [link] share.
 *)
(* Tree.Avl.Law.regrouping *)
#[local]
Lemma regrouping
  : \forall (P : \Prop) (Q : \Prop) (R : \Prop) (S : \Prop) (T : \Prop),
      P \Disjunction Q \Disjunction (R \Disjunction S \Disjunction T)
        \Biconditional (P \Disjunction Q \Disjunction R) \Disjunction S \Disjunction T.
Proof.
  intros P Q R S T.
  divide et impera.
  - intro d.
    match d with | p | d' end.
    + ipso ((p \disj _) \disj _).
    + match d' with | q | d'' end.
      * ipso ((_ \disj (q \disj _)) \disj _).
      * match d'' with | r | rest end.
        -- ipso ((_ \disj (_ \disj r)) \disj _).
        -- disj _, rest.
  - intro d.
    match d with | d' | rest end.
    + match d' with | p | d'' end.
      * disj p, _.
      * match d'' with | q | r end.
        -- ipso (_ \disj (q \disj _)).
        -- ipso (_ \disj (_ \disj (r \disj _))).
    + ipso (_ \disj (_ \disj (_ \disj rest))).
Qed.

(* Tree.Avl.Law.disjunction_last_congruence *)
#[local]
Lemma disjunction_last_congruence
  : \forall (P : \Prop) (Q : \Prop) (R : \Prop) (R' : \Prop),
      (R \Biconditional R')
        -> (P \Disjunction Q \Disjunction R \Biconditional P \Disjunction Q \Disjunction R').
Proof.
  intros P Q R R' e.
  divide et impera.
  - intro d.
    match d with | p | d' end.
    + disj p, _.
    + match d' with | q | r end.
      * ipso (_ \disj (q \disj _)).
      * ipso (_ \disj (_ \disj (modus aequans e, r))).
  - intro d.
    match d with | p | d' end.
    + disj p, _.
    + match d' with | q | r end.
      * ipso (_ \disj (q \disj _)).
      * ipso (_ \disj (_ \disj (modus aequans e, r))).
Qed.

(* Tree.Avl.Law.disjunction_first_congruence *)
#[local]
Lemma disjunction_first_congruence
  : \forall (P : \Prop) (P' : \Prop) (Q : \Prop) (R : \Prop),
      (P \Biconditional P')
        -> (P \Disjunction Q \Disjunction R \Biconditional P' \Disjunction Q \Disjunction R).
Proof.
  intros P P' Q R e.
  divide et impera.
  - intro d.
    match d with | p | d' end.
    + ipso ((modus aequans e, p) \disj _).
    + disj _, d'.
  - intro d.
    match d with | p | d' end.
    + ipso ((modus aequans e, p) \disj _).
    + disj _, d'.
Qed.

Module linking. (* Tree.Avl.Law.linking *)

Module right. (* Tree.Avl.Law.linking.right *)

(* Tree.Avl.Law.linking.right.membership *)
Theorem membership
  : \forall {A : \Universe} (l : Avl A) (a : A) (r : Avl A) (c : A),
      Tree.Binary.Proposition.BelongsTo c ((link.right l a r) \into Tree.Binary A)
      \Biconditional Tree.Binary.Proposition.BelongsTo c ((node l a r) \into Tree.Binary A).
Proof.
  intros A l a r c.
  match l with | Leaf | Node (ll by IHll) b (lr by IHlr) h end by Tree.Avl.induction.
  - match (strict_decision (\increment (height r)) 0) with | g | n end.
    + ex (zero_exclusion (height r) g) quodlibet.
    + leibniz (link_right_stop Tree.Avl.Leaf a r n) in |- *.
      ipso (Biconditional.Law.reflexivity _).
  - match (strict_decision (\increment (height r)) h) with | g | n end.
    + leibniz (link_right_descent ll b lr h a r g) in |- *.
      let proof outer := balancing.membership ll b (link.right lr a r) c.
      let proof middle
        := disjunction_last_congruence
            (Tree.Binary.Proposition.BelongsTo c (ll \into Tree.Binary A)) (c = b) _ _ IHlr.
      let proof regrouped
        := regrouping
            (Tree.Binary.Proposition.BelongsTo c (ll \into Tree.Binary A)) (c = b)
            (Tree.Binary.Proposition.BelongsTo c (lr \into Tree.Binary A)) (c = a)
            (Tree.Binary.Proposition.BelongsTo c (r \into Tree.Binary A)).
      let proof facto
        := Biconditional.Law.transitivity outer
          (Biconditional.Law.transitivity middle regrouped).
      ipso facto.
    + leibniz (link_right_stop (Tree.Avl.Node ll b lr h) a r n) in |- *.
      ipso (Biconditional.Law.reflexivity _).
Qed.

(* Tree.Avl.Law.linking.right.measurement *)
Theorem measurement
  : \forall {A : \Universe} (l : Avl A) (a : A) (r : Avl A),
      Proposition.Measured l -> Proposition.Measured r -> Proposition.Measured (link.right l a r).
Proof.
  intros A l a r.
  match l with | Leaf | Node (ll by IHll) b (lr by IHlr) h end by Tree.Avl.induction.
  - intros ml mr.
    match (strict_decision (\increment (height r)) 0) with | g | n end.
    + ex (zero_exclusion (height r) g) quodlibet.
    + leibniz (link_right_stop Tree.Avl.Leaf a r n) in |- *.
      ipso (construction.measurement Tree.Avl.Leaf a r ml mr).
  - intros ml mr.
    match (strict_decision (\increment (height r)) h) with | g | n end.
    + leibniz (link_right_descent ll b lr h a r g) in |- *.
      simpl ml.
      match ml with | mh rest end.
      match rest with | mll mlr end.
      let proof facto := balancing.measurement ll b (link.right lr a r) mll (IHlr mlr mr).
      ipso facto.
    + leibniz (link_right_stop (Tree.Avl.Node ll b lr h) a r n) in |- *.
      let proof facto := construction.measurement (Tree.Avl.Node ll b lr h) a r ml mr.
      ipso facto.
Qed.

(* [link.right] on an [l] no lower than [r] gives a balanced tree as high as
 * [l] or one higher.
 *)
(* Tree.Avl.Law.linking.right.invariance *)
Lemma invariance
  : \forall {A : \Universe} (l : Avl A) (a : A) (r : Avl A),
      Proposition.Measured l -> Proposition.Measured r -> Proposition.Balanced l -> Proposition.Balanced r -> height r <= height l ->
      Proposition.Balanced (link.right l a r)
      \Conjunction (height (link.right l a r) = height l
                    \Disjunction height (link.right l a r) = (\increment (height l))).
Proof.
  intros A l a r.
  match l with | Leaf | Node (ll by IHll) b (lr by IHlr) h end by Tree.Avl.induction.
  - intros ml mr bl br le.
    match (strict_decision (\increment (height r)) 0) with | g | n end.
    + ex (zero_exclusion (height r) g) quodlibet.
    + leibniz (link_right_stop Tree.Avl.Leaf a r n) in |- *.
      ipso (link_base_right Tree.Avl.Leaf a r bl br le n).
  - intros ml mr bl br le.
    match (strict_decision (\increment (height r)) h) with | g | n end.
    + leibniz (link_right_descent ll b lr h a r g) in |- *.
      simpl ml, bl.
      match ml with | mh rest end.
      match rest with | mll mlr end.
      match bl with | rel rest' end.
      match rest' with | bll blr end.
      leibniz mh in g |- *.
      let proof zy := descent_bound (height ll) (height lr) (height r) rel g.
      let proof inner := IHlr mlr mr blr br zy.
      match inner with | bt ht end.
      let proof mt := linking.right.measurement lr a r mlr mr.
      let proof facto
        := rebalance_right ll b (link.right lr a r) (height lr) mll mt bll bt rel ht.
      ipso facto.
    + leibniz (link_right_stop (Tree.Avl.Node ll b lr h) a r n) in |- *.
      ipso (link_base_right (Tree.Avl.Node ll b lr h) a r bl br le n).
Qed.

(* Tree.Avl.Law.linking.right.order *)
Theorem order
  : \forall {A : \Universe} {R : A -> A -> \Prop},
      (\forall (x : A) (y : A) (z : A), R x y -> R y z -> R x z) ->
      \forall (l : Avl A) (a : A) (r : Avl A),
        Proposition.Ordered R (node l a r) -> Proposition.Ordered R (link.right l a r).
Proof.
  intros A R transitive l a r.
  match l with | Leaf | Node (ll by IHll) b (lr by IHlr) h end by Tree.Avl.induction.
  - intro o.
    match (strict_decision (\increment (height r)) 0) with | g | n end.
    + ex (zero_exclusion (height r) g) quodlibet.
    + leibniz (link_right_stop Tree.Avl.Leaf a r n) in |- *.
      ipso o.
  - intro o.
    match (strict_decision (\increment (height r)) h) with | g | n end.
    + leibniz (link_right_descent ll b lr h a r g) in |- *.
      unfold Tree.Avl.Proposition.Ordered in o.
      simpl o.
      match o with | below rest end.
      match below with | below_ll rest1 end.
      match rest1 with | ba below_lr end.
      match rest with | above rest2 end.
      match rest2 with | ol orr end.
      match ol with | ll_b rest3 end.
      match rest3 with | b_lr rest4 end.
      match rest4 with | oll olr end.
      lemma inner : Proposition.Ordered R (node lr a r).
      {
        ipso (below_lr \conj (above \conj (olr \conj orr))).
      }
      let proof ot := IHlr inner.
      modus aequans (Tree.Binary.Law.quantification.all.specification _ _), b_lr |- b_lr'.
      modus aequans (Tree.Binary.Law.quantification.all.specification _ _), above |- above'.
      lemma after
        : \forall (c : A),
            Tree.Binary.Proposition.BelongsTo c ((link.right lr a r) \into Tree.Binary A) -> R b c.
      {
        intros c m.
        modus aequans (linking.right.membership lr a r c), m |- m'.
        leibniz (Tree.Avl.Law.conversion.membership.construction c lr a r) in m'.
        match m' with | mlr | m'' end.
        - ipso (b_lr' c mlr).
        - match m'' with | e | mr end.
          + leibniz e in |- *.
            ipso ba.
          + ipso (transitive b a c ba (above' c mr)).
      }
      let proof after'
        := modus aequans (Tree.Binary.Law.quantification.all.specification _ _), after.
      let proof facto
        := balancing.order
            transitive ll b (link.right lr a r)
            (ll_b \conj (after' \conj (oll \conj ot))).
      ipso facto.
    + leibniz (link_right_stop (Tree.Avl.Node ll b lr h) a r n) in |- *.
      ipso o.
Qed.

End right. (* Tree.Avl.Law.linking.right *)

Module left. (* Tree.Avl.Law.linking.left *)

(* Tree.Avl.Law.linking.left.membership *)
Theorem membership
  : \forall {A : \Universe} (l : Avl A) (a : A) (r : Avl A) (c : A),
      Tree.Binary.Proposition.BelongsTo c ((link.left l a r) \into Tree.Binary A)
      \Biconditional Tree.Binary.Proposition.BelongsTo c ((node l a r) \into Tree.Binary A).
Proof.
  intros A l a r c.
  match r with | Leaf | Node (rl by IHrl) b (rr by IHrr) h end by Tree.Avl.induction.
  - match (strict_decision (\increment (height l)) 0) with | g | n end.
    + ex (zero_exclusion (height l) g) quodlibet.
    + leibniz (link_left_stop l a Tree.Avl.Leaf n) in |- *.
      ipso (Biconditional.Law.reflexivity _).
  - match (strict_decision (\increment (height l)) h) with | g | n end.
    + leibniz (link_left_descent l a rl b rr h g) in |- *.
      let proof outer := balancing.membership (link.left l a rl) b rr c.
      let proof middle
        := disjunction_first_congruence
            _ _ (c = b) (Tree.Binary.Proposition.BelongsTo c (rr \into Tree.Binary A)) IHrl.
      let proof regrouped
        := Biconditional.Law.symmetry
            (regrouping
              (Tree.Binary.Proposition.BelongsTo c (l \into Tree.Binary A)) (c = a)
              (Tree.Binary.Proposition.BelongsTo c (rl \into Tree.Binary A)) (c = b)
              (Tree.Binary.Proposition.BelongsTo c (rr \into Tree.Binary A))).
      let proof facto
        := Biconditional.Law.transitivity outer
          (Biconditional.Law.transitivity middle regrouped).
      ipso facto.
    + leibniz (link_left_stop l a (Tree.Avl.Node rl b rr h) n) in |- *.
      ipso (Biconditional.Law.reflexivity _).
Qed.

(* Tree.Avl.Law.linking.left.measurement *)
Theorem measurement
  : \forall {A : \Universe} (l : Avl A) (a : A) (r : Avl A),
      Proposition.Measured l -> Proposition.Measured r -> Proposition.Measured (link.left l a r).
Proof.
  intros A l a r.
  match r with | Leaf | Node (rl by IHrl) b (rr by IHrr) h end by Tree.Avl.induction.
  - intros ml mr.
    match (strict_decision (\increment (height l)) 0) with | g | n end.
    + ex (zero_exclusion (height l) g) quodlibet.
    + leibniz (link_left_stop l a Tree.Avl.Leaf n) in |- *.
      ipso (construction.measurement l a Tree.Avl.Leaf ml mr).
  - intros ml mr.
    match (strict_decision (\increment (height l)) h) with | g | n end.
    + leibniz (link_left_descent l a rl b rr h g) in |- *.
      simpl mr.
      match mr with | mh rest end.
      match rest with | mrl mrr end.
      let proof facto := balancing.measurement (link.left l a rl) b rr (IHrl ml mrl) mrr.
      ipso facto.
    + leibniz (link_left_stop l a (Tree.Avl.Node rl b rr h) n) in |- *.
      let proof facto := construction.measurement l a (Tree.Avl.Node rl b rr h) ml mr.
      ipso facto.
Qed.

(* The mirror of [linking.right.invariance], on an [r] no lower than [l]. *)
(* Tree.Avl.Law.linking.left.invariance *)
Lemma invariance
  : \forall {A : \Universe} (l : Avl A) (a : A) (r : Avl A),
      Proposition.Measured l -> Proposition.Measured r -> Proposition.Balanced l -> Proposition.Balanced r -> height l <= height r ->
      Proposition.Balanced (link.left l a r)
      \Conjunction (height (link.left l a r) = height r
                    \Disjunction height (link.left l a r) = (\increment (height r))).
Proof.
  intros A l a r.
  match r with | Leaf | Node (rl by IHrl) b (rr by IHrr) h end by Tree.Avl.induction.
  - intros ml mr bl br le.
    match (strict_decision (\increment (height l)) 0) with | g | n end.
    + ex (zero_exclusion (height l) g) quodlibet.
    + leibniz (link_left_stop l a Tree.Avl.Leaf n) in |- *.
      ipso (link_base_left l a Tree.Avl.Leaf bl br le n).
  - intros ml mr bl br le.
    match (strict_decision (\increment (height l)) h) with | g | n end.
    + leibniz (link_left_descent l a rl b rr h g) in |- *.
      simpl mr, br.
      match mr with | mh rest end.
      match rest with | mrl mrr end.
      match br with | rel rest' end.
      match rest' with | brl brr end.
      leibniz
        -> mh,
        -> (Ordered.Law.maximum.commutativity (height rl) (height rr))
        in g.
      lemma flipped
        : height rr = height rl \Disjunction height rr = (\increment (height rl))
          \Disjunction height rl = (\increment (height rr)).
      {
        match rel with | e | rel' end.
        - ipso ((symm e) \disj _).
        - match rel' with | e | e end.
          + ipso (_ \disj (_ \disj e)).
          + ipso (_ \disj (e \disj _)).
      }
      let proof zy := descent_bound (height rr) (height rl) (height l) flipped g.
      let proof inner := IHrl ml mrl bl brl zy.
      match inner with | bt ht end.
      let proof mt := linking.left.measurement l a rl ml mrl.
      leibniz mh in |- *.
      let proof facto
        := rebalance_left (link.left l a rl) b rr (height rl) mt mrr bt brr rel ht.
      ipso facto.
    + leibniz (link_left_stop l a (Tree.Avl.Node rl b rr h) n) in |- *.
      ipso (link_base_left l a (Tree.Avl.Node rl b rr h) bl br le n).
Qed.

(* Tree.Avl.Law.linking.left.order *)
Theorem order
  : \forall {A : \Universe} {R : A -> A -> \Prop},
      (\forall (x : A) (y : A) (z : A), R x y -> R y z -> R x z) ->
      \forall (l : Avl A) (a : A) (r : Avl A),
        Proposition.Ordered R (node l a r) -> Proposition.Ordered R (link.left l a r).
Proof.
  intros A R transitive l a r.
  match r with | Leaf | Node (rl by IHrl) b (rr by IHrr) h end by Tree.Avl.induction.
  - intro o.
    match (strict_decision (\increment (height l)) 0) with | g | n end.
    + ex (zero_exclusion (height l) g) quodlibet.
    + leibniz (link_left_stop l a Tree.Avl.Leaf n) in |- *.
      ipso o.
  - intro o.
    match (strict_decision (\increment (height l)) h) with | g | n end.
    + leibniz (link_left_descent l a rl b rr h g) in |- *.
      unfold Tree.Avl.Proposition.Ordered in o.
      simpl o.
      match o with | below rest end.
      match rest with | above rest1 end.
      match above with | above_rl rest2 end.
      match rest2 with | ab above_rr end.
      match rest1 with | ol orr end.
      match orr with | rl_b rest3 end.
      match rest3 with | b_rr rest4 end.
      match rest4 with | orl orr' end.
      lemma inner : Proposition.Ordered R (node l a rl).
      {
        ipso (below \conj (above_rl \conj (ol \conj orl))).
      }
      let proof ot := IHrl inner.
      modus aequans (Tree.Binary.Law.quantification.all.specification _ _), rl_b |- rl_b'.
      modus aequans (Tree.Binary.Law.quantification.all.specification _ _), below |- below'.
      lemma before
        : \forall (c : A),
            Tree.Binary.Proposition.BelongsTo c ((link.left l a rl) \into Tree.Binary A) -> R c b.
      {
        intros c m.
        modus aequans (linking.left.membership l a rl c), m |- m'.
        leibniz (Tree.Avl.Law.conversion.membership.construction c l a rl) in m'.
        match m' with | ml | m'' end.
        - ipso (transitive c a b (below' c ml) ab).
        - match m'' with | e | mrl end.
          + leibniz e in |- *.
            ipso ab.
          + ipso (rl_b' c mrl).
      }
      let proof before'
        := modus aequans (Tree.Binary.Law.quantification.all.specification _ _), before.
      let proof facto
        := balancing.order
            transitive (link.left l a rl) b rr
            (before' \conj (b_rr \conj (ot \conj orr'))).
      ipso facto.
    + leibniz (link_left_stop l a (Tree.Avl.Node rl b rr h) n) in |- *.
      ipso o.
Qed.

End left. (* Tree.Avl.Law.linking.left *)

(* [link] is [link.left] or [link.right] by the heights, each of whose
 * results is balanced and as high as the higher input or one higher.
 *)
(* Tree.Avl.Law.linking.link_invariance *)
#[local]
Lemma link_invariance
  : \forall {A : \Universe} (l : Avl A) (a : A) (r : Avl A),
      Proposition.Measured l -> Proposition.Measured r -> Proposition.Balanced l -> Proposition.Balanced r ->
      Proposition.Balanced (link l a r)
      \Conjunction (height (link l a r) = \max (height l) (height r)
                    \Disjunction height (link l a r) = (\increment (\max (height l) (height r)))).
Proof.
  intros A l a r ml mr bl br.
  unfold link in |- *.
  match ((height l) <=> (height r)) with | Less | Equal | Greater end |- c.
  - let proof g
      := modus aequans (Ordered.Law.comparison.strict.specification (height l) (height r)), c.
    lemma le : height l <= height r.
    {
      unfold (_ <= _) in |- *.
      ipso (Closure.Reflexive.Step g).
    }
    let proof m := modus aequans (Ordered.Law.maximum.specification (height r) (height l)), le.
    leibniz
      -> (Ordered.Law.maximum.commutativity (height l) (height r)),
      -> m
      in |- *.
    ipso (linking.left.invariance l a r ml mr bl br le).
  - let proof e
      := modus aequans (Ordered.Law.comparison.equality.specification (height l) (height r)), c.
    lemma le : height r <= height l.
    {
      unfold (_ <= _) in |- *.
      ipso (Closure.Reflexive.Same (symm e)).
    }
    let proof m := modus aequans (Ordered.Law.maximum.specification (height l) (height r)), le.
    leibniz m in |- *.
    ipso (linking.right.invariance l a r ml mr bl br le).
  - let proof g
      := modus aequans
          (Ordered.Law.comparison.strict.transposition.specification (height l) (height r)), c.
    lemma le : height r <= height l.
    {
      unfold (_ <= _) in |- *.
      ipso (Closure.Reflexive.Step g).
    }
    let proof m := modus aequans (Ordered.Law.maximum.specification (height l) (height r)), le.
    leibniz m in |- *.
    ipso (linking.right.invariance l a r ml mr bl br le).
Qed.

(* Tree.Avl.Law.linking.membership *)
Theorem membership
  : \forall {A : \Universe} (l : Avl A) (a : A) (r : Avl A) (c : A),
      Tree.Binary.Proposition.BelongsTo c ((link l a r) \into Tree.Binary A)
      \Biconditional Tree.Binary.Proposition.BelongsTo c ((node l a r) \into Tree.Binary A).
Proof.
  intros A l a r c.
  unfold link in |- *.
  match ((height l) <=> (height r)) with | Less | Equal | Greater end.
  - ipso (linking.left.membership l a r c).
  - ipso (linking.right.membership l a r c).
  - ipso (linking.right.membership l a r c).
Qed.

Module preservation. (* Tree.Avl.Law.linking.preservation *)

(* Tree.Avl.Law.linking.preservation.order *)
Theorem order
  : \forall {A : \Universe} {R : A -> A -> \Prop},
      (\forall (x : A) (y : A) (z : A), R x y -> R y z -> R x z) ->
      \forall (l : Avl A) (a : A) (r : Avl A),
        Proposition.Ordered R (node l a r) -> Proposition.Ordered R (link l a r).
Proof.
  intros A R transitive l a r o.
  unfold link in |- *.
  match ((height l) <=> (height r)) with | Less | Equal | Greater end.
  - ipso (linking.left.order transitive l a r o).
  - ipso (linking.right.order transitive l a r o).
  - ipso (linking.right.order transitive l a r o).
Qed.

(* Tree.Avl.Law.linking.preservation.measurement *)
Theorem measurement
  : \forall {A : \Universe} (l : Avl A) (a : A) (r : Avl A),
      Proposition.Measured l -> Proposition.Measured r -> Proposition.Measured (link l a r).
Proof.
  intros A l a r ml mr.
  unfold link in |- *.
  match ((height l) <=> (height r)) with | Less | Equal | Greater end.
  - ipso (linking.left.measurement l a r ml mr).
  - ipso (linking.right.measurement l a r ml mr).
  - ipso (linking.right.measurement l a r ml mr).
Qed.

(* Tree.Avl.Law.linking.preservation.balance *)
Theorem balance
  : \forall {A : \Universe} (l : Avl A) (a : A) (r : Avl A),
      Proposition.Measured l -> Proposition.Measured r -> Proposition.Balanced l -> Proposition.Balanced r -> Proposition.Balanced (link l a r).
Proof.
  intros A l a r ml mr bl br.
  match (linking.link_invariance l a r ml mr bl br) with | bal h end.
  ipso bal.
Qed.

End preservation. (* Tree.Avl.Law.linking.preservation *)

(* As high as the higher of [l] and [r], or one higher. *)
(* Tree.Avl.Law.linking.height *)
Theorem height
  : \forall {A : \Universe} (l : Avl A) (a : A) (r : Avl A),
      Proposition.Measured l -> Proposition.Measured r -> Proposition.Balanced l -> Proposition.Balanced r ->
      height (link l a r) = \max (height l) (height r)
      \Disjunction height (link l a r) = (\increment (\max (height l) (height r))).
Proof.
  intros A l a r ml mr bl br.
  match (linking.link_invariance l a r ml mr bl br) with | bal h end.
  ipso h.
Qed.

End linking. (* Tree.Avl.Law.linking *)

Module removing2. (* Tree.Avl.Law.removing *)

(* Tree.Avl.Law.removing.membership *)
Theorem membership
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (a : A) (b : A) (t : Avl A),
        Proposition.Ordered R t ->
        (Tree.Binary.Proposition.BelongsTo b ((remove a t) \into Tree.Binary A)
          \Biconditional Tree.Binary.Proposition.BelongsTo b (t \into Tree.Binary A) \Conjunction (\neg (b = a))).
Proof.
  intros A E R O a b t.
  match t with | Leaf | Node (l by IHl) c (r by IHr) n end by Tree.Avl.induction.
  - intro o.
    simpl.
    divide et impera.
    + quod est absurdum.
    + intro h.
      match h with | f differs end.
      ex f quodlibet.
  - intro o.
    unfold Proposition.Ordered in o.
    leibniz (Tree.Avl.Law.conversion.into.tree.case.recurrence l c r n) in o.
    simpl o.
    match o with | below o1 end.
    match o1 with | above o2 end.
    match o2 with | lower upper end.
    modus ponens IHl, lower |- left.
    modus ponens IHr, upper |- right.
    modus aequans
      (Tree.Binary.Law.quantification.all.specification (\fun (x : A) . R x c)
        (l \into Tree.Binary A)),
      below
      |- under.
    modus aequans
      (Tree.Binary.Law.quantification.all.specification (\fun (x : A) . R c x)
        (r \into Tree.Binary A)),
      above
      |- over.
    simpl.
    match (a <=> c) with | Less | Equal | Greater end |- k.
    (* [a] is below [c]: it is removed from the left subtree. *)
    + modus aequans (Ordered.Law.comparison.strict.specification a c), k |- ac.
      let proof bm := balancing.membership (remove a l) c r b.
      unfold node in bm.
      lemma shift
        : (Tree.Binary.Proposition.BelongsTo b ((remove a l) \into Tree.Binary A)
            \Disjunction b = c
            \Disjunction Tree.Binary.Proposition.BelongsTo b (r \into Tree.Binary A))
          \Biconditional (Tree.Binary.Proposition.BelongsTo b (l \into Tree.Binary A)
                \Disjunction b = c
                \Disjunction Tree.Binary.Proposition.BelongsTo b (r \into Tree.Binary A))
              \Conjunction (\neg (b = a)).
      {
        divide et impera.
        - intro h.
          match h with | m | h' end.
          + modus aequans left, m |- both.
            match both with | inside differs end.
            ipso ((inside \disj _) \conj differs).
          + match h' with | e | m end.
            * lemma differs : \neg (b = a).
              {
                intro ba.
                leibniz (symm ba) in ac.
                leibniz e in ac.
                ex (Ordered.irreflexivity c ac) quodlibet.
              }
              ipso ((_ \disj (e \disj _)) \conj differs).
            * lemma differs : \neg (b = a).
              {
                intro ba.
                let proof cb
                  : R c b
                  := over b m.
                leibniz ba in cb.
                ex (Order.Partial.Strict.Law.asymmetry a c ac cb) quodlibet.
              }
              ipso ((_ \disj (_ \disj m)) \conj differs).
        - intro h.
          match h with | present differs end.
          match present with | m | rest end.
          + modus aequans left, (m \conj differs) |- kept.
            disj kept, _.
          + disj _, rest.
      }
      ipso (Biconditional.Law.transitivity bm shift).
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
        leibniz (Tree.Avl.Law.conversion.membership.case.recurrence b l c r n) in present.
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
      let proof bm := balancing.membership l c (remove a r) b.
      unfold node in bm.
      lemma shift
        : (Tree.Binary.Proposition.BelongsTo b (l \into Tree.Binary A)
            \Disjunction b = c
            \Disjunction Tree.Binary.Proposition.BelongsTo b ((remove a r) \into Tree.Binary A))
          \Biconditional (Tree.Binary.Proposition.BelongsTo b (l \into Tree.Binary A)
                \Disjunction b = c
                \Disjunction Tree.Binary.Proposition.BelongsTo b (r \into Tree.Binary A))
              \Conjunction (\neg (b = a)).
      {
        divide et impera.
        - intro h.
          match h with | m | h' end.
          + lemma differs : \neg (b = a).
            {
              intro ba.
              let proof bc
                : R b c
                := under b m.
              leibniz ba in bc.
              ex (Order.Partial.Strict.Law.asymmetry a c bc ca) quodlibet.
            }
            ipso ((m \disj _) \conj differs).
          + match h' with | e | m end.
            * lemma differs : \neg (b = a).
              {
                intro ba.
                leibniz (symm ba) in ca.
                leibniz e in ca.
                ex (Ordered.irreflexivity c ca) quodlibet.
              }
              ipso ((_ \disj (e \disj _)) \conj differs).
            * modus aequans right, m |- both.
              match both with | inside differs end.
              ipso ((_ \disj (_ \disj inside)) \conj differs).
        - intro h.
          match h with | present differs end.
          match present with | m | rest end.
          + disj m, _.
          + match rest with | e | m end.
            * ipso (_ \disj (e \disj _)).
            * modus aequans right, (m \conj differs) |- kept.
              ipso (_ \disj (_ \disj kept)).
      }
      ipso (Biconditional.Law.transitivity bm shift).
Qed.

Module preservation. (* Tree.Avl.Law.removing.preservation *)

(* Tree.Avl.Law.removing.preservation.order *)
Theorem order
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (a : A) (t : Avl A), Proposition.Ordered R t -> Proposition.Ordered R (remove a t).
Proof.
  intros A E R O a t.
  match t with | Leaf | Node (l by IHl) c (r by IHr) n end by Tree.Avl.induction.
  - intro o.
    ipso \verum.
  - intro o.
    unfold Proposition.Ordered in o.
    leibniz (Tree.Avl.Law.conversion.into.tree.case.recurrence l c r n) in o.
    let proof o0 := simpl o.
    match o0 with | below o1 end.
    match o1 with | above o2 end.
    match o2 with | lower upper end.
    simpl.
    match (a <=> c) with | Less | Equal | Greater end |- k.
    (* What is left of the left subtree was in it, so it is still below [c]. *)
    + modus ponens IHl, lower |- kept.
      modus aequans
        (Tree.Binary.Law.quantification.all.specification (\fun (x : A) . R x c)
          (l \into Tree.Binary A)),
        below
        |- under.
      lemma every
        : \forall (x : A), Tree.Binary.Proposition.BelongsTo x ((remove a l) \into Tree.Binary A) -> R x c.
      {
        intros x member.
        modus aequans (removing2.membership a x l lower), member |- both.
        match both with | inside differs end.
        ipso (under x inside).
      }
      modus aequans
        (Tree.Binary.Law.quantification.all.specification
          (\fun (x : A) . R x c) ((remove a l) \into Tree.Binary A)),
        every
        |- smaller.
      lemma on : Proposition.Ordered R (node (remove a l) c r).
      {
        unfold Proposition.Ordered, node in |- *.
        simpl.
        ipso (smaller \conj (above \conj (kept \conj upper))).
      }
      let proof facto
        := balancing.order
            (\fun (x : A) (y : A) (z : A) . Ordered.transitivity x y z)
            (remove a l) c r on.
      ipso facto.
    + let proof facto
        := joining.preservation.order
            (\fun (x : A) (y : A) (z : A) . Ordered.transitivity x y z)
            c l r below above lower upper.
      ipso facto.
    (* What is left of the right subtree was in it, so it is still above [c]. *)
    + modus ponens IHr, upper |- kept.
      modus aequans
        (Tree.Binary.Law.quantification.all.specification (\fun (x : A) . R c x)
          (r \into Tree.Binary A)),
        above
        |- over.
      lemma every
        : \forall (x : A), Tree.Binary.Proposition.BelongsTo x ((remove a r) \into Tree.Binary A) -> R c x.
      {
        intros x member.
        modus aequans (removing2.membership a x r upper), member |- both.
        match both with | inside differs end.
        ipso (over x inside).
      }
      modus aequans
        (Tree.Binary.Law.quantification.all.specification
          (\fun (x : A) . R c x) ((remove a r) \into Tree.Binary A)),
        every
        |- larger.
      lemma on : Proposition.Ordered R (node l c (remove a r)).
      {
        unfold Proposition.Ordered, node in |- *.
        simpl.
        ipso (below \conj (larger \conj (lower \conj kept))).
      }
      let proof facto
        := balancing.order
            (\fun (x : A) (y : A) (z : A) . Ordered.transitivity x y z)
            l c (remove a r) on.
      ipso facto.
Qed.

(* Tree.Avl.Law.removing.preservation.measurement *)
Theorem measurement
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (a : A) (t : Avl A),
      Proposition.Measured t -> Proposition.Measured (remove a t).
Proof.
  intros A E R O a t.
  match t with | Leaf | Node (l by IHl) c (r by IHr) n end by Tree.Avl.induction.
  - intro m.
    ipso \verum.
  - intro m.
    let proof m0 := simpl m.
    match m0 with | _ m' end.
    match m' with | ml mr end.
    simpl.
    match (a <=> c) with | Less | Equal | Greater end |- k.
    + modus ponens IHl, ml |- ml'.
      ipso (balancing.measurement (remove a l) c r ml' mr).
    + ipso (joining.preservation.measurement l r ml mr).
    + modus ponens IHr, mr |- mr'.
      ipso (balancing.measurement l c (remove a r) ml mr').
Qed.

(* The balance of [remove a t] and its height are proved by one
 * induction, as for [insert]: the height bound keeps the two subtrees of
 * each rebuilt node within [balance]'s reach.
 *)
(* Tree.Avl.Law.removing.preservation.invariance *)
Lemma invariance
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (a : A) (t : Avl A),
      Proposition.Measured t -> Proposition.Balanced t ->
        Proposition.Balanced (remove a t)
        \Conjunction (height (remove a t) = height t
                      \Disjunction (\increment (height (remove a t))) = height t).
Proof.
  intros A E R O a t.
  match t with | Leaf | Node (l by IHl) c (r by IHr) h end by Tree.Avl.induction.
  - intros mt bt.
    ipso (\verum \conj ((refl _) \disj _)).
  - intros mt bt.
    let proof m0 := simpl mt.
    match m0 with | e m' end.
    match m' with | ml mr end.
    let proof b0 := simpl bt.
    match b0 with | rel b' end.
    match b' with | bl br end.
    simpl.
    match (a <=> c) with | Less | Equal | Greater end |- k.
    (* [a] is removed from the left subtree. *)
    + modus ponens IHl, ml |- IHl'.
      modus ponens IHl', bl |- ih.
      match ih with | bl' g end.
      let proof ml' := removing2.preservation.measurement a l ml.
      lemma near
        : height (remove a l) = height r
          \Disjunction height (remove a l) = (\increment (height r))
          \Disjunction height r = (\increment (height (remove a l)))
          \Disjunction height (remove a l) = (\increment (\increment (height r)))
          \Disjunction height r = (\increment (\increment (height (remove a l)))).
      {
        match rel with | q | rel' end.
        - match g with | k' | k' end.
          + ipso ((trans k', q) \disj _).
          + ipso (_ \disj (_ \disj ((symm (trans k', q)) \disj _))).
        - match rel' with | q | q end.
          + match g with | k' | k' end.
            * ipso (_ \disj ((trans k', q) \disj _)).
            * ipso ((incrementation_injectivity _ _ (trans k', q)) \disj _).
          + match g with | k' | k' end.
            * leibniz (symm k') in q.
              ipso (_ \disj (_ \disj (q \disj _))).
            * leibniz (symm k') in q.
              ipso (_ \disj (_ \disj (_ \disj (_ \disj q)))).
      }
      divide et impera.
      * let proof facto := balancing.balance (remove a l) c r ml' mr bl' br near.
        ipso facto.
      * leibniz e in |- *.
        let proof facto
          := balancing.shrinkage.left (remove a l) c r (height l) mr br rel g.
        ipso facto.
    (* [a] is [c]: the node goes, and its two subtrees are joined. *)
    + divide et impera.
      * ipso (joining.preservation.balance l r ml mr bl br rel).
      * leibniz e in |- *.
        unfold join in |- *.
        match (get.minimum r) with | None | Some m end |- found.
        --
          lemma empty : r = Tree.Avl.Leaf.
          {
            match r with | Leaf | Node rl ra rr rn end.
            - quod idem est.
            - simpl found.
              match (get.minimum rl) with | | y end; quod est absurdum.
          }
          leibniz empty in |- *.
          let proof z
            : height (@Tree.Avl.Leaf A) = Nat0.Fast.Zero
            := refl _.
          leibniz z in |- *.
          match (Nat0.Fast.Law.maximum.identity (height l)) with | _ right end.
          leibniz right in |- *.
          ipso (_ \disj (refl _)).
        --
          let r' := remove.minimum r in |- *.
          let proof inv := removing1.minimum.preservation.invariance r mr br.
          match inv with | br' g end.
          let proof facto := balancing.shrinkage.right l m r' (height r) ml bl rel g.
          ipso facto.
    (* [a] is removed from the right subtree. *)
    + modus ponens IHr, mr |- IHr'.
      modus ponens IHr', br |- ih.
      match ih with | br' g end.
      let proof mr' := removing2.preservation.measurement a r mr.
      lemma near
        : height l = height (remove a r)
          \Disjunction height l = (\increment (height (remove a r)))
          \Disjunction height (remove a r) = (\increment (height l))
          \Disjunction height l = (\increment (\increment (height (remove a r))))
          \Disjunction height (remove a r) = (\increment (\increment (height l))).
      {
        match rel with | q | rel' end.
        - match g with | k' | k' end.
          + ipso ((trans q, (symm k')) \disj _).
          + ipso (_ \disj ((trans q, (symm k')) \disj _)).
        - match rel' with | q | q end.
          + match g with | k' | k' end.
            * leibniz (symm k') in q.
              ipso (_ \disj (q \disj _)).
            * leibniz (symm k') in q.
              ipso (_ \disj (_ \disj (_ \disj (q \disj _)))).
          + match g with | k' | k' end.
            * ipso (_ \disj (_ \disj ((trans k', q) \disj _))).
            * ipso ((symm (incrementation_injectivity _ _ (trans k', q))) \disj _).
      }
      divide et impera.
      * let proof facto := balancing.balance l c (remove a r) ml mr' bl br' near.
        ipso facto.
      * leibniz e in |- *.
        let proof facto
          := balancing.shrinkage.right l c (remove a r) (height r) ml bl rel g.
        ipso facto.
Qed.

(* Tree.Avl.Law.removing.preservation.balance *)
Theorem balance
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (a : A) (t : Avl A),
      Proposition.Measured t -> Proposition.Balanced t -> Proposition.Balanced (remove a t).
Proof.
  intros A E R O a t m bt.
  match (removing2.preservation.invariance a t m bt) with | kept _ end.
  ipso kept.
Qed.

End preservation. (* Tree.Avl.Law.removing.preservation *)

(* Tree.Avl.Law.removing.shrinkage *)
Theorem shrinkage
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (a : A) (t : Avl A),
      Proposition.Measured t -> Proposition.Balanced t ->
      height (remove a t) = height t \Disjunction (\increment (height (remove a t))) = height t.
Proof.
  intros A E R O a t m bt.
  match (removing2.preservation.invariance a t m bt) with | _ shrunk end.
  ipso shrunk.
Qed.

(* [belongs_to] and [remove] walk the same path, so the size laws read the
 * tree's shape alone and ask for no ordered tree.
 *)
Module size. (* Tree.Avl.Law.removing.size *)

(* Tree.Avl.Law.removing.size.shrinkage *)
Theorem shrinkage
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (a : A) (t : Avl A),
      (a \belongs_to t) = true ->
      (\increment (\cardinality ((remove a t) \into Tree.Binary A)))
        = \cardinality (t \into Tree.Binary A).
Proof.
  intros A E R O a t.
  match t with | Leaf | Node (l by IHl) b (r by IHr) n end by Tree.Avl.induction.
  - quod est absurdum.
  - intro e.
    unfold (_ \belongs_to _) in e.
    simpl e.
    simpl.
    match (a <=> b) with | Less | Equal | Greater end |- c.
    + let proof s := balancing.size (remove a l) b r.
      leibniz s in |- *.
      unfold node in |- *.
      leibniz
        -> (Tree.Avl.Law.conversion.into.tree.case.recurrence
              (remove a l) b r (\increment (\max (height (remove a l)) (height r)))),
        -> (Tree.Avl.Law.conversion.into.tree.case.recurrence l b r n)
        in |- *.
      leibniz
        -> (Tree.Binary.Law.size.case.recurrence
              ((remove a l) \into Tree.Binary A) b (r \into Tree.Binary A)),
        -> (Tree.Binary.Law.size.case.recurrence (l \into Tree.Binary A) b (r \into Tree.Binary A))
        in |- *.
      leibniz (symm (IHl e)) in |- *.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
      let x := (\cardinality ((remove a l) \into Tree.Binary A)) \into \Nat0.
      let y := (\cardinality (r \into Tree.Binary A)) \into \Nat0.
      let &x in |- *.
      let &y in |- *.
      leibniz?
        (Nat0.Law.incrementation.specification x),
        (Nat0.Law.addition.associativity 1%n0 x y),
        (Nat0.Law.incrementation.specification (x \add y))
        in |- *.
      quod idem est.
    + let proof j := joining.size l r.
      leibniz
        -> j,
        -> (Tree.Avl.Law.conversion.into.tree.case.recurrence l b r n),
        -> (Tree.Binary.Law.size.case.recurrence (l \into Tree.Binary A) b (r \into Tree.Binary A))
        in |- *.
      quod idem est.
    + let proof s := balancing.size l b (remove a r).
      leibniz s in |- *.
      unfold node in |- *.
      leibniz
        -> (Tree.Avl.Law.conversion.into.tree.case.recurrence
              l b (remove a r) (\increment (\max (height l) (height (remove a r))))),
        -> (Tree.Avl.Law.conversion.into.tree.case.recurrence l b r n)
        in |- *.
      leibniz
        -> (Tree.Binary.Law.size.case.recurrence
              (l \into Tree.Binary A) b ((remove a r) \into Tree.Binary A)),
        -> (Tree.Binary.Law.size.case.recurrence (l \into Tree.Binary A) b (r \into Tree.Binary A))
        in |- *.
      leibniz (symm (IHr e)) in |- *.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
      let x := (\cardinality (l \into Tree.Binary A)) \into \Nat0.
      let y := (\cardinality ((remove a r) \into Tree.Binary A)) \into \Nat0.
      let &x in |- *.
      let &y in |- *.
      leibniz?
        (Nat0.Law.incrementation.specification y),
        (Nat0.Law.addition.left.commutativity x 1%n0 y),
        (Nat0.Law.incrementation.specification (x \add y))
        in |- *.
      quod idem est.
Qed.

(* Tree.Avl.Law.removing.size.invariance *)
Theorem invariance
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (a : A) (t : Avl A),
      (a \belongs_to t) = false ->
      \cardinality ((remove a t) \into Tree.Binary A) = \cardinality (t \into Tree.Binary A).
Proof.
  intros A E R O a t.
  match t with | Leaf | Node (l by IHl) b (r by IHr) n end by Tree.Avl.induction.
  - intro e.
    quod idem est.
  - intro e.
    unfold (_ \belongs_to _) in e.
    simpl e.
    simpl.
    match (a <=> b) with | Less | Equal | Greater end |- c.
    + let proof s := balancing.size (remove a l) b r.
      leibniz s in |- *.
      unfold node in |- *.
      leibniz
        -> (Tree.Avl.Law.conversion.into.tree.case.recurrence
              (remove a l) b r (\increment (\max (height (remove a l)) (height r)))),
        -> (Tree.Avl.Law.conversion.into.tree.case.recurrence l b r n)
        in |- *.
      leibniz
        -> (Tree.Binary.Law.size.case.recurrence
              ((remove a l) \into Tree.Binary A) b (r \into Tree.Binary A)),
        -> (Tree.Binary.Law.size.case.recurrence (l \into Tree.Binary A) b (r \into Tree.Binary A))
        in |- *.
      leibniz (IHl e) in |- *.
      quod idem est.
    + ex e quodlibet.
    + let proof s := balancing.size l b (remove a r).
      leibniz s in |- *.
      unfold node in |- *.
      leibniz
        -> (Tree.Avl.Law.conversion.into.tree.case.recurrence
              l b (remove a r) (\increment (\max (height l) (height (remove a r))))),
        -> (Tree.Avl.Law.conversion.into.tree.case.recurrence l b r n)
        in |- *.
      leibniz
        -> (Tree.Binary.Law.size.case.recurrence
              (l \into Tree.Binary A) b ((remove a r) \into Tree.Binary A)),
        -> (Tree.Binary.Law.size.case.recurrence (l \into Tree.Binary A) b (r \into Tree.Binary A))
        in |- *.
      leibniz (IHr e) in |- *.
      quod idem est.
Qed.

End size. (* Tree.Avl.Law.removing.size *)

End removing2. (* Tree.Avl.Law.removing *)

Module removing := removing1 <+ removing2. (* Tree.Avl.Law.removing *)

(* [map] keeps every stored height, and the operations below choose their
 * branch by heights alone, so each of them takes the same branch on a tree
 * and on its image.
 *)
Module mapping. (* Tree.Avl.Law.mapping *)

Module invariance. (* Tree.Avl.Law.mapping.invariance *)

(* Tree.Avl.Law.mapping.invariance.height *)
Theorem height
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (t : Avl A), height (map f t) = height t.
Proof.
  intros A B f t.
  match t with | Leaf | Node l a r h end; quod idem est.
Qed.

End invariance. (* Tree.Avl.Law.mapping.invariance *)

Module commutation. (* Tree.Avl.Law.mapping.commutation *)

(* Tree.Avl.Law.mapping.commutation.construction *)
Theorem construction
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (l : Avl A) (a : A) (r : Avl A),
      map f (node l a r) = node (map f l) (f a) (map f r).
Proof.
  intros A B f l a r.
  unfold node in |- *.
  simpl.
  leibniz
    -> (mapping.invariance.height f l),
    -> (mapping.invariance.height f r)
    in |- *.
  quod idem est.
Qed.

Module rotation. (* Tree.Avl.Law.mapping.commutation.rotation *)

(* Tree.Avl.Law.mapping.commutation.rotation.right *)
Theorem right
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (l : Avl A) (a : A) (r : Avl A),
      map f (rotate.right l a r) = rotate.right (map f l) (f a) (map f r).
Proof.
  intros A B f l a r.
  unfold rotate.right in |- *.
  match l with | Leaf | Node ll b lr hl end.
  - simpl.
    unfold node in |- *.
    simpl.
    leibniz (mapping.invariance.height f r) in |- *.
    quod idem est.
  - simpl.
    leibniz
      -> (mapping.invariance.height f lr),
      -> (mapping.invariance.height f ll)
      in |- *.
    match ((height lr) == (\increment (height ll))) with | | end.
    + match lr with | Leaf | Node lrl c lrr hlr end.
      * simpl.
        unfold node in |- *.
        simpl.
        leibniz (mapping.invariance.height f r) in |- *.
        quod idem est.
      * simpl.
        unfold node in |- *.
        simpl.
        leibniz
          -> (mapping.invariance.height f ll),
          -> (mapping.invariance.height f lrl),
          -> (mapping.invariance.height f lrr),
          -> (mapping.invariance.height f r)
          in |- *.
        quod idem est.
    + simpl.
      unfold node in |- *.
      simpl.
      leibniz
        -> (mapping.invariance.height f ll),
        -> (mapping.invariance.height f lr),
        -> (mapping.invariance.height f r)
        in |- *.
      quod idem est.
Qed.

(* Tree.Avl.Law.mapping.commutation.rotation.left *)
Theorem left
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (l : Avl A) (a : A) (r : Avl A),
      map f (rotate.left l a r) = rotate.left (map f l) (f a) (map f r).
Proof.
  intros A B f l a r.
  unfold rotate.left in |- *.
  match r with | Leaf | Node rl b rr hr end.
  - simpl.
    unfold node in |- *.
    simpl.
    leibniz (mapping.invariance.height f l) in |- *.
    quod idem est.
  - simpl.
    leibniz
      -> (mapping.invariance.height f rl),
      -> (mapping.invariance.height f rr)
      in |- *.
    match ((height rl) == (\increment (height rr))) with | | end.
    + match rl with | Leaf | Node rll c rlr hrl end.
      * simpl.
        unfold node in |- *.
        simpl.
        leibniz (mapping.invariance.height f l) in |- *.
        quod idem est.
      * simpl.
        unfold node in |- *.
        simpl.
        leibniz
          -> (mapping.invariance.height f l),
          -> (mapping.invariance.height f rll),
          -> (mapping.invariance.height f rlr),
          -> (mapping.invariance.height f rr)
          in |- *.
        quod idem est.
    + simpl.
      unfold node in |- *.
      simpl.
      leibniz
        -> (mapping.invariance.height f l),
        -> (mapping.invariance.height f rl),
        -> (mapping.invariance.height f rr)
        in |- *.
      quod idem est.
Qed.

End rotation. (* Tree.Avl.Law.mapping.commutation.rotation *)

(* Tree.Avl.Law.mapping.commutation.balancing *)
Theorem balancing
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (l : Avl A) (a : A) (r : Avl A),
      map f (balance l a r) = balance (map f l) (f a) (map f r).
Proof.
  intros A B f l a r.
  unfold balance in |- *.
  leibniz
    -> (mapping.invariance.height f l),
    -> (mapping.invariance.height f r)
    in |- *.
  match ((height l) == (\increment (\increment (height r)))) with | | end.
  - ipso (mapping.commutation.rotation.right f l a r).
  - match ((height r) == (\increment (\increment (height l)))) with | | end.
    + ipso (mapping.commutation.rotation.left f l a r).
    + ipso (mapping.commutation.construction f l a r).
Qed.

Module removing. (* Tree.Avl.Law.mapping.commutation.removing *)

(* Tree.Avl.Law.mapping.commutation.removing.minimum *)
Theorem minimum
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (t : Avl A),
      remove.minimum (map f t) = map f (remove.minimum t).
Proof.
  intros A B f t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) h end by Tree.Avl.induction;
    try? [quod idem est].
  match l with | Leaf | Node ll la lr lh end; try? [quod idem est].
  let proof there
    : remove.minimum (map f (Tree.Avl.Node (Tree.Avl.Node ll la lr lh) a r h))
      = balance (remove.minimum (map f (Tree.Avl.Node ll la lr lh))) (f a) (map f r)
    := refl _.
  let proof here
    : map f (remove.minimum (Tree.Avl.Node (Tree.Avl.Node ll la lr lh) a r h))
      = map f (balance (remove.minimum (Tree.Avl.Node ll la lr lh)) a r)
    := refl _.
  leibniz
    -> there,
    -> here,
    -> IHl
    in |- *.
  ipso (symm (mapping.commutation.balancing f (remove.minimum (Tree.Avl.Node ll la lr lh)) a r)).
Qed.

End removing. (* Tree.Avl.Law.mapping.commutation.removing *)

(* Tree.Avl.Law.mapping.commutation.joining *)
Theorem joining
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (l : Avl A) (r : Avl A),
      map f (join l r) = join (map f l) (map f r).
Proof.
  intros A B f l r.
  lemma least : \forall (t : Avl A), get.minimum (map f t) = f \map (get.minimum t).
  {
    intro t.
    match t with | Leaf | Node (tl by IHl) ta (tr by IHr) th end by Tree.Avl.induction;
      try? [quod idem est].
    simpl.
    leibniz IHl in |- *.
    match (get.minimum tl) with | | x end; quod idem est.
  }
  unfold join in |- *.
  leibniz
    -> (least r),
    -> (mapping.commutation.removing.minimum f r)
    in |- *.
  match (get.minimum r) with | | m end; try? [quod idem est].
  ipso (mapping.commutation.balancing f l m (remove.minimum r)).
Qed.

(* [map] keeps every height, so [link.right] takes the same steps on the
 * mapped trees.
 *)
(* Tree.Avl.Law.mapping.commutation.link_right_mapping *)
#[local]
Lemma link_right_mapping
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (l : Avl A) (a : A) (r : Avl A),
      map f (link.right l a r) = link.right (map f l) (f a) (map f r).
Proof.
  intros A B f l a r.
  match l with | Leaf | Node (ll by IHll) b (lr by IHlr) h end by Tree.Avl.induction.
  - match (strict_decision (\increment (height r)) 0) with | g | n end.
    + ex (zero_exclusion (height r) g) quodlibet.
    + lemma n' : \neg ((\increment (height (map f r))) < height (map f (@Tree.Avl.Leaf A))).
      {
        leibniz (mapping.invariance.height f r) in |- *.
        ipso n.
      }
      leibniz
        -> (link_right_stop Tree.Avl.Leaf a r n),
        -> (link_right_stop (map f Tree.Avl.Leaf) (f a) (map f r) n'),
        -> (mapping.commutation.construction f Tree.Avl.Leaf a r)
        in |- *.
      quod idem est.
  - lemma shape
      : map f (Tree.Avl.Node ll b lr h) = Tree.Avl.Node (map f ll) (f b) (map f lr) h.
    {
      quod idem est.
    }
    leibniz shape in |- *.
    match (strict_decision (\increment (height r)) h) with | g | n end.
    + lemma g' : \increment (height (map f r)) < h.
      {
        leibniz (mapping.invariance.height f r) in |- *.
        ipso g.
      }
      leibniz
        -> (link_right_descent ll b lr h a r g),
        -> (link_right_descent (map f ll) (f b) (map f lr) h (f a) (map f r) g'),
        -> (mapping.commutation.balancing f ll b (link.right lr a r)),
        -> IHlr
        in |- *.
      quod idem est.
    + lemma n'
        : \neg (\increment (height (map f r))
              < height (Tree.Avl.Node (map f ll) (f b) (map f lr) h)).
      {
        leibniz (mapping.invariance.height f r) in |- *.
        ipso n.
      }
      leibniz
        -> (link_right_stop (Tree.Avl.Node ll b lr h) a r n),
        -> (link_right_stop
          (Tree.Avl.Node (map f ll) (f b) (map f lr) h) (f a) (map f r) n'),
        -> (mapping.commutation.construction f (Tree.Avl.Node ll b lr h) a r),
        -> shape
        in |- *.
      quod idem est.
Qed.

(* Tree.Avl.Law.mapping.commutation.link_left_mapping *)
#[local]
Lemma link_left_mapping
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (l : Avl A) (a : A) (r : Avl A),
      map f (link.left l a r) = link.left (map f l) (f a) (map f r).
Proof.
  intros A B f l a r.
  match r with | Leaf | Node (rl by IHrl) b (rr by IHrr) h end by Tree.Avl.induction.
  - match (strict_decision (\increment (height l)) 0) with | g | n end.
    + ex (zero_exclusion (height l) g) quodlibet.
    + lemma n' : \neg ((\increment (height (map f l))) < height (map f (@Tree.Avl.Leaf A))).
      {
        leibniz (mapping.invariance.height f l) in |- *.
        ipso n.
      }
      leibniz
        -> (link_left_stop l a Tree.Avl.Leaf n),
        -> (link_left_stop (map f l) (f a) (map f Tree.Avl.Leaf) n'),
        -> (mapping.commutation.construction f l a Tree.Avl.Leaf)
        in |- *.
      quod idem est.
  - lemma shape
      : map f (Tree.Avl.Node rl b rr h) = Tree.Avl.Node (map f rl) (f b) (map f rr) h.
    {
      quod idem est.
    }
    leibniz shape in |- *.
    match (strict_decision (\increment (height l)) h) with | g | n end.
    + lemma g' : \increment (height (map f l)) < h.
      {
        leibniz (mapping.invariance.height f l) in |- *.
        ipso g.
      }
      leibniz
        -> (link_left_descent l a rl b rr h g),
        -> (link_left_descent (map f l) (f a) (map f rl) (f b) (map f rr) h g'),
        -> (mapping.commutation.balancing f (link.left l a rl) b rr),
        -> IHrl
        in |- *.
      quod idem est.
    + lemma n'
        : \neg (\increment (height (map f l))
              < height (Tree.Avl.Node (map f rl) (f b) (map f rr) h)).
      {
        leibniz (mapping.invariance.height f l) in |- *.
        ipso n.
      }
      leibniz
        -> (link_left_stop l a (Tree.Avl.Node rl b rr h) n),
        -> (link_left_stop
          (map f l) (f a) (Tree.Avl.Node (map f rl) (f b) (map f rr) h) n'),
        -> (mapping.commutation.construction f l a (Tree.Avl.Node rl b rr h)),
        -> shape
        in |- *.
      quod idem est.
Qed.

(* Tree.Avl.Law.mapping.commutation.linking *)
Theorem linking
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (l : Avl A) (a : A) (r : Avl A),
      map f (link l a r) = link (map f l) (f a) (map f r).
Proof.
  intros A B f l a r.
  unfold link in |- *.
  leibniz
    -> (mapping.invariance.height f l),
    -> (mapping.invariance.height f r)
    in |- *.
  match ((height l) <=> (height r)) with | Less | Equal | Greater end.
  - ipso (link_left_mapping f l a r).
  - ipso (link_right_mapping f l a r).
  - ipso (link_right_mapping f l a r).
Qed.

(* [split] reads an element through [key], so the mapped tree is split
 * through [key] after [f].
 *)
(* Tree.Avl.Law.mapping.commutation.splitting *)
Theorem splitting
  : \forall {A : \Universe} {B : \Universe} {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered.Ordered R} (key : B -> K) (f : A -> B) (k : K) (t : Avl A),
      split key k (map f t)
      = Product.map (map f) (Product.map ((\map) f) (map f))
          (split (key \compose f) k t).
Proof.
  intros A B K E R O key f k t.
  match t with | Leaf | Node (l by IHl) x (r by IHr) h end by Tree.Avl.induction;
    try? [quod idem est].
  simpl.
  unfold (_ \compose _) at 1 in |- *.
  match (k <=> (key (f x))) with | Less | Equal | Greater end.
  - leibniz IHl in |- *.
    match (split (key \compose f) k l) with | introduction s1 rest end.
    match rest with | introduction mid s2 end.
    simpl.
    leibniz (mapping.commutation.linking f s2 x r) in |- *.
    quod idem est.
  - quod idem est.
  - leibniz IHr in |- *.
    match (split (key \compose f) k r) with | introduction s1 rest end.
    match rest with | introduction mid s2 end.
    simpl.
    leibniz (mapping.commutation.linking f l x s1) in |- *.
    quod idem est.
Qed.

Module conversion. (* Tree.Avl.Law.mapping.commutation.conversion *)

(* Tree.Avl.Law.mapping.commutation.conversion.tree *)
Theorem tree
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (t : Avl A),
      (map f t) \into Tree.Binary B = f \map (t \into Tree.Binary A).
Proof.
  intros A B f t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) h end by Tree.Avl.induction;
    try? [quod idem est].
  simpl.
  leibniz
    -> (Tree.Avl.Law.conversion.into.tree.case.recurrence (map f l) (f a) (map f r) h),
    -> (Tree.Avl.Law.conversion.into.tree.case.recurrence l a r h)
    in |- *.
  leibniz
    -> IHl,
    -> IHr
    in |- *.
  leibniz
    (Tree.Binary.Law.mapping.case.recurrence f (l \into Tree.Binary A) a (r \into Tree.Binary A))
    in |- *.
  quod idem est.
Qed.

End conversion. (* Tree.Avl.Law.mapping.commutation.conversion *)

End commutation. (* Tree.Avl.Law.mapping.commutation *)

Module preservation. (* Tree.Avl.Law.mapping.preservation *)

(* Tree.Avl.Law.mapping.preservation.measurement *)
Theorem measurement
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (t : Avl A),
    Proposition.Measured t -> Proposition.Measured (map f t).
Proof.
  intros A B f t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) h end by Tree.Avl.induction.
  - intro m.
    simpl.
    ipso \verum.
  - intro m.
    let proof m0 := simpl m.
    match m0 with | e m' end.
    match m' with | ml mr end.
    simpl.
    leibniz
      -> (mapping.invariance.height f l),
      -> (mapping.invariance.height f r)
      in |- *.
    ipso (e \conj ((IHl ml) \conj (IHr mr))).
Qed.

(* Tree.Avl.Law.mapping.preservation.balance *)
Theorem balance
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (t : Avl A),
    Proposition.Balanced t -> Proposition.Balanced (map f t).
Proof.
  intros A B f t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) h end by Tree.Avl.induction.
  - intro b.
    simpl.
    ipso \verum.
  - intro b.
    let proof b0 := simpl b.
    match b0 with | e b' end.
    match b' with | bl br end.
    simpl.
    leibniz
      -> (mapping.invariance.height f l),
      -> (mapping.invariance.height f r)
      in |- *.
    ipso (e \conj ((IHl bl) \conj (IHr br))).
Qed.

(* Tree.Avl.Law.mapping.preservation.size *)
Theorem size
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (t : Avl A),
      \cardinality ((map f t) \into Tree.Binary B) = \cardinality (t \into Tree.Binary A).
Proof.
  intros A B f t.
  leibniz (mapping.commutation.conversion.tree f t) in |- *.
  ipso (Tree.Binary.Law.mapping.preservation.size f (t \into Tree.Binary A)).
Qed.

(* One direction only, as for [(\map)] on [Tree.Binary]: where [f] sends two
 * elements to one, [f a] is a member through either of them.
 *)
(* Tree.Avl.Law.mapping.preservation.membership *)
Theorem membership
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (a : A) (t : Avl A),
      Tree.Binary.Proposition.BelongsTo a (t \into Tree.Binary A)
      -> Tree.Binary.Proposition.BelongsTo (f a) ((map f t) \into Tree.Binary B).
Proof.
  intros A B f a t c.
  leibniz (mapping.commutation.conversion.tree f t) in |- *.
  let proof facto
    := Tree.Binary.Law.mapping.preservation.membership f a (t \into Tree.Binary A) c.
  ipso facto.
Qed.

End preservation. (* Tree.Avl.Law.mapping.preservation *)

(* Tree.Avl.Law.mapping.identity *)
Theorem identity
  : \forall {A : \Universe} (t : Avl A), map (\identity) t = t.
Proof.
  intros A t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) h end by Tree.Avl.induction;
    try? [quod idem est].
  simpl.
  leibniz
    -> IHl,
    -> IHr
    in |- *.
  quod idem est.
Qed.

(* Tree.Avl.Law.mapping.composition *)
Theorem composition
  : \forall {A : \Universe} {B : \Universe} {C : \Universe} (f : A -> B) (g : B -> C) (t : Avl A),
      map g (map f t) = map (g \compose f) t.
Proof.
  intros A B C f g t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) h end by Tree.Avl.induction;
    try? [quod idem est].
  simpl.
  leibniz
    -> IHl,
    -> IHr
    in |- *.
  quod idem est.
Qed.

(* Tree.Avl.Law.mapping.extensionality *)
Theorem extensionality
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (g : A -> B) (t : Avl A),
      (\forall (a : A), f a = g a) -> map f t = map g t.
Proof.
  intros A B f g t e.
  match t with | Leaf | Node (l by IHl) a (r by IHr) h end by Tree.Avl.induction;
    try? [quod idem est].
  simpl.
  leibniz
    -> IHl,
    -> IHr,
    -> (e a)
    in |- *.
  quod idem est.
Qed.

End mapping. (* Tree.Avl.Law.mapping *)

Module equality. (* Tree.Avl.Law.equality *)

(* Tree.Avl.Law.equality.reflection *)
Theorem reflection
  : \forall {A : \Universe} {C : Comparable A} (t : Avl A) (u : Avl A),
      equal_to (==) t u = true \Biconditional t = u.
Proof.
  intros A C t u.
  divide et impera.
  - extro u.
    match t with | Leaf | Node (l by IHl) a (r by IHr) h end by Tree.Avl.induction.
    + intros u e.
      match u with | | l2 a2 r2 h2 end; try? [quod est absurdum].
      quod idem est.
    + intros u e.
      match u with | | l2 a2 r2 h2 end; try? [quod est absurdum].
      simpl e.
      modus aequans (Bool.Law.and.truth.specification _ _), e |- s1.
      match s1 with | el rest1 end.
      modus aequans (Bool.Law.and.truth.specification _ _), rest1 |- s2.
      match s2 with | ea rest2 end.
      modus aequans (Bool.Law.and.truth.specification _ _), rest2 |- s3.
      match s3 with | er eh end.
      let proof ra
        : (a == a2) = true \Biconditional a = a2
        := Setoid.Decidable.reflection a a2.
      let proof rh
        : (h == h2) = true \Biconditional h = h2
        := Setoid.Decidable.reflection h h2.
      leibniz
        -> (IHl l2 el),
        -> (modus aequans ra, ea),
        -> (IHr r2 er),
        -> (modus aequans rh, eh)
        in |- *.
      quod idem est.
  - intro e.
    leibniz (symm e) in |- *.
    rm e.
    match t with | Leaf | Node (l by IHl) a (r by IHr) h end by Tree.Avl.induction;
      try? [quod idem est].
    let proof ra
      : (a == a) = true \Biconditional a = a
      := Setoid.Decidable.reflection a a.
    let proof ta := modus aequans ra, (Identity.reflexivity a).
    let proof rh
      : (h == h) = true \Biconditional h = h
      := Setoid.Decidable.reflection h h.
    let proof th := modus aequans rh, (Identity.reflexivity h).
    let proof part3 := IHr \conj th.
    modus aequans
      (Bool.Law.and.truth.specification (equal_to (==) r r) (h == h)),
      part3 |- test3.
    let proof part2 := ta \conj test3.
    modus aequans
      (Bool.Law.and.truth.specification
        (a == a) ((equal_to (==) r r) \and (h == h))),
      part2 |- test2.
    let proof part1 := IHl \conj test2.
    modus aequans
      (Bool.Law.and.truth.specification
        (equal_to (==) l l)
        ((a == a) \and
          ((equal_to (==) r r) \and (h == h)))),
      part1 |- whole.
    ipso whole.
Qed.

End equality. (* Tree.Avl.Law.equality *)

(* The order of a tree read through [key], taken apart at its root, which the
 * laws of the four lookups share.
 *)
(* Tree.Avl.Law.order_decomposition *)
#[local]
Lemma order_decomposition
  : \forall {A : \Universe} {K : \Universe} {R : K -> K -> \Prop} (key : A -> K) (l : Avl A) (b : A)
      (r : Avl A) (h : \Nat0.Fast),
      Proposition.Ordered R (map key (Tree.Avl.Node l b r h))
      -> (\forall (c : A), Tree.Binary.Proposition.BelongsTo c (l \into Tree.Binary A) -> R (key c) (key b))
        \Conjunction (\forall (c : A), Tree.Binary.Proposition.BelongsTo c (r \into Tree.Binary A)
                      -> R (key b) (key c))
        \Conjunction Proposition.Ordered R (map key l)
        \Conjunction Proposition.Ordered R (map key r).
Proof.
  intros A K R key l b r h o.
  unfold Tree.Avl.Proposition.Ordered in o.
  simpl o.
  match o with | al rest end.
  match rest with | ar rest' end.
  match rest' with | ol or end.
  modus aequans (Tree.Binary.Law.quantification.all.specification _ _), al |- below.
  modus aequans (Tree.Binary.Law.quantification.all.specification _ _), ar |- above.
  lemma left
    : \forall (c : A), Tree.Binary.Proposition.BelongsTo c (l \into Tree.Binary A) -> R (key c) (key b).
  {
    intros c m.
    ipso (below (key c) (mapping.preservation.membership key c l m)).
  }
  lemma right
    : \forall (c : A), Tree.Binary.Proposition.BelongsTo c (r \into Tree.Binary A) -> R (key b) (key c).
  {
    intros c m.
    ipso (above (key c) (mapping.preservation.membership key c r m)).
  }
  ipso (left \conj (right \conj (ol \conj or))).
Qed.

(* What is below [y] is not at or above it. *)
(* Tree.Avl.Law.closure_exclusion *)
#[local]
Lemma closure_exclusion
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered.Ordered R},
      \forall (x : K) (y : K), R x y -> \neg Closure.Reflexive R y x.
Proof.
  intros K E R O x y g.
  unfold (\neg _) in |- *.
  intro d.
  match d with | e | g' end.
  - leibniz e in g.
    ex (Ordered.irreflexivity x g) quodlibet.
  - ex (Order.Partial.Strict.Law.asymmetry x y g g') quodlibet.
Qed.

(* What is not at or below [x] is above it. *)
(* Tree.Avl.Law.closure_complement *)
#[local]
Lemma closure_complement
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered.Ordered R},
      \forall (x : K) (y : K), \neg Closure.Reflexive R y x -> R x y.
Proof.
  intros K E R O x y n.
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

Module getting. (* Tree.Avl.Law.getting *)

Module minimum. (* Tree.Avl.Law.getting.minimum *)

Module absence. (* Tree.Avl.Law.getting.minimum.absence *)

(* Tree.Avl.Law.getting.minimum.absence.specification *)
Theorem specification
  : \forall {A : \Universe} (t : Avl A),
      get.minimum t = None
        \Biconditional (\forall (a : A), \neg (Tree.Binary.Proposition.BelongsTo a (t \into Tree.Binary A))).
Proof.
  intros A t.
  match t with | Leaf | Node l x r h end.
  - simpl.
    divide et impera.
    + quod est absurdum.
    + intro n.
      quod idem est.
  - simpl.
    divide et impera.
    + match (get.minimum l) with | None | Some y end |- found; intro e; ex e quodlibet.
    + intro n.
      ex (n x (_ \disj ((refl x) \disj _))) quodlibet.
Qed.

End absence. (* Tree.Avl.Law.getting.minimum.absence *)

(* Tree.Avl.Law.getting.minimum.specification *)
Theorem specification
  : \forall {A : \Universe} {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
    {O : Ordered.Ordered R}
      (key : A -> K) (a : A) (t : Avl A),
        Proposition.Ordered R (map key t)
        -> (get.minimum t = Some a
            \Biconditional Tree.Binary.Proposition.BelongsTo a (t \into Tree.Binary A)
                \Conjunction (\forall (b : A),
                                Tree.Binary.Proposition.BelongsTo b (t \into Tree.Binary A)
                                -> Closure.Reflexive R (key a) (key b))).
Proof.
  intros A K E R O key a t.
  extro a.
  match t with | Leaf | Node (l by IHl) x (r by IHr) h end by Tree.Avl.induction.
  - intros a o.
    divide et impera.
    + quod est absurdum.
    + intro d.
      match d with | m least end.
      ex m quodlibet.
  - intros a o.
    match (order_decomposition key l x r h o) with | below rest end.
    match rest with | above rest' end.
    match rest' with | ol or end.
    simpl.
    match (get.minimum l) with | None | Some y end |- found.
    + modus aequans (getting.minimum.absence.specification l), found |- empty.
      divide et impera.
      * intro e.
        let proof xa := Option.Law.some.injectivity e.
        leibniz (symm xa) in |- *.
        lemma least
          : \forall (b : A),
              Tree.Binary.Proposition.BelongsTo b ((Tree.Avl.Node l x r h) \into Tree.Binary A)
              -> Closure.Reflexive R (key x) (key b).
        {
          intros b m.
          leibniz (Tree.Avl.Law.conversion.membership.case.recurrence b l x r h) in m.
          match m with | mb | m' end.
          - ex (empty b mb) quodlibet.
          - match m' with | same | mr end.
            + leibniz same in |- *.
              ipso (Closure.Reflexive.Same (refl (key x))).
            + ipso (Closure.Reflexive.Step (above b mr)).
        }
        ipso ((_ \disj ((refl x) \disj _)) \conj least).
      * intro d.
        match d with | m least end.
        leibniz (Tree.Avl.Law.conversion.membership.case.recurrence a l x r h) in m.
        match m with | ml | m' end.
        -- ex (empty a ml) quodlibet.
        --
          match m' with | same | mr end.
          ++
            leibniz same in |- *.
            quod idem est.
          ++
            let proof ax := least x (_ \disj ((refl x) \disj _)).
            ex (closure_exclusion (key x) (key a) (above a mr) ax) quodlibet.
    + let proof inner := modus aequans (IHl y ol), (refl (Some y)).
      match inner with | my below' end.
      divide et impera.
      * intro e.
        let proof ya := Option.Law.some.injectivity e.
        leibniz (symm ya) in |- *.
        lemma least
          : \forall (b : A),
              Tree.Binary.Proposition.BelongsTo b ((Tree.Avl.Node l x r h) \into Tree.Binary A)
              -> Closure.Reflexive R (key y) (key b).
        {
          intros b m.
          leibniz (Tree.Avl.Law.conversion.membership.case.recurrence b l x r h) in m.
          match m with | mb | m' end.
          - ipso (below' b mb).
          - match m' with | same | mr end.
            + leibniz same in |- *.
              ipso (Closure.Reflexive.Step (below y my)).
            + let proof yx := below y my.
              let proof xb := above b mr.
              let proof yb := Ordered.transitivity (key y) (key x) (key b) yx xb.
              ipso (Closure.Reflexive.Step yb).
        }
        ipso ((my \disj _) \conj least).
      * intro d.
        match d with | m least end.
        leibniz (Tree.Avl.Law.conversion.membership.case.recurrence a l x r h) in m.
        match m with | ml | m' end.
        --
          lemma inside
          : \forall (b : A),
              Tree.Binary.Proposition.BelongsTo b (l \into Tree.Binary A)
              -> Closure.Reflexive R (key a) (key b).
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
            ex (closure_exclusion (key y) (key x) (below y my) xy) quodlibet.
          ++
            let proof ay := least y (my \disj _).
            let proof ya
              := Ordered.transitivity (key y) (key x) (key a) (below y my) (above a mr).
            ex (closure_exclusion (key y) (key a) ya ay) quodlibet.
Qed.

End minimum. (* Tree.Avl.Law.getting.minimum *)

Module maximum. (* Tree.Avl.Law.getting.maximum *)

Module absence. (* Tree.Avl.Law.getting.maximum.absence *)

(* Tree.Avl.Law.getting.maximum.absence.specification *)
Theorem specification
  : \forall {A : \Universe} (t : Avl A),
      get.maximum t = None
        \Biconditional (\forall (a : A), \neg (Tree.Binary.Proposition.BelongsTo a (t \into Tree.Binary A))).
Proof.
  intros A t.
  match t with | Leaf | Node l x r h end.
  - simpl.
    divide et impera.
    + quod est absurdum.
    + intro n.
      quod idem est.
  - simpl.
    divide et impera.
    + match (get.maximum r) with | None | Some y end |- found; intro e; ex e quodlibet.
    + intro n.
      ex (n x (_ \disj ((refl x) \disj _))) quodlibet.
Qed.

End absence. (* Tree.Avl.Law.getting.maximum.absence *)

(* Tree.Avl.Law.getting.maximum.specification *)
Theorem specification
  : \forall {A : \Universe} {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
    {O : Ordered.Ordered R}
      (key : A -> K) (a : A) (t : Avl A),
        Proposition.Ordered R (map key t)
        -> (get.maximum t = Some a
            \Biconditional Tree.Binary.Proposition.BelongsTo a (t \into Tree.Binary A)
                \Conjunction (\forall (b : A),
                                Tree.Binary.Proposition.BelongsTo b (t \into Tree.Binary A)
                                -> Closure.Reflexive R (key b) (key a))).
Proof.
  intros A K E R O key a t.
  extro a.
  match t with | Leaf | Node (l by IHl) x (r by IHr) h end by Tree.Avl.induction.
  - intros a o.
    divide et impera.
    + quod est absurdum.
    + intro d.
      match d with | m greatest end.
      ex m quodlibet.
  - intros a o.
    match (order_decomposition key l x r h o) with | below rest end.
    match rest with | above rest' end.
    match rest' with | ol or end.
    simpl.
    match (get.maximum r) with | None | Some y end |- found.
    + modus aequans (getting.maximum.absence.specification r), found |- empty.
      divide et impera.
      * intro e.
        let proof xa := Option.Law.some.injectivity e.
        leibniz (symm xa) in |- *.
        lemma greatest
          : \forall (b : A),
              Tree.Binary.Proposition.BelongsTo b ((Tree.Avl.Node l x r h) \into Tree.Binary A)
              -> Closure.Reflexive R (key b) (key x).
        {
          intros b m.
          leibniz (Tree.Avl.Law.conversion.membership.case.recurrence b l x r h) in m.
          match m with | mb | m' end.
          - ipso (Closure.Reflexive.Step (below b mb)).
          - match m' with | same | mr end.
            + leibniz same in |- *.
              ipso (Closure.Reflexive.Same (refl (key x))).
            + ex (empty b mr) quodlibet.
        }
        ipso ((_ \disj ((refl x) \disj _)) \conj greatest).
      * intro d.
        match d with | m greatest end.
        leibniz (Tree.Avl.Law.conversion.membership.case.recurrence a l x r h) in m.
        match m with | ml | m' end.
        --
          let proof xa := greatest x (_ \disj ((refl x) \disj _)).
          ex (closure_exclusion (key a) (key x) (below a ml) xa) quodlibet.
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
              Tree.Binary.Proposition.BelongsTo b ((Tree.Avl.Node l x r h) \into Tree.Binary A)
              -> Closure.Reflexive R (key b) (key y).
        {
          intros b m.
          leibniz (Tree.Avl.Law.conversion.membership.case.recurrence b l x r h) in m.
          match m with | mb | m' end.
          - let proof facto
              := Ordered.transitivity (key b) (key x) (key y) (below b mb) (above y my).
            ipso (Closure.Reflexive.Step facto).
          - match m' with | same | mr end.
            + leibniz same in |- *.
              ipso (Closure.Reflexive.Step (above y my)).
            + ipso (above' b mr).
        }
        ipso ((_ \disj (_ \disj my)) \conj greatest).
      * intro d.
        match d with | m greatest end.
        leibniz (Tree.Avl.Law.conversion.membership.case.recurrence a l x r h) in m.
        match m with | ml | m' end.
        --
          let proof ya := greatest y (_ \disj (_ \disj my)).
          let proof ay
            := Ordered.transitivity (key a) (key x) (key y) (below a ml) (above y my).
          ex (closure_exclusion (key a) (key y) ay ya) quodlibet.
        --
          match m' with | same | mr end.
          ++
            leibniz same in greatest.
            let proof yx := greatest y (_ \disj (_ \disj my)).
            ex (closure_exclusion (key x) (key y) (above y my) yx) quodlibet.
          ++
            lemma inside
            : \forall (b : A),
                Tree.Binary.Proposition.BelongsTo b (r \into Tree.Binary A)
                -> Closure.Reflexive R (key b) (key a).
            {
              intros b mb.
              ipso (greatest b (_ \disj (_ \disj mb))).
            }
            ipso (modus aequans (IHr a or), (mr \conj inside)).
Qed.

End maximum. (* Tree.Avl.Law.getting.maximum *)

End getting. (* Tree.Avl.Law.getting *)

Module floor. (* Tree.Avl.Law.floor *)

Module absence. (* Tree.Avl.Law.floor.absence *)

(* Tree.Avl.Law.floor.absence.specification *)
Theorem specification
  : \forall {A : \Universe} {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
    {O : Ordered.Ordered R}
      (key : A -> K) (k : K) (t : Avl A),
        Proposition.Ordered R (map key t)
        -> (floor key k t = None
            \Biconditional (\forall (a : A), Tree.Binary.Proposition.BelongsTo a (t \into Tree.Binary A)
              -> R k (key a))).
Proof.
  intros A K E R O key k t.
  match t with | Leaf | Node (l by IHl) x (r by IHr) h end by Tree.Avl.induction.
  - intro o.
    divide et impera.
    + quod est absurdum.
    + intro above.
      quod idem est.
  - intro o.
    match (order_decomposition key l x r h o) with | below rest end.
    match rest with | above rest' end.
    match rest' with | ol or end.
    simpl.
    match (k <=> (key x)) with | Less | Equal | Greater end |- c.
    + let proof kx := modus aequans (Ordered.Law.comparison.strict.specification k (key x)), c.
      divide et impera.
      * intros e a m.
        leibniz (Tree.Avl.Law.conversion.membership.case.recurrence a l x r h) in m.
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
            let proof facto := Ordered.transitivity k (key x) (key a) kx (above a mr).
            ipso facto.
      * intro every.
        lemma left
          : \forall (a : A), Tree.Binary.Proposition.BelongsTo a (l \into Tree.Binary A) -> R k (key a).
        {
          intros a m.
          ipso (every a (m \disj _)).
        }
        ipso (modus aequans (IHl ol), left).
    + let proof kx
        := modus aequans (Ordered.Law.comparison.equality.specification k (key x)), c.
      divide et impera.
      * quod est absurdum.
      * intro every.
        let proof g := every x (_ \disj ((refl x) \disj _)).
        leibniz (symm kx) in g.
        ex (Ordered.irreflexivity k g) quodlibet.
    + let proof xk
        := modus aequans
          (Ordered.Law.comparison.strict.transposition.specification k (key x)), c.
      divide et impera.
      * match (floor key k r) with | None | Some y end |- found;
          intro e; ex e quodlibet.
      * intro every.
        let proof g := every x (_ \disj ((refl x) \disj _)).
        ex (Order.Partial.Strict.Law.asymmetry k (key x) g xk) quodlibet.
Qed.

End absence. (* Tree.Avl.Law.floor.absence *)

(* Tree.Avl.Law.floor.specification *)
Theorem specification
  : \forall {A : \Universe} {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
    {O : Ordered.Ordered R}
      (key : A -> K) (k : K) (a : A) (t : Avl A),
        Proposition.Ordered R (map key t)
        -> (floor key k t = Some a
            \Biconditional Tree.Binary.Proposition.BelongsTo a (t \into Tree.Binary A)
                \Conjunction Closure.Reflexive R (key a) k
                \Conjunction (\forall (b : A),
                                Tree.Binary.Proposition.BelongsTo b (t \into Tree.Binary A)
                                -> R (key a) (key b) -> \neg Closure.Reflexive R (key b) k)).
Proof.
  intros A K E R O key k a t.
  match t with | Leaf | Node (l by IHl) x (r by IHr) h end by Tree.Avl.induction.
  - intro o.
    divide et impera.
    + quod est absurdum.
    + intro d.
      match d with | m rest end.
      ex m quodlibet.
  - intro o.
    match (order_decomposition key l x r h o) with | below rest end.
    match rest with | above rest' end.
    match rest' with | ol or end.
    simpl.
    match (k <=> (key x)) with | Less | Equal | Greater end |- c.
    + let proof kx := modus aequans (Ordered.Law.comparison.strict.specification k (key x)), c.
      divide et impera.
      * intro e.
        modus aequans (IHl ol), e |- found.
        match found with | ml rest2 end.
        match rest2 with | ak between end.
        lemma beyond
          : \forall (b : A),
              Tree.Binary.Proposition.BelongsTo b ((Tree.Avl.Node l x r h) \into Tree.Binary A)
              -> R (key a) (key b) -> \neg Closure.Reflexive R (key b) k.
        {
          intros b m g.
          leibniz (Tree.Avl.Law.conversion.membership.case.recurrence b l x r h) in m.
          match m with | mb | m' end.
          - ipso (between b mb g).
          - match m' with | same | mb end.
            + leibniz same in |- *.
              ipso (closure_exclusion k (key x) kx).
            + let proof kb := Ordered.transitivity k (key x) (key b) kx (above b mb).
              ipso (closure_exclusion k (key b) kb).
        }
        ipso ((ml \disj _) \conj (ak \conj beyond)).
      * intro d.
        match d with | m rest2 end.
        match rest2 with | ak between end.
        leibniz (Tree.Avl.Law.conversion.membership.case.recurrence a l x r h) in m.
        match m with | ml | m' end.
        --
          lemma inside
          : \forall (b : A),
              Tree.Binary.Proposition.BelongsTo b (l \into Tree.Binary A)
              -> R (key a) (key b) -> \neg Closure.Reflexive R (key b) k.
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
            ex (closure_exclusion k (key x) kx ak) quodlibet.
          ++
            let proof ka := Ordered.transitivity k (key x) (key a) kx (above a mr).
            ex (closure_exclusion k (key a) ka ak) quodlibet.
    + let proof kx
        := modus aequans (Ordered.Law.comparison.equality.specification k (key x)), c.
      lemma xk : Closure.Reflexive R (key x) k.
      {
        ipso (Closure.Reflexive.Same (symm kx)).
      }
      divide et impera.
      * intro e.
        let proof xa := Option.Law.some.injectivity e.
        leibniz (symm xa) in |- *.
        lemma beyond
          : \forall (b : A),
              Tree.Binary.Proposition.BelongsTo b ((Tree.Avl.Node l x r h) \into Tree.Binary A)
              -> R (key x) (key b) -> \neg Closure.Reflexive R (key b) k.
        {
          intros b m g.
          leibniz (symm kx) in g.
          ipso (closure_exclusion k (key b) g).
        }
        ipso ((_ \disj ((refl x) \disj _)) \conj (xk \conj beyond)).
      * intro d.
        match d with | m rest2 end.
        match rest2 with | ak between end.
        leibniz (Tree.Avl.Law.conversion.membership.case.recurrence a l x r h) in m.
        match m with | ml | m' end.
        -- ex (between x (_ \disj ((refl x) \disj _)) (below a ml) xk) quodlibet.
        --
          match m' with | same | mr end.
          ++
            leibniz same in |- *.
            quod idem est.
          ++
            leibniz kx in ak.
            ex (closure_exclusion (key x) (key a) (above a mr) ak) quodlibet.
    + let proof xk
        := modus aequans
          (Ordered.Law.comparison.strict.transposition.specification k (key x)), c.
      divide et impera.
      * match (floor key k r) with | None | Some y end |- found.
        --
          intro e.
          let proof xa := Option.Law.some.injectivity e.
          leibniz (symm xa) in |- *.
          modus aequans (floor.absence.specification key k r or), found |- higher.
          lemma beyond
            : \forall (b : A),
                Tree.Binary.Proposition.BelongsTo b ((Tree.Avl.Node l x r h) \into Tree.Binary A)
                -> R (key x) (key b) -> \neg Closure.Reflexive R (key b) k.
          {
            intros b m g.
            leibniz (Tree.Avl.Law.conversion.membership.case.recurrence b l x r h) in m.
            match m with | mb | m' end.
            - let proof bx := below b mb.
              ex (Order.Partial.Strict.Law.asymmetry (key b) (key x) bx g) quodlibet.
            - match m' with | same | mr end.
              + leibniz same in g.
                ex (Ordered.irreflexivity (key x) g) quodlibet.
              + ipso (closure_exclusion k (key b) (higher b mr)).
          }
          ipso ((_ \disj ((refl x) \disj _)) \conj ((Closure.Reflexive.Step xk) \conj beyond)).
        --
          intro e.
          modus aequans (IHr or), e |- inner.
          match inner with | mr rest2 end.
          match rest2 with | ak between end.
          lemma beyond
            : \forall (b : A),
                Tree.Binary.Proposition.BelongsTo b ((Tree.Avl.Node l x r h) \into Tree.Binary A)
                -> R (key a) (key b) -> \neg Closure.Reflexive R (key b) k.
          {
            intros b m g.
            leibniz (Tree.Avl.Law.conversion.membership.case.recurrence b l x r h) in m.
            match m with | mb | m' end.
            - let proof bx := below b mb.
              let proof xa := above a mr.
              let proof under := Ordered.transitivity (key b) (key x) (key a) bx xa.
              ex (Order.Partial.Strict.Law.asymmetry (key a) (key b) g under) quodlibet.
            - match m' with | same | mb end.
              + leibniz same in g.
                let proof xa := above a mr.
                ex (Order.Partial.Strict.Law.asymmetry (key a) (key x) g xa) quodlibet.
              + ipso (between b mb g).
          }
          ipso ((_ \disj (_ \disj mr)) \conj (ak \conj beyond)).
      * intro d.
        match d with | m rest2 end.
        match rest2 with | ak between end.
        leibniz (Tree.Avl.Law.conversion.membership.case.recurrence a l x r h) in m.
        match m with | ml | m' end.
        --
          let proof xk' := between x (_ \disj ((refl x) \disj _)) (below a ml).
          ex (xk' (Closure.Reflexive.Step xk)) quodlibet.
        --
          match m' with | same | mr end.
          ++
            leibniz same in between |- *.
            lemma higher
              : \forall (b : A), Tree.Binary.Proposition.BelongsTo b (r \into Tree.Binary A) -> R k (key b).
            {
              intros b mb.
              let proof n := between b (_ \disj (_ \disj mb)) (above b mb).
              ipso (closure_complement k (key b) n).
            }
            modus aequans (floor.absence.specification key k r or), higher |- none.
            leibniz none in |- *.
            quod idem est.
          ++
            lemma inside
            : \forall (b : A),
                Tree.Binary.Proposition.BelongsTo b (r \into Tree.Binary A)
                -> R (key a) (key b) -> \neg Closure.Reflexive R (key b) k.
            {
              intros b mb g.
              ipso (between b (_ \disj (_ \disj mb)) g).
            }
            modus aequans (IHr or), (mr \conj (ak \conj inside)) |- found.
            leibniz found in |- *.
            quod idem est.
Qed.

End floor. (* Tree.Avl.Law.floor *)

Module ceiling. (* Tree.Avl.Law.ceiling *)

Module absence. (* Tree.Avl.Law.ceiling.absence *)

(* Tree.Avl.Law.ceiling.absence.specification *)
Theorem specification
  : \forall {A : \Universe} {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
    {O : Ordered.Ordered R}
      (key : A -> K) (k : K) (t : Avl A),
        Proposition.Ordered R (map key t)
        -> (ceiling key k t = None
            \Biconditional (\forall (a : A), Tree.Binary.Proposition.BelongsTo a (t \into Tree.Binary A)
              -> R (key a) k)).
Proof.
  intros A K E R O key k t.
  match t with | Leaf | Node (l by IHl) x (r by IHr) h end by Tree.Avl.induction.
  - intro o.
    divide et impera.
    + quod est absurdum.
    + intro below.
      quod idem est.
  - intro o.
    match (order_decomposition key l x r h o) with | below rest end.
    match rest with | above rest' end.
    match rest' with | ol or end.
    simpl.
    match (k <=> (key x)) with | Less | Equal | Greater end |- c.
    + let proof kx := modus aequans (Ordered.Law.comparison.strict.specification k (key x)), c.
      divide et impera.
      * match (ceiling key k l) with | None | Some y end |- found;
          intro e; ex e quodlibet.
      * intro every.
        let proof g := every x (_ \disj ((refl x) \disj _)).
        ex (Order.Partial.Strict.Law.asymmetry k (key x) kx g) quodlibet.
    + let proof kx
        := modus aequans (Ordered.Law.comparison.equality.specification k (key x)), c.
      divide et impera.
      * quod est absurdum.
      * intro every.
        let proof g := every x (_ \disj ((refl x) \disj _)).
        leibniz (symm kx) in g.
        ex (Ordered.irreflexivity k g) quodlibet.
    + let proof xk
        := modus aequans
          (Ordered.Law.comparison.strict.transposition.specification k (key x)), c.
      divide et impera.
      * intros e a m.
        leibniz (Tree.Avl.Law.conversion.membership.case.recurrence a l x r h) in m.
        match m with | ml | m' end.
        --
          let proof facto := Ordered.transitivity (key a) (key x) k (below a ml) xk.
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
        lemma right
          : \forall (a : A), Tree.Binary.Proposition.BelongsTo a (r \into Tree.Binary A) -> R (key a) k.
        {
          intros a m.
          ipso (every a (_ \disj (_ \disj m))).
        }
        ipso (modus aequans (IHr or), right).
Qed.

End absence. (* Tree.Avl.Law.ceiling.absence *)

(* Tree.Avl.Law.ceiling.specification *)
Theorem specification
  : \forall {A : \Universe} {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
    {O : Ordered.Ordered R}
      (key : A -> K) (k : K) (a : A) (t : Avl A),
        Proposition.Ordered R (map key t)
        -> (ceiling key k t = Some a
            \Biconditional Tree.Binary.Proposition.BelongsTo a (t \into Tree.Binary A)
                \Conjunction Closure.Reflexive R k (key a)
                \Conjunction (\forall (b : A),
                                Tree.Binary.Proposition.BelongsTo b (t \into Tree.Binary A)
                                -> R (key b) (key a) -> \neg Closure.Reflexive R k (key b))).
Proof.
  intros A K E R O key k a t.
  match t with | Leaf | Node (l by IHl) x (r by IHr) h end by Tree.Avl.induction.
  - intro o.
    divide et impera.
    + quod est absurdum.
    + intro d.
      match d with | m rest end.
      ex m quodlibet.
  - intro o.
    match (order_decomposition key l x r h o) with | below rest end.
    match rest with | above rest' end.
    match rest' with | ol or end.
    simpl.
    match (k <=> (key x)) with | Less | Equal | Greater end |- c.
    + let proof kx := modus aequans (Ordered.Law.comparison.strict.specification k (key x)), c.
      divide et impera.
      * match (ceiling key k l) with | None | Some y end |- found.
        --
          intro e.
          let proof xa := Option.Law.some.injectivity e.
          leibniz (symm xa) in |- *.
          modus aequans (ceiling.absence.specification key k l ol), found |- lower.
          lemma beyond
            : \forall (b : A),
                Tree.Binary.Proposition.BelongsTo b ((Tree.Avl.Node l x r h) \into Tree.Binary A)
                -> R (key b) (key x) -> \neg Closure.Reflexive R k (key b).
          {
            intros b m g.
            leibniz (Tree.Avl.Law.conversion.membership.case.recurrence b l x r h) in m.
            match m with | mb | m' end.
            - ipso (closure_exclusion (key b) k (lower b mb)).
            - match m' with | same | mr end.
              + leibniz same in g.
                ex (Ordered.irreflexivity (key x) g) quodlibet.
              + let proof xb := above b mr.
                ex (Order.Partial.Strict.Law.asymmetry (key x) (key b) xb g) quodlibet.
          }
          ipso ((_ \disj ((refl x) \disj _)) \conj ((Closure.Reflexive.Step kx) \conj beyond)).
        --
          intro e.
          modus aequans (IHl ol), e |- inner.
          match inner with | ml rest2 end.
          match rest2 with | ak between end.
          lemma beyond
            : \forall (b : A),
                Tree.Binary.Proposition.BelongsTo b ((Tree.Avl.Node l x r h) \into Tree.Binary A)
                -> R (key b) (key a) -> \neg Closure.Reflexive R k (key b).
          {
            intros b m g.
            leibniz (Tree.Avl.Law.conversion.membership.case.recurrence b l x r h) in m.
            match m with | mb | m' end.
            - ipso (between b mb g).
            - match m' with | same | mb end.
              + leibniz same in g.
                let proof ax := below a ml.
                ex (Order.Partial.Strict.Law.asymmetry (key x) (key a) g ax) quodlibet.
              + let proof ax := below a ml.
                let proof xb := above b mb.
                let proof over := Ordered.transitivity (key a) (key x) (key b) ax xb.
                ex (Order.Partial.Strict.Law.asymmetry (key b) (key a) g over) quodlibet.
          }
          ipso ((ml \disj _) \conj (ak \conj beyond)).
      * intro d.
        match d with | m rest2 end.
        match rest2 with | ak between end.
        leibniz (Tree.Avl.Law.conversion.membership.case.recurrence a l x r h) in m.
        match m with | ml | m' end.
        --
          lemma inside
          : \forall (b : A),
              Tree.Binary.Proposition.BelongsTo b (l \into Tree.Binary A)
              -> R (key b) (key a) -> \neg Closure.Reflexive R k (key b).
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
            lemma lower
              : \forall (b : A), Tree.Binary.Proposition.BelongsTo b (l \into Tree.Binary A) -> R (key b) k.
            {
              intros b mb.
              let proof n := between b (mb \disj _) (below b mb).
              ipso (closure_complement (key b) k n).
            }
            modus aequans (ceiling.absence.specification key k l ol), lower |- none.
            leibniz none in |- *.
            quod idem est.
          ++
            let proof kx' := between x (_ \disj ((refl x) \disj _)) (above a mr).
            ex (kx' (Closure.Reflexive.Step kx)) quodlibet.
    + let proof kx
        := modus aequans (Ordered.Law.comparison.equality.specification k (key x)), c.
      lemma kx' : Closure.Reflexive R k (key x).
      {
        ipso (Closure.Reflexive.Same kx).
      }
      divide et impera.
      * intro e.
        let proof xa := Option.Law.some.injectivity e.
        leibniz (symm xa) in |- *.
        lemma beyond
          : \forall (b : A),
              Tree.Binary.Proposition.BelongsTo b ((Tree.Avl.Node l x r h) \into Tree.Binary A)
              -> R (key b) (key x) -> \neg Closure.Reflexive R k (key b).
        {
          intros b m g.
          leibniz (symm kx) in g.
          ipso (closure_exclusion (key b) k g).
        }
        ipso ((_ \disj ((refl x) \disj _)) \conj (kx' \conj beyond)).
      * intro d.
        match d with | m rest2 end.
        match rest2 with | ak between end.
        leibniz (Tree.Avl.Law.conversion.membership.case.recurrence a l x r h) in m.
        match m with | ml | m' end.
        --
          leibniz kx in ak.
          ex (closure_exclusion (key a) (key x) (below a ml) ak) quodlibet.
        --
          match m' with | same | mr end.
          ++
            leibniz same in |- *.
            quod idem est.
          ++ ex (between x (_ \disj ((refl x) \disj _)) (above a mr) kx') quodlibet.
    + let proof xk
        := modus aequans
          (Ordered.Law.comparison.strict.transposition.specification k (key x)), c.
      divide et impera.
      * intro e.
        modus aequans (IHr or), e |- inner.
        match inner with | mr rest2 end.
        match rest2 with | ak between end.
        lemma beyond
          : \forall (b : A),
              Tree.Binary.Proposition.BelongsTo b ((Tree.Avl.Node l x r h) \into Tree.Binary A)
              -> R (key b) (key a) -> \neg Closure.Reflexive R k (key b).
        {
          intros b m g.
          leibniz (Tree.Avl.Law.conversion.membership.case.recurrence b l x r h) in m.
          match m with | mb | m' end.
          - let proof bk := Ordered.transitivity (key b) (key x) k (below b mb) xk.
            ipso (closure_exclusion (key b) k bk).
          - match m' with | same | mb end.
            + leibniz same in |- *.
              ipso (closure_exclusion (key x) k xk).
            + ipso (between b mb g).
        }
        ipso ((_ \disj (_ \disj mr)) \conj (ak \conj beyond)).
      * intro d.
        match d with | m rest2 end.
        match rest2 with | ak between end.
        leibniz (Tree.Avl.Law.conversion.membership.case.recurrence a l x r h) in m.
        match m with | ml | m' end.
        --
          let proof ak' := Ordered.transitivity (key a) (key x) k (below a ml) xk.
          ex (closure_exclusion (key a) k ak' ak) quodlibet.
        --
          match m' with | same | mr end.
          ++
            leibniz same in ak.
            ex (closure_exclusion (key x) k xk ak) quodlibet.
          ++
            lemma inside
            : \forall (b : A),
                Tree.Binary.Proposition.BelongsTo b (r \into Tree.Binary A)
                -> R (key b) (key a) -> \neg Closure.Reflexive R k (key b).
            {
              intros b mb g.
              ipso (between b (_ \disj (_ \disj mb)) g).
            }
            let proof facto := modus aequans (IHr or), (mr \conj (ak \conj inside)).
            ipso facto.
Qed.

End ceiling. (* Tree.Avl.Law.ceiling *)

(* What holds of [f c] for every element [c] holds of every element of the
 * mapped tree.
 *)
(* Tree.Avl.Law.all_mapping *)
#[local]
Lemma all_mapping
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (P : B -> \Prop) (t : Avl A),
      (\forall (c : A), Tree.Binary.Proposition.BelongsTo c (t \into Tree.Binary A) -> P (f c))
      -> Tree.Binary.Proposition.All P ((map f t) \into Tree.Binary B).
Proof.
  intros A B f P t.
  match t with | Leaf | Node (l by IHl) b (r by IHr) h end by Tree.Avl.induction.
  - intro every.
    ipso \verum.
  - intro every.
    lemma left : \forall (c : A), Tree.Binary.Proposition.BelongsTo c (l \into Tree.Binary A) -> P (f c).
    {
      intros c m.
      ipso (every c (m \disj _)).
    }
    lemma right : \forall (c : A), Tree.Binary.Proposition.BelongsTo c (r \into Tree.Binary A) -> P (f c).
    {
      intros c m.
      ipso (every c (_ \disj (_ \disj m))).
    }
    let proof pb := every b (_ \disj ((refl b) \disj _)).
    ipso ((IHl left) \conj (pb \conj (IHr right))).
Qed.

Module splitting. (* Tree.Avl.Law.splitting *)

(* Tree.Avl.Law.splitting.below *)
Theorem below
  : \forall {A : \Universe} {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
    {O : Ordered.Ordered R}
      (key : A -> K) (k : K) (t : Avl A) (c : A),
        Proposition.Ordered R (map key t)
        -> (Tree.Binary.Proposition.BelongsTo c ((\pi_1 (split key k t)) \into Tree.Binary A)
            \Biconditional Tree.Binary.Proposition.BelongsTo c (t \into Tree.Binary A) \Conjunction R (key c) k).
Proof.
  intros A K E R O key k t c.
  match t with | Leaf | Node (l by IHl) x (r by IHr) h end by Tree.Avl.induction.
  - intro o.
    divide et impera.
    + quod est absurdum.
    + intro d.
      match d with | m g end.
      ex m quodlibet.
  - intro o.
    match (order_decomposition key l x r h o) with | below rest end.
    match rest with | above rest' end.
    match rest' with | ol or end.
    simpl.
    match (k <=> (key x)) with | Less | Equal | Greater end |- cmp.
    + let proof kx
        := modus aequans (Ordered.Law.comparison.strict.specification k (key x)), cmp.
      let proof ih := IHl ol.
      match (split key k l) with | introduction s1 rest2 end.
      match rest2 with | introduction mid s2 end.
      simpl ih |- *.
      divide et impera.
      * intro ms.
        modus aequans ih, ms |- d.
        match d with | ml g end.
        ipso ((ml \disj _) \conj g).
      * intro d.
        match d with | m g end.
        leibniz (Tree.Avl.Law.conversion.membership.case.recurrence c l x r h) in m.
        match m with | ml | m' end.
        -- ipso (modus aequans ih, (ml \conj g)).
        --
          match m' with | e | mr end.
          ++
            leibniz e in g.
            ex (Order.Partial.Strict.Law.asymmetry (key x) k g kx) quodlibet.
          ++
            let proof kc := Ordered.transitivity k (key x) (key c) kx (above c mr).
            ex (Order.Partial.Strict.Law.asymmetry (key c) k g kc) quodlibet.
    + let proof kx
        := modus aequans (Ordered.Law.comparison.equality.specification k (key x)), cmp.
      divide et impera.
      * intro ml.
        let proof cx := below c ml.
        leibniz (symm kx) in cx.
        ipso ((ml \disj _) \conj cx).
      * intro d.
        match d with | m g end.
        leibniz (Tree.Avl.Law.conversion.membership.case.recurrence c l x r h) in m.
        match m with | ml | m' end.
        -- ipso ml.
        --
          match m' with | e | mr end.
          ++
            leibniz
              -> e,
              -> kx
              in g.
            ex (Ordered.irreflexivity (key x) g) quodlibet.
          ++
            leibniz kx in g.
            ex (Order.Partial.Strict.Law.asymmetry (key c) (key x) g
              (above c mr)) quodlibet.
    + let proof xk
        := modus aequans
          (Ordered.Law.comparison.strict.transposition.specification k (key x)), cmp.
      let proof ih := IHr or.
      match (split key k r) with | introduction s1 rest2 end.
      match rest2 with | introduction mid s2 end.
      simpl ih |- *.
      let proof lm := linking.membership l x s1 c.
      divide et impera.
      * intro ml'.
        modus aequans lm, ml' |- d.
        leibniz (Tree.Avl.Law.conversion.membership.construction c l x s1) in d.
        match d with | ml | d' end.
        --
          let proof ck := Ordered.transitivity (key c) (key x) k (below c ml) xk.
          ipso ((ml \disj _) \conj ck).
        --
          match d' with | e | ms end.
          ++
            leibniz e in |- *.
            ipso ((_ \disj ((refl x) \disj _)) \conj xk).
          ++
            modus aequans ih, ms |- d''.
            match d'' with | mr g end.
            ipso ((_ \disj (_ \disj mr)) \conj g).
      * intro d.
        match d with | m g end.
        leibniz (Tree.Avl.Law.conversion.membership.case.recurrence c l x r h) in m.
        match m with | ml | m' end.
        -- ipso (Biconditional.Law.backward.elimination lm (ml \disj _)).
        --
          match m' with | e | mr end.
          ++
            let proof facto := Biconditional.Law.backward.elimination lm (_ \disj (e \disj _)).
            ipso facto.
          ++
            let proof ms := modus aequans ih, (mr \conj g).
            let proof facto := Biconditional.Law.backward.elimination lm (_ \disj (_ \disj ms)).
            ipso facto.
Qed.

(* Tree.Avl.Law.splitting.middle *)
Theorem middle
  : \forall {A : \Universe} {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
    {O : Ordered.Ordered R}
      (key : A -> K) (k : K) (t : Avl A) (b : A),
        Proposition.Ordered R (map key t)
        -> (\pi_1 (\pi_2 (split key k t)) = Some b
            \Biconditional Tree.Binary.Proposition.BelongsTo b (t \into Tree.Binary A) \Conjunction key b = k).
Proof.
  intros A K E R O key k t b.
  match t with | Leaf | Node (l by IHl) x (r by IHr) h end by Tree.Avl.induction.
  - intro o.
    divide et impera.
    + quod est absurdum.
    + intro d.
      match d with | m e end.
      ex m quodlibet.
  - intro o.
    match (order_decomposition key l x r h o) with | below rest end.
    match rest with | above rest' end.
    match rest' with | ol or end.
    simpl.
    match (k <=> (key x)) with | Less | Equal | Greater end |- cmp.
    + let proof kx
        := modus aequans (Ordered.Law.comparison.strict.specification k (key x)), cmp.
      let proof ih := IHl ol.
      match (split key k l) with | introduction s1 rest2 end.
      match rest2 with | introduction mid s2 end.
      simpl ih |- *.
      divide et impera.
      * intro e.
        modus aequans ih, e |- d.
        match d with | ml f end.
        ipso ((ml \disj _) \conj f).
      * intro d.
        match d with | m f end.
        leibniz (Tree.Avl.Law.conversion.membership.case.recurrence b l x r h) in m.
        match m with | ml | m' end.
        -- ipso (modus aequans ih, (ml \conj f)).
        --
          match m' with | e | mr end.
          ++
            leibniz e in f.
            leibniz f in kx.
            ex (Ordered.irreflexivity k kx) quodlibet.
          ++
            let proof xb := above b mr.
            leibniz f in xb.
            ex (Order.Partial.Strict.Law.asymmetry k (key x) kx xb) quodlibet.
    + let proof kx
        := modus aequans (Ordered.Law.comparison.equality.specification k (key x)), cmp.
      divide et impera.
      * intro e.
        let proof xb := Option.Law.some.injectivity e.
        leibniz (symm xb) in |- *.
        ipso ((_ \disj ((refl x) \disj _)) \conj (symm kx)).
      * intro d.
        match d with | m f end.
        leibniz (Tree.Avl.Law.conversion.membership.case.recurrence b l x r h) in m.
        match m with | ml | m' end.
        --
          let proof bx := &below b ml.
          leibniz
            -> f,
            -> kx
            in bx.
          ex (Ordered.irreflexivity (key x) bx) quodlibet.
        --
          match m' with | e | mr end.
          ++
            leibniz e in |- *.
            quod idem est.
          ++
            let proof xb := above b mr.
            leibniz
              -> f,
              -> kx
              in xb.
            ex (Ordered.irreflexivity (key x) xb) quodlibet.
    + let proof xk
        := modus aequans
          (Ordered.Law.comparison.strict.transposition.specification k (key x)), cmp.
      let proof ih := IHr or.
      match (split key k r) with | introduction s1 rest2 end.
      match rest2 with | introduction mid s2 end.
      simpl ih |- *.
      divide et impera.
      * intro e.
        modus aequans ih, e |- d.
        match d with | mr f end.
        ipso ((_ \disj (_ \disj mr)) \conj f).
      * intro d.
        match d with | m f end.
        leibniz (Tree.Avl.Law.conversion.membership.case.recurrence b l x r h) in m.
        match m with | ml | m' end.
        --
          let proof bx := &below b ml.
          leibniz f in bx.
          ex (Order.Partial.Strict.Law.asymmetry k (key x) bx xk) quodlibet.
        --
          match m' with | e | mr end.
          ++
            leibniz e in f.
            leibniz f in xk.
            ex (Ordered.irreflexivity k xk) quodlibet.
          ++ ipso (modus aequans ih, (mr \conj f)).
Qed.

(* Tree.Avl.Law.splitting.above *)
Theorem above
  : \forall {A : \Universe} {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
    {O : Ordered.Ordered R}
      (key : A -> K) (k : K) (t : Avl A) (c : A),
        Proposition.Ordered R (map key t)
        -> (Tree.Binary.Proposition.BelongsTo c ((\pi_2 (\pi_2 (split key k t))) \into Tree.Binary A)
            \Biconditional Tree.Binary.Proposition.BelongsTo c (t \into Tree.Binary A) \Conjunction R k (key c)).
Proof.
  intros A K E R O key k t c.
  match t with | Leaf | Node (l by IHl) x (r by IHr) h end by Tree.Avl.induction.
  - intro o.
    divide et impera.
    + quod est absurdum.
    + intro d.
      match d with | m g end.
      ex m quodlibet.
  - intro o.
    match (order_decomposition key l x r h o) with | below rest end.
    match rest with | above rest' end.
    match rest' with | ol or end.
    simpl.
    match (k <=> (key x)) with | Less | Equal | Greater end |- cmp.
    + let proof kx
        := modus aequans (Ordered.Law.comparison.strict.specification k (key x)), cmp.
      let proof ih := IHl ol.
      match (split key k l) with | introduction s1 rest2 end.
      match rest2 with | introduction mid s2 end.
      simpl ih |- *.
      let proof lm := linking.membership s2 x r c.
      divide et impera.
      * intro ml'.
        modus aequans lm, ml' |- d.
        leibniz (Tree.Avl.Law.conversion.membership.construction c s2 x r) in d.
        match d with | ms | d' end.
        --
          modus aequans ih, ms |- d''.
          match d'' with | ml g end.
          ipso ((ml \disj _) \conj g).
        --
          match d' with | e | mr end.
          ++
            leibniz e in |- *.
            ipso ((_ \disj ((refl x) \disj _)) \conj kx).
          ++
            let proof kc := Ordered.transitivity k (key x) (key c) kx (above c mr).
            ipso ((_ \disj (_ \disj mr)) \conj kc).
      * intro d.
        match d with | m g end.
        leibniz (Tree.Avl.Law.conversion.membership.case.recurrence c l x r h) in m.
        match m with | ml | m' end.
        --
          let proof ms := modus aequans ih, (ml \conj g).
          ipso (Biconditional.Law.backward.elimination lm (ms \disj _)).
        --
          match m' with | e | mr end.
          ++
            let proof facto := Biconditional.Law.backward.elimination lm (_ \disj (e \disj _)).
            ipso facto.
          ++
            let proof facto
              := Biconditional.Law.backward.elimination lm (_ \disj (_ \disj mr)).
            ipso facto.
    + let proof kx
        := modus aequans (Ordered.Law.comparison.equality.specification k (key x)), cmp.
      divide et impera.
      * intro mr.
        let proof xc := above c mr.
        leibniz (symm kx) in xc.
        ipso ((_ \disj (_ \disj mr)) \conj xc).
      * intro d.
        match d with | m g end.
        leibniz (Tree.Avl.Law.conversion.membership.case.recurrence c l x r h) in m.
        match m with | ml | m' end.
        --
          leibniz kx in g.
          ex (Order.Partial.Strict.Law.asymmetry (key c) (key x) (&below c ml) g) quodlibet.
        --
          match m' with | e | mr end.
          ++
            leibniz
              -> e,
              -> kx
              in g.
            ex (Ordered.irreflexivity (key x) g) quodlibet.
          ++ ipso mr.
    + let proof xk
        := modus aequans
          (Ordered.Law.comparison.strict.transposition.specification k (key x)), cmp.
      let proof ih := IHr or.
      match (split key k r) with | introduction s1 rest2 end.
      match rest2 with | introduction mid s2 end.
      simpl ih |- *.
      divide et impera.
      * intro ms.
        modus aequans ih, ms |- d.
        match d with | mr g end.
        ipso ((_ \disj (_ \disj mr)) \conj g).
      * intro d.
        match d with | m g end.
        leibniz (Tree.Avl.Law.conversion.membership.case.recurrence c l x r h) in m.
        match m with | ml | m' end.
        --
          let proof ck := Ordered.transitivity (key c) (key x) k (&below c ml) xk.
          ex (Order.Partial.Strict.Law.asymmetry (key c) k ck g) quodlibet.
        --
          match m' with | e | mr end.
          ++
            leibniz e in g.
            ex (Order.Partial.Strict.Law.asymmetry (key x) k xk g) quodlibet.
          ++ ipso (modus aequans ih, (mr \conj g)).
Qed.

Module preservation. (* Tree.Avl.Law.splitting.preservation *)

(* Tree.Avl.Law.splitting.preservation.measurement *)
Theorem measurement
  : \forall {A : \Universe} {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
    {O : Ordered.Ordered R}
      (key : A -> K) (k : K)
      (t : Avl A),
      Proposition.Measured t
      -> Proposition.Measured (\pi_1 (split key k t))
        \Conjunction Proposition.Measured (\pi_2 (\pi_2 (split key k t))).
Proof.
  intros A K E R O key k t.
  match t with | Leaf | Node (l by IHl) x (r by IHr) h end by Tree.Avl.induction.
  - intro mt.
    ipso (\verum \conj \verum).
  - intro mt.
    simpl mt.
    match mt with | mh rest end.
    match rest with | ml mr end.
    simpl.
    match (k <=> (key x)) with | Less | Equal | Greater end.
    + let proof ih := IHl ml.
      match (split key k l) with | introduction s1 rest2 end.
      match rest2 with | introduction mid s2 end.
      simpl ih |- *.
      match ih with | m1 m2 end.
      ipso (m1 \conj (linking.preservation.measurement s2 x r m2 mr)).
    + conj ml, mr.
    + let proof ih := IHr mr.
      match (split key k r) with | introduction s1 rest2 end.
      match rest2 with | introduction mid s2 end.
      simpl ih |- *.
      match ih with | m1 m2 end.
      ipso ((linking.preservation.measurement l x s1 ml m1) \conj m2).
Qed.

(* Tree.Avl.Law.splitting.preservation.balance *)
Theorem balance
  : \forall {A : \Universe} {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
    {O : Ordered.Ordered R}
      (key : A -> K) (k : K)
      (t : Avl A),
      Proposition.Measured t -> Proposition.Balanced t
      -> Proposition.Balanced (\pi_1 (split key k t))
        \Conjunction Proposition.Balanced (\pi_2 (\pi_2 (split key k t))).
Proof.
  intros A K E R O key k t.
  match t with | Leaf | Node (l by IHl) x (r by IHr) h end by Tree.Avl.induction.
  - intros mt bt.
    ipso (\verum \conj \verum).
  - intros mt bt.
    simpl mt, bt.
    match mt with | mh rest end.
    match rest with | ml mr end.
    match bt with | rel rest' end.
    match rest' with | bl br end.
    simpl.
    match (k <=> (key x)) with | Less | Equal | Greater end.
    + let proof ih := IHl ml bl.
      let proof ms := splitting.preservation.measurement key k l ml.
      match (split key k l) with | introduction s1 rest2 end.
      match rest2 with | introduction mid s2 end.
      simpl ih, ms |- *.
      match ih with | b1 b2 end.
      match ms with | m1 m2 end.
      let proof facto := b1 \conj (linking.preservation.balance s2 x r m2 mr b2 br).
      ipso facto.
    + conj bl, br.
    + let proof ih := IHr mr br.
      let proof ms := splitting.preservation.measurement key k r mr.
      match (split key k r) with | introduction s1 rest2 end.
      match rest2 with | introduction mid s2 end.
      simpl ih, ms |- *.
      match ih with | b1 b2 end.
      match ms with | m1 m2 end.
      let proof facto := (linking.preservation.balance l x s1 ml m1 bl b1) \conj b2.
      ipso facto.
Qed.

(* Tree.Avl.Law.splitting.preservation.order *)
Theorem order
  : \forall {A : \Universe} {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
    {O : Ordered.Ordered R}
      (key : A -> K) (k : K) (t : Avl A),
        Proposition.Ordered R (map key t)
        -> Proposition.Ordered R (map key (\pi_1 (split key k t)))
          \Conjunction Proposition.Ordered R (map key (\pi_2 (\pi_2 (split key k t)))).
Proof.
  intros A K E R O key k t.
  let proof transitive
    : \forall (x : K) (y : K) (z : K), R x y -> R y z -> R x z
    := Ordered.transitivity.
  match t with | Leaf | Node (l by IHl) x (r by IHr) h end by Tree.Avl.induction.
  - intro o.
    ipso (\verum \conj \verum).
  - intro o.
    match (order_decomposition key l x r h o) with | below rest end.
    match rest with | above rest' end.
    match rest' with | ol or end.
    simpl.
    match (k <=> (key x)) with | Less | Equal | Greater end.
    + let proof ih := IHl ol.
      lemma sub
        : \forall (c : A),
            Tree.Binary.Proposition.BelongsTo c ((\pi_2 (\pi_2 (split key k l))) \into Tree.Binary A)
            -> Tree.Binary.Proposition.BelongsTo c (l \into Tree.Binary A).
      {
        intros c m.
        modus aequans (splitting.above key k l c ol), m |- d.
        match d with | ml g end.
        ipso ml.
      }
      match (split key k l) with | introduction s1 rest2 end.
      match rest2 with | introduction mid s2 end.
      simpl ih, sub |- *.
      match ih with | o1 o2 end.
      leibniz (mapping.commutation.linking key s2 x r) in |- *.
      let proof left
        := all_mapping key (\fun (y : K) . R y (key x)) s2
            (\fun (c : A) (m : Tree.Binary.Proposition.BelongsTo c (s2 \into Tree.Binary A)) .
              &below c (sub c m)).
      let proof right := all_mapping key (\fun (y : K) . R (key x) y) r &above.
      let proof joined
        := linking.preservation.order
            transitive (map key s2) (key x) (map key r)
            (left \conj (right \conj (o2 \conj or))).
      conj o1, joined.
    + conj ol, or.
    + let proof ih := IHr or.
      lemma sub
        : \forall (c : A),
            Tree.Binary.Proposition.BelongsTo c ((\pi_1 (split key k r)) \into Tree.Binary A)
            -> Tree.Binary.Proposition.BelongsTo c (r \into Tree.Binary A).
      {
        intros c m.
        modus aequans (splitting.below key k r c or), m |- d.
        match d with | mr g end.
        ipso mr.
      }
      match (split key k r) with | introduction s1 rest2 end.
      match rest2 with | introduction mid s2 end.
      simpl ih, sub |- *.
      match ih with | o1 o2 end.
      leibniz (mapping.commutation.linking key l x s1) in |- *.
      let proof left := all_mapping key (\fun (y : K) . R y (key x)) l &below.
      let proof right
        := all_mapping key (\fun (y : K) . R (key x) y) s1
            (\fun (c : A) (m : Tree.Binary.Proposition.BelongsTo c (s1 \into Tree.Binary A)) .
              &above c (sub c m)).
      let proof joined
        := linking.preservation.order
            transitive (map key l) (key x) (map key s1)
            (left \conj (right \conj (ol \conj o1))).
      conj joined, o2.
Qed.

End preservation. (* Tree.Avl.Law.splitting.preservation *)

End splitting. (* Tree.Avl.Law.splitting *)

Module iteration. (* Tree.Avl.Law.iteration *)

(* Tree.Avl.Law.iteration.specification *)
Theorem specification
  : \forall {A : \Universe} (t : Avl A),
      List.collect (Iterable.seed t)
      = t \into Tree.Binary A \into \List[A].
Proof.
  intros A t.
  let proof facto
    := List.Law.collecting.identity (t \into Tree.Binary A \into \List[A]).
  ipso facto.
Qed.

End iteration. (* Tree.Avl.Law.iteration *)

End Law. (* Tree.Avl.Law *)

(* A tree tells its values apart when its elements do. *)
#[export]
Instance Avl_comparable
  : \forall {A : \Universe} {C : Comparable A}, Comparable (Avl A) :=
  \fun (A : \Universe) (C : Comparable A) .
    ({| Setoid.Decidable.equal_to := equal_to (==)
      ; Setoid.Decidable.reflection := Tree.Avl.Law.equality.reflection |}).

#[export]
Instance Avl_hash
  : \forall {A : \Universe} {X : Hash A}, Hash (Avl A) :=
  \fun (A : \Universe) (X : Hash A) .
    ({| Hash.absorb
      := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb Hash.absorb |}).

End Avl. (* Tree.Avl *)

#[export]
Abbreviation Avl := Avl.T.

End Tree. (* Tree *)

#[export]
Existing Instance Tree.Avl.Tree_Avl_into_tree.

#[export]
Existing Instance Tree.Avl.Avl_comparable.

#[export]
Existing Instance Tree.Avl.Avl_hash.

#[export]
Existing Instance Tree.Avl.Tree_Avl_iterable.

#[export]
Instance Tree_Avl_sized
  : \forall {A : \Universe}, Sized (Tree.Avl A) :=
  \fun (A : \Universe) .
    ({| Sized.cardinality :=
          \fun (t : Tree.Avl A) . \cardinality (t \into Tree.Binary A) |}).

#[export]
Existing Instance Tree.Avl.Tree_Avl_membership.
