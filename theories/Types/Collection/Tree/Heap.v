(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Tactic.EX_FALSO_QUODLIBET.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Former.Assert.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Number.Nat0.Fast.
From Principia Require Import Types.Typeclass.Add.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Increment.
From Principia Require Import Types.Typeclass.Into.
From Principia Require Import Types.Typeclass.Iterable.
From Principia Require Import Types.Typeclass.Membership.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Sized.

#[local]
Unset Elimination Schemes.

Module Tree. (* Tree *)

(* A leftist heap is a binary tree that stores at each node its rank, the
 * length of its rightmost path, and keeps that path the shortest, so that a
 * merge walks a short path.
 *)
Module Heap. (* Tree.Heap *)

(* A node holds its left subtree, its element, its right subtree, and last
 * its rank.
 *)
(* Tree.Heap.T *)
Inductive T (A : \Universe) : \Universe :=
  | Leaf : T A
  | Node : T A -> A -> T A -> \Nat0.Fast -> T A.

#[global]
Arguments Leaf {A}.
#[global]
Arguments Node {A} l a r k.

#[export]
Abbreviation Heap := T.

#[local]
Open Scope principia_nat0_fast_scope.
#[local]
Open Scope principia_list_scope.

(* The eliminator that [match ... by] takes, written out. *)
(* Tree.Heap.induction *)
Definition induction
  : \forall (A : \Universe) (P : Heap A -> \Prop),
      P Leaf ->
      (\forall (l : Heap A), P l ->
        \forall (a : A) (r : Heap A), P r -> \forall (k : \Nat0.Fast), P (Node l a r k)) ->
      (\forall (h : Heap A), P h)
  := \fun (A : \Universe) (P : Heap A -> \Prop) (base : P Leaf)
      (step : \forall (l : Heap A), P l ->
        \forall (a : A) (r : Heap A), P r -> \forall (k : \Nat0.Fast), P (Node l a r k)) .
      fix go (h : Heap A) : P h :=
        match h with
        | Leaf         => base
        | Node l a r k => step l (go l) a r (go r) k
        end.

(* The stored rank, read in one step; a leaf has rank zero. *)
(* Tree.Heap.rank *)
(* [\forall {A : \Universe}, Heap A -> \Nat0.Fast] *)
Definition rank := \fun {A : \Universe} (h : Heap A) .
  match h with
  | Tree.Heap.Leaf         => Nat0.Fast.Zero
  | Tree.Heap.Node _ _ _ k => k
  end.

(* A node over [l] and [r] that puts the subtree of higher rank on the left. *)
(* Tree.Heap.node *)
(* [\forall {A : \Universe}, Heap A -> A -> Heap A -> Heap A] *)
Definition node := \fun {A : \Universe} (l : Heap A) (a : A) (r : Heap A) .
  match ((rank l) <=> (rank r)) with
  | Comparison.Less    => Tree.Heap.Node r a l (\increment rank l)
  | Comparison.Equal   => Tree.Heap.Node l a r (\increment rank r)
  | Comparison.Greater => Tree.Heap.Node l a r (\increment rank r)
  end.

(* The element at the root, and [None] on a leaf. *)
(* Tree.Heap.peek *)
(* [\forall {A : \Universe}, Heap A -> Option A] *)
Definition peek := \fun {A : \Universe} (h : Heap A) .
  match h with
  | Tree.Heap.Leaf         => None
  | Tree.Heap.Node _ a _ _ => Some a
  end.

(* The elements in in-order traversal, which a heap does not keep sorted: the
 * left subtree, the node's own, then the right subtree.
 *)
#[export]
Instance Tree_Heap_into_list
  : \forall {A : \Universe}, Heap A \Into \List[A] :=
  \fun (A : \Universe) .
    ({| Into.into :=
        \fun (h : Heap A) .
          (fix go (h : Heap A) (acc : \List[A]) (k : \List[A] -> \List[A]) : \List[A] :=
            match h with
            | Leaf         => k acc
            | Node l a r _ => go r acc (\fun (ys : \List[A]) . go l (a :: ys) k)
            end)
            h [] (\identity) |}).

Module Proposition. (* Tree.Heap.Proposition *)

(* [a] is an element of [h], read on the list of its elements. *)
(* Tree.Heap.Proposition.BelongsTo *)
(* [\forall {A : \Universe}, A -> Heap A -> \Prop] *)
Definition BelongsTo :=
  \fun {A : \Universe} (a : A) (h : Heap A) .
    List.Proposition.BelongsTo a (h \into \List[A]).

#[global]
Arguments BelongsTo : simpl never.

(* Tree.Heap.Proposition.All *)
(* [\forall {A : \Universe}, (A -> \Prop) -> Heap A -> \Prop] *)
Fixpoint All {A : \Universe} (P : A -> \Prop) (h : Heap A) : \Prop :=
  match h with
  | Leaf         => \Verum
  | Node l a r _ => All P l \Conjunction P a \Conjunction All P r
  end.

(* The leftist property: each stored rank is one above the right subtree's,
 * and no right subtree has a higher rank than its left sibling.
 *)
(* Tree.Heap.Proposition.Ranked *)
(* [\forall {A : \Universe}, Heap A -> \Prop] *)
Fixpoint Ranked {A : \Universe} (h : Heap A) : \Prop :=
  match h with
  | Leaf         => \Verum
  | Node l _ r k =>
      k = (\increment rank r) \Conjunction rank r <= rank l \Conjunction Ranked l
        \Conjunction Ranked r
  end.

End Proposition. (* Tree.Heap.Proposition *)

(* Whether [a] is an element of [h], read on the list of its elements. *)
(* Tree.Heap.belongs_to *)
(* [\forall {A : \Universe} {C : Comparable A}, A -> Heap A -> \Bool] *)
Definition belongs_to := \fun {A : \Universe} {C : Comparable A} (a : A) (h : Heap A) .
  (a \belongs_to (h \into \List[A])).

#[export]
Instance Tree_Heap_membership
  : \forall {A : \Universe} {C : Comparable A}, Membership (Heap A) A :=
  \fun (A : \Universe) (C : Comparable A) .
    ({| Membership.belongs_to := @belongs_to A C |}).

(* A heap walks as the list of its elements as the tree holds them. *)
#[export]
Instance Tree_Heap_iterable
  : \forall {A : \Universe}, Iterable (Heap A) A :=
  \fun (A : \Universe) .
    ({| Iterable.State := \List[A]
      ; Iterable.seed := \fun (h : Heap A) . h \into \List[A]
      ; Iterable.iterator :=
          {| Iterator.curr := \fun (l : \List[A]) . List.head l
           ; Iterator.next := \fun (l : \List[A]) . List.pop l
           ; Iterator.wf   := List.wf |} |}).

Module Law. (* Tree.Heap.Law *)

Module quantification. (* Tree.Heap.Law.quantification *)

Module all. (* Tree.Heap.Law.quantification.all *)

(* Tree.Heap.Law.quantification.all.monotonicity *)
Theorem monotonicity
  : \forall {A : \Universe} {P : A -> \Prop} {Q : A -> \Prop} {h : Heap A},
      (\forall (a : A), P a -> Q a) -> Proposition.All P h -> Proposition.All Q h.
Proof.
  intros A P Q h weaker.
  match h with | Leaf | Node (l by IHl) a (r by IHr) k end by Tree.Heap.induction.
  - ut supra.
  - intro p.
    let proof p0 := simpl p.
    match p0 with | pl p1 end.
    match p1 with | pa pr end.
    simpl.
    ipso ((IHl pl) \conj ((weaker a pa) \conj (IHr pr))).
Qed.

End all. (* Tree.Heap.Law.quantification.all *)

End quantification. (* Tree.Heap.Law.quantification *)

Module conversion. (* Tree.Heap.Law.conversion *)

(* The loop of the conversion into [\List] puts the list the conversion gives before [acc]
 * and hands it to its continuation.
 *)
#[local]
Lemma loop
  : \forall {A : \Universe} (h : Heap A) (acc : \List[A]) (k : \List[A] -> \List[A]),
      (fix go (h : Heap A) (acc : \List[A]) (k : \List[A] -> \List[A]) : \List[A] :=
        match h with
        | Leaf => k acc
        | Node l a r _ => go r acc (\fun (ys : \List[A]) . go l (a :: ys) k)
        end)
        h acc k
      = k ((h \into \List[A]) ++ acc).
Proof.
  intros A h.
  match h with | Leaf | Node (l by IHl) a (r by IHr) n end by Tree.Heap.induction;
    intros acc k; try? [quod idem est].
  lemma text
    : (Node l a r n) \into \List[A]
      = (l \into \List[A]) ++ a :: ((r \into \List[A]) ++ []).
  {
    ipso (trans (IHr _ _), (IHl _ _)).
  }
  leibniz (List.Law.concatenation.right.identity (r \into \List[A])) in text.
  leibniz text in |- *.
  leibniz
    -> (List.Law.concatenation.associativity (l \into \List[A])
          (a :: (r \into \List[A])) acc),
    -> (List.Law.concatenation.case.recurrence a (r \into \List[A]) acc)
    in |- *.
  ipso (trans (IHr _ _), (IHl _ _)).
Qed.

Module into. (* Tree.Heap.Law.conversion.into *)

Module list. (* Tree.Heap.Law.conversion.into.list *)

Module case. (* Tree.Heap.Law.conversion.into.list.case *)

(* Tree.Heap.Law.conversion.into.list.case.base *)
Theorem base : \forall {A : \Universe}, (@Leaf A) \into \List[A] = [].
Proof.
  intro A.
  quod idem est.
Qed.

(* Tree.Heap.Law.conversion.into.list.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (l : Heap A) (a : A) (r : Heap A) (n : \Nat0.Fast),
      (Node l a r n) \into \List[A] = (l \into \List[A]) ++ a :: (r \into \List[A]).
Proof.
  intros A l a r n.
  lemma facto
    : (Node l a r n) \into \List[A]
      = (l \into \List[A]) ++ a :: ((r \into \List[A]) ++ []).
  {
    ipso (trans (conversion.loop r _ _), (conversion.loop l _ _)).
  }
  leibniz (List.Law.concatenation.right.identity (r \into \List[A])) in facto.
  ipso facto.
Qed.

End case. (* Tree.Heap.Law.conversion.into.list.case *)

End list. (* Tree.Heap.Law.conversion.into.list *)

End into. (* Tree.Heap.Law.conversion.into *)

(* Tree.Heap.Law.conversion.counting *)
Theorem counting
  : \forall {A : \Universe} (p : A -> \Bool) (l : Heap A) (a : A) (r : Heap A) (k : \Nat0.Fast),
      List.count p ((Node l a r k) \into \List[A])
      = List.count p (l \into \List[A])
        \add (List.count p (a :: []) \add List.count p (r \into \List[A])).
Proof.
  intros A p l a r k.
  let proof e
    : (Node l a r k) \into \List[A]
                  = (l \into \List[A]) ++ (a :: []) ++ (r \into \List[A])
    := conversion.into.list.case.recurrence l a r k.
  leibniz e in |- *.
  leibniz (List.Law.counting.additivity.over.concatenation
            p (l \into \List[A]) ((a :: []) ++ (r \into \List[A]))) in |- *.
  leibniz (List.Law.counting.additivity.over.concatenation
            p (a :: []) (r \into \List[A])) in |- *.
  quod idem est.
Qed.

End conversion. (* Tree.Heap.Law.conversion *)

Module membership. (* Tree.Heap.Law.membership *)

(* Tree.Heap.Law.membership.specification *)
Theorem specification
  : \forall {A : \Universe} (a : A) (h : Heap A),
      Proposition.BelongsTo a h \Biconditional List.Proposition.BelongsTo a (h \into \List[A]).
Proof.
  intros A a h.
  ipso (Biconditional.Law.reflexivity _).
Qed.

(* Tree.Heap.Law.membership.reflection *)
Theorem reflection
  : \forall {A : \Universe} {C : Comparable A} (a : A) (h : Heap A),
      Assert (a \belongs_to h) \Biconditional Proposition.BelongsTo a h.
Proof.
  intros A C a h.
  unfold (_ \belongs_to _) in |- *.
  simpl.
  unfold belongs_to in |- *.
  ipso (List.Law.membership.reflection a (h \into \List[A])).
Qed.

End membership. (* Tree.Heap.Law.membership *)

(* A law of [Nat0] stated for [Nat0.Fast], which the proofs below share. *)
(* Tree.Heap.Law.addition_left_commutativity *)
#[local]
Lemma addition_left_commutativity
  : \forall (x : \Nat0.Fast) (y : \Nat0.Fast) (z : \Nat0.Fast),
      x \add (y \add z) = y \add (x \add z).
Proof.
  intros x y z.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
  ipso (Nat0.Law.addition.left.commutativity _ _ _).
Qed.

Module construction. (* Tree.Heap.Law.construction *)

(* Tree.Heap.Law.construction.quantification *)
Theorem quantification
  : \forall {A : \Universe} (P : A -> \Prop) (l : Heap A) (a : A) (r : Heap A),
      Proposition.All P l -> P a -> Proposition.All P r -> Proposition.All P (node l a r).
Proof.
  intros A P l a r pl pa pr.
  unfold node in |- *.
  match ((rank l) <=> (rank r)) with | Less | Equal | Greater end.
  - simpl.
    ipso (pr \conj (pa \conj pl)).
  - simpl.
    ipso (pl \conj (pa \conj pr)).
  - simpl.
    ipso (pl \conj (pa \conj pr)).
Qed.

(* Tree.Heap.Law.construction.counting *)
Theorem counting
  : \forall {A : \Universe} (p : A -> \Bool) (l : Heap A) (a : A) (r : Heap A),
      List.count p ((node l a r) \into \List[A])
      = List.count p (l \into \List[A])
        \add (List.count p (a :: []) \add List.count p (r \into \List[A])).
Proof.
  intros A p l a r.
  unfold node in |- *.
  match ((rank l) <=> (rank r)) with | Less | Equal | Greater end;
    try? [ipso (conversion.counting p l a r (\increment rank r))].
  leibniz (conversion.counting p r a l (\increment rank l)) in |- *.
  leibniz
    (Nat0.Fast.Law.addition.commutativity
      (List.count p (a :: [])) (List.count p (l \into \List[A])))
    in |- *.
  leibniz
    (addition_left_commutativity
      (List.count p (r \into \List[A]))
      (List.count p (l \into \List[A]))
      (List.count p (a :: [])))
    in |- *.
  leibniz
    (Nat0.Fast.Law.addition.commutativity
      (List.count p (r \into \List[A])) (List.count p (a :: [])))
    in |- *.
  quod idem est.
Qed.

(* Tree.Heap.Law.construction.rank *)
Theorem rank
  : \forall {A : \Universe} (l : Heap A) (a : A) (r : Heap A),
      Proposition.Ranked l -> Proposition.Ranked r -> Proposition.Ranked (node l a r).
Proof.
  intros A l a r rl rr.
  unfold node in |- *.
  match ((rank l) <=> (rank r)) with | Less | Equal | Greater end |- c.
  - modus aequans (Ordered.Law.comparison.strict.specification (rank l) (rank r)), c |- lt.
    simpl.
    ipso ((refl _) \conj ((Closure.Reflexive.Step lt) \conj (rr \conj rl))).
  - modus aequans (Ordered.Law.comparison.equality.specification (rank l) (rank r)), c |- e.
    simpl.
    ipso ((refl _) \conj ((Closure.Reflexive.Same (symm e)) \conj (rl \conj rr))).
  - let proof t := Ordered.Law.comparison.antisymmetry (rank r) (rank l).
    leibniz c in t.
    simpl t.
    modus aequans (Ordered.Law.comparison.strict.specification (rank r) (rank l)), t |- lt.
    simpl.
    ipso ((refl _) \conj ((Closure.Reflexive.Step lt) \conj (rl \conj rr))).
Qed.

End construction. (* Tree.Heap.Law.construction *)

Module iteration. (* Tree.Heap.Law.iteration *)

(* Tree.Heap.Law.iteration.specification *)
Theorem specification
  : \forall {A : \Universe} (h : Heap A),
      List.collect (Iterable.seed h) = h \into \List[A].
Proof.
  intros A h.
  ipso (List.Law.collecting.identity (h \into \List[A])).
Qed.

End iteration. (* Tree.Heap.Law.iteration *)

End Law. (* Tree.Heap.Law *)

(* The heap whose root may come first under [ordering], so that [peek] is the least element. *)
Module Min. (* Tree.Heap.Min *)

Module Proposition. (* Tree.Heap.Min.Proposition *)

Module Ordered. (* Tree.Heap.Min.Proposition.Ordered *)

(* Heap order: each element may come before every element below it. *)
(* Tree.Heap.Min.Proposition.Ordered.Under *)
(* [\forall {A : \Universe}, (A -> A -> \Bool) -> Heap A -> \Prop] *)
Fixpoint Under {A : \Universe} (ordering : A -> A -> \Bool) (h : Heap A) : \Prop :=
  match h with
  | Leaf         => \Verum
  | Node l a r _ =>
      Heap.Proposition.All (\fun (b : A) . ordering a b = true) l
      \Conjunction Heap.Proposition.All (\fun (b : A) . ordering a b = true) r
      \Conjunction Under ordering l
      \Conjunction Under ordering r
  end.

End Ordered. (* Tree.Heap.Min.Proposition.Ordered *)

(* Heap order by the order of the elements. *)
(* Tree.Heap.Min.Proposition.Ordered *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> Heap A -> \Prop]
 *)
Definition Ordered
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (h : Heap A) .
  Proposition.Ordered.Under (\precedes_or_equal_to) h.

End Proposition. (* Tree.Heap.Min.Proposition *)

Module merge. (* Tree.Heap.Min.merge *)

(* [under] walks down the right paths of both heaps and takes, at each step,
 * the root that may come first; the inner [fix] recurses on the second
 * heap alone.
 *)
(* Tree.Heap.Min.merge.under *)
(* [\forall {A : \Universe}, (A -> A -> \Bool) -> Heap A -> Heap A -> Heap A] *)
Definition under := \fun {A : \Universe} (ordering : A -> A -> \Bool) (h1 : Heap A) (h2 : Heap A) .
  (fix go (h1 : Heap A) (h2 : Heap A) (k : Heap A -> Heap A) : Heap A :=
    match h1 with
    | Leaf            => k h2
    | Node l1 a1 r1 _ =>
        (fix walk (h2 : Heap A) (k : Heap A -> Heap A) : Heap A :=
          match h2 with
          | Leaf            => k h1
          | Node l2 a2 r2 _ =>
              match ordering a1 a2 with
              | true  => go r1 h2 (k \compose node l1 a1)
              | false => walk r2 (k \compose node l2 a2)
              end
          end) h2 k
    end)
    h1 h2 (\identity).

#[global]
Arguments under : simpl never.

End merge. (* Tree.Heap.Min.merge *)

Module push. (* Tree.Heap.Min.push *)

(* Tree.Heap.Min.push.under *)
(* [\forall {A : \Universe}, (A -> A -> \Bool) -> A -> Heap A -> Heap A] *)
Definition under := \fun {A : \Universe} (ordering : A -> A -> \Bool) (a : A) (h : Heap A) .
  merge.under ordering (node Leaf a Leaf) h.

End push. (* Tree.Heap.Min.push *)

Module pop. (* Tree.Heap.Min.pop *)

(* The merge of the two subtrees of the root, and a leaf on a leaf. *)
(* Tree.Heap.Min.pop.under *)
(* [\forall {A : \Universe}, (A -> A -> \Bool) -> Heap A -> Heap A] *)
Definition under := \fun {A : \Universe} (ordering : A -> A -> \Bool) (h : Heap A) .
  match h with
  | Leaf         => Leaf
  | Node l _ r _ => merge.under ordering l r
  end.

End pop. (* Tree.Heap.Min.pop *)

(* [h1] and [h2] merged, by the order of the elements. *)
(* Tree.Heap.Min.merge *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> Heap A -> Heap A -> Heap A]
 *)
Definition merge
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (h1 : Heap A)
      (h2 : Heap A) .
  merge.under (\precedes_or_equal_to) h1 h2.

(* [h] with [a], by the order of the elements. *)
(* Tree.Heap.Min.push *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> A -> Heap A -> Heap A]
 *)
Definition push
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (a : A)
      (h : Heap A) .
  push.under (\precedes_or_equal_to) a h.

(* [h] without its least element, by the order of the elements. *)
(* Tree.Heap.Min.pop *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> Heap A -> Heap A]
 *)
Definition pop
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (h : Heap A) .
  pop.under (\precedes_or_equal_to) h.

Module Law. (* Tree.Heap.Min.Law *)

Module construction. (* Tree.Heap.Min.Law.construction *)

Module under. (* Tree.Heap.Min.Law.construction.under *)

(* Tree.Heap.Min.Law.construction.under.order *)
Theorem order
  : \forall {A : \Universe} {ordering : A -> A -> \Bool} (l : Heap A) (a : A) (r : Heap A),
      Heap.Proposition.All (\fun (b : A) . ordering a b = true) l ->
      Heap.Proposition.All (\fun (b : A) . ordering a b = true) r ->
      Proposition.Ordered.Under ordering l -> Proposition.Ordered.Under ordering r -> Proposition.Ordered.Under ordering (node l a r).
Proof.
  intros A ordering l a r al ar sl sr.
  unfold node in |- *.
  match ((rank l) <=> (rank r)) with | Less | Equal | Greater end.
  - simpl.
    ipso (ar \conj (al \conj (sr \conj sl))).
  - simpl.
    ipso (al \conj (ar \conj (sl \conj sr))).
  - simpl.
    ipso (al \conj (ar \conj (sl \conj sr))).
Qed.

End under. (* Tree.Heap.Min.Law.construction.under *)

(* Tree.Heap.Min.Law.construction.order *)
Theorem order
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (l : Heap A) (a : A) (r : Heap A),
      Heap.Proposition.All (\fun (b : A) . (a \precedes_or_equal_to b) = true) l ->
      Heap.Proposition.All (\fun (b : A) . (a \precedes_or_equal_to b) = true) r ->
      Proposition.Ordered l -> Proposition.Ordered r -> Proposition.Ordered (node l a r).
Proof.
  intros A E R O l a r.
  ipso (construction.under.order (ordering := (\precedes_or_equal_to)) l a r).
Qed.

End construction. (* Tree.Heap.Min.Law.construction *)

Module peeking. (* Tree.Heap.Min.Law.peeking *)

Module under. (* Tree.Heap.Min.Law.peeking.under *)

(* Tree.Heap.Min.Law.peeking.under.minimality *)
Theorem minimality
  : \forall {A : \Universe} {ordering : A -> A -> \Bool},
      (\forall (a : A) (b : A), ordering a b = true \Disjunction ordering b a = true) ->
      \forall (h : Heap A) (m : A),
        Proposition.Ordered.Under ordering h -> peek h = Some m -> Heap.Proposition.All (\fun (b : A) . ordering m b = true) h.
Proof.
  intros A ordering total h m s e.
  match h with | | l a r k end; try? [quod est absurdum].
  simpl e.
  let proof am := Option.Law.some.injectivity e.
  let proof s0 := simpl s.
  match s0 with | al s1 end.
  match s1 with | ar _ end.
  lemma aa : ordering a a = true.
  {
    match (total a a) with | t | t end; ipso t.
  }
  leibniz (symm am) in |- *.
  simpl.
  ipso (al \conj (aa \conj ar)).
Qed.

End under. (* Tree.Heap.Min.Law.peeking.under *)

(* Tree.Heap.Min.Law.peeking.minimality *)
Theorem minimality
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (h : Heap A) (m : A),
      Proposition.Ordered h -> peek h = Some m -> Heap.Proposition.All (\fun (b : A) . (m \precedes_or_equal_to b) = true) h.
Proof.
  intros A E R O h m.
  ipso (peeking.under.minimality Ordered.Law.order.totality h m).
Qed.

End peeking. (* Tree.Heap.Min.Law.peeking *)

Module merging. (* Tree.Heap.Min.Law.merging *)

Module under. (* Tree.Heap.Min.Law.merging.under *)

(* The loop of [merge.under] hands the heap [merge.under] builds to its continuation. *)
#[local]
Lemma loop
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (h1 : Heap A) (h2 : Heap A)
      (k : Heap A -> Heap A),
      (fix go (h1 : Heap A) (h2 : Heap A) (k : Heap A -> Heap A) : Heap A :=
        match h1 with
        | Leaf            => k h2
        | Node l1 a1 r1 _ =>
            (fix walk (h2 : Heap A) (k : Heap A -> Heap A) : Heap A :=
              match h2 with
              | Leaf            => k h1
              | Node l2 a2 r2 _ =>
                  match ordering a1 a2 with
                  | true  => go r1 h2 (k \compose node l1 a1)
                  | false => walk r2 (k \compose node l2 a2)
                  end
              end) h2 k
        end)
        h1 h2 k
      = k (merge.under ordering h1 h2).
Proof.
  intros A ordering h1.
  match h1 with | Leaf | Node (l1 by _) a1 (r1 by IH1) k1 end by Tree.Heap.induction.
  - intros h2 k.
    quod idem est.
  - intro h2.
    match h2 with | Leaf | Node (l2 by _) a2 (r2 by IH2) k2 end by Tree.Heap.induction;
      intro k; try? [quod idem est].
    apply \delta-reduction merge.under to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    match (ordering a1 a2) with | true | false end.
    + ipso (trans (IH1 _ _), (symm (congru k, (IH1 _ _)))).
    + ipso (trans (IH2 _), (symm (congru k, (IH2 _)))).
Qed.

Module left. (* Tree.Heap.Min.Law.merging.under.left *)

(* Tree.Heap.Min.Law.merging.under.left.identity *)
Theorem identity
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (h : Heap A),
      merge.under ordering Leaf h = h.
Proof.
  intros A ordering h.
  quod idem est.
Qed.

(* Tree.Heap.Min.Law.merging.under.left.specification *)
Theorem specification
  : \forall {A : \Universe} (ordering : A -> A -> \Bool)
      (l1 : Heap A) (a1 : A) (r1 : Heap A) (k1 : \Nat0.Fast)
      (l2 : Heap A) (a2 : A) (r2 : Heap A) (k2 : \Nat0.Fast),
      ordering a1 a2 = true ->
      merge.under ordering (Node l1 a1 r1 k1) (Node l2 a2 r2 k2)
      = node l1 a1 (merge.under ordering r1 (Node l2 a2 r2 k2)).
Proof.
  intros A ordering l1 a1 r1 k1 l2 a2 r2 k2 c.
  apply \delta-reduction merge.under to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  leibniz c in |- *.
  ipso (merging.under.loop ordering r1 (Node l2 a2 r2 k2) _).
Qed.

End left. (* Tree.Heap.Min.Law.merging.under.left *)

Module right. (* Tree.Heap.Min.Law.merging.under.right *)

(* Tree.Heap.Min.Law.merging.under.right.identity *)
Theorem identity
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (h : Heap A),
      merge.under ordering h Leaf = h.
Proof.
  intros A ordering h.
  match h with | | l a r k end; quod idem est.
Qed.

(* Tree.Heap.Min.Law.merging.under.right.specification *)
Theorem specification
  : \forall {A : \Universe} (ordering : A -> A -> \Bool)
      (l1 : Heap A) (a1 : A) (r1 : Heap A) (k1 : \Nat0.Fast)
      (l2 : Heap A) (a2 : A) (r2 : Heap A) (k2 : \Nat0.Fast),
      ordering a1 a2 = false ->
      merge.under ordering (Node l1 a1 r1 k1) (Node l2 a2 r2 k2)
      = node l2 a2 (merge.under ordering (Node l1 a1 r1 k1) r2).
Proof.
  intros A ordering l1 a1 r1 k1 l2 a2 r2 k2 c.
  apply \delta-reduction merge.under to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  leibniz c in |- *.
  ipso (merging.under.loop ordering (Node l1 a1 r1 k1) r2 _).
Qed.

End right. (* Tree.Heap.Min.Law.merging.under.right *)

Module preservation. (* Tree.Heap.Min.Law.merging.under.preservation *)

(* Tree.Heap.Min.Law.merging.under.preservation.quantification *)
Theorem quantification
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (P : A -> \Prop) (h1 : Heap A)
      (h2 : Heap A),
      Heap.Proposition.All P h1 -> Heap.Proposition.All P h2 -> Heap.Proposition.All P (merge.under ordering h1 h2).
Proof.
  intros A ordering P h1.
  match h1 with | Leaf | Node (l1 by _) a1 (r1 by IH1) k1 end by Tree.Heap.induction.
  - intros h2 p1 p2.
    leibniz (merging.under.left.identity ordering h2) in |- *.
    ipso p2.
  - intro h2.
    match h2 with | Leaf | Node (l2 by _) a2 (r2 by IH2) k2 end by Tree.Heap.induction.
    + intros p1 p2.
      leibniz (merging.under.right.identity ordering (Node l1 a1 r1 k1)) in |- *.
      ipso p1.
    + intros p1 p2.
      let proof q1 := simpl p1.
      match q1 with | pl1 q1' end.
      match q1' with | pa1 pr1 end.
      let proof q2 := simpl p2.
      match q2 with | pl2 q2' end.
      match q2' with | pa2 pr2 end.
      match (ordering a1 a2) with | | end |- c.
      * leibniz (merging.under.left.specification ordering l1 a1 r1 k1 l2 a2 r2 k2 c)
          in |- *.
        let proof facto
          := Tree.Heap.Law.construction.quantification P l1 a1 _ pl1 pa1 (IH1 _ pr1 p2).
        ipso facto.
      * leibniz (merging.under.right.specification ordering l1 a1 r1 k1 l2 a2 r2 k2 c)
          in |- *.
        let proof facto :=
          Tree.Heap.Law.construction.quantification P l2 a2 _ pl2 pa2 (IH2 p1 pr2).
        ipso facto.
Qed.

(* Tree.Heap.Min.Law.merging.under.preservation.order *)
Theorem order
  : \forall {A : \Universe} {ordering : A -> A -> \Bool},
      (\forall (a : A) (b : A), ordering a b = true \Disjunction ordering b a = true) ->
      (\forall (a : A) (b : A) (c : A),
        ordering a b = true -> ordering b c = true -> ordering a c = true) ->
      \forall (h1 : Heap A) (h2 : Heap A),
        Proposition.Ordered.Under ordering h1 -> Proposition.Ordered.Under ordering h2
          -> Proposition.Ordered.Under ordering (merge.under ordering h1 h2).
Proof.
  intros A ordering total transitive h1.
  match h1 with | Leaf | Node (l1 by _) a1 (r1 by IH1) k1 end by Tree.Heap.induction.
  - intros h2 s1 s2.
    leibniz (merging.under.left.identity ordering h2) in |- *.
    ipso s2.
  - intro h2.
    match h2 with | Leaf | Node (l2 by _) a2 (r2 by IH2) k2 end by Tree.Heap.induction.
    + intros s1 s2.
      leibniz (merging.under.right.identity ordering (Node l1 a1 r1 k1)) in |- *.
      ipso s1.
    + intros s1 s2.
      let proof m1
        := peeking.under.minimality total (Node l1 a1 r1 k1) a1 s1 (Identity.reflexivity _).
      let proof m2
        := peeking.under.minimality total (Node l2 a2 r2 k2) a2 s2 (Identity.reflexivity _).
      let proof q1 := simpl s1.
      match q1 with | al1 q1' end.
      match q1' with | ar1 q1'' end.
      match q1'' with | sl1 sr1 end.
      let proof q2 := simpl s2.
      match q2 with | al2 q2' end.
      match q2' with | ar2 q2'' end.
      match q2'' with | sl2 sr2 end.
      match (ordering a1 a2) with | | end |- c.
      * leibniz (merging.under.left.specification ordering l1 a1 r1 k1 l2 a2 r2 k2 c)
          in |- *.
        let proof b2
          : Heap.Proposition.All (\fun (b : A) . ordering a1 b = true) (Node l2 a2 r2 k2)
          := Tree.Heap.Law.quantification.all.monotonicity
              (\fun (b : A) (t : ordering a2 b = true) . transitive a1 a2 b c t) m2.
        let proof facto
          := construction.under.order l1 a1 _
              al1 (merging.under.preservation.quantification ordering _ r1 _ ar1 b2)
              sl1 (IH1 _ sr1 s2).
        ipso facto.
      * lemma d : ordering a2 a1 = true.
        {
          match (total a1 a2) with | t | t end.
          + leibniz c in t.
            ex t quodlibet.
          + ipso t.
        }
        leibniz (merging.under.right.specification ordering l1 a1 r1 k1 l2 a2 r2 k2 c)
          in |- *.
        let proof b1
          : Heap.Proposition.All (\fun (b : A) . ordering a2 b = true) (Node l1 a1 r1 k1)
          := Tree.Heap.Law.quantification.all.monotonicity
              (\fun (b : A) (t : ordering a1 b = true) . transitive a2 a1 b d t) m1.
        let proof facto
          := construction.under.order l2 a2 _
              al2 (merging.under.preservation.quantification ordering _ _ r2 b1 ar2)
              sl2 (IH2 s1 sr2).
        ipso facto.
Qed.

(* Tree.Heap.Min.Law.merging.under.preservation.rank *)
Theorem rank
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (h1 : Heap A) (h2 : Heap A),
      Heap.Proposition.Ranked h1 -> Heap.Proposition.Ranked h2 -> Heap.Proposition.Ranked (merge.under ordering h1 h2).
Proof.
  intros A ordering h1.
  match h1 with | Leaf | Node (l1 by _) a1 (r1 by IH1) k1 end by Tree.Heap.induction.
  - intros h2 g1 g2.
    leibniz (merging.under.left.identity ordering h2) in |- *.
    ipso g2.
  - intro h2.
    match h2 with | Leaf | Node (l2 by _) a2 (r2 by IH2) k2 end by Tree.Heap.induction.
    + intros g1 g2.
      leibniz (merging.under.right.identity ordering (Node l1 a1 r1 k1)) in |- *.
      ipso g1.
    + intros g1 g2.
      let proof q1 := simpl g1.
      match q1 with | _ q1' end.
      match q1' with | _ q1'' end.
      match q1'' with | gl1 gr1 end.
      let proof q2 := simpl g2.
      match q2 with | _ q2' end.
      match q2' with | _ q2'' end.
      match q2'' with | gl2 gr2 end.
      match (ordering a1 a2) with | | end |- c.
      * leibniz (merging.under.left.specification ordering l1 a1 r1 k1 l2 a2 r2 k2 c)
          in |- *.
        ipso (Tree.Heap.Law.construction.rank l1 a1 _ gl1 (IH1 _ gr1 g2)).
      * leibniz (merging.under.right.specification ordering l1 a1 r1 k1 l2 a2 r2 k2 c)
          in |- *.
        ipso (Tree.Heap.Law.construction.rank l2 a2 _ gl2 (IH2 g1 gr2)).
Qed.

End preservation. (* Tree.Heap.Min.Law.merging.under.preservation *)

(* Tree.Heap.Min.Law.merging.under.counting *)
Theorem counting
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (p : A -> \Bool) (h1 : Heap A)
      (h2 : Heap A),
      List.count p ((merge.under ordering h1 h2) \into \List[A])
      = List.count p (h1 \into \List[A]) \add List.count p (h2 \into \List[A]).
Proof.
  intros A ordering p h1.
  match h1 with | Leaf | Node (l1 by _) a1 (r1 by IH1) k1 end by Tree.Heap.induction.
  - intro h2.
    leibniz (merging.under.left.identity ordering h2) in |- *.
    quod idem est.
  - intro h2.
    match h2 with | Leaf | Node (l2 by _) a2 (r2 by IH2) k2 end by Tree.Heap.induction.
    + leibniz (merging.under.right.identity ordering (Node l1 a1 r1 k1)) in |- *.
      match (Nat0.Fast.Law.addition.identity
        (List.count p ((Node l1 a1 r1 k1) \into \List[A])))
        with | _ z end.
      let proof e
        : List.count p ((@Leaf A) \into \List[A]) = Nat0.Fast.Zero
        := Identity.reflexivity _.
      leibniz
        -> e,
        -> z
        in |- *.
      quod idem est.
    + match (ordering a1 a2) with | | end |- c.
      * leibniz (merging.under.left.specification ordering l1 a1 r1 k1 l2 a2 r2 k2 c)
          in |- *.
        leibniz
          (Tree.Heap.Law.construction.counting p l1 a1
            (merge.under ordering r1 (Node l2 a2 r2 k2)))
          in |- *.
        leibniz (IH1 (Node l2 a2 r2 k2)) in |- *.
        leibniz (Tree.Heap.Law.conversion.counting p l1 a1 r1 k1) in |- *.
        leibniz
          (Nat0.Fast.Law.addition.associativity
            (List.count p (l1 \into \List[A]))
            (List.count p (a1 :: []) \add List.count p (r1 \into \List[A]))
            (List.count p ((Node l2 a2 r2 k2) \into \List[A])))
          in |- *.
        leibniz
          (Nat0.Fast.Law.addition.associativity
            (List.count p (a1 :: []))
            (List.count p (r1 \into \List[A]))
            (List.count p ((Node l2 a2 r2 k2) \into \List[A])))
          in |- *.
        quod idem est.
      * leibniz (merging.under.right.specification ordering l1 a1 r1 k1 l2 a2 r2 k2 c)
          in |- *.
        leibniz
          (Tree.Heap.Law.construction.counting p l2 a2
            (merge.under ordering (Node l1 a1 r1 k1) r2))
          in |- *.
        leibniz IH2 in |- *.
        leibniz (Tree.Heap.Law.conversion.counting p l2 a2 r2 k2) in |- *.
        leibniz
          (Tree.Heap.Law.addition_left_commutativity
            (List.count p (a2 :: []))
            (List.count p ((Node l1 a1 r1 k1) \into \List[A]))
            (List.count p (r2 \into \List[A])))
          in |- *.
        leibniz
          (Tree.Heap.Law.addition_left_commutativity
            (List.count p (l2 \into \List[A]))
            (List.count p ((Node l1 a1 r1 k1) \into \List[A]))
            (List.count p (a2 :: []) \add List.count p (r2 \into \List[A])))
          in |- *.
        quod idem est.
Qed.

End under. (* Tree.Heap.Min.Law.merging.under *)

Module left. (* Tree.Heap.Min.Law.merging.left *)

(* Tree.Heap.Min.Law.merging.left.identity *)
Theorem identity
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (h : Heap A),
      merge Leaf h = h.
Proof.
  intros A E R O h.
  ipso (merging.under.left.identity (\precedes_or_equal_to) h).
Qed.

(* Tree.Heap.Min.Law.merging.left.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (l1 : Heap A) (a1 : A) (r1 : Heap A) (k1 : \Nat0.Fast)
      (l2 : Heap A) (a2 : A) (r2 : Heap A) (k2 : \Nat0.Fast),
      (a1 \precedes_or_equal_to a2) = true ->
      merge (Node l1 a1 r1 k1) (Node l2 a2 r2 k2) = node l1 a1 (merge r1 (Node l2 a2 r2 k2)).
Proof.
  intros A E R O l1 a1 r1 k1 l2 a2 r2 k2.
  ipso (merging.under.left.specification (\precedes_or_equal_to) l1 a1 r1 k1 l2 a2 r2 k2).
Qed.

End left. (* Tree.Heap.Min.Law.merging.left *)

Module right. (* Tree.Heap.Min.Law.merging.right *)

(* Tree.Heap.Min.Law.merging.right.identity *)
Theorem identity
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (h : Heap A),
      merge h Leaf = h.
Proof.
  intros A E R O h.
  ipso (merging.under.right.identity (\precedes_or_equal_to) h).
Qed.

(* Tree.Heap.Min.Law.merging.right.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (l1 : Heap A) (a1 : A) (r1 : Heap A) (k1 : \Nat0.Fast)
      (l2 : Heap A) (a2 : A) (r2 : Heap A) (k2 : \Nat0.Fast),
      (a1 \precedes_or_equal_to a2) = false ->
      merge (Node l1 a1 r1 k1) (Node l2 a2 r2 k2) = node l2 a2 (merge (Node l1 a1 r1 k1) r2).
Proof.
  intros A E R O l1 a1 r1 k1 l2 a2 r2 k2.
  ipso (merging.under.right.specification (\precedes_or_equal_to) l1 a1 r1 k1 l2 a2 r2 k2).
Qed.

End right. (* Tree.Heap.Min.Law.merging.right *)

Module preservation. (* Tree.Heap.Min.Law.merging.preservation *)

(* Tree.Heap.Min.Law.merging.preservation.quantification *)
Theorem quantification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (P : A -> \Prop) (h1 : Heap A) (h2 : Heap A),
      Heap.Proposition.All P h1 -> Heap.Proposition.All P h2 -> Heap.Proposition.All P (merge h1 h2).
Proof.
  intros A E R O P h1 h2.
  ipso (merging.under.preservation.quantification (\precedes_or_equal_to) P h1 h2).
Qed.

(* Tree.Heap.Min.Law.merging.preservation.order *)
Theorem order
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (h1 : Heap A) (h2 : Heap A),
      Proposition.Ordered h1 -> Proposition.Ordered h2 -> Proposition.Ordered (merge h1 h2).
Proof.
  intros A E R O h1 h2.
  ipso
    (merging.under.preservation.order Ordered.Law.order.totality Ordered.Law.order.transitivity
      h1 h2).
Qed.

(* Tree.Heap.Min.Law.merging.preservation.rank *)
Theorem rank
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (h1 : Heap A) (h2 : Heap A),
      Heap.Proposition.Ranked h1 -> Heap.Proposition.Ranked h2 -> Heap.Proposition.Ranked (merge h1 h2).
Proof.
  intros A E R O h1 h2.
  ipso (merging.under.preservation.rank (\precedes_or_equal_to) h1 h2).
Qed.

End preservation. (* Tree.Heap.Min.Law.merging.preservation *)

(* Tree.Heap.Min.Law.merging.counting *)
Theorem counting
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (p : A -> \Bool) (h1 : Heap A) (h2 : Heap A),
      List.count p ((merge h1 h2) \into \List[A])
      = List.count p (h1 \into \List[A]) \add List.count p (h2 \into \List[A]).
Proof.
  intros A E R O p h1 h2.
  ipso (merging.under.counting (\precedes_or_equal_to) p h1 h2).
Qed.

End merging. (* Tree.Heap.Min.Law.merging *)

Module pushing. (* Tree.Heap.Min.Law.pushing *)

Module under. (* Tree.Heap.Min.Law.pushing.under *)

Module preservation. (* Tree.Heap.Min.Law.pushing.under.preservation *)

(* Tree.Heap.Min.Law.pushing.under.preservation.order *)
Theorem order
  : \forall {A : \Universe} {ordering : A -> A -> \Bool},
      (\forall (a : A) (b : A), ordering a b = true \Disjunction ordering b a = true) ->
      (\forall (a : A) (b : A) (c : A),
        ordering a b = true -> ordering b c = true -> ordering a c = true) ->
      \forall (a : A) (h : Heap A),
        Proposition.Ordered.Under ordering h -> Proposition.Ordered.Under ordering (push.under ordering a h).
Proof.
  intros A ordering total transitive a h s.
  unfold push.under in |- *.
  let proof facto
    := merging.under.preservation.order total transitive _ _
        (construction.under.order Leaf a Leaf \verum \verum \verum \verum) s.
  ipso facto.
Qed.

(* Tree.Heap.Min.Law.pushing.under.preservation.rank *)
Theorem rank
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (a : A) (h : Heap A),
      Heap.Proposition.Ranked h -> Heap.Proposition.Ranked (push.under ordering a h).
Proof.
  intros A ordering a h g.
  unfold push.under in |- *.
  let proof facto :=
    merging.under.preservation.rank ordering _ _
      (Tree.Heap.Law.construction.rank Leaf a Leaf \verum \verum) g.
  ipso facto.
Qed.

End preservation. (* Tree.Heap.Min.Law.pushing.under.preservation *)

(* Tree.Heap.Min.Law.pushing.under.counting *)
Theorem counting
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (p : A -> \Bool) (a : A) (h : Heap A),
      List.count p ((push.under ordering a h) \into \List[A])
        = List.count p (a :: (h \into \List[A])).
Proof.
  intros A ordering p a h.
  unfold push.under in |- *.
  leibniz (merging.under.counting ordering p (node Leaf a Leaf) h) in |- *.
  let proof e
    : (node Leaf a Leaf) \into \List[A] = a :: []
    := Identity.reflexivity _.
  let proof f
    : a :: (h \into \List[A]) = (a :: []) ++ (h \into \List[A])
    := Identity.reflexivity _.
  leibniz
    -> e,
    -> f
    in |- *.
  leibniz (List.Law.counting.additivity.over.concatenation p (a :: []) (h \into \List[A]))
    in |- *.
  quod idem est.
Qed.

End under. (* Tree.Heap.Min.Law.pushing.under *)

Module preservation. (* Tree.Heap.Min.Law.pushing.preservation *)

(* Tree.Heap.Min.Law.pushing.preservation.order *)
Theorem order
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (a : A) (h : Heap A),
      Proposition.Ordered h -> Proposition.Ordered (push a h).
Proof.
  intros A E R O a h.
  ipso
    (pushing.under.preservation.order Ordered.Law.order.totality Ordered.Law.order.transitivity a h).
Qed.

(* Tree.Heap.Min.Law.pushing.preservation.rank *)
Theorem rank
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (a : A) (h : Heap A),
      Heap.Proposition.Ranked h -> Heap.Proposition.Ranked (push a h).
Proof.
  intros A E R O a h.
  ipso (pushing.under.preservation.rank (\precedes_or_equal_to) a h).
Qed.

End preservation. (* Tree.Heap.Min.Law.pushing.preservation *)

(* Tree.Heap.Min.Law.pushing.counting *)
Theorem counting
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (p : A -> \Bool) (a : A) (h : Heap A),
      List.count p ((push a h) \into \List[A]) = List.count p (a :: (h \into \List[A])).
Proof.
  intros A E R O p a h.
  ipso (pushing.under.counting (\precedes_or_equal_to) p a h).
Qed.

End pushing. (* Tree.Heap.Min.Law.pushing *)

Module popping. (* Tree.Heap.Min.Law.popping *)

Module under. (* Tree.Heap.Min.Law.popping.under *)

Module preservation. (* Tree.Heap.Min.Law.popping.under.preservation *)

(* Tree.Heap.Min.Law.popping.under.preservation.order *)
Theorem order
  : \forall {A : \Universe} {ordering : A -> A -> \Bool},
      (\forall (a : A) (b : A), ordering a b = true \Disjunction ordering b a = true) ->
      (\forall (a : A) (b : A) (c : A),
        ordering a b = true -> ordering b c = true -> ordering a c = true) ->
      \forall (h : Heap A),
        Proposition.Ordered.Under ordering h -> Proposition.Ordered.Under ordering (pop.under ordering h).
Proof.
  intros A ordering total transitive h s.
  match h with | | l b r k end.
  - ipso s.
  - let proof s0 := simpl s.
    match s0 with | _ s1 end.
    match s1 with | _ s2 end.
    match s2 with | sl sr end.
    ipso (merging.under.preservation.order total transitive _ _ sl sr).
Qed.

(* Tree.Heap.Min.Law.popping.under.preservation.rank *)
Theorem rank
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (h : Heap A),
      Heap.Proposition.Ranked h -> Heap.Proposition.Ranked (pop.under ordering h).
Proof.
  intros A ordering h g.
  match h with | | l b r k end.
  - ipso g.
  - let proof g0 := simpl g.
    match g0 with | _ g1 end.
    match g1 with | _ g2 end.
    match g2 with | gl gr end.
    ipso (merging.under.preservation.rank ordering _ _ gl gr).
Qed.

End preservation. (* Tree.Heap.Min.Law.popping.under.preservation *)

(* Tree.Heap.Min.Law.popping.under.minimality *)
Theorem minimality
  : \forall {A : \Universe} {ordering : A -> A -> \Bool} (h : Heap A) (a : A),
      Proposition.Ordered.Under ordering h -> peek h = Some a
        -> Heap.Proposition.All (\fun (b : A) . ordering a b = true) (pop.under ordering h).
Proof.
  intros A ordering h a s e.
  match h with | | l b r k end; try? [quod est absurdum].
  simpl e.
  let proof ba := Option.Law.some.injectivity e.
  leibniz (symm ba) in |- *.
  let proof s0 := simpl s.
  match s0 with | al s1 end.
  match s1 with | ar _ end.
  ipso (merging.under.preservation.quantification ordering _ _ _ al ar).
Qed.

(* Tree.Heap.Min.Law.popping.under.counting *)
Theorem counting
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (p : A -> \Bool) (h : Heap A) (a : A),
      peek h = Some a ->
      List.count p (h \into \List[A])
      = List.count p (a :: ((pop.under ordering h) \into \List[A])).
Proof.
  intros A ordering p h a e.
  match h with | | l b r k end; try? [quod est absurdum].
  simpl e.
  let proof ba := Option.Law.some.injectivity e.
  leibniz (symm ba) in |- *.
  let proof u
    : pop.under ordering (Node l b r k) = merge.under ordering l r
    := Identity.reflexivity _.
  leibniz u in |- *.
  leibniz (Tree.Heap.Law.conversion.counting p l b r k) in |- *.
  let proof d
    : b :: ((merge.under ordering l r) \into \List[A])
                  = (b :: []) ++ ((merge.under ordering l r) \into \List[A])
    := Identity.reflexivity _.
  leibniz d in |- *.
  leibniz
    (List.Law.counting.additivity.over.concatenation
      p (b :: []) ((merge.under ordering l r) \into \List[A]))
    in |- *.
  leibniz (merging.under.counting ordering p l r) in |- *.
  leibniz
    (Tree.Heap.Law.addition_left_commutativity
      (List.count p (l \into \List[A]))
      (List.count p (b :: []))
      (List.count p (r \into \List[A])))
    in |- *.
  quod idem est.
Qed.

End under. (* Tree.Heap.Min.Law.popping.under *)

Module preservation. (* Tree.Heap.Min.Law.popping.preservation *)

(* Tree.Heap.Min.Law.popping.preservation.order *)
Theorem order
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (h : Heap A),
      Proposition.Ordered h -> Proposition.Ordered (pop h).
Proof.
  intros A E R O h.
  ipso
    (popping.under.preservation.order Ordered.Law.order.totality Ordered.Law.order.transitivity
      h).
Qed.

(* Tree.Heap.Min.Law.popping.preservation.rank *)
Theorem rank
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (h : Heap A),
      Heap.Proposition.Ranked h -> Heap.Proposition.Ranked (pop h).
Proof.
  intros A E R O h.
  ipso (popping.under.preservation.rank (\precedes_or_equal_to) h).
Qed.

End preservation. (* Tree.Heap.Min.Law.popping.preservation *)

(* Tree.Heap.Min.Law.popping.minimality *)
Theorem minimality
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (h : Heap A) (a : A),
      Proposition.Ordered h -> peek h = Some a
      -> Heap.Proposition.All (\fun (b : A) . (a \precedes_or_equal_to b) = true) (pop h).
Proof.
  intros A E R O h a.
  ipso (popping.under.minimality (ordering := (\precedes_or_equal_to)) h a).
Qed.

(* Tree.Heap.Min.Law.popping.counting *)
Theorem counting
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (p : A -> \Bool) (h : Heap A) (a : A),
      peek h = Some a
      -> List.count p (h \into \List[A]) = List.count p (a :: ((pop h) \into \List[A])).
Proof.
  intros A E R O p h a.
  ipso (popping.under.counting (\precedes_or_equal_to) p h a).
Qed.

End popping. (* Tree.Heap.Min.Law.popping *)

End Law. (* Tree.Heap.Min.Law *)

End Min. (* Tree.Heap.Min *)

(* The heap whose root may come last under [ordering], so that [peek] is the
 * greatest element; each operation is [Min]'s under the converse order.
 *)
Module Max. (* Tree.Heap.Max *)

Module Proposition. (* Tree.Heap.Max.Proposition *)

Module Ordered. (* Tree.Heap.Max.Proposition.Ordered *)

(* Tree.Heap.Max.Proposition.Ordered.Under *)
(* [\forall {A : \Universe}, (A -> A -> \Bool) -> Heap A -> \Prop] *)
Definition Under := \fun {A : \Universe} (ordering : A -> A -> \Bool) (h : Heap A) .
  Min.Proposition.Ordered.Under (\swap ordering) h.

End Ordered. (* Tree.Heap.Max.Proposition.Ordered *)

(* Heap order with the greatest element at the root, by the order of the elements. *)
(* Tree.Heap.Max.Proposition.Ordered *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> Heap A -> \Prop]
 *)
Definition Ordered
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (h : Heap A) .
  Proposition.Ordered.Under (\precedes_or_equal_to) h.

End Proposition. (* Tree.Heap.Max.Proposition *)

Module merge. (* Tree.Heap.Max.merge *)

(* Tree.Heap.Max.merge.under *)
(* [\forall {A : \Universe}, (A -> A -> \Bool) -> Heap A -> Heap A -> Heap A] *)
Definition under := \fun {A : \Universe} (ordering : A -> A -> \Bool) (h1 : Heap A) (h2 : Heap A) .
  Min.merge.under (\swap ordering) h1 h2.

End merge. (* Tree.Heap.Max.merge *)

Module push. (* Tree.Heap.Max.push *)

(* Tree.Heap.Max.push.under *)
(* [\forall {A : \Universe}, (A -> A -> \Bool) -> A -> Heap A -> Heap A] *)
Definition under := \fun {A : \Universe} (ordering : A -> A -> \Bool) (a : A) (h : Heap A) .
  Min.push.under (\swap ordering) a h.

End push. (* Tree.Heap.Max.push *)

Module pop. (* Tree.Heap.Max.pop *)

(* Tree.Heap.Max.pop.under *)
(* [\forall {A : \Universe}, (A -> A -> \Bool) -> Heap A -> Heap A] *)
Definition under := \fun {A : \Universe} (ordering : A -> A -> \Bool) (h : Heap A) .
  Min.pop.under (\swap ordering) h.

End pop. (* Tree.Heap.Max.pop *)

(* [h1] and [h2] merged, by the order of the elements. *)
(* Tree.Heap.Max.merge *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> Heap A -> Heap A -> Heap A]
 *)
Definition merge
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (h1 : Heap A)
      (h2 : Heap A) .
  merge.under (\precedes_or_equal_to) h1 h2.

(* [h] with [a], by the order of the elements. *)
(* Tree.Heap.Max.push *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> A -> Heap A -> Heap A]
 *)
Definition push
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (a : A)
      (h : Heap A) .
  push.under (\precedes_or_equal_to) a h.

(* [h] without its greatest element, by the order of the elements. *)
(* Tree.Heap.Max.pop *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> Heap A -> Heap A]
 *)
Definition pop
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (h : Heap A) .
  pop.under (\precedes_or_equal_to) h.

Module Law. (* Tree.Heap.Max.Law *)

Module construction. (* Tree.Heap.Max.Law.construction *)

Module under. (* Tree.Heap.Max.Law.construction.under *)

(* Tree.Heap.Max.Law.construction.under.order *)
Theorem order
  : \forall {A : \Universe} {ordering : A -> A -> \Bool} (l : Heap A) (a : A) (r : Heap A),
      Heap.Proposition.All (\fun (b : A) . ordering b a = true) l ->
      Heap.Proposition.All (\fun (b : A) . ordering b a = true) r ->
      Proposition.Ordered.Under ordering l -> Proposition.Ordered.Under ordering r -> Proposition.Ordered.Under ordering (node l a r).
Proof.
  intros A ordering l a r al ar sl sr.
  let proof facto
    :=
      @Tree.Heap.Min.Law.construction.under.order A (\swap ordering) l a r
        al ar sl sr.
  ipso facto.
Qed.

End under. (* Tree.Heap.Max.Law.construction.under *)

(* Tree.Heap.Max.Law.construction.order *)
Theorem order
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (l : Heap A) (a : A) (r : Heap A),
      Heap.Proposition.All (\fun (b : A) . (b \precedes_or_equal_to a) = true) l ->
      Heap.Proposition.All (\fun (b : A) . (b \precedes_or_equal_to a) = true) r ->
      Proposition.Ordered l -> Proposition.Ordered r -> Proposition.Ordered (node l a r).
Proof.
  intros A E R O l a r.
  ipso (construction.under.order (ordering := (\precedes_or_equal_to)) l a r).
Qed.

End construction. (* Tree.Heap.Max.Law.construction *)

Module peeking. (* Tree.Heap.Max.Law.peeking *)

Module under. (* Tree.Heap.Max.Law.peeking.under *)

(* Tree.Heap.Max.Law.peeking.under.maximality *)
Theorem maximality
  : \forall {A : \Universe} {ordering : A -> A -> \Bool},
      (\forall (a : A) (b : A), ordering a b = true \Disjunction ordering b a = true) ->
      \forall (h : Heap A) (m : A),
        Proposition.Ordered.Under ordering h -> peek h = Some m -> Heap.Proposition.All (\fun (b : A) . ordering b m = true) h.
Proof.
  intros A ordering total h m s e.
  let proof facto
    := @Tree.Heap.Min.Law.peeking.under.minimality A (\swap ordering)
        (\fun (x : A) (y : A) . total y x) h m s e.
  ipso facto.
Qed.

End under. (* Tree.Heap.Max.Law.peeking.under *)

(* Tree.Heap.Max.Law.peeking.maximality *)
Theorem maximality
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (h : Heap A) (m : A),
      Proposition.Ordered h -> peek h = Some m -> Heap.Proposition.All (\fun (b : A) . (b \precedes_or_equal_to m) = true) h.
Proof.
  intros A E R O h m.
  ipso (peeking.under.maximality Ordered.Law.order.totality h m).
Qed.

End peeking. (* Tree.Heap.Max.Law.peeking *)

Module merging. (* Tree.Heap.Max.Law.merging *)

Module under. (* Tree.Heap.Max.Law.merging.under *)

Module left. (* Tree.Heap.Max.Law.merging.under.left *)

(* Tree.Heap.Max.Law.merging.under.left.identity *)
Theorem identity
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (h : Heap A),
      merge.under ordering Leaf h = h.
Proof.
  intros A ordering h.
  ipso (Tree.Heap.Min.Law.merging.under.left.identity (\swap ordering) h).
Qed.

(* Tree.Heap.Max.Law.merging.under.left.specification *)
Theorem specification
  : \forall {A : \Universe} (ordering : A -> A -> \Bool)
      (l1 : Heap A) (a1 : A) (r1 : Heap A) (k1 : \Nat0.Fast)
      (l2 : Heap A) (a2 : A) (r2 : Heap A) (k2 : \Nat0.Fast),
      ordering a2 a1 = true ->
      merge.under ordering (Node l1 a1 r1 k1) (Node l2 a2 r2 k2)
      = node l1 a1 (merge.under ordering r1 (Node l2 a2 r2 k2)).
Proof.
  intros A ordering l1 a1 r1 k1 l2 a2 r2 k2 c.
  let proof facto
    := Tree.Heap.Min.Law.merging.under.left.specification (\swap ordering)
        l1 a1 r1 k1 l2 a2 r2 k2 c.
  ipso facto.
Qed.

End left. (* Tree.Heap.Max.Law.merging.under.left *)

Module right. (* Tree.Heap.Max.Law.merging.under.right *)

(* Tree.Heap.Max.Law.merging.under.right.identity *)
Theorem identity
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (h : Heap A),
      merge.under ordering h Leaf = h.
Proof.
  intros A ordering h.
  ipso (Tree.Heap.Min.Law.merging.under.right.identity (\swap ordering) h).
Qed.

(* Tree.Heap.Max.Law.merging.under.right.specification *)
Theorem specification
  : \forall {A : \Universe} (ordering : A -> A -> \Bool)
      (l1 : Heap A) (a1 : A) (r1 : Heap A) (k1 : \Nat0.Fast)
      (l2 : Heap A) (a2 : A) (r2 : Heap A) (k2 : \Nat0.Fast),
      ordering a2 a1 = false ->
      merge.under ordering (Node l1 a1 r1 k1) (Node l2 a2 r2 k2)
      = node l2 a2 (merge.under ordering (Node l1 a1 r1 k1) r2).
Proof.
  intros A ordering l1 a1 r1 k1 l2 a2 r2 k2 c.
  let proof facto
    := Tree.Heap.Min.Law.merging.under.right.specification (\swap ordering)
        l1 a1 r1 k1 l2 a2 r2 k2 c.
  ipso facto.
Qed.

End right. (* Tree.Heap.Max.Law.merging.under.right *)

Module preservation. (* Tree.Heap.Max.Law.merging.under.preservation *)

(* Tree.Heap.Max.Law.merging.under.preservation.quantification *)
Theorem quantification
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (P : A -> \Prop) (h1 : Heap A)
      (h2 : Heap A),
      Heap.Proposition.All P h1 -> Heap.Proposition.All P h2 -> Heap.Proposition.All P (merge.under ordering h1 h2).
Proof.
  intros A ordering P h1 h2 p1 p2.
  let proof facto
    :=
      Tree.Heap.Min.Law.merging.under.preservation.quantification
        (\swap ordering)
        P h1 h2 p1 p2.
  ipso facto.
Qed.

(* Tree.Heap.Max.Law.merging.under.preservation.order *)
Theorem order
  : \forall {A : \Universe} {ordering : A -> A -> \Bool},
      (\forall (a : A) (b : A), ordering a b = true \Disjunction ordering b a = true) ->
      (\forall (a : A) (b : A) (c : A),
        ordering a b = true -> ordering b c = true -> ordering a c = true) ->
      \forall (h1 : Heap A) (h2 : Heap A),
        Proposition.Ordered.Under ordering h1 -> Proposition.Ordered.Under ordering h2
          -> Proposition.Ordered.Under ordering (merge.under ordering h1 h2).
Proof.
  intros A ordering total transitive h1 h2 s1 s2.
  let proof facto
    := @Tree.Heap.Min.Law.merging.under.preservation.order A (\swap ordering)
        (\fun (x : A) (y : A) . total y x)
        (\fun (x : A) (y : A) (z : A) . \swap (transitive z y x))
        h1 h2 s1 s2.
  ipso facto.
Qed.

(* Tree.Heap.Max.Law.merging.under.preservation.rank *)
Theorem rank
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (h1 : Heap A) (h2 : Heap A),
      Heap.Proposition.Ranked h1 -> Heap.Proposition.Ranked h2 -> Heap.Proposition.Ranked (merge.under ordering h1 h2).
Proof.
  intros A ordering h1 h2 g1 g2.
  let proof facto
    :=
      Tree.Heap.Min.Law.merging.under.preservation.rank (\swap ordering) h1
        h2 g1 g2.
  ipso facto.
Qed.

End preservation. (* Tree.Heap.Max.Law.merging.under.preservation *)

(* Tree.Heap.Max.Law.merging.under.counting *)
Theorem counting
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (p : A -> \Bool) (h1 : Heap A)
      (h2 : Heap A),
      List.count p ((merge.under ordering h1 h2) \into \List[A])
      = List.count p (h1 \into \List[A]) \add List.count p (h2 \into \List[A]).
Proof.
  intros A ordering p h1 h2.
  ipso (Tree.Heap.Min.Law.merging.under.counting (\swap ordering) p h1 h2).
Qed.

End under. (* Tree.Heap.Max.Law.merging.under *)

Module left. (* Tree.Heap.Max.Law.merging.left *)

(* Tree.Heap.Max.Law.merging.left.identity *)
Theorem identity
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (h : Heap A),
      merge Leaf h = h.
Proof.
  intros A E R O h.
  ipso (merging.under.left.identity (\precedes_or_equal_to) h).
Qed.

(* Tree.Heap.Max.Law.merging.left.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (l1 : Heap A) (a1 : A) (r1 : Heap A) (k1 : \Nat0.Fast)
      (l2 : Heap A) (a2 : A) (r2 : Heap A) (k2 : \Nat0.Fast),
      (a2 \precedes_or_equal_to a1) = true ->
      merge (Node l1 a1 r1 k1) (Node l2 a2 r2 k2) = node l1 a1 (merge r1 (Node l2 a2 r2 k2)).
Proof.
  intros A E R O l1 a1 r1 k1 l2 a2 r2 k2.
  ipso (merging.under.left.specification (\precedes_or_equal_to) l1 a1 r1 k1 l2 a2 r2 k2).
Qed.

End left. (* Tree.Heap.Max.Law.merging.left *)

Module right. (* Tree.Heap.Max.Law.merging.right *)

(* Tree.Heap.Max.Law.merging.right.identity *)
Theorem identity
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (h : Heap A),
      merge h Leaf = h.
Proof.
  intros A E R O h.
  ipso (merging.under.right.identity (\precedes_or_equal_to) h).
Qed.

(* Tree.Heap.Max.Law.merging.right.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (l1 : Heap A) (a1 : A) (r1 : Heap A) (k1 : \Nat0.Fast)
      (l2 : Heap A) (a2 : A) (r2 : Heap A) (k2 : \Nat0.Fast),
      (a2 \precedes_or_equal_to a1) = false ->
      merge (Node l1 a1 r1 k1) (Node l2 a2 r2 k2) = node l2 a2 (merge (Node l1 a1 r1 k1) r2).
Proof.
  intros A E R O l1 a1 r1 k1 l2 a2 r2 k2.
  ipso (merging.under.right.specification (\precedes_or_equal_to) l1 a1 r1 k1 l2 a2 r2 k2).
Qed.

End right. (* Tree.Heap.Max.Law.merging.right *)

Module preservation. (* Tree.Heap.Max.Law.merging.preservation *)

(* Tree.Heap.Max.Law.merging.preservation.quantification *)
Theorem quantification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (P : A -> \Prop) (h1 : Heap A) (h2 : Heap A),
      Heap.Proposition.All P h1 -> Heap.Proposition.All P h2 -> Heap.Proposition.All P (merge h1 h2).
Proof.
  intros A E R O P h1 h2.
  ipso (merging.under.preservation.quantification (\precedes_or_equal_to) P h1 h2).
Qed.

(* Tree.Heap.Max.Law.merging.preservation.order *)
Theorem order
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (h1 : Heap A) (h2 : Heap A),
      Proposition.Ordered h1 -> Proposition.Ordered h2 -> Proposition.Ordered (merge h1 h2).
Proof.
  intros A E R O h1 h2.
  ipso
    (merging.under.preservation.order Ordered.Law.order.totality Ordered.Law.order.transitivity
      h1 h2).
Qed.

(* Tree.Heap.Max.Law.merging.preservation.rank *)
Theorem rank
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (h1 : Heap A) (h2 : Heap A),
      Heap.Proposition.Ranked h1 -> Heap.Proposition.Ranked h2 -> Heap.Proposition.Ranked (merge h1 h2).
Proof.
  intros A E R O h1 h2.
  ipso (merging.under.preservation.rank (\precedes_or_equal_to) h1 h2).
Qed.

End preservation. (* Tree.Heap.Max.Law.merging.preservation *)

(* Tree.Heap.Max.Law.merging.counting *)
Theorem counting
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (p : A -> \Bool) (h1 : Heap A) (h2 : Heap A),
      List.count p ((merge h1 h2) \into \List[A])
      = List.count p (h1 \into \List[A]) \add List.count p (h2 \into \List[A]).
Proof.
  intros A E R O p h1 h2.
  ipso (merging.under.counting (\precedes_or_equal_to) p h1 h2).
Qed.

End merging. (* Tree.Heap.Max.Law.merging *)

Module pushing. (* Tree.Heap.Max.Law.pushing *)

Module under. (* Tree.Heap.Max.Law.pushing.under *)

Module preservation. (* Tree.Heap.Max.Law.pushing.under.preservation *)

(* Tree.Heap.Max.Law.pushing.under.preservation.order *)
Theorem order
  : \forall {A : \Universe} {ordering : A -> A -> \Bool},
      (\forall (a : A) (b : A), ordering a b = true \Disjunction ordering b a = true) ->
      (\forall (a : A) (b : A) (c : A),
        ordering a b = true -> ordering b c = true -> ordering a c = true) ->
      \forall (a : A) (h : Heap A),
        Proposition.Ordered.Under ordering h -> Proposition.Ordered.Under ordering (push.under ordering a h).
Proof.
  intros A ordering total transitive a h s.
  let proof facto
    := @Tree.Heap.Min.Law.pushing.under.preservation.order A (\swap ordering)
        (\fun (x : A) (y : A) . total y x)
        (\fun (x : A) (y : A) (z : A) . \swap (transitive z y x))
        a h s.
  ipso facto.
Qed.

(* Tree.Heap.Max.Law.pushing.under.preservation.rank *)
Theorem rank
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (a : A) (h : Heap A),
      Heap.Proposition.Ranked h -> Heap.Proposition.Ranked (push.under ordering a h).
Proof.
  intros A ordering a h g.
  let proof facto :=
    Tree.Heap.Min.Law.pushing.under.preservation.rank (\swap ordering) a h
      g.
  ipso facto.
Qed.

End preservation. (* Tree.Heap.Max.Law.pushing.under.preservation *)

(* Tree.Heap.Max.Law.pushing.under.counting *)
Theorem counting
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (p : A -> \Bool) (a : A) (h : Heap A),
      List.count p ((push.under ordering a h) \into \List[A])
        = List.count p (a :: (h \into \List[A])).
Proof.
  intros A ordering p a h.
  ipso (Tree.Heap.Min.Law.pushing.under.counting (\swap ordering) p a h).
Qed.

End under. (* Tree.Heap.Max.Law.pushing.under *)

Module preservation. (* Tree.Heap.Max.Law.pushing.preservation *)

(* Tree.Heap.Max.Law.pushing.preservation.order *)
Theorem order
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (a : A) (h : Heap A),
      Proposition.Ordered h -> Proposition.Ordered (push a h).
Proof.
  intros A E R O a h.
  ipso
    (pushing.under.preservation.order Ordered.Law.order.totality Ordered.Law.order.transitivity a h).
Qed.

(* Tree.Heap.Max.Law.pushing.preservation.rank *)
Theorem rank
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (a : A) (h : Heap A),
      Heap.Proposition.Ranked h -> Heap.Proposition.Ranked (push a h).
Proof.
  intros A E R O a h.
  ipso (pushing.under.preservation.rank (\precedes_or_equal_to) a h).
Qed.

End preservation. (* Tree.Heap.Max.Law.pushing.preservation *)

(* Tree.Heap.Max.Law.pushing.counting *)
Theorem counting
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (p : A -> \Bool) (a : A) (h : Heap A),
      List.count p ((push a h) \into \List[A]) = List.count p (a :: (h \into \List[A])).
Proof.
  intros A E R O p a h.
  ipso (pushing.under.counting (\precedes_or_equal_to) p a h).
Qed.

End pushing. (* Tree.Heap.Max.Law.pushing *)

Module popping. (* Tree.Heap.Max.Law.popping *)

Module under. (* Tree.Heap.Max.Law.popping.under *)

Module preservation. (* Tree.Heap.Max.Law.popping.under.preservation *)

(* Tree.Heap.Max.Law.popping.under.preservation.order *)
Theorem order
  : \forall {A : \Universe} {ordering : A -> A -> \Bool},
      (\forall (a : A) (b : A), ordering a b = true \Disjunction ordering b a = true) ->
      (\forall (a : A) (b : A) (c : A),
        ordering a b = true -> ordering b c = true -> ordering a c = true) ->
      \forall (h : Heap A),
        Proposition.Ordered.Under ordering h -> Proposition.Ordered.Under ordering (pop.under ordering h).
Proof.
  intros A ordering total transitive h s.
  let proof facto
    := @Tree.Heap.Min.Law.popping.under.preservation.order A (\swap ordering)
        (\fun (x : A) (y : A) . total y x)
        (\fun (x : A) (y : A) (z : A) . \swap (transitive z y x))
        h s.
  ipso facto.
Qed.

(* Tree.Heap.Max.Law.popping.under.preservation.rank *)
Theorem rank
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (h : Heap A),
      Heap.Proposition.Ranked h -> Heap.Proposition.Ranked (pop.under ordering h).
Proof.
  intros A ordering h g.
  ipso (Tree.Heap.Min.Law.popping.under.preservation.rank (\swap ordering) h g).
Qed.

End preservation. (* Tree.Heap.Max.Law.popping.under.preservation *)

(* Tree.Heap.Max.Law.popping.under.maximality *)
Theorem maximality
  : \forall {A : \Universe} {ordering : A -> A -> \Bool} (h : Heap A) (a : A),
      Proposition.Ordered.Under ordering h -> peek h = Some a
        -> Heap.Proposition.All (\fun (b : A) . ordering b a = true) (pop.under ordering h).
Proof.
  intros A ordering h a s e.
  let proof facto := @Tree.Heap.Min.Law.popping.under.minimality A (\swap ordering) h a s e.
  ipso facto.
Qed.

(* Tree.Heap.Max.Law.popping.under.counting *)
Theorem counting
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (p : A -> \Bool) (h : Heap A) (a : A),
      peek h = Some a ->
      List.count p (h \into \List[A])
      = List.count p (a :: ((pop.under ordering h) \into \List[A])).
Proof.
  intros A ordering p h a e.
  ipso (Tree.Heap.Min.Law.popping.under.counting (\swap ordering) p h a e).
Qed.

End under. (* Tree.Heap.Max.Law.popping.under *)

Module preservation. (* Tree.Heap.Max.Law.popping.preservation *)

(* Tree.Heap.Max.Law.popping.preservation.order *)
Theorem order
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (h : Heap A),
      Proposition.Ordered h -> Proposition.Ordered (pop h).
Proof.
  intros A E R O h.
  ipso
    (popping.under.preservation.order Ordered.Law.order.totality Ordered.Law.order.transitivity
      h).
Qed.

(* Tree.Heap.Max.Law.popping.preservation.rank *)
Theorem rank
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (h : Heap A),
      Heap.Proposition.Ranked h -> Heap.Proposition.Ranked (pop h).
Proof.
  intros A E R O h.
  ipso (popping.under.preservation.rank (\precedes_or_equal_to) h).
Qed.

End preservation. (* Tree.Heap.Max.Law.popping.preservation *)

(* Tree.Heap.Max.Law.popping.maximality *)
Theorem maximality
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (h : Heap A) (a : A),
      Proposition.Ordered h -> peek h = Some a
      -> Heap.Proposition.All (\fun (b : A) . (b \precedes_or_equal_to a) = true) (pop h).
Proof.
  intros A E R O h a.
  ipso (popping.under.maximality (ordering := (\precedes_or_equal_to)) h a).
Qed.

(* Tree.Heap.Max.Law.popping.counting *)
Theorem counting
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered.Ordered R}
      (p : A -> \Bool) (h : Heap A) (a : A),
      peek h = Some a
      -> List.count p (h \into \List[A]) = List.count p (a :: ((pop h) \into \List[A])).
Proof.
  intros A E R O p h a.
  ipso (popping.under.counting (\precedes_or_equal_to) p h a).
Qed.

End popping. (* Tree.Heap.Max.Law.popping *)

End Law. (* Tree.Heap.Max.Law *)

End Max. (* Tree.Heap.Max *)

End Heap. (* Tree.Heap *)

#[export]
Abbreviation Heap := Heap.T.

End Tree. (* Tree *)

#[export]
Existing Instance Tree.Heap.Tree_Heap_into_list.

#[export]
Existing Instance Tree.Heap.Tree_Heap_iterable.

#[export]
Instance Tree_Heap_sized
  : \forall {A : \Universe}, Sized (Tree.Heap A) :=
  \fun (A : \Universe) .
    ({| Sized.cardinality :=
          \fun (h : Tree.Heap A) . \cardinality (h \into \List[A]) |}).

#[export]
Existing Instance Tree.Heap.Tree_Heap_membership.
