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
From Principia Require Import Types.Typeclass.Container.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Increment.
From Principia Require Import Types.Typeclass.Iterable.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Sized.

Local Unset Elimination Schemes.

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
  | Node : T A -> A -> T A -> Nat0.Fast -> T A.

Arguments Leaf {A}.
Arguments Node {A} l a r k.

Abbreviation Heap := T.

Local Open Scope principia_nat0_fast_scope.
Local Open Scope principia_list_scope.

(* The eliminator that [match ... per] takes, written out. *)
(* Tree.Heap.induction *)
Definition induction
  : \forall (A : \Universe) (P : Heap A -> \Prop),
      P Leaf ->
      (\forall (l : Heap A), P l ->
        \forall (a : A) (r : Heap A), P r -> \forall (k : Nat0.Fast), P (Node l a r k)) ->
      (\forall (h : Heap A), P h)
  := fun (A : \Universe) (P : Heap A -> \Prop) (base : P Leaf)
      (step : \forall (l : Heap A), P l ->
        \forall (a : A) (r : Heap A), P r -> \forall (k : Nat0.Fast), P (Node l a r k)) .
      fix go (h : Heap A) : P h :=
        match h with
        | Leaf         => base
        | Node l a r k => step l (go l) a r (go r) k
        end.

(* The stored rank, read in one step; a leaf has rank zero. *)
(* Tree.Heap.rank *)
(* [\forall {A : \Universe}, Heap A -> Nat0.Fast] *)
Definition rank := fun {A : \Universe} (h : Heap A) .
  match h with
  | Tree.Heap.Leaf         => Nat0.Fast.Zero
  | Tree.Heap.Node _ _ _ k => k
  end.

(* A node over [l] and [r] that puts the subtree of higher rank on the left. *)
(* Tree.Heap.node *)
(* [\forall {A : \Universe}, Heap A -> A -> Heap A -> Heap A] *)
Definition node := fun {A : \Universe} (l : Heap A) (a : A) (r : Heap A) .
  match ((rank l) <=> (rank r)) with
  | Comparison.Less    => Tree.Heap.Node r a l (\increment rank l)
  | Comparison.Equal   => Tree.Heap.Node l a r (\increment rank r)
  | Comparison.Greater => Tree.Heap.Node l a r (\increment rank r)
  end.

(* The element at the root, and [None] on a leaf. *)
(* Tree.Heap.top *)
(* [\forall {A : \Universe}, Heap A -> Option A] *)
Definition top := fun {A : \Universe} (h : Heap A) .
  match h with
  | Tree.Heap.Leaf         => None
  | Tree.Heap.Node _ a _ _ => Some a
  end.

Module convert. (* Tree.Heap.convert *)

Module into. (* Tree.Heap.convert.into *)

(* The elements as the tree holds them: the left subtree, the node's own,
 * then the right subtree.
 *)
(* Tree.Heap.convert.into.list *)
(* [\forall {A : \Universe}, Heap A -> \List[A]] *)
Fixpoint list {A : \Universe} (h : Heap A) : \List[A] :=
  match h with
  | Leaf         => []
  | Node l a r _ => list l ++ a :: list r
  end.

End into. (* Tree.Heap.convert.into *)

End convert. (* Tree.Heap.convert *)

(* [a] is an element of [h], read on the list of its elements. *)
(* Tree.Heap.Contains *)
(* [\forall {A : \Universe}, A -> Heap A -> \Prop] *)
Definition Contains := fun {A : \Universe} (a : A) (h : Heap A) .
  List.Contains a (convert.into.list h).

(* Tree.Heap.All *)
(* [\forall {A : \Universe}, (A -> \Prop) -> Heap A -> \Prop] *)
Fixpoint All {A : \Universe} (P : A -> \Prop) (h : Heap A) : \Prop :=
  match h with
  | Leaf         => \Verum
  | Node l a r _ => All P l \Conjunction P a \Conjunction All P r
  end.

(* The leftist property: each stored rank is one above the right subtree's,
 * and no right subtree has a higher rank than its left sibling.
 *)
(* Tree.Heap.Ranked *)
(* [\forall {A : \Universe}, Heap A -> \Prop] *)
Fixpoint Ranked {A : \Universe} (h : Heap A) : \Prop :=
  match h with
  | Leaf         => \Verum
  | Node l _ r k => k = (\increment rank r) \Conjunction rank r <= rank l \Conjunction Ranked l \Conjunction Ranked r
  end.

Module test. (* Tree.Heap.test *)

(* Whether [a] is an element of [h], read on the list of its elements. *)
(* Tree.Heap.test.member *)
(* [\forall {A : \Universe} {C : Comparable A}, A -> Heap A -> Bool] *)
Definition member := fun {A : \Universe} {C : Comparable A} (a : A) (h : Heap A) .
  List.test.member a (convert.into.list h).

End test. (* Tree.Heap.test *)

(* A heap walks as the list of its elements as the tree holds them. *)
Instance Tree_Heap_iterable
  : \forall {A : \Universe}, Iterable (Heap A) A :=
  fun (A : \Universe) .
    ({| Iterable.State := \List[A]
      ; Iterable.seed := fun (h : Heap A) . convert.into.list h
      ; Iterable.iterator :=
          {| Iterator.next := fun (l : \List[A]) . List.pop l ; Iterator.wf := List.wf |} |}).

Module Law. (* Tree.Heap.Law *)

Module quantification. (* Tree.Heap.Law.quantification *)

Module all. (* Tree.Heap.Law.quantification.all *)

(* Tree.Heap.Law.quantification.all.monotonicity *)
Theorem monotonicity
  : \forall {A : \Universe} {P : A -> \Prop} {Q : A -> \Prop} {h : Heap A},
      (\forall (a : A), P a -> Q a) -> All P h -> All Q h.
Proof.
  intros A P Q h weaker.
  match &h with | Leaf | Node (l by IHl) a (r by IHr) k end per Tree.Heap.induction.
  - ut supra.
  - intro p.
    let proof p0 := simpl &p.
    match &p0 with | pl p1 end.
    match &p1 with | pa pr end.
    simpl in |- *.
    ipso ((&IHl &pl) \conj ((&weaker &a &pa) \conj (&IHr &pr))).
Qed.

End all. (* Tree.Heap.Law.quantification.all *)

End quantification. (* Tree.Heap.Law.quantification *)

Module conversion. (* Tree.Heap.Law.conversion *)

(* Tree.Heap.Law.conversion.counting *)
Theorem counting
  : \forall {A : \Universe} (p : A -> Bool) (l : Heap A) (a : A) (r : Heap A) (k : Nat0.Fast),
      List.count p (convert.into.list (Node l a r k))
      = List.count p (convert.into.list l)
        \add (List.count p (a :: []) \add List.count p (convert.into.list r)).
Proof.
  intros A p l a r k.
  let proof e
    : convert.into.list (Node &l &a &r &k)
                  = convert.into.list &l ++ (&a :: []) ++ convert.into.list &r
    := Identity.reflexivity _.
  leibniz &e in |- *.
  leibniz (List.Law.counting.additivity.over.concatenation
            &p (convert.into.list &l) ((&a :: []) ++ convert.into.list &r)) in |- *.
  leibniz (List.Law.counting.additivity.over.concatenation
            &p (&a :: []) (convert.into.list &r)) in |- *.
  quod idem est.
Qed.

End conversion. (* Tree.Heap.Law.conversion *)

Module membership. (* Tree.Heap.Law.membership *)

(* Tree.Heap.Law.membership.reflection *)
Theorem reflection
  : \forall {A : \Universe} {C : Comparable A} (a : A) (h : Heap A),
      Assert (test.member a h) \Biconditional Contains a h.
Proof.
  intros A C a h.
  simpl test.member, Contains in |- *.
  ipso (List.Law.membership.reflection &a (convert.into.list &h)).
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Tree.Heap.Law.membership.reflection) :: known ().

End membership. (* Tree.Heap.Law.membership *)

(* A law of [Nat0] stated for [Nat0.Fast], which the proofs below share. *)
(* Tree.Heap.Law.addition_left_commutativity *)
Local Lemma addition_left_commutativity
  : \forall (x : Nat0.Fast) (y : Nat0.Fast) (z : Nat0.Fast), x \add (y \add z) = y \add (x \add z).
Proof.
  intros x y z.
  mutatis mutandis in |- *.
  ipso (Nat0.Law.addition.left.commutativity _ _ _).
Qed.

Module construction. (* Tree.Heap.Law.construction *)

(* Tree.Heap.Law.construction.quantification *)
Theorem quantification
  : \forall {A : \Universe} (P : A -> \Prop) (l : Heap A) (a : A) (r : Heap A),
      All P l -> P a -> All P r -> All P (node l a r).
Proof.
  intros A P l a r pl pa pr.
  simpl node in |- *.
  match ((rank &l) <=> (rank &r)) with | Less | Equal | Greater end.
  - simpl in |- *.
    ipso (&pr \conj (&pa \conj &pl)).
  - simpl in |- *.
    ipso (&pl \conj (&pa \conj &pr)).
  - simpl in |- *.
    ipso (&pl \conj (&pa \conj &pr)).
Qed.

(* Tree.Heap.Law.construction.counting *)
Theorem counting
  : \forall {A : \Universe} (p : A -> Bool) (l : Heap A) (a : A) (r : Heap A),
      List.count p (convert.into.list (node l a r))
      = List.count p (convert.into.list l)
        \add (List.count p (a :: []) \add List.count p (convert.into.list r)).
Proof.
  intros A p l a r.
  simpl node in |- *.
  match ((rank &l) <=> (rank &r)) with | Less | Equal | Greater end;
    try? [ipso (conversion.counting &p &l &a &r (\increment rank &r))].
  leibniz (conversion.counting &p &r &a &l (\increment rank &l)) in |- *.
  leibniz
    (Nat0.Fast.Law.addition.commutativity
      (List.count &p (&a :: [])) (List.count &p (convert.into.list &l)))
    in |- *.
  leibniz
    (addition_left_commutativity
      (List.count &p (convert.into.list &r))
      (List.count &p (convert.into.list &l))
      (List.count &p (&a :: [])))
    in |- *.
  leibniz
    (Nat0.Fast.Law.addition.commutativity
      (List.count &p (convert.into.list &r)) (List.count &p (&a :: [])))
    in |- *.
  quod idem est.
Qed.

(* Tree.Heap.Law.construction.rank *)
Theorem rank
  : \forall {A : \Universe} (l : Heap A) (a : A) (r : Heap A),
      Ranked l -> Ranked r -> Ranked (node l a r).
Proof.
  intros A l a r rl rr.
  simpl node in |- *.
  match ((rank &l) <=> (rank &r)) with | Less | Equal | Greater end |- c.
  - modus aequans (Ordered.Law.comparison.strict.specification (rank &l) (rank &r)), &c |- lt.
    simpl in |- *.
    ipso ((refl _) \conj ((_ \disj &lt) \conj (&rr \conj &rl))).
  - modus aequans (Ordered.Law.comparison.equality.specification (rank &l) (rank &r)), &c |- e.
    simpl in |- *.
    ipso ((refl _) \conj (((symm &e) \disj _) \conj (&rl \conj &rr))).
  - let proof t := Ordered.Law.comparison.antisymmetry (rank &r) (rank &l).
    leibniz &c in &t.
    simpl in &t.
    modus aequans (Ordered.Law.comparison.strict.specification (rank &r) (rank &l)), &t |- lt.
    simpl in |- *.
    ipso ((refl _) \conj ((_ \disj &lt) \conj (&rl \conj &rr))).
Qed.

End construction. (* Tree.Heap.Law.construction *)

Module iteration. (* Tree.Heap.Law.iteration *)

(* Tree.Heap.Law.iteration.specification *)
Theorem specification
  : \forall {A : \Universe} (h : Heap A),
      List.convert.from.iterator (Iterable.seed h) = convert.into.list h.
Proof.
  intros A h.
  ipso (List.Law.conversion.iterator.identity (convert.into.list &h)).
Qed.

End iteration. (* Tree.Heap.Law.iteration *)

End Law. (* Tree.Heap.Law *)

(* The heap whose root may come first under [le], so that [top] is the least element. *)
Module Min. (* Tree.Heap.Min *)

(* Heap order: each element may come before every element below it. *)
(* Tree.Heap.Min.Ordered *)
(* [\forall {A : \Universe}, (A -> A -> Bool) -> Heap A -> \Prop] *)
Fixpoint Ordered {A : \Universe} (le : A -> A -> Bool) (h : Heap A) : \Prop :=
  match h with
  | Leaf         => \Verum
  | Node l a r _ =>
      All (fun (b : A) . le a b = true) l
      \Conjunction All (fun (b : A) . le a b = true) r
      \Conjunction Ordered le l
      \Conjunction Ordered le r
  end.

(* [merge] walks down the right paths of both heaps and takes, at each step,
 * the root that may come first; the inner [fix] recurses on the second
 * heap alone.
 *)
(* Tree.Heap.Min.merge *)
(* [\forall {A : \Universe}, (A -> A -> Bool) -> Heap A -> Heap A -> Heap A] *)
Fixpoint merge {A : \Universe} (le : A -> A -> Bool) (h1 : Heap A) (h2 : Heap A) : Heap A :=
  match h1 with
  | Leaf            => h2
  | Node l1 a1 r1 _ =>
      (fix go (h2 : Heap A) : Heap A :=
        match h2 with
        | Leaf            => h1
        | Node l2 a2 r2 _ =>
            match le a1 a2 with
            | true  => node l1 a1 (merge le r1 h2)
            | false => node l2 a2 (go r2)
            end
        end) h2
  end.

(* Tree.Heap.Min.push *)
(* [\forall {A : \Universe}, (A -> A -> Bool) -> A -> Heap A -> Heap A] *)
Definition push := fun {A : \Universe} (le : A -> A -> Bool) (a : A) (h : Heap A) .
  merge le (node Leaf a Leaf) h.

(* The root, with the merge of its two subtrees, and [None] on a leaf. *)
(* Tree.Heap.Min.pop *)
(* [\forall {A : \Universe}, (A -> A -> Bool) -> Heap A -> Option (A \Product Heap A)] *)
Definition pop := fun {A : \Universe} (le : A -> A -> Bool) (h : Heap A) .
  match h return Option (A \Product Heap A) with
  | Leaf         => None
  | Node l a r _ => Some (a \product (merge le l r))
  end.

Module Law. (* Tree.Heap.Min.Law *)

Module construction. (* Tree.Heap.Min.Law.construction *)

(* Tree.Heap.Min.Law.construction.order *)
Theorem order
  : \forall {A : \Universe} {le : A -> A -> Bool} (l : Heap A) (a : A) (r : Heap A),
      All (fun (b : A) . le a b = true) l ->
      All (fun (b : A) . le a b = true) r ->
      Ordered le l -> Ordered le r -> Ordered le (node l a r).
Proof.
  intros A le l a r al ar sl sr.
  simpl node in |- *.
  match ((rank &l) <=> (rank &r)) with | Less | Equal | Greater end.
  - simpl in |- *.
    ipso (&ar \conj (&al \conj (&sr \conj &sl))).
  - simpl in |- *.
    ipso (&al \conj (&ar \conj (&sl \conj &sr))).
  - simpl in |- *.
    ipso (&al \conj (&ar \conj (&sl \conj &sr))).
Qed.

End construction. (* Tree.Heap.Min.Law.construction *)

Module top. (* Tree.Heap.Min.Law.top *)

(* Tree.Heap.Min.Law.top.minimality *)
Theorem minimality
  : \forall {A : \Universe} {le : A -> A -> Bool},
      (\forall (a : A) (b : A), le a b = true \Disjunction le b a = true) ->
      \forall (h : Heap A) (m : A),
        Ordered le h -> top h = Some m -> All (fun (b : A) . le m b = true) h.
Proof.
  intros A le total h m s e.
  match &h with | | l a r k end; try? [quod est absurdum].
  simpl in &e.
  let proof am := Option.Law.some.injectivity &e.
  let proof s0 := simpl &s.
  match &s0 with | al s1 end.
  match &s1 with | ar _ end.
  lemma aa : &le &a &a = true.
  {
    match (&total &a &a) with | t | t end; ipso &t.
  }
  leibniz <- &am in |- *.
  simpl in |- *.
  ipso (&al \conj (&aa \conj &ar)).
Qed.

End top. (* Tree.Heap.Min.Law.top *)

Module merging. (* Tree.Heap.Min.Law.merging *)

Module left. (* Tree.Heap.Min.Law.merging.left *)

(* Tree.Heap.Min.Law.merging.left.identity *)
Theorem identity
  : \forall {A : \Universe} (le : A -> A -> Bool) (h : Heap A), merge le Leaf h = h.
Proof.
  intros A le h.
  quod idem est.
Qed.

(* Tree.Heap.Min.Law.merging.left.specification *)
Theorem specification
  : \forall {A : \Universe} (le : A -> A -> Bool)
      (l1 : Heap A) (a1 : A) (r1 : Heap A) (k1 : Nat0.Fast)
      (l2 : Heap A) (a2 : A) (r2 : Heap A) (k2 : Nat0.Fast),
      le a1 a2 = true ->
      merge le (Node l1 a1 r1 k1) (Node l2 a2 r2 k2)
      = node l1 a1 (merge le r1 (Node l2 a2 r2 k2)).
Proof.
  intros A le l1 a1 r1 k1 l2 a2 r2 k2 c.
  simpl in |- *.
  leibniz &c in |- *.
  quod idem est.
Qed.

End left. (* Tree.Heap.Min.Law.merging.left *)

Module right. (* Tree.Heap.Min.Law.merging.right *)

(* Tree.Heap.Min.Law.merging.right.identity *)
Theorem identity
  : \forall {A : \Universe} (le : A -> A -> Bool) (h : Heap A), merge le h Leaf = h.
Proof.
  intros A le h.
  match &h with | | l a r k end; quod idem est.
Qed.

(* Tree.Heap.Min.Law.merging.right.specification *)
Theorem specification
  : \forall {A : \Universe} (le : A -> A -> Bool)
      (l1 : Heap A) (a1 : A) (r1 : Heap A) (k1 : Nat0.Fast)
      (l2 : Heap A) (a2 : A) (r2 : Heap A) (k2 : Nat0.Fast),
      le a1 a2 = false ->
      merge le (Node l1 a1 r1 k1) (Node l2 a2 r2 k2)
      = node l2 a2 (merge le (Node l1 a1 r1 k1) r2).
Proof.
  intros A le l1 a1 r1 k1 l2 a2 r2 k2 c.
  simpl in |- *.
  leibniz &c in |- *.
  quod idem est.
Qed.

End right. (* Tree.Heap.Min.Law.merging.right *)

Module preservation. (* Tree.Heap.Min.Law.merging.preservation *)

(* Tree.Heap.Min.Law.merging.preservation.quantification *)
Theorem quantification
  : \forall {A : \Universe} (le : A -> A -> Bool) (P : A -> \Prop) (h1 : Heap A) (h2 : Heap A),
      All P h1 -> All P h2 -> All P (merge le h1 h2).
Proof.
  intros A le P h1.
  match &h1 with | Leaf | Node (l1 by _) a1 (r1 by IH1) k1 end per Tree.Heap.induction.
  - intros h2 p1 p2.
    leibniz (merging.left.identity &le &h2) in |- *.
    ipso &p2.
  - intro h2.
    match &h2 with | Leaf | Node (l2 by _) a2 (r2 by IH2) k2 end per Tree.Heap.induction.
    + intros p1 p2.
      leibniz (merging.right.identity &le (Node &l1 &a1 &r1 &k1)) in |- *.
      ipso &p1.
    + intros p1 p2.
      let proof q1 := simpl &p1.
      match &q1 with | pl1 q1' end.
      match &q1' with | pa1 pr1 end.
      let proof q2 := simpl &p2.
      match &q2 with | pl2 q2' end.
      match &q2' with | pa2 pr2 end.
      match (&le &a1 &a2) with | | end |- c.
      * leibniz (merging.left.specification &le &l1 &a1 &r1 &k1 &l2 &a2 &r2 &k2 &c) in |- *.
        let proof facto
          := Tree.Heap.Law.construction.quantification &P &l1 &a1 _ &pl1 &pa1 (&IH1 _ &pr1 &p2).
        ipso facto.
      * leibniz (merging.right.specification &le &l1 &a1 &r1 &k1 &l2 &a2 &r2 &k2 &c) in |- *.
        let proof facto := Tree.Heap.Law.construction.quantification &P &l2 &a2 _ &pl2 &pa2 (&IH2 &p1 &pr2).
        ipso facto.
Qed.

(* Tree.Heap.Min.Law.merging.preservation.order *)
Theorem order
  : \forall {A : \Universe} {le : A -> A -> Bool},
      (\forall (a : A) (b : A), le a b = true \Disjunction le b a = true) ->
      (\forall (a : A) (b : A) (c : A), le a b = true -> le b c = true -> le a c = true) ->
      \forall (h1 : Heap A) (h2 : Heap A),
        Ordered le h1 -> Ordered le h2 -> Ordered le (merge le h1 h2).
Proof.
  intros A le total transitive h1.
  match &h1 with | Leaf | Node (l1 by _) a1 (r1 by IH1) k1 end per Tree.Heap.induction.
  - intros h2 s1 s2.
    leibniz (merging.left.identity &le &h2) in |- *.
    ipso &s2.
  - intro h2.
    match &h2 with | Leaf | Node (l2 by _) a2 (r2 by IH2) k2 end per Tree.Heap.induction.
    + intros s1 s2.
      leibniz (merging.right.identity &le (Node &l1 &a1 &r1 &k1)) in |- *.
      ipso &s1.
    + intros s1 s2.
      let proof m1
        := top.minimality &total (Node &l1 &a1 &r1 &k1) &a1 &s1 (Identity.reflexivity _).
      let proof m2
        := top.minimality &total (Node &l2 &a2 &r2 &k2) &a2 &s2 (Identity.reflexivity _).
      let proof q1 := simpl &s1.
      match &q1 with | al1 q1' end.
      match &q1' with | ar1 q1'' end.
      match &q1'' with | sl1 sr1 end.
      let proof q2 := simpl &s2.
      match &q2 with | al2 q2' end.
      match &q2' with | ar2 q2'' end.
      match &q2'' with | sl2 sr2 end.
      match (&le &a1 &a2) with | | end |- c.
      * leibniz (merging.left.specification &le &l1 &a1 &r1 &k1 &l2 &a2 &r2 &k2 &c) in |- *.
        let proof b2
          : All (fun (b : &A) . &le &a1 b = true) (Node &l2 &a2 &r2 &k2)
          := Tree.Heap.Law.quantification.all.monotonicity
              (fun (b : &A) (t : &le &a2 b = true) . &transitive &a1 &a2 b &c t) &m2.
        let proof facto
          := construction.order &l1 &a1 _
              &al1 (merging.preservation.quantification &le _ &r1 _ &ar1 &b2)
              &sl1 (&IH1 _ &sr1 &s2).
        ipso facto.
      * lemma d : &le &a2 &a1 = true.
        {
          match (&total &a1 &a2) with | t | t end.
          + leibniz &c in &t.
            ex &t quodlibet.
          + ipso &t.
        }
        leibniz (merging.right.specification &le &l1 &a1 &r1 &k1 &l2 &a2 &r2 &k2 &c) in |- *.
        let proof b1
          : All (fun (b : &A) . &le &a2 b = true) (Node &l1 &a1 &r1 &k1)
          := Tree.Heap.Law.quantification.all.monotonicity
              (fun (b : &A) (t : &le &a1 b = true) . &transitive &a2 &a1 b &d t) &m1.
        let proof facto
          := construction.order &l2 &a2 _
              &al2 (merging.preservation.quantification &le _ _ &r2 &b1 &ar2)
              &sl2 (&IH2 &s1 &sr2).
        ipso facto.
Qed.

(* Tree.Heap.Min.Law.merging.preservation.rank *)
Theorem rank
  : \forall {A : \Universe} (le : A -> A -> Bool) (h1 : Heap A) (h2 : Heap A),
      Ranked h1 -> Ranked h2 -> Ranked (merge le h1 h2).
Proof.
  intros A le h1.
  match &h1 with | Leaf | Node (l1 by _) a1 (r1 by IH1) k1 end per Tree.Heap.induction.
  - intros h2 g1 g2.
    leibniz (merging.left.identity &le &h2) in |- *.
    ipso &g2.
  - intro h2.
    match &h2 with | Leaf | Node (l2 by _) a2 (r2 by IH2) k2 end per Tree.Heap.induction.
    + intros g1 g2.
      leibniz (merging.right.identity &le (Node &l1 &a1 &r1 &k1)) in |- *.
      ipso &g1.
    + intros g1 g2.
      let proof q1 := simpl &g1.
      match &q1 with | _ q1' end.
      match &q1' with | _ q1'' end.
      match &q1'' with | gl1 gr1 end.
      let proof q2 := simpl &g2.
      match &q2 with | _ q2' end.
      match &q2' with | _ q2'' end.
      match &q2'' with | gl2 gr2 end.
      match (&le &a1 &a2) with | | end |- c.
      * leibniz (merging.left.specification &le &l1 &a1 &r1 &k1 &l2 &a2 &r2 &k2 &c) in |- *.
        ipso (Tree.Heap.Law.construction.rank &l1 &a1 _ &gl1 (&IH1 _ &gr1 &g2)).
      * leibniz (merging.right.specification &le &l1 &a1 &r1 &k1 &l2 &a2 &r2 &k2 &c) in |- *.
        ipso (Tree.Heap.Law.construction.rank &l2 &a2 _ &gl2 (&IH2 &g1 &gr2)).
Qed.

End preservation. (* Tree.Heap.Min.Law.merging.preservation *)

(* Tree.Heap.Min.Law.merging.counting *)
Theorem counting
  : \forall {A : \Universe} (le : A -> A -> Bool) (p : A -> Bool) (h1 : Heap A) (h2 : Heap A),
      List.count p (convert.into.list (merge le h1 h2))
      = List.count p (convert.into.list h1) \add List.count p (convert.into.list h2).
Proof.
  intros A le p h1.
  match &h1 with | Leaf | Node (l1 by _) a1 (r1 by IH1) k1 end per Tree.Heap.induction.
  - intro h2.
    leibniz (merging.left.identity &le &h2) in |- *.
    quod idem est.
  - intro h2.
    match &h2 with | Leaf | Node (l2 by _) a2 (r2 by IH2) k2 end per Tree.Heap.induction.
    + leibniz (merging.right.identity &le (Node &l1 &a1 &r1 &k1)) in |- *.
      match (Nat0.Fast.Law.addition.identity (List.count &p (convert.into.list (Node &l1 &a1 &r1 &k1))))
        with | _ z end.
      let proof e
        : List.count &p (convert.into.list (@Leaf &A)) = Nat0.Fast.Zero
        := Identity.reflexivity _.
      leibniz &e, &z in |- *.
      quod idem est.
    + match (&le &a1 &a2) with | | end |- c.
      * leibniz (merging.left.specification &le &l1 &a1 &r1 &k1 &l2 &a2 &r2 &k2 &c) in |- *.
        leibniz (Tree.Heap.Law.construction.counting &p &l1 &a1 (merge &le &r1 (Node &l2 &a2 &r2 &k2)))
          in |- *.
        leibniz (&IH1 (Node &l2 &a2 &r2 &k2)) in |- *.
        leibniz (Tree.Heap.Law.conversion.counting &p &l1 &a1 &r1 &k1) in |- *.
        leibniz
          (Nat0.Fast.Law.addition.associativity
            (List.count &p (convert.into.list &l1))
            (List.count &p (&a1 :: []) \add List.count &p (convert.into.list &r1))
            (List.count &p (convert.into.list (Node &l2 &a2 &r2 &k2))))
          in |- *.
        leibniz
          (Nat0.Fast.Law.addition.associativity
            (List.count &p (&a1 :: []))
            (List.count &p (convert.into.list &r1))
            (List.count &p (convert.into.list (Node &l2 &a2 &r2 &k2))))
          in |- *.
        quod idem est.
      * leibniz (merging.right.specification &le &l1 &a1 &r1 &k1 &l2 &a2 &r2 &k2 &c) in |- *.
        leibniz (Tree.Heap.Law.construction.counting &p &l2 &a2 (merge &le (Node &l1 &a1 &r1 &k1) &r2))
          in |- *.
        leibniz &IH2 in |- *.
        leibniz (Tree.Heap.Law.conversion.counting &p &l2 &a2 &r2 &k2) in |- *.
        leibniz
          (Tree.Heap.Law.addition_left_commutativity
            (List.count &p (&a2 :: []))
            (List.count &p (convert.into.list (Node &l1 &a1 &r1 &k1)))
            (List.count &p (convert.into.list &r2)))
          in |- *.
        leibniz
          (Tree.Heap.Law.addition_left_commutativity
            (List.count &p (convert.into.list &l2))
            (List.count &p (convert.into.list (Node &l1 &a1 &r1 &k1)))
            (List.count &p (&a2 :: []) \add List.count &p (convert.into.list &r2)))
          in |- *.
        quod idem est.
Qed.

End merging. (* Tree.Heap.Min.Law.merging *)

Module pushing. (* Tree.Heap.Min.Law.pushing *)

Module preservation. (* Tree.Heap.Min.Law.pushing.preservation *)

(* Tree.Heap.Min.Law.pushing.preservation.order *)
Theorem order
  : \forall {A : \Universe} {le : A -> A -> Bool},
      (\forall (a : A) (b : A), le a b = true \Disjunction le b a = true) ->
      (\forall (a : A) (b : A) (c : A), le a b = true -> le b c = true -> le a c = true) ->
      \forall (a : A) (h : Heap A), Ordered le h -> Ordered le (push le a h).
Proof.
  intros A le total transitive a h s.
  simpl push in |- *.
  let proof facto
    := merging.preservation.order &total &transitive _ _
        (construction.order Leaf &a Leaf I I I I) &s.
  ipso facto.
Qed.

(* Tree.Heap.Min.Law.pushing.preservation.rank *)
Theorem rank
  : \forall {A : \Universe} (le : A -> A -> Bool) (a : A) (h : Heap A),
      Ranked h -> Ranked (push le a h).
Proof.
  intros A le a h g.
  simpl push in |- *.
  let proof facto := merging.preservation.rank &le _ _ (Tree.Heap.Law.construction.rank Leaf &a Leaf I I) &g.
  ipso facto.
Qed.

End preservation. (* Tree.Heap.Min.Law.pushing.preservation *)

(* Tree.Heap.Min.Law.pushing.counting *)
Theorem counting
  : \forall {A : \Universe} (le : A -> A -> Bool) (p : A -> Bool) (a : A) (h : Heap A),
      List.count p (convert.into.list (push le a h)) = List.count p (a :: convert.into.list h).
Proof.
  intros A le p a h.
  simpl push in |- *.
  leibniz (merging.counting &le &p (node Leaf &a Leaf) &h) in |- *.
  let proof e
    : convert.into.list (node Leaf &a Leaf) = &a :: []
    := Identity.reflexivity _.
  let proof f
    : &a :: convert.into.list &h = (&a :: []) ++ convert.into.list &h
    := Identity.reflexivity _.
  leibniz &e, &f in |- *.
  leibniz (List.Law.counting.additivity.over.concatenation &p (&a :: []) (convert.into.list &h))
    in |- *.
  quod idem est.
Qed.

End pushing. (* Tree.Heap.Min.Law.pushing *)

Module popping. (* Tree.Heap.Min.Law.popping *)

Module preservation. (* Tree.Heap.Min.Law.popping.preservation *)

(* Tree.Heap.Min.Law.popping.preservation.order *)
Theorem order
  : \forall {A : \Universe} {le : A -> A -> Bool},
      (\forall (a : A) (b : A), le a b = true \Disjunction le b a = true) ->
      (\forall (a : A) (b : A) (c : A), le a b = true -> le b c = true -> le a c = true) ->
      \forall (h : Heap A) (a : A) (h' : Heap A),
        Ordered le h -> pop le h = Some (a \product h') -> Ordered le h'.
Proof.
  intros A le total transitive h a h' s e.
  match &h with | | l b r k end; try? [quod est absurdum].
  simpl in &e.
  let proof f := Option.Law.some.injectivity &e.
  match (Product.Law.introduction.injectivity &f) with | _ g end.
  leibniz <- &g in |- *.
  let proof s0 := simpl &s.
  match &s0 with | _ s1 end.
  match &s1 with | _ s2 end.
  match &s2 with | sl sr end.
  ipso (merging.preservation.order &total &transitive _ _ &sl &sr).
Qed.

(* Tree.Heap.Min.Law.popping.preservation.rank *)
Theorem rank
  : \forall {A : \Universe} (le : A -> A -> Bool) (h : Heap A) (a : A) (h' : Heap A),
      Ranked h -> pop le h = Some (a \product h') -> Ranked h'.
Proof.
  intros A le h a h' g e.
  match &h with | | l b r k end; try? [quod est absurdum].
  simpl in &e.
  let proof f := Option.Law.some.injectivity &e.
  match (Product.Law.introduction.injectivity &f) with | _ d end.
  leibniz <- &d in |- *.
  let proof g0 := simpl &g.
  match &g0 with | _ g1 end.
  match &g1 with | _ g2 end.
  match &g2 with | gl gr end.
  ipso (merging.preservation.rank &le _ _ &gl &gr).
Qed.

End preservation. (* Tree.Heap.Min.Law.popping.preservation *)

(* Tree.Heap.Min.Law.popping.minimality *)
Theorem minimality
  : \forall {A : \Universe} {le : A -> A -> Bool} (h : Heap A) (a : A) (h' : Heap A),
      Ordered le h -> pop le h = Some (a \product h') -> All (fun (b : A) . le a b = true) h'.
Proof.
  intros A le h a h' s e.
  match &h with | | l b r k end; try? [quod est absurdum].
  simpl in &e.
  let proof f := Option.Law.some.injectivity &e.
  match (Product.Law.introduction.injectivity &f) with | ba g end.
  leibniz <- &g, <- &ba in |- *.
  let proof s0 := simpl &s.
  match &s0 with | al s1 end.
  match &s1 with | ar _ end.
  ipso (merging.preservation.quantification &le _ _ _ &al &ar).
Qed.

(* Tree.Heap.Min.Law.popping.counting *)
Theorem counting
  : \forall {A : \Universe} (le : A -> A -> Bool) (p : A -> Bool) (h : Heap A) (a : A) (h' : Heap A),
      pop le h = Some (a \product h') ->
      List.count p (convert.into.list h) = List.count p (a :: convert.into.list h').
Proof.
  intros A le p h a h' e.
  match &h with | | l b r k end; try? [quod est absurdum].
  simpl in &e.
  let proof f := Option.Law.some.injectivity &e.
  match (Product.Law.introduction.injectivity &f) with | ba g end.
  leibniz <- &g, <- &ba in |- *.
  leibniz (Tree.Heap.Law.conversion.counting &p &l &b &r &k) in |- *.
  let proof d
    : &b :: convert.into.list (merge &le &l &r)
                  = (&b :: []) ++ convert.into.list (merge &le &l &r)
    := Identity.reflexivity _.
  leibniz &d in |- *.
  leibniz
    (List.Law.counting.additivity.over.concatenation
      &p (&b :: []) (convert.into.list (merge &le &l &r)))
    in |- *.
  leibniz (merging.counting &le &p &l &r) in |- *.
  leibniz
    (Tree.Heap.Law.addition_left_commutativity
      (List.count &p (convert.into.list &l))
      (List.count &p (&b :: []))
      (List.count &p (convert.into.list &r)))
    in |- *.
  quod idem est.
Qed.

End popping. (* Tree.Heap.Min.Law.popping *)

End Law. (* Tree.Heap.Min.Law *)

End Min. (* Tree.Heap.Min *)

(* The heap whose root may come last under [le], so that [top] is the
 * greatest element; each operation is [Min]'s under the converse order.
 *)
Module Max. (* Tree.Heap.Max *)

(* Tree.Heap.Max.Ordered *)
(* [\forall {A : \Universe}, (A -> A -> Bool) -> Heap A -> \Prop] *)
Definition Ordered := fun {A : \Universe} (le : A -> A -> Bool) (h : Heap A) .
  Min.Ordered (fun (x : A) (y : A) . le y x) h.

(* Tree.Heap.Max.merge *)
(* [\forall {A : \Universe}, (A -> A -> Bool) -> Heap A -> Heap A -> Heap A] *)
Definition merge := fun {A : \Universe} (le : A -> A -> Bool) (h1 : Heap A) (h2 : Heap A) .
  Min.merge (fun (x : A) (y : A) . le y x) h1 h2.

(* Tree.Heap.Max.push *)
(* [\forall {A : \Universe}, (A -> A -> Bool) -> A -> Heap A -> Heap A] *)
Definition push := fun {A : \Universe} (le : A -> A -> Bool) (a : A) (h : Heap A) .
  Min.push (fun (x : A) (y : A) . le y x) a h.

(* Tree.Heap.Max.pop *)
(* [\forall {A : \Universe}, (A -> A -> Bool) -> Heap A -> Option (A \Product Heap A)] *)
Definition pop := fun {A : \Universe} (le : A -> A -> Bool) (h : Heap A) .
  Min.pop (fun (x : A) (y : A) . le y x) h.

Module Law. (* Tree.Heap.Max.Law *)

Module construction. (* Tree.Heap.Max.Law.construction *)

(* Tree.Heap.Max.Law.construction.order *)
Theorem order
  : \forall {A : \Universe} {le : A -> A -> Bool} (l : Heap A) (a : A) (r : Heap A),
      All (fun (b : A) . le b a = true) l ->
      All (fun (b : A) . le b a = true) r ->
      Ordered le l -> Ordered le r -> Ordered le (node l a r).
Proof.
  intros A le l a r al ar sl sr.
  let proof facto
    := @Tree.Heap.Min.Law.construction.order &A (fun (x : &A) (y : &A) . &le y x) &l &a &r &al &ar &sl &sr.
  ipso facto.
Qed.

End construction. (* Tree.Heap.Max.Law.construction *)

Module top. (* Tree.Heap.Max.Law.top *)

(* Tree.Heap.Max.Law.top.maximality *)
Theorem maximality
  : \forall {A : \Universe} {le : A -> A -> Bool},
      (\forall (a : A) (b : A), le a b = true \Disjunction le b a = true) ->
      \forall (h : Heap A) (m : A),
        Ordered le h -> top h = Some m -> All (fun (b : A) . le b m = true) h.
Proof.
  intros A le total h m s e.
  let proof facto
    := @Tree.Heap.Min.Law.top.minimality &A (fun (x : &A) (y : &A) . &le y x)
        (fun (x : &A) (y : &A) . &total y x) &h &m &s &e.
  ipso facto.
Qed.

End top. (* Tree.Heap.Max.Law.top *)

Module merging. (* Tree.Heap.Max.Law.merging *)

Module left. (* Tree.Heap.Max.Law.merging.left *)

(* Tree.Heap.Max.Law.merging.left.identity *)
Theorem identity
  : \forall {A : \Universe} (le : A -> A -> Bool) (h : Heap A), merge le Leaf h = h.
Proof.
  intros A le h.
  ipso (Tree.Heap.Min.Law.merging.left.identity (fun (x : &A) (y : &A) . &le y x) &h).
Qed.

(* Tree.Heap.Max.Law.merging.left.specification *)
Theorem specification
  : \forall {A : \Universe} (le : A -> A -> Bool)
      (l1 : Heap A) (a1 : A) (r1 : Heap A) (k1 : Nat0.Fast)
      (l2 : Heap A) (a2 : A) (r2 : Heap A) (k2 : Nat0.Fast),
      le a2 a1 = true ->
      merge le (Node l1 a1 r1 k1) (Node l2 a2 r2 k2)
      = node l1 a1 (merge le r1 (Node l2 a2 r2 k2)).
Proof.
  intros A le l1 a1 r1 k1 l2 a2 r2 k2 c.
  let proof facto
    := Tree.Heap.Min.Law.merging.left.specification (fun (x : &A) (y : &A) . &le y x)
        &l1 &a1 &r1 &k1 &l2 &a2 &r2 &k2 &c.
  ipso facto.
Qed.

End left. (* Tree.Heap.Max.Law.merging.left *)

Module right. (* Tree.Heap.Max.Law.merging.right *)

(* Tree.Heap.Max.Law.merging.right.identity *)
Theorem identity
  : \forall {A : \Universe} (le : A -> A -> Bool) (h : Heap A), merge le h Leaf = h.
Proof.
  intros A le h.
  ipso (Tree.Heap.Min.Law.merging.right.identity (fun (x : &A) (y : &A) . &le y x) &h).
Qed.

(* Tree.Heap.Max.Law.merging.right.specification *)
Theorem specification
  : \forall {A : \Universe} (le : A -> A -> Bool)
      (l1 : Heap A) (a1 : A) (r1 : Heap A) (k1 : Nat0.Fast)
      (l2 : Heap A) (a2 : A) (r2 : Heap A) (k2 : Nat0.Fast),
      le a2 a1 = false ->
      merge le (Node l1 a1 r1 k1) (Node l2 a2 r2 k2)
      = node l2 a2 (merge le (Node l1 a1 r1 k1) r2).
Proof.
  intros A le l1 a1 r1 k1 l2 a2 r2 k2 c.
  let proof facto
    := Tree.Heap.Min.Law.merging.right.specification (fun (x : &A) (y : &A) . &le y x)
        &l1 &a1 &r1 &k1 &l2 &a2 &r2 &k2 &c.
  ipso facto.
Qed.

End right. (* Tree.Heap.Max.Law.merging.right *)

Module preservation. (* Tree.Heap.Max.Law.merging.preservation *)

(* Tree.Heap.Max.Law.merging.preservation.quantification *)
Theorem quantification
  : \forall {A : \Universe} (le : A -> A -> Bool) (P : A -> \Prop) (h1 : Heap A) (h2 : Heap A),
      All P h1 -> All P h2 -> All P (merge le h1 h2).
Proof.
  intros A le P h1 h2 p1 p2.
  let proof facto
    := Tree.Heap.Min.Law.merging.preservation.quantification (fun (x : &A) (y : &A) . &le y x)
        &P &h1 &h2 &p1 &p2.
  ipso facto.
Qed.

(* Tree.Heap.Max.Law.merging.preservation.order *)
Theorem order
  : \forall {A : \Universe} {le : A -> A -> Bool},
      (\forall (a : A) (b : A), le a b = true \Disjunction le b a = true) ->
      (\forall (a : A) (b : A) (c : A), le a b = true -> le b c = true -> le a c = true) ->
      \forall (h1 : Heap A) (h2 : Heap A),
        Ordered le h1 -> Ordered le h2 -> Ordered le (merge le h1 h2).
Proof.
  intros A le total transitive h1 h2 s1 s2.
  let proof facto
    := @Tree.Heap.Min.Law.merging.preservation.order &A (fun (x : &A) (y : &A) . &le y x)
        (fun (x : &A) (y : &A) . &total y x)
        (fun (x : &A) (y : &A) (z : &A) (u : &le y x = true) (v : &le z y = true) .
          &transitive z y x v u)
        &h1 &h2 &s1 &s2.
  ipso facto.
Qed.

(* Tree.Heap.Max.Law.merging.preservation.rank *)
Theorem rank
  : \forall {A : \Universe} (le : A -> A -> Bool) (h1 : Heap A) (h2 : Heap A),
      Ranked h1 -> Ranked h2 -> Ranked (merge le h1 h2).
Proof.
  intros A le h1 h2 g1 g2.
  let proof facto
    := Tree.Heap.Min.Law.merging.preservation.rank (fun (x : &A) (y : &A) . &le y x) &h1 &h2 &g1 &g2.
  ipso facto.
Qed.

End preservation. (* Tree.Heap.Max.Law.merging.preservation *)

(* Tree.Heap.Max.Law.merging.counting *)
Theorem counting
  : \forall {A : \Universe} (le : A -> A -> Bool) (p : A -> Bool) (h1 : Heap A) (h2 : Heap A),
      List.count p (convert.into.list (merge le h1 h2))
      = List.count p (convert.into.list h1) \add List.count p (convert.into.list h2).
Proof.
  intros A le p h1 h2.
  ipso (Tree.Heap.Min.Law.merging.counting (fun (x : &A) (y : &A) . &le y x) &p &h1 &h2).
Qed.

End merging. (* Tree.Heap.Max.Law.merging *)

Module pushing. (* Tree.Heap.Max.Law.pushing *)

Module preservation. (* Tree.Heap.Max.Law.pushing.preservation *)

(* Tree.Heap.Max.Law.pushing.preservation.order *)
Theorem order
  : \forall {A : \Universe} {le : A -> A -> Bool},
      (\forall (a : A) (b : A), le a b = true \Disjunction le b a = true) ->
      (\forall (a : A) (b : A) (c : A), le a b = true -> le b c = true -> le a c = true) ->
      \forall (a : A) (h : Heap A), Ordered le h -> Ordered le (push le a h).
Proof.
  intros A le total transitive a h s.
  let proof facto
    := @Tree.Heap.Min.Law.pushing.preservation.order &A (fun (x : &A) (y : &A) . &le y x)
        (fun (x : &A) (y : &A) . &total y x)
        (fun (x : &A) (y : &A) (z : &A) (u : &le y x = true) (v : &le z y = true) .
          &transitive z y x v u)
        &a &h &s.
  ipso facto.
Qed.

(* Tree.Heap.Max.Law.pushing.preservation.rank *)
Theorem rank
  : \forall {A : \Universe} (le : A -> A -> Bool) (a : A) (h : Heap A),
      Ranked h -> Ranked (push le a h).
Proof.
  intros A le a h g.
  let proof facto := Tree.Heap.Min.Law.pushing.preservation.rank (fun (x : &A) (y : &A) . &le y x) &a &h &g.
  ipso facto.
Qed.

End preservation. (* Tree.Heap.Max.Law.pushing.preservation *)

(* Tree.Heap.Max.Law.pushing.counting *)
Theorem counting
  : \forall {A : \Universe} (le : A -> A -> Bool) (p : A -> Bool) (a : A) (h : Heap A),
      List.count p (convert.into.list (push le a h)) = List.count p (a :: convert.into.list h).
Proof.
  intros A le p a h.
  ipso (Tree.Heap.Min.Law.pushing.counting (fun (x : &A) (y : &A) . &le y x) &p &a &h).
Qed.

End pushing. (* Tree.Heap.Max.Law.pushing *)

Module popping. (* Tree.Heap.Max.Law.popping *)

Module preservation. (* Tree.Heap.Max.Law.popping.preservation *)

(* Tree.Heap.Max.Law.popping.preservation.order *)
Theorem order
  : \forall {A : \Universe} {le : A -> A -> Bool},
      (\forall (a : A) (b : A), le a b = true \Disjunction le b a = true) ->
      (\forall (a : A) (b : A) (c : A), le a b = true -> le b c = true -> le a c = true) ->
      \forall (h : Heap A) (a : A) (h' : Heap A),
        Ordered le h -> pop le h = Some (a \product h') -> Ordered le h'.
Proof.
  intros A le total transitive h a h' s e.
  let proof facto
    := @Tree.Heap.Min.Law.popping.preservation.order &A (fun (x : &A) (y : &A) . &le y x)
        (fun (x : &A) (y : &A) . &total y x)
        (fun (x : &A) (y : &A) (z : &A) (u : &le y x = true) (v : &le z y = true) .
          &transitive z y x v u)
        &h &a &h' &s &e.
  ipso facto.
Qed.

(* Tree.Heap.Max.Law.popping.preservation.rank *)
Theorem rank
  : \forall {A : \Universe} (le : A -> A -> Bool) (h : Heap A) (a : A) (h' : Heap A),
      Ranked h -> pop le h = Some (a \product h') -> Ranked h'.
Proof.
  intros A le h a h' g e.
  let proof facto
    := Tree.Heap.Min.Law.popping.preservation.rank (fun (x : &A) (y : &A) . &le y x) &h &a &h' &g &e.
  ipso facto.
Qed.

End preservation. (* Tree.Heap.Max.Law.popping.preservation *)

(* Tree.Heap.Max.Law.popping.maximality *)
Theorem maximality
  : \forall {A : \Universe} {le : A -> A -> Bool} (h : Heap A) (a : A) (h' : Heap A),
      Ordered le h -> pop le h = Some (a \product h') -> All (fun (b : A) . le b a = true) h'.
Proof.
  intros A le h a h' s e.
  let proof facto := @Tree.Heap.Min.Law.popping.minimality &A (fun (x : &A) (y : &A) . &le y x) &h &a &h' &s &e.
  ipso facto.
Qed.

(* Tree.Heap.Max.Law.popping.counting *)
Theorem counting
  : \forall {A : \Universe} (le : A -> A -> Bool) (p : A -> Bool) (h : Heap A) (a : A) (h' : Heap A),
      pop le h = Some (a \product h') ->
      List.count p (convert.into.list h) = List.count p (a :: convert.into.list h').
Proof.
  intros A le p h a h' e.
  ipso (Tree.Heap.Min.Law.popping.counting (fun (x : &A) (y : &A) . &le y x) &p &h &a &h' &e).
Qed.

End popping. (* Tree.Heap.Max.Law.popping *)

End Law. (* Tree.Heap.Max.Law *)

End Max. (* Tree.Heap.Max *)

End Heap. (* Tree.Heap *)

Abbreviation Heap := Heap.T.

End Tree. (* Tree *)

Existing Instance Tree.Heap.Tree_Heap_iterable.

Instance Tree_Heap_sized
  : \forall {A : \Universe}, Sized (Tree.Heap A) :=
  fun (A : \Universe) .
    ({| Sized.cardinality :=
          fun (h : Tree.Heap A) . \cardinality (Tree.Heap.convert.into.list h) |}).

Instance Tree_Heap_container
  : \forall {A : \Universe}, Container (Tree.Heap A) A :=
  fun (A : \Universe) . ({| Container.Contains := @Tree.Heap.Contains A |}).
