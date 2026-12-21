(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Projection.
From Principia Require Import Algebra.Semi.Group.
From Principia Require Import Core.All.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Collection.List.Plus.
From Principia Require Import Types.Collection.Map.Avl.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Number.Integer.
From Principia Require Import Types.Typeclass.Add.
From Principia Require Import Types.Typeclass.Emptiable.

(* The memory of a program, where its pointers point. *)
Module Memory. (* Memory *)

(* A heap: finitely many cells, each an address that holds an integer. *)
Module Heap. (* Memory.Heap *)

(* Memory.Heap.T *)
(* [\Universe] *)
Definition T := Map.Avl \Integer \Integer.

#[export]
Abbreviation Heap := T.

(* The heap of no cell. *)
(* Memory.Heap.empty *)
(* [Heap] *)
Definition empty : Heap := \empty.

Module Proposition. (* Memory.Heap.Proposition *)

(* No address is a cell of both heaps. *)
(* Memory.Heap.Proposition.Disjoint *)
(* [Heap -> Heap -> \Prop] *)
Definition Disjoint := \fun (h1 : Heap) (h2 : Heap) .
  \forall (a : \Integer), Map.Avl.find a h1 = None \Disjunction Map.Avl.find a h2 = None.

End Proposition. (* Memory.Heap.Proposition *)

(* The cells of both heaps; an address of both keeps its value in [h1]. *)
(* Memory.Heap.union *)
(* [Heap -> Heap -> Heap] *)
Definition union := \fun (h1 : Heap) (h2 : Heap) .
  Map.Avl.union (\left) h1 h2.

(* The cells [a], [a \add 1], ..., which hold the values of [vs] in order. *)
(* Memory.Heap.block *)
(* [\Integer -> \List.Plus[\Integer] -> Heap] *)
Definition block := \fun (a : \Integer) (vs : \List.Plus[\Integer]) .
  List.fold.left
    (\swap Map.Avl.insert)
    empty
    ((fix go (a : \Integer) (vs : \List.Plus[\Integer]) (r : \List[\Integer \Product \Integer])
        {struct vs} : \List[\Integer \Product \Integer] :=
        match vs with
        | List.Plus.Singleton v => ((a \product v) :: r)%list
        | List.Plus.Cons v vs'  => go (a \add 1)%z vs' ((a \product v) :: r)%list
        end)
      a vs []%list).

Module Law. (* Memory.Heap.Law *)

Module block. (* Memory.Heap.Law.block *)

(* The loop of [block] puts the cells of [vs] from [a], reversed, in front of [r]. *)
#[local]
Lemma loop
  : \forall (vs : \List.Plus[\Integer]) (a : \Integer) (r : \List[\Integer \Product \Integer]),
      (fix go (a : \Integer) (vs : \List.Plus[\Integer]) (r : \List[\Integer \Product \Integer])
        {struct vs} : \List[\Integer \Product \Integer] :=
        match vs with
        | List.Plus.Singleton v => ((a \product v) :: r)%list
        | List.Plus.Cons v vs'  => go (a \add 1)%z vs' ((a \product v) :: r)%list
        end)
        a vs r
      = ((fix go (a : \Integer) (vs : \List.Plus[\Integer]) (r : \List[\Integer \Product \Integer])
           {struct vs} : \List[\Integer \Product \Integer] :=
           match vs with
           | List.Plus.Singleton v => ((a \product v) :: r)%list
           | List.Plus.Cons v vs'  => go (a \add 1)%z vs' ((a \product v) :: r)%list
           end)
           a vs []%list
        ++ r)%list.
Proof.
  intro vs.
  match vs with | Singleton v | Cons v (vs' by IH) end by List.Plus.induction.
  - intros a r.
    quod idem est.
  - intros a r.
    leibniz
      -> (IH (a \add 1)%z ((a \product v) :: r)%list),
      -> (IH (a \add 1)%z ((a \product v) :: [])%list)
      in |- *.
    ipso (symm (List.Law.concatenation.associativity _ ((a \product v) :: [])%list r)).
Qed.

Module case. (* Memory.Heap.Law.block.case *)

(* Memory.Heap.Law.block.case.base *)
Theorem base
  : \forall (a : \Integer) (v : \Integer),
      block a (List.Plus.Singleton v) = Map.Avl.insert (a \product v) empty.
Proof.
  intros a v.
  quod idem est.
Qed.

(* Memory.Heap.Law.block.case.recurrence *)
Theorem recurrence
  : \forall (a : \Integer) (v : \Integer) (vs : \List.Plus[\Integer]),
      block a (v :: vs)%list_plus = Map.Avl.insert (a \product v) (block (a \add 1)%z vs).
Proof.
  intros a v vs.
  apply \delta-reduction block to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  leibniz (block.loop vs (a \add 1)%z ((a \product v) :: [])%list) in |- *.
  ipso (List.Law.folding.left.composition.over.concatenation _ empty _ ((a \product v) :: [])%list).
Qed.

End case. (* Memory.Heap.Law.block.case *)

End block. (* Memory.Heap.Law.block *)

Module disjointness. (* Memory.Heap.Law.disjointness *)

(* Memory.Heap.Law.disjointness.symmetry *)
Theorem symmetry
  : \forall (h1 : Heap) (h2 : Heap), Proposition.Disjoint h1 h2 -> Proposition.Disjoint h2 h1.
Proof.
  intros h1 h2 d.
  apply \delta-reduction Proposition.Disjoint to d |- *.
  apply \beta-reduction to d |- *.
  intro a.
  ipso (Disjunction.Law.commutativity (d a)).
Qed.

End disjointness. (* Memory.Heap.Law.disjointness *)

Module union. (* Memory.Heap.Law.union *)

(* The value at [a] in [union h1 h2] is the one in [h1], else the one in [h2]. *)
(* Memory.Heap.Law.union.retrieval *)
Theorem retrieval
  : \forall (h1 : Heap) (h2 : Heap) (a : \Integer),
      Map.Avl.find a (union h1 h2)
      = Option.adjoin (\left)
          (Map.Avl.find a h1) (Map.Avl.find a h2).
Proof.
  intros h1 h2 a.
  ipso (Map.Avl.Law.union.retrieval (\left) a h1 h2).
Qed.

(* At an address of only one heap the value is that heap's, so the order of
 * two disjoint heaps does not matter.
 *)
(* Memory.Heap.Law.union.commutativity *)
Theorem commutativity
  : \forall (h1 : Heap) (h2 : Heap),
      Proposition.Disjoint h1 h2 -> Map.Avl.Proposition.Equivalent (union h1 h2) (union h2 h1).
Proof.
  intros h1 h2 d.
  apply \delta-reduction Map.Avl.Proposition.Equivalent to |- *.
  apply \beta-reduction to |- *.
  intro a.
  let proof n := d a.
  leibniz
    -> (union.retrieval h1 h2 a),
    -> (union.retrieval h2 h1 a)
    in |- *.
  match (Map.Avl.find a h1) with | | v1 end; match (Map.Avl.find a h2) with | | v2 end;
    try? [quod idem est].
  (* Both heaps hold [a], which [n] excludes. *)
  match n with | n1 | n2 end; quod est absurdum.
Qed.

(* Memory.Heap.Law.union.associativity *)
Theorem associativity
  : \forall (h1 : Heap) (h2 : Heap) (h3 : Heap),
      Map.Avl.Proposition.Equivalent (union (union h1 h2) h3) (union h1 (union h2 h3)).
Proof.
  intros h1 h2 h3.
  apply \delta-reduction Map.Avl.Proposition.Equivalent to |- *.
  apply \beta-reduction to |- *.
  intro a.
  euclid Map.Avl.find a (union (union h1 h2) h3)
    = Option.adjoin (\left)
        (Option.adjoin (\left)
          (Map.Avl.find a h1) (Map.Avl.find a h2))
        (Map.Avl.find a h3)
      per union.retrieval (union h1 h2) h3 a, union.retrieval h1 h2 a
    = Option.adjoin (\left)
        (Map.Avl.find a h1)
        (Option.adjoin (\left)
          (Map.Avl.find a h2) (Map.Avl.find a h3))
      per Option.Law.adjoining.associativity (S := Projection.Law.left.semi.group)
            (Map.Avl.find a h1) (Map.Avl.find a h2) (Map.Avl.find a h3)
    = Map.Avl.find a (union h1 (union h2 h3))
      per union.retrieval h2 h3 a, union.retrieval h1 (union h2 h3) a.
Qed.

Module left. (* Memory.Heap.Law.union.left *)

(* A heap with no cell adds nothing to a union. *)
(* Memory.Heap.Law.union.left.identity *)
Theorem identity
  : \forall (h : Heap) (k : Heap),
      Map.Avl.Proposition.Equivalent h empty -> Map.Avl.Proposition.Equivalent (union h k) k.
Proof.
  intros h k e.
  apply \delta-reduction Map.Avl.Proposition.Equivalent to |- *.
  apply \beta-reduction to |- *.
  intro a.
  euclid Map.Avl.find a (union h k)
    = Option.adjoin (\left)
        (Map.Avl.find a empty) (Map.Avl.find a k)
      per union.retrieval h k a, e a
    = Map.Avl.find a k per definitionem.
Qed.

End left. (* Memory.Heap.Law.union.left *)

End union. (* Memory.Heap.Law.union *)

End Law. (* Memory.Heap.Law *)

End Heap. (* Memory.Heap *)

#[export]
Abbreviation Heap := Heap.T.

End Memory. (* Memory *)
