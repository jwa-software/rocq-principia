(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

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

(* No address is a cell of both heaps. *)
(* Memory.Heap.Disjoint *)
(* [Heap -> Heap -> \Prop] *)
Definition Disjoint := \fun (h1 : Heap) (h2 : Heap) .
  \forall (a : \Integer), Map.Avl.find a h1 = None \Disjunction Map.Avl.find a h2 = None.

(* The cells of both heaps; an address of both keeps its value in [h1]. *)
(* Memory.Heap.union *)
(* [Heap -> Heap -> Heap] *)
Definition union := \fun (h1 : Heap) (h2 : Heap) .
  Map.Avl.union (\fun (v1 : \Integer) (v2 : \Integer) . v1) h1 h2.

(* The cells [a], [a \add 1], ..., which hold the values of [vs] in order. *)
(* Memory.Heap.block *)
(* [\Integer -> \List.Plus[\Integer] -> Heap] *)
Fixpoint block (a : \Integer) (vs : \List.Plus[\Integer]) : Heap :=
  match vs with
  | List.Plus.Singleton v => Map.Avl.insert (a \product v) empty
  | List.Plus.Cons v vs'   => Map.Avl.insert (a \product v) (block (a \add 1)%z vs')
  end.

Module Law. (* Memory.Heap.Law *)

Module disjointness. (* Memory.Heap.Law.disjointness *)

(* Memory.Heap.Law.disjointness.symmetry *)
Theorem symmetry
  : \forall (h1 : Heap) (h2 : Heap), Disjoint h1 h2 -> Disjoint h2 h1.
Proof.
  intros h1 h2 d.
  apply \delta-reduction Disjoint to &d |- *.
  apply \beta-reduction to &d |- *.
  intro a.
  ipso (Disjunction.Law.commutativity (&d &a)).
Qed.

End disjointness. (* Memory.Heap.Law.disjointness *)

Module union. (* Memory.Heap.Law.union *)

(* The value at [a] in [union h1 h2] is the one in [h1], else the one in [h2]. *)
(* Memory.Heap.Law.union.retrieval *)
Theorem retrieval
  : \forall (h1 : Heap) (h2 : Heap) (a : \Integer),
      Map.Avl.find a (union h1 h2)
      = Option.adjoin (\fun (v1 : \Integer) (v2 : \Integer) . v1)
          (Map.Avl.find a h1) (Map.Avl.find a h2).
Proof.
  intros h1 h2 a.
  ipso (Map.Avl.Law.union.retrieval (\fun (v1 : \Integer) (v2 : \Integer) . v1) &a &h1 &h2).
Qed.

(* At an address of only one heap the value is that heap's, so the order of
 * two disjoint heaps does not matter.
 *)
(* Memory.Heap.Law.union.commutativity *)
Theorem commutativity
  : \forall (h1 : Heap) (h2 : Heap),
      Disjoint h1 h2 -> Map.Avl.Equivalent (union h1 h2) (union h2 h1).
Proof.
  intros h1 h2 d.
  apply \delta-reduction Map.Avl.Equivalent to |- *.
  apply \beta-reduction to |- *.
  intro a.
  let proof n := &d &a.
  leibniz
    -> (union.retrieval &h1 &h2 &a),
    -> (union.retrieval &h2 &h1 &a)
    in |- *.
  match (Map.Avl.find &a &h1) with | | v1 end; match (Map.Avl.find &a &h2) with | | v2 end;
    try? [quod idem est].
  (* Both heaps hold [a], which [n] excludes. *)
  match &n with | n1 | n2 end; quod est absurdum.
Qed.

(* Memory.Heap.Law.union.associativity *)
Theorem associativity
  : \forall (h1 : Heap) (h2 : Heap) (h3 : Heap),
      Map.Avl.Equivalent (union (union h1 h2) h3) (union h1 (union h2 h3)).
Proof.
  intros h1 h2 h3.
  apply \delta-reduction Map.Avl.Equivalent to |- *.
  apply \beta-reduction to |- *.
  intro a.
  let proof g
    : Semi.Group (\fun (v1 : \Integer) (v2 : \Integer) . v1)
    := {| Semi.Group.associativity
        := {| Associative.associativity
                := \fun (x : \Integer) (y : \Integer) (z : \Integer) . Identity.reflexivity x |} |}.
  euclid Map.Avl.find &a (union (union &h1 &h2) &h3)
    = Option.adjoin (\fun (v1 : \Integer) (v2 : \Integer) . v1)
        (Option.adjoin (\fun (v1 : \Integer) (v2 : \Integer) . v1)
          (Map.Avl.find &a &h1) (Map.Avl.find &a &h2))
        (Map.Avl.find &a &h3)
      per union.retrieval (union &h1 &h2) &h3 &a, union.retrieval &h1 &h2 &a
    = Option.adjoin (\fun (v1 : \Integer) (v2 : \Integer) . v1)
        (Map.Avl.find &a &h1)
        (Option.adjoin (\fun (v1 : \Integer) (v2 : \Integer) . v1)
          (Map.Avl.find &a &h2) (Map.Avl.find &a &h3))
      per Option.Law.adjoining.associativity (S := &g)
            (Map.Avl.find &a &h1) (Map.Avl.find &a &h2) (Map.Avl.find &a &h3)
    = Map.Avl.find &a (union &h1 (union &h2 &h3))
      per union.retrieval &h2 &h3 &a, union.retrieval &h1 (union &h2 &h3) &a.
Qed.

Module left. (* Memory.Heap.Law.union.left *)

(* A heap with no cell adds nothing to a union. *)
(* Memory.Heap.Law.union.left.identity *)
Theorem identity
  : \forall (h : Heap) (k : Heap),
      Map.Avl.Equivalent h empty -> Map.Avl.Equivalent (union h k) k.
Proof.
  intros h k e.
  apply \delta-reduction Map.Avl.Equivalent to |- *.
  apply \beta-reduction to |- *.
  intro a.
  euclid Map.Avl.find &a (union &h &k)
    = Option.adjoin (\fun (v1 : \Integer) (v2 : \Integer) . v1)
        (Map.Avl.find &a empty) (Map.Avl.find &a &k)
      per union.retrieval &h &k &a, &e &a
    = Map.Avl.find &a &k per definitionem.
Qed.

End left. (* Memory.Heap.Law.union.left *)

End union. (* Memory.Heap.Law.union *)

End Law. (* Memory.Heap.Law *)

End Heap. (* Memory.Heap *)

#[export]
Abbreviation Heap := Heap.T.

End Memory. (* Memory *)
