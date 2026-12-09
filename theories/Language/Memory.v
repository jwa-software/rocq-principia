(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Semi.Group.
From Principia Require Import Core.All.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Collection.List.Plus.
From Principia Require Import Types.Collection.Map.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Number.Integer.

(* The memory of a program, where its pointers point. *)
Module Memory. (* Memory *)

(* A heap: finitely many cells, each an address that holds an integer. *)
Module Heap. (* Memory.Heap *)

(* Memory.Heap.T *)
(* [Type] *)
Definition T := Map.Sorted Integer Integer.

Abbreviation Heap := T.

(* The heap of no cell. *)
(* Memory.Heap.empty *)
(* [Heap] *)
Definition empty : Heap := Map.Sorted.empty.

(* No address is a cell of both heaps. *)
(* Memory.Heap.Disjoint *)
(* [Heap -> Heap -> Prop] *)
Definition Disjoint := fun (h1 : Heap) (h2 : Heap) .
  forall (a : Integer), Map.Sorted.find a h1 = None \/ Map.Sorted.find a h2 = None.

(* The cells of both heaps; an address of both keeps its value in [h1]. *)
(* Memory.Heap.union *)
(* [Heap -> Heap -> Heap] *)
Definition union := fun (h1 : Heap) (h2 : Heap) .
  Map.Sorted.union (fun (v1 : Integer) (v2 : Integer) . v1) h1 h2.

(* The cells [a], [a + 1], ..., which hold the values of [vs] in order. *)
(* Memory.Heap.block *)
(* [Integer -> List+ Integer -> Heap] *)
Fixpoint block (a : Integer) (vs : List+ Integer) : Heap :=
  match vs with
  | List.Plus.One v      => Map.Sorted.insert a v empty
  | List.Plus.Cons v vs' => Map.Sorted.insert a v (block (a + 1)%z vs')
  end.

Module Law. (* Memory.Heap.Law *)

Module disjointness. (* Memory.Heap.Law.disjointness *)

(* Memory.Heap.Law.disjointness.symmetry *)
Theorem symmetry
  : forall (h1 : Heap) (h2 : Heap), Disjoint h1 h2 -> Disjoint h2 h1.
Proof.
  intros h1 h2 d.
  simpl Disjoint in &d |- *.
  intro a.
  ipso (Disjunction.Law.commutativity (&d &a)).
Qed.

End disjointness. (* Memory.Heap.Law.disjointness *)

Module union. (* Memory.Heap.Law.union *)

(* The value at [a] in [union h1 h2] is the one in [h1], else the one in [h2]. *)
(* Memory.Heap.Law.union.retrieval *)
Theorem retrieval
  : forall (h1 : Heap) (h2 : Heap) (a : Integer),
      Map.Sorted.find a (union h1 h2)
      = Option.adjoin (fun (v1 : Integer) (v2 : Integer) . v1)
          (Map.Sorted.find a h1) (Map.Sorted.find a h2).
Proof.
  intros h1 h2 a.
  ipso (Map.Sorted.Law.union.retrieval (fun (v1 : Integer) (v2 : Integer) . v1) &a &h1 &h2).
Qed.

(* At an address of only one heap the value is that heap's, so the order of
 * two disjoint heaps does not matter.
 *)
(* Memory.Heap.Law.union.commutativity *)
Theorem commutativity
  : forall (h1 : Heap) (h2 : Heap),
      Disjoint h1 h2 -> Map.Sorted.Equivalent (union h1 h2) (union h2 h1).
Proof.
  intros h1 h2 d.
  simpl Map.Sorted.Equivalent in |- *.
  intro a.
  let proof n := &d &a.
  leibniz (union.retrieval &h1 &h2 &a), (union.retrieval &h2 &h1 &a) in |- *.
  match (Map.Sorted.find &a &h1) with | | v1 end; match (Map.Sorted.find &a &h2) with | | v2 end;
    try? [quod idem est].
  (* Both heaps hold [a], which [n] excludes. *)
  match &n with | n1 | n2 end; quod est absurdum.
Qed.

(* Memory.Heap.Law.union.associativity *)
Theorem associativity
  : forall (h1 : Heap) (h2 : Heap) (h3 : Heap),
      Map.Sorted.Equivalent (union (union h1 h2) h3) (union h1 (union h2 h3)).
Proof.
  intros h1 h2 h3.
  simpl Map.Sorted.Equivalent in |- *.
  intro a.
  let proof g
    : Semi.Group (fun (v1 : Integer) (v2 : Integer) . v1)
    := {| Semi.Group.associativity
        := {| Associative.associativity
                := fun (x : Integer) (y : Integer) (z : Integer) . Identity.reflexivity x |} |}.
  euclid Map.Sorted.find &a (union (union &h1 &h2) &h3)
    = Option.adjoin (fun (v1 : Integer) (v2 : Integer) . v1)
        (Option.adjoin (fun (v1 : Integer) (v2 : Integer) . v1)
          (Map.Sorted.find &a &h1) (Map.Sorted.find &a &h2))
        (Map.Sorted.find &a &h3)
      per union.retrieval (union &h1 &h2) &h3 &a, union.retrieval &h1 &h2 &a
    = Option.adjoin (fun (v1 : Integer) (v2 : Integer) . v1)
        (Map.Sorted.find &a &h1)
        (Option.adjoin (fun (v1 : Integer) (v2 : Integer) . v1)
          (Map.Sorted.find &a &h2) (Map.Sorted.find &a &h3))
      per Option.Law.adjoining.associativity (S := &g)
            (Map.Sorted.find &a &h1) (Map.Sorted.find &a &h2) (Map.Sorted.find &a &h3)
    = Map.Sorted.find &a (union &h1 (union &h2 &h3))
      per union.retrieval &h2 &h3 &a, union.retrieval &h1 (union &h2 &h3) &a.
Qed.

Module left. (* Memory.Heap.Law.union.left *)

(* A heap with no cell adds nothing to a union. *)
(* Memory.Heap.Law.union.left.identity *)
Theorem identity
  : forall (h : Heap) (k : Heap),
      Map.Sorted.Equivalent h empty -> Map.Sorted.Equivalent (union h k) k.
Proof.
  intros h k e.
  simpl Map.Sorted.Equivalent in |- *.
  intro a.
  euclid Map.Sorted.find &a (union &h &k)
    = Option.adjoin (fun (v1 : Integer) (v2 : Integer) . v1)
        (Map.Sorted.find &a empty) (Map.Sorted.find &a &k)
      per union.retrieval &h &k &a, &e &a
    = Map.Sorted.find &a &k per definitionem.
Qed.

End left. (* Memory.Heap.Law.union.left *)

End union. (* Memory.Heap.Law.union *)

End Law. (* Memory.Heap.Law *)

End Heap. (* Memory.Heap *)

Abbreviation Heap := Heap.T.

End Memory. (* Memory *)
