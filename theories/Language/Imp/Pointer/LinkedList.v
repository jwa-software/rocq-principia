(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Language.Imp.
From Principia Require Import Language.Imp.Pointer.
From Principia Require Import Language.Memory.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Collection.List.Plus.
From Principia Require Import Types.Collection.Map.
From Principia Require Import Types.Number.Integer.

Local Open Scope principia_imp_pointer_scope.

Module Imp. (* Imp *)

Module Pointer. (* Imp.Pointer *)

Module Assertion. (* Imp.Pointer.Assertion *)

(* The heap holds exactly the linked list of [vs] that starts at the address
 * [e]: a node is the cell of its value and the cell after it, which holds the
 * address of the next node, and the address 0 ends the list.
 *)
(* Imp.Pointer.Assertion.LinkedList *)
(* [List Integer -> Imp.Arithmetic -> Imp.Pointer.Assertion] *)
Fixpoint LinkedList (vs : List Integer) (e : Imp.Arithmetic) : Imp.Pointer.Assertion :=
  match vs with
  | List.Nil        =>
      fun (s : Imp.State) (h : Memory.Heap) .
        Imp.Arithmetic.evaluate e s = 0%z /\ Imp.Pointer.Assertion.Empty s h
  | List.Cons v vs' =>
      fun (s : Imp.State) (h : Memory.Heap) .
        ~ (Imp.Arithmetic.evaluate e s = 0%z)
        /\ forsome (j : Integer),
            (e |-> [Imp.Arithmetic.Number v]%list_plus
              ** (Imp.Arithmetic.Addition e (Imp.Arithmetic.Number 1%z)
                    |-> [Imp.Arithmetic.Number j]%list_plus
                  ** LinkedList vs' (Imp.Arithmetic.Number j)))
              s h
  end.

Module Law. (* Imp.Pointer.Assertion.Law *)

Module linkage. (* Imp.Pointer.Assertion.Law.linkage *)

(* Imp.Pointer.Assertion.Law.linkage.termination *)
Theorem termination
  : forall (vs : List Integer) (e : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap),
      Imp.Arithmetic.evaluate e s = 0%z
      -> Imp.Pointer.Assertion.LinkedList vs e s h
      -> vs = []%list /\ Imp.Pointer.Assertion.Empty s h.
Proof.
  intros vs e s h z l.
  match &vs with | Nil | Cons v vs' end;
    simpl Imp.Pointer.Assertion.LinkedList in &l.
  - match &l with | z' m end.
    ipso (conjoin (Identity.reflexivity _), &m).
  - match &l with | n _ end.
    ex (&n &z) quodlibet.
Qed.

(* Imp.Pointer.Assertion.Law.linkage.continuation *)
Theorem continuation
  : forall (vs : List Integer) (e : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap),
      ~ (Imp.Arithmetic.evaluate e s = 0%z)
      -> Imp.Pointer.Assertion.LinkedList vs e s h
      -> forsome (v : Integer), forsome (vs' : List Integer), forsome (j : Integer),
          vs = (v :: vs')%list
          /\ (e |-> [Imp.Arithmetic.Number v]%list_plus
              ** (Imp.Arithmetic.Addition e (Imp.Arithmetic.Number 1%z)
                    |-> [Imp.Arithmetic.Number j]%list_plus
                  ** Imp.Pointer.Assertion.LinkedList vs' (Imp.Arithmetic.Number j)))
              s h.
Proof.
  intros vs e s h n l.
  match &vs with | Nil | Cons v vs' end;
    simpl Imp.Pointer.Assertion.LinkedList in &l.
  - match &l with | z _ end.
    ex (&n &z) quodlibet.
  - match &l with | _ k end.
    match &k with | j b end.
    exists &v.
    exists &vs'.
    exists &j.
    ipso (conjoin (Identity.reflexivity _), &b).
Qed.

(* Imp.Pointer.Assertion.Law.linkage.invariance *)
Theorem invariance
  : forall (vs : List Integer) (e : Imp.Arithmetic) (s : Imp.State) (t : Imp.State)
      (h : Memory.Heap),
      Imp.Pointer.Assertion.LinkedList vs e s h
      -> Imp.Pointer.Assertion.LinkedList vs
          (Imp.Arithmetic.Number (Imp.Arithmetic.evaluate e s)) t h.
Proof.
  intros vs.
  match &vs with | Nil | Cons v (vs' by IH) end per List.induction;
    intros e s t h l;
    simpl Imp.Pointer.Assertion.LinkedList in &l |- *.
  - ipso &l.
  - match &l with | n k end.
    match &k with | j b end.
    simpl Imp.Pointer.Assertion.Conjunction.Separating in &b |- *.
    match &b with | h1 b1 end.
    match &b1 with | h2 b2 end.
    match &b2 with | d b3 end.
    match &b3 with | f b4 end.
    match &b4 with | a c end.
    match &c with | h3 c1 end.
    match &c1 with | h4 c2 end.
    match &c2 with | d' c3 end.
    match &c3 with | f' c4 end.
    match &c4 with | a' r end.
    let proof r' := &IH (Imp.Arithmetic.Number &j) &s &t &h4 &r.
    divide et impera.
    + ipso &n.
    + exists &j.
      exists &h1.
      exists &h2.
      divide et impera; try? [ipso &d].
      divide et impera; try? [ipso &f].
      divide et impera; try? [ipso &a].
      exists &h3.
      exists &h4.
      let proof facto := conjoin &d', (conjoin &f', (conjoin &a', &r')).
      ipso facto.
Qed.

(* Imp.Pointer.Assertion.Law.linkage.congruence *)
Theorem congruence
  : forall (vs : List Integer) (e : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap)
      (h' : Memory.Heap),
      Map.Sorted.Equivalent h h'
      -> Imp.Pointer.Assertion.LinkedList vs e s h
      -> Imp.Pointer.Assertion.LinkedList vs e s h'.
Proof.
  intros vs e s h h' q l.
  let proof q' := Map.Sorted.Law.equivalence.symmetry &h &h' &q.
  match &vs with | Nil | Cons v vs' end;
    simpl Imp.Pointer.Assertion.LinkedList in &l |- *.
  - match &l with | z m end.
    simpl Imp.Pointer.Assertion.Empty in &m |- *.
    let proof facto := conjoin &z, (Map.Sorted.Law.equivalence.transitivity _ _ _ &q' &m).
    ipso facto.
  - match &l with | n k end.
    match &k with | j b end.
    simpl Imp.Pointer.Assertion.Conjunction.Separating in &b |- *.
    match &b with | h1 b1 end.
    match &b1 with | h2 b2 end.
    match &b2 with | d b3 end.
    match &b3 with | f b4 end.
    let proof f' := Map.Sorted.Law.equivalence.transitivity _ _ _ &q' &f.
    divide et impera.
    + ipso &n.
    + exists &j.
      exists &h1.
      exists &h2.
      let proof facto := conjoin &d, (conjoin &f', &b4).
      ipso facto.
Qed.

End linkage. (* Imp.Pointer.Assertion.Law.linkage *)

End Law. (* Imp.Pointer.Assertion.Law *)

End Assertion. (* Imp.Pointer.Assertion *)

End Pointer. (* Imp.Pointer *)

End Imp. (* Imp *)
