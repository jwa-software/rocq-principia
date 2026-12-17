(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Projection.
From Principia Require Import Core.All.
From Principia Require Import Language.Imp.
From Principia Require Import Language.Memory.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Collection.List.Plus.
From Principia Require Import Types.Collection.Map.Avl.
From Principia Require Import Types.Former.Assignment.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Number.Integer.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Ordered.

#[local]
Unset Elimination Schemes.

#[local]
Open Scope principia_imp_pointer_scope.

(* The grammar of a program written between [\pointer<{] and [}>]:
 * [imp_pointer] reads the commands, [imp_expression] the expressions in
 * them, and [imp_pointer_cells] the values that an allocation stores.
 *)
Declare Custom Entry imp_pointer.
Declare Custom Entry imp_pointer_cells.

Module Imp. (* Imp *)

(* Imp with pointers, the language of separation logic (Reynolds): beside the
 * state, a program reads, writes, allocates and frees the cells of a heap.
 * [ x := [y] ], with [x] and [y] the locations [0] and [1], is
 * [Lookup 0 (Location 1)].
 *)
Module Pointer. (* Imp.Pointer *)

(* [Lookup x e] is [ x := [e] ], [Mutation e e'] is [ [e] := e' ],
 * [Allocation x es] is [x := alloc (e1, ..., en)] and [Deallocation e] is
 * [free e].
 *)
(* Imp.Pointer.T *)
Inductive T : \Universe :=
  | Skip         : T
  | Assignment   : \Nat0 -> Imp.Arithmetic -> T
  | Lookup       : \Nat0 -> Imp.Arithmetic -> T
  | Mutation     : Imp.Arithmetic -> Imp.Arithmetic -> T
  | Allocation   : \Nat0 -> \List.Plus[Imp.Arithmetic] -> T
  | Deallocation : Imp.Arithmetic -> T
  | Sequence     : T -> T -> T
  | Conditional  : Imp.Boolean -> T -> T -> T
  | While        : Imp.Boolean -> T -> T.

#[export]
Abbreviation Pointer := T.

(* The eliminator that [match ... by] takes, written out. *)
(* Imp.Pointer.induction *)
Definition induction
  : \forall (P : Pointer -> \Prop),
      P Imp.Pointer.Skip ->
      (\forall (x : \Nat0) (a : Imp.Arithmetic), P (Imp.Pointer.Assignment x a)) ->
      (\forall (x : \Nat0) (e : Imp.Arithmetic), P (Imp.Pointer.Lookup x e)) ->
      (\forall (e : Imp.Arithmetic) (e' : Imp.Arithmetic), P (Imp.Pointer.Mutation e e')) ->
      (\forall (x : \Nat0) (es : \List.Plus[Imp.Arithmetic]), P (Imp.Pointer.Allocation x es)) ->
      (\forall (e : Imp.Arithmetic), P (Imp.Pointer.Deallocation e)) ->
      (\forall (c : Pointer), P c -> \forall (d : Pointer), P d -> P (Imp.Pointer.Sequence c d)) ->
      (\forall (b : Imp.Boolean) (c : Pointer), P c -> \forall (d : Pointer), P d ->
        P (Imp.Pointer.Conditional b c d)) ->
      (\forall (b : Imp.Boolean) (c : Pointer), P c -> P (Imp.Pointer.While b c)) ->
      (\forall (c : Pointer), P c)
  := \fun (P : Pointer -> \Prop)
      (skip : P Imp.Pointer.Skip)
      (assignment : \forall (x : \Nat0) (a : Imp.Arithmetic), P (Imp.Pointer.Assignment x a))
      (lookup : \forall (x : \Nat0) (e : Imp.Arithmetic), P (Imp.Pointer.Lookup x e))
      (mutation
        : \forall (e : Imp.Arithmetic) (e' : Imp.Arithmetic), P (Imp.Pointer.Mutation e e'))
      (allocation
        : \forall (x : \Nat0) (es : \List.Plus[Imp.Arithmetic]), P (Imp.Pointer.Allocation x es))
      (deallocation : \forall (e : Imp.Arithmetic), P (Imp.Pointer.Deallocation e))
      (sequence
        : \forall (c : Pointer), P c -> \forall (d : Pointer), P d -> P (Imp.Pointer.Sequence c d))
      (conditional : \forall (b : Imp.Boolean) (c : Pointer), P c -> \forall (d : Pointer), P d ->
        P (Imp.Pointer.Conditional b c d))
      (while : \forall (b : Imp.Boolean) (c : Pointer), P c -> P (Imp.Pointer.While b c)) .
      fix go (c : Pointer) : P c :=
        match c with
        | Imp.Pointer.Skip              => skip
        | Imp.Pointer.Assignment x a    => assignment x a
        | Imp.Pointer.Lookup x e        => lookup x e
        | Imp.Pointer.Mutation e e'     => mutation e e'
        | Imp.Pointer.Allocation x es   => allocation x es
        | Imp.Pointer.Deallocation e    => deallocation e
        | Imp.Pointer.Sequence c d      => sequence c (go c) d (go d)
        | Imp.Pointer.Conditional b c d => conditional b c (go c) d (go d)
        | Imp.Pointer.While b c         => while b c (go c)
        end.

(* The address that a lookup, a mutation or a deallocation uses, read in [s];
 * the other commands use no address.
 *)
(* Imp.Pointer.address *)
(* [Pointer -> Imp.State -> Option \Integer] *)
Definition address := \fun (c : Pointer) (s : Imp.State) .
  match c with
  | Imp.Pointer.Lookup _ e     => Some (Imp.Arithmetic.evaluate e s)
  | Imp.Pointer.Mutation e _   => Some (Imp.Arithmetic.evaluate e s)
  | Imp.Pointer.Deallocation e => Some (Imp.Arithmetic.evaluate e s)
  | _                          => None
  end.

(* [c] holds an assignment, a lookup or an allocation to the location [x]. *)
(* Imp.Pointer.Modifies *)
(* [Pointer -> \Nat0 -> \Prop] *)
Fixpoint Modifies (c : Pointer) (x : \Nat0) : \Prop :=
  match c with
  | Imp.Pointer.Skip                => \Falsum
  | Imp.Pointer.Assignment y _      => x = y
  | Imp.Pointer.Lookup y _          => x = y
  | Imp.Pointer.Mutation _ _        => \Falsum
  | Imp.Pointer.Allocation y _      => x = y
  | Imp.Pointer.Deallocation _      => \Falsum
  | Imp.Pointer.Sequence c d        => Modifies c x \Disjunction Modifies d x
  | Imp.Pointer.Conditional _ c d   => Modifies c x \Disjunction Modifies d x
  | Imp.Pointer.While _ c           => Modifies c x
  end.

(* How a run ends: in a state and a heap, or in a fault, when a command uses
 * an address that the heap does not hold.
 *)
Module Outcome. (* Imp.Pointer.Outcome *)

(* Imp.Pointer.Outcome.T *)
Inductive T : \Universe :=
  | Normal : Imp.State -> Memory.Heap -> T
  | Fault  : T.

End Outcome. (* Imp.Pointer.Outcome *)

#[export]
Abbreviation Outcome := Outcome.T.

(* A run of a command to its end, the big-step semantics: [Execution c s h o]
 * when [c], started in the state [s] and the heap [h], ends in [o]. An
 * allocation takes any address whose block the heap does not hold, so it has
 * one run for each such address.
 *)
Module Execution. (* Imp.Pointer.Execution *)

(* Imp.Pointer.Execution.T *)
Inductive T : Pointer -> Imp.State -> Memory.Heap -> Outcome -> \Prop :=
  | Skip
      : \forall (s : Imp.State) (h : Memory.Heap),
          T Imp.Pointer.Skip s h (Imp.Pointer.Outcome.Normal s h)
  | Assignment
      : \forall (x : \Nat0) (a : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap),
          T (Imp.Pointer.Assignment x a) s h
            (Imp.Pointer.Outcome.Normal
              (Assignment.McCarthy.store s (x \assignment Imp.Arithmetic.evaluate a s)) h)
  | Lookup
      : \forall (x : \Nat0) (e : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap) (v : \Integer),
          Map.Avl.find (Imp.Arithmetic.evaluate e s) h = Some v
          -> T (Imp.Pointer.Lookup x e) s h
              (Imp.Pointer.Outcome.Normal (Assignment.McCarthy.store s (x \assignment v)) h)
  | Mutation
      : \forall (e : Imp.Arithmetic) (e' : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap)
          (v : \Integer),
          Map.Avl.find (Imp.Arithmetic.evaluate e s) h = Some v
          -> T (Imp.Pointer.Mutation e e') s h
              (Imp.Pointer.Outcome.Normal s
                (Map.Avl.insert
                  ((Imp.Arithmetic.evaluate e s) \product (Imp.Arithmetic.evaluate e' s)) h))
  | Allocation
      : \forall (x : \Nat0) (es : \List.Plus[Imp.Arithmetic]) (s : Imp.State) (h : Memory.Heap)
          (a : \Integer),
          Memory.Heap.DisjointFrom h
            (Memory.Heap.block a
              ((\fun (e : Imp.Arithmetic) . Imp.Arithmetic.evaluate e s) \map es))
          -> T (Imp.Pointer.Allocation x es) s h
              (Imp.Pointer.Outcome.Normal
                (Assignment.McCarthy.store s (x \assignment a))
                (Memory.Heap.union h
                  (Memory.Heap.block a
                    ((\fun (e : Imp.Arithmetic) . Imp.Arithmetic.evaluate e s) \map es))))
  | Deallocation
      : \forall (e : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap) (v : \Integer),
          Map.Avl.find (Imp.Arithmetic.evaluate e s) h = Some v
          -> T (Imp.Pointer.Deallocation e) s h
              (Imp.Pointer.Outcome.Normal s
                (Map.Avl.remove (Imp.Arithmetic.evaluate e s) h))
  | Fault
      : \forall (c : Pointer) (s : Imp.State) (h : Memory.Heap) (a : \Integer),
          Imp.Pointer.address c s = Some a -> Map.Avl.find a h = None
          -> T c s h Imp.Pointer.Outcome.Fault
  | Sequence
      : \forall (c : Pointer) (d : Pointer) (s : Imp.State) (h : Memory.Heap) (t : Imp.State)
          (k : Memory.Heap) (o : Outcome),
          T c s h (Imp.Pointer.Outcome.Normal t k) -> T d t k o
          -> T (Imp.Pointer.Sequence c d) s h o
  | Interruption
      : \forall (c : Pointer) (d : Pointer) (s : Imp.State) (h : Memory.Heap),
          T c s h Imp.Pointer.Outcome.Fault
          -> T (Imp.Pointer.Sequence c d) s h Imp.Pointer.Outcome.Fault
  | Consequent
      : \forall (b : Imp.Boolean) (c : Pointer) (d : Pointer) (s : Imp.State) (h : Memory.Heap)
          (o : Outcome),
          Imp.Boolean.evaluate b s = true -> T c s h o -> T (Imp.Pointer.Conditional b c d) s h o
  | Alternative
      : \forall (b : Imp.Boolean) (c : Pointer) (d : Pointer) (s : Imp.State) (h : Memory.Heap)
          (o : Outcome),
          Imp.Boolean.evaluate b s = false -> T d s h o -> T (Imp.Pointer.Conditional b c d) s h o
  | Exit
      : \forall (b : Imp.Boolean) (c : Pointer) (s : Imp.State) (h : Memory.Heap),
          Imp.Boolean.evaluate b s = false
          -> T (Imp.Pointer.While b c) s h (Imp.Pointer.Outcome.Normal s h)
  | Iteration
      : \forall (b : Imp.Boolean) (c : Pointer) (s : Imp.State) (h : Memory.Heap) (o : Outcome),
          Imp.Boolean.evaluate b s = true
          -> T (Imp.Pointer.Sequence c (Imp.Pointer.While b c)) s h o
          -> T (Imp.Pointer.While b c) s h o.

(* The eliminator that [match ... by] takes, written out. Each run of a part
 * is followed by the hypothesis about it.
 *)
(* Imp.Pointer.Execution.induction *)
Definition induction
  : \forall (P : Pointer -> Imp.State -> Memory.Heap -> Outcome -> \Prop),
      (\forall (s : Imp.State) (h : Memory.Heap),
        P Imp.Pointer.Skip s h (Imp.Pointer.Outcome.Normal s h)) ->
      (\forall (x : \Nat0) (a : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap),
        P (Imp.Pointer.Assignment x a) s h
          (Imp.Pointer.Outcome.Normal
            (Assignment.McCarthy.store s (x \assignment Imp.Arithmetic.evaluate a s)) h)) ->
      (\forall (x : \Nat0) (e : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap) (v : \Integer),
        Map.Avl.find (Imp.Arithmetic.evaluate e s) h = Some v
        -> P (Imp.Pointer.Lookup x e) s h
            (Imp.Pointer.Outcome.Normal (Assignment.McCarthy.store s (x \assignment v)) h)) ->
      (\forall (e : Imp.Arithmetic) (e' : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap)
          (v : \Integer),
        Map.Avl.find (Imp.Arithmetic.evaluate e s) h = Some v
        -> P (Imp.Pointer.Mutation e e') s h
            (Imp.Pointer.Outcome.Normal s
              (Map.Avl.insert
                ((Imp.Arithmetic.evaluate e s) \product (Imp.Arithmetic.evaluate e' s)) h))) ->
      (\forall (x : \Nat0) (es : \List.Plus[Imp.Arithmetic]) (s : Imp.State) (h : Memory.Heap)
          (a : \Integer),
        Memory.Heap.DisjointFrom h
          (Memory.Heap.block a
            ((\fun (e : Imp.Arithmetic) . Imp.Arithmetic.evaluate e s) \map es))
        -> P (Imp.Pointer.Allocation x es) s h
            (Imp.Pointer.Outcome.Normal
              (Assignment.McCarthy.store s (x \assignment a))
              (Memory.Heap.union h
                (Memory.Heap.block a
                  ((\fun (e : Imp.Arithmetic) . Imp.Arithmetic.evaluate e s) \map es))))) ->
      (\forall (e : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap) (v : \Integer),
        Map.Avl.find (Imp.Arithmetic.evaluate e s) h = Some v
        -> P (Imp.Pointer.Deallocation e) s h
            (Imp.Pointer.Outcome.Normal s
              (Map.Avl.remove (Imp.Arithmetic.evaluate e s) h))) ->
      (\forall (c : Pointer) (s : Imp.State) (h : Memory.Heap) (a : \Integer),
        Imp.Pointer.address c s = Some a -> Map.Avl.find a h = None
        -> P c s h Imp.Pointer.Outcome.Fault) ->
      (\forall (c : Pointer) (d : Pointer) (s : Imp.State) (h : Memory.Heap) (t : Imp.State)
          (k : Memory.Heap) (o : Outcome),
        T c s h (Imp.Pointer.Outcome.Normal t k) -> P c s h (Imp.Pointer.Outcome.Normal t k)
        -> T d t k o -> P d t k o -> P (Imp.Pointer.Sequence c d) s h o) ->
      (\forall (c : Pointer) (d : Pointer) (s : Imp.State) (h : Memory.Heap),
        T c s h Imp.Pointer.Outcome.Fault -> P c s h Imp.Pointer.Outcome.Fault
        -> P (Imp.Pointer.Sequence c d) s h Imp.Pointer.Outcome.Fault) ->
      (\forall (b : Imp.Boolean) (c : Pointer) (d : Pointer) (s : Imp.State) (h : Memory.Heap)
          (o : Outcome),
        Imp.Boolean.evaluate b s = true -> T c s h o -> P c s h o
        -> P (Imp.Pointer.Conditional b c d) s h o) ->
      (\forall (b : Imp.Boolean) (c : Pointer) (d : Pointer) (s : Imp.State) (h : Memory.Heap)
          (o : Outcome),
        Imp.Boolean.evaluate b s = false -> T d s h o -> P d s h o
        -> P (Imp.Pointer.Conditional b c d) s h o) ->
      (\forall (b : Imp.Boolean) (c : Pointer) (s : Imp.State) (h : Memory.Heap),
        Imp.Boolean.evaluate b s = false
        -> P (Imp.Pointer.While b c) s h (Imp.Pointer.Outcome.Normal s h)) ->
      (\forall (b : Imp.Boolean) (c : Pointer) (s : Imp.State) (h : Memory.Heap) (o : Outcome),
        Imp.Boolean.evaluate b s = true
        -> T (Imp.Pointer.Sequence c (Imp.Pointer.While b c)) s h o
        -> P (Imp.Pointer.Sequence c (Imp.Pointer.While b c)) s h o
        -> P (Imp.Pointer.While b c) s h o) ->
      \forall (c : Pointer) (s : Imp.State) (h : Memory.Heap) (o : Outcome), T c s h o -> P c s h o
  := \fun (P : Pointer -> Imp.State -> Memory.Heap -> Outcome -> \Prop)
      (at_skip : \forall (s : Imp.State) (h : Memory.Heap),
        P Imp.Pointer.Skip s h (Imp.Pointer.Outcome.Normal s h))
      (at_assignment : \forall (x : \Nat0) (a : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap),
        P (Imp.Pointer.Assignment x a) s h
          (Imp.Pointer.Outcome.Normal
            (Assignment.McCarthy.store s (x \assignment Imp.Arithmetic.evaluate a s)) h))
      (at_lookup
        : \forall (x : \Nat0) (e : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap) (v : \Integer),
            Map.Avl.find (Imp.Arithmetic.evaluate e s) h = Some v
            -> P (Imp.Pointer.Lookup x e) s h
                (Imp.Pointer.Outcome.Normal
                  (Assignment.McCarthy.store s (x \assignment v)) h))
      (at_mutation
        : \forall (e : Imp.Arithmetic) (e' : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap)
            (v : \Integer),
            Map.Avl.find (Imp.Arithmetic.evaluate e s) h = Some v
            -> P (Imp.Pointer.Mutation e e') s h
                (Imp.Pointer.Outcome.Normal s
                  (Map.Avl.insert
                    ((Imp.Arithmetic.evaluate e s) \product (Imp.Arithmetic.evaluate e' s)) h)))
      (at_allocation
        : \forall (x : \Nat0) (es : \List.Plus[Imp.Arithmetic]) (s : Imp.State) (h : Memory.Heap)
            (a : \Integer),
            Memory.Heap.DisjointFrom h
              (Memory.Heap.block a
                ((\fun (e : Imp.Arithmetic) . Imp.Arithmetic.evaluate e s) \map es))
            -> P (Imp.Pointer.Allocation x es) s h
                (Imp.Pointer.Outcome.Normal
                  (Assignment.McCarthy.store s (x \assignment a))
                  (Memory.Heap.union h
                    (Memory.Heap.block a
                      ((\fun (e : Imp.Arithmetic) . Imp.Arithmetic.evaluate e s) \map es)))))
      (at_deallocation
        : \forall (e : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap) (v : \Integer),
            Map.Avl.find (Imp.Arithmetic.evaluate e s) h = Some v
            -> P (Imp.Pointer.Deallocation e) s h
                (Imp.Pointer.Outcome.Normal s
                  (Map.Avl.remove (Imp.Arithmetic.evaluate e s) h)))
      (at_fault : \forall (c : Pointer) (s : Imp.State) (h : Memory.Heap) (a : \Integer),
        Imp.Pointer.address c s = Some a -> Map.Avl.find a h = None
        -> P c s h Imp.Pointer.Outcome.Fault)
      (at_sequence
        : \forall (c : Pointer) (d : Pointer) (s : Imp.State) (h : Memory.Heap) (t : Imp.State)
            (k : Memory.Heap) (o : Outcome),
            T c s h (Imp.Pointer.Outcome.Normal t k) -> P c s h (Imp.Pointer.Outcome.Normal t k)
            -> T d t k o -> P d t k o -> P (Imp.Pointer.Sequence c d) s h o)
      (at_interruption : \forall (c : Pointer) (d : Pointer) (s : Imp.State) (h : Memory.Heap),
        T c s h Imp.Pointer.Outcome.Fault -> P c s h Imp.Pointer.Outcome.Fault
        -> P (Imp.Pointer.Sequence c d) s h Imp.Pointer.Outcome.Fault)
      (at_then
        : \forall (b : Imp.Boolean) (c : Pointer) (d : Pointer) (s : Imp.State) (h : Memory.Heap)
            (o : Outcome),
            Imp.Boolean.evaluate b s = true -> T c s h o -> P c s h o
            -> P (Imp.Pointer.Conditional b c d) s h o)
      (at_else
        : \forall (b : Imp.Boolean) (c : Pointer) (d : Pointer) (s : Imp.State) (h : Memory.Heap)
            (o : Outcome),
            Imp.Boolean.evaluate b s = false -> T d s h o -> P d s h o
            -> P (Imp.Pointer.Conditional b c d) s h o)
      (at_exit : \forall (b : Imp.Boolean) (c : Pointer) (s : Imp.State) (h : Memory.Heap),
        Imp.Boolean.evaluate b s = false
        -> P (Imp.Pointer.While b c) s h (Imp.Pointer.Outcome.Normal s h))
      (at_iteration
        : \forall (b : Imp.Boolean) (c : Pointer) (s : Imp.State) (h : Memory.Heap) (o : Outcome),
            Imp.Boolean.evaluate b s = true
            -> T (Imp.Pointer.Sequence c (Imp.Pointer.While b c)) s h o
            -> P (Imp.Pointer.Sequence c (Imp.Pointer.While b c)) s h o
            -> P (Imp.Pointer.While b c) s h o) .
      fix go (c : Pointer) (s : Imp.State) (h : Memory.Heap) (o : Outcome) (r : T c s h o)
        {struct r} : P c s h o :=
        match r in T c' s' h' o' return P c' s' h' o' with
        | Skip s h                       => at_skip s h
        | Assignment x a s h             => at_assignment x a s h
        | Lookup x e s h v f             => at_lookup x e s h v f
        | Mutation e e' s h v f          => at_mutation e e' s h v f
        | Allocation x es s h a f        => at_allocation x es s h a f
        | Deallocation e s h v f         => at_deallocation e s h v f
        | Fault c s h a f g              => at_fault c s h a f g
        | Sequence c d s h t k o p q     =>
            at_sequence c d s h t k o
              p (go c s h (Imp.Pointer.Outcome.Normal t k) p) q (go d t k o q)
        | Interruption c d s h p         =>
            at_interruption c d s h p (go c s h Imp.Pointer.Outcome.Fault p)
        | Consequent b c d s h o e p     => at_then b c d s h o e p (go c s h o p)
        | Alternative b c d s h o e p    => at_else b c d s h o e p (go d s h o p)
        | Exit b c s h e                 => at_exit b c s h e
        | Iteration b c s h o e p        =>
            at_iteration b c s h o e p
              (go (Imp.Pointer.Sequence c (Imp.Pointer.While b c)) s h o p)
        end.

End Execution. (* Imp.Pointer.Execution *)

#[export]
Abbreviation Execution := Execution.T.

Module Law1. (* Imp.Pointer.Law *)

(* An address that [h], equivalent to [union h1 h0], does not hold is in
 * neither part.
 *)
(* Imp.Pointer.Law.union_absence *)
#[local]
Lemma union_absence
  : \forall (h : Memory.Heap) (h1 : Memory.Heap) (h0 : Memory.Heap) (a : \Integer),
      Map.Avl.EquivalentTo h (Memory.Heap.union h1 h0) -> Map.Avl.find a h = None
      -> Map.Avl.find a h1 = None \Conjunction Map.Avl.find a h0 = None.
Proof.
  intros h h1 h0 a e n.
  let proof m := &e &a.
  leibniz
    -> &n,
    -> (Memory.Heap.Law.union.retrieval &h1 &h0 &a)
    in &m.
  match (Map.Avl.find &a &h1) with | | v1 end; match (Map.Avl.find &a &h0) with | | v0 end;
    try [ipso ((Identity.reflexivity None) \conj (Identity.reflexivity None))
        | quod est absurdum].
Qed.

(* A cell of [h1] is a cell of [h], equivalent to [union h1 h0], with the same
 * value.
 *)
(* Imp.Pointer.Law.union_presence *)
#[local]
Lemma union_presence
  : \forall (h : Memory.Heap) (h1 : Memory.Heap) (h0 : Memory.Heap) (a : \Integer) (v : \Integer),
      Map.Avl.EquivalentTo h (Memory.Heap.union h1 h0) -> Map.Avl.find a h1 = Some v
      -> Map.Avl.find a h = Some v.
Proof.
  intros h h1 h0 a v e f.
  let proof m := &e &a.
  leibniz
    -> (Memory.Heap.Law.union.retrieval &h1 &h0 &a),
    -> &f
    in &m.
  match (Map.Avl.find &a &h0) with | | w end; ipso &m.
Qed.

(* The union of equivalent heaps is equivalent. *)
(* Imp.Pointer.Law.union_congruence *)
#[local]
Lemma union_congruence
  : \forall (h : Memory.Heap) (h' : Memory.Heap) (k : Memory.Heap) (k' : Memory.Heap),
      Map.Avl.EquivalentTo h h' -> Map.Avl.EquivalentTo k k'
      -> Map.Avl.EquivalentTo (Memory.Heap.union h k) (Memory.Heap.union h' k').
Proof.
  intros h h' k k' e f.
  apply \delta-reduction Map.Avl.EquivalentTo to |- *.
  apply \beta-reduction to |- *.
  intro a.
  euclid Map.Avl.find &a (Memory.Heap.union &h &k)
    = Option.adjoin (\left)
        (Map.Avl.find &a &h') (Map.Avl.find &a &k')
      per Memory.Heap.Law.union.retrieval &h &k &a, &e &a, &f &a
    = Map.Avl.find &a (Memory.Heap.union &h' &k')
      per Memory.Heap.Law.union.retrieval &h' &k' &a.
Qed.

(* A heap equivalent to one disjoint from [k] is disjoint from [k]. *)
(* Imp.Pointer.Law.disjointness_congruence *)
#[local]
Lemma disjointness_congruence
  : \forall (h : Memory.Heap) (h' : Memory.Heap) (k : Memory.Heap),
      Map.Avl.EquivalentTo h h' -> Memory.Heap.DisjointFrom h k -> Memory.Heap.DisjointFrom h' k.
Proof.
  intros h h' k e d.
  apply \delta-reduction Memory.Heap.DisjointFrom to &d |- *.
  apply \beta-reduction to &d |- *.
  intro a.
  leibniz (symm (&e &a)) in |- *.
  ipso (&d &a).
Qed.

(* A union is disjoint from [k] exactly when both of its parts are. *)
(* Imp.Pointer.Law.disjointness_union *)
#[local]
Lemma disjointness_union
  : \forall (h1 : Memory.Heap) (h2 : Memory.Heap) (k : Memory.Heap),
      Memory.Heap.DisjointFrom (Memory.Heap.union h1 h2) k
      \Biconditional Memory.Heap.DisjointFrom h1 k \Conjunction Memory.Heap.DisjointFrom h2 k.
Proof.
  intros h1 h2 k.
  apply \delta-reduction Memory.Heap.DisjointFrom to |- *.
  apply \beta-reduction to |- *.
  divide et impera.
  - intro d.
    divide et impera.
    + intro a.
      match (&d &a) with | n | n end.
      * let proof both
          := union_absence (Memory.Heap.union &h1 &h2) &h1 &h2 &a
              (Map.Avl.Law.equivalence.reflexivity _) &n.
        match &both with | n1 n2 end.
        disj &n1, _.
      * disj _, &n.
    + intro a.
      match (&d &a) with | n | n end.
      * let proof both
          := union_absence (Memory.Heap.union &h1 &h2) &h1 &h2 &a
              (Map.Avl.Law.equivalence.reflexivity _) &n.
        match &both with | n1 n2 end.
        disj &n2, _.
      * disj _, &n.
  - intros ds a.
    match &ds with | d1 d2 end.
    match (&d1 &a) with | n1 | n end.
    + match (&d2 &a) with | n2 | n end.
      * let proof m := Memory.Heap.Law.union.retrieval &h1 &h2 &a.
        leibniz
          -> &n1,
          -> &n2
          in &m.
        disj &m, _.
      * disj _, &n.
    + disj _, &n.
Qed.

(* Writing a cell of [h1] in [h], equivalent to [union h1 h0], writes it in
 * [h1] alone.
 *)
(* Imp.Pointer.Law.union_insertion *)
#[local]
Lemma union_insertion
  : \forall (h : Memory.Heap) (h1 : Memory.Heap) (h0 : Memory.Heap) (a : \Integer) (v : \Integer)
      (w : \Integer),
      Memory.Heap.DisjointFrom h1 h0 -> Map.Avl.EquivalentTo h (Memory.Heap.union h1 h0)
      -> Map.Avl.find a h1 = Some w
      -> Memory.Heap.DisjointFrom (Map.Avl.insert (a \product v) h1) h0
        \Conjunction Map.Avl.EquivalentTo
                      (Map.Avl.insert (a \product v) h)
                        (Memory.Heap.union (Map.Avl.insert (a \product v) h1) h0).
Proof.
  intros h h1 h0 a v w d e f.
  lemma n : Map.Avl.find &a &h0 = None.
  {
    match (&d &a) with | n1 | n0 end.
    - leibniz &f in &n1.
      ex &n1 quodlibet.
    - ipso &n0.
  }
  divide et impera.
  - apply \delta-reduction Memory.Heap.DisjointFrom to |- *.
    apply \beta-reduction to |- *.
    intro b.
    match (&b == &a) with | | end |- t.
    + let proof q
        := modus aequans
            (Setoid.Decidable.reflection &b &a), &t.
      leibniz &q in |- *.
      disj _, &n.
    + let proof q
        := modus aequans
            (Setoid.Decidable.Law.equality.refutation &b &a), &t.
      leibniz (Map.Avl.Law.insertion.independence &b &a &v &h1 &q) in |- *.
      ipso (&d &b).
  - apply \delta-reduction Map.Avl.EquivalentTo to |- *.
    apply \beta-reduction to |- *.
    intro b.
    match (&b == &a) with | | end |- t.
    + let proof q
        := modus aequans
            (Setoid.Decidable.reflection &b &a), &t.
      leibniz &q in |- *.
      let proof l := Map.Avl.Law.insertion.retrieval &a &v &h.
      let proof r
        := union_presence (Memory.Heap.union (Map.Avl.insert (&a \product &v) &h1) &h0)
            (Map.Avl.insert (&a \product &v) &h1) &h0 &a &v
            (Map.Avl.Law.equivalence.reflexivity _) (Map.Avl.Law.insertion.retrieval &a &v &h1).
      ipso (trans &l, (symm &r)).
    + let proof q
        := modus aequans
            (Setoid.Decidable.Law.equality.refutation &b &a), &t.
      euclid Map.Avl.find &b (Map.Avl.insert (&a \product &v) &h)
        = Option.adjoin (\left)
            (Map.Avl.find &b &h1) (Map.Avl.find &b &h0)
          per Map.Avl.Law.insertion.independence &b &a &v &h &q, &e &b,
              Memory.Heap.Law.union.retrieval &h1 &h0 &b
        = Map.Avl.find &b (Memory.Heap.union (Map.Avl.insert (&a \product &v) &h1) &h0)
          per Map.Avl.Law.insertion.independence &b &a &v &h1 &q,
              Memory.Heap.Law.union.retrieval (Map.Avl.insert (&a \product &v) &h1) &h0 &b.
Qed.

(* Freeing a cell of [h1] in [h], equivalent to [union h1 h0], frees it in
 * [h1] alone.
 *)
(* Imp.Pointer.Law.union_removal *)
#[local]
Lemma union_removal
  : \forall (h : Memory.Heap) (h1 : Memory.Heap) (h0 : Memory.Heap) (a : \Integer) (w : \Integer),
      Memory.Heap.DisjointFrom h1 h0 -> Map.Avl.EquivalentTo h (Memory.Heap.union h1 h0)
      -> Map.Avl.find a h1 = Some w
      -> Memory.Heap.DisjointFrom (Map.Avl.remove a h1) h0
        \Conjunction Map.Avl.EquivalentTo
                      (Map.Avl.remove a h) (Memory.Heap.union (Map.Avl.remove a h1) h0).
Proof.
  intros h h1 h0 a w d e f.
  lemma n : Map.Avl.find &a &h0 = None.
  {
    match (&d &a) with | n1 | n0 end.
    - leibniz &f in &n1.
      ex &n1 quodlibet.
    - ipso &n0.
  }
  divide et impera.
  - apply \delta-reduction Memory.Heap.DisjointFrom to |- *.
    apply \beta-reduction to |- *.
    intro b.
    match (&b == &a) with | | end |- t.
    + let proof q
        := modus aequans
            (Setoid.Decidable.reflection &b &a), &t.
      leibniz &q in |- *.
      disj _, &n.
    + let proof q
        := modus aequans
            (Setoid.Decidable.Law.equality.refutation &b &a), &t.
      leibniz (Map.Avl.Law.removal.independence &b &a &h1 &q) in |- *.
      ipso (&d &b).
  - apply \delta-reduction Map.Avl.EquivalentTo to |- *.
    apply \beta-reduction to |- *.
    intro b.
    match (&b == &a) with | | end |- t.
    + let proof q
        := modus aequans
            (Setoid.Decidable.reflection &b &a), &t.
      leibniz
        -> &q,
        -> (Map.Avl.Law.removal.absence &a &h)
        in |- *.
      let proof m := Memory.Heap.Law.union.retrieval (Map.Avl.remove &a &h1) &h0 &a.
      leibniz
        -> (Map.Avl.Law.removal.absence &a &h1),
        -> &n
        in &m.
      ipso (symm &m).
    + let proof q
        := modus aequans
            (Setoid.Decidable.Law.equality.refutation &b &a), &t.
      euclid Map.Avl.find &b (Map.Avl.remove &a &h)
        = Option.adjoin (\left)
            (Map.Avl.find &b &h1) (Map.Avl.find &b &h0)
          per Map.Avl.Law.removal.independence &b &a &h &q, &e &b,
              Memory.Heap.Law.union.retrieval &h1 &h0 &b
        = Map.Avl.find &b (Memory.Heap.union (Map.Avl.remove &a &h1) &h0)
          per Map.Avl.Law.removal.independence &b &a &h1 &q,
              Memory.Heap.Law.union.retrieval (Map.Avl.remove &a &h1) &h0 &b.
Qed.

(* Cells [k] added to [h], equivalent to [union h1 h0], can be added to [h1]
 * alone.
 *)
(* Imp.Pointer.Law.union_allocation *)
#[local]
Lemma union_allocation
  : \forall (h : Memory.Heap) (h1 : Memory.Heap) (h0 : Memory.Heap) (k : Memory.Heap),
      Memory.Heap.DisjointFrom h1 h0 -> Map.Avl.EquivalentTo h (Memory.Heap.union h1 h0)
      -> Memory.Heap.DisjointFrom h k
      -> Memory.Heap.DisjointFrom h1 k
        \Conjunction Memory.Heap.DisjointFrom (Memory.Heap.union h1 k) h0
        \Conjunction Map.Avl.EquivalentTo
                      (Memory.Heap.union h k) (Memory.Heap.union (Memory.Heap.union h1 k) h0).
Proof.
  intros h h1 h0 k d e g.
  let proof g' := disjointness_congruence &h (Memory.Heap.union &h1 &h0) &k &e &g.
  modus aequans (disjointness_union &h1 &h0 &k), &g' |- parts.
  match &parts with | g1 g0 end.
  let proof d'
    := modus aequans (disjointness_union &h1 &k &h0),
        (&d \conj (Memory.Heap.Law.disjointness.symmetry &h0 &k &g0)).
  let proof e1
    := union_congruence &h (Memory.Heap.union &h1 &h0) &k &k
        &e (Map.Avl.Law.equivalence.reflexivity &k).
  let proof e2
    := Map.Avl.Law.equivalence.transitivity _ _ _
        &e1 (Memory.Heap.Law.union.associativity &h1 &h0 &k).
  let proof e3
    := Map.Avl.Law.equivalence.transitivity _ _ _
        &e2
        (union_congruence &h1 &h1 (Memory.Heap.union &h0 &k) (Memory.Heap.union &k &h0)
          (Map.Avl.Law.equivalence.reflexivity &h1)
            (Memory.Heap.Law.union.commutativity &h0 &k &g0)).
  let proof e4
    := Map.Avl.Law.equivalence.transitivity _ _ _
        &e3
        (Map.Avl.Law.equivalence.symmetry _ _ (Memory.Heap.Law.union.associativity &h1 &k &h0)).
  ipso (&g1 \conj (&d' \conj &e4)).
Qed.

(* A heap equivalent to the one cell [a] holding [v] holds [v] at [a]. *)
(* Imp.Pointer.Law.points_to_retrieval *)
#[local]
Lemma points_to_retrieval
  : \forall (h : Memory.Heap) (a : \Integer) (v : \Integer),
      Map.Avl.EquivalentTo h (Map.Avl.insert (a \product v) Memory.Heap.empty)
      -> Map.Avl.find a h = Some v.
Proof.
  intros h a v e.
  ipso (trans (&e &a), (Map.Avl.Law.insertion.retrieval &a &v Memory.Heap.empty)).
Qed.

(* Writing [w] at [a] in a heap equivalent to [m] with [v] at [a] gives [m]
 * with [w] at [a].
 *)
(* Imp.Pointer.Law.insertion_overwriting *)
#[local]
Lemma insertion_overwriting
  : \forall (h : Memory.Heap) (m : Memory.Heap) (a : \Integer) (v : \Integer) (w : \Integer),
      Map.Avl.EquivalentTo h (Map.Avl.insert (a \product v) m)
      -> Map.Avl.EquivalentTo (Map.Avl.insert (a \product w) h) (Map.Avl.insert (a \product w) m).
Proof.
  intros h m a v w e.
  apply \delta-reduction Map.Avl.EquivalentTo to |- *.
  apply \beta-reduction to |- *.
  intro b.
  match (&b == &a) with | | end |- t.
  - let proof q
      := modus aequans
          (Setoid.Decidable.reflection &b &a), &t.
    leibniz &q in |- *.
    ipso (trans (Map.Avl.Law.insertion.retrieval &a &w &h),
            (symm (Map.Avl.Law.insertion.retrieval &a &w &m))).
  - let proof q
      := modus aequans
          (Setoid.Decidable.Law.equality.refutation &b &a), &t.
    euclid Map.Avl.find &b (Map.Avl.insert (&a \product &w) &h)
      = Map.Avl.find &b (Map.Avl.insert (&a \product &w) &m)
        per Map.Avl.Law.insertion.independence &b &a &w &h &q, &e &b,
            Map.Avl.Law.insertion.independence &b &a &v &m &q,
            Map.Avl.Law.insertion.independence &b &a &w &m &q.
Qed.

(* Freeing the one cell of a heap leaves no cell. *)
(* Imp.Pointer.Law.removal_emptiness *)
#[local]
Lemma removal_emptiness
  : \forall (h : Memory.Heap) (a : \Integer) (v : \Integer),
      Map.Avl.EquivalentTo h (Map.Avl.insert (a \product v) Memory.Heap.empty)
      -> Map.Avl.EquivalentTo (Map.Avl.remove a h) Memory.Heap.empty.
Proof.
  intros h a v e.
  apply \delta-reduction Map.Avl.EquivalentTo to |- *.
  apply \beta-reduction to |- *.
  intro b.
  match (&b == &a) with | | end |- t.
  - let proof q
      := modus aequans
          (Setoid.Decidable.reflection &b &a), &t.
    leibniz &q in |- *.
    ipso (Map.Avl.Law.removal.absence &a &h).
  - let proof q
      := modus aequans
          (Setoid.Decidable.Law.equality.refutation &b &a), &t.
    euclid Map.Avl.find &b (Map.Avl.remove &a &h)
      = Map.Avl.find &b Memory.Heap.empty
        per Map.Avl.Law.removal.independence &b &a &h &q, &e &b,
            Map.Avl.Law.insertion.independence &b &a &v Memory.Heap.empty &q.
Qed.

(* A run changes no location outside those that [c] writes. *)
(* Imp.Pointer.Law.unmodified *)
#[local]
Lemma unmodified
  : \forall (c : Pointer) (s : Imp.State) (h : Memory.Heap) (o : Outcome),
      Execution c s h o
      -> match o with
         | Imp.Pointer.Outcome.Normal t k =>
            \forall (x : \Nat0), \neg Imp.Pointer.Modifies c x -> s x = t x
         | Imp.Pointer.Outcome.Fault => \Verum
         end.
Proof.
  intros c s h o r.
  let P : Pointer -> Imp.State -> Memory.Heap -> Outcome -> \Prop
    := \fun (c : Pointer) (s : Imp.State) (h : Memory.Heap) (o : Outcome) .
        match o with
        | Imp.Pointer.Outcome.Normal t k =>
            \forall (x : \Nat0), \neg Imp.Pointer.Modifies c x -> s x = t x
        | Imp.Pointer.Outcome.Fault => \Verum
        end.
  lemma at_skip
    : \forall (s : Imp.State) (h : Memory.Heap),
        &P Imp.Pointer.Skip s h (Imp.Pointer.Outcome.Normal s h).
  {
    intros s' h' x n.
    quod idem est.
  }
  lemma at_assignment
    : \forall (y : \Nat0) (a : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap),
        &P (Imp.Pointer.Assignment y a) s h
          (Imp.Pointer.Outcome.Normal
            (Assignment.McCarthy.store s (y \assignment Imp.Arithmetic.evaluate a s)) h).
  {
    intros y a s' h' x n.
    ipso
      (symm (Assignment.McCarthy.Law.preservation &s' &y (Imp.Arithmetic.evaluate &a &s') &x &n)).
  }
  lemma at_lookup
    : \forall (y : \Nat0) (e : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap) (v : \Integer),
        Map.Avl.find (Imp.Arithmetic.evaluate e s) h = Some v
        -> &P (Imp.Pointer.Lookup y e) s h
            (Imp.Pointer.Outcome.Normal (Assignment.McCarthy.store s (y \assignment v)) h).
  {
    intros y e s' h' v f x n.
    ipso (symm (Assignment.McCarthy.Law.preservation &s' &y &v &x &n)).
  }
  lemma at_mutation
    : \forall (e : Imp.Arithmetic) (e' : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap)
        (v : \Integer),
        Map.Avl.find (Imp.Arithmetic.evaluate e s) h = Some v
        -> &P (Imp.Pointer.Mutation e e') s h
            (Imp.Pointer.Outcome.Normal s
              (Map.Avl.insert
                ((Imp.Arithmetic.evaluate e s) \product (Imp.Arithmetic.evaluate e' s)) h)).
  {
    intros e e' s' h' v f x n.
    quod idem est.
  }
  lemma at_allocation
    : \forall (y : \Nat0) (es : \List.Plus[Imp.Arithmetic]) (s : Imp.State) (h : Memory.Heap)
        (a : \Integer),
        Memory.Heap.DisjointFrom h
          (Memory.Heap.block a
            ((\fun (e : Imp.Arithmetic) . Imp.Arithmetic.evaluate e s) \map es))
        -> &P (Imp.Pointer.Allocation y es) s h
            (Imp.Pointer.Outcome.Normal
              (Assignment.McCarthy.store s (y \assignment a))
              (Memory.Heap.union h
                (Memory.Heap.block a
                  ((\fun (e : Imp.Arithmetic) . Imp.Arithmetic.evaluate e s) \map es)))).
  {
    intros y es s' h' a g x n.
    ipso (symm (Assignment.McCarthy.Law.preservation &s' &y &a &x &n)).
  }
  lemma at_deallocation
    : \forall (e : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap) (v : \Integer),
        Map.Avl.find (Imp.Arithmetic.evaluate e s) h = Some v
        -> &P (Imp.Pointer.Deallocation e) s h
            (Imp.Pointer.Outcome.Normal s
              (Map.Avl.remove (Imp.Arithmetic.evaluate e s) h)).
  {
    intros e s' h' v f x n.
    quod idem est.
  }
  lemma at_fault
    : \forall (c : Pointer) (s : Imp.State) (h : Memory.Heap) (a : \Integer),
        Imp.Pointer.address c s = Some a -> Map.Avl.find a h = None
        -> &P c s h Imp.Pointer.Outcome.Fault.
  {
    intros c' s' h' a f n.
    ipso \verum.
  }
  lemma at_sequence
    : \forall (c : Pointer) (d : Pointer) (s : Imp.State) (h : Memory.Heap) (t : Imp.State)
        (k : Memory.Heap) (o : Outcome),
        Execution c s h (Imp.Pointer.Outcome.Normal t k)
        -> &P c s h (Imp.Pointer.Outcome.Normal t k)
        -> Execution d t k o -> &P d t k o
        -> &P (Imp.Pointer.Sequence c d) s h o.
  {
    intros c' d s' h' t k o' p IHc q IHd.
    match &o' with | u m | end.
    - intros x n.
      let proof nc
        : \neg Imp.Pointer.Modifies &c' &x
        := \fun (j : Imp.Pointer.Modifies &c' &x) . &n (&j \disj _).
      let proof nd
        : \neg Imp.Pointer.Modifies &d &x
        := \fun (j : Imp.Pointer.Modifies &d &x) . &n (_ \disj &j).
      ipso (trans (&IHc &x &nc), (&IHd &x &nd)).
    - ipso \verum.
  }
  lemma at_interruption
    : \forall (c : Pointer) (d : Pointer) (s : Imp.State) (h : Memory.Heap),
        Execution c s h Imp.Pointer.Outcome.Fault -> &P c s h Imp.Pointer.Outcome.Fault
        -> &P (Imp.Pointer.Sequence c d) s h Imp.Pointer.Outcome.Fault.
  {
    intros c' d s' h' p IH.
    ipso \verum.
  }
  lemma at_then
    : \forall (b : Imp.Boolean) (c : Pointer) (d : Pointer) (s : Imp.State) (h : Memory.Heap)
        (o : Outcome),
        Imp.Boolean.evaluate b s = true -> Execution c s h o -> &P c s h o
        -> &P (Imp.Pointer.Conditional b c d) s h o.
  {
    intros b c' d s' h' o' e p IH.
    match &o' with | u m | end.
    - intros x n.
      ipso (&IH &x (\fun (j : Imp.Pointer.Modifies &c' &x) . &n (&j \disj _))).
    - ipso \verum.
  }
  lemma at_else
    : \forall (b : Imp.Boolean) (c : Pointer) (d : Pointer) (s : Imp.State) (h : Memory.Heap)
        (o : Outcome),
        Imp.Boolean.evaluate b s = false -> Execution d s h o -> &P d s h o
        -> &P (Imp.Pointer.Conditional b c d) s h o.
  {
    intros b c' d s' h' o' e p IH.
    match &o' with | u m | end.
    - intros x n.
      ipso (&IH &x (\fun (j : Imp.Pointer.Modifies &d &x) . &n (_ \disj &j))).
    - ipso \verum.
  }
  lemma at_exit
    : \forall (b : Imp.Boolean) (c : Pointer) (s : Imp.State) (h : Memory.Heap),
        Imp.Boolean.evaluate b s = false
        -> &P (Imp.Pointer.While b c) s h (Imp.Pointer.Outcome.Normal s h).
  {
    intros b c' s' h' e x n.
    quod idem est.
  }
  lemma at_iteration
    : \forall (b : Imp.Boolean) (c : Pointer) (s : Imp.State) (h : Memory.Heap) (o : Outcome),
        Imp.Boolean.evaluate b s = true
        -> Execution (Imp.Pointer.Sequence c (Imp.Pointer.While b c)) s h o
        -> &P (Imp.Pointer.Sequence c (Imp.Pointer.While b c)) s h o
        -> &P (Imp.Pointer.While b c) s h o.
  {
    intros b c' s' h' o' e p IH.
    match &o' with | u m | end.
    - intros x n.
      lemma ns : \neg Imp.Pointer.Modifies (Imp.Pointer.Sequence &c' (Imp.Pointer.While &b &c')) &x.
      {
        intro j.
        match &j with | j1 | j2 end.
        - ex (&n &j1) quodlibet.
        - ex (&n &j2) quodlibet.
      }
      ipso (&IH &x &ns).
    - ipso \verum.
  }
  let proof facto
    := Imp.Pointer.Execution.induction &P
        &at_skip &at_assignment &at_lookup &at_mutation &at_allocation &at_deallocation
        &at_fault &at_sequence &at_interruption &at_then &at_else &at_exit &at_iteration
        &c &s &h &o &r.
  ipso facto.
Qed.

(* A run from [h], equivalent to the disjoint [union h1 h0], is one from [h1]
 * with [h0] added: either [c] faults from [h1], or [c] runs from [h1] to a
 * heap [k1] whose union with [h0] is equivalent to the heap the run ends in.
 *)
(* Imp.Pointer.Law.locality *)
#[local]
Lemma locality
  : \forall (c : Pointer) (s : Imp.State) (h : Memory.Heap) (o : Outcome),
      Execution c s h o
      -> \forall (h1 : Memory.Heap) (h0 : Memory.Heap),
          Memory.Heap.DisjointFrom h1 h0 -> Map.Avl.EquivalentTo h (Memory.Heap.union h1 h0)
          -> Execution c s h1 Imp.Pointer.Outcome.Fault
            \Disjunction match o with
                         | Imp.Pointer.Outcome.Normal t k =>
                            \forsome (k1 : Memory.Heap),
                              Execution c s h1 (Imp.Pointer.Outcome.Normal t k1)
                              \Conjunction Memory.Heap.DisjointFrom k1 h0
                              \Conjunction Map.Avl.EquivalentTo k (Memory.Heap.union k1 h0)
                         | Imp.Pointer.Outcome.Fault => \Falsum
                         end.
Proof.
  intros c s h o r.
  let P : Pointer -> Imp.State -> Memory.Heap -> Outcome -> \Prop
    := \fun (c : Pointer) (s : Imp.State) (h : Memory.Heap) (o : Outcome) .
        \forall (h1 : Memory.Heap) (h0 : Memory.Heap),
          Memory.Heap.DisjointFrom h1 h0 -> Map.Avl.EquivalentTo h (Memory.Heap.union h1 h0)
          -> Execution c s h1 Imp.Pointer.Outcome.Fault
            \Disjunction match o with
                         | Imp.Pointer.Outcome.Normal t k =>
                            \forsome (k1 : Memory.Heap),
                              Execution c s h1 (Imp.Pointer.Outcome.Normal t k1)
                              \Conjunction Memory.Heap.DisjointFrom k1 h0
                              \Conjunction Map.Avl.EquivalentTo k (Memory.Heap.union k1 h0)
                         | Imp.Pointer.Outcome.Fault => \Falsum
                         end.
  lemma at_skip
    : \forall (s : Imp.State) (h : Memory.Heap),
        &P Imp.Pointer.Skip s h (Imp.Pointer.Outcome.Normal s h).
  {
    intros s' h' h1 h0 d g.
    ipso (_ \disj
            (Exists.introduction &h1
              ((Imp.Pointer.Execution.Skip &s' &h1) \conj (&d \conj &g)))).
  }
  lemma at_assignment
    : \forall (y : \Nat0) (a : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap),
        &P (Imp.Pointer.Assignment y a) s h
          (Imp.Pointer.Outcome.Normal
            (Assignment.McCarthy.store s (y \assignment Imp.Arithmetic.evaluate a s)) h).
  {
    intros y a s' h' h1 h0 d g.
    ipso (_ \disj
            (Exists.introduction &h1
              ((Imp.Pointer.Execution.Assignment &y &a &s' &h1) \conj (&d \conj &g)))).
  }
  lemma at_lookup
    : \forall (y : \Nat0) (e : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap) (v : \Integer),
        Map.Avl.find (Imp.Arithmetic.evaluate e s) h = Some v
        -> &P (Imp.Pointer.Lookup y e) s h
            (Imp.Pointer.Outcome.Normal (Assignment.McCarthy.store s (y \assignment v)) h).
  {
    intros y e s' h' v f h1 h0 d g.
    match (Map.Avl.find (Imp.Arithmetic.evaluate &e &s') &h1) with | | w end |- n.
    - ipso ((Imp.Pointer.Execution.Fault (Imp.Pointer.Lookup &y &e) &s' &h1
                (Imp.Arithmetic.evaluate &e &s') (Identity.reflexivity _) &n) \disj _).
    - let proof m := union_presence &h' &h1 &h0 (Imp.Arithmetic.evaluate &e &s') &w &g &n.
      leibniz &f in &m.
      let proof q := Option.Law.some.injectivity &m.
      leibniz &q in |- *.
      ipso (_ \disj
              (Exists.introduction &h1
                ((Imp.Pointer.Execution.Lookup &y &e &s' &h1 &w &n) \conj (&d \conj &g)))).
  }
  lemma at_mutation
    : \forall (e : Imp.Arithmetic) (e' : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap)
        (v : \Integer),
        Map.Avl.find (Imp.Arithmetic.evaluate e s) h = Some v
        -> &P (Imp.Pointer.Mutation e e') s h
            (Imp.Pointer.Outcome.Normal s
              (Map.Avl.insert
                ((Imp.Arithmetic.evaluate e s) \product (Imp.Arithmetic.evaluate e' s)) h)).
  {
    intros e e' s' h' v f h1 h0 d g.
    match (Map.Avl.find (Imp.Arithmetic.evaluate &e &s') &h1) with | | w end |- n.
    - ipso ((Imp.Pointer.Execution.Fault (Imp.Pointer.Mutation &e &e') &s' &h1
                (Imp.Arithmetic.evaluate &e &s') (Identity.reflexivity _) &n) \disj _).
    - let proof parts
        := union_insertion &h' &h1 &h0
            (Imp.Arithmetic.evaluate &e &s') (Imp.Arithmetic.evaluate &e' &s') &w &d &g &n.
      match &parts with | d' g' end.
      ipso (_ \disj
              (Exists.introduction _
                ((Imp.Pointer.Execution.Mutation &e &e' &s' &h1 &w &n) \conj
                  (&d' \conj &g')))).
  }
  lemma at_allocation
    : \forall (y : \Nat0) (es : \List.Plus[Imp.Arithmetic]) (s : Imp.State) (h : Memory.Heap)
        (a : \Integer),
        Memory.Heap.DisjointFrom h
          (Memory.Heap.block a
            ((\fun (e : Imp.Arithmetic) . Imp.Arithmetic.evaluate e s) \map es))
        -> &P (Imp.Pointer.Allocation y es) s h
            (Imp.Pointer.Outcome.Normal
              (Assignment.McCarthy.store s (y \assignment a))
              (Memory.Heap.union h
                (Memory.Heap.block a
                  ((\fun (e : Imp.Arithmetic) . Imp.Arithmetic.evaluate e s) \map es)))).
  {
    intros y es s' h' a b h1 h0 d g.
    let proof parts := union_allocation &h' &h1 &h0 _ &d &g &b.
    match &parts with | b1 rest end.
    match &rest with | d' g' end.
    ipso (_ \disj
            (Exists.introduction _
              ((Imp.Pointer.Execution.Allocation &y &es &s' &h1 &a &b1) \conj
                (&d' \conj &g')))).
  }
  lemma at_deallocation
    : \forall (e : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap) (v : \Integer),
        Map.Avl.find (Imp.Arithmetic.evaluate e s) h = Some v
        -> &P (Imp.Pointer.Deallocation e) s h
            (Imp.Pointer.Outcome.Normal s
              (Map.Avl.remove (Imp.Arithmetic.evaluate e s) h)).
  {
    intros e s' h' v f h1 h0 d g.
    match (Map.Avl.find (Imp.Arithmetic.evaluate &e &s') &h1) with | | w end |- n.
    - ipso ((Imp.Pointer.Execution.Fault (Imp.Pointer.Deallocation &e) &s' &h1
                (Imp.Arithmetic.evaluate &e &s') (Identity.reflexivity _) &n) \disj _).
    - let proof parts := union_removal &h' &h1 &h0 (Imp.Arithmetic.evaluate &e &s') &w &d &g &n.
      match &parts with | d' g' end.
      ipso (_ \disj
              (Exists.introduction _
                ((Imp.Pointer.Execution.Deallocation &e &s' &h1 &w &n) \conj
                  (&d' \conj &g')))).
  }
  lemma at_fault
    : \forall (c : Pointer) (s : Imp.State) (h : Memory.Heap) (a : \Integer),
        Imp.Pointer.address c s = Some a -> Map.Avl.find a h = None
        -> &P c s h Imp.Pointer.Outcome.Fault.
  {
    intros c' s' h' a f n h1 h0 d g.
    let proof both := union_absence &h' &h1 &h0 &a &g &n.
    match &both with | n1 n0 end.
    ipso ((Imp.Pointer.Execution.Fault &c' &s' &h1 &a &f &n1) \disj _).
  }
  lemma at_sequence
    : \forall (c : Pointer) (d : Pointer) (s : Imp.State) (h : Memory.Heap) (t : Imp.State)
        (k : Memory.Heap) (o : Outcome),
        Execution c s h (Imp.Pointer.Outcome.Normal t k)
        -> &P c s h (Imp.Pointer.Outcome.Normal t k)
        -> Execution d t k o -> &P d t k o
        -> &P (Imp.Pointer.Sequence c d) s h o.
  {
    intros c' d s' h' t k o' p IHc q IHd h1 h0 j g.
    match (&IHc &h1 &h0 &j &g) with | fc | nc end.
    - ipso ((Imp.Pointer.Execution.Interruption &c' &d &s' &h1 &fc) \disj _).
    - match &nc with | k1 nc1 end.
      match &nc1 with | p1 nc2 end.
      match &nc2 with | j1 g1 end.
      match (&IHd &k1 &h0 &j1 &g1) with | fd | nd end.
      + ipso ((Imp.Pointer.Execution.Sequence &c' &d &s' &h1 &t &k1 _ &p1 &fd) \disj _).
      + match &o' with | u m | end.
        * match &nd with | m1 nd1 end.
          match &nd1 with | q1 nd2 end.
          match &nd2 with | j2 g2 end.
          ipso (_ \disj
                  (Exists.introduction &m1
                    ((Imp.Pointer.Execution.Sequence &c' &d &s' &h1 &t &k1 _ &p1 &q1) \conj
                      (&j2 \conj &g2)))).
        * ex &nd quodlibet.
  }
  lemma at_interruption
    : \forall (c : Pointer) (d : Pointer) (s : Imp.State) (h : Memory.Heap),
        Execution c s h Imp.Pointer.Outcome.Fault -> &P c s h Imp.Pointer.Outcome.Fault
        -> &P (Imp.Pointer.Sequence c d) s h Imp.Pointer.Outcome.Fault.
  {
    intros c' d s' h' p IH h1 h0 j g.
    match (&IH &h1 &h0 &j &g) with | f | f end.
    - ipso ((Imp.Pointer.Execution.Interruption &c' &d &s' &h1 &f) \disj _).
    - ex &f quodlibet.
  }
  lemma at_then
    : \forall (b : Imp.Boolean) (c : Pointer) (d : Pointer) (s : Imp.State) (h : Memory.Heap)
        (o : Outcome),
        Imp.Boolean.evaluate b s = true -> Execution c s h o -> &P c s h o
        -> &P (Imp.Pointer.Conditional b c d) s h o.
  {
    intros b c' d s' h' o' e p IH h1 h0 j g.
    match (&IH &h1 &h0 &j &g) with | f | n end.
    - ipso ((Imp.Pointer.Execution.Consequent &b &c' &d &s' &h1 _ &e &f) \disj _).
    - match &o' with | t k | end.
      + match &n with | k1 n1 end.
        match &n1 with | p1 n2 end.
        match &n2 with | j1 g1 end.
        ipso (_ \disj
                (Exists.introduction &k1
                  ((Imp.Pointer.Execution.Consequent &b &c' &d &s' &h1 _ &e &p1) \conj
                    (&j1 \conj &g1)))).
      + ex &n quodlibet.
  }
  lemma at_else
    : \forall (b : Imp.Boolean) (c : Pointer) (d : Pointer) (s : Imp.State) (h : Memory.Heap)
        (o : Outcome),
        Imp.Boolean.evaluate b s = false -> Execution d s h o -> &P d s h o
        -> &P (Imp.Pointer.Conditional b c d) s h o.
  {
    intros b c' d s' h' o' e p IH h1 h0 j g.
    match (&IH &h1 &h0 &j &g) with | f | n end.
    - ipso ((Imp.Pointer.Execution.Alternative &b &c' &d &s' &h1 _ &e &f) \disj _).
    - match &o' with | t k | end.
      + match &n with | k1 n1 end.
        match &n1 with | p1 n2 end.
        match &n2 with | j1 g1 end.
        ipso (_ \disj
                (Exists.introduction &k1
                  ((Imp.Pointer.Execution.Alternative &b &c' &d &s' &h1 _ &e &p1) \conj
                    (&j1 \conj &g1)))).
      + ex &n quodlibet.
  }
  lemma at_exit
    : \forall (b : Imp.Boolean) (c : Pointer) (s : Imp.State) (h : Memory.Heap),
        Imp.Boolean.evaluate b s = false
        -> &P (Imp.Pointer.While b c) s h (Imp.Pointer.Outcome.Normal s h).
  {
    intros b c' s' h' e h1 h0 d g.
    ipso (_ \disj
            (Exists.introduction &h1
              ((Imp.Pointer.Execution.Exit &b &c' &s' &h1 &e) \conj (&d \conj &g)))).
  }
  lemma at_iteration
    : \forall (b : Imp.Boolean) (c : Pointer) (s : Imp.State) (h : Memory.Heap) (o : Outcome),
        Imp.Boolean.evaluate b s = true
        -> Execution (Imp.Pointer.Sequence c (Imp.Pointer.While b c)) s h o
        -> &P (Imp.Pointer.Sequence c (Imp.Pointer.While b c)) s h o
        -> &P (Imp.Pointer.While b c) s h o.
  {
    intros b c' s' h' o' e p IH h1 h0 j g.
    match (&IH &h1 &h0 &j &g) with | f | n end.
    - ipso ((Imp.Pointer.Execution.Iteration &b &c' &s' &h1 _ &e &f) \disj _).
    - match &o' with | t k | end.
      + match &n with | k1 n1 end.
        match &n1 with | p1 n2 end.
        match &n2 with | j1 g1 end.
        ipso (_ \disj
                (Exists.introduction &k1
                  ((Imp.Pointer.Execution.Iteration &b &c' &s' &h1 _ &e &p1) \conj
                    (&j1 \conj &g1)))).
      + ex &n quodlibet.
  }
  let proof facto
    := Imp.Pointer.Execution.induction &P
        &at_skip &at_assignment &at_lookup &at_mutation &at_allocation &at_deallocation
        &at_fault &at_sequence &at_interruption &at_then &at_else &at_exit &at_iteration
        &c &s &h &o &r.
  ipso facto.
Qed.

(* What a run of each form of command is made of. *)
(* Imp.Pointer.Law.execution_inversion *)
#[local]
Lemma execution_inversion
  : \forall (c : Pointer) (s : Imp.State) (h : Memory.Heap) (o : Outcome),
      Execution c s h o
      -> match c with
         | Imp.Pointer.Skip => o = Imp.Pointer.Outcome.Normal s h
         | Imp.Pointer.Assignment x a =>
            o = Imp.Pointer.Outcome.Normal
                  (Assignment.McCarthy.store s (x \assignment Imp.Arithmetic.evaluate a s)) h
         | Imp.Pointer.Lookup x e =>
            (\forsome (v : \Integer),
              Map.Avl.find (Imp.Arithmetic.evaluate e s) h = Some v
              \Conjunction o = Imp.Pointer.Outcome.Normal
                                (Assignment.McCarthy.store s (x \assignment v)) h)
            \Disjunction (Map.Avl.find (Imp.Arithmetic.evaluate e s) h = None
                          \Conjunction o = Imp.Pointer.Outcome.Fault)
         | Imp.Pointer.Mutation e e' =>
            (\forsome (v : \Integer),
              Map.Avl.find (Imp.Arithmetic.evaluate e s) h = Some v
              \Conjunction o = Imp.Pointer.Outcome.Normal s
                                (Map.Avl.insert
                                  ((Imp.Arithmetic.evaluate e s)
                                    \product (Imp.Arithmetic.evaluate e' s))
                                    h))
            \Disjunction (Map.Avl.find (Imp.Arithmetic.evaluate e s) h = None
                          \Conjunction o = Imp.Pointer.Outcome.Fault)
         | Imp.Pointer.Allocation x es =>
            \forsome (a : \Integer),
              Memory.Heap.DisjointFrom h
                (Memory.Heap.block a
                  ((\fun (e : Imp.Arithmetic) . Imp.Arithmetic.evaluate e s) \map es))
              \Conjunction o = Imp.Pointer.Outcome.Normal
                                (Assignment.McCarthy.store s (x \assignment a))
                                (Memory.Heap.union h
                                  (Memory.Heap.block a
                                    ((\fun (e : Imp.Arithmetic) . Imp.Arithmetic.evaluate e s)
                                      \map es)))
         | Imp.Pointer.Deallocation e =>
            (\forsome (v : \Integer),
              Map.Avl.find (Imp.Arithmetic.evaluate e s) h = Some v
              \Conjunction o = Imp.Pointer.Outcome.Normal s
                                (Map.Avl.remove (Imp.Arithmetic.evaluate e s) h))
            \Disjunction (Map.Avl.find (Imp.Arithmetic.evaluate e s) h = None
                          \Conjunction o = Imp.Pointer.Outcome.Fault)
         | Imp.Pointer.Sequence c1 c2 =>
            (\forsome (t : Imp.State), \forsome (k : Memory.Heap),
              Execution c1 s h (Imp.Pointer.Outcome.Normal t k) \Conjunction Execution c2 t k o)
            \Disjunction
              (Execution c1 s h Imp.Pointer.Outcome.Fault
                \Conjunction o = Imp.Pointer.Outcome.Fault)
         | Imp.Pointer.Conditional b c1 c2 =>
            (Imp.Boolean.evaluate b s = true \Conjunction Execution c1 s h o)
            \Disjunction (Imp.Boolean.evaluate b s = false \Conjunction Execution c2 s h o)
         | Imp.Pointer.While b c1 =>
            (Imp.Boolean.evaluate b s = false \Conjunction o = Imp.Pointer.Outcome.Normal s h)
            \Disjunction (Imp.Boolean.evaluate b s = true
                          \Conjunction Execution (Imp.Pointer.Sequence c1 (Imp.Pointer.While b c1))
                            s h o)
         end.
Proof.
  intros c s h o r.
  let P : Pointer -> Imp.State -> Memory.Heap -> Outcome -> \Prop
    := \fun (c : Pointer) (s : Imp.State) (h : Memory.Heap) (o : Outcome) .
        match c with
        | Imp.Pointer.Skip => o = Imp.Pointer.Outcome.Normal s h
        | Imp.Pointer.Assignment x a =>
            o = Imp.Pointer.Outcome.Normal
                  (Assignment.McCarthy.store s (x \assignment Imp.Arithmetic.evaluate a s)) h
        | Imp.Pointer.Lookup x e =>
            (\forsome (v : \Integer),
              Map.Avl.find (Imp.Arithmetic.evaluate e s) h = Some v
              \Conjunction o = Imp.Pointer.Outcome.Normal
                                (Assignment.McCarthy.store s (x \assignment v)) h)
            \Disjunction (Map.Avl.find (Imp.Arithmetic.evaluate e s) h = None
                          \Conjunction o = Imp.Pointer.Outcome.Fault)
        | Imp.Pointer.Mutation e e' =>
            (\forsome (v : \Integer),
              Map.Avl.find (Imp.Arithmetic.evaluate e s) h = Some v
              \Conjunction o = Imp.Pointer.Outcome.Normal s
                                (Map.Avl.insert
                                  ((Imp.Arithmetic.evaluate e s)
                                    \product (Imp.Arithmetic.evaluate e' s))
                                    h))
            \Disjunction (Map.Avl.find (Imp.Arithmetic.evaluate e s) h = None
                          \Conjunction o = Imp.Pointer.Outcome.Fault)
        | Imp.Pointer.Allocation x es =>
            \forsome (a : \Integer),
              Memory.Heap.DisjointFrom h
                (Memory.Heap.block a
                  ((\fun (e : Imp.Arithmetic) . Imp.Arithmetic.evaluate e s) \map es))
              \Conjunction o = Imp.Pointer.Outcome.Normal
                                (Assignment.McCarthy.store s (x \assignment a))
                                (Memory.Heap.union h
                                  (Memory.Heap.block a
                                    ((\fun (e : Imp.Arithmetic) . Imp.Arithmetic.evaluate e s)
                                      \map es)))
        | Imp.Pointer.Deallocation e =>
            (\forsome (v : \Integer),
              Map.Avl.find (Imp.Arithmetic.evaluate e s) h = Some v
              \Conjunction o = Imp.Pointer.Outcome.Normal s
                                (Map.Avl.remove (Imp.Arithmetic.evaluate e s) h))
            \Disjunction (Map.Avl.find (Imp.Arithmetic.evaluate e s) h = None
                          \Conjunction o = Imp.Pointer.Outcome.Fault)
        | Imp.Pointer.Sequence c1 c2 =>
            (\forsome (t : Imp.State), \forsome (k : Memory.Heap),
              Execution c1 s h (Imp.Pointer.Outcome.Normal t k) \Conjunction Execution c2 t k o)
            \Disjunction
              (Execution c1 s h Imp.Pointer.Outcome.Fault
                \Conjunction o = Imp.Pointer.Outcome.Fault)
        | Imp.Pointer.Conditional b c1 c2 =>
            (Imp.Boolean.evaluate b s = true \Conjunction Execution c1 s h o)
            \Disjunction (Imp.Boolean.evaluate b s = false \Conjunction Execution c2 s h o)
        | Imp.Pointer.While b c1 =>
            (Imp.Boolean.evaluate b s = false \Conjunction o = Imp.Pointer.Outcome.Normal s h)
            \Disjunction (Imp.Boolean.evaluate b s = true
                          \Conjunction Execution (Imp.Pointer.Sequence c1 (Imp.Pointer.While b c1))
                            s h o)
        end.
  lemma at_fault
    : \forall (c : Pointer) (s : Imp.State) (h : Memory.Heap) (a : \Integer),
        Imp.Pointer.address c s = Some a -> Map.Avl.find a h = None
        -> &P c s h Imp.Pointer.Outcome.Fault.
  {
    intros c' s' h' a f n.
    match &c' with
    | Skip | Assignment y a' | Lookup y e | Mutation e e' | Allocation y es | Deallocation e
    | Sequence c1 c2 | Conditional b c1 c2 | While b c1
    end.
    - quod est absurdum.
    - quod est absurdum.
    - let proof q := Option.Law.some.injectivity &f.
      leibniz (symm &q) in &n.
      ipso (_ \disj (&n \conj (refl _))).
    - let proof q := Option.Law.some.injectivity &f.
      leibniz (symm &q) in &n.
      ipso (_ \disj (&n \conj (refl _))).
    - quod est absurdum.
    - let proof q := Option.Law.some.injectivity &f.
      leibniz (symm &q) in &n.
      ipso (_ \disj (&n \conj (refl _))).
    - quod est absurdum.
    - quod est absurdum.
    - quod est absurdum.
  }
  let proof facto
    := Imp.Pointer.Execution.induction &P
        (\fun (s : Imp.State) (h : Memory.Heap) . refl _)
        (\fun (x : \Nat0) (a : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap) . refl _)
        (\fun (x : \Nat0) (e : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap) (v : \Integer)
            (f : Map.Avl.find (Imp.Arithmetic.evaluate e s) h = Some v) .
          (Exists.introduction v (f \conj (refl _))) \disj _)
        (\fun (e : Imp.Arithmetic) (e' : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap)
            (v : \Integer) (f : Map.Avl.find (Imp.Arithmetic.evaluate e s) h = Some v) .
          (Exists.introduction v (f \conj (refl _))) \disj _)
        (\fun (x : \Nat0) (es : \List.Plus[Imp.Arithmetic]) (s : Imp.State) (h : Memory.Heap)
            (a : \Integer)
            (d : Memory.Heap.DisjointFrom h
                  (Memory.Heap.block a
                    ((\fun (e : Imp.Arithmetic) . Imp.Arithmetic.evaluate e s) \map es))) .
          Exists.introduction a (d \conj (refl _)))
        (\fun (e : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap) (v : \Integer)
            (f : Map.Avl.find (Imp.Arithmetic.evaluate e s) h = Some v) .
          (Exists.introduction v (f \conj (refl _))) \disj _)
        &at_fault
        (\fun (c : Pointer) (d : Pointer) (s : Imp.State) (h : Memory.Heap) (t : Imp.State)
            (k : Memory.Heap) (o : Outcome)
            (p : Execution c s h (Imp.Pointer.Outcome.Normal t k)) _ (q : Execution d t k o) _ .
          (Exists.introduction t (Exists.introduction k (p \conj q))) \disj _)
        (\fun (c : Pointer) (d : Pointer) (s : Imp.State) (h : Memory.Heap)
            (p : Execution c s h Imp.Pointer.Outcome.Fault) _ .
          _ \disj (p \conj (refl _)))
        (\fun (b : Imp.Boolean) (c : Pointer) (d : Pointer) (s : Imp.State) (h : Memory.Heap)
            (o : Outcome) (e : Imp.Boolean.evaluate b s = true) (p : Execution c s h o) _ .
          (e \conj p) \disj _)
        (\fun (b : Imp.Boolean) (c : Pointer) (d : Pointer) (s : Imp.State) (h : Memory.Heap)
            (o : Outcome) (e : Imp.Boolean.evaluate b s = false) (p : Execution d s h o) _ .
          _ \disj (e \conj p))
        (\fun (b : Imp.Boolean) (c : Pointer) (s : Imp.State) (h : Memory.Heap)
            (e : Imp.Boolean.evaluate b s = false) .
          (e \conj (refl _)) \disj _)
        (\fun (b : Imp.Boolean) (c : Pointer) (s : Imp.State) (h : Memory.Heap) (o : Outcome)
            (e : Imp.Boolean.evaluate b s = true)
            (p : Execution (Imp.Pointer.Sequence c (Imp.Pointer.While b c)) s h o) _ .
          _ \disj (e \conj p))
        &c &s &h &o &r.
  ipso facto.
Qed.

End Law1. (* Imp.Pointer.Law *)
Import Law1.

(* A property of a state and a heap. *)
(* Imp.Pointer.Assertion *)
(* [\Universe] *)
Definition Assertion := Imp.State -> Memory.Heap -> \Prop.

Module Assertion. (* Imp.Pointer.Assertion *)

(* The heap holds no cell. *)
(* Imp.Pointer.Assertion.Empty *)
(* [Assertion] *)
Definition Empty : Assertion := \fun (s : Imp.State) (h : Memory.Heap) .
  Map.Avl.EquivalentTo h Memory.Heap.empty.

(* The heap holds the cells [e], [e \add 1], ... and no other, with the values of
 * [es] in order, all read in the state.
 *)
(* Imp.Pointer.Assertion.PointsTo *)
(* [Imp.Arithmetic -> \List.Plus[Imp.Arithmetic] -> Assertion] *)
Definition PointsTo : Imp.Arithmetic -> \List.Plus[Imp.Arithmetic] -> Assertion
  := \fun (e : Imp.Arithmetic) (es : \List.Plus[Imp.Arithmetic]) (s : Imp.State) (h : Memory.Heap) .
    Map.Avl.EquivalentTo h
      (Memory.Heap.block (Imp.Arithmetic.evaluate e s)
        ((\fun (e' : Imp.Arithmetic) . Imp.Arithmetic.evaluate e' s) \map es)).

#[global]
Notation "e |-> es" := (Assertion.PointsTo e es)
  (at level 30, no associativity)
  : principia_imp_pointer_scope.
#[global]
Notation "( |-> )" := Assertion.PointsTo (only parsing)
  : principia_imp_pointer_scope.

Module Conjunction. (* Imp.Pointer.Assertion.Conjunction *)

(* [p] holds of one part of the heap and [q] of the rest, the two parts
 * disjoint.
 *)
(* Imp.Pointer.Assertion.Conjunction.Separating *)
(* [Assertion -> Assertion -> Assertion] *)
Definition Separating : Assertion -> Assertion -> Assertion
  :=
    \fun (p : Assertion) (q : Assertion) (s : Imp.State) (h : Memory.Heap) .
    \forsome (h1 : Memory.Heap), \forsome (h2 : Memory.Heap),
      Memory.Heap.DisjointFrom h1 h2
      \Conjunction Map.Avl.EquivalentTo h (Memory.Heap.union h1 h2)
      \Conjunction p s h1
      \Conjunction q s h2.

End Conjunction. (* Imp.Pointer.Assertion.Conjunction *)

#[global]
Notation "p ** q" := (Assertion.Conjunction.Separating p q)
  (at level 40, left associativity)
  : principia_imp_pointer_scope.
#[global]
Notation "( ** )" := Assertion.Conjunction.Separating (only parsing)
  : principia_imp_pointer_scope.

(* [r] cannot tell apart two states that agree outside the locations that [c]
 * writes.
 *)
(* Imp.Pointer.Assertion.IndependentOf *)
(* [Assertion -> Pointer -> \Prop] *)
Definition IndependentOf := \fun (r : Assertion) (c : Pointer) .
  \forall (s : Imp.State) (t : Imp.State) (h : Memory.Heap),
    (\forall (x : \Nat0), \neg Imp.Pointer.Modifies c x -> s x = t x) -> r s h -> r t h.

Module Law. (* Imp.Pointer.Assertion.Law *)

Module conjunction. (* Imp.Pointer.Assertion.Law.conjunction *)

Module separating. (* Imp.Pointer.Assertion.Law.conjunction.separating *)

(* Imp.Pointer.Assertion.Law.conjunction.separating.commutativity *)
Theorem commutativity
  : \forall (p : Assertion) (q : Assertion) (s : Imp.State) (h : Memory.Heap),
      (p ** q) s h -> (q ** p) s h.
Proof.
  intros p q s h k.
  apply \delta-reduction Assertion.Conjunction.Separating to &k |- *.
  apply \beta-reduction to &k |- *.
  match &k with | h1 k1 end.
  match &k1 with | h2 k2 end.
  match &k2 with | d k3 end.
  match &k3 with | e k4 end.
  match &k4 with | a b end.
  let proof e'
    := Map.Avl.Law.equivalence.transitivity _ _ _
        &e (Memory.Heap.Law.union.commutativity &h1 &h2 &d).
  exists &h2.
  exists &h1.
  ipso ((Memory.Heap.Law.disjointness.symmetry &h1 &h2 &d) \conj (&e' \conj (&b \conj &a))).
Qed.

(* Imp.Pointer.Assertion.Law.conjunction.separating.associativity *)
Theorem associativity
  : \forall (p : Assertion) (q : Assertion) (r : Assertion) (s : Imp.State) (h : Memory.Heap),
      (p ** q ** r) s h \Biconditional (p ** (q ** r)) s h.
Proof.
  intros p q r s h.
  divide et impera.
  - intro k.
    apply \delta-reduction Assertion.Conjunction.Separating to &k |- *.
    apply \beta-reduction to &k |- *.
    match &k with | h12 k1 end.
    match &k1 with | h3 k2 end.
    match &k2 with | d k3 end.
    match &k3 with | e k4 end.
    match &k4 with | pq c end.
    match &pq with | h1 l1 end.
    match &l1 with | h2 l2 end.
    match &l2 with | d12 l3 end.
    match &l3 with | e12 l4 end.
    match &l4 with | a b end.
    let proof d' := Law1.disjointness_congruence &h12 (Memory.Heap.union &h1 &h2) &h3 &e12 &d.
    modus aequans (Law1.disjointness_union &h1 &h2 &h3), &d' |- parts.
    match &parts with | d13 d23 end.
    let proof d1
      := Memory.Heap.Law.disjointness.symmetry _ _
          (modus aequans (Law1.disjointness_union &h2 &h3 &h1),
            ((Memory.Heap.Law.disjointness.symmetry &h1 &h2 &d12) \conj
              (Memory.Heap.Law.disjointness.symmetry &h1 &h3 &d13))).
    let proof e1
      := Map.Avl.Law.equivalence.transitivity _ _ _
          &e
          (Law1.union_congruence &h12 (Memory.Heap.union &h1 &h2) &h3 &h3
            &e12 (Map.Avl.Law.equivalence.reflexivity &h3)).
    let proof e2
      := Map.Avl.Law.equivalence.transitivity _ _ _
          &e1 (Memory.Heap.Law.union.associativity &h1 &h2 &h3).
    let proof qr
      : (&q ** &r) &s (Memory.Heap.union &h2 &h3)
      := Exists.introduction &h2
          (Exists.introduction &h3
            (&d23 \conj
              ((Map.Avl.Law.equivalence.reflexivity _) \conj (&b \conj &c)))).
    exists &h1.
    exists (Memory.Heap.union &h2 &h3).
    ipso (&d1 \conj (&e2 \conj (&a \conj &qr))).
  - intro k.
    apply \delta-reduction Assertion.Conjunction.Separating to &k |- *.
    apply \beta-reduction to &k |- *.
    match &k  with | h1  k1 end.
    match &k1 with | h23 k2 end.
    match &k2 with | d   k3 end.
    match &k3 with | e   k4 end.
    match &k4 with | a   qr end.
    match &qr with | h2  l1 end.
    match &l1 with | h3  l2 end.
    match &l2 with | d23 l3 end.
    match &l3 with | e23 l4 end.
    match &l4 with | b   c  end.
    let proof d'
      := Law1.disjointness_congruence &h23 (Memory.Heap.union &h2 &h3) &h1
          &e23 (Memory.Heap.Law.disjointness.symmetry &h1 &h23 &d).
    modus aequans (Law1.disjointness_union &h2 &h3 &h1), &d' |- parts.
    match &parts with | d21 d31 end.
    let proof d12 := Memory.Heap.Law.disjointness.symmetry &h2 &h1 &d21.
    let proof d3
      := modus aequans (Law1.disjointness_union &h1 &h2 &h3),
          ((Memory.Heap.Law.disjointness.symmetry &h3 &h1 &d31) \conj &d23).
    let proof e1
      := Map.Avl.Law.equivalence.transitivity _ _ _
          &e
          (Law1.union_congruence &h1 &h1 &h23 (Memory.Heap.union &h2 &h3)
            (Map.Avl.Law.equivalence.reflexivity &h1) &e23).
    let proof e2
      := Map.Avl.Law.equivalence.transitivity _ _ _
          &e1
            (Map.Avl.Law.equivalence.symmetry _ _
              (Memory.Heap.Law.union.associativity &h1 &h2 &h3)).
    let proof pq
      : (&p ** &q) &s (Memory.Heap.union &h1 &h2)
      := Exists.introduction &h1
          (Exists.introduction &h2
            (&d12 \conj
              ((Map.Avl.Law.equivalence.reflexivity _) \conj (&a \conj &b)))).
    exists (Memory.Heap.union &h1 &h2).
    exists &h3.
    ipso (&d3 \conj (&e2 \conj (&pq \conj &c))).
Qed.

(* Imp.Pointer.Assertion.Law.conjunction.separating.monotonicity *)
Theorem monotonicity
  : \forall (p : Assertion) (p' : Assertion) (q : Assertion) (s : Imp.State) (h : Memory.Heap),
      (\forall (k : Memory.Heap), p s k -> p' s k)
      -> (p ** q) s h -> (p' ** q) s h.
Proof.
  intros p p' q s h f k.
  apply \delta-reduction Assertion.Conjunction.Separating to &k |- *.
  apply \beta-reduction to &k |- *.
  match &k  with | h1 k1 end.
  match &k1 with | h2 k2 end.
  match &k2 with | d  k3 end.
  match &k3 with | e  k4 end.
  match &k4 with | a  b  end.
  exists &h1.
  exists &h2.
  ipso (&d \conj (&e \conj ((&f &h1 &a) \conj &b))).
Qed.

End separating. (* Imp.Pointer.Assertion.Law.conjunction.separating *)

End conjunction. (* Imp.Pointer.Assertion.Law.conjunction *)

End Law. (* Imp.Pointer.Assertion.Law *)

End Assertion. (* Imp.Pointer.Assertion *)

Import (notations) Imp.Pointer.Assertion.

Module Law2. (* Imp.Pointer.Law *)

(* After the block [vs] is allocated at [a] into a heap with no cell, the
 * location [x], which now holds [a], points to the block.
 *)
(* Imp.Pointer.Law.points_to_allocation *)
#[local]
Lemma points_to_allocation
  : \forall (h : Memory.Heap) (s : Imp.State) (x : \Nat0) (a : \Integer)
      (vs : \List.Plus[\Integer]),
      Map.Avl.EquivalentTo h Memory.Heap.empty
      -> (Imp.Arithmetic.Location x |-> (Imp.Arithmetic.Number \map vs))
          (Assignment.McCarthy.store s (x \assignment a))
          (Memory.Heap.union h (Memory.Heap.block a vs)).
Proof.
  intros h s x a vs e.
  apply \delta-reduction Assertion.PointsTo to |- *.
  apply \beta-reduction to |- *.
  let proof l
    : Imp.Arithmetic.evaluate (Imp.Arithmetic.Location &x)
        (Assignment.McCarthy.store &s (&x \assignment &a)) = &a
    := Assignment.McCarthy.Law.inverse &s &x &a.
  let proof m
    : (\fun (e' : Imp.Arithmetic) .
        Imp.Arithmetic.evaluate e' (Assignment.McCarthy.store &s (&x \assignment &a)))
        \map (Imp.Arithmetic.Number \map &vs)
      = &vs
    := trans
        (List.Plus.Law.mapping.composition _ _ _ Imp.Arithmetic.Number
          (\fun (e' : Imp.Arithmetic) .
            Imp.Arithmetic.evaluate e' (Assignment.McCarthy.store &s (&x \assignment &a)))
          &vs),
        (List.Plus.Law.mapping.identity _ &vs).
  leibniz
    -> &l,
    -> &m
    in |- *.
  ipso (Memory.Heap.Law.union.left.identity &h (Memory.Heap.block &a &vs) &e).
Qed.

End Law2. (* Imp.Pointer.Law *)
Import Law2.

Module Law := Law1 <+ Law2. (* Imp.Pointer.Law *)

(* Separation logic for Imp with pointers. *)
Module Separation. (* Imp.Pointer.Separation *)

(* [c], started in a state and a heap where [p] holds, does not fault, and
 * stops, if it stops, where [q] holds.
 *)
(* Imp.Pointer.Separation.Valid *)
(* [Assertion -> Pointer -> Assertion -> \Prop] *)
Definition Valid := \fun (p : Assertion) (c : Pointer) (q : Assertion) .
  \forall (s : Imp.State) (h : Memory.Heap),
    p s h
    -> (\neg Execution c s h Imp.Pointer.Outcome.Fault
        \Conjunction (\forall (t : Imp.State) (k : Memory.Heap),
                        Execution c s h (Imp.Pointer.Outcome.Normal t k) -> q t k)).

#[global]
Notation "{{ p }} c {{ q }}" := (Imp.Pointer.Separation.Valid p c q)
  (at level 0, p at level 200, c at level 0, q at level 200)
  : principia_imp_pointer_scope.

(* The triples that the rules give: for each heap command a small axiom, whose
 * precondition holds of the cells the command uses and no other, the rules of
 * Hoare logic, and the frame rule. [a], [v] and [vs] in the axioms are values
 * that the triple names.
 *)
Module Derivable. (* Imp.Pointer.Separation.Derivable *)

(* Imp.Pointer.Separation.Derivable.T *)
Inductive T : Assertion -> Pointer -> Assertion -> \Prop :=
  | Skip : \forall (p : Assertion), T p Imp.Pointer.Skip p
  | Assignment
      : \forall (q : Assertion) (x : \Nat0) (a : Imp.Arithmetic),
          T (\fun (s : Imp.State) (h : Memory.Heap) .
              q (Assignment.McCarthy.store s (x \assignment Imp.Arithmetic.evaluate a s)) h)
            (Imp.Pointer.Assignment x a) q
  | Lookup
      : \forall (x : \Nat0) (e : Imp.Arithmetic) (a : \Integer) (v : \Integer),
          T (\fun (s : Imp.State) (h : Memory.Heap) .
              Imp.Arithmetic.evaluate e s = a
              \Conjunction (Imp.Arithmetic.Number a |-> [Imp.Arithmetic.Number v]%list_plus) s h)
            (Imp.Pointer.Lookup x e)
            (\fun (s : Imp.State) (h : Memory.Heap) .
              s x = v
              \Conjunction (Imp.Arithmetic.Number a |-> [Imp.Arithmetic.Number v]%list_plus) s h)
  | Mutation
      : \forall (e : Imp.Arithmetic) (e' : Imp.Arithmetic),
          T (\fun (s : Imp.State) (h : Memory.Heap) .
              \forsome (v : \Integer),
                (e |-> [Imp.Arithmetic.Number v]%list_plus) s h)
            (Imp.Pointer.Mutation e e')
            (e |-> [e']%list_plus)
  | Allocation
      : \forall (x : \Nat0) (es : \List.Plus[Imp.Arithmetic]) (vs : \List.Plus[\Integer]),
          T (\fun (s : Imp.State) (h : Memory.Heap) .
              Assertion.Empty s h
              \Conjunction (\fun (e : Imp.Arithmetic) . Imp.Arithmetic.evaluate e s) \map es = vs)
            (Imp.Pointer.Allocation x es)
            (Imp.Arithmetic.Location x |-> (Imp.Arithmetic.Number \map vs))
  | Deallocation
      : \forall (e : Imp.Arithmetic),
          T (\fun (s : Imp.State) (h : Memory.Heap) .
              \forsome (v : \Integer),
                (e |-> [Imp.Arithmetic.Number v]%list_plus) s h)
            (Imp.Pointer.Deallocation e) Assertion.Empty
  | Composition
      : \forall (p : Assertion) (q : Assertion) (r : Assertion) (c : Pointer) (d : Pointer),
          T p c q -> T q d r -> T p (Imp.Pointer.Sequence c d) r
  | Conditional
      : \forall (p : Assertion) (q : Assertion) (b : Imp.Boolean) (c : Pointer) (d : Pointer),
          T
            (\fun (s : Imp.State) (h : Memory.Heap) . p s h
              \Conjunction Imp.Boolean.evaluate b s = true)
              c q
          -> T
            (\fun (s : Imp.State) (h : Memory.Heap) . p s h
              \Conjunction Imp.Boolean.evaluate b s = false)
              d q
          -> T p (Imp.Pointer.Conditional b c d) q
  | Iteration
      : \forall (p : Assertion) (b : Imp.Boolean) (c : Pointer),
          T
            (\fun (s : Imp.State) (h : Memory.Heap) . p s h
              \Conjunction Imp.Boolean.evaluate b s = true)
              c p
          -> T p (Imp.Pointer.While b c)
              (\fun (s : Imp.State) (h : Memory.Heap) . p s h
                \Conjunction Imp.Boolean.evaluate b s = false)
  | Consequence
      : \forall (p : Assertion) (p' : Assertion) (q : Assertion) (q' : Assertion) (c : Pointer),
          (\forall (s : Imp.State) (h : Memory.Heap), p' s h -> p s h) -> T p c q
          -> (\forall (s : Imp.State) (h : Memory.Heap), q s h -> q' s h) -> T p' c q'
  | Existential
      : \forall {A : \Universe} (p : A -> Assertion) (c : Pointer) (q : Assertion),
          (\forall (v : A), T (p v) c q)
          -> T (\fun (s : Imp.State) (h : Memory.Heap) . \forsome (v : A), p v s h) c q
  | Frame
      : \forall (p : Assertion) (q : Assertion) (r : Assertion) (c : Pointer),
          T p c q -> Assertion.IndependentOf r c
          -> T (p ** r) c (q ** r).

(* The eliminator that [match ... by] takes, written out. Each triple a rule
 * takes is followed by the hypothesis about it.
 *)
(* Imp.Pointer.Separation.Derivable.induction *)
Definition induction
  : \forall (P : Assertion -> Pointer -> Assertion -> \Prop),
      (\forall (p : Assertion), P p Imp.Pointer.Skip p) ->
      (\forall (q : Assertion) (x : \Nat0) (a : Imp.Arithmetic),
        P (\fun (s : Imp.State) (h : Memory.Heap) .
            q (Assignment.McCarthy.store s (x \assignment Imp.Arithmetic.evaluate a s)) h)
          (Imp.Pointer.Assignment x a) q) ->
      (\forall (x : \Nat0) (e : Imp.Arithmetic) (a : \Integer) (v : \Integer),
        P (\fun (s : Imp.State) (h : Memory.Heap) .
            Imp.Arithmetic.evaluate e s = a
            \Conjunction (Imp.Arithmetic.Number a |-> [Imp.Arithmetic.Number v]%list_plus) s h)
          (Imp.Pointer.Lookup x e)
          (\fun (s : Imp.State) (h : Memory.Heap) .
            s x = v
            \Conjunction (Imp.Arithmetic.Number a |-> [Imp.Arithmetic.Number v]%list_plus) s h)) ->
      (\forall (e : Imp.Arithmetic) (e' : Imp.Arithmetic),
        P (\fun (s : Imp.State) (h : Memory.Heap) .
            \forsome (v : \Integer),
              (e |-> [Imp.Arithmetic.Number v]%list_plus) s h)
          (Imp.Pointer.Mutation e e')
          (e |-> [e']%list_plus)) ->
      (\forall (x : \Nat0) (es : \List.Plus[Imp.Arithmetic]) (vs : \List.Plus[\Integer]),
        P (\fun (s : Imp.State) (h : Memory.Heap) .
            Assertion.Empty s h
            \Conjunction (\fun (e : Imp.Arithmetic) . Imp.Arithmetic.evaluate e s) \map es = vs)
          (Imp.Pointer.Allocation x es)
          (Imp.Arithmetic.Location x |-> (Imp.Arithmetic.Number \map vs))) ->
      (\forall (e : Imp.Arithmetic),
        P (\fun (s : Imp.State) (h : Memory.Heap) .
            \forsome (v : \Integer),
              (e |-> [Imp.Arithmetic.Number v]%list_plus) s h)
          (Imp.Pointer.Deallocation e) Assertion.Empty) ->
      (\forall (p : Assertion) (q : Assertion) (r : Assertion) (c : Pointer) (d : Pointer),
        T p c q -> P p c q -> T q d r -> P q d r -> P p (Imp.Pointer.Sequence c d) r) ->
      (\forall (p : Assertion) (q : Assertion) (b : Imp.Boolean) (c : Pointer) (d : Pointer),
        T
          (\fun (s : Imp.State) (h : Memory.Heap) . p s h
            \Conjunction Imp.Boolean.evaluate b s = true)
            c q
        -> P
          (\fun (s : Imp.State) (h : Memory.Heap) . p s h
            \Conjunction Imp.Boolean.evaluate b s = true)
            c q
        -> T
          (\fun (s : Imp.State) (h : Memory.Heap) . p s h
            \Conjunction Imp.Boolean.evaluate b s = false)
            d q
        -> P
          (\fun (s : Imp.State) (h : Memory.Heap) . p s h
            \Conjunction Imp.Boolean.evaluate b s = false)
            d q
        -> P p (Imp.Pointer.Conditional b c d) q) ->
      (\forall (p : Assertion) (b : Imp.Boolean) (c : Pointer),
        T
          (\fun (s : Imp.State) (h : Memory.Heap) . p s h
            \Conjunction Imp.Boolean.evaluate b s = true)
            c p
        -> P
          (\fun (s : Imp.State) (h : Memory.Heap) . p s h
            \Conjunction Imp.Boolean.evaluate b s = true)
            c p
        -> P p (Imp.Pointer.While b c)
            (\fun (s : Imp.State) (h : Memory.Heap) . p s h
              \Conjunction Imp.Boolean.evaluate b s = false)) ->
      (\forall (p : Assertion) (p' : Assertion) (q : Assertion) (q' : Assertion) (c : Pointer),
        (\forall (s : Imp.State) (h : Memory.Heap), p' s h -> p s h) -> T p c q -> P p c q
        -> (\forall (s : Imp.State) (h : Memory.Heap), q s h -> q' s h) -> P p' c q') ->
      (\forall (A : \Universe) (p : A -> Assertion) (c : Pointer) (q : Assertion),
        (\forall (v : A), T (p v) c q) -> (\forall (v : A), P (p v) c q)
        -> P (\fun (s : Imp.State) (h : Memory.Heap) . \forsome (v : A), p v s h) c q) ->
      (\forall (p : Assertion) (q : Assertion) (r : Assertion) (c : Pointer),
        T p c q -> P p c q -> Assertion.IndependentOf r c
        -> P (p ** r) c (q ** r)) ->
      \forall (p : Assertion) (c : Pointer) (q : Assertion), T p c q -> P p c q
  := \fun (P : Assertion -> Pointer -> Assertion -> \Prop)
      (at_skip : \forall (p : Assertion), P p Imp.Pointer.Skip p)
      (at_assignment : \forall (q : Assertion) (x : \Nat0) (a : Imp.Arithmetic),
        P (\fun (s : Imp.State) (h : Memory.Heap) .
            q (Assignment.McCarthy.store s (x \assignment Imp.Arithmetic.evaluate a s)) h)
          (Imp.Pointer.Assignment x a) q)
      (at_lookup : \forall (x : \Nat0) (e : Imp.Arithmetic) (a : \Integer) (v : \Integer),
        P (\fun (s : Imp.State) (h : Memory.Heap) .
            Imp.Arithmetic.evaluate e s = a
            \Conjunction (Imp.Arithmetic.Number a |-> [Imp.Arithmetic.Number v]%list_plus) s h)
          (Imp.Pointer.Lookup x e)
          (\fun (s : Imp.State) (h : Memory.Heap) .
            s x = v
            \Conjunction (Imp.Arithmetic.Number a |-> [Imp.Arithmetic.Number v]%list_plus) s h))
      (at_mutation : \forall (e : Imp.Arithmetic) (e' : Imp.Arithmetic),
        P (\fun (s : Imp.State) (h : Memory.Heap) .
            \forsome (v : \Integer),
              (e |-> [Imp.Arithmetic.Number v]%list_plus) s h)
          (Imp.Pointer.Mutation e e')
          (e |-> [e']%list_plus))
      (at_allocation : \forall (x : \Nat0) (es : \List.Plus[Imp.Arithmetic])
        (vs : \List.Plus[\Integer]),
        P (\fun (s : Imp.State) (h : Memory.Heap) .
            Assertion.Empty s h
            \Conjunction (\fun (e : Imp.Arithmetic) . Imp.Arithmetic.evaluate e s) \map es = vs)
          (Imp.Pointer.Allocation x es)
          (Imp.Arithmetic.Location x |-> (Imp.Arithmetic.Number \map vs)))
      (at_deallocation : \forall (e : Imp.Arithmetic),
        P (\fun (s : Imp.State) (h : Memory.Heap) .
            \forsome (v : \Integer),
              (e |-> [Imp.Arithmetic.Number v]%list_plus) s h)
          (Imp.Pointer.Deallocation e) Assertion.Empty)
      (at_composition
        : \forall (p : Assertion) (q : Assertion) (r : Assertion) (c : Pointer) (d : Pointer),
            T p c q -> P p c q -> T q d r -> P q d r -> P p (Imp.Pointer.Sequence c d) r)
      (at_conditional
        : \forall (p : Assertion) (q : Assertion) (b : Imp.Boolean) (c : Pointer) (d : Pointer),
            T
              (\fun (s : Imp.State) (h : Memory.Heap) . p s h
                \Conjunction Imp.Boolean.evaluate b s = true)
              c q
            -> P
              (\fun (s : Imp.State) (h : Memory.Heap) . p s h
                \Conjunction Imp.Boolean.evaluate b s = true)
                c q
            -> T (\fun (s : Imp.State) (h : Memory.Heap) .
                  p s h \Conjunction Imp.Boolean.evaluate b s = false)
                d q
            -> P
              (\fun (s : Imp.State) (h : Memory.Heap) . p s h
                \Conjunction Imp.Boolean.evaluate b s = false)
                d q
            -> P p (Imp.Pointer.Conditional b c d) q)
      (at_iteration
        : \forall (p : Assertion) (b : Imp.Boolean) (c : Pointer),
            T
              (\fun (s : Imp.State) (h : Memory.Heap) . p s h
                \Conjunction Imp.Boolean.evaluate b s = true)
              c p
            -> P
              (\fun (s : Imp.State) (h : Memory.Heap) . p s h
                \Conjunction Imp.Boolean.evaluate b s = true)
                c p
            -> P p (Imp.Pointer.While b c)
                (\fun (s : Imp.State) (h : Memory.Heap) .
                  p s h \Conjunction Imp.Boolean.evaluate b s = false))
      (at_consequence
        : \forall (p : Assertion) (p' : Assertion) (q : Assertion) (q' : Assertion) (c : Pointer),
            (\forall (s : Imp.State) (h : Memory.Heap), p' s h -> p s h) -> T p c q -> P p c q
            -> (\forall (s : Imp.State) (h : Memory.Heap), q s h -> q' s h) -> P p' c q')
      (at_existential
        : \forall (A : \Universe) (p : A -> Assertion) (c : Pointer) (q : Assertion),
            (\forall (v : A), T (p v) c q) -> (\forall (v : A), P (p v) c q)
            -> P (\fun (s : Imp.State) (h : Memory.Heap) . \forsome (v : A), p v s h) c q)
      (at_frame
        : \forall (p : Assertion) (q : Assertion) (r : Assertion) (c : Pointer),
            T p c q -> P p c q -> Assertion.IndependentOf r c
            -> P (p ** r) c (q ** r)) .
      fix go (p : Assertion) (c : Pointer) (q : Assertion) (k : T p c q) {struct k}
        : P p c q :=
        match k in T p' c' q' return P p' c' q' with
        | Skip p                        => at_skip p
        | Assignment q x a              => at_assignment q x a
        | Lookup x e a v                => at_lookup x e a v
        | Mutation e e'                 => at_mutation e e'
        | Allocation x es vs            => at_allocation x es vs
        | Deallocation e                => at_deallocation e
        | Composition p q r c d l m     => at_composition p q r c d l (go p c q l) m (go q d r m)
        | Conditional p q b c d l m     =>
            at_conditional p q b c d l (go _ c q l) m (go _ d q m)
        | Iteration p b c l             => at_iteration p b c l (go _ c p l)
        | Consequence p p' q q' c f l g => at_consequence p p' q q' c f l (go p c q l) g
        | @Existential A p c q l        =>
            at_existential A p c q l (\fun (v : A) . go (p v) c q (l v))
        | Frame p q r c l i             => at_frame p q r c l (go p c q l) i
        end.

End Derivable. (* Imp.Pointer.Separation.Derivable *)

#[export]
Abbreviation Derivable := Derivable.T.

Module Law. (* Imp.Pointer.Separation.Law *)

(* The frame rule: a valid triple stays valid with [r] joined to both sides by
 * the separating conjunction, when [r] reads no location that [c] writes.
 *)
(* Imp.Pointer.Separation.Law.frame *)
Theorem frame
  : \forall (p : Assertion) (q : Assertion) (r : Assertion) (c : Pointer),
      Valid p c q -> Assertion.IndependentOf r c
      -> Valid (p ** r) c (q ** r).
Proof.
  intros p q r c v i s h g.
  apply \delta-reduction Assertion.Conjunction.Separating to &g.
  apply \beta-reduction to &g.
  match &g with | h1 g1 end.
  match &g1 with | h0 g2 end.
  match &g2 with | d g3 end.
  match &g3 with | e g4 end.
  match &g4 with | a b end.
  let proof w := &v &s &h1 &a.
  match &w with | safe post end.
  divide et impera.
  - intro f.
    match (Law1.locality &c &s &h Imp.Pointer.Outcome.Fault &f &h1 &h0 &d &e) with | f1 | n end.
    + ex (&safe &f1) quodlibet.
    + ex &n quodlibet.
  - intros t k f.
    match (Law1.locality &c &s &h (Imp.Pointer.Outcome.Normal &t &k) &f &h1 &h0 &d &e) with
    | f1 | n end.
    + ex (&safe &f1) quodlibet.
    + match &n with | k1 n1 end.
      match &n1 with | f2 n2 end.
      match &n2 with | d1 e1 end.
      let proof qk := &post &t &k1 &f2.
      let proof rk := &i &s &t &h0 (Law1.unmodified &c &s &h1 _ &f2) &b.
      apply \delta-reduction Assertion.Conjunction.Separating to |- *.
      apply \beta-reduction to |- *.
      exists &k1.
      exists &h0.
      ipso (&d1 \conj (&e1 \conj (&qk \conj &rk))).
Qed.

(* A loop whose body keeps [p] does not fault from a state where [p] holds,
 * and stops, if it stops, where [p] holds and the test fails. A run of the
 * loop goes on as a run of its body followed by the loop, so the statement
 * proved by induction covers both forms.
 *)
(* Imp.Pointer.Separation.Law.loop *)
#[local]
Lemma loop
  : \forall (p : Assertion) (b : Imp.Boolean) (c : Pointer),
      Valid
        (\fun (s : Imp.State) (h : Memory.Heap) . p s h
          \Conjunction Imp.Boolean.evaluate b s = true)
          c p
      -> \forall (s : Imp.State) (h : Memory.Heap) (o : Outcome),
          Execution (Imp.Pointer.While b c) s h o -> p s h
          -> match o with
             | Imp.Pointer.Outcome.Normal t k => p t k \Conjunction Imp.Boolean.evaluate b t = false
             | Imp.Pointer.Outcome.Fault => \Falsum
             end.
Proof.
  intros p b c v s h o r g.
  let P : Pointer -> Imp.State -> Memory.Heap -> Outcome -> \Prop
    := \fun (x : Pointer) (s : Imp.State) (h : Memory.Heap) (o : Outcome) .
        match x with
        | Imp.Pointer.While b' c' =>
            b' = &b -> c' = &c -> &p s h
            -> match o with
               | Imp.Pointer.Outcome.Normal t k =>
                  &p t k \Conjunction Imp.Boolean.evaluate &b t = false
               | Imp.Pointer.Outcome.Fault => \Falsum
               end
        | Imp.Pointer.Sequence c1 d1 =>
            c1 = &c -> d1 = Imp.Pointer.While &b &c -> &p s h -> Imp.Boolean.evaluate &b s = true
            -> match o with
               | Imp.Pointer.Outcome.Normal t k =>
                  &p t k \Conjunction Imp.Boolean.evaluate &b t = false
               | Imp.Pointer.Outcome.Fault => \Falsum
               end
        | _ => \Verum
        end.
  lemma at_fault
    : \forall (x : Pointer) (s : Imp.State) (h : Memory.Heap) (a : \Integer),
        Imp.Pointer.address x s = Some a -> Map.Avl.find a h = None
        -> &P x s h Imp.Pointer.Outcome.Fault.
  {
    intros x s' h' a f n.
    match &x with
    | Skip | Assignment y a' | Lookup y e | Mutation e e' | Allocation y es | Deallocation e
    | Sequence c1 c2 | Conditional b' c1 c2 | While b' c1
    end;
      try [ipso \verum | quod est absurdum].
  }
  lemma at_sequence
    : \forall (c1 : Pointer) (d1 : Pointer) (s : Imp.State) (h : Memory.Heap) (t : Imp.State)
        (k : Memory.Heap) (o : Outcome),
        Execution c1 s h (Imp.Pointer.Outcome.Normal t k)
        -> &P c1 s h (Imp.Pointer.Outcome.Normal t k)
        -> Execution d1 t k o -> &P d1 t k o
        -> &P (Imp.Pointer.Sequence c1 d1) s h o.
  {
    intros c1 d1 s' h' t k o' q1 IH1 q2 IH2 e1 e2 g' e.
    leibniz &e1 in &q1.
    leibniz &e2 in &IH2.
    let proof w := &v &s' &h' (&g' \conj &e).
    match &w with | safe post end.
    ipso (&IH2 (refl &b) (refl &c) (&post &t &k &q1)).
  }
  lemma at_interruption
    : \forall (c1 : Pointer) (d1 : Pointer) (s : Imp.State) (h : Memory.Heap),
        Execution c1 s h Imp.Pointer.Outcome.Fault -> &P c1 s h Imp.Pointer.Outcome.Fault
        -> &P (Imp.Pointer.Sequence c1 d1) s h Imp.Pointer.Outcome.Fault.
  {
    intros c1 d1 s' h' q IH e1 e2 g' e.
    leibniz &e1 in &q.
    let proof w := &v &s' &h' (&g' \conj &e).
    match &w with | safe post end.
    ex (&safe &q) quodlibet.
  }
  lemma at_exit
    : \forall (b' : Imp.Boolean) (c' : Pointer) (s : Imp.State) (h : Memory.Heap),
        Imp.Boolean.evaluate b' s = false
        -> &P (Imp.Pointer.While b' c') s h (Imp.Pointer.Outcome.Normal s h).
  {
    intros b' c' s' h' f e1 e2 g'.
    leibniz &e1 in &f.
    conj &g', &f.
  }
  lemma at_iteration
    : \forall (b' : Imp.Boolean) (c' : Pointer) (s : Imp.State) (h : Memory.Heap) (o : Outcome),
        Imp.Boolean.evaluate b' s = true
        -> Execution (Imp.Pointer.Sequence c' (Imp.Pointer.While b' c')) s h o
        -> &P (Imp.Pointer.Sequence c' (Imp.Pointer.While b' c')) s h o
        -> &P (Imp.Pointer.While b' c') s h o.
  {
    intros b' c' s' h' o' f q IH e1 e2 g'.
    leibniz &e1 in &f, &IH.
    leibniz &e2 in &IH.
    ipso (&IH (refl &c) (refl (Imp.Pointer.While &b &c)) &g' &f).
  }
  let proof facto
    := Imp.Pointer.Execution.induction &P
        (\fun (s : Imp.State) (h : Memory.Heap) . \verum)
        (\fun (x : \Nat0) (a : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap) . \verum)
        (\fun (x : \Nat0) (e : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap) (w : \Integer) _ .
          \verum)
        (\fun (e : Imp.Arithmetic) (e' : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap)
            (w : \Integer) _ .
          \verum)
        (\fun (x : \Nat0) (es : \List.Plus[Imp.Arithmetic]) (s : Imp.State) (h : Memory.Heap)
            (a : \Integer) _ .
          \verum)
        (\fun (e : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap) (w : \Integer) _ . \verum)
        &at_fault &at_sequence &at_interruption
        (\fun (b' : Imp.Boolean) (c1 : Pointer) (c2 : Pointer) (s : Imp.State) (h : Memory.Heap)
            (o : Outcome) _ _ _ .
          \verum)
        (\fun (b' : Imp.Boolean) (c1 : Pointer) (c2 : Pointer) (s : Imp.State) (h : Memory.Heap)
            (o : Outcome) _ _ _ .
          \verum)
        &at_exit &at_iteration
        (Imp.Pointer.While &b &c) &s &h &o &r.
  ipso (facto (refl &b) (refl &c) &g).
Qed.

(* Every triple the rules give is valid. *)
(* Imp.Pointer.Separation.Law.soundness *)
Theorem soundness
  : \forall (p : Assertion) (c : Pointer) (q : Assertion), Derivable p c q -> Valid p c q.
Proof.
  intros p c q d.
  lemma at_skip : \forall (p : Assertion), Valid p Imp.Pointer.Skip p.
  {
    intros p' s h g.
    divide et impera.
    - intro f.
      let proof i
        : Imp.Pointer.Outcome.Fault = Imp.Pointer.Outcome.Normal &s &h
        := Law1.execution_inversion Imp.Pointer.Skip &s &h _ &f.
      ex &i quodlibet.
    - intros t k f.
      let proof i
        : Imp.Pointer.Outcome.Normal &t &k = Imp.Pointer.Outcome.Normal &s &h
        := Law1.execution_inversion Imp.Pointer.Skip &s &h _ &f.
      exue &i |- et ek.
      leibniz
        -> &et,
        -> &ek
        in |- *.
      ipso &g.
  }
  lemma at_assignment
    : \forall (q : Assertion) (x : \Nat0) (a : Imp.Arithmetic),
        Valid
          (\fun (s : Imp.State) (h : Memory.Heap) .
            q (Assignment.McCarthy.store s (x \assignment Imp.Arithmetic.evaluate a s)) h)
          (Imp.Pointer.Assignment x a) q.
  {
    intros q' x a s h g.
    divide et impera.
    - intro f.
      let proof i
        : Imp.Pointer.Outcome.Fault
          = Imp.Pointer.Outcome.Normal
              (Assignment.McCarthy.store &s (&x \assignment Imp.Arithmetic.evaluate &a &s)) &h
        := Law1.execution_inversion (Imp.Pointer.Assignment &x &a) &s &h _ &f.
      ex &i quodlibet.
    - intros t k f.
      let proof i
        : Imp.Pointer.Outcome.Normal &t &k
          = Imp.Pointer.Outcome.Normal
              (Assignment.McCarthy.store &s (&x \assignment Imp.Arithmetic.evaluate &a &s)) &h
        := Law1.execution_inversion (Imp.Pointer.Assignment &x &a) &s &h _ &f.
      exue &i |- et ek.
      leibniz
        -> &et,
        -> &ek
        in |- *.
      ipso &g.
  }
  lemma at_lookup
    : \forall (x : \Nat0) (e : Imp.Arithmetic) (a : \Integer) (v : \Integer),
        Valid
          (\fun (s : Imp.State) (h : Memory.Heap) .
            Imp.Arithmetic.evaluate e s = a
            \Conjunction (Imp.Arithmetic.Number a |-> [Imp.Arithmetic.Number v]%list_plus) s h)
          (Imp.Pointer.Lookup x e)
          (\fun (s : Imp.State) (h : Memory.Heap) .
            s x = v
            \Conjunction (Imp.Arithmetic.Number a |-> [Imp.Arithmetic.Number v]%list_plus) s h).
  {
    intros x e a v s h g.
    match &g with | ea pt end.
    let proof m := Law1.points_to_retrieval &h &a &v &pt.
    leibniz (symm &ea) in &m.
    divide et impera.
    - intro f.
      let proof i := Law1.execution_inversion (Imp.Pointer.Lookup &x &e) &s &h _ &f.
      match &i with | i1 | i2 end.
      + match &i1 with | w i3 end.
        match &i3 with | m' e1 end.
        ex &e1 quodlibet.
      + match &i2 with | n e1 end.
        leibniz &m in &n.
        ex &n quodlibet.
    - intros t k f.
      let proof i := Law1.execution_inversion (Imp.Pointer.Lookup &x &e) &s &h _ &f.
      match &i with | i1 | i2 end.
      + match &i1 with | w i3 end.
        match &i3 with | m' e1 end.
        exue &e1 |- et ek.
        leibniz &m in &m'.
        let proof vw := Option.Law.some.injectivity &m'.
        leibniz (symm &vw) in &et.
        leibniz
          -> &et,
          -> &ek
          in |- *.
        ipso ((Assignment.McCarthy.Law.inverse &s &x &v) \conj &pt).
      + match &i2 with | n e1 end.
        ex &e1 quodlibet.
  }
  lemma at_mutation
    : \forall (e : Imp.Arithmetic) (e' : Imp.Arithmetic),
        Valid
          (\fun (s : Imp.State) (h : Memory.Heap) .
            \forsome (v : \Integer),
              (e |-> [Imp.Arithmetic.Number v]%list_plus) s h)
          (Imp.Pointer.Mutation e e')
          (e |-> [e']%list_plus).
  {
    intros e e' s h g.
    match &g with | v pt end.
    let proof m := Law1.points_to_retrieval &h (Imp.Arithmetic.evaluate &e &s) &v &pt.
    divide et impera.
    - intro f.
      let proof i := Law1.execution_inversion (Imp.Pointer.Mutation &e &e') &s &h _ &f.
      match &i with | i1 | i2 end.
      + match &i1 with | w i3 end.
        match &i3 with | m' e1 end.
        ex &e1 quodlibet.
      + match &i2 with | n e1 end.
        leibniz &m in &n.
        ex &n quodlibet.
    - intros t k f.
      let proof i := Law1.execution_inversion (Imp.Pointer.Mutation &e &e') &s &h _ &f.
      match &i with | i1 | i2 end.
      + match &i1 with | w i3 end.
        match &i3 with | m' e1 end.
        exue &e1 |- et ek.
        leibniz
          -> &et,
          -> &ek
          in |- *.
        ipso (Law1.insertion_overwriting &h Memory.Heap.empty (Imp.Arithmetic.evaluate &e &s) &v
                (Imp.Arithmetic.evaluate &e' &s) &pt).
      + match &i2 with | n e1 end.
        ex &e1 quodlibet.
  }
  lemma at_allocation
    : \forall (x : \Nat0) (es : \List.Plus[Imp.Arithmetic]) (vs : \List.Plus[\Integer]),
        Valid
          (\fun (s : Imp.State) (h : Memory.Heap) .
            Assertion.Empty s h
            \Conjunction (\fun (e : Imp.Arithmetic) . Imp.Arithmetic.evaluate e s) \map es = vs)
          (Imp.Pointer.Allocation x es)
          (Imp.Arithmetic.Location x |-> (Imp.Arithmetic.Number \map vs)).
  {
    intros x es vs s h g.
    match &g with | em ev end.
    divide et impera.
    - intro f.
      let proof i := Law1.execution_inversion (Imp.Pointer.Allocation &x &es) &s &h _ &f.
      match &i with | a i1 end.
      match &i1 with | j e1 end.
      ex &e1 quodlibet.
    - intros t k f.
      let proof i := Law1.execution_inversion (Imp.Pointer.Allocation &x &es) &s &h _ &f.
      match &i with | a i1 end.
      match &i1 with | j e1 end.
      exue &e1 |- et ek.
      leibniz &ev in &ek.
      leibniz
        -> &et,
        -> &ek
        in |- *.
      ipso (Law2.points_to_allocation &h &s &x &a &vs &em).
  }
  lemma at_deallocation
    : \forall (e : Imp.Arithmetic),
        Valid
          (\fun (s : Imp.State) (h : Memory.Heap) .
            \forsome (v : \Integer),
              (e |-> [Imp.Arithmetic.Number v]%list_plus) s h)
          (Imp.Pointer.Deallocation e) Assertion.Empty.
  {
    intros e s h g.
    match &g with | v pt end.
    let proof m := Law1.points_to_retrieval &h (Imp.Arithmetic.evaluate &e &s) &v &pt.
    divide et impera.
    - intro f.
      let proof i := Law1.execution_inversion (Imp.Pointer.Deallocation &e) &s &h _ &f.
      match &i with | i1 | i2 end.
      + match &i1 with | w i3 end.
        match &i3 with | m' e1 end.
        ex &e1 quodlibet.
      + match &i2 with | n e1 end.
        leibniz &m in &n.
        ex &n quodlibet.
    - intros t k f.
      let proof i := Law1.execution_inversion (Imp.Pointer.Deallocation &e) &s &h _ &f.
      match &i with | i1 | i2 end.
      + match &i1 with | w i3 end.
        match &i3 with | m' e1 end.
        exue &e1 |- et ek.
        leibniz
          -> &et,
          -> &ek
          in |- *.
        ipso (Law1.removal_emptiness &h (Imp.Arithmetic.evaluate &e &s) &v &pt).
      + match &i2 with | n e1 end.
        ex &e1 quodlibet.
  }
  lemma at_composition
    : \forall (p : Assertion) (q : Assertion) (r : Assertion) (c : Pointer) (d : Pointer),
        Derivable p c q -> Valid p c q -> Derivable q d r -> Valid q d r
        -> Valid p (Imp.Pointer.Sequence c d) r.
  {
    intros p' q' r' c' d' k vc l vd s h g.
    let proof wc := &vc &s &h &g.
    match &wc with | safec postc end.
    divide et impera.
    - intro f.
      let proof i := Law1.execution_inversion (Imp.Pointer.Sequence &c' &d') &s &h _ &f.
      match &i with | i1 | i2 end.
      + match &i1 with | t i3 end.
        match &i3 with | k' i4 end.
        match &i4 with | f1 f2 end.
        let proof wd := &vd &t &k' (&postc &t &k' &f1).
        match &wd with | safed postd end.
        ex (&safed &f2) quodlibet.
      + match &i2 with | f1 e1 end.
        ex (&safec &f1) quodlibet.
    - intros t k' f.
      let proof i := Law1.execution_inversion (Imp.Pointer.Sequence &c' &d') &s &h _ &f.
      match &i with | i1 | i2 end.
      + match &i1 with | u i3 end.
        match &i3 with | m i4 end.
        match &i4 with | f1 f2 end.
        let proof wd := &vd &u &m (&postc &u &m &f1).
        match &wd with | safed postd end.
        ipso (&postd &t &k' &f2).
      + match &i2 with | f1 e1 end.
        ex &e1 quodlibet.
  }
  lemma at_conditional
    : \forall (p : Assertion) (q : Assertion) (b : Imp.Boolean) (c : Pointer) (d : Pointer),
        Derivable
          (\fun (s : Imp.State) (h : Memory.Heap) . p s h
            \Conjunction Imp.Boolean.evaluate b s = true)
            c q
        -> Valid
            (\fun (s : Imp.State) (h : Memory.Heap) . p s h
              \Conjunction Imp.Boolean.evaluate b s = true)
            c q
        -> Derivable
            (\fun (s : Imp.State) (h : Memory.Heap) . p s h
              \Conjunction Imp.Boolean.evaluate b s = false)
            d q
        -> Valid
            (\fun (s : Imp.State) (h : Memory.Heap) . p s h
              \Conjunction Imp.Boolean.evaluate b s = false)
            d q
        -> Valid p (Imp.Pointer.Conditional b c d) q.
  {
    intros p' q' b c' d' k vc l vd s h g.
    divide et impera.
    - intro f.
      let proof i := Law1.execution_inversion (Imp.Pointer.Conditional &b &c' &d') &s &h _ &f.
      match &i with | i1 | i2 end.
      + match &i1 with | e f1 end.
        let proof w := &vc &s &h (&g \conj &e).
        match &w with | safe post end.
        ex (&safe &f1) quodlibet.
      + match &i2 with | e f1 end.
        let proof w := &vd &s &h (&g \conj &e).
        match &w with | safe post end.
        ex (&safe &f1) quodlibet.
    - intros t k' f.
      let proof i := Law1.execution_inversion (Imp.Pointer.Conditional &b &c' &d') &s &h _ &f.
      match &i with | i1 | i2 end.
      + match &i1 with | e f1 end.
        let proof w := &vc &s &h (&g \conj &e).
        match &w with | safe post end.
        ipso (&post &t &k' &f1).
      + match &i2 with | e f1 end.
        let proof w := &vd &s &h (&g \conj &e).
        match &w with | safe post end.
        ipso (&post &t &k' &f1).
  }
  lemma at_iteration
    : \forall (p : Assertion) (b : Imp.Boolean) (c : Pointer),
        Derivable
          (\fun (s : Imp.State) (h : Memory.Heap) . p s h
            \Conjunction Imp.Boolean.evaluate b s = true)
            c p
        -> Valid
            (\fun (s : Imp.State) (h : Memory.Heap) . p s h
              \Conjunction Imp.Boolean.evaluate b s = true)
            c p
        -> Valid p (Imp.Pointer.While b c)
            (\fun (s : Imp.State) (h : Memory.Heap) . p s h
              \Conjunction Imp.Boolean.evaluate b s = false).
  {
    intros p' b c' k v s h g.
    divide et impera.
    - intro f.
      let proof z
        : \Falsum
        := loop &p' &b &c' &v &s &h _ &f &g.
      ex &z quodlibet.
    - intros t k' f.
      ipso (loop &p' &b &c' &v &s &h _ &f &g).
  }
  lemma at_consequence
    : \forall (p : Assertion) (p' : Assertion) (q : Assertion) (q' : Assertion) (c : Pointer),
        (\forall (s : Imp.State) (h : Memory.Heap), p' s h -> p s h) -> Derivable p c q
        -> Valid p c q -> (\forall (s : Imp.State) (h : Memory.Heap), q s h -> q' s h)
        -> Valid p' c q'.
  {
    intros p1 p2 q1 q2 c' f k v l s h g.
    let proof w := &v &s &h (&f &s &h &g).
    match &w with | safe post end.
    divide et impera.
    - ipso &safe.
    - intros t k' e.
      ipso (&l &t &k' (&post &t &k' &e)).
  }
  lemma at_existential
    : \forall (A : \Universe) (p : A -> Assertion) (c : Pointer) (q : Assertion),
        (\forall (v : A), Derivable (p v) c q) -> (\forall (v : A), Valid (p v) c q)
        -> Valid (\fun (s : Imp.State) (h : Memory.Heap) . \forsome (v : A), p v s h) c q.
  {
    intros A p' c' q' k v s h g.
    match &g with | w g' end.
    ipso (&v &w &s &h &g').
  }
  lemma at_frame
    : \forall (p : Assertion) (q : Assertion) (r : Assertion) (c : Pointer),
        Derivable p c q -> Valid p c q -> Assertion.IndependentOf r c
        -> Valid (p ** r) c (q ** r).
  {
    intros p' q' r' c' k v i.
    ipso (frame &p' &q' &r' &c' &v &i).
  }
  let proof facto
    := Derivable.induction (\fun (p : Assertion) (c : Pointer) (q : Assertion) . Valid p c q)
        &at_skip &at_assignment &at_lookup &at_mutation &at_allocation &at_deallocation
        &at_composition &at_conditional &at_iteration &at_consequence &at_existential &at_frame
        &p &c &q &d.
  ipso facto.
Qed.

End Law. (* Imp.Pointer.Separation.Law *)

End Separation. (* Imp.Pointer.Separation *)

(* The notations stand after every definition that uses their words: [alloc]
 * and [free] become keywords. A location is a global name, [#X] where it is
 * read and where it is written: [ \pointer<{ #X := [#X + 1] }> ] is
 * [Lookup X (Addition (Location X) (Number 1))].
 *)

#[global]
Notation "\pointer<{ c }>" := c (c custom imp_pointer at level 99)
  : principia_type_scope.

#[global]
Notation "e" := (List.Plus.Singleton e)
  (in custom imp_pointer_cells at level 1, e custom imp_expression at level 99).

#[global]
Notation "e , es" := (List.Plus.Cons e es)
  (in custom imp_pointer_cells at level 1, e custom imp_expression at level 99,
  es custom imp_pointer_cells at level 1).

#[global]
Notation "'skip'" := Imp.Pointer.Skip (in custom imp_pointer at level 0).

#[global]
Notation "# x := a" := (Imp.Pointer.Assignment x a)
  (in custom imp_pointer at level 10, x global, a custom imp_expression at level 99,
  no associativity, format "# x  :=  a").

(* At the level of the assignment, whose beginning [# x :=] it shares, so that
 * one rule reads both.
 *)
#[warnings="-closed-notation-not-level-0"]
#[global]
Notation "# x := [ e ]" := (Imp.Pointer.Lookup x e)
  (in custom imp_pointer at level 10, x global, e custom imp_expression at level 99,
  no associativity, format "# x  :=  [ e ]").

#[global]
Notation "[ e ] := e'" := (Imp.Pointer.Mutation e e')
  (in custom imp_pointer at level 10, e custom imp_expression at level 99,
  e' custom imp_expression at level 99, no associativity, format "[ e ]  :=  e'").

(* At the level of the assignment, for the same reason as the lookup. *)
#[warnings="-closed-notation-not-level-0"]
#[global]
Notation "# x := 'alloc' ( es )" := (Imp.Pointer.Allocation x es)
  (in custom imp_pointer at level 10, x global, es custom imp_pointer_cells at level 1,
  no associativity, format "# x  :=  'alloc'  ( es )").

#[global]
Notation "'free' e" := (Imp.Pointer.Deallocation e)
  (in custom imp_pointer at level 10, e custom imp_expression at level 99).

#[global]
Notation "c ; d" := (Imp.Pointer.Sequence c d)
  (in custom imp_pointer at level 90, right associativity).

#[global]
Notation "'if' g 'then' c 'else' d 'end'" := (Imp.Pointer.Conditional g c d)
  (in custom imp_pointer at level 0, g custom imp_expression at level 99,
  c custom imp_pointer at level 99, d custom imp_pointer at level 99).

#[global]
Notation "'while' g 'do' c 'end'" := (Imp.Pointer.While g c)
  (in custom imp_pointer at level 0, g custom imp_expression at level 99,
  c custom imp_pointer at level 99).

End Pointer. (* Imp.Pointer *)

#[export]
Abbreviation Pointer := Pointer.T.

End Imp. (* Imp *)

Export (notations) Imp.Pointer.
Export (notations) Imp.Pointer.Assertion.
Export (notations) Imp.Pointer.Separation.
