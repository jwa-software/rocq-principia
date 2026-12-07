(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Language.Imp.
From Principia Require Import Language.Memory.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Collection.Map.
From Principia Require Import Types.Former.Assignment.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Number.Integer.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Typeclass.Ordered.

Local Unset Elimination Schemes.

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
Inductive T : Type :=
  | Skip         : T
  | Assignment   : Nat0 -> Imp.Arithmetic -> T
  | Lookup       : Nat0 -> Imp.Arithmetic -> T
  | Mutation     : Imp.Arithmetic -> Imp.Arithmetic -> T
  | Allocation   : Nat0 -> List+ Imp.Arithmetic -> T
  | Deallocation : Imp.Arithmetic -> T
  | Sequence     : T -> T -> T
  | Conditional  : Imp.Boolean -> T -> T -> T
  | While        : Imp.Boolean -> T -> T.

Abbreviation Pointer := T.

(* The eliminator that [match ... per] takes, written out. *)
(* Imp.Pointer.induction *)
Definition induction
  : forall (P : Pointer -> Prop),
      P Imp.Pointer.Skip ->
      (forall (x : Nat0) (a : Imp.Arithmetic), P (Imp.Pointer.Assignment x a)) ->
      (forall (x : Nat0) (e : Imp.Arithmetic), P (Imp.Pointer.Lookup x e)) ->
      (forall (e : Imp.Arithmetic) (e' : Imp.Arithmetic), P (Imp.Pointer.Mutation e e')) ->
      (forall (x : Nat0) (es : List+ Imp.Arithmetic), P (Imp.Pointer.Allocation x es)) ->
      (forall (e : Imp.Arithmetic), P (Imp.Pointer.Deallocation e)) ->
      (forall (c : Pointer), P c -> forall (d : Pointer), P d -> P (Imp.Pointer.Sequence c d)) ->
      (forall (b : Imp.Boolean) (c : Pointer), P c -> forall (d : Pointer), P d ->
        P (Imp.Pointer.Conditional b c d)) ->
      (forall (b : Imp.Boolean) (c : Pointer), P c -> P (Imp.Pointer.While b c)) ->
      (forall (c : Pointer), P c)
  := fun (P : Pointer -> Prop)
      (skip : P Imp.Pointer.Skip)
      (assignment : forall (x : Nat0) (a : Imp.Arithmetic), P (Imp.Pointer.Assignment x a))
      (lookup : forall (x : Nat0) (e : Imp.Arithmetic), P (Imp.Pointer.Lookup x e))
      (mutation
        : forall (e : Imp.Arithmetic) (e' : Imp.Arithmetic), P (Imp.Pointer.Mutation e e'))
      (allocation
        : forall (x : Nat0) (es : List+ Imp.Arithmetic), P (Imp.Pointer.Allocation x es))
      (deallocation : forall (e : Imp.Arithmetic), P (Imp.Pointer.Deallocation e))
      (sequence
        : forall (c : Pointer), P c -> forall (d : Pointer), P d -> P (Imp.Pointer.Sequence c d))
      (conditional : forall (b : Imp.Boolean) (c : Pointer), P c -> forall (d : Pointer), P d ->
        P (Imp.Pointer.Conditional b c d))
      (while : forall (b : Imp.Boolean) (c : Pointer), P c -> P (Imp.Pointer.While b c)) .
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
(* [Pointer -> Imp.State -> Option Integer] *)
Definition address := fun (c : Pointer) (s : Imp.State) .
  match c with
  | Imp.Pointer.Lookup _ e     => Some (Imp.Arithmetic.evaluate e s)
  | Imp.Pointer.Mutation e _   => Some (Imp.Arithmetic.evaluate e s)
  | Imp.Pointer.Deallocation e => Some (Imp.Arithmetic.evaluate e s)
  | _                          => None
  end.

(* [c] holds an assignment, a lookup or an allocation to the location [x]. *)
(* Imp.Pointer.Modifies *)
(* [Pointer -> Nat0 -> Prop] *)
Fixpoint Modifies (c : Pointer) (x : Nat0) : Prop :=
  match c with
  | Imp.Pointer.Skip                => Falsum
  | Imp.Pointer.Assignment y _      => x = y
  | Imp.Pointer.Lookup y _          => x = y
  | Imp.Pointer.Mutation _ _        => Falsum
  | Imp.Pointer.Allocation y _      => x = y
  | Imp.Pointer.Deallocation _      => Falsum
  | Imp.Pointer.Sequence c d        => Modifies c x \/ Modifies d x
  | Imp.Pointer.Conditional _ c d   => Modifies c x \/ Modifies d x
  | Imp.Pointer.While _ c           => Modifies c x
  end.

(* How a run ends: in a state and a heap, or in a fault, when a command uses
 * an address that the heap does not hold.
 *)
Module Outcome. (* Imp.Pointer.Outcome *)

(* Imp.Pointer.Outcome.T *)
Inductive T : Type :=
  | Normal : Imp.State -> Memory.Heap -> T
  | Fault  : T.

End Outcome. (* Imp.Pointer.Outcome *)

Abbreviation Outcome := Outcome.T.

(* A run of a command to its end, the big-step semantics: [Execution c s h o]
 * when [c], started in the state [s] and the heap [h], ends in [o]. An
 * allocation takes any address whose block the heap does not hold, so it has
 * one run for each such address.
 *)
Module Execution. (* Imp.Pointer.Execution *)

(* Imp.Pointer.Execution.T *)
Inductive T : Pointer -> Imp.State -> Memory.Heap -> Outcome -> Prop :=
  | skip
      : forall (s : Imp.State) (h : Memory.Heap),
          T Imp.Pointer.Skip s h (Imp.Pointer.Outcome.Normal s h)
  | assignment
      : forall (x : Nat0) (a : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap),
          T (Imp.Pointer.Assignment x a) s h
            (Imp.Pointer.Outcome.Normal
              (Assignment.McCarthy.store s [x := Imp.Arithmetic.evaluate a s]%assignment) h)
  | lookup
      : forall (x : Nat0) (e : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap) (v : Integer),
          Map.Sorted.find (Imp.Arithmetic.evaluate e s) h = Some v
          -> T (Imp.Pointer.Lookup x e) s h
               (Imp.Pointer.Outcome.Normal (Assignment.McCarthy.store s [x := v]%assignment) h)
  | mutation
      : forall (e : Imp.Arithmetic) (e' : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap)
          (v : Integer),
          Map.Sorted.find (Imp.Arithmetic.evaluate e s) h = Some v
          -> T (Imp.Pointer.Mutation e e') s h
               (Imp.Pointer.Outcome.Normal s
                 (Map.Sorted.insert
                   (Imp.Arithmetic.evaluate e s) (Imp.Arithmetic.evaluate e' s) h))
  | allocation
      : forall (x : Nat0) (es : List+ Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap)
          (a : Integer),
          Memory.Heap.Disjoint h
            (Memory.Heap.block a
              (List.Plus.map (fun (e : Imp.Arithmetic) . Imp.Arithmetic.evaluate e s) es))
          -> T (Imp.Pointer.Allocation x es) s h
               (Imp.Pointer.Outcome.Normal
                 (Assignment.McCarthy.store s [x := a]%assignment)
                 (Memory.Heap.union h
                   (Memory.Heap.block a
                     (List.Plus.map (fun (e : Imp.Arithmetic) . Imp.Arithmetic.evaluate e s) es))))
  | deallocation
      : forall (e : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap) (v : Integer),
          Map.Sorted.find (Imp.Arithmetic.evaluate e s) h = Some v
          -> T (Imp.Pointer.Deallocation e) s h
               (Imp.Pointer.Outcome.Normal s
                 (Map.Sorted.remove (Imp.Arithmetic.evaluate e s) h))
  | fault
      : forall (c : Pointer) (s : Imp.State) (h : Memory.Heap) (a : Integer),
          Imp.Pointer.address c s = Some a -> Map.Sorted.find a h = None
          -> T c s h Imp.Pointer.Outcome.Fault
  | sequence
      : forall (c : Pointer) (d : Pointer) (s : Imp.State) (h : Memory.Heap) (t : Imp.State)
          (k : Memory.Heap) (o : Outcome),
          T c s h (Imp.Pointer.Outcome.Normal t k) -> T d t k o
          -> T (Imp.Pointer.Sequence c d) s h o
  | interruption
      : forall (c : Pointer) (d : Pointer) (s : Imp.State) (h : Memory.Heap),
          T c s h Imp.Pointer.Outcome.Fault
          -> T (Imp.Pointer.Sequence c d) s h Imp.Pointer.Outcome.Fault
  | consequent
      : forall (b : Imp.Boolean) (c : Pointer) (d : Pointer) (s : Imp.State) (h : Memory.Heap)
          (o : Outcome),
          Imp.Boolean.evaluate b s = true -> T c s h o -> T (Imp.Pointer.Conditional b c d) s h o
  | alternative
      : forall (b : Imp.Boolean) (c : Pointer) (d : Pointer) (s : Imp.State) (h : Memory.Heap)
          (o : Outcome),
          Imp.Boolean.evaluate b s = false -> T d s h o -> T (Imp.Pointer.Conditional b c d) s h o
  | exit
      : forall (b : Imp.Boolean) (c : Pointer) (s : Imp.State) (h : Memory.Heap),
          Imp.Boolean.evaluate b s = false
          -> T (Imp.Pointer.While b c) s h (Imp.Pointer.Outcome.Normal s h)
  | iteration
      : forall (b : Imp.Boolean) (c : Pointer) (s : Imp.State) (h : Memory.Heap) (o : Outcome),
          Imp.Boolean.evaluate b s = true
          -> T (Imp.Pointer.Sequence c (Imp.Pointer.While b c)) s h o
          -> T (Imp.Pointer.While b c) s h o.

(* The eliminator that [match ... per] takes, written out. Each run of a part
 * is followed by the hypothesis about it.
 *)
(* Imp.Pointer.Execution.induction *)
Definition induction
  : forall (P : Pointer -> Imp.State -> Memory.Heap -> Outcome -> Prop),
      (forall (s : Imp.State) (h : Memory.Heap),
        P Imp.Pointer.Skip s h (Imp.Pointer.Outcome.Normal s h)) ->
      (forall (x : Nat0) (a : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap),
        P (Imp.Pointer.Assignment x a) s h
          (Imp.Pointer.Outcome.Normal
            (Assignment.McCarthy.store s [x := Imp.Arithmetic.evaluate a s]%assignment) h)) ->
      (forall (x : Nat0) (e : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap) (v : Integer),
        Map.Sorted.find (Imp.Arithmetic.evaluate e s) h = Some v
        -> P (Imp.Pointer.Lookup x e) s h
             (Imp.Pointer.Outcome.Normal (Assignment.McCarthy.store s [x := v]%assignment) h)) ->
      (forall (e : Imp.Arithmetic) (e' : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap)
          (v : Integer),
        Map.Sorted.find (Imp.Arithmetic.evaluate e s) h = Some v
        -> P (Imp.Pointer.Mutation e e') s h
             (Imp.Pointer.Outcome.Normal s
               (Map.Sorted.insert
                 (Imp.Arithmetic.evaluate e s) (Imp.Arithmetic.evaluate e' s) h))) ->
      (forall (x : Nat0) (es : List+ Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap)
          (a : Integer),
        Memory.Heap.Disjoint h
          (Memory.Heap.block a
            (List.Plus.map (fun (e : Imp.Arithmetic) . Imp.Arithmetic.evaluate e s) es))
        -> P (Imp.Pointer.Allocation x es) s h
             (Imp.Pointer.Outcome.Normal
               (Assignment.McCarthy.store s [x := a]%assignment)
               (Memory.Heap.union h
                 (Memory.Heap.block a
                   (List.Plus.map
                     (fun (e : Imp.Arithmetic) . Imp.Arithmetic.evaluate e s) es))))) ->
      (forall (e : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap) (v : Integer),
        Map.Sorted.find (Imp.Arithmetic.evaluate e s) h = Some v
        -> P (Imp.Pointer.Deallocation e) s h
             (Imp.Pointer.Outcome.Normal s
               (Map.Sorted.remove (Imp.Arithmetic.evaluate e s) h))) ->
      (forall (c : Pointer) (s : Imp.State) (h : Memory.Heap) (a : Integer),
        Imp.Pointer.address c s = Some a -> Map.Sorted.find a h = None
        -> P c s h Imp.Pointer.Outcome.Fault) ->
      (forall (c : Pointer) (d : Pointer) (s : Imp.State) (h : Memory.Heap) (t : Imp.State)
          (k : Memory.Heap) (o : Outcome),
        T c s h (Imp.Pointer.Outcome.Normal t k) -> P c s h (Imp.Pointer.Outcome.Normal t k)
        -> T d t k o -> P d t k o -> P (Imp.Pointer.Sequence c d) s h o) ->
      (forall (c : Pointer) (d : Pointer) (s : Imp.State) (h : Memory.Heap),
        T c s h Imp.Pointer.Outcome.Fault -> P c s h Imp.Pointer.Outcome.Fault
        -> P (Imp.Pointer.Sequence c d) s h Imp.Pointer.Outcome.Fault) ->
      (forall (b : Imp.Boolean) (c : Pointer) (d : Pointer) (s : Imp.State) (h : Memory.Heap)
          (o : Outcome),
        Imp.Boolean.evaluate b s = true -> T c s h o -> P c s h o
        -> P (Imp.Pointer.Conditional b c d) s h o) ->
      (forall (b : Imp.Boolean) (c : Pointer) (d : Pointer) (s : Imp.State) (h : Memory.Heap)
          (o : Outcome),
        Imp.Boolean.evaluate b s = false -> T d s h o -> P d s h o
        -> P (Imp.Pointer.Conditional b c d) s h o) ->
      (forall (b : Imp.Boolean) (c : Pointer) (s : Imp.State) (h : Memory.Heap),
        Imp.Boolean.evaluate b s = false
        -> P (Imp.Pointer.While b c) s h (Imp.Pointer.Outcome.Normal s h)) ->
      (forall (b : Imp.Boolean) (c : Pointer) (s : Imp.State) (h : Memory.Heap) (o : Outcome),
        Imp.Boolean.evaluate b s = true
        -> T (Imp.Pointer.Sequence c (Imp.Pointer.While b c)) s h o
        -> P (Imp.Pointer.Sequence c (Imp.Pointer.While b c)) s h o
        -> P (Imp.Pointer.While b c) s h o) ->
      forall (c : Pointer) (s : Imp.State) (h : Memory.Heap) (o : Outcome), T c s h o -> P c s h o
  := fun (P : Pointer -> Imp.State -> Memory.Heap -> Outcome -> Prop)
      (at_skip : forall (s : Imp.State) (h : Memory.Heap),
        P Imp.Pointer.Skip s h (Imp.Pointer.Outcome.Normal s h))
      (at_assignment : forall (x : Nat0) (a : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap),
        P (Imp.Pointer.Assignment x a) s h
          (Imp.Pointer.Outcome.Normal
            (Assignment.McCarthy.store s [x := Imp.Arithmetic.evaluate a s]%assignment) h))
      (at_lookup
        : forall (x : Nat0) (e : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap) (v : Integer),
            Map.Sorted.find (Imp.Arithmetic.evaluate e s) h = Some v
            -> P (Imp.Pointer.Lookup x e) s h
                 (Imp.Pointer.Outcome.Normal
                   (Assignment.McCarthy.store s [x := v]%assignment) h))
      (at_mutation
        : forall (e : Imp.Arithmetic) (e' : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap)
            (v : Integer),
            Map.Sorted.find (Imp.Arithmetic.evaluate e s) h = Some v
            -> P (Imp.Pointer.Mutation e e') s h
                 (Imp.Pointer.Outcome.Normal s
                   (Map.Sorted.insert
                     (Imp.Arithmetic.evaluate e s) (Imp.Arithmetic.evaluate e' s) h)))
      (at_allocation
        : forall (x : Nat0) (es : List+ Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap)
            (a : Integer),
            Memory.Heap.Disjoint h
              (Memory.Heap.block a
                (List.Plus.map (fun (e : Imp.Arithmetic) . Imp.Arithmetic.evaluate e s) es))
            -> P (Imp.Pointer.Allocation x es) s h
                 (Imp.Pointer.Outcome.Normal
                   (Assignment.McCarthy.store s [x := a]%assignment)
                   (Memory.Heap.union h
                     (Memory.Heap.block a
                       (List.Plus.map
                         (fun (e : Imp.Arithmetic) . Imp.Arithmetic.evaluate e s) es)))))
      (at_deallocation
        : forall (e : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap) (v : Integer),
            Map.Sorted.find (Imp.Arithmetic.evaluate e s) h = Some v
            -> P (Imp.Pointer.Deallocation e) s h
                 (Imp.Pointer.Outcome.Normal s
                   (Map.Sorted.remove (Imp.Arithmetic.evaluate e s) h)))
      (at_fault : forall (c : Pointer) (s : Imp.State) (h : Memory.Heap) (a : Integer),
        Imp.Pointer.address c s = Some a -> Map.Sorted.find a h = None
        -> P c s h Imp.Pointer.Outcome.Fault)
      (at_sequence
        : forall (c : Pointer) (d : Pointer) (s : Imp.State) (h : Memory.Heap) (t : Imp.State)
            (k : Memory.Heap) (o : Outcome),
            T c s h (Imp.Pointer.Outcome.Normal t k) -> P c s h (Imp.Pointer.Outcome.Normal t k)
            -> T d t k o -> P d t k o -> P (Imp.Pointer.Sequence c d) s h o)
      (at_interruption : forall (c : Pointer) (d : Pointer) (s : Imp.State) (h : Memory.Heap),
        T c s h Imp.Pointer.Outcome.Fault -> P c s h Imp.Pointer.Outcome.Fault
        -> P (Imp.Pointer.Sequence c d) s h Imp.Pointer.Outcome.Fault)
      (at_then
        : forall (b : Imp.Boolean) (c : Pointer) (d : Pointer) (s : Imp.State) (h : Memory.Heap)
            (o : Outcome),
            Imp.Boolean.evaluate b s = true -> T c s h o -> P c s h o
            -> P (Imp.Pointer.Conditional b c d) s h o)
      (at_else
        : forall (b : Imp.Boolean) (c : Pointer) (d : Pointer) (s : Imp.State) (h : Memory.Heap)
            (o : Outcome),
            Imp.Boolean.evaluate b s = false -> T d s h o -> P d s h o
            -> P (Imp.Pointer.Conditional b c d) s h o)
      (at_exit : forall (b : Imp.Boolean) (c : Pointer) (s : Imp.State) (h : Memory.Heap),
        Imp.Boolean.evaluate b s = false
        -> P (Imp.Pointer.While b c) s h (Imp.Pointer.Outcome.Normal s h))
      (at_iteration
        : forall (b : Imp.Boolean) (c : Pointer) (s : Imp.State) (h : Memory.Heap) (o : Outcome),
            Imp.Boolean.evaluate b s = true
            -> T (Imp.Pointer.Sequence c (Imp.Pointer.While b c)) s h o
            -> P (Imp.Pointer.Sequence c (Imp.Pointer.While b c)) s h o
            -> P (Imp.Pointer.While b c) s h o) .
      fix go (c : Pointer) (s : Imp.State) (h : Memory.Heap) (o : Outcome) (r : T c s h o)
        {struct r} : P c s h o :=
        match r in T c' s' h' o' return P c' s' h' o' with
        | skip s h                       => at_skip s h
        | assignment x a s h             => at_assignment x a s h
        | lookup x e s h v f             => at_lookup x e s h v f
        | mutation e e' s h v f          => at_mutation e e' s h v f
        | allocation x es s h a f        => at_allocation x es s h a f
        | deallocation e s h v f         => at_deallocation e s h v f
        | fault c s h a f g              => at_fault c s h a f g
        | sequence c d s h t k o p q     =>
            at_sequence c d s h t k o
              p (go c s h (Imp.Pointer.Outcome.Normal t k) p) q (go d t k o q)
        | interruption c d s h p         =>
            at_interruption c d s h p (go c s h Imp.Pointer.Outcome.Fault p)
        | consequent b c d s h o e p     => at_then b c d s h o e p (go c s h o p)
        | alternative b c d s h o e p    => at_else b c d s h o e p (go d s h o p)
        | exit b c s h e                 => at_exit b c s h e
        | iteration b c s h o e p        =>
            at_iteration b c s h o e p
              (go (Imp.Pointer.Sequence c (Imp.Pointer.While b c)) s h o p)
        end.

End Execution. (* Imp.Pointer.Execution *)

Abbreviation Execution := Execution.T.

End Pointer. (* Imp.Pointer *)

Abbreviation Pointer := Pointer.T.

End Imp. (* Imp *)
