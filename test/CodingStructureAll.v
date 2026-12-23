(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Coding.Structure.All.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Into.
From Principia Require Import Types.Typeclass.Ordered.

Example coding_structure_all_delivers_tuple
  : Tuple (Nat0 :: Bool :: [])%list
  := (Nat0.Zero, true)%list_heterogeneous.

Example coding_structure_all_delivers_tuple_is_the_heterogeneous_list
  : forall (types : List Type), Tuple types = List.Heterogeneous types
  := fun (types : List Type) . Identity.reflexivity (Tuple types).

Example coding_structure_all_delivers_tuple_get
  : forall (types : List Type) (i : Nat0) (x : Tuple types),
      Option (Tuple.Element i types)
  := @Tuple.get.

Example coding_structure_all_delivers_tuple_shared_law
  : forall (types1 : List Type) (types2 : List Type) (x : Tuple types1) (y : Tuple types2),
      Tuple.split (Tuple.concat x y) = (x \product y)
  := @Tuple.Law.splitting.inversion.concatenation.

Example coding_structure_all_delivers_tuple_projection
  : forall (A : Type) (types : List Type) (x : Tuple (A :: types)%list),
      List.Heterogeneous.Cons (types := (A :: types)%list) (Tuple.first x) (Tuple.rest x) = x
  := @Tuple.Law.projection.surjectivity.

Example coding_structure_all_delivers_array
  : Array (Nat0.Positive (Nat.Successor Nat.One)) Nat0
  := Array.make (Nat0.Positive (Nat.Successor Nat.One)) Nat0.Zero.

Example coding_structure_all_delivers_array_is_the_fixed_list
  : forall (n : Nat0) (A : Type), Array n A = List.Fixed n A
  := fun (n : Nat0) (A : Type) . Identity.reflexivity (Array n A).

Example coding_structure_all_delivers_array_making
  : forall (n : Nat0) (A : Type) (a : A),
      (Array.make n a) \into \List[A] = List.repeat (n \into \Nat0.Fast) a
  := @Array.Law.making.conversion.

Example coding_structure_all_delivers_array_setting_retrieval
  : forall (n : Nat0) (A : Type) (i : Nat0.Fast) (b : A) (x : Array n A),
      Array.get i (Array.set i b x) = Option.map (fun (_ : A) . b) (Array.get i x)
  := @Array.Law.setting.retrieval.

Example coding_structure_all_delivers_array_setting_independence
  : forall (n : Nat0) (A : Type) (i : Nat0.Fast) (j : Nat0.Fast) (b : A) (x : Array n A),
      ~ (i = j) -> Array.get j (Array.set i b x) = Array.get j x
  := @Array.Law.setting.independence.

Example coding_structure_all_delivers_array_setting_case_base_nil
  : forall (n : Nat0) (A : Type) (i : Nat0.Fast) (b : A) (e : Nat0.Proposition.Zero n),
      Array.set i b (List.Fixed.Nil e) = List.Fixed.Nil e
  := @Array.Law.setting.case.base.nil.

Example coding_structure_all_delivers_array_setting_case_base_zero
  : forall (n : Nat0) (A : Type) (b : A) (c : Nat0.Proposition.Positive n) (a : A)
      (x : Array (Nat0.decrement.saturating n) A),
      Array.set Nat0.Fast.Zero b (List.Fixed.Cons c a x) = List.Fixed.Cons c b x
  := @Array.Law.setting.case.base.zero.

Example coding_structure_all_delivers_array_setting_case_recurrence
  : forall (n : Nat0) (A : Type) (p : Nat.Fast) (b : A) (c : Nat0.Proposition.Positive n) (a : A)
      (x : Array (Nat0.decrement.saturating n) A),
      Array.set (Nat0.Fast.Positive p) b (List.Fixed.Cons c a x)
      = List.Fixed.Cons c a (Array.set (Nat0.Fast.sub.saturating (Nat0.Fast.Positive p) 1%nat0_fast) b x)
  := @Array.Law.setting.case.recurrence.

Example coding_structure_all_computes_array_set
  : (Array.set 1%nat0_fast 9%n0 ((1%n0, 2%n0, 3%n0)%list_fixed : Array 3 Nat0)) \into \List[Nat0]
    =(1%n0 :: 9%n0 :: 3%n0 :: [])%list
  := Identity.reflexivity _.

Example coding_structure_all_delivers_array_shared_law
  : forall (n : Nat0) (A : Type) (x : Array n A),
      (x \into \List[A]) \into Option \List.Fixed[n, A] = Some x
  := @Array.Law.conversion.list.retraction.

Example coding_structure_all_delivers_stack_is_the_list
  : forall (A : Type), Stack A = List A
  := fun (A : Type) . Identity.reflexivity (Stack A).

Example coding_structure_all_computes_stack
  : Stack.top (Stack.push 2%n0 (Stack.push 1%n0 Stack.empty)) = Some 2%n0
  := Identity.reflexivity _.

Example coding_structure_all_delivers_stack_popping_inversion_pushing
  : forall (A : Type) (a : A) (s : Stack A),
      Stack.pop (Stack.push a s) = s
  := @Stack.Law.popping.inversion.pushing.

Example coding_structure_all_computes_queue_pop
  : (Queue.pop (Queue.push 3%n0 (Queue.push 2%n0 (Queue.push 1%n0 Queue.empty)))) \into \List[Nat0]
    = (2%n0 :: 3%n0 :: [])%list
  := Identity.reflexivity _.

Example coding_structure_all_computes_queue_into_list
  : (Queue.push 3%n0 (Queue.push 2%n0 (Queue.push 1%n0 Queue.empty))) \into \List[Nat0]
    =(1%n0 :: 2%n0 :: 3%n0 :: [])%list
  := Identity.reflexivity _.

Example coding_structure_all_delivers_queue_popping_conversion
  : forall (A : Type) (q : Queue A),
      (Queue.pop q) \into \List[A]
      = List.pop (q \into \List[A])
  := @Queue.Law.popping.conversion.

Example coding_structure_all_delivers_queue_contains
  : forall (A : Type) (a : A) (q : Queue A),
      (Queue.Proposition.BelongsTo a q) = (List.Proposition.BelongsTo a (q \into \List[A]))
  := fun (A : Type) (a : A) (q : Queue A) .
      Identity.reflexivity (List.Proposition.BelongsTo a (q \into \List[A])).

Example coding_structure_all_delivers_queue_sized
  : forall (A : Type) (q : Queue A), Sized.cardinality q = List.length (q \into \List[A])
  := fun (A : Type) (q : Queue A) . Identity.reflexivity (List.length (q \into \List[A])).

Example coding_structure_all_delivers_queue_membership
  : forall (A : Type) (a : A) (q : Queue A), Queue.Proposition.BelongsTo a q = (Queue.Proposition.BelongsTo a q)
  := fun (A : Type) (a : A) (q : Queue A) . Identity.reflexivity (Queue.Proposition.BelongsTo a q).

Example coding_structure_all_computes_queue_iterable
  : List.collect
      (Iterable.seed (Queue.push 3%n0 (Queue.push 2%n0 (Queue.push 1%n0 Queue.empty))))
    = (1%n0 :: 2%n0 :: 3%n0 :: [])%list
  := Identity.reflexivity _.

Example coding_structure_all_delivers_queue_iteration_specification
  : forall (A : Type) (q : Queue A),
      List.collect (Iterable.seed q) = q \into \List[A]
  := @Queue.Law.iteration.specification.

Example coding_structure_all_delivers_queue_proposition_belongs_to
  : Queue.Proposition.BelongsTo 2%n0 (Queue.push 2%n0 (Queue.push 1%n0 Queue.empty)).
Proof.
  ipso (_ \disj ((refl 2%n0) \disj _)).
Qed.

Example coding_structure_all_computes_queue_de_into_list
  : (Queue.DE.push.rear 3%n0 (Queue.DE.push.front 1%n0 (Queue.DE.push.rear 2%n0 Queue.DE.empty)))
      \into \List[Nat0]
    =(1%n0 :: 2%n0 :: 3%n0 :: [])%list
  := Identity.reflexivity _.

Example coding_structure_all_computes_queue_de_pop_rear
  : (Queue.DE.pop.rear
        (Queue.DE.push.front 3%n0
          (Queue.DE.push.front 2%n0 (Queue.DE.push.front 1%n0 Queue.DE.empty)))) \into \List[Nat0]
    = (3%n0 :: 2%n0 :: [])%list
  := Identity.reflexivity _.

Example coding_structure_all_computes_queue_de_pop_front
  : (Queue.DE.pop.front
        (Queue.DE.push.rear 3%n0
          (Queue.DE.push.rear 2%n0 (Queue.DE.push.rear 1%n0 Queue.DE.empty)))) \into \List[Nat0]
    = (2%n0 :: 3%n0 :: [])%list
  := Identity.reflexivity _.

Example coding_structure_all_delivers_queue_de_pushing_front_conversion
  : forall (A : Type) (a : A) (d : Queue.DE A),
      (Queue.DE.push.front a d) \into \List[A] = (a :: (d \into \List[A]))%list
  := @Queue.DE.Law.pushing.front.conversion.

Example coding_structure_all_delivers_queue_de_retrieval_rear_conversion
  : forall (A : Type) (d : Queue.DE A),
      Queue.DE.top.rear d = List.last (d \into \List[A])
  := @Queue.DE.Law.retrieval.rear.conversion.

Example coding_structure_all_delivers_queue_de_contains
  : forall (A : Type) (a : A) (d : Queue.DE A),
      (Queue.DE.Proposition.BelongsTo a d) = (List.Proposition.BelongsTo a (d \into \List[A]))
  := fun (A : Type) (a : A) (d : Queue.DE A) .
      Identity.reflexivity (List.Proposition.BelongsTo a (d \into \List[A])).

Example coding_structure_all_delivers_queue_de_sized
  : forall (A : Type) (d : Queue.DE A),
      Sized.cardinality d = List.length (d \into \List[A])
  := fun (A : Type) (d : Queue.DE A) .
      Identity.reflexivity (List.length (d \into \List[A])).

Example coding_structure_all_delivers_queue_de_membership
  : forall (A : Type) (a : A) (d : Queue.DE A), Queue.DE.Proposition.BelongsTo a d = (Queue.DE.Proposition.BelongsTo a d)
  := fun (A : Type) (a : A) (d : Queue.DE A) . Identity.reflexivity (Queue.DE.Proposition.BelongsTo a d).

Example coding_structure_all_computes_queue_de_iterable
  : List.collect
      (Iterable.seed
        (Queue.DE.push.rear 3%n0
          (Queue.DE.push.front 1%n0 (Queue.DE.push.rear 2%n0 Queue.DE.empty))))
    = (1%n0 :: 2%n0 :: 3%n0 :: [])%list
  := Identity.reflexivity _.

Example coding_structure_all_delivers_queue_de_iteration_specification
  : forall (A : Type) (d : Queue.DE A),
      List.collect (Iterable.seed d) = d \into \List[A]
  := @Queue.DE.Law.iteration.specification.

Example coding_structure_all_delivers_queue_de_proposition_belongs_to
  : Queue.DE.Proposition.BelongsTo 2%n0 (Queue.DE.push.rear 2%n0 (Queue.DE.push.front 1%n0 Queue.DE.empty)).
Proof.
  ipso (_ \disj ((refl 2%n0) \disj _)).
Qed.

Example coding_structure_all_delivers_queue_priority_is_the_heap
  : forall (A : Type), Queue.Priority A = Tree.Heap A
  := fun (A : Type) . Identity.reflexivity (Queue.Priority A).

Example coding_structure_all_computes_queue_priority_max
  : Queue.Priority.peek
      (Queue.Priority.Max.push 2%n0
        (Queue.Priority.Max.push 3%n0
          (Queue.Priority.Max.push 1%n0 Queue.Priority.empty)))
    = Some 3%n0
  := Identity.reflexivity _.

Example coding_structure_all_delivers_queue_priority_shared_law
  : forall (A : Type) (ordering : A -> A -> Bool),
      (forall (a : A) (b : A), ordering a b = true \/ ordering b a = true) ->
      forall (h : Queue.Priority A) (m : A),
        Queue.Priority.Min.Proposition.Ordered.Under ordering h -> Queue.Priority.peek h = Some m
        -> Queue.Priority.Proposition.All (fun (b : A) . ordering m b = true) h
  := @Tree.Heap.Min.Law.peeking.under.minimality.

Example coding_structure_all_computes_queue_belongs_to
  : Queue.belongs_to (C := Comparable.Bool_comparable) false
      (Queue.push true (Queue.push false Queue.empty))
    = true
    /\ Queue.belongs_to (C := Comparable.Bool_comparable) false
        (Queue.push true (Queue.push true Queue.empty))
        = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_structure_all_delivers_queue_membership_reflection
  : forall (A : Type) (C : Comparable.Comparable A) (a : A) (q : Queue A),
      Assert.Assert (Queue.belongs_to a q) <-> Queue.Proposition.BelongsTo a q
  := @Queue.Law.membership.reflection.

Example coding_structure_all_computes_queue_de_belongs_to
  : Queue.DE.belongs_to (C := Comparable.Bool_comparable) false
      (Queue.DE.push.front true (Queue.DE.push.rear false Queue.DE.empty))
    = true
    /\ Queue.DE.belongs_to (C := Comparable.Bool_comparable) false
        (Queue.DE.push.front true (Queue.DE.push.rear true Queue.DE.empty))
        = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_structure_all_computes_queue_priority_belongs_to
  : Queue.Priority.belongs_to (C := Comparable.Bool_comparable) true
      (Queue.Priority.node Queue.Priority.empty true Queue.Priority.empty)
    = true
    /\ Queue.Priority.belongs_to (C := Comparable.Bool_comparable) false
        (Queue.Priority.node Queue.Priority.empty true Queue.Priority.empty)
        = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_structure_all_delivers_queue_priority_membership_reflection
  : forall (A : Type) (C : Comparable.Comparable A) (a : A) (h : Queue.Priority A),
      Assert.Assert (Queue.Priority.belongs_to a h) <-> Tree.Heap.Proposition.BelongsTo a h
  := @Queue.Priority.Law.membership.reflection.

Example coding_structure_all_delivers_queue_de_membership_reflection
  : forall (A : Type) (C : Comparable.Comparable A) (a : A) (d : Queue.DE A),
      Assert.Assert (Queue.DE.belongs_to a d) <-> Queue.DE.Proposition.BelongsTo a d
  := @Queue.DE.Law.membership.reflection.

Example coding_structure_all_delivers_membership_specification
  : (forall (A : Type) (a : A) (q : Queue A), Queue.Proposition.BelongsTo a q <-> List.Proposition.BelongsTo a (q \into \List[A]))
    /\ (forall (A : Type) (a : A) (d : Queue.DE A), Queue.DE.Proposition.BelongsTo a d <-> List.Proposition.BelongsTo a (d \into \List[A]))
  := @Queue.Law.membership.specification \conj @Queue.DE.Law.membership.specification.

Example coding_structure_all_computes_tuple_set
  : (Tuple.set 1%n0 false ((1%n0, true)%list_heterogeneous : Tuple (Nat0 :: Bool :: [])%list)
     : Tuple (Nat0 :: Bool :: [])%list)
    = (1%n0, false)%list_heterogeneous
  := Identity.reflexivity _.

Example coding_structure_all_delivers_tuple_setting_retrieval
  : forall (types : List Type) (i : Nat0) (b : Tuple.Element i types) (x : Tuple types),
      Tuple.get i (Tuple.set i b x)
      = Option.map (fun (_ : Tuple.Element i types) . b) (Tuple.get i x)
  := @Tuple.Law.setting.retrieval.
