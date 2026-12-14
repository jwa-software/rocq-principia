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
      (Array.make n a) \into \List[A] = List.replicate (n \into \Nat0.Fast) a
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
  : forall (n : Nat0) (A : Type) (i : Nat0.Fast) (b : A) (e : List.Fixed.Ended n),
      Array.set i b (List.Fixed.Nil e) = List.Fixed.Nil e
  := @Array.Law.setting.case.base.nil.

Example coding_structure_all_delivers_array_setting_case_base_zero
  : forall (n : Nat0) (A : Type) (b : A) (c : List.Fixed.Continued n) (a : A)
      (x : Array (Nat0.decrement.saturating n) A),
      Array.set Nat0.Fast.Zero b (List.Fixed.Cons c a x) = List.Fixed.Cons c b x
  := @Array.Law.setting.case.base.zero.

Example coding_structure_all_delivers_array_setting_case_recurrence
  : forall (n : Nat0) (A : Type) (p : Nat.Fast) (b : A) (c : List.Fixed.Continued n) (a : A)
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
      Stack.pop (Stack.push a s) = Some (a \product s)
  := @Stack.Law.popping.inversion.pushing.

Example coding_structure_all_computes_queue_pop
  : Option.map \pi_1
      (Queue.pop (Queue.push 3%n0 (Queue.push 2%n0 (Queue.push 1%n0 Queue.empty))))
    = Some 1%n0
  := Identity.reflexivity _.

Example coding_structure_all_computes_queue_convert_into_list
  : (Queue.push 3%n0 (Queue.push 2%n0 (Queue.push 1%n0 Queue.empty))) \into \List[Nat0]
    =(1%n0 :: 2%n0 :: 3%n0 :: [])%list
  := Identity.reflexivity _.

Example coding_structure_all_delivers_queue_popping_conversion
  : forall (A : Type) (q : Queue A),
      Option.map (Product.map.second (\into \List[A])) (Queue.pop q)
      = List.pop (q \into \List[A])
  := @Queue.Law.popping.conversion.

Example coding_structure_all_delivers_queue_contains
  : forall (A : Type) (a : A) (q : Queue A),
      Queue.Contains a q = List.Contains a (q \into \List[A])
  := fun (A : Type) (a : A) (q : Queue A) .
      Identity.reflexivity (List.Contains a (q \into \List[A])).

Example coding_structure_all_delivers_queue_sized
  : forall (A : Type) (q : Queue A), Sized.cardinality q = List.length (q \into \List[A])
  := fun (A : Type) (q : Queue A) . Identity.reflexivity (List.length (q \into \List[A])).

Example coding_structure_all_delivers_queue_container
  : forall (A : Type) (a : A) (q : Queue A), Container.Contains a q = Queue.Contains a q
  := fun (A : Type) (a : A) (q : Queue A) . Identity.reflexivity (Queue.Contains a q).

Example coding_structure_all_computes_queue_iterable
  : List.collect
      (Iterable.seed (Queue.push 3%n0 (Queue.push 2%n0 (Queue.push 1%n0 Queue.empty))))
    = (1%n0 :: 2%n0 :: 3%n0 :: [])%list
  := Identity.reflexivity _.

Example coding_structure_all_delivers_queue_iteration_specification
  : forall (A : Type) (q : Queue A),
      List.collect (Iterable.seed q) = q \into \List[A]
  := @Queue.Law.iteration.specification.

Example coding_structure_all_delivers_queue_membership_notation
  : 2%n0 \in Queue.push 2%n0 (Queue.push 1%n0 Queue.empty).
Proof.
  unfold Container.Contains, Queue_container, Queue.Contains in |- *.
  simpl.
  ipso (_ \disj ((refl 2%n0) \disj _)).
Qed.

Example coding_structure_all_computes_queue_de_convert_into_list
  : (Queue.DE.push.rear 3%n0 (Queue.DE.push.front 1%n0 (Queue.DE.push.rear 2%n0 Queue.DE.empty)))
      \into \List[Nat0]
    =(1%n0 :: 2%n0 :: 3%n0 :: [])%list
  := Identity.reflexivity _.

Example coding_structure_all_computes_queue_de_pop_rear
  : Option.map \pi_1
      (Queue.DE.pop.rear
        (Queue.DE.push.front 3%n0
          (Queue.DE.push.front 2%n0 (Queue.DE.push.front 1%n0 Queue.DE.empty))))
    = Some 1%n0
  := Identity.reflexivity _.

Example coding_structure_all_computes_queue_de_pop_front
  : Option.map \pi_1
      (Queue.DE.pop.front
        (Queue.DE.push.rear 3%n0
          (Queue.DE.push.rear 2%n0 (Queue.DE.push.rear 1%n0 Queue.DE.empty))))
    = Some 1%n0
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
      Queue.DE.Contains a d = List.Contains a (d \into \List[A])
  := fun (A : Type) (a : A) (d : Queue.DE A) .
      Identity.reflexivity (List.Contains a (d \into \List[A])).

Example coding_structure_all_delivers_queue_de_sized
  : forall (A : Type) (d : Queue.DE A),
      Sized.cardinality d = List.length (d \into \List[A])
  := fun (A : Type) (d : Queue.DE A) .
      Identity.reflexivity (List.length (d \into \List[A])).

Example coding_structure_all_delivers_queue_de_container
  : forall (A : Type) (a : A) (d : Queue.DE A), Container.Contains a d = Queue.DE.Contains a d
  := fun (A : Type) (a : A) (d : Queue.DE A) . Identity.reflexivity (Queue.DE.Contains a d).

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

Example coding_structure_all_delivers_queue_de_membership_notation
  : 2%n0 \in Queue.DE.push.rear 2%n0 (Queue.DE.push.front 1%n0 Queue.DE.empty).
Proof.
  unfold Container.Contains, Queue_DE_container, Queue.DE.Contains in |- *.
  simpl.
  ipso (_ \disj ((refl 2%n0) \disj _)).
Qed.

Example coding_structure_all_delivers_queue_priority_is_the_heap
  : forall (A : Type), Queue.Priority A = Tree.Heap A
  := fun (A : Type) . Identity.reflexivity (Queue.Priority A).

Example coding_structure_all_computes_queue_priority_max
  : Queue.Priority.top
      (Queue.Priority.Max.push 2%n0
        (Queue.Priority.Max.push 3%n0
          (Queue.Priority.Max.push 1%n0 Queue.Priority.empty)))
    = Some 3%n0
  := Identity.reflexivity _.

Example coding_structure_all_delivers_queue_priority_shared_law
  : forall (A : Type) (ordering : A -> A -> Bool),
      (forall (a : A) (b : A), ordering a b = true \/ ordering b a = true) ->
      forall (h : Queue.Priority A) (m : A),
        Queue.Priority.Min.Ordered.via ordering h -> Queue.Priority.top h = Some m
        -> Queue.Priority.All (fun (b : A) . ordering m b = true) h
  := @Tree.Heap.Min.Law.top.via.minimality.

Example coding_structure_all_computes_queue_test_member
  : Queue.test.member (C := Comparable.Bool_comparable) false
      (Queue.push true (Queue.push false Queue.empty))
    = true
    /\ Queue.test.member (C := Comparable.Bool_comparable) false
        (Queue.push true (Queue.push true Queue.empty))
        = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_structure_all_delivers_queue_membership_reflection
  : forall (A : Type) (C : Comparable.Comparable A) (a : A) (q : Queue A),
      Assert.Assert (Queue.test.member a q) <-> Queue.Contains a q
  := @Queue.Law.membership.reflection.

Example coding_structure_all_computes_queue_de_test_member
  : Queue.DE.test.member (C := Comparable.Bool_comparable) false
      (Queue.DE.push.front true (Queue.DE.push.rear false Queue.DE.empty))
    = true
    /\ Queue.DE.test.member (C := Comparable.Bool_comparable) false
        (Queue.DE.push.front true (Queue.DE.push.rear true Queue.DE.empty))
        = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_structure_all_computes_queue_priority_test_member
  : Queue.Priority.test.member (C := Comparable.Bool_comparable) true
      (Queue.Priority.node Queue.Priority.empty true Queue.Priority.empty)
    = true
    /\ Queue.Priority.test.member (C := Comparable.Bool_comparable) false
        (Queue.Priority.node Queue.Priority.empty true Queue.Priority.empty)
        = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_structure_all_delivers_queue_priority_membership_reflection
  : forall (A : Type) (C : Comparable.Comparable A) (a : A) (h : Queue.Priority A),
      Assert.Assert (Queue.Priority.test.member a h) <-> Queue.Priority.Contains a h
  := @Queue.Priority.Law.membership.reflection.

Example coding_structure_all_delivers_queue_de_membership_reflection
  : forall (A : Type) (C : Comparable.Comparable A) (a : A) (d : Queue.DE A),
      Assert.Assert (Queue.DE.test.member a d) <-> Queue.DE.Contains a d
  := @Queue.DE.Law.membership.reflection.
