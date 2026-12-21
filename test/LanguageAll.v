(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Language.All.

Example language_all_delivers_imp
  : Imp
  := Imp.Assignment 0%n0
      (Imp.Arithmetic.Addition (Imp.Arithmetic.Location 0%n0) (Imp.Arithmetic.Number 1%z)).

Example language_all_computes_imp_arithmetic_evaluate
  : Imp.Arithmetic.evaluate
      (Imp.Arithmetic.Addition (Imp.Arithmetic.Number 2%z) (Imp.Arithmetic.Location 0%n0))
      (Assignment.McCarthy.store (fun (n : Nat0) . 0%z) (0%n0 \assignment 3%z))
    = 5%z
  := Identity.reflexivity _.

Example language_all_computes_imp_boolean_evaluate
  : Imp.Boolean.evaluate
      (Imp.Boolean.LessOrEqual (Imp.Arithmetic.Location 0%n0) (Imp.Arithmetic.Number 2%z))
      (Assignment.McCarthy.store (fun (n : Nat0) . 0%z) (0%n0 \assignment 3%z))
    = false
  := Identity.reflexivity _.

Example language_all_delivers_imp_execution
  : forsome (t : Imp.State),
      Imp.Execution
        (Imp.Sequence
          (Imp.Assignment 0%n0 (Imp.Arithmetic.Number 1%z))
          (Imp.Assignment 1%n0
            (Imp.Arithmetic.Addition (Imp.Arithmetic.Location 0%n0) (Imp.Arithmetic.Number 1%z))))
        (fun (n : Nat0) . 0%z) t
      /\ t 1%n0 = 2%z
  := Exists.introduction _
      ((Imp.Execution.Sequence _ _ _ _ _
          (Imp.Execution.Assignment _ _ _) (Imp.Execution.Assignment _ _ _)) \conj
        (Identity.reflexivity _)).

Example language_all_parses_imp_assignment
  : \imp<{ #Nat0.Zero := #Nat0.Zero + 1 }>
    = Imp.Assignment Nat0.Zero
        (Imp.Arithmetic.Addition (Imp.Arithmetic.Location Nat0.Zero) (Imp.Arithmetic.Number 1%z))
  := Identity.reflexivity _.

Example language_all_parses_imp_while
  : \imp<{ while ~ #Nat0.Zero = 0 && true do #Nat0.Zero := #Nat0.Zero * 2 - 1 ; skip end }>
    = Imp.While
        (Imp.Boolean.Conjunction
          (Imp.Boolean.Negation
            (Imp.Boolean.Equal (Imp.Arithmetic.Location Nat0.Zero) (Imp.Arithmetic.Number 0%z)))
          (Imp.Boolean.Constant true))
        (Imp.Sequence
          (Imp.Assignment Nat0.Zero
            (Imp.Arithmetic.Subtraction
              (Imp.Arithmetic.Multiplication
                (Imp.Arithmetic.Location Nat0.Zero) (Imp.Arithmetic.Number 2%z))
              (Imp.Arithmetic.Number 1%z)))
          Imp.Skip)
  := Identity.reflexivity _.

Example language_all_parses_imp_conditional
  : \imp<{ if #Nat0.Zero <= 1 || false then skip else #Nat0.Zero := 0 end }>
    = Imp.Conditional
        (Imp.Boolean.Disjunction
          (Imp.Boolean.LessOrEqual (Imp.Arithmetic.Location Nat0.Zero) (Imp.Arithmetic.Number 1%z))
          (Imp.Boolean.Constant false))
        Imp.Skip
        (Imp.Assignment Nat0.Zero (Imp.Arithmetic.Number 0%z))
  := Identity.reflexivity _.

Example language_all_delivers_imp_hoare_soundness
  : forall (p : Imp.Assertion) (c : Imp) (q : Imp.Assertion),
      Imp.Hoare.Derivable p c q -> ({{ p }} c {{ q }})%imp
  := Imp.Hoare.Law.soundness.

Example language_all_delivers_imp_hoare_precondition_weakest_characterization
  : forall (p : Imp.Assertion) (c : Imp) (q : Imp.Assertion),
      ({{ p }} c {{ q }})%imp
      <-> (forall (s : Imp.State), p s -> Imp.Hoare.Precondition.Weakest c q s)
  := Imp.Hoare.Law.precondition.weakest.characterization.

Example language_all_delivers_imp_hoare_precondition_weakest_derivability
  : forall (c : Imp) (q : Imp.Assertion),
      Imp.Hoare.Derivable (Imp.Hoare.Precondition.Weakest c q) c q
  := Imp.Hoare.Law.precondition.weakest.derivability.

Example language_all_delivers_imp_hoare_completeness
  : forall (p : Imp.Assertion) (c : Imp) (q : Imp.Assertion),
      ({{ p }} c {{ q }})%imp -> Imp.Hoare.Derivable p c q
  := Imp.Hoare.Law.completeness.

Example language_all_computes_imp_hoare_annotated_erase
  : Imp.Hoare.Annotated.erase
      (Imp.Hoare.Annotated.While
        (fun (s : Imp.State) . Verum) (Imp.Boolean.Constant true) Imp.Hoare.Annotated.Skip)
    = \imp<{ while true do skip end }>
  := Identity.reflexivity _.

Example language_all_delivers_imp_hoare_annotated_erasure_case_base_skip
  : Imp.Hoare.Annotated.erase Imp.Hoare.Annotated.Skip = Imp.Skip
  := Imp.Hoare.Annotated.Law.erasure.case.base.skip.

Example language_all_delivers_imp_hoare_annotated_erasure_case_base_assignment
  : forall (x : Nat0) (a : Imp.Arithmetic),
      Imp.Hoare.Annotated.erase (Imp.Hoare.Annotated.Assignment x a) = Imp.Assignment x a
  := Imp.Hoare.Annotated.Law.erasure.case.base.assignment.

Example language_all_delivers_imp_hoare_annotated_erasure_case_recurrence_sequence
  : forall (c : Imp.Hoare.Annotated) (d : Imp.Hoare.Annotated),
      Imp.Hoare.Annotated.erase (Imp.Hoare.Annotated.Sequence c d)
      = Imp.Sequence (Imp.Hoare.Annotated.erase c) (Imp.Hoare.Annotated.erase d)
  := Imp.Hoare.Annotated.Law.erasure.case.recurrence.sequence.

Example language_all_delivers_imp_hoare_annotated_erasure_case_recurrence_conditional
  : forall (b : Imp.Boolean) (c : Imp.Hoare.Annotated) (d : Imp.Hoare.Annotated),
      Imp.Hoare.Annotated.erase (Imp.Hoare.Annotated.Conditional b c d)
      = Imp.Conditional b (Imp.Hoare.Annotated.erase c) (Imp.Hoare.Annotated.erase d)
  := Imp.Hoare.Annotated.Law.erasure.case.recurrence.conditional.

Example language_all_delivers_imp_hoare_annotated_erasure_case_recurrence_while
  : forall (i : Imp.Assertion) (b : Imp.Boolean) (c : Imp.Hoare.Annotated),
      Imp.Hoare.Annotated.erase (Imp.Hoare.Annotated.While i b c)
      = Imp.While b (Imp.Hoare.Annotated.erase c)
  := Imp.Hoare.Annotated.Law.erasure.case.recurrence.while.

Example language_all_delivers_imp_hoare_annotated_conditions_soundness
  : forall (c : Imp.Hoare.Annotated) (q : Imp.Assertion),
      Imp.Hoare.Annotated.Proposition.Conditions c q
      -> Imp.Hoare.Derivable (Imp.Hoare.Annotated.Precondition c q) (Imp.Hoare.Annotated.erase c) q
  := Imp.Hoare.Annotated.Law.conditions.soundness.

Example language_all_delivers_imp_hoare_proposition_valid
  : ({{ fun (s : Imp.State) . s Nat0.Zero = 1%z }}
      \imp<{ skip }>
    {{ fun (s : Imp.State) . s Nat0.Zero = 1%z }})%imp
  := Imp.Hoare.Law.soundness _ _ _ (Imp.Hoare.Derivable.Skip _).

Example language_all_delivers_imp_hoare_derivable_assignment
  : Imp.Hoare.Derivable
      (fun (s : Imp.State) . (s Nat0.Zero + 1 = 2)%z)
      \imp<{ #Nat0.Zero := #Nat0.Zero + 1 }>
      (fun (s : Imp.State) . s Nat0.Zero = 2%z)
  := Imp.Hoare.Derivable.Assignment _ _ _.

Example language_all_delivers_imp_execution_determinism
  : forall (c : Imp) (s : Imp.State) (t : Imp.State) (u : Imp.State),
      Imp.Execution c s t -> Imp.Execution c s u -> t = u
  := Imp.Law.execution.determinism.

Example language_all_delivers_imp_execution_reduction
  : forall (c : Imp) (s : Imp.State) (t : Imp.State),
      Imp.Execution c s t -> Imp.Proposition.Reduction (c \product s) (Imp.Skip \product t)
  := Imp.Law.execution.reduction.

Example language_all_delivers_imp_reduction_execution
  : forall (c : Imp) (s : Imp.State) (t : Imp.State),
      Imp.Proposition.Reduction (c \product s) (Imp.Skip \product t) -> Imp.Execution c s t
  := Imp.Law.reduction.execution.

Example language_all_computes_memory_heap_block
  : Map.Avl.find 6%z (Memory.Heap.block 5%z (7%z :: [8%z])%list_plus)
    = Some 8%z
  := Identity.reflexivity _.

Example language_all_delivers_memory_heap_block_case_base
  : forall (a : Integer) (v : Integer),
      Memory.Heap.block a (List.Plus.Singleton v) = Map.Avl.insert (a \product v) Memory.Heap.empty
  := Memory.Heap.Law.block.case.base.

Example language_all_delivers_memory_heap_block_case_recurrence
  : forall (a : Integer) (v : Integer) (vs : List+ Integer),
      Memory.Heap.block a (List.Plus.Cons v vs)
      = Map.Avl.insert (a \product v) (Memory.Heap.block (a + 1)%z vs)
  := Memory.Heap.Law.block.case.recurrence.

Example language_all_computes_memory_heap_union
  : Map.Avl.find 6%z
      (Memory.Heap.union
        (Memory.Heap.block 5%z [7%z]%list_plus) (Memory.Heap.block 6%z [8%z]%list_plus))
    = Some 8%z
  := Identity.reflexivity _.

Example language_all_delivers_memory_heap_union_retrieval
  : forall (h1 : Memory.Heap) (h2 : Memory.Heap) (a : Integer),
      Map.Avl.find a (Memory.Heap.union h1 h2)
      = Option.adjoin (fun (v1 : Integer) (v2 : Integer) . v1)
          (Map.Avl.find a h1) (Map.Avl.find a h2)
  := Memory.Heap.Law.union.retrieval.

Example language_all_delivers_memory_heap_disjointness_symmetry
  : forall (h1 : Memory.Heap) (h2 : Memory.Heap),
      Memory.Heap.Proposition.Disjoint h1 h2 -> Memory.Heap.Proposition.Disjoint h2 h1
  := Memory.Heap.Law.disjointness.symmetry.

Example language_all_delivers_memory_heap_union_commutativity
  : forall (h1 : Memory.Heap) (h2 : Memory.Heap),
      Memory.Heap.Proposition.Disjoint h1 h2
      -> Map.Avl.Proposition.Equivalent (Memory.Heap.union h1 h2) (Memory.Heap.union h2 h1)
  := Memory.Heap.Law.union.commutativity.

Example language_all_delivers_memory_heap_union_associativity
  : forall (h1 : Memory.Heap) (h2 : Memory.Heap) (h3 : Memory.Heap),
      Map.Avl.Proposition.Equivalent
        (Memory.Heap.union (Memory.Heap.union h1 h2) h3)
        (Memory.Heap.union h1 (Memory.Heap.union h2 h3))
  := Memory.Heap.Law.union.associativity.

Example language_all_delivers_memory_heap_union_left_identity
  : forall (h : Memory.Heap) (k : Memory.Heap),
      Map.Avl.Proposition.Equivalent h Memory.Heap.empty
      -> Map.Avl.Proposition.Equivalent (Memory.Heap.union h k) k
  := Memory.Heap.Law.union.left.identity.

Example language_all_delivers_imp_pointer
  : Imp.Pointer
  := Imp.Pointer.Lookup 0%n0 (Imp.Arithmetic.Location 1%n0).

Example language_all_computes_imp_pointer_address
  : Imp.Pointer.address
      (Imp.Pointer.Mutation (Imp.Arithmetic.Location 0%n0) (Imp.Arithmetic.Number 1%z))
      (Assignment.McCarthy.store (fun (n : Nat0) . 0%z) (0%n0 \assignment 5%z))
    = Some 5%z
  := Identity.reflexivity _.

Example language_all_delivers_imp_pointer_proposition_modifies
  : Imp.Pointer.Proposition.Modifies
      (Imp.Pointer.Sequence
        (Imp.Pointer.Mutation (Imp.Arithmetic.Location 0%n0) (Imp.Arithmetic.Number 1%z))
        (Imp.Pointer.Lookup 1%n0 (Imp.Arithmetic.Location 0%n0)))
      1%n0
  := _ \disj (Identity.reflexivity _).

Example language_all_delivers_imp_pointer_execution
  : forsome (t : Imp.State),
      forsome (h : Memory.Heap),
        Imp.Pointer.Execution
          (Imp.Pointer.Sequence
            (Imp.Pointer.Allocation 0%n0 [Imp.Arithmetic.Number 7%z]%list_plus)
            (Imp.Pointer.Lookup 1%n0 (Imp.Arithmetic.Location 0%n0)))
          (fun (n : Nat0) . 0%z) Memory.Heap.empty (Imp.Pointer.Outcome.Normal t h)
        /\ t 1%n0 = 7%z
  := Exists.introduction _
      (Exists.introduction _
        ((Imp.Pointer.Execution.Sequence _ _ _ _ _ _ _
            (Imp.Pointer.Execution.Allocation
              0%n0 [Imp.Arithmetic.Number 7%z]%list_plus (fun (n : Nat0) . 0%z)
              Memory.Heap.empty 5%z (fun (a : Integer) . (Identity.reflexivity _) \disj _))
            (Imp.Pointer.Execution.Lookup
              1%n0 (Imp.Arithmetic.Location 0%n0)
              (Assignment.McCarthy.store (fun (n : Nat0) . 0%z) (0%n0 \assignment 5%z))
              (Memory.Heap.union Memory.Heap.empty (Memory.Heap.block 5%z [7%z]%list_plus))
              7%z (Identity.reflexivity _))) \conj
          (Identity.reflexivity _))).

Example language_all_delivers_imp_pointer_execution_fault
  : Imp.Pointer.Execution
      (Imp.Pointer.Lookup 0%n0 (Imp.Arithmetic.Number 3%z))
      (fun (n : Nat0) . 0%z) Memory.Heap.empty Imp.Pointer.Outcome.Fault
  := Imp.Pointer.Execution.Fault
      (Imp.Pointer.Lookup 0%n0 (Imp.Arithmetic.Number 3%z)) (fun (n : Nat0) . 0%z)
      Memory.Heap.empty 3%z (Identity.reflexivity _) (Identity.reflexivity _).

Example language_all_delivers_imp_pointer_assertion_empty
  : Imp.Pointer.Assertion.Empty (fun (n : Nat0) . 0%z) Memory.Heap.empty
  := Map.Avl.Law.equivalence.reflexivity _.

Example language_all_delivers_imp_pointer_assertion_points_to
  : (Imp.Arithmetic.Number 5%z |-> [Imp.Arithmetic.Number 7%z]%list_plus)%imp_pointer
      (fun (n : Nat0) . 0%z) (Memory.Heap.block 5%z [7%z]%list_plus)
  := Map.Avl.Law.equivalence.reflexivity _.

Example language_all_delivers_imp_pointer_assertion_conjunction_separating_commutativity
  : forall (p : Imp.Pointer.Assertion) (q : Imp.Pointer.Assertion) (s : Imp.State)
      (h : Memory.Heap),
      (p ** q)%imp_pointer s h -> (q ** p)%imp_pointer s h
  := Imp.Pointer.Assertion.Law.conjunction.separating.commutativity.

Example language_all_delivers_imp_pointer_assertion_conjunction_separating_associativity
  : forall (p : Imp.Pointer.Assertion) (q : Imp.Pointer.Assertion) (r : Imp.Pointer.Assertion)
      (s : Imp.State) (h : Memory.Heap),
      (p ** q ** r)%imp_pointer s h <-> (p ** (q ** r))%imp_pointer s h
  := Imp.Pointer.Assertion.Law.conjunction.separating.associativity.

Example language_all_delivers_imp_pointer_assertion_conjunction_separating_monotonicity
  : forall (p : Imp.Pointer.Assertion) (p' : Imp.Pointer.Assertion) (q : Imp.Pointer.Assertion)
      (s : Imp.State) (h : Memory.Heap),
      (forall (k : Memory.Heap), p s k -> p' s k)
      -> (p ** q)%imp_pointer s h -> (p' ** q)%imp_pointer s h
  := Imp.Pointer.Assertion.Law.conjunction.separating.monotonicity.

Example language_all_delivers_imp_pointer_separation_frame
  : forall (p : Imp.Pointer.Assertion) (q : Imp.Pointer.Assertion) (r : Imp.Pointer.Assertion)
      (c : Imp.Pointer),
      ({{ p }} c {{ q }})%imp_pointer -> Imp.Pointer.Assertion.Proposition.IndependentOf r c
      -> ({{ p ** r }} c {{ q ** r }})%imp_pointer
  := Imp.Pointer.Separation.Law.frame.

Example language_all_delivers_imp_pointer_separation_derivable_mutation
  : Imp.Pointer.Separation.Derivable
      (fun (s : Imp.State) (h : Memory.Heap) .
        forsome (v : Integer),
          (Imp.Arithmetic.Number 5%z |-> [Imp.Arithmetic.Number v]%list_plus)%imp_pointer s h)
      (Imp.Pointer.Mutation (Imp.Arithmetic.Number 5%z) (Imp.Arithmetic.Number 7%z))
      (Imp.Arithmetic.Number 5%z |-> [Imp.Arithmetic.Number 7%z]%list_plus)%imp_pointer
  := Imp.Pointer.Separation.Derivable.Mutation _ _.

Example language_all_delivers_imp_pointer_separation_derivable_existential
  : forall (A : Type) (p : A -> Imp.Pointer.Assertion) (c : Imp.Pointer)
      (q : Imp.Pointer.Assertion),
      (forall (v : A), Imp.Pointer.Separation.Derivable (p v) c q)
      -> Imp.Pointer.Separation.Derivable
          (fun (s : Imp.State) (h : Memory.Heap) . forsome (v : A), p v s h) c q
  := @Imp.Pointer.Separation.Derivable.Existential.

Example language_all_delivers_imp_pointer_separation_soundness
  : forall (p : Imp.Pointer.Assertion) (c : Imp.Pointer) (q : Imp.Pointer.Assertion),
      Imp.Pointer.Separation.Derivable p c q -> ({{ p }} c {{ q }})%imp_pointer
  := Imp.Pointer.Separation.Law.soundness.

Example language_all_parses_imp_pointer_lookup
  : \pointer<{ #Nat0.Zero := [#Nat0.Zero + 1] }>
    = Imp.Pointer.Lookup Nat0.Zero
        (Imp.Arithmetic.Addition (Imp.Arithmetic.Location Nat0.Zero) (Imp.Arithmetic.Number 1%z))
  := Identity.reflexivity _.

Example language_all_parses_imp_pointer_allocation
  : \pointer<{ #Nat0.Zero := alloc (1, 2) ; [#Nat0.Zero] := 3 ; free #Nat0.Zero }>
    = Imp.Pointer.Sequence
        (Imp.Pointer.Allocation Nat0.Zero
          (Imp.Arithmetic.Number 1%z :: [Imp.Arithmetic.Number 2%z])%list_plus)
        (Imp.Pointer.Sequence
          (Imp.Pointer.Mutation (Imp.Arithmetic.Location Nat0.Zero) (Imp.Arithmetic.Number 3%z))
          (Imp.Pointer.Deallocation (Imp.Arithmetic.Location Nat0.Zero)))
  := Identity.reflexivity _.

Example language_all_derives_imp_pointer_swap
  : forall (a : Integer) (b : Integer) (m : Integer) (n : Integer),
      Imp.Pointer.Separation.Derivable
        (fun (s : Imp.State) (h : Memory.Heap) .
          s 0%n0 = a /\ s 1%n0 = b
          /\ (Imp.Arithmetic.Number a |-> [Imp.Arithmetic.Number m]%list_plus
              ** Imp.Arithmetic.Number b |-> [Imp.Arithmetic.Number n]%list_plus)%imp_pointer
              s h)
        (Imp.Pointer.Sequence
          (Imp.Pointer.Lookup 2%n0 (Imp.Arithmetic.Location 0%n0))
          (Imp.Pointer.Sequence
            (Imp.Pointer.Lookup 3%n0 (Imp.Arithmetic.Location 1%n0))
            (Imp.Pointer.Sequence
              (Imp.Pointer.Mutation (Imp.Arithmetic.Location 0%n0) (Imp.Arithmetic.Location 3%n0))
              (Imp.Pointer.Mutation
                (Imp.Arithmetic.Location 1%n0) (Imp.Arithmetic.Location 2%n0)))))
        (Imp.Arithmetic.Number a |-> [Imp.Arithmetic.Number n]%list_plus
        ** Imp.Arithmetic.Number b |-> [Imp.Arithmetic.Number m]%list_plus)%imp_pointer.
Proof.
  intros a b m n.
  let am : Imp.Pointer.Assertion
    := (Imp.Arithmetic.Number &a |-> [Imp.Arithmetic.Number &m]%list_plus)%imp_pointer.
  let an : Imp.Pointer.Assertion
    := (Imp.Arithmetic.Number &a |-> [Imp.Arithmetic.Number &n]%list_plus)%imp_pointer.
  let bn : Imp.Pointer.Assertion
    := (Imp.Arithmetic.Number &b |-> [Imp.Arithmetic.Number &n]%list_plus)%imp_pointer.
  let bm : Imp.Pointer.Assertion
    := (Imp.Arithmetic.Number &b |-> [Imp.Arithmetic.Number &m]%list_plus)%imp_pointer.
  lemma n02 : ~ (0%n0 = 2%n0).
  {
    quod est absurdum.
  }
  lemma n12 : ~ (1%n0 = 2%n0).
  {
    quod est absurdum.
  }
  lemma n03 : ~ (0%n0 = 3%n0).
  {
    quod est absurdum.
  }
  lemma n13 : ~ (1%n0 = 3%n0).
  {
    quod est absurdum.
  }
  lemma n23 : ~ (2%n0 = 3%n0).
  {
    quod est absurdum.
  }
  lemma d1
    : Imp.Pointer.Separation.Derivable
        (fun (s : Imp.State) (h : Memory.Heap) .
          s 0%n0 = &a /\ s 1%n0 = &b /\ (&am ** &bn)%imp_pointer s h)
        (Imp.Pointer.Lookup 2%n0 (Imp.Arithmetic.Location 0%n0))
        (fun (s : Imp.State) (h : Memory.Heap) .
          s 0%n0 = &a /\ s 1%n0 = &b /\ s 2%n0 = &m /\ (&am ** &bn)%imp_pointer s h).
  {
    let r : Imp.Pointer.Assertion
      := fun (s : Imp.State) (h : Memory.Heap) . s 0%n0 = &a /\ s 1%n0 = &b /\ &bn s h.
    lemma i
      : Imp.Pointer.Assertion.Proposition.IndependentOf &r
          (Imp.Pointer.Lookup 2%n0 (Imp.Arithmetic.Location 0%n0)).
    {
      intros s t h f g.
      match &g with | g0 g1 end.
      match &g1 with | g2 g3 end.
      ipso ((trans (symm (&f 0%n0 &n02)), &g0) \conj
              ((trans (symm (&f 1%n0 &n12)), &g2) \conj &g3)).
    }
    lemma pre
      : forall (s : Imp.State) (h : Memory.Heap),
          s 0%n0 = &a /\ s 1%n0 = &b /\ (&am ** &bn)%imp_pointer s h
          -> ((fun (s : Imp.State) (h : Memory.Heap) .
                Imp.Arithmetic.evaluate (Imp.Arithmetic.Location 0%n0) s = &a /\ &am s h)
              ** &r)%imp_pointer s h.
    {
      intros s h g.
      match &g with | g0 g1 end.
      match &g1 with | g2 g3 end.
      unfold Imp.Pointer.Assertion.Conjunction.Separating in &g3 |- *.
      match &g3 with | h1 k1 end.
      match &k1 with | h2 k2 end.
      match &k2 with | j k3 end.
      match &k3 with | e k4 end.
      match &k4 with | x y end.
      exists &h1.
      exists &h2.
      ipso (&j \conj
              (&e \conj ((&g0 \conj &x) \conj (&g0 \conj (&g2 \conj &y))))).
    }
    lemma post
      : forall (s : Imp.State) (h : Memory.Heap),
          ((fun (s : Imp.State) (h : Memory.Heap) . s 2%n0 = &m /\ &am s h) ** &r)%imp_pointer s h
          -> s 0%n0 = &a /\ s 1%n0 = &b /\ s 2%n0 = &m /\ (&am ** &bn)%imp_pointer s h.
    {
      intros s h g.
      unfold Imp.Pointer.Assertion.Conjunction.Separating in &g |- *.
      match &g with | h1 k1 end.
      match &k1 with | h2 k2 end.
      match &k2 with | j k3 end.
      match &k3 with | e k4 end.
      match &k4 with | x y end.
      match &x with | x0 x1 end.
      match &y with | y0 y1 end.
      match &y1 with | y2 y3 end.
      ipso (&y0 \conj (&y2 \conj (&x0 \conj
              (Exists.introduction &h1
                (Exists.introduction &h2 (&j \conj (&e \conj (&x1 \conj &y3)))))))).
    }
    ipso (Imp.Pointer.Separation.Derivable.Consequence _ _ _ _ _ &pre
            (Imp.Pointer.Separation.Derivable.Frame _ _ &r _
              (Imp.Pointer.Separation.Derivable.Lookup 2%n0 (Imp.Arithmetic.Location 0%n0) &a &m)
              &i)
            &post).
  }
  lemma d2
    : Imp.Pointer.Separation.Derivable
        (fun (s : Imp.State) (h : Memory.Heap) .
          s 0%n0 = &a /\ s 1%n0 = &b /\ s 2%n0 = &m /\ (&am ** &bn)%imp_pointer s h)
        (Imp.Pointer.Lookup 3%n0 (Imp.Arithmetic.Location 1%n0))
        (fun (s : Imp.State) (h : Memory.Heap) .
          s 0%n0 = &a /\ s 1%n0 = &b /\ s 2%n0 = &m /\ s 3%n0 = &n
          /\ (&am ** &bn)%imp_pointer s h).
  {
    let r : Imp.Pointer.Assertion
      := fun (s : Imp.State) (h : Memory.Heap) .
          s 0%n0 = &a /\ s 1%n0 = &b /\ s 2%n0 = &m /\ &am s h.
    lemma i
      : Imp.Pointer.Assertion.Proposition.IndependentOf &r
          (Imp.Pointer.Lookup 3%n0 (Imp.Arithmetic.Location 1%n0)).
    {
      intros s t h f g.
      match &g with | g0 g1 end.
      match &g1 with | g2 g3 end.
      match &g3 with | g4 g5 end.
      ipso ((trans (symm (&f 0%n0 &n03)), &g0) \conj
              ((trans (symm (&f 1%n0 &n13)), &g2) \conj
                ((trans (symm (&f 2%n0 &n23)), &g4) \conj &g5))).
    }
    lemma pre
      : forall (s : Imp.State) (h : Memory.Heap),
          s 0%n0 = &a /\ s 1%n0 = &b /\ s 2%n0 = &m /\ (&am ** &bn)%imp_pointer s h
          -> ((fun (s : Imp.State) (h : Memory.Heap) .
                Imp.Arithmetic.evaluate (Imp.Arithmetic.Location 1%n0) s = &b /\ &bn s h)
              ** &r)%imp_pointer s h.
    {
      intros s h g.
      match &g with | g0 g1 end.
      match &g1 with | g2 g3 end.
      match &g3 with | g4 g5 end.
      let proof g6
        := Imp.Pointer.Assertion.Law.conjunction.separating.commutativity &am &bn &s &h &g5.
      unfold Imp.Pointer.Assertion.Conjunction.Separating in &g6 |- *.
      match &g6 with | h1 k1 end.
      match &k1 with | h2 k2 end.
      match &k2 with | j k3 end.
      match &k3 with | e k4 end.
      match &k4 with | x y end.
      exists &h1.
      exists &h2.
      ipso (&j \conj
              (&e \conj
                ((&g2 \conj &x) \conj (&g0 \conj (&g2 \conj (&g4 \conj &y)))))).
    }
    lemma post
      : forall (s : Imp.State) (h : Memory.Heap),
          ((fun (s : Imp.State) (h : Memory.Heap) . s 3%n0 = &n /\ &bn s h) ** &r)%imp_pointer s h
          -> s 0%n0 = &a /\ s 1%n0 = &b /\ s 2%n0 = &m /\ s 3%n0 = &n
            /\ (&am ** &bn)%imp_pointer s h.
    {
      intros s h g.
      unfold Imp.Pointer.Assertion.Conjunction.Separating in &g.
      match &g with | h1 k1 end.
      match &k1 with | h2 k2 end.
      match &k2 with | j k3 end.
      match &k3 with | e k4 end.
      match &k4 with | x y end.
      match &x with | x0 x1 end.
      match &y with | y0 y1 end.
      match &y1 with | y2 y3 end.
      match &y3 with | y4 y5 end.
      let proof ba
        : (&bn ** &am)%imp_pointer &s &h
        := Exists.introduction &h1
            (Exists.introduction &h2 (&j \conj (&e \conj (&x1 \conj &y5)))).
      let proof ab
        := Imp.Pointer.Assertion.Law.conjunction.separating.commutativity &bn &am &s &h &ba.
      ipso (&y0 \conj (&y2 \conj (&y4 \conj (&x0 \conj &ab)))).
    }
    ipso (Imp.Pointer.Separation.Derivable.Consequence _ _ _ _ _ &pre
            (Imp.Pointer.Separation.Derivable.Frame _ _ &r _
              (Imp.Pointer.Separation.Derivable.Lookup 3%n0 (Imp.Arithmetic.Location 1%n0) &b &n)
              &i)
            &post).
  }
  lemma d3
    : Imp.Pointer.Separation.Derivable
        (fun (s : Imp.State) (h : Memory.Heap) .
          s 0%n0 = &a /\ s 1%n0 = &b /\ s 2%n0 = &m /\ s 3%n0 = &n
          /\ (&am ** &bn)%imp_pointer s h)
        (Imp.Pointer.Mutation (Imp.Arithmetic.Location 0%n0) (Imp.Arithmetic.Location 3%n0))
        (fun (s : Imp.State) (h : Memory.Heap) .
          s 0%n0 = &a /\ s 1%n0 = &b /\ s 2%n0 = &m /\ s 3%n0 = &n
          /\ (&an ** &bn)%imp_pointer s h).
  {
    let r : Imp.Pointer.Assertion
      := fun (s : Imp.State) (h : Memory.Heap) .
          s 0%n0 = &a /\ s 1%n0 = &b /\ s 2%n0 = &m /\ s 3%n0 = &n /\ &bn s h.
    lemma i
      : Imp.Pointer.Assertion.Proposition.IndependentOf &r
          (Imp.Pointer.Mutation (Imp.Arithmetic.Location 0%n0) (Imp.Arithmetic.Location 3%n0)).
    {
      intros s t h f g.
      match &g with | g0 g1 end.
      match &g1 with | g2 g3 end.
      match &g3 with | g4 g5 end.
      match &g5 with | g6 g7 end.
      let proof none
        : forall (z : Nat0), Falsum -> Falsum
        := fun (z : Nat0) . (\identity).
      ipso ((trans (symm (&f 0%n0 (&none 0%n0))), &g0) \conj
              ((trans (symm (&f 1%n0 (&none 1%n0))), &g2) \conj
                ((trans (symm (&f 2%n0 (&none 2%n0))), &g4) \conj
                  ((trans (symm (&f 3%n0 (&none 3%n0))), &g6) \conj &g7)))).
    }
    lemma pre
      : forall (s : Imp.State) (h : Memory.Heap),
          s 0%n0 = &a /\ s 1%n0 = &b /\ s 2%n0 = &m /\ s 3%n0 = &n
          /\ (&am ** &bn)%imp_pointer s h
          -> ((fun (s : Imp.State) (h : Memory.Heap) .
                forsome (v : Integer),
                  (Imp.Arithmetic.Location 0%n0
                  |-> [Imp.Arithmetic.Number v]%list_plus)%imp_pointer s h)
              ** &r)%imp_pointer s h.
    {
      intros s h g.
      match &g with | g0 g1 end.
      match &g1 with | g2 g3 end.
      match &g3 with | g4 g5 end.
      match &g5 with | g6 g7 end.
      unfold Imp.Pointer.Assertion.Conjunction.Separating in &g7 |- *.
      match &g7 with | h1 k1 end.
      match &k1 with | h2 k2 end.
      match &k2 with | j k3 end.
      match &k3 with | e k4 end.
      match &k4 with | x y end.
      lemma x' : Map.Avl.Proposition.Equivalent &h1 (Memory.Heap.block (&s 0%n0) [&m]%list_plus).
      {
        leibniz &g0 in |- *.
        ipso &x.
      }
      exists &h1.
      exists &h2.
      ipso (&j \conj
              (&e \conj
                ((Exists.introduction &m &x') \conj
                  (&g0 \conj (&g2 \conj (&g4 \conj (&g6 \conj &y))))))).
    }
    lemma post
      : forall (s : Imp.State) (h : Memory.Heap),
          ((Imp.Arithmetic.Location 0%n0 |-> [Imp.Arithmetic.Location 3%n0]%list_plus)
          ** &r)%imp_pointer s h
          -> s 0%n0 = &a /\ s 1%n0 = &b /\ s 2%n0 = &m /\ s 3%n0 = &n
            /\ (&an ** &bn)%imp_pointer s h.
    {
      intros s h g.
      unfold Imp.Pointer.Assertion.Conjunction.Separating in &g.
      match &g with | h1 k1 end.
      match &k1 with | h2 k2 end.
      match &k2 with | j k3 end.
      match &k3 with | e k4 end.
      match &k4 with | x y end.
      match &y with | y0 y1 end.
      match &y1 with | y2 y3 end.
      match &y3 with | y4 y5 end.
      match &y5 with | y6 y7 end.
      lemma x' : Map.Avl.Proposition.Equivalent &h1 (Memory.Heap.block &a [&n]%list_plus).
      {
        leibniz
          <- &y0,
          <- &y6
          in |- *.
        ipso &x.
      }
      let proof ab
        : (&an ** &bn)%imp_pointer &s &h
        := Exists.introduction &h1
            (Exists.introduction &h2 (&j \conj (&e \conj (&x' \conj &y7)))).
      ipso (&y0 \conj (&y2 \conj (&y4 \conj (&y6 \conj &ab)))).
    }
    ipso (Imp.Pointer.Separation.Derivable.Consequence _ _ _ _ _ &pre
            (Imp.Pointer.Separation.Derivable.Frame _ _ &r _
              (Imp.Pointer.Separation.Derivable.Mutation
                (Imp.Arithmetic.Location 0%n0) (Imp.Arithmetic.Location 3%n0))
              &i)
            &post).
  }
  lemma d4
    : Imp.Pointer.Separation.Derivable
        (fun (s : Imp.State) (h : Memory.Heap) .
          s 0%n0 = &a /\ s 1%n0 = &b /\ s 2%n0 = &m /\ s 3%n0 = &n
          /\ (&an ** &bn)%imp_pointer s h)
        (Imp.Pointer.Mutation (Imp.Arithmetic.Location 1%n0) (Imp.Arithmetic.Location 2%n0))
        (&an ** &bm)%imp_pointer.
  {
    let r : Imp.Pointer.Assertion
      := fun (s : Imp.State) (h : Memory.Heap) .
          s 0%n0 = &a /\ s 1%n0 = &b /\ s 2%n0 = &m /\ s 3%n0 = &n /\ &an s h.
    lemma i
      : Imp.Pointer.Assertion.Proposition.IndependentOf &r
          (Imp.Pointer.Mutation (Imp.Arithmetic.Location 1%n0) (Imp.Arithmetic.Location 2%n0)).
    {
      intros s t h f g.
      match &g with | g0 g1 end.
      match &g1 with | g2 g3 end.
      match &g3 with | g4 g5 end.
      match &g5 with | g6 g7 end.
      let proof none
        : forall (z : Nat0), Falsum -> Falsum
        := fun (z : Nat0) . (\identity).
      ipso ((trans (symm (&f 0%n0 (&none 0%n0))), &g0) \conj
              ((trans (symm (&f 1%n0 (&none 1%n0))), &g2) \conj
                ((trans (symm (&f 2%n0 (&none 2%n0))), &g4) \conj
                  ((trans (symm (&f 3%n0 (&none 3%n0))), &g6) \conj &g7)))).
    }
    lemma pre
      : forall (s : Imp.State) (h : Memory.Heap),
          s 0%n0 = &a /\ s 1%n0 = &b /\ s 2%n0 = &m /\ s 3%n0 = &n
          /\ (&an ** &bn)%imp_pointer s h
          -> ((fun (s : Imp.State) (h : Memory.Heap) .
                forsome (v : Integer),
                  (Imp.Arithmetic.Location 1%n0
                  |-> [Imp.Arithmetic.Number v]%list_plus)%imp_pointer s h)
              ** &r)%imp_pointer s h.
    {
      intros s h g.
      match &g with | g0 g1 end.
      match &g1 with | g2 g3 end.
      match &g3 with | g4 g5 end.
      match &g5 with | g6 g7 end.
      let proof g8
        := Imp.Pointer.Assertion.Law.conjunction.separating.commutativity &an &bn &s &h &g7.
      unfold Imp.Pointer.Assertion.Conjunction.Separating in &g8 |- *.
      match &g8 with | h1 k1 end.
      match &k1 with | h2 k2 end.
      match &k2 with | j k3 end.
      match &k3 with | e k4 end.
      match &k4 with | x y end.
      lemma x' : Map.Avl.Proposition.Equivalent &h1 (Memory.Heap.block (&s 1%n0) [&n]%list_plus).
      {
        leibniz &g2 in |- *.
        ipso &x.
      }
      exists &h1.
      exists &h2.
      ipso (&j \conj
              (&e \conj
                ((Exists.introduction &n &x') \conj
                  (&g0 \conj (&g2 \conj (&g4 \conj (&g6 \conj &y))))))).
    }
    lemma post
      : forall (s : Imp.State) (h : Memory.Heap),
          ((Imp.Arithmetic.Location 1%n0 |-> [Imp.Arithmetic.Location 2%n0]%list_plus)
          ** &r)%imp_pointer s h
          -> (&an ** &bm)%imp_pointer s h.
    {
      intros s h g.
      unfold Imp.Pointer.Assertion.Conjunction.Separating in &g.
      match &g with | h1 k1 end.
      match &k1 with | h2 k2 end.
      match &k2 with | j k3 end.
      match &k3 with | e k4 end.
      match &k4 with | x y end.
      match &y with | y0 y1 end.
      match &y1 with | y2 y3 end.
      match &y3 with | y4 y5 end.
      match &y5 with | y6 y7 end.
      lemma x' : Map.Avl.Proposition.Equivalent &h1 (Memory.Heap.block &b [&m]%list_plus).
      {
        leibniz
          <- &y2,
          <- &y4
          in |- *.
        ipso &x.
      }
      let proof ba
        : (&bm ** &an)%imp_pointer &s &h
        := Exists.introduction &h1
            (Exists.introduction &h2 (&j \conj (&e \conj (&x' \conj &y7)))).
      ipso (Imp.Pointer.Assertion.Law.conjunction.separating.commutativity &bm &an &s &h &ba).
    }
    ipso (Imp.Pointer.Separation.Derivable.Consequence _ _ _ _ _ &pre
            (Imp.Pointer.Separation.Derivable.Frame _ _ &r _
              (Imp.Pointer.Separation.Derivable.Mutation
                (Imp.Arithmetic.Location 1%n0) (Imp.Arithmetic.Location 2%n0))
              &i)
            &post).
  }
  let proof facto
    := Imp.Pointer.Separation.Derivable.Composition _ _ _ _ _ &d1
        (Imp.Pointer.Separation.Derivable.Composition _ _ _ _ _ &d2
          (Imp.Pointer.Separation.Derivable.Composition _ _ _ _ _ &d3 &d4)).
  ipso facto.
Qed.

Example language_all_delivers_imp_pointer_assertion_linked_list
  : Imp.Pointer.Assertion.LinkedList []%list (Imp.Arithmetic.Number 0%z)
      (fun (n : Nat0) . 0%z) Memory.Heap.empty
  := (Identity.reflexivity _) \conj (Map.Avl.Law.equivalence.reflexivity _).

Example language_all_delivers_imp_pointer_assertion_linkage_termination
  : forall (vs : List Integer) (e : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap),
      Imp.Arithmetic.evaluate e s = 0%z
      -> Imp.Pointer.Assertion.LinkedList vs e s h
      -> vs = []%list /\ Imp.Pointer.Assertion.Empty s h
  := Imp.Pointer.Assertion.Law.linkage.termination.

Example language_all_delivers_imp_pointer_assertion_linkage_continuation
  : forall (vs : List Integer) (e : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap),
      ~ (Imp.Arithmetic.evaluate e s = 0%z)
      -> Imp.Pointer.Assertion.LinkedList vs e s h
      -> forsome (v : Integer), forsome (vs' : List Integer), forsome (j : Integer),
          vs = (v :: vs')%list
          /\ (e |-> [Imp.Arithmetic.Number v]%list_plus
              ** (Imp.Arithmetic.Addition e (Imp.Arithmetic.Number 1%z)
                    |-> [Imp.Arithmetic.Number j]%list_plus
                  ** Imp.Pointer.Assertion.LinkedList vs' (Imp.Arithmetic.Number j)))%imp_pointer
              s h
  := Imp.Pointer.Assertion.Law.linkage.continuation.

Example language_all_delivers_imp_pointer_assertion_linkage_invariance
  : forall (vs : List Integer) (e : Imp.Arithmetic) (s : Imp.State) (t : Imp.State)
      (h : Memory.Heap),
      Imp.Pointer.Assertion.LinkedList vs e s h
      -> Imp.Pointer.Assertion.LinkedList vs
          (Imp.Arithmetic.Number (Imp.Arithmetic.evaluate e s)) t h
  := Imp.Pointer.Assertion.Law.linkage.invariance.

Example language_all_delivers_imp_pointer_assertion_linkage_congruence
  : forall (vs : List Integer) (e : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap)
      (h' : Memory.Heap),
      Map.Avl.Proposition.Equivalent h h'
      -> Imp.Pointer.Assertion.LinkedList vs e s h
      -> Imp.Pointer.Assertion.LinkedList vs e s h'
  := Imp.Pointer.Assertion.Law.linkage.congruence.

Example language_all_delivers_imp_pointer_assertion_linkage_transfer
  : forall (vs : List Integer) (e : Imp.Arithmetic) (e' : Imp.Arithmetic) (s : Imp.State)
      (t : Imp.State) (h : Memory.Heap),
      Imp.Arithmetic.evaluate e s = Imp.Arithmetic.evaluate e' t
      -> Imp.Pointer.Assertion.LinkedList vs e s h
      -> Imp.Pointer.Assertion.LinkedList vs e' t h
  := Imp.Pointer.Assertion.Law.linkage.transfer.

Example language_all_delivers_imp_pointer_separation_reversal_derivability
  : forall (i : Nat0) (j : Nat0) (k : Nat0) (vs : List Integer),
      ~ (i = j) -> ~ (j = k) -> ~ (i = k)
      -> Imp.Pointer.Separation.Derivable
          (Imp.Pointer.Assertion.LinkedList vs (Imp.Arithmetic.Location i))
          (Imp.Pointer.reverse i j k)
          (Imp.Pointer.Assertion.LinkedList (List.reverse vs) (Imp.Arithmetic.Location j))
  := Imp.Pointer.Separation.Law.reversal.derivability.

Example language_all_delivers_imp_pointer_separation_reversal_validity
  : forall (i : Nat0) (j : Nat0) (k : Nat0) (vs : List Integer),
      ~ (i = j) -> ~ (j = k) -> ~ (i = k)
      -> ({{ Imp.Pointer.Assertion.LinkedList vs (Imp.Arithmetic.Location i) }}
            (Imp.Pointer.reverse i j k)
          {{ Imp.Pointer.Assertion.LinkedList (List.reverse vs)
              (Imp.Arithmetic.Location j) }})%imp_pointer
  := Imp.Pointer.Separation.Law.reversal.validity.

Example language_all_derives_imp_pointer_reverse
  : Imp.Pointer.Separation.Derivable
      (Imp.Pointer.Assertion.LinkedList (1%z :: 2%z :: [])%list (Imp.Arithmetic.Location 0%n0))
      (Imp.Pointer.reverse 0%n0 1%n0 2%n0)
      (Imp.Pointer.Assertion.LinkedList (2%z :: 1%z :: [])%list (Imp.Arithmetic.Location 1%n0)).
Proof.
  lemma n01 : ~ (0%n0 = 1%n0).
  {
    quod est absurdum.
  }
  lemma n12 : ~ (1%n0 = 2%n0).
  {
    quod est absurdum.
  }
  lemma n02 : ~ (0%n0 = 2%n0).
  {
    quod est absurdum.
  }
  let proof facto
    := Imp.Pointer.Separation.Law.reversal.derivability 0%n0 1%n0 2%n0
        (1%z :: 2%z :: [])%list &n01 &n12 &n02.
  ipso facto.
Qed.

Example language_all_delivers_lambda
  : Lambda
  := Lambda.Abstraction (Lambda.Abstraction (Lambda.Index 1%n0)).

Example language_all_parses_lambda_abstraction
  : \lambda<{ lambda . lambda . 1 0 }>
    = Lambda.Abstraction
        (Lambda.Abstraction (Lambda.Application (Lambda.Index 1%n0) (Lambda.Index 0%n0)))
  := Identity.reflexivity _.

Example language_all_parses_lambda_application
  : \lambda<{ 2 1 (lambda . 0 0) }>
    = Lambda.Application
        (Lambda.Application (Lambda.Index 2%n0) (Lambda.Index 1%n0))
        (Lambda.Abstraction (Lambda.Application (Lambda.Index 0%n0) (Lambda.Index 0%n0)))
  := Identity.reflexivity _.

Example language_all_computes_binding_de_bruijn_extend
  : Binding.De.Bruijn.extend 7%n0 (\identity) 0%n0 = 7%n0
    /\ Binding.De.Bruijn.extend 7%n0 (\identity) 3%n0 = 2%n0
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example language_all_computes_binding_de_bruijn_lift
  : Binding.De.Bruijn.lift (fun (n : Nat0) . Nat0.add n 5%n0) 0%n0 = 0%n0
    /\ Binding.De.Bruijn.lift (fun (n : Nat0) . Nat0.add n 5%n0) 3%n0 = 8%n0
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example language_all_computes_lambda_rename
  : Lambda.rename Nat0.increment
      (Lambda.Abstraction (Lambda.Application (Lambda.Index 0%n0) (Lambda.Index 1%n0)))
    = Lambda.Abstraction (Lambda.Application (Lambda.Index 0%n0) (Lambda.Index 2%n0))
  := Identity.reflexivity _.

Example language_all_computes_lambda_substitute_without_capture
  : Lambda.substitute (Binding.De.Bruijn.extend (Lambda.Index 0%n0) Lambda.Index)
      (Lambda.Abstraction (Lambda.Application (Lambda.Index 0%n0) (Lambda.Index 1%n0)))
    = Lambda.Abstraction (Lambda.Application (Lambda.Index 0%n0) (Lambda.Index 1%n0))
  := Identity.reflexivity _.

Example language_all_computes_lambda_substitute
  : Lambda.substitute (Binding.De.Bruijn.extend (Lambda.Index 7%n0) Lambda.Index)
      (Lambda.Abstraction (Lambda.Application (Lambda.Index 0%n0) (Lambda.Index 1%n0)))
    = Lambda.Abstraction (Lambda.Application (Lambda.Index 0%n0) (Lambda.Index 8%n0))
  := Identity.reflexivity _.

Example language_all_delivers_lambda_renaming_extensionality
  : forall (r : Nat0 -> Nat0) (r' : Nat0 -> Nat0),
      (forall (n : Nat0), r n = r' n)
      -> forall (t : Lambda), Lambda.rename r t = Lambda.rename r' t
  := Lambda.Law.renaming.extensionality.

Example language_all_delivers_lambda_renaming_identity
  : forall (t : Lambda), Lambda.rename (\identity) t = t
  := Lambda.Law.renaming.identity.

Example language_all_delivers_lambda_renaming_case_base
  : forall (r : Nat0 -> Nat0) (n : Nat0), Lambda.rename r (Lambda.Index n) = Lambda.Index (r n)
  := Lambda.Law.renaming.case.base.

Example language_all_delivers_lambda_renaming_case_recurrence_application
  : forall (r : Nat0 -> Nat0) (f : Lambda) (u : Lambda),
      Lambda.rename r (Lambda.Application f u)
      = Lambda.Application (Lambda.rename r f) (Lambda.rename r u)
  := Lambda.Law.renaming.case.recurrence.application.

Example language_all_delivers_lambda_renaming_case_recurrence_abstraction
  : forall (r : Nat0 -> Nat0) (b : Lambda),
      Lambda.rename r (Lambda.Abstraction b)
      = Lambda.Abstraction (Lambda.rename (Binding.De.Bruijn.lift r) b)
  := Lambda.Law.renaming.case.recurrence.abstraction.

Example language_all_delivers_lambda_substitution_case_base
  : forall (s : Nat0 -> Lambda) (n : Nat0), Lambda.substitute s (Lambda.Index n) = s n
  := Lambda.Law.substitution.case.base.

Example language_all_delivers_lambda_substitution_case_recurrence_application
  : forall (s : Nat0 -> Lambda) (f : Lambda) (u : Lambda),
      Lambda.substitute s (Lambda.Application f u)
      = Lambda.Application (Lambda.substitute s f) (Lambda.substitute s u)
  := Lambda.Law.substitution.case.recurrence.application.

Example language_all_delivers_lambda_substitution_case_recurrence_abstraction
  : forall (s : Nat0 -> Lambda) (b : Lambda),
      Lambda.substitute s (Lambda.Abstraction b)
      = Lambda.Abstraction (Lambda.substitute (Lambda.lift s) b)
  := Lambda.Law.substitution.case.recurrence.abstraction.

Example language_all_delivers_lambda_development_case_base
  : forall (n : Nat0), Lambda.develop (Lambda.Index n) = Lambda.Index n
  := Lambda.Law.development.case.base.

Example language_all_delivers_lambda_development_case_recurrence_abstraction
  : forall (b : Lambda), Lambda.develop (Lambda.Abstraction b) = Lambda.Abstraction (Lambda.develop b)
  := Lambda.Law.development.case.recurrence.abstraction.

Example language_all_delivers_lambda_development_case_recurrence_application
  : forall (f : Lambda) (u : Lambda),
      Lambda.develop (Lambda.Application f u)
      = match f with
        | Lambda.Abstraction b => Lambda.instantiate (Lambda.develop u) (Lambda.develop b)
        | _                    => Lambda.Application (Lambda.develop f) (Lambda.develop u)
        end
  := Lambda.Law.development.case.recurrence.application.

Example language_all_delivers_lambda_renaming_composition
  : forall (r : Nat0 -> Nat0) (r' : Nat0 -> Nat0) (t : Lambda),
      Lambda.rename r (Lambda.rename r' t) = Lambda.rename (r \compose r') t
  := Lambda.Law.renaming.composition.

Example language_all_delivers_lambda_renaming_composition_substitution
  : forall (r : Nat0 -> Nat0) (s : Nat0 -> Lambda) (t : Lambda),
      Lambda.rename r (Lambda.substitute s t)
      = Lambda.substitute (Lambda.rename r \compose s) t
  := Lambda.Law.renaming.composition.substitution.

Example language_all_delivers_lambda_substitution_extensionality
  : forall (s : Nat0 -> Lambda) (s' : Nat0 -> Lambda),
      (forall (n : Nat0), s n = s' n)
      -> forall (t : Lambda), Lambda.substitute s t = Lambda.substitute s' t
  := Lambda.Law.substitution.extensionality.

Example language_all_delivers_lambda_substitution_identity
  : forall (t : Lambda), Lambda.substitute Lambda.Index t = t
  := Lambda.Law.substitution.identity.

Example language_all_delivers_lambda_substitution_composition_renaming
  : forall (s : Nat0 -> Lambda) (r : Nat0 -> Nat0) (t : Lambda),
      Lambda.substitute s (Lambda.rename r t) = Lambda.substitute (s \compose r) t
  := Lambda.Law.substitution.composition.renaming.

Example language_all_delivers_lambda_substitution_composition
  : forall (s : Nat0 -> Lambda) (s' : Nat0 -> Lambda) (t : Lambda),
      Lambda.substitute s (Lambda.substitute s' t)
      = Lambda.substitute (Lambda.substitute s \compose s') t
  := Lambda.Law.substitution.composition.

Example language_all_computes_lambda_instantiate
  : Lambda.instantiate (Lambda.Index 7%n0)
      (Lambda.Abstraction (Lambda.Application (Lambda.Index 0%n0) (Lambda.Index 1%n0)))
    = Lambda.Abstraction (Lambda.Application (Lambda.Index 0%n0) (Lambda.Index 8%n0))
  := Identity.reflexivity _.

Example language_all_delivers_lambda_step
  : Lambda.Step
      (Lambda.Application (Lambda.Abstraction (Lambda.Index 0%n0)) (Lambda.Index 5%n0))
      (Lambda.Index 5%n0)
  := Lambda.Step.Contraction (Lambda.Index 0%n0) (Lambda.Index 5%n0).

Example language_all_computes_lambda_develop
  : Lambda.develop
      (Lambda.Application
        (Lambda.Abstraction (Lambda.Index 0%n0))
        (Lambda.Application (Lambda.Abstraction (Lambda.Index 0%n0)) (Lambda.Index 0%n0)))
    = Lambda.Index 0%n0
  := Identity.reflexivity _.

Example language_all_delivers_lambda_instantiation_renaming
  : forall (r : Nat0 -> Nat0) (u : Lambda) (b : Lambda),
      Lambda.rename r (Lambda.instantiate u b)
      = Lambda.instantiate (Lambda.rename r u) (Lambda.rename (Binding.De.Bruijn.lift r) b)
  := Lambda.Law.instantiation.renaming.

Example language_all_delivers_lambda_instantiation_substitution
  : forall (s : Nat0 -> Lambda) (u : Lambda) (b : Lambda),
      Lambda.substitute s (Lambda.instantiate u b)
      = Lambda.instantiate (Lambda.substitute s u) (Lambda.substitute (Lambda.lift s) b)
  := Lambda.Law.instantiation.substitution.

Example language_all_delivers_lambda_parallel_reflexivity
  : forall (t : Lambda), Lambda.Parallel t t
  := Lambda.Law.parallel.reflexivity.

Example language_all_delivers_lambda_parallel_inclusion
  : forall (t : Lambda) (u : Lambda), Lambda.Step t u -> Lambda.Parallel t u
  := Lambda.Law.parallel.inclusion.

Example language_all_delivers_lambda_parallel_renaming
  : forall (r : Nat0 -> Nat0) (t : Lambda) (t' : Lambda),
      Lambda.Parallel t t' -> Lambda.Parallel (Lambda.rename r t) (Lambda.rename r t')
  := Lambda.Law.parallel.renaming.

Example language_all_delivers_lambda_parallel_substitution
  : forall (s : Nat0 -> Lambda) (s' : Nat0 -> Lambda) (t : Lambda) (t' : Lambda),
      Lambda.Parallel t t' -> (forall (n : Nat0), Lambda.Parallel (s n) (s' n))
      -> Lambda.Parallel (Lambda.substitute s t) (Lambda.substitute s' t')
  := Lambda.Law.parallel.substitution.

Example language_all_delivers_lambda_parallel_triangle
  : forall (t : Lambda) (u : Lambda), Lambda.Parallel t u -> Lambda.Parallel u (Lambda.develop t)
  := Lambda.Law.parallel.triangle.

Example language_all_delivers_lambda_parallel_diamond
  : forall (t : Lambda) (u : Lambda) (v : Lambda),
      Lambda.Parallel t u -> Lambda.Parallel t v
      -> forsome (w : Lambda), Lambda.Parallel u w /\ Lambda.Parallel v w
  := Lambda.Law.parallel.diamond.

Example language_all_delivers_lambda_reduction_reflexivity
  : forall (t : Lambda), Lambda.Proposition.Reduction t t
  := Lambda.Law.reduction.reflexivity.

Example language_all_delivers_lambda_reduction_inclusion
  : forall (t : Lambda) (u : Lambda), Lambda.Step t u -> Lambda.Proposition.Reduction t u
  := Lambda.Law.reduction.inclusion.

Example language_all_delivers_lambda_reduction_transitivity
  : forall (t : Lambda) (u : Lambda) (v : Lambda),
      Lambda.Proposition.Reduction t u -> Lambda.Proposition.Reduction u v -> Lambda.Proposition.Reduction t v
  := Lambda.Law.reduction.transitivity.

Example language_all_delivers_lambda_reduction_congruence_application
  : forall (f : Lambda) (f' : Lambda) (u : Lambda) (u' : Lambda),
      Lambda.Proposition.Reduction f f' -> Lambda.Proposition.Reduction u u'
      -> Lambda.Proposition.Reduction (Lambda.Application f u) (Lambda.Application f' u')
  := Lambda.Law.reduction.congruence.application.

Example language_all_delivers_lambda_reduction_congruence_abstraction
  : forall (b : Lambda) (b' : Lambda),
      Lambda.Proposition.Reduction b b' -> Lambda.Proposition.Reduction (Lambda.Abstraction b) (Lambda.Abstraction b')
  := Lambda.Law.reduction.congruence.abstraction.

Example language_all_delivers_lambda_reduction_parallel
  : forall (t : Lambda) (u : Lambda), Lambda.Parallel t u -> Lambda.Proposition.Reduction t u
  := Lambda.Law.reduction.parallel.

Example language_all_delivers_lambda_reduction_confluence
  : forall (t : Lambda) (u : Lambda) (v : Lambda),
      Lambda.Proposition.Reduction t u -> Lambda.Proposition.Reduction t v
      -> forsome (w : Lambda), Lambda.Proposition.Reduction u w /\ Lambda.Proposition.Reduction v w
  := Lambda.Law.reduction.confluence.

Example language_all_delivers_lambda_simple
  : Lambda.Simple
  := Lambda.Simple.Arrow (Lambda.Simple.Base 0%n0) (Lambda.Simple.Base 0%n0).

Example language_all_parses_lambda_simple_arrow
  : \simple<{ (0 -> 1) -> 0 -> 1 }>
    = Lambda.Simple.Arrow
        (Lambda.Simple.Arrow (Lambda.Simple.Base 0%n0) (Lambda.Simple.Base 1%n0))
        (Lambda.Simple.Arrow (Lambda.Simple.Base 0%n0) (Lambda.Simple.Base 1%n0))
  := Identity.reflexivity _.

Example language_all_delivers_lambda_simple_arrow_left_acyclicity
  : forall (a : Lambda.Simple) (b : Lambda.Simple), ~ (Lambda.Simple.Arrow a b = a)
  := Lambda.Simple.Law.arrow.left.acyclicity.

Example language_all_delivers_lambda_simple_typing
  : Lambda.Simple.Typing (fun (n : Nat0) . None)
      (Lambda.Abstraction
        (Lambda.Abstraction (Lambda.Application (Lambda.Index 1%n0) (Lambda.Index 0%n0))))
      (Lambda.Simple.Arrow
        (Lambda.Simple.Arrow (Lambda.Simple.Base 0%n0) (Lambda.Simple.Base 0%n0))
        (Lambda.Simple.Arrow (Lambda.Simple.Base 0%n0) (Lambda.Simple.Base 0%n0)))
  := Lambda.Simple.Typing.Abstraction _ _ _ _
      (Lambda.Simple.Typing.Abstraction _ _ _ _
        (Lambda.Simple.Typing.Application _ _ _ _ _
          (Lambda.Simple.Typing.Index _ 1%n0 _ (Identity.reflexivity _))
          (Lambda.Simple.Typing.Index _ 0%n0 _ (Identity.reflexivity _)))).

Example language_all_delivers_lambda_simple_typing_renaming
  : forall (r : Nat0 -> Nat0) (c : Lambda.Simple.Context) (d : Lambda.Simple.Context)
      (t : Lambda) (a : Lambda.Simple),
      (forall (n : Nat0) (b : Lambda.Simple), c n = Some b -> d (r n) = Some b)
      -> Lambda.Simple.Typing c t a -> Lambda.Simple.Typing d (Lambda.rename r t) a
  := Lambda.Simple.Law.typing.renaming.

Example language_all_delivers_lambda_simple_typing_weakening
  : forall (c : Lambda.Simple.Context) (t : Lambda) (a : Lambda.Simple) (b : Lambda.Simple),
      Lambda.Simple.Typing c t a
      -> Lambda.Simple.Typing
          (Binding.De.Bruijn.extend (Some b) c) (Lambda.rename Nat0.increment t) a
  := Lambda.Simple.Law.typing.weakening.

Example language_all_delivers_lambda_simple_typing_substitution
  : forall (s : Nat0 -> Lambda) (c : Lambda.Simple.Context) (d : Lambda.Simple.Context)
      (t : Lambda) (a : Lambda.Simple),
      (forall (n : Nat0) (b : Lambda.Simple), c n = Some b -> Lambda.Simple.Typing d (s n) b)
      -> Lambda.Simple.Typing c t a -> Lambda.Simple.Typing d (Lambda.substitute s t) a
  := Lambda.Simple.Law.typing.substitution.

Example language_all_delivers_lambda_simple_typing_instantiation
  : forall (c : Lambda.Simple.Context) (t : Lambda) (u : Lambda)
      (a : Lambda.Simple) (b : Lambda.Simple),
      Lambda.Simple.Typing (Binding.De.Bruijn.extend (Some a) c) t b
      -> Lambda.Simple.Typing c u a -> Lambda.Simple.Typing c (Lambda.instantiate u t) b
  := Lambda.Simple.Law.typing.instantiation.

Example language_all_delivers_lambda_simple_typing_preservation_step
  : forall (c : Lambda.Simple.Context) (t : Lambda) (u : Lambda) (a : Lambda.Simple),
      Lambda.Simple.Typing c t a -> Lambda.Step t u -> Lambda.Simple.Typing c u a
  := Lambda.Simple.Law.typing.preservation.step.

Example language_all_delivers_lambda_simple_typing_preservation_reduction
  : forall (c : Lambda.Simple.Context) (t : Lambda) (u : Lambda) (a : Lambda.Simple),
      Lambda.Simple.Typing c t a -> Lambda.Proposition.Reduction t u -> Lambda.Simple.Typing c u a
  := Lambda.Simple.Law.typing.preservation.reduction.

Example language_all_delivers_lambda_simple_typing_progress
  : forall (t : Lambda) (a : Lambda.Simple),
      Lambda.Simple.Typing (fun (n : Nat0) . None) t a
      -> (forsome (b : Lambda), t = Lambda.Abstraction b)
        \/ (forsome (u : Lambda), Lambda.Step t u)
  := Lambda.Simple.Law.typing.progress.

Example language_all_delivers_lambda_simple_typing_self_application_untypability
  : forall (c : Lambda.Simple.Context) (a : Lambda.Simple),
      ~ Lambda.Simple.Typing c
          (Lambda.Abstraction (Lambda.Application (Lambda.Index 0%n0) (Lambda.Index 0%n0)))
          a
  := Lambda.Simple.Law.typing.self.application.untypability.

Example language_all_delivers_lambda_proposition_neutral
  : Lambda.Proposition.Neutral (Lambda.Application (Lambda.Index 0%n0) (Lambda.Index 1%n0))
  := \verum.

Example language_all_delivers_lambda_step_renaming
  : forall (r : Nat0 -> Nat0) (t : Lambda) (u : Lambda),
      Lambda.Step t u -> Lambda.Step (Lambda.rename r t) (Lambda.rename r u)
  := Lambda.Law.step.renaming.

Example language_all_delivers_lambda_step_substitution
  : forall (s : Nat0 -> Lambda) (t : Lambda) (u : Lambda),
      Lambda.Step t u -> Lambda.Step (Lambda.substitute s t) (Lambda.substitute s u)
  := Lambda.Law.step.substitution.

Example language_all_computes_lambda_simple_proposition_reducible
  : Lambda.Simple.Proposition.Reducible (Lambda.Simple.Base 0%n0) (Lambda.Index 0%n0)
    = Lambda.Normalizing.Proposition.Strong (Lambda.Index 0%n0)
  := Identity.reflexivity _.

Example language_all_delivers_lambda_simple_reducibility_step
  : forall (a : Lambda.Simple) (t : Lambda) (u : Lambda),
      Lambda.Simple.Proposition.Reducible a t -> Lambda.Step t u -> Lambda.Simple.Proposition.Reducible a u
  := Lambda.Simple.Law.reducibility.step.

Example language_all_delivers_lambda_simple_reducibility_normalization
  : forall (a : Lambda.Simple) (t : Lambda),
      Lambda.Simple.Proposition.Reducible a t -> Lambda.Normalizing.Proposition.Strong t
  := Lambda.Simple.Law.reducibility.normalization.

Example language_all_delivers_lambda_simple_reducibility_neutrality
  : forall (a : Lambda.Simple) (t : Lambda),
      Lambda.Proposition.Neutral t
      -> (forall (u : Lambda), Lambda.Step t u -> Lambda.Simple.Proposition.Reducible a u)
      -> Lambda.Simple.Proposition.Reducible a t
  := Lambda.Simple.Law.reducibility.neutrality.

Example language_all_delivers_lambda_simple_typing_normalization_strong
  : forall (c : Lambda.Simple.Context) (t : Lambda) (a : Lambda.Simple),
      Lambda.Simple.Typing c t a -> Lambda.Normalizing.Proposition.Strong t
  := Lambda.Simple.Law.typing.normalization.strong.

Example language_all_delivers_lambda_normalizing_proposition_strong
  : Lambda.Normalizing.Proposition.Strong (Lambda.Abstraction (Lambda.Index 0%n0))
  := Lambda.Simple.Law.typing.normalization.strong (fun (n : Nat0) . None) _ _
      (Lambda.Simple.Typing.Abstraction _ _ (Lambda.Simple.Base 0%n0) _
        (Lambda.Simple.Typing.Index _ 0%n0 _ (Identity.reflexivity _))).

Example language_all_delivers_pointer_sections
  : forall (p : Imp.Pointer.Assertion) (q : Imp.Pointer.Assertion) (e : Imp.Arithmetic)
      (es : List.Plus Imp.Arithmetic),
      (( ** )%imp_pointer p q = (p ** q)%imp_pointer)
      /\ ((|->)%imp_pointer e es = (e |-> es)%imp_pointer)
  := fun (p : Imp.Pointer.Assertion) (q : Imp.Pointer.Assertion) (e : Imp.Arithmetic)
      (es : List.Plus Imp.Arithmetic) . Identity.reflexivity _ \conj Identity.reflexivity _.
