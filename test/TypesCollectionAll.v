(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* The countdown iterator below proves its own [wf], which no collection needs. *)
From Principia Require Import Relation.Accessible.
From Principia Require Import Relation.Equivalence.
From Principia Require Import Relation.Lattice.
From Principia Require Import Types.Collection.All.

Example types_collection_all_delivers
  : forall (A : Type) (a : A), List A
  := fun (A : Type) (a : A) . (a :: [])%list.

Example types_collection_all_delivers_operations
  : forall (A : Type) (l : List A), List A
  := fun (A : Type) (l : List A) . (l ++ List.Nil)%list.

Example types_collection_all_delivers_sized
  : forall (A : Type) (l : List A), Nat0.Fast
  := fun (A : Type) (l : List A) . Sized.cardinality l.

Example types_collection_all_delivers_container
  : forall (A : Type) (a : A), Prop
  := fun (A : Type) (a : A) . Container.Contains a (a :: [])%list.

Example types_collection_all_delivers_list_plus
  : forall (A : Type) (a : A), List+ A
  := fun (A : Type) (a : A) . List.Plus.Cons a (List.Plus.One a).

Example types_collection_all_delivers_list_plus_head
  : forall (A : Type) (x : List+ A), A
  := fun (A : Type) (x : List+ A) . List.Plus.head x.

Example types_collection_all_delivers_list_plus_last
  : forall (A : Type) (x : List+ A), A
  := fun (A : Type) (x : List+ A) . List.Plus.last x.

Example types_collection_all_delivers_list_plus_length
  : forall (A : Type) (x : List+ A), Nat.Fast
  := fun (A : Type) (x : List+ A) . List.Plus.length x.

Example types_collection_all_delivers_list_plus_convert_into_list
  : forall (A : Type) (x : List+ A), List A
  := fun (A : Type) (x : List+ A) . List.Plus.convert.into.list x.

Example types_collection_all_delivers_list_plus_notations
  : forall (A : Type) (a : A) (x : List+ A), List+ A
  := fun (A : Type) (a : A) (x : List+ A) .
      ((a :: x) ++ [a])%list_plus.

Example types_collection_all_delivers_list_plus_sized
  : forall (A : Type) (x : List+ A), Nat0.Fast
  := fun (A : Type) (x : List+ A) . Sized.cardinality x.

Example types_collection_all_delivers_list_plus_container
  : forall (A : Type) (a : A), Prop
  := fun (A : Type) (a : A) . Container.Contains a (List.Plus.One a).

Example types_collection_all_delivers_list_plus_functor
  : forall (A : Type) (x : List+ A), List+ A
  := fun (A : Type) (x : List+ A) . Functor.map (fun (a : A) . a) x.

Example types_collection_all_delivers_list_plus_extrema
  : forall (A : Type) (le : A -> A -> Bool) (x : List+ A), A
  := fun (A : Type) (le : A -> A -> Bool) (x : List+ A) .
      List.Plus.maximum le [List.Plus.minimum le x]%list_plus.

Example types_collection_all_delivers_list_plus_conversion
  : forall (A : Type) (le : A -> A -> Bool) (x : List+ A),
      List.maximum le (List.Plus.convert.into.list x)
      = Some (List.Plus.maximum le x)
  := @List.Plus.Law.conversion.maximum.

Example types_collection_all_delivers_list_heterogeneous
  : List.Heterogeneous (Nat0 :: Bool :: [])%list
  := (Nat0.Zero :: Bool.true :: [])%list_heterogeneous.

Example types_collection_all_delivers_list_heterogeneous_convert_from_product
  : List.Heterogeneous (Nat0 :: Bool :: [])%list
  := List.Heterogeneous.convert.from.product (Product.introduction Nat0.Zero Bool.true).

Example types_collection_all_delivers_list_heterogeneous_get
  : forall (types : List Type) (x : List.Heterogeneous types) (i : Nat0),
      Option (List.Heterogeneous.Element types i)
  := @List.Heterogeneous.get.

Example types_collection_all_delivers_list_heterogeneous_concat
  : forall (types1 : List Type) (types2 : List Type),
      List.Heterogeneous types1 -> List.Heterogeneous types2
      -> List.Heterogeneous (types1 ++ types2)%list
  := @List.Heterogeneous.concat.

Example types_collection_all_delivers_list_heterogeneous_conversion
  : forall (A : Type) (B : Type) (p : Product.T A B),
      List.Heterogeneous.convert.into.product (List.Heterogeneous.convert.from.product p) = p
  := @List.Heterogeneous.Law.conversion.product.retraction.

Example types_collection_all_delivers_list_heterogeneous_boundary
  : forall (types : List Type) (x : List.Heterogeneous types),
      List.Heterogeneous.get x (Nat0.Fast.convert.into.nat0 (List.length types)) = None
  := @List.Heterogeneous.Law.retrieval.boundary.

Example types_collection_all_delivers_list_heterogeneous_splitting
  : forall (types1 : List Type) (types2 : List Type)
      (x : List.Heterogeneous types1) (y : List.Heterogeneous types2),
      List.Heterogeneous.split (List.Heterogeneous.concat x y) = Product.introduction x y
  := @List.Heterogeneous.Law.splitting.inversion.concatenation.

Example types_collection_all_delivers_list_heterogeneous_concatenation
  : forall (types1 : List Type) (types2 : List Type)
      (z : List.Heterogeneous (types1 ++ types2)%list),
      List.Heterogeneous.concat
        (Product.first (List.Heterogeneous.split z)) (Product.second (List.Heterogeneous.split z))
      = z
  := @List.Heterogeneous.Law.concatenation.inversion.splitting.

Example types_collection_all_delivers_list_fixed
  : List.Fixed (Nat0.Positive (Nat.Successor Nat.One)) Nat0
  := (Nat0.Zero :: Nat0.Zero :: [])%list_heterogeneous.

Example types_collection_all_delivers_list_fixed_get
  : forall (n : Nat0) (A : Type), List.Fixed n A -> Nat0.Fast -> Option A
  := @List.Fixed.get.

Example types_collection_all_delivers_list_fixed_conversion
  : forall (n : Nat0) (A : Type) (x : List.Fixed n A),
      List.Fixed.convert.from.list n (List.Fixed.convert.into.list x) = Some x
  := @List.Fixed.Law.conversion.list.retraction.

Example types_collection_all_delivers_list_fixed_length
  : forall (n : Nat0) (A : Type) (x : List.Fixed n A),
      List.length (List.Fixed.convert.into.list x) = Nat0.Fast.convert.from.nat0 n
  := @List.Fixed.Law.conversion.list.length.

Example types_collection_all_delivers_list_fixed_naturality
  : forall (n : Nat0) (A : Type) (B : Type) (f : A -> B) (x : List.Fixed n A),
      List.Fixed.convert.into.list (List.Fixed.map f x)
      = List.map f (List.Fixed.convert.into.list x)
  := @List.Fixed.Law.conversion.list.naturality.

Example types_collection_all_delivers_list_fixed_sized
  : forall (n : Nat0) (A : Type), List.Fixed n A -> Nat0.Fast
  := fun (n : Nat0) (A : Type) (x : List.Fixed n A) . Sized.cardinality x.

Example types_collection_all_delivers_list_fixed_container
  : forall (n : Nat0) (A : Type), A -> List.Fixed n A -> Prop
  := fun (n : Nat0) (A : Type) (a : A) (x : List.Fixed n A) . Container.Contains a x.

Example types_collection_all_delivers_list_fixed_functor
  : forall (n : Nat0) (A : Type), List.Fixed n A -> List.Fixed n A
  := fun (n : Nat0) (A : Type) (x : List.Fixed n A) . Functor.map (fun (a : A) . a) x.

Example types_collection_all_delivers_list_indexing_left
  : forall (A : Type) (l1 : List A) (l2 : List A) (i : Nat0.Fast),
      (i < List.length l1)%nat0_fast -> List.nth (l1 ++ l2)%list i = List.nth l1 i
  := @List.Law.indexing.left.invariance.

Example types_collection_all_delivers_list_indexing_right
  : forall (A : Type) (l1 : List A) (l2 : List A) (i : Nat0.Fast),
      List.nth (l1 ++ l2)%list (List.length l1 + i)%nat0_fast = List.nth l2 i
  := @List.Law.indexing.right.translation.

Example types_collection_all_delivers_list_taking_identity
  : forall (A : Type) (l : List A), List.take (List.length l) l = l
  := @List.Law.taking.identity.

Example types_collection_all_delivers_list_dropping_identity
  : forall (A : Type) (l : List A), List.drop Nat0.Fast.Zero l = l
  := @List.Law.dropping.identity.

Example types_collection_all_computes_list_length
  : List.length (7%n0 :: 8%n0 :: 9%n0 :: [])%list = 3%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_collection_all_computes_list_nth
  : List.nth (7%n0 :: 8%n0 :: 9%n0 :: [])%list 2%nat0_fast_decimal = Some 9%n0
    /\ List.nth (7%n0 :: 8%n0 :: 9%n0 :: [])%list 3%nat0_fast_decimal = None
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_collection_all_computes_list_split_at
  : List.split.at' 2%nat0_fast_decimal (7%n0 :: 8%n0 :: 9%n0 :: [])%list
    = Product.introduction (7%n0 :: 8%n0 :: [])%list (9%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_list_replicate
  : List.replicate 5%nat0_fast_decimal Bool.true
    = (Bool.true :: Bool.true :: Bool.true :: Bool.true :: Bool.true :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_list_replication_specification
  : forall {A : Type} (q : Nat.Fast) (a : A),
      List.replicate (Nat0.Fast.Positive q) a
      = List.replicate.nat (Nat.Fast.convert.into.nat q) a
  := @List.Law.replication.specification.

Example types_collection_all_computes_list_range_inclusive
  : List.range.inclusive 3%nat0_fast_decimal 6%nat0_fast_decimal
    = (3%nat0_fast_decimal :: 4%nat0_fast_decimal :: 5%nat0_fast_decimal
        :: 6%nat0_fast_decimal :: [])%list
    /\ List.range.inclusive 6%nat0_fast_decimal 3%nat0_fast_decimal = []%list
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_collection_all_delivers_list_cons_injectivity
  : forall (A : Type) (a : A) (b : A) (l : List A) (m : List A),
      (a :: l)%list = (b :: m)%list -> a = b /\ l = m
  := @List.Law.cons.injectivity.

Example types_collection_all_delivers_list_concatenation_suffix_transitivity
  : forall (A : Type) (l : List A) (m : List A) (r : List A),
      (forsome (p : List A), l = (p ++ m)%list) -> (forsome (q : List A), m = (q ++ r)%list) ->
      forsome (s : List A), l = (s ++ r)%list
  := @List.Law.concatenation.suffix.transitivity.

Example types_collection_all_delivers_list_concatenation_suffix_descent
  : forall (A : Type) (a : A) (l : List A) (b : A) (r : List A),
      (forsome (q : List A), (a :: l)%list = (q ++ b :: r)%list) ->
      forsome (q' : List A), l = (q' ++ r)%list
  := @List.Law.concatenation.suffix.descent.

Example types_collection_all_delivers_list_comparison_specification
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop),
      Ordered compare lt ->
      forall (l : List A) (m : List A),
        (List.compare compare l m = Comparison.Less <-> List.LessThan compare l m)
        /\ (List.compare compare l m = Comparison.Equal <-> l = m)
  := @List.Law.comparison.specification.

Example types_collection_all_delivers_list_comparison_antisymmetry
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop),
      Ordered compare lt ->
      forall (l : List A) (m : List A),
        List.compare compare l m = Comparison.transpose (List.compare compare m l)
  := @List.Law.comparison.antisymmetry.

Example types_collection_all_delivers_list_comparison_transitivity
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop),
      Ordered compare lt ->
      forall (l : List A) (m : List A) (n : List A),
        List.LessThan compare l m -> List.LessThan compare m n -> List.LessThan compare l n
  := @List.Law.comparison.transitivity.

Example types_collection_all_delivers_tree_binary
  : forall (A : Type) (a : A), Tree.Binary A
  := fun (A : Type) (a : A) . Tree.Binary.Node Tree.Binary.Leaf a Tree.Binary.Leaf.

Example types_collection_all_delivers_tree_binary_induction
  : forall (A : Type) (P : Tree.Binary A -> Prop),
      P Tree.Binary.Leaf ->
      (forall (l : Tree.Binary A), P l ->
        forall (a : A) (r : Tree.Binary A), P r -> P (Tree.Binary.Node l a r)) ->
      (forall (t : Tree.Binary A), P t)
  := Tree.Binary.induction.

Example types_collection_all_computes_tree_binary_size
  : forall (A : Type) (a : A) (b : A) (c : A),
      Tree.Binary.size
        (Tree.Binary.Node
          (Tree.Binary.Node Tree.Binary.Leaf a Tree.Binary.Leaf)
          b
          (Tree.Binary.Node Tree.Binary.Leaf c Tree.Binary.Leaf))
      = 3%nat0_fast_decimal
  := fun (A : Type) (a : A) (b : A) (c : A) . Identity.reflexivity _.

Example types_collection_all_computes_tree_binary_height
  : forall (A : Type) (a : A) (b : A) (c : A),
      Tree.Binary.height
        (Tree.Binary.Node
          (Tree.Binary.Node Tree.Binary.Leaf a Tree.Binary.Leaf)
          b
          (Tree.Binary.Node Tree.Binary.Leaf c Tree.Binary.Leaf))
      = 2%nat0_fast_decimal
  := fun (A : Type) (a : A) (b : A) (c : A) . Identity.reflexivity _.

Example types_collection_all_computes_tree_binary_convert_into_list
  : forall (A : Type) (a : A) (b : A) (c : A),
      Tree.Binary.convert.into.list
        (Tree.Binary.Node
          (Tree.Binary.Node Tree.Binary.Leaf a Tree.Binary.Leaf)
          b
          (Tree.Binary.Node Tree.Binary.Leaf c Tree.Binary.Leaf))
      = (a :: b :: c :: [])%list
  := fun (A : Type) (a : A) (b : A) (c : A) . Identity.reflexivity _.

Example types_collection_all_computes_tree_binary_mirror
  : forall (A : Type) (a : A) (b : A),
      Tree.Binary.mirror
        (Tree.Binary.Node (Tree.Binary.Node Tree.Binary.Leaf a Tree.Binary.Leaf) b Tree.Binary.Leaf)
      = Tree.Binary.Node Tree.Binary.Leaf b (Tree.Binary.Node Tree.Binary.Leaf a Tree.Binary.Leaf)
  := fun (A : Type) (a : A) (b : A) . Identity.reflexivity _.

Example types_collection_all_delivers_tree_binary_contains
  : forall (A : Type) (a : A) (t : Tree.Binary A), Prop
  := fun (A : Type) (a : A) (t : Tree.Binary A) . Tree.Binary.Contains a t.

Example types_collection_all_delivers_tree_binary_quantifiers
  : forall (A : Type) (P : A -> Prop) (t : Tree.Binary A), Prop
  := fun (A : Type) (P : A -> Prop) (t : Tree.Binary A) .
      Tree.Binary.All P t /\ Tree.Binary.Any P t.

Example types_collection_all_delivers_tree_binary_sized
  : forall (A : Type) (t : Tree.Binary A), Nat0.Fast
  := fun (A : Type) (t : Tree.Binary A) . Sized.cardinality t.

Example types_collection_all_delivers_tree_binary_container
  : forall (A : Type) (a : A), Prop
  := fun (A : Type) (a : A) .
      Container.Contains a (Tree.Binary.Node Tree.Binary.Leaf a Tree.Binary.Leaf).

Example types_collection_all_computes_tree_binary_iterable
  : List.convert.from.iterator
      (Iterable.seed
        (Tree.Binary.Node (Tree.Binary.Node Tree.Binary.Leaf 1%n0 Tree.Binary.Leaf) 2%n0
          (Tree.Binary.Node Tree.Binary.Leaf 3%n0 Tree.Binary.Leaf)))
    = (1%n0 :: 2%n0 :: 3%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_tree_binary_iteration_specification
  : forall (A : Type) (t : Tree.Binary A),
      List.convert.from.iterator (Iterable.seed t) = Tree.Binary.convert.into.list t
  := @Tree.Binary.Law.iteration.specification.

Example types_collection_all_delivers_tree_binary_functor
  : forall (A : Type) (t : Tree.Binary A), Tree.Binary A
  := fun (A : Type) (t : Tree.Binary A) . Functor.map (fun (a : A) . a) t.

Example types_collection_all_delivers_tree_binary_mapping_identity
  : forall (A : Type) (t : Tree.Binary A), Tree.Binary.map (fun (a : A) . a) t = t
  := Tree.Binary.Law.mapping.identity.

Example types_collection_all_delivers_tree_binary_mapping_composition
  : forall (A : Type) (B : Type) (C : Type) (f : A -> B) (g : B -> C)
      (t : Tree.Binary A),
      Tree.Binary.map g (Tree.Binary.map f t) = Tree.Binary.map (fun (a : A) . g (f a)) t
  := Tree.Binary.Law.mapping.composition.

Example types_collection_all_delivers_tree_binary_mapping_preservation_size
  : forall (A : Type) (B : Type) (f : A -> B) (t : Tree.Binary A),
      Tree.Binary.size (Tree.Binary.map f t) = Tree.Binary.size t
  := @Tree.Binary.Law.mapping.preservation.size.

Example types_collection_all_delivers_tree_binary_conversion_size
  : forall (A : Type) (t : Tree.Binary A),
      List.length (Tree.Binary.convert.into.list t) = Tree.Binary.size t
  := @Tree.Binary.Law.conversion.size.

Example types_collection_all_delivers_tree_binary_conversion_mapping
  : forall (A : Type) (B : Type) (f : A -> B) (t : Tree.Binary A),
      Tree.Binary.convert.into.list (Tree.Binary.map f t) = List.map f (Tree.Binary.convert.into.list t)
  := @Tree.Binary.Law.conversion.mapping.

Example types_collection_all_delivers_tree_binary_height_bound
  : forall (A : Type) (t : Tree.Binary A), (Tree.Binary.height t <= Tree.Binary.size t)%nat0_fast
  := @Tree.Binary.Law.height.bound.

Example types_collection_all_delivers_tree_binary_mapping_preservation_height
  : forall (A : Type) (B : Type) (f : A -> B) (t : Tree.Binary A),
      Tree.Binary.height (Tree.Binary.map f t) = Tree.Binary.height t
  := @Tree.Binary.Law.mapping.preservation.height.

Example types_collection_all_delivers_tree_binary_mapping_preservation_membership
  : forall (A : Type) (B : Type) (f : A -> B) (a : A) (t : Tree.Binary A),
      Tree.Binary.Contains a t -> Tree.Binary.Contains (f a) (Tree.Binary.map f t)
  := @Tree.Binary.Law.mapping.preservation.membership.

Example types_collection_all_delivers_tree_binary_mirroring_involution
  : forall (A : Type) (t : Tree.Binary A), Tree.Binary.mirror (Tree.Binary.mirror t) = t
  := @Tree.Binary.Law.mirroring.involution.

Example types_collection_all_delivers_tree_binary_mirroring_preservation_size
  : forall (A : Type) (t : Tree.Binary A),
      Tree.Binary.size (Tree.Binary.mirror t) = Tree.Binary.size t
  := @Tree.Binary.Law.mirroring.preservation.size.

Example types_collection_all_delivers_tree_binary_mirroring_preservation_height
  : forall (A : Type) (t : Tree.Binary A),
      Tree.Binary.height (Tree.Binary.mirror t) = Tree.Binary.height t
  := @Tree.Binary.Law.mirroring.preservation.height.

Example types_collection_all_delivers_tree_binary_mirroring_preservation_membership
  : forall (A : Type) (a : A) (t : Tree.Binary A),
      Tree.Binary.Contains a (Tree.Binary.mirror t) <-> Tree.Binary.Contains a t
  := @Tree.Binary.Law.mirroring.preservation.membership.

Example types_collection_all_delivers_tree_binary_conversion_mirroring
  : forall (A : Type) (t : Tree.Binary A),
      Tree.Binary.convert.into.list (Tree.Binary.mirror t) = List.reverse (Tree.Binary.convert.into.list t)
  := @Tree.Binary.Law.conversion.mirroring.

Example types_collection_all_delivers_tree_binary_conversion_membership
  : forall (A : Type) (a : A) (t : Tree.Binary A),
      Tree.Binary.Contains a t <-> List.Contains a (Tree.Binary.convert.into.list t)
  := @Tree.Binary.Law.conversion.membership.

Example types_collection_all_delivers_tree_binary_conversion_all
  : forall (A : Type) (P : A -> Prop) (t : Tree.Binary A),
      Tree.Binary.All P t <-> List.All P (Tree.Binary.convert.into.list t)
  := @Tree.Binary.Law.conversion.all.

Example types_collection_all_delivers_tree_binary_conversion_any
  : forall (A : Type) (P : A -> Prop) (t : Tree.Binary A),
      Tree.Binary.Any P t <-> List.Any P (Tree.Binary.convert.into.list t)
  := @Tree.Binary.Law.conversion.any.

Example types_collection_all_delivers_tree_binary_quantification_all_specification
  : forall (A : Type) (P : A -> Prop) (t : Tree.Binary A),
      Tree.Binary.All P t <-> (forall (a : A), Tree.Binary.Contains a t -> P a)
  := @Tree.Binary.Law.quantification.all.specification.

Example types_collection_all_delivers_tree_binary_quantification_any_specification
  : forall (A : Type) (P : A -> Prop) (t : Tree.Binary A),
      Tree.Binary.Any P t <-> (forsome (a : A), Tree.Binary.Contains a t /\ P a)
  := @Tree.Binary.Law.quantification.any.specification.

Example types_collection_all_computes_tree_binary_all
  : Tree.Binary.all (Nat0.less_than_or_equal_to 2%n0)
      (Tree.Binary.Node
        (Tree.Binary.Node Tree.Binary.Leaf 2%n0 Tree.Binary.Leaf)
        5%n0
        (Tree.Binary.Node Tree.Binary.Leaf 8%n0 Tree.Binary.Leaf))
    = true
    /\ Tree.Binary.all (Nat0.less_than_or_equal_to 3%n0)
        (Tree.Binary.Node
          (Tree.Binary.Node Tree.Binary.Leaf 2%n0 Tree.Binary.Leaf)
          5%n0
          (Tree.Binary.Node Tree.Binary.Leaf 8%n0 Tree.Binary.Leaf))
        = false
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_collection_all_delivers_tree_binary_quantification_all_reflection
  : forall (A : Type) (p : A -> Bool) (t : Tree.Binary A),
      Assert (Tree.Binary.all p t) <-> Tree.Binary.All (fun (a : A) . Assert (p a)) t
  := @Tree.Binary.Law.quantification.all.reflection.

Example types_collection_all_delivers_tree_bst_ordered
  : forall (A : Type) (lt : A -> A -> Prop) (t : Tree.Binary A), Prop
  := fun (A : Type) (lt : A -> A -> Prop) (t : Tree.Binary A) . Tree.Bst.Ordered lt t.

Example types_collection_all_computes_tree_bst_test_member
  : Tree.Bst.test.member Nat0.compare 8%n0
      (Tree.Binary.Node
        (Tree.Binary.Node Tree.Binary.Leaf 2%n0 Tree.Binary.Leaf)
        5%n0
        (Tree.Binary.Node Tree.Binary.Leaf 8%n0 Tree.Binary.Leaf))
    = true
    /\ Tree.Bst.test.member Nat0.compare 3%n0
        (Tree.Binary.Node
          (Tree.Binary.Node Tree.Binary.Leaf 2%n0 Tree.Binary.Leaf)
          5%n0
          (Tree.Binary.Node Tree.Binary.Leaf 8%n0 Tree.Binary.Leaf))
        = false
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_collection_all_delivers_tree_bst_search_specification
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop),
      Ordered compare lt ->
      forall (a : A) (t : Tree.Binary A),
        Tree.Bst.Ordered lt t -> (Tree.Bst.test.member compare a t = true <-> Tree.Binary.Contains a t)
  := @Tree.Bst.Law.search.specification.

Example types_collection_all_computes_tree_bst_test_ordered
  : Tree.Bst.test.ordered Nat0.compare
      (Tree.Binary.Node
        (Tree.Binary.Node Tree.Binary.Leaf 2%n0 Tree.Binary.Leaf)
        5%n0
        (Tree.Binary.Node Tree.Binary.Leaf 8%n0 Tree.Binary.Leaf))
    = true
    /\ Tree.Bst.test.ordered Nat0.compare
        (Tree.Binary.Node
          (Tree.Binary.Node Tree.Binary.Leaf 8%n0 Tree.Binary.Leaf)
          5%n0
          (Tree.Binary.Node Tree.Binary.Leaf 2%n0 Tree.Binary.Leaf))
        = false
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_collection_all_delivers_tree_bst_order_reflection
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop),
      Ordered compare lt ->
      forall (t : Tree.Binary A), Assert (Tree.Bst.test.ordered compare t) <-> Tree.Bst.Ordered lt t
  := @Tree.Bst.Law.order.reflection.

Example types_collection_all_delivers_tree_bst_order_sortedness
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop),
      Ordered compare lt ->
      forall (t : Tree.Binary A),
        Tree.Bst.Ordered lt t -> List.Sorted (Ordered.less_than compare) (Tree.Binary.convert.into.list t)
  := @Tree.Bst.Law.order.sortedness.

Example types_collection_all_delivers_list_sortedness_concatenation
  : forall (A : Type) (le : A -> A -> Bool),
      (forall (a : A) (b : A) (c : A), le a b = true -> le b c = true -> le a c = true) ->
      forall (l : List A) (a : A) (m : List A),
        List.Sorted le l -> List.Sorted le m ->
        List.All (fun (b : A) . le b a = true) l -> List.All (fun (b : A) . le a b = true) m ->
        List.Sorted le (l ++ a :: m)%list
  := @List.Law.sortedness.concatenation.

Example types_collection_all_delivers_list_sortedness_mapping
  : forall (A : Type) (B : Type) (le : B -> B -> Bool) (f : A -> B) (l : List A),
      List.Sorted le (List.map f l) <-> List.Sorted (fun (a : A) (b : A) . le (f a) (f b)) l
  := @List.Law.sortedness.mapping.

Example types_collection_all_delivers_list_merge
  : forall (A : Type), (A -> A -> Bool) -> List A -> List A -> List A
  := @List.merge.

Example types_collection_all_delivers_list_merging_membership
  : forall (A : Type) (le : A -> A -> Bool) (l1 : List A) (l2 : List A) (b : A),
      (List.merge le l1 l2 contains_member b)%container
      <-> (l1 contains_member b)%container \/ (l2 contains_member b)%container
  := @List.Law.merging.membership.

Example types_collection_all_delivers_list_merging_length
  : forall (A : Type) (le : A -> A -> Bool) (l1 : List A) (l2 : List A),
      List.length (List.merge le l1 l2) = (List.length l1 + List.length l2)%nat0_fast
  := @List.Law.merging.length.

Example types_collection_all_delivers_list_merging_count
  : forall (A : Type) (le : A -> A -> Bool) (p : A -> Bool) (l1 : List A) (l2 : List A),
      List.count p (List.merge le l1 l2) = (List.count p l1 + List.count p l2)%nat0_fast
  := @List.Law.merging.count.

Example types_collection_all_delivers_list_merging_sortedness
  : forall (A : Type) (le : A -> A -> Bool),
      (forall (a : A) (b : A), le a b = true \/ le b a = true) ->
      (forall (a : A) (b : A) (c : A), le a b = true -> le b c = true -> le a c = true) ->
      forall (l1 : List A) (l2 : List A),
        List.Sorted le l1 -> List.Sorted le l2 -> List.Sorted le (List.merge le l1 l2)
  := @List.Law.merging.sortedness.

Example types_collection_all_delivers_list_sort_merge
  : forall (A : Type), (A -> A -> Bool) -> List A -> List A
  := @List.sort.merge.

Example types_collection_all_delivers_list_sort_merge_push
  : forall (A : Type), (A -> A -> Bool) -> List A -> List (List A) -> List (List A)
  := @List.sort.merge.push.

Example types_collection_all_delivers_list_sorting_merge_push_membership
  : forall (A : Type) (le : A -> A -> Bool) (s : List (List A)) (l : List A) (b : A),
      (List.fold.right (List.merge le) List.Nil (List.sort.merge.push le l s)
        contains_member b)%container
      <-> (l contains_member b)%container
          \/ (List.fold.right (List.merge le) List.Nil s contains_member b)%container
  := @List.Law.sorting.merge.push.membership.

Example types_collection_all_delivers_list_sorting_merge_push_length
  : forall (A : Type) (le : A -> A -> Bool) (s : List (List A)) (l : List A),
      List.length (List.fold.right (List.merge le) List.Nil (List.sort.merge.push le l s))
      = (List.length l + List.length (List.fold.right (List.merge le) List.Nil s))%nat0_fast
  := @List.Law.sorting.merge.push.length.

Example types_collection_all_delivers_list_sorting_merge_push_count
  : forall (A : Type) (le : A -> A -> Bool) (p : A -> Bool) (s : List (List A)) (l : List A),
      List.count p (List.fold.right (List.merge le) List.Nil (List.sort.merge.push le l s))
      = (List.count p l + List.count p (List.fold.right (List.merge le) List.Nil s))%nat0_fast
  := @List.Law.sorting.merge.push.count.

Example types_collection_all_delivers_list_sorting_merge_push_sortedness
  : forall (A : Type) (le : A -> A -> Bool),
      (forall (a : A) (b : A), le a b = true \/ le b a = true) ->
      (forall (a : A) (b : A) (c : A), le a b = true -> le b c = true -> le a c = true) ->
      forall (s : List (List A)) (l : List A),
        List.Sorted le l -> List.All (List.Sorted le) s
        -> List.All (List.Sorted le) (List.sort.merge.push le l s)
  := @List.Law.sorting.merge.push.sortedness.

Example types_collection_all_delivers_list_sorting_merge_sortedness
  : forall (A : Type) (le : A -> A -> Bool),
      (forall (a : A) (b : A), le a b = true \/ le b a = true) ->
      (forall (a : A) (b : A) (c : A), le a b = true -> le b c = true -> le a c = true) ->
      forall (l : List A), List.Sorted le (List.sort.merge le l)
  := @List.Law.sorting.merge.sortedness.

Example types_collection_all_delivers_list_sorting_merge_forward_preservation_membership
  : forall (A : Type) (le : A -> A -> Bool) (a : A) (l : List A),
      (List.sort.merge le l contains_member a)%container -> (l contains_member a)%container
  := @List.Law.sorting.merge.forward.preservation.membership.

Example types_collection_all_delivers_list_sorting_merge_backward_preservation_membership
  : forall (A : Type) (le : A -> A -> Bool) (a : A) (l : List A),
      (l contains_member a)%container -> (List.sort.merge le l contains_member a)%container
  := @List.Law.sorting.merge.backward.preservation.membership.

Example types_collection_all_delivers_list_sorting_merge_preservation_membership
  : forall (A : Type) (le : A -> A -> Bool) (a : A) (l : List A),
      (List.sort.merge le l contains_member a)%container <-> (l contains_member a)%container
  := @List.Law.sorting.merge.preservation.membership.

Example types_collection_all_delivers_list_sorting_merge_preservation_length
  : forall (A : Type) (le : A -> A -> Bool) (l : List A),
      List.length (List.sort.merge le l) = List.length l
  := @List.Law.sorting.merge.preservation.length.

Example types_collection_all_delivers_list_sorting_merge_preservation_count
  : forall (A : Type) (le : A -> A -> Bool) (p : A -> Bool) (l : List A),
      List.count p (List.sort.merge le l) = List.count p l
  := @List.Law.sorting.merge.preservation.count.

Example types_collection_all_delivers_list_insertion_count
  : forall (A : Type) (le : A -> A -> Bool) (p : A -> Bool) (a : A) (l : List A),
      List.count p (List.insert le a l) = List.count p (a :: l)%list
  := @List.Law.insertion.count.

Example types_collection_all_delivers_list_sorting_insertion_preservation_count
  : forall (A : Type) (le : A -> A -> Bool) (p : A -> Bool) (l : List A),
      List.count p (List.sort.insertion le l) = List.count p l
  := @List.Law.sorting.insertion.preservation.count.

Example types_collection_all_computes_list_sort_merge
  : List.sort.merge Nat0.less_than_or_equal_to
      (5%n0 :: 3%n0 :: 9%n0 :: 1%n0 :: 3%n0 :: 7%n0 :: [])%list
    = (1%n0 :: 3%n0 :: 3%n0 :: 5%n0 :: 7%n0 :: 9%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_list_fold_left
  : List.fold.left
      (fun (acc : List Nat0) (a : Nat0) . (a :: acc)%list) []%list (1%n0 :: 2%n0 :: 3%n0 :: [])%list
    = (3%n0 :: 2%n0 :: 1%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_list_zip_with
  : List.zip.with' Nat0.add (1%n0 :: 2%n0 :: 3%n0 :: [])%list (10%n0 :: 20%n0 :: [])%list
    = (11%n0 :: 22%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_list_zipping_with_associativity
  : forall (A : Type) (f : A -> A -> A),
      (forall (a : A) (b : A) (c : A), f (f a b) c = f a (f b c)) ->
      forall (l : List A) (m : List A) (n : List A),
        List.zip.with' f (List.zip.with' f l m) n = List.zip.with' f l (List.zip.with' f m n)
  := @List.Law.zipping.with'.associativity.

Example types_collection_all_delivers_list_zipping_with_left_identity
  : forall (A : Type) (f : A -> A -> A) (g : A -> A),
      (forall (a : A), f (g a) a = a) ->
      forall (l : List A), List.zip.with' f (List.map g l) l = l
  := @List.Law.zipping.with'.left.identity.

Example types_collection_all_delivers_list_mapping_involution
  : forall (A : Type) (f : A -> A),
      (forall (a : A), f (f a) = a) -> forall (l : List A), List.map f (List.map f l) = l
  := @List.Law.mapping.involution.

Example types_collection_all_delivers_list_binding_left_identity
  : forall (A : Type) (B : Type) (a : A) (f : A -> List B), List.bind (a :: [])%list f = f a
  := @List.Law.binding.left.identity.

Example types_collection_all_delivers_list_binding_right_identity
  : forall (A : Type) (l : List A), List.bind l (fun (a : A) . (a :: [])%list) = l
  := @List.Law.binding.right.identity.

Example types_collection_all_delivers_list_binding_distributivity_over_concatenation
  : forall (A : Type) (B : Type) (l1 : List A) (l2 : List A) (f : A -> List B),
      List.bind (l1 ++ l2)%list f = (List.bind l1 f ++ List.bind l2 f)%list
  := @List.Law.binding.distributivity.over.concatenation.

Example types_collection_all_delivers_list_binding_associativity
  : forall (A : Type) (B : Type) (C : Type) (l : List A) (f : A -> List B) (g : B -> List C),
      List.bind (List.bind l f) g = List.bind l (fun (a : A) . List.bind (f a) g)
  := @List.Law.binding.associativity.

Example types_collection_all_computes_list_bind
  : List.bind (1%n0 :: 2%n0 :: [])%list
      (fun (n : Nat0) . (n :: Nat0.mul 10%n0 n :: [])%list)
    = (1%n0 :: 10%n0 :: 2%n0 :: 20%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_list_monad
  : List Nat0
  := Monad.bind (1%n0 :: [])%list (fun (n : Nat0) . Monad.unit (Nat0.increment n)).

Example types_collection_all_delivers_list_conversion_option_membership
  : forall (A : Type) (o : Option A) (a : A),
      (List.convert.from.option o contains_member a)%container <-> o = Some a
  := @List.Law.conversion.option.membership.

Example types_collection_all_computes_list_convert_from_option
  : List.convert.from.option (Some 7%n0) = (7%n0 :: [])%list
    /\ List.convert.from.option (@None Nat0) = []%list
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_collection_all_countdown_next
  : Nat0 -> Option (Nat0 * Nat0)
  := fun (n : Nat0) .
      match n with
      | Nat0.Zero                       => None
      | Nat0.Positive Nat.One           => Some (n, Nat0.Zero)%prod
      | Nat0.Positive (Nat.Successor m) => Some (n, Nat0.Positive m)%prod
      end.

Example types_collection_all_countdown_wf
  : WF (fun (s' : Nat0) (s : Nat0) .
          forsome (a : Nat0), types_collection_all_countdown_next s = Some (a, s')%prod).
Proof.
  let R := fun (s' : Nat0) (s : Nat0) .
    forsome (a : Nat0), types_collection_all_countdown_next s = Some (a, s')%prod.
  lemma zero : Accessible &R Nat0.Zero.
  {
    lemma below : forall (y : Nat0), &R y Nat0.Zero -> Accessible &R y.
    {
      intros y r.
      simpl &R in &r.
      match &r with | a e end.
      ex &e quodlibet.
    }
    ipso (Accessible.introduction &below).
  }
  lemma positive : forall (p : Nat), Accessible &R (Nat0.Positive p).
  {
    intros p.
    match &p with | One | Successor (m by IH) end per Nat.induction.
    - lemma below : forall (y : Nat0), &R y (Nat0.Positive Nat.One) -> Accessible &R y.
      {
        intros y r.
        simpl &R in &r.
        match &r with | a e end.
        simpl in &e.
        congru (fun (o : Option (Nat0 * Nat0)) .
                  match o with | Some q => Product.second q | None => Nat0.Zero end), &e |- e'.
        simpl in &e'.
        leibniz <- &e' in |- *.
        ipso &zero.
      }
      ipso (Accessible.introduction &below).
    - lemma below
        : forall (y : Nat0), &R y (Nat0.Positive (Nat.Successor &m)) -> Accessible &R y.
      {
        intros y r.
        simpl &R in &r.
        match &r with | a e end.
        simpl in &e.
        congru (fun (o : Option (Nat0 * Nat0)) .
                  match o with | Some q => Product.second q | None => Nat0.Zero end), &e |- e'.
        simpl in &e'.
        leibniz <- &e' in |- *.
        ipso &IH.
      }
      ipso (Accessible.introduction &below).
  }
  ipso {| WF.accessibility :=
            fun (n : Nat0) .
              match n with
              | Nat0.Zero       => &zero
              | Nat0.Positive p => &positive p
              end |}.
Defined.

Example types_collection_all_countdown
  : Iterator Nat0 Nat0
  := {| Iterator.next := types_collection_all_countdown_next;
        Iterator.wf := types_collection_all_countdown_wf |}.

Example types_collection_all_computes_list_convert_from_iterator
  : List.convert.from.iterator (I := types_collection_all_countdown) 3%n0
    = (3%n0 :: 2%n0 :: 1%n0 :: [])%list
    /\ List.convert.from.iterator (I := types_collection_all_countdown) 0%n0 = []%list
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_collection_all_delivers_list_conversion_iterator_exhaustion
  : forall (S : Type) (A : Type) (I : Iterator S A) (s : S),
      Iterator.next s = None -> List.convert.from.iterator s = []%list
  := @List.Law.conversion.iterator.exhaustion.

Example types_collection_all_delivers_list_conversion_iterator_recurrence
  : forall (S : Type) (A : Type) (I : Iterator S A) (s : S) (a : A) (s' : S),
      Iterator.next s = Some (a, s')%prod
      -> List.convert.from.iterator s = (a :: List.convert.from.iterator s')%list
  := @List.Law.conversion.iterator.recurrence.

Example types_collection_all_delivers_list_conversion_iterator_folding
  : forall (S : Type) (A : Type) (I : Iterator S A) (B : Type) (f : B -> A -> B) (z : B) (s : S),
      Iterator.fold f z s = List.fold.left f z (List.convert.from.iterator s)
  := @List.Law.conversion.iterator.folding.

Example types_collection_all_delivers_list_conversion_iterator_fuel_sufficiency
  : forall (S : Type) (A : Type) (I : Iterator S A) (B : Type)
      (fuel : Nat.Fast) (f : B -> A -> B) (z : B) (s : S),
      (List.length (List.convert.from.iterator s) < fuel)%nat0_fast
      -> Iterator.fold.with'.fuel fuel f z s = (Iterator.fold f z s, None)%prod
  := @List.Law.conversion.iterator.fuel.sufficiency.

Example types_collection_all_delivers_list_wf
  : forall (A : Type),
      WF (fun (l' : List A) (l : List A) . forsome (a : A), List.pop l = Some (a, l')%prod)
  := @List.wf.

Example types_collection_all_delivers_list_iterator
  : forall (A : Type), Iterator (List A) A
  := @List.iterator.

Example types_collection_all_computes_list_iterator
  : List.convert.from.iterator (I := List.iterator) (1%n0 :: 2%n0 :: 3%n0 :: [])%list
    = (1%n0 :: 2%n0 :: 3%n0 :: [])%list
    /\ Iterator.fold (I := List.iterator)
        (fun (acc : Nat0) (a : Nat0) . (acc + a)%n0) 0%n0 (1%n0 :: 2%n0 :: 3%n0 :: [])%list
        = 6%n0
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_collection_all_delivers_list_conversion_iterator_identity
  : forall (A : Type) (l : List A), List.convert.from.iterator (I := List.iterator) l = l
  := @List.Law.conversion.iterator.identity.

Example types_collection_all_computes_list_iterable
  : List.convert.from.iterator (Iterable.seed (1%n0 :: 2%n0 :: [])%list) = (1%n0 :: 2%n0 :: [])%list
    /\ Iterator.fold
        (fun (acc : Nat0) (a : Nat0) . (acc + a)%n0) 0%n0 (Iterable.seed (1%n0 :: 2%n0 :: [])%list)
        = 3%n0
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_collection_all_delivers_list_iteration_specification
  : forall (A : Type) (l : List A), List.convert.from.iterator (Iterable.seed l) = l
  := @List.Law.iteration.specification.

Example types_collection_all_computes_list_plus_iterable
  : List.convert.from.iterator (Iterable.seed (List.Plus.Cons 1%n0 (List.Plus.One 2%n0)))
    = (1%n0 :: 2%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_list_plus_iteration_specification
  : forall (A : Type) (x : List+ A),
      List.convert.from.iterator (Iterable.seed x) = List.Plus.convert.into.list x
  := @List.Plus.Law.iteration.specification.

Example types_collection_all_delivers_list_fixed_iteration_specification
  : forall (n : Nat0) (A : Type) (x : List.Fixed n A),
      List.convert.from.iterator (Iterable.seed x) = List.Fixed.convert.into.list x
  := @List.Fixed.Law.iteration.specification.

Example types_collection_all_delivers_list_fixed_plus_iteration_specification
  : forall (k : Nat) (A : Type) (x : List.Fixed.Plus k A),
      List.convert.from.iterator (Iterable.seed x) = List.Fixed.Plus.convert.into.list x
  := @List.Fixed.Plus.Law.iteration.specification.

Example types_collection_all_delivers_list_folding_right_composition_over_concatenation
  : forall (A : Type) (B : Type) (f : A -> B -> B) (z : B) (l1 : List A) (l2 : List A),
      List.fold.right f z (l1 ++ l2)%list = List.fold.right f (List.fold.right f z l2) l1
  := @List.Law.folding.right.composition.over.concatenation.

Example types_collection_all_delivers_list_folding_left_composition_over_concatenation
  : forall (A : Type) (B : Type) (f : B -> A -> B) (z : B) (l1 : List A) (l2 : List A),
      List.fold.left f z (l1 ++ l2)%list = List.fold.left f (List.fold.left f z l1) l2
  := @List.Law.folding.left.composition.over.concatenation.

Example types_collection_all_delivers_list_folding_left_reversal
  : forall (A : Type) (B : Type) (f : B -> A -> B) (z : B) (l : List A),
      List.fold.left f z l = List.fold.right (fun (a : A) (b : B) . f b a) z (List.reverse l)
  := @List.Law.folding.left.reversal.

Example types_collection_all_computes_list_reverse_fast
  : List.reverse.fast (1%n0 :: 2%n0 :: 3%n0 :: [])%list = (3%n0 :: 2%n0 :: 1%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_list_reversal_fast_specification
  : forall (A : Type) (l : List A), List.reverse.fast l = List.reverse l
  := @List.Law.reversal.fast.specification.

Example types_collection_all_delivers_list_counting_replication
  : forall (A : Type) (p : A -> Bool) (n : Nat0.Fast) (a : A),
      List.count p (List.replicate n a) = Support.iverson Nat0.Fast.Zero n (p a)
  := @List.Law.counting.replication.

Example types_collection_all_delivers_list_counting_additivity_over_concatenation
  : forall (A : Type) (p : A -> Bool) (l1 : List A) (l2 : List A),
      List.count p (l1 ++ l2)%list = (List.count p l1 + List.count p l2)%nat0_fast
  := @List.Law.counting.additivity.over.concatenation.

Example types_collection_all_computes_tree_bst_insert
  : Tree.Bst.insert Nat0.compare 3%n0
      (Tree.Binary.Node
        (Tree.Binary.Node Tree.Binary.Leaf 2%n0 Tree.Binary.Leaf)
        5%n0
        (Tree.Binary.Node Tree.Binary.Leaf 8%n0 Tree.Binary.Leaf))
    = Tree.Binary.Node
        (Tree.Binary.Node
          Tree.Binary.Leaf
          2%n0
          (Tree.Binary.Node Tree.Binary.Leaf 3%n0 Tree.Binary.Leaf))
        5%n0
        (Tree.Binary.Node Tree.Binary.Leaf 8%n0 Tree.Binary.Leaf)
  := Identity.reflexivity _.

Example types_collection_all_computes_tree_bst_insert_present
  : Tree.Bst.insert Nat0.compare 5%n0 (Tree.Binary.Node Tree.Binary.Leaf 5%n0 Tree.Binary.Leaf)
    = Tree.Binary.Node Tree.Binary.Leaf 5%n0 Tree.Binary.Leaf
  := Identity.reflexivity _.

Example types_collection_all_computes_tree_bst_insert_in_order
  : Tree.Binary.convert.into.list
      (Tree.Bst.insert Nat0.compare 3%n0
        (Tree.Bst.insert Nat0.compare 8%n0 (Tree.Bst.insert Nat0.compare 5%n0 Tree.Binary.Leaf)))
    = (3%n0 :: 5%n0 :: 8%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_tree_bst_insertion_all
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop),
      Ordered compare lt ->
      forall (P : A -> Prop) (a : A) (t : Tree.Binary A),
        Tree.Binary.All P (Tree.Bst.insert compare a t) <-> P a /\ Tree.Binary.All P t
  := @Tree.Bst.Law.insertion.all.

Example types_collection_all_delivers_tree_bst_insertion_membership
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop),
      Ordered compare lt ->
      forall (a : A) (b : A) (t : Tree.Binary A),
        Tree.Binary.Contains b (Tree.Bst.insert compare a t) <-> b = a \/ Tree.Binary.Contains b t
  := @Tree.Bst.Law.insertion.membership.

Example types_collection_all_delivers_tree_bst_insertion_preservation
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop),
      Ordered compare lt ->
      forall (a : A) (t : Tree.Binary A),
        Tree.Bst.Ordered lt t -> Tree.Bst.Ordered lt (Tree.Bst.insert compare a t)
  := @Tree.Bst.Law.insertion.preservation.

Example types_collection_all_delivers_product
  : forall (A : Type) (l : List A), Option A
  := fun (A : Type) (l : List A) . Option.map Product.first (List.pop l).

Example types_collection_all_delivers_tree_binary_quantification_all_monotonicity
  : forall (A : Type) (P : A -> Prop) (Q : A -> Prop) (t : Tree.Binary A),
      (forall (a : A), P a -> Q a) -> Tree.Binary.All P t -> Tree.Binary.All Q t
  := @Tree.Binary.Law.quantification.all.monotonicity.

Example types_collection_all_computes_tree_bst_pop_minimum
  : Tree.Bst.pop.minimum
      (Tree.Binary.Node
        (Tree.Binary.Node Tree.Binary.Leaf 2%n0 Tree.Binary.Leaf)
        5%n0
        (Tree.Binary.Node Tree.Binary.Leaf 8%n0 Tree.Binary.Leaf))
    = Some
        (Product.introduction
          2%n0
          (Tree.Binary.Node
            Tree.Binary.Leaf
            5%n0
            (Tree.Binary.Node Tree.Binary.Leaf 8%n0 Tree.Binary.Leaf)))
  := Identity.reflexivity _.

Example types_collection_all_computes_tree_bst_remove_root
  : Tree.Bst.remove Nat0.compare 5%n0
      (Tree.Binary.Node
        (Tree.Binary.Node Tree.Binary.Leaf 2%n0 Tree.Binary.Leaf)
        5%n0
        (Tree.Binary.Node Tree.Binary.Leaf 8%n0 Tree.Binary.Leaf))
    = Tree.Binary.Node (Tree.Binary.Node Tree.Binary.Leaf 2%n0 Tree.Binary.Leaf) 8%n0 Tree.Binary.Leaf
  := Identity.reflexivity _.

Example types_collection_all_computes_tree_bst_remove_absent
  : Tree.Bst.remove Nat0.compare 9%n0 (Tree.Binary.Node Tree.Binary.Leaf 5%n0 Tree.Binary.Leaf)
    = Tree.Binary.Node Tree.Binary.Leaf 5%n0 Tree.Binary.Leaf
  := Identity.reflexivity _.

Example types_collection_all_computes_tree_bst_remove_in_order
  : Tree.Binary.convert.into.list
      (Tree.Bst.remove Nat0.compare 5%n0
        (Tree.Bst.insert Nat0.compare 3%n0
          (Tree.Bst.insert Nat0.compare 8%n0 (Tree.Bst.insert Nat0.compare 5%n0 Tree.Binary.Leaf))))
    = (3%n0 :: 8%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_tree_bst_popping_minimum_absence_specification
  : forall (A : Type) (t : Tree.Binary A), Tree.Bst.pop.minimum t = None <-> t = Tree.Binary.Leaf
  := @Tree.Bst.Law.popping.minimum.absence.specification.

Example types_collection_all_delivers_tree_bst_popping_minimum_membership
  : forall (A : Type) (t : Tree.Binary A) (m : A) (rest : Tree.Binary A),
      Tree.Bst.pop.minimum t = Some (Product.introduction m rest) ->
      forall (b : A), Tree.Binary.Contains b t <-> b = m \/ Tree.Binary.Contains b rest
  := @Tree.Bst.Law.popping.minimum.membership.

Example types_collection_all_delivers_tree_bst_popping_minimum_minimality
  : forall (A : Type) (lt : A -> A -> Prop),
      (forall (x : A) (y : A) (z : A), lt x y -> lt y z -> lt x z) ->
      forall (t : Tree.Binary A) (m : A) (rest : Tree.Binary A),
        Tree.Bst.Ordered lt t -> Tree.Bst.pop.minimum t = Some (Product.introduction m rest) ->
        Tree.Binary.All (fun (b : A) . lt m b) rest
  := @Tree.Bst.Law.popping.minimum.minimality.

Example types_collection_all_delivers_tree_bst_popping_minimum_preservation
  : forall (A : Type) (lt : A -> A -> Prop) (t : Tree.Binary A) (m : A) (rest : Tree.Binary A),
      Tree.Bst.Ordered lt t -> Tree.Bst.pop.minimum t = Some (Product.introduction m rest) ->
      Tree.Bst.Ordered lt rest
  := @Tree.Bst.Law.popping.minimum.preservation.

Example types_collection_all_delivers_tree_bst_joining_membership
  : forall (A : Type) (l : Tree.Binary A) (r : Tree.Binary A) (b : A),
      Tree.Binary.Contains b (Tree.Bst.join l r)
      <-> Tree.Binary.Contains b l \/ Tree.Binary.Contains b r
  := @Tree.Bst.Law.joining.membership.

Example types_collection_all_delivers_tree_bst_joining_preservation
  : forall (A : Type) (lt : A -> A -> Prop),
      (forall (x : A) (y : A) (z : A), lt x y -> lt y z -> lt x z) ->
      forall (b : A) (l : Tree.Binary A) (r : Tree.Binary A),
        Tree.Binary.All (fun (x : A) . lt x b) l ->
        Tree.Binary.All (fun (x : A) . lt b x) r ->
        Tree.Bst.Ordered lt l -> Tree.Bst.Ordered lt r -> Tree.Bst.Ordered lt (Tree.Bst.join l r)
  := @Tree.Bst.Law.joining.preservation.

Example types_collection_all_delivers_tree_bst_removal_membership
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop),
      Ordered compare lt ->
      forall (a : A) (b : A) (t : Tree.Binary A),
        Tree.Bst.Ordered lt t ->
        (Tree.Binary.Contains b (Tree.Bst.remove compare a t) <-> Tree.Binary.Contains b t /\ ~ (b = a))
  := @Tree.Bst.Law.removal.membership.

Example types_collection_all_delivers_tree_bst_removal_preservation
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop),
      Ordered compare lt ->
      forall (a : A) (t : Tree.Binary A),
        Tree.Bst.Ordered lt t -> Tree.Bst.Ordered lt (Tree.Bst.remove compare a t)
  := @Tree.Bst.Law.removal.preservation.

Example types_collection_all_delivers_tree_avl
  : forall (A : Type) (a : A), Tree.Avl A
  := fun (A : Type) (a : A) . Tree.Avl.Node Tree.Avl.Leaf a Tree.Avl.Leaf 1%nat0_fast.

Example types_collection_all_computes_tree_avl_insert_single_rotation
  : Tree.Avl.insert Nat0.compare 3%n0
      (Tree.Avl.insert Nat0.compare 2%n0 (Tree.Avl.insert Nat0.compare 1%n0 Tree.Avl.Leaf))
    = Tree.Avl.Node
        (Tree.Avl.Node Tree.Avl.Leaf 1%n0 Tree.Avl.Leaf 1%nat0_fast_decimal)
        2%n0
        (Tree.Avl.Node Tree.Avl.Leaf 3%n0 Tree.Avl.Leaf 1%nat0_fast_decimal)
        2%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_collection_all_computes_tree_avl_insert_double_rotation
  : Tree.Avl.insert Nat0.compare 2%n0
      (Tree.Avl.insert Nat0.compare 1%n0 (Tree.Avl.insert Nat0.compare 3%n0 Tree.Avl.Leaf))
    = Tree.Avl.Node
        (Tree.Avl.Node Tree.Avl.Leaf 1%n0 Tree.Avl.Leaf 1%nat0_fast_decimal)
        2%n0
        (Tree.Avl.Node Tree.Avl.Leaf 3%n0 Tree.Avl.Leaf 1%nat0_fast_decimal)
        2%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_collection_all_computes_tree_avl_insert_sorted_height
  : Tree.Avl.height
      (Tree.Avl.insert Nat0.compare 7%n0
        (Tree.Avl.insert Nat0.compare 6%n0
          (Tree.Avl.insert Nat0.compare 5%n0
            (Tree.Avl.insert Nat0.compare 4%n0
              (Tree.Avl.insert Nat0.compare 3%n0
                (Tree.Avl.insert Nat0.compare 2%n0 (Tree.Avl.insert Nat0.compare 1%n0 Tree.Avl.Leaf)))))))
    = 3%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_collection_all_computes_tree_avl_convert_into_tree
  : Tree.Avl.convert.into.tree (Tree.Avl.Node Tree.Avl.Leaf 5%n0 Tree.Avl.Leaf 1%nat0_fast_decimal)
    = Tree.Binary.Node Tree.Binary.Leaf 5%n0 Tree.Binary.Leaf
  := Identity.reflexivity _.

Example types_collection_all_delivers_tree_avl_construction_measurement
  : forall (A : Type) (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
      Tree.Avl.Measured l -> Tree.Avl.Measured r -> Tree.Avl.Measured (Tree.Avl.node l a r)
  := @Tree.Avl.Law.construction.measurement.

Example types_collection_all_delivers_tree_avl_measurement_specification
  : forall (A : Type) (t : Tree.Avl A),
      Tree.Avl.Measured t -> Tree.Avl.height t = Tree.Binary.height (Tree.Avl.convert.into.tree t)
  := @Tree.Avl.Law.measurement.specification.

Example types_collection_all_delivers_tree_avl_rotation_right_measurement
  : forall (A : Type) (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
      Tree.Avl.Measured l -> Tree.Avl.Measured r -> Tree.Avl.Measured (Tree.Avl.rotate.right l a r)
  := @Tree.Avl.Law.rotation.right.measurement.

Example types_collection_all_delivers_tree_avl_rotation_right_balance
  : forall (A : Type) (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
      Tree.Avl.Measured l -> Tree.Avl.Balanced l -> Tree.Avl.Balanced r ->
      Tree.Avl.height l = (++ (++ (Tree.Avl.height r)))%nat0_fast -> Tree.Avl.Balanced (Tree.Avl.rotate.right l a r)
  := @Tree.Avl.Law.rotation.right.balance.

Example types_collection_all_delivers_tree_avl_rotation_right_growth
  : forall (A : Type) (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
      Tree.Avl.Measured l -> Tree.Avl.Balanced l -> Tree.Avl.height l = (++ (++ (Tree.Avl.height r)))%nat0_fast ->
      Tree.Avl.height (Tree.Avl.rotate.right l a r) = Tree.Avl.height l
      \/ Tree.Avl.height (Tree.Avl.rotate.right l a r) = (++ (Tree.Avl.height l))%nat0_fast
  := @Tree.Avl.Law.rotation.right.growth.

Example types_collection_all_delivers_tree_avl_rotation_left_measurement
  : forall (A : Type) (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
      Tree.Avl.Measured l -> Tree.Avl.Measured r -> Tree.Avl.Measured (Tree.Avl.rotate.left l a r)
  := @Tree.Avl.Law.rotation.left.measurement.

Example types_collection_all_delivers_tree_avl_rotation_left_balance
  : forall (A : Type) (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
      Tree.Avl.Measured r -> Tree.Avl.Balanced l -> Tree.Avl.Balanced r ->
      Tree.Avl.height r = (++ (++ (Tree.Avl.height l)))%nat0_fast -> Tree.Avl.Balanced (Tree.Avl.rotate.left l a r)
  := @Tree.Avl.Law.rotation.left.balance.

Example types_collection_all_delivers_tree_avl_rotation_left_growth
  : forall (A : Type) (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
      Tree.Avl.Measured r -> Tree.Avl.Balanced r -> Tree.Avl.height r = (++ (++ (Tree.Avl.height l)))%nat0_fast ->
      Tree.Avl.height (Tree.Avl.rotate.left l a r) = Tree.Avl.height r
      \/ Tree.Avl.height (Tree.Avl.rotate.left l a r) = (++ (Tree.Avl.height r))%nat0_fast
  := @Tree.Avl.Law.rotation.left.growth.

Example types_collection_all_delivers_tree_avl_balancing_measurement
  : forall (A : Type) (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
      Tree.Avl.Measured l -> Tree.Avl.Measured r -> Tree.Avl.Measured (Tree.Avl.balance l a r)
  := @Tree.Avl.Law.balancing.measurement.

Example types_collection_all_delivers_tree_avl_balancing_balance
  : forall (A : Type) (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
      Tree.Avl.Measured l -> Tree.Avl.Measured r -> Tree.Avl.Balanced l -> Tree.Avl.Balanced r ->
      Tree.Avl.height l = Tree.Avl.height r
        \/ Tree.Avl.height l = (++ (Tree.Avl.height r))%nat0_fast
        \/ Tree.Avl.height r = (++ (Tree.Avl.height l))%nat0_fast
        \/ Tree.Avl.height l = (++ (++ (Tree.Avl.height r)))%nat0_fast
        \/ Tree.Avl.height r = (++ (++ (Tree.Avl.height l)))%nat0_fast ->
      Tree.Avl.Balanced (Tree.Avl.balance l a r)
  := @Tree.Avl.Law.balancing.balance.

Example types_collection_all_delivers_tree_avl_insertion_preservation_measurement
  : forall (A : Type) (compare : A -> A -> Comparison) (a : A) (t : Tree.Avl A),
      Tree.Avl.Measured t -> Tree.Avl.Measured (Tree.Avl.insert compare a t)
  := @Tree.Avl.Law.insertion.preservation.measurement.

Example types_collection_all_delivers_tree_avl_insertion_preservation_balance
  : forall (A : Type) (compare : A -> A -> Comparison) (a : A) (t : Tree.Avl A),
      Tree.Avl.Measured t -> Tree.Avl.Balanced t -> Tree.Avl.Balanced (Tree.Avl.insert compare a t)
  := @Tree.Avl.Law.insertion.preservation.balance.

Example types_collection_all_delivers_tree_avl_insertion_growth
  : forall (A : Type) (compare : A -> A -> Comparison) (a : A) (t : Tree.Avl A),
      Tree.Avl.Measured t -> Tree.Avl.Balanced t ->
      Tree.Avl.height (Tree.Avl.insert compare a t) = Tree.Avl.height t
      \/ Tree.Avl.height (Tree.Avl.insert compare a t) = (++ (Tree.Avl.height t))%nat0_fast
  := @Tree.Avl.Law.insertion.growth.

Example types_collection_all_delivers_tree_avl_ordered
  : forall (A : Type) (lt : A -> A -> Prop) (t : Tree.Avl A), Prop
  := fun (A : Type) (lt : A -> A -> Prop) (t : Tree.Avl A) . Tree.Avl.Ordered lt t.

Example types_collection_all_computes_tree_avl_test_member
  : Tree.Avl.test.member Nat0.compare 3%n0
      (Tree.Avl.insert Nat0.compare 3%n0
        (Tree.Avl.insert Nat0.compare 2%n0 (Tree.Avl.insert Nat0.compare 1%n0 Tree.Avl.Leaf)))
    = true
    /\ Tree.Avl.test.member Nat0.compare 4%n0
        (Tree.Avl.insert Nat0.compare 3%n0
          (Tree.Avl.insert Nat0.compare 2%n0 (Tree.Avl.insert Nat0.compare 1%n0 Tree.Avl.Leaf)))
        = false
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_collection_all_computes_tree_avl_insert_in_order
  : Tree.Binary.convert.into.list
      (Tree.Avl.convert.into.tree
        (Tree.Avl.insert Nat0.compare 1%n0
          (Tree.Avl.insert Nat0.compare 3%n0 (Tree.Avl.insert Nat0.compare 2%n0 Tree.Avl.Leaf))))
    = (1%n0 :: 2%n0 :: 3%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_tree_avl_search_specification
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop),
      Ordered compare lt ->
      forall (a : A) (t : Tree.Avl A),
        Tree.Avl.Ordered lt t ->
        (Tree.Avl.test.member compare a t = true <-> Tree.Binary.Contains a (Tree.Avl.convert.into.tree t))
  := @Tree.Avl.Law.search.specification.

Example types_collection_all_delivers_tree_avl_rotation_right_membership
  : forall (A : Type) (l : Tree.Avl A) (a : A) (r : Tree.Avl A) (b : A),
      Tree.Binary.Contains b (Tree.Avl.convert.into.tree (Tree.Avl.rotate.right l a r))
      <-> Tree.Binary.Contains b (Tree.Avl.convert.into.tree (Tree.Avl.node l a r))
  := @Tree.Avl.Law.rotation.right.membership.

Example types_collection_all_delivers_tree_avl_rotation_right_order
  : forall (A : Type) (lt : A -> A -> Prop),
      (forall (x : A) (y : A) (z : A), lt x y -> lt y z -> lt x z) ->
      forall (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
        Tree.Avl.Ordered lt (Tree.Avl.node l a r) -> Tree.Avl.Ordered lt (Tree.Avl.rotate.right l a r)
  := @Tree.Avl.Law.rotation.right.order.

Example types_collection_all_delivers_tree_avl_rotation_left_membership
  : forall (A : Type) (l : Tree.Avl A) (a : A) (r : Tree.Avl A) (b : A),
      Tree.Binary.Contains b (Tree.Avl.convert.into.tree (Tree.Avl.rotate.left l a r))
      <-> Tree.Binary.Contains b (Tree.Avl.convert.into.tree (Tree.Avl.node l a r))
  := @Tree.Avl.Law.rotation.left.membership.

Example types_collection_all_delivers_tree_avl_rotation_left_order
  : forall (A : Type) (lt : A -> A -> Prop),
      (forall (x : A) (y : A) (z : A), lt x y -> lt y z -> lt x z) ->
      forall (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
        Tree.Avl.Ordered lt (Tree.Avl.node l a r) -> Tree.Avl.Ordered lt (Tree.Avl.rotate.left l a r)
  := @Tree.Avl.Law.rotation.left.order.

Example types_collection_all_delivers_tree_avl_balancing_membership
  : forall (A : Type) (l : Tree.Avl A) (a : A) (r : Tree.Avl A) (b : A),
      Tree.Binary.Contains b (Tree.Avl.convert.into.tree (Tree.Avl.balance l a r))
      <-> Tree.Binary.Contains b (Tree.Avl.convert.into.tree (Tree.Avl.node l a r))
  := @Tree.Avl.Law.balancing.membership.

Example types_collection_all_delivers_tree_avl_balancing_order
  : forall (A : Type) (lt : A -> A -> Prop),
      (forall (x : A) (y : A) (z : A), lt x y -> lt y z -> lt x z) ->
      forall (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
        Tree.Avl.Ordered lt (Tree.Avl.node l a r) -> Tree.Avl.Ordered lt (Tree.Avl.balance l a r)
  := @Tree.Avl.Law.balancing.order.

Example types_collection_all_delivers_tree_avl_insertion_membership
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop),
      Ordered compare lt ->
      forall (a : A) (b : A) (t : Tree.Avl A),
        Tree.Binary.Contains b (Tree.Avl.convert.into.tree (Tree.Avl.insert compare a t))
        <-> b = a \/ Tree.Binary.Contains b (Tree.Avl.convert.into.tree t)
  := @Tree.Avl.Law.insertion.membership.

Example types_collection_all_delivers_tree_avl_insertion_preservation_order
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop),
      Ordered compare lt ->
      forall (a : A) (t : Tree.Avl A), Tree.Avl.Ordered lt t -> Tree.Avl.Ordered lt (Tree.Avl.insert compare a t)
  := @Tree.Avl.Law.insertion.preservation.order.

Example types_collection_all_computes_tree_avl_pop_minimum
  : Tree.Avl.pop.minimum
      (Tree.Avl.insert Nat0.compare 3%n0
        (Tree.Avl.insert Nat0.compare 2%n0 (Tree.Avl.insert Nat0.compare 1%n0 Tree.Avl.Leaf)))
    = Some
        (Product.introduction
          1%n0
          (Tree.Avl.Node Tree.Avl.Leaf 2%n0
            (Tree.Avl.Node Tree.Avl.Leaf 3%n0 Tree.Avl.Leaf 1%nat0_fast_decimal) 2%nat0_fast_decimal))
  := Identity.reflexivity _.

Example types_collection_all_computes_tree_avl_remove_root
  : Tree.Avl.remove Nat0.compare 2%n0
      (Tree.Avl.insert Nat0.compare 3%n0
        (Tree.Avl.insert Nat0.compare 2%n0 (Tree.Avl.insert Nat0.compare 1%n0 Tree.Avl.Leaf)))
    = Tree.Avl.Node
        (Tree.Avl.Node Tree.Avl.Leaf 1%n0 Tree.Avl.Leaf 1%nat0_fast_decimal) 3%n0 Tree.Avl.Leaf
        2%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_collection_all_computes_tree_avl_remove_rotation
  : Tree.Binary.convert.into.list
      (Tree.Avl.convert.into.tree
        (Tree.Avl.remove Nat0.compare 2%n0
          (Tree.Avl.remove Nat0.compare 3%n0
            (Tree.Avl.remove Nat0.compare 1%n0
              (Tree.Avl.insert Nat0.compare 7%n0
                (Tree.Avl.insert Nat0.compare 6%n0
                  (Tree.Avl.insert Nat0.compare 5%n0
                    (Tree.Avl.insert Nat0.compare 4%n0
                      (Tree.Avl.insert Nat0.compare 3%n0
                        (Tree.Avl.insert Nat0.compare 2%n0
                          (Tree.Avl.insert Nat0.compare 1%n0 Tree.Avl.Leaf)))))))))))
    = (4%n0 :: 5%n0 :: 6%n0 :: 7%n0 :: [])%list
    /\ Tree.Avl.height
        (Tree.Avl.remove Nat0.compare 2%n0
          (Tree.Avl.remove Nat0.compare 3%n0
            (Tree.Avl.remove Nat0.compare 1%n0
              (Tree.Avl.insert Nat0.compare 7%n0
                (Tree.Avl.insert Nat0.compare 6%n0
                  (Tree.Avl.insert Nat0.compare 5%n0
                    (Tree.Avl.insert Nat0.compare 4%n0
                      (Tree.Avl.insert Nat0.compare 3%n0
                        (Tree.Avl.insert Nat0.compare 2%n0
                          (Tree.Avl.insert Nat0.compare 1%n0 Tree.Avl.Leaf))))))))))
        = 3%nat0_fast_decimal
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_collection_all_delivers_tree_avl_popping_minimum_absence_specification
  : forall (A : Type) (t : Tree.Avl A), Tree.Avl.pop.minimum t = None <-> t = Tree.Avl.Leaf
  := @Tree.Avl.Law.popping.minimum.absence.specification.

Example types_collection_all_delivers_tree_avl_popping_minimum_membership
  : forall (A : Type) (t : Tree.Avl A) (m : A) (rest : Tree.Avl A),
      Tree.Avl.pop.minimum t = Some (Product.introduction m rest) ->
      forall (b : A),
        Tree.Binary.Contains b (Tree.Avl.convert.into.tree t) <-> b = m \/ Tree.Binary.Contains b (Tree.Avl.convert.into.tree rest)
  := @Tree.Avl.Law.popping.minimum.membership.

Example types_collection_all_delivers_tree_avl_popping_minimum_minimality
  : forall (A : Type) (lt : A -> A -> Prop),
      (forall (x : A) (y : A) (z : A), lt x y -> lt y z -> lt x z) ->
      forall (t : Tree.Avl A) (m : A) (rest : Tree.Avl A),
        Tree.Avl.Ordered lt t -> Tree.Avl.pop.minimum t = Some (Product.introduction m rest) ->
        Tree.Binary.All (fun (b : A) . lt m b) (Tree.Avl.convert.into.tree rest)
  := @Tree.Avl.Law.popping.minimum.minimality.

Example types_collection_all_delivers_tree_avl_popping_minimum_preservation_order
  : forall (A : Type) (lt : A -> A -> Prop),
      (forall (x : A) (y : A) (z : A), lt x y -> lt y z -> lt x z) ->
      forall (t : Tree.Avl A) (m : A) (rest : Tree.Avl A),
        Tree.Avl.Ordered lt t -> Tree.Avl.pop.minimum t = Some (Product.introduction m rest) ->
        Tree.Avl.Ordered lt rest
  := @Tree.Avl.Law.popping.minimum.preservation.order.

Example types_collection_all_delivers_tree_avl_popping_minimum_preservation_measurement
  : forall (A : Type) (t : Tree.Avl A) (m : A) (rest : Tree.Avl A),
      Tree.Avl.Measured t -> Tree.Avl.pop.minimum t = Some (Product.introduction m rest) -> Tree.Avl.Measured rest
  := @Tree.Avl.Law.popping.minimum.preservation.measurement.

Example types_collection_all_delivers_tree_avl_popping_minimum_preservation_balance
  : forall (A : Type) (t : Tree.Avl A) (m : A) (rest : Tree.Avl A),
      Tree.Avl.Measured t -> Tree.Avl.Balanced t -> Tree.Avl.pop.minimum t = Some (Product.introduction m rest) ->
      Tree.Avl.Balanced rest
  := @Tree.Avl.Law.popping.minimum.preservation.balance.

Example types_collection_all_delivers_tree_avl_popping_minimum_shrinkage
  : forall (A : Type) (t : Tree.Avl A) (m : A) (rest : Tree.Avl A),
      Tree.Avl.Measured t -> Tree.Avl.Balanced t -> Tree.Avl.pop.minimum t = Some (Product.introduction m rest) ->
      Tree.Avl.height rest = Tree.Avl.height t \/ (++ (Tree.Avl.height rest))%nat0_fast = Tree.Avl.height t
  := @Tree.Avl.Law.popping.minimum.shrinkage.

Example types_collection_all_delivers_tree_avl_joining_membership
  : forall (A : Type) (l : Tree.Avl A) (r : Tree.Avl A) (b : A),
      Tree.Binary.Contains b (Tree.Avl.convert.into.tree (Tree.Avl.join l r))
      <-> Tree.Binary.Contains b (Tree.Avl.convert.into.tree l) \/ Tree.Binary.Contains b (Tree.Avl.convert.into.tree r)
  := @Tree.Avl.Law.joining.membership.

Example types_collection_all_delivers_tree_avl_joining_preservation_order
  : forall (A : Type) (lt : A -> A -> Prop),
      (forall (x : A) (y : A) (z : A), lt x y -> lt y z -> lt x z) ->
      forall (b : A) (l : Tree.Avl A) (r : Tree.Avl A),
        Tree.Binary.All (fun (x : A) . lt x b) (Tree.Avl.convert.into.tree l) ->
        Tree.Binary.All (fun (x : A) . lt b x) (Tree.Avl.convert.into.tree r) ->
        Tree.Avl.Ordered lt l -> Tree.Avl.Ordered lt r -> Tree.Avl.Ordered lt (Tree.Avl.join l r)
  := @Tree.Avl.Law.joining.preservation.order.

Example types_collection_all_delivers_tree_avl_joining_preservation_measurement
  : forall (A : Type) (l : Tree.Avl A) (r : Tree.Avl A),
      Tree.Avl.Measured l -> Tree.Avl.Measured r -> Tree.Avl.Measured (Tree.Avl.join l r)
  := @Tree.Avl.Law.joining.preservation.measurement.

Example types_collection_all_delivers_tree_avl_joining_preservation_balance
  : forall (A : Type) (l : Tree.Avl A) (r : Tree.Avl A),
      Tree.Avl.Measured l -> Tree.Avl.Measured r -> Tree.Avl.Balanced l -> Tree.Avl.Balanced r ->
      Tree.Avl.height l = Tree.Avl.height r
        \/ Tree.Avl.height l = (++ (Tree.Avl.height r))%nat0_fast
        \/ Tree.Avl.height r = (++ (Tree.Avl.height l))%nat0_fast ->
      Tree.Avl.Balanced (Tree.Avl.join l r)
  := @Tree.Avl.Law.joining.preservation.balance.

Example types_collection_all_delivers_tree_avl_removal_membership
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop),
      Ordered compare lt ->
      forall (a : A) (b : A) (t : Tree.Avl A),
        Tree.Avl.Ordered lt t ->
        (Tree.Binary.Contains b (Tree.Avl.convert.into.tree (Tree.Avl.remove compare a t))
          <-> Tree.Binary.Contains b (Tree.Avl.convert.into.tree t) /\ ~ (b = a))
  := @Tree.Avl.Law.removal.membership.

Example types_collection_all_delivers_tree_avl_removal_preservation_order
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop),
      Ordered compare lt ->
      forall (a : A) (t : Tree.Avl A), Tree.Avl.Ordered lt t -> Tree.Avl.Ordered lt (Tree.Avl.remove compare a t)
  := @Tree.Avl.Law.removal.preservation.order.

Example types_collection_all_delivers_tree_avl_removal_preservation_measurement
  : forall (A : Type) (compare : A -> A -> Comparison) (a : A) (t : Tree.Avl A),
      Tree.Avl.Measured t -> Tree.Avl.Measured (Tree.Avl.remove compare a t)
  := @Tree.Avl.Law.removal.preservation.measurement.

Example types_collection_all_delivers_tree_avl_removal_preservation_balance
  : forall (A : Type) (compare : A -> A -> Comparison) (a : A) (t : Tree.Avl A),
      Tree.Avl.Measured t -> Tree.Avl.Balanced t -> Tree.Avl.Balanced (Tree.Avl.remove compare a t)
  := @Tree.Avl.Law.removal.preservation.balance.

Example types_collection_all_delivers_tree_avl_removal_shrinkage
  : forall (A : Type) (compare : A -> A -> Comparison) (a : A) (t : Tree.Avl A),
      Tree.Avl.Measured t -> Tree.Avl.Balanced t ->
      Tree.Avl.height (Tree.Avl.remove compare a t) = Tree.Avl.height t
      \/ (++ (Tree.Avl.height (Tree.Avl.remove compare a t)))%nat0_fast = Tree.Avl.height t
  := @Tree.Avl.Law.removal.shrinkage.

Example types_collection_all_computes_tree_avl_test_valid
  : Tree.Avl.test.valid Nat0.compare
      (Tree.Avl.insert Nat0.compare 3%n0
        (Tree.Avl.insert Nat0.compare 2%n0 (Tree.Avl.insert Nat0.compare 1%n0 Tree.Avl.Leaf)))
    = true
    /\ Tree.Avl.test.measured (Tree.Avl.Node Tree.Avl.Leaf 1%n0 Tree.Avl.Leaf 7%nat0_fast_decimal)
        = false
    /\ Tree.Avl.test.balanced
        (Tree.Avl.Node
          (Tree.Avl.Node
            (Tree.Avl.Node Tree.Avl.Leaf 1%n0 Tree.Avl.Leaf 1%nat0_fast_decimal) 2%n0 Tree.Avl.Leaf
            2%nat0_fast_decimal)
          3%n0
          Tree.Avl.Leaf
          3%nat0_fast_decimal)
        = false
    /\ Tree.Avl.test.ordered Nat0.compare
        (Tree.Avl.Node
          (Tree.Avl.Node Tree.Avl.Leaf 3%n0 Tree.Avl.Leaf 1%nat0_fast_decimal) 2%n0 Tree.Avl.Leaf
          2%nat0_fast_decimal)
        = false
  := conjoin (Identity.reflexivity _),
      (conjoin (Identity.reflexivity _),
        (conjoin (Identity.reflexivity _), (Identity.reflexivity _))).

Example types_collection_all_delivers_tree_avl_measurement_reflection
  : forall (A : Type) (t : Tree.Avl A), Assert (Tree.Avl.test.measured t) <-> Tree.Avl.Measured t
  := @Tree.Avl.Law.measurement.reflection.

Example types_collection_all_delivers_tree_avl_equilibrium_reflection
  : forall (A : Type) (t : Tree.Avl A), Assert (Tree.Avl.test.balanced t) <-> Tree.Avl.Balanced t
  := @Tree.Avl.Law.equilibrium.reflection.

Example types_collection_all_delivers_tree_avl_order_reflection
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop),
      Ordered compare lt ->
      forall (t : Tree.Avl A), Assert (Tree.Avl.test.ordered compare t) <-> Tree.Avl.Ordered lt t
  := @Tree.Avl.Law.order.reflection.

Example types_collection_all_delivers_tree_avl_validity_reflection
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop),
      Ordered compare lt ->
      forall (t : Tree.Avl A),
        Assert (Tree.Avl.test.valid compare t) <-> Tree.Avl.Measured t /\ Tree.Avl.Balanced t /\ Tree.Avl.Ordered lt t
  := @Tree.Avl.Law.validity.reflection.

Example types_collection_all_delivers_tree_avl_balancing_size
  : forall (A : Type) (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
      Tree.Binary.size (Tree.Avl.convert.into.tree (Tree.Avl.balance l a r))
      = Tree.Binary.size (Tree.Avl.convert.into.tree (Tree.Avl.node l a r))
  := @Tree.Avl.Law.balancing.size.

Example types_collection_all_delivers_tree_avl_joining_size
  : forall (A : Type) (l : Tree.Avl A) (r : Tree.Avl A),
      Tree.Binary.size (Tree.Avl.convert.into.tree (Tree.Avl.join l r))
      = (Tree.Binary.size (Tree.Avl.convert.into.tree l)
          + Tree.Binary.size (Tree.Avl.convert.into.tree r))%nat0_fast
  := @Tree.Avl.Law.joining.size.

Example types_collection_all_delivers_tree_avl_insertion_size_growth
  : forall (A : Type) (compare : A -> A -> Comparison) (a : A) (t : Tree.Avl A),
      Tree.Avl.test.member compare a t = false ->
      Tree.Binary.size (Tree.Avl.convert.into.tree (Tree.Avl.insert compare a t))
      = (++ (Tree.Binary.size (Tree.Avl.convert.into.tree t)))%nat0_fast
  := @Tree.Avl.Law.insertion.size.growth.

Example types_collection_all_delivers_tree_avl_removal_size_shrinkage
  : forall (A : Type) (compare : A -> A -> Comparison) (a : A) (t : Tree.Avl A),
      Tree.Avl.test.member compare a t = true ->
      (++ (Tree.Binary.size (Tree.Avl.convert.into.tree (Tree.Avl.remove compare a t))))%nat0_fast
      = Tree.Binary.size (Tree.Avl.convert.into.tree t)
  := @Tree.Avl.Law.removal.size.shrinkage.

Example types_collection_all_computes_tree_avl_insert_present_size
  : Tree.Binary.size
      (Tree.Avl.convert.into.tree
        (Tree.Avl.insert Nat0.compare 1%n0 (Tree.Avl.insert Nat0.compare 1%n0 Tree.Avl.Leaf)))
    = 1%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_collection_all_computes_tree_avl_map
  : Tree.Avl.map (fun (n : Nat0) . (n + 1)%n0)
      (Tree.Avl.insert Nat0.compare 2%n0 (Tree.Avl.insert Nat0.compare 1%n0 Tree.Avl.Leaf))
    = Tree.Avl.Node Tree.Avl.Leaf 2%n0
        (Tree.Avl.Node Tree.Avl.Leaf 3%n0 Tree.Avl.Leaf 1%nat0_fast_decimal) 2%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_collection_all_delivers_tree_avl_mapping_invariance_height
  : forall (A : Type) (B : Type) (f : A -> B) (t : Tree.Avl A),
      Tree.Avl.height (Tree.Avl.map f t) = Tree.Avl.height t
  := @Tree.Avl.Law.mapping.invariance.height.

Example types_collection_all_delivers_tree_avl_mapping_commutation_construction
  : forall (A : Type) (B : Type) (f : A -> B) (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
      Tree.Avl.map f (Tree.Avl.node l a r) = Tree.Avl.node (Tree.Avl.map f l) (f a) (Tree.Avl.map f r)
  := @Tree.Avl.Law.mapping.commutation.construction.

Example types_collection_all_delivers_tree_avl_mapping_commutation_rotation_right
  : forall (A : Type) (B : Type) (f : A -> B) (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
      Tree.Avl.map f (Tree.Avl.rotate.right l a r) = Tree.Avl.rotate.right (Tree.Avl.map f l) (f a) (Tree.Avl.map f r)
  := @Tree.Avl.Law.mapping.commutation.rotation.right.

Example types_collection_all_delivers_tree_avl_mapping_commutation_rotation_left
  : forall (A : Type) (B : Type) (f : A -> B) (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
      Tree.Avl.map f (Tree.Avl.rotate.left l a r) = Tree.Avl.rotate.left (Tree.Avl.map f l) (f a) (Tree.Avl.map f r)
  := @Tree.Avl.Law.mapping.commutation.rotation.left.

Example types_collection_all_delivers_tree_avl_mapping_commutation_balancing
  : forall (A : Type) (B : Type) (f : A -> B) (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
      Tree.Avl.map f (Tree.Avl.balance l a r) = Tree.Avl.balance (Tree.Avl.map f l) (f a) (Tree.Avl.map f r)
  := @Tree.Avl.Law.mapping.commutation.balancing.

Example types_collection_all_delivers_tree_avl_mapping_commutation_popping_minimum
  : forall (A : Type) (B : Type) (f : A -> B) (t : Tree.Avl A),
      Tree.Avl.pop.minimum (Tree.Avl.map f t) = Option.map (Product.map.both f (Tree.Avl.map f)) (Tree.Avl.pop.minimum t)
  := @Tree.Avl.Law.mapping.commutation.popping.minimum.

Example types_collection_all_delivers_tree_avl_mapping_commutation_joining
  : forall (A : Type) (B : Type) (f : A -> B) (l : Tree.Avl A) (r : Tree.Avl A),
      Tree.Avl.map f (Tree.Avl.join l r) = Tree.Avl.join (Tree.Avl.map f l) (Tree.Avl.map f r)
  := @Tree.Avl.Law.mapping.commutation.joining.

Example types_collection_all_delivers_tree_avl_mapping_commutation_conversion_tree
  : forall (A : Type) (B : Type) (f : A -> B) (t : Tree.Avl A),
      Tree.Avl.convert.into.tree (Tree.Avl.map f t) = Tree.Binary.map f (Tree.Avl.convert.into.tree t)
  := @Tree.Avl.Law.mapping.commutation.conversion.tree.

Example types_collection_all_delivers_tree_avl_mapping_preservation_measurement
  : forall (A : Type) (B : Type) (f : A -> B) (t : Tree.Avl A),
      Tree.Avl.Measured t -> Tree.Avl.Measured (Tree.Avl.map f t)
  := @Tree.Avl.Law.mapping.preservation.measurement.

Example types_collection_all_delivers_tree_avl_mapping_preservation_balance
  : forall (A : Type) (B : Type) (f : A -> B) (t : Tree.Avl A),
      Tree.Avl.Balanced t -> Tree.Avl.Balanced (Tree.Avl.map f t)
  := @Tree.Avl.Law.mapping.preservation.balance.

Example types_collection_all_delivers_tree_avl_mapping_preservation_size
  : forall (A : Type) (B : Type) (f : A -> B) (t : Tree.Avl A),
      Tree.Binary.size (Tree.Avl.convert.into.tree (Tree.Avl.map f t))
      = Tree.Binary.size (Tree.Avl.convert.into.tree t)
  := @Tree.Avl.Law.mapping.preservation.size.

Example types_collection_all_delivers_tree_avl_mapping_preservation_membership
  : forall (A : Type) (B : Type) (f : A -> B) (a : A) (t : Tree.Avl A),
      Tree.Binary.Contains a (Tree.Avl.convert.into.tree t)
      -> Tree.Binary.Contains (f a) (Tree.Avl.convert.into.tree (Tree.Avl.map f t))
  := @Tree.Avl.Law.mapping.preservation.membership.

Example types_collection_all_delivers_tree_avl_contains
  : forall (A : Type) (a : A) (t : Tree.Avl A),
      Tree.Avl.Contains a t = Tree.Binary.Contains a (Tree.Avl.convert.into.tree t)
  := fun (A : Type) (a : A) (t : Tree.Avl A) .
      Identity.reflexivity (Tree.Binary.Contains a (Tree.Avl.convert.into.tree t)).

Example types_collection_all_delivers_tree_avl_sized
  : forall (A : Type) (t : Tree.Avl A),
      Sized.cardinality t = Tree.Binary.size (Tree.Avl.convert.into.tree t)
  := fun (A : Type) (t : Tree.Avl A) .
      Identity.reflexivity (Tree.Binary.size (Tree.Avl.convert.into.tree t)).

Example types_collection_all_delivers_tree_avl_container
  : forall (A : Type) (a : A) (t : Tree.Avl A), Container.Contains a t = Tree.Avl.Contains a t
  := fun (A : Type) (a : A) (t : Tree.Avl A) . Identity.reflexivity (Tree.Avl.Contains a t).

Example types_collection_all_computes_tree_avl_iterable
  : List.convert.from.iterator
      (Iterable.seed
        (Tree.Avl.insert Nat0.compare 2%n0
          (Tree.Avl.insert Nat0.compare 1%n0 (Tree.Avl.insert Nat0.compare 3%n0 Tree.Avl.Leaf))))
    = (1%n0 :: 2%n0 :: 3%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_tree_avl_iteration_specification
  : forall (A : Type) (t : Tree.Avl A),
      List.convert.from.iterator (Iterable.seed t)
      = Tree.Binary.convert.into.list (Tree.Avl.convert.into.tree t)
  := @Tree.Avl.Law.iteration.specification.

Example types_collection_all_delivers_tree_avl_membership_notation
  : (Tree.Avl.insert Nat0.compare 2%n0 (Tree.Avl.insert Nat0.compare 1%n0 Tree.Avl.Leaf)
      contains_member 2%n0)%container.
Proof.
  simpl Container.Contains, Tree_Avl_container, Tree.Avl.Contains in |- *.
  simpl in |- *.
  ipso (disjoin _, (disjoin _, (disjoin _, (disjoin (refl 2%n0), _)))).
Qed.

Example types_collection_all_computes_tree_heap_min_pop
  : Option.map Product.first
      (Tree.Heap.Min.pop Nat0.less_than_or_equal_to
        (Tree.Heap.Min.push Nat0.less_than_or_equal_to 2%n0
          (Tree.Heap.Min.push Nat0.less_than_or_equal_to 1%n0
            (Tree.Heap.Min.push Nat0.less_than_or_equal_to 3%n0 Tree.Heap.Leaf))))
    = Some 1%n0
  := Identity.reflexivity _.

Example types_collection_all_computes_tree_heap_max_pop
  : Option.map Product.first
      (Tree.Heap.Max.pop Nat0.less_than_or_equal_to
        (Tree.Heap.Max.push Nat0.less_than_or_equal_to 2%n0
          (Tree.Heap.Max.push Nat0.less_than_or_equal_to 1%n0
            (Tree.Heap.Max.push Nat0.less_than_or_equal_to 3%n0 Tree.Heap.Leaf))))
    = Some 3%n0
  := Identity.reflexivity _.

Example types_collection_all_computes_tree_heap_top
  : Tree.Heap.top
      (Tree.Heap.Min.merge Nat0.less_than_or_equal_to
        (Tree.Heap.Min.push Nat0.less_than_or_equal_to 4%n0 Tree.Heap.Leaf)
        (Tree.Heap.Min.push Nat0.less_than_or_equal_to 2%n0 Tree.Heap.Leaf))
    = Some 2%n0
  := Identity.reflexivity _.

Example types_collection_all_delivers_tree_heap_min_merging_preservation_order
  : forall (A : Type) (le : A -> A -> Bool),
      (forall (a : A) (b : A), le a b = true \/ le b a = true) ->
      (forall (a : A) (b : A) (c : A), le a b = true -> le b c = true -> le a c = true) ->
      forall (h1 : Tree.Heap A) (h2 : Tree.Heap A),
        Tree.Heap.Min.Ordered le h1 -> Tree.Heap.Min.Ordered le h2
        -> Tree.Heap.Min.Ordered le (Tree.Heap.Min.merge le h1 h2)
  := @Tree.Heap.Min.Law.merging.preservation.order.

Example types_collection_all_delivers_tree_heap_min_merging_preservation_rank
  : forall (A : Type) (le : A -> A -> Bool) (h1 : Tree.Heap A) (h2 : Tree.Heap A),
      Tree.Heap.Ranked h1 -> Tree.Heap.Ranked h2 -> Tree.Heap.Ranked (Tree.Heap.Min.merge le h1 h2)
  := @Tree.Heap.Min.Law.merging.preservation.rank.

Example types_collection_all_delivers_tree_heap_min_merging_counting
  : forall (A : Type) (le : A -> A -> Bool) (p : A -> Bool) (h1 : Tree.Heap A) (h2 : Tree.Heap A),
      List.count p (Tree.Heap.convert.into.list (Tree.Heap.Min.merge le h1 h2))
      = (List.count p (Tree.Heap.convert.into.list h1)
          + List.count p (Tree.Heap.convert.into.list h2))%nat0_fast
  := @Tree.Heap.Min.Law.merging.counting.

Example types_collection_all_delivers_tree_heap_min_top_minimality
  : forall (A : Type) (le : A -> A -> Bool),
      (forall (a : A) (b : A), le a b = true \/ le b a = true) ->
      forall (h : Tree.Heap A) (m : A),
        Tree.Heap.Min.Ordered le h -> Tree.Heap.top h = Some m
        -> Tree.Heap.All (fun (b : A) . le m b = true) h
  := @Tree.Heap.Min.Law.top.minimality.

Example types_collection_all_delivers_tree_heap_min_popping_counting
  : forall (A : Type) (le : A -> A -> Bool) (p : A -> Bool) (h : Tree.Heap A) (a : A)
      (h' : Tree.Heap A),
      Tree.Heap.Min.pop le h = Some (Product.introduction a h')
      -> List.count p (Tree.Heap.convert.into.list h)
        = List.count p (a :: Tree.Heap.convert.into.list h')%list
  := @Tree.Heap.Min.Law.popping.counting.

Example types_collection_all_delivers_tree_heap_max_top_maximality
  : forall (A : Type) (le : A -> A -> Bool),
      (forall (a : A) (b : A), le a b = true \/ le b a = true) ->
      forall (h : Tree.Heap A) (m : A),
        Tree.Heap.Max.Ordered le h -> Tree.Heap.top h = Some m
        -> Tree.Heap.All (fun (b : A) . le b m = true) h
  := @Tree.Heap.Max.Law.top.maximality.

Example types_collection_all_delivers_tree_heap_contains
  : forall (A : Type) (a : A) (h : Tree.Heap A),
      Tree.Heap.Contains a h = List.Contains a (Tree.Heap.convert.into.list h)
  := fun (A : Type) (a : A) (h : Tree.Heap A) .
      Identity.reflexivity (List.Contains a (Tree.Heap.convert.into.list h)).

Example types_collection_all_delivers_tree_heap_sized
  : forall (A : Type) (h : Tree.Heap A),
      Sized.cardinality h = List.length (Tree.Heap.convert.into.list h)
  := fun (A : Type) (h : Tree.Heap A) .
      Identity.reflexivity (List.length (Tree.Heap.convert.into.list h)).

Example types_collection_all_delivers_tree_heap_container
  : forall (A : Type) (a : A) (h : Tree.Heap A), Container.Contains a h = Tree.Heap.Contains a h
  := fun (A : Type) (a : A) (h : Tree.Heap A) . Identity.reflexivity (Tree.Heap.Contains a h).

Example types_collection_all_delivers_tree_heap_iteration_specification
  : forall (A : Type) (h : Tree.Heap A),
      List.convert.from.iterator (Iterable.seed h) = Tree.Heap.convert.into.list h
  := @Tree.Heap.Law.iteration.specification.

Example types_collection_all_delivers_tree_heap_membership_notation
  : (Tree.Heap.Min.push Nat0.less_than_or_equal_to 2%n0
      (Tree.Heap.Min.push Nat0.less_than_or_equal_to 1%n0 Tree.Heap.Leaf)
      contains_member 2%n0)%container.
Proof.
  simpl Container.Contains, Tree_Heap_container, Tree.Heap.Contains in |- *.
  simpl in |- *.
  ipso (disjoin (refl 2%n0), _).
Qed.

Example types_collection_all_delivers_menge_sorted
  : Menge.Sorted Nat0.compare
  := Menge.Sorted.empty Nat0.compare.

Example types_collection_all_computes_menge_sorted_convert_into_list
  : Menge.Sorted.convert.into.list
      (Menge.Sorted.insert 2%n0
        (Menge.Sorted.insert 3%n0 (Menge.Sorted.insert 1%n0 (Menge.Sorted.empty Nat0.compare))))
    = (1%n0 :: 2%n0 :: 3%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_menge_sorted_empty_notation
  : Menge.Sorted.empty Nat0.compare = ({})%menge
  := Identity.reflexivity _.

Example types_collection_all_computes_menge_sorted_literal
  : Menge.Sorted.convert.into.list (compare := Nat0.compare) { 3%n0, 1%n0, 3%n0 }
    = (1%n0 :: 3%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_menge_sorted_operation_notations
  : Menge.Sorted.convert.into.list (compare := Nat0.compare) ({ 1%n0, 2%n0 } ++ { 2%n0, 3%n0 })
    = (1%n0 :: 2%n0 :: 3%n0 :: [])%list
    /\ Menge.Sorted.convert.into.list (compare := Nat0.compare)
        ({ 1%n0, 2%n0 } ** { 2%n0, 3%n0 })
        = (2%n0 :: [])%list
    /\ Menge.Sorted.convert.into.list (compare := Nat0.compare)
        ({ 1%n0, 2%n0 } -- { 2%n0, 3%n0 })
        = (1%n0 :: [])%list
  := conjoin (Identity.reflexivity _),
      (conjoin (Identity.reflexivity _), (Identity.reflexivity _)).

Example types_collection_all_computes_menge_sorted_operation_words
  : Menge.Sorted.union (compare := Nat0.compare) { 1%n0, 2%n0 } { 2%n0, 3%n0 }
    = ({ 1%n0, 2%n0 } \union { 2%n0, 3%n0 })%menge
    /\ Menge.Sorted.intersection (compare := Nat0.compare) { 1%n0, 2%n0 } { 2%n0, 3%n0 }
        = ({ 1%n0, 2%n0 } \intersection { 2%n0, 3%n0 })%menge
    /\ Menge.Sorted.difference (compare := Nat0.compare) { 1%n0, 2%n0 } { 2%n0, 3%n0 }
        = ({ 1%n0, 2%n0 } \difference { 2%n0, 3%n0 })%menge
  := conjoin (Identity.reflexivity _),
      (conjoin (Identity.reflexivity _), (Identity.reflexivity _)).

Example types_collection_all_computes_menge_sorted_test_member
  : Menge.Sorted.test.member 3%n0
      (Menge.Sorted.insert 2%n0
        (Menge.Sorted.insert 3%n0 (Menge.Sorted.insert 1%n0 (Menge.Sorted.empty Nat0.compare))))
    = true
    /\ Menge.Sorted.test.member 4%n0
        (Menge.Sorted.insert 2%n0
          (Menge.Sorted.insert 3%n0 (Menge.Sorted.insert 1%n0 (Menge.Sorted.empty Nat0.compare))))
        = false
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_collection_all_computes_menge_sorted_insert_present
  : Menge.Sorted.insert 1%n0 (Menge.Sorted.insert 1%n0 (Menge.Sorted.empty Nat0.compare))
    = Menge.Sorted.insert 1%n0 (Menge.Sorted.empty Nat0.compare)
  := Menge.Sorted.Law.conversion.injectivity
      (Menge.Sorted.insert 1%n0 (Menge.Sorted.insert 1%n0 (Menge.Sorted.empty Nat0.compare)))
      (Menge.Sorted.insert 1%n0 (Menge.Sorted.empty Nat0.compare))
      (Identity.reflexivity _).

Example types_collection_all_delivers_menge_sorted_conversion_injectivity
  : forall (A : Type) (compare : A -> A -> Comparison) (s1 : Menge.Sorted compare) (s2 : Menge.Sorted compare),
      Menge.Sorted.convert.into.avl s1 = Menge.Sorted.convert.into.avl s2 -> s1 = s2
  := @Menge.Sorted.Law.conversion.injectivity.

Example types_collection_all_delivers_menge_sorted_emptiness
  : forall (A : Type) (compare : A -> A -> Comparison) (a : A),
      Menge.Sorted.test.member a (Menge.Sorted.empty compare) = false
  := @Menge.Sorted.Law.emptiness.

Example types_collection_all_delivers_menge_sorted_insertion_membership
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
      (C : Ordered compare lt) (a : A) (b : A) (s : Menge.Sorted compare),
      Menge.Sorted.test.member b (Menge.Sorted.insert a s) = true
      <-> b = a \/ Menge.Sorted.test.member b s = true
  := @Menge.Sorted.Law.insertion.membership.

Example types_collection_all_computes_menge_sorted_remove
  : Menge.Sorted.convert.into.list
      (Menge.Sorted.remove 2%n0
        (Menge.Sorted.insert 2%n0
          (Menge.Sorted.insert 3%n0 (Menge.Sorted.insert 1%n0 (Menge.Sorted.empty Nat0.compare)))))
    = (1%n0 :: 3%n0 :: [])%list
    /\ Menge.Sorted.size
        (Menge.Sorted.remove 2%n0
          (Menge.Sorted.insert 2%n0
            (Menge.Sorted.insert 3%n0 (Menge.Sorted.insert 1%n0 (Menge.Sorted.empty Nat0.compare)))))
        = 2%nat0_fast_decimal
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_collection_all_delivers_menge_sorted_removal_membership
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
      (C : Ordered compare lt) (a : A) (b : A) (s : Menge.Sorted compare),
      Menge.Sorted.test.member b (Menge.Sorted.remove a s) = true
      <-> Menge.Sorted.test.member b s = true /\ ~ (b = a)
  := @Menge.Sorted.Law.removal.membership.

Example types_collection_all_delivers_menge_sorted_conversion_size
  : forall (A : Type) (compare : A -> A -> Comparison) (s : Menge.Sorted compare),
      List.length (Menge.Sorted.convert.into.list s) = Menge.Sorted.size s
  := @Menge.Sorted.Law.conversion.size.

Example types_collection_all_delivers_menge_sorted_insertion_size_growth
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
      (C : Ordered compare lt) (a : A) (s : Menge.Sorted compare),
      Menge.Sorted.test.member a s = false ->
      Menge.Sorted.size (Menge.Sorted.insert a s) = (++ (Menge.Sorted.size s))%nat0_fast
  := @Menge.Sorted.Law.insertion.size.growth.

Example types_collection_all_delivers_menge_sorted_insertion_size_invariance
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
      (C : Ordered compare lt) (a : A) (s : Menge.Sorted compare),
      Menge.Sorted.test.member a s = true -> Menge.Sorted.size (Menge.Sorted.insert a s) = Menge.Sorted.size s
  := @Menge.Sorted.Law.insertion.size.invariance.

Example types_collection_all_delivers_menge_sorted_removal_size_shrinkage
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
      (C : Ordered compare lt) (a : A) (s : Menge.Sorted compare),
      Menge.Sorted.test.member a s = true ->
      (++ (Menge.Sorted.size (Menge.Sorted.remove a s)))%nat0_fast = Menge.Sorted.size s
  := @Menge.Sorted.Law.removal.size.shrinkage.

Example types_collection_all_delivers_menge_sorted_removal_size_invariance
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
      (C : Ordered compare lt) (a : A) (s : Menge.Sorted compare),
      Menge.Sorted.test.member a s = false -> Menge.Sorted.size (Menge.Sorted.remove a s) = Menge.Sorted.size s
  := @Menge.Sorted.Law.removal.size.invariance.

Example types_collection_all_computes_menge_sorted_convert_from_list_fold
  : Menge.Sorted.convert.into.list
      (Menge.Sorted.convert.from.list Nat0.compare (3%n0 :: 1%n0 :: 3%n0 :: 2%n0 :: [])%list)
    = (1%n0 :: 2%n0 :: 3%n0 :: [])%list
    /\ Menge.Sorted.fold
        (fun (acc : Nat0) (a : Nat0) . (acc + a)%n0) 0%n0
        (Menge.Sorted.convert.from.list Nat0.compare (3%n0 :: 1%n0 :: 3%n0 :: 2%n0 :: [])%list)
        = 6%n0
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_collection_all_delivers_menge_sorted_conversion_list_emptiness
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop) (C : Ordered compare lt),
      @Menge.Sorted.convert.from.list A compare lt C []%list = Menge.Sorted.empty compare
  := @Menge.Sorted.Law.conversion.list.emptiness.

Example types_collection_all_delivers_menge_sorted_conversion_list_appending
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
      (C : Ordered compare lt) (l : List A) (a : A),
      Menge.Sorted.convert.from.list compare (List.append l a)
      = Menge.Sorted.insert a (Menge.Sorted.convert.from.list compare l)
  := @Menge.Sorted.Law.conversion.list.appending.

Example types_collection_all_delivers_menge_sorted_conversion_list_membership
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
      (C : Ordered compare lt) (a : A) (l : List A),
      Menge.Sorted.test.member a (Menge.Sorted.convert.from.list compare l) = true <-> (l contains_member a)%container
  := @Menge.Sorted.Law.conversion.list.membership.

Example types_collection_all_computes_menge_sorted_operations
  : Menge.Sorted.convert.into.list
      (Menge.Sorted.union
        (Menge.Sorted.convert.from.list Nat0.compare (1%n0 :: 2%n0 :: 3%n0 :: [])%list)
        (Menge.Sorted.convert.from.list Nat0.compare (3%n0 :: 4%n0 :: [])%list))
    = (1%n0 :: 2%n0 :: 3%n0 :: 4%n0 :: [])%list
    /\ Menge.Sorted.convert.into.list
        (Menge.Sorted.intersection
          (Menge.Sorted.convert.from.list Nat0.compare (1%n0 :: 2%n0 :: 3%n0 :: [])%list)
          (Menge.Sorted.convert.from.list Nat0.compare (3%n0 :: 4%n0 :: [])%list))
        = (3%n0 :: [])%list
    /\ Menge.Sorted.convert.into.list
        (Menge.Sorted.difference
          (Menge.Sorted.convert.from.list Nat0.compare (1%n0 :: 2%n0 :: 3%n0 :: [])%list)
          (Menge.Sorted.convert.from.list Nat0.compare (3%n0 :: 4%n0 :: [])%list))
        = (1%n0 :: 2%n0 :: [])%list
    /\ Menge.Sorted.test.included
        (Menge.Sorted.convert.from.list Nat0.compare (2%n0 :: 3%n0 :: [])%list)
        (Menge.Sorted.convert.from.list Nat0.compare (1%n0 :: 2%n0 :: 3%n0 :: [])%list)
        = true
  := conjoin (Identity.reflexivity _),
      (conjoin (Identity.reflexivity _),
        (conjoin (Identity.reflexivity _), (Identity.reflexivity _))).

Example types_collection_all_delivers_menge_sorted_insertion_iteration_membership
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
      (C : Ordered compare lt) (a : A) (s0 : Menge.Sorted compare) (k : List A),
      Menge.Sorted.test.member a
        (List.fold.left (fun (u : Menge.Sorted compare) (b : A) . Menge.Sorted.insert b u) s0 k)
      = true
      <-> Menge.Sorted.test.member a s0 = true \/ (k contains_member a)%container
  := @Menge.Sorted.Law.insertion.iteration.membership.

Example types_collection_all_delivers_menge_sorted_conversion_membership
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
      (C : Ordered compare lt) (a : A) (s : Menge.Sorted compare),
      Menge.Sorted.test.member a s = true <-> (Menge.Sorted.convert.into.list s contains_member a)%container
  := @Menge.Sorted.Law.conversion.membership.

Example types_collection_all_delivers_menge_sorted_filtering_membership
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
      (C : Ordered compare lt) (p : A -> Bool) (b : A) (s : Menge.Sorted compare),
      Menge.Sorted.test.member b (Menge.Sorted.filter p s) = true
      <-> Menge.Sorted.test.member b s = true /\ p b = true
  := @Menge.Sorted.Law.filtering.membership.

Example types_collection_all_delivers_menge_sorted_filtering_size_bound
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
      (C : Ordered compare lt) (p : A -> Bool) (s : Menge.Sorted compare),
      (Menge.Sorted.size (Menge.Sorted.filter p s) <= Menge.Sorted.size s)%nat0_fast
  := @Menge.Sorted.Law.filtering.size.bound.

Example types_collection_all_delivers_menge_sorted_union_membership
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
      (C : Ordered compare lt) (b : A) (s : Menge.Sorted compare) (t : Menge.Sorted compare),
      Menge.Sorted.test.member b (Menge.Sorted.union s t) = true
      <-> Menge.Sorted.test.member b s = true \/ Menge.Sorted.test.member b t = true
  := @Menge.Sorted.Law.union.membership.

Example types_collection_all_delivers_menge_sorted_union_size_extensivity
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
      (C : Ordered compare lt) (s : Menge.Sorted compare) (t : Menge.Sorted compare),
      (Menge.Sorted.size s <= Menge.Sorted.size (Menge.Sorted.union s t))%nat0_fast
  := @Menge.Sorted.Law.union.size.extensivity.

Example types_collection_all_delivers_menge_sorted_intersection_membership
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
      (C : Ordered compare lt) (b : A) (s : Menge.Sorted compare) (t : Menge.Sorted compare),
      Menge.Sorted.test.member b (Menge.Sorted.intersection s t) = true
      <-> Menge.Sorted.test.member b s = true /\ Menge.Sorted.test.member b t = true
  := @Menge.Sorted.Law.intersection.membership.

Example types_collection_all_delivers_menge_sorted_intersection_size_bound
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
      (C : Ordered compare lt) (s : Menge.Sorted compare) (t : Menge.Sorted compare),
      (Menge.Sorted.size (Menge.Sorted.intersection s t) <= Menge.Sorted.size s)%nat0_fast
  := @Menge.Sorted.Law.intersection.size.bound.

Example types_collection_all_delivers_menge_sorted_difference_membership
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
      (C : Ordered compare lt) (b : A) (s : Menge.Sorted compare) (t : Menge.Sorted compare),
      Menge.Sorted.test.member b (Menge.Sorted.difference s t) = true
      <-> Menge.Sorted.test.member b s = true /\ Menge.Sorted.test.member b t = false
  := @Menge.Sorted.Law.difference.membership.

Example types_collection_all_delivers_menge_sorted_inclusion_reflection
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
      (C : Ordered compare lt) (s : Menge.Sorted compare) (t : Menge.Sorted compare),
      Menge.Sorted.test.included s t = true
      <-> (forall (x : A), Menge.Sorted.test.member x s = true -> Menge.Sorted.test.member x t = true)
  := @Menge.Sorted.Law.inclusion.reflection.

Example types_collection_all_delivers_menge_sorted_inclusion_reflexivity
  : forall (A : Type) (compare : A -> A -> Comparison) (s : Menge.Sorted compare),
      Menge.Sorted.Included s s
  := @Menge.Sorted.Law.inclusion.reflexivity.

Example types_collection_all_delivers_menge_sorted_inclusion_transitivity
  : forall (A : Type) (compare : A -> A -> Comparison) (s : Menge.Sorted compare) (t : Menge.Sorted compare)
      (u : Menge.Sorted compare),
      Menge.Sorted.Included s t -> Menge.Sorted.Included t u -> Menge.Sorted.Included s u
  := @Menge.Sorted.Law.inclusion.transitivity.

Example types_collection_all_delivers_menge_sorted_intersection_infimum
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
      (C : Ordered compare lt) (s : Menge.Sorted compare) (t : Menge.Sorted compare) (u : Menge.Sorted compare),
      Menge.Sorted.Included u (Menge.Sorted.intersection s t)
      <-> (Menge.Sorted.Included u s /\ Menge.Sorted.Included u t)
  := @Menge.Sorted.Law.intersection.infimum.

Example types_collection_all_delivers_menge_sorted_union_supremum
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
      (C : Ordered compare lt) (s : Menge.Sorted compare) (t : Menge.Sorted compare) (u : Menge.Sorted compare),
      Menge.Sorted.Included (Menge.Sorted.union s t) u
      <-> (Menge.Sorted.Included s u /\ Menge.Sorted.Included t u)
  := @Menge.Sorted.Law.union.supremum.

Example types_collection_all_delivers_menge_sorted_intersection_union_lattice
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
      (C : Ordered compare lt) (s : Menge.Sorted compare) (t : Menge.Sorted compare) (u : Menge.Sorted compare),
      Menge.Sorted.Included u (Menge.Sorted.intersection s t)
      <-> (Menge.Sorted.Included u s /\ Menge.Sorted.Included u t)
  := fun (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop) (C : Ordered compare lt) .
      Lattice.infimum.

Example types_collection_all_delivers_menge_sorted_lattice_meeting_commutativity
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
      (C : Ordered compare lt) (s : Menge.Sorted compare) (t : Menge.Sorted compare),
      Menge.Sorted.Included (Menge.Sorted.intersection s t) (Menge.Sorted.intersection t s)
      /\ Menge.Sorted.Included (Menge.Sorted.intersection t s) (Menge.Sorted.intersection s t)
  := fun (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop) (C : Ordered compare lt)
      (s : Menge.Sorted compare) (t : Menge.Sorted compare) .
      Lattice.Law.meeting.commutativity s t.

Example types_collection_all_delivers_menge_sorted_inclusion_bottom
  : forall (A : Type) (compare : A -> A -> Comparison) (s : Menge.Sorted compare),
      Menge.Sorted.Included (Menge.Sorted.empty compare) s
  := @Menge.Sorted.Law.inclusion.bottom.

Example types_collection_all_delivers_menge_sorted_intersection_union_bounded_below_lattice
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop) (C : Ordered compare lt),
      Lattice.Bounded.Below (@Menge.Sorted.Included A compare) (@Menge.Sorted.intersection A compare lt C)
        (@Menge.Sorted.union A compare lt C) (Menge.Sorted.empty compare)
  := fun (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop) (C : Ordered compare lt) .
      _.

Example types_collection_all_delivers_menge_sorted_intersection_union_distributive_lattice
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop) (C : Ordered compare lt),
      Lattice.Distributive (@Menge.Sorted.Included A compare) (@Menge.Sorted.intersection A compare lt C)
        (@Menge.Sorted.union A compare lt C)
  := fun (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop) (C : Ordered compare lt) .
      _.

Example types_collection_all_delivers_menge_sorted_lattice_joining_right_identity
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
      (C : Ordered compare lt) (s : Menge.Sorted compare),
      Menge.Sorted.Included (Menge.Sorted.union s (Menge.Sorted.empty compare)) s
      /\ Menge.Sorted.Included s (Menge.Sorted.union s (Menge.Sorted.empty compare))
  := fun (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop) (C : Ordered compare lt)
      (s : Menge.Sorted compare) .
      Lattice.Bounded.Below.Law.joining.right.identity s.

Example types_collection_all_delivers_menge_sorted_lattice_distributivity
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
      (C : Ordered compare lt) (s : Menge.Sorted compare) (t : Menge.Sorted compare) (u : Menge.Sorted compare),
      Menge.Sorted.Included
        (Menge.Sorted.intersection s (Menge.Sorted.union t u))
        (Menge.Sorted.union (Menge.Sorted.intersection s t) (Menge.Sorted.intersection s u))
      /\ Menge.Sorted.Included
          (Menge.Sorted.union (Menge.Sorted.intersection s t) (Menge.Sorted.intersection s u))
          (Menge.Sorted.intersection s (Menge.Sorted.union t u))
  := fun (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop) (C : Ordered compare lt)
      (s : Menge.Sorted compare) (t : Menge.Sorted compare) (u : Menge.Sorted compare) .
      Lattice.Distributive.Law.meeting.left.distributivity.over.joining s t u.

Example types_collection_all_delivers_menge_sorted_contains
  : forall (A : Type) (compare : A -> A -> Comparison) (a : A) (s : Menge.Sorted compare),
      Menge.Sorted.Contains a s = (Menge.Sorted.test.member a s = true)
  := fun (A : Type) (compare : A -> A -> Comparison) (a : A) (s : Menge.Sorted compare) .
      Identity.reflexivity (Menge.Sorted.test.member a s = true).

Example types_collection_all_delivers_menge_sorted_sized
  : forall (A : Type) (compare : A -> A -> Comparison) (s : Menge.Sorted compare),
      Sized.cardinality s = Menge.Sorted.size s
  := fun (A : Type) (compare : A -> A -> Comparison) (s : Menge.Sorted compare) .
      Identity.reflexivity (Menge.Sorted.size s).

Example types_collection_all_delivers_menge_sorted_container
  : forall (A : Type) (compare : A -> A -> Comparison) (a : A) (s : Menge.Sorted compare),
      Container.Contains a s = Menge.Sorted.Contains a s
  := fun (A : Type) (compare : A -> A -> Comparison) (a : A) (s : Menge.Sorted compare) .
      Identity.reflexivity (Menge.Sorted.Contains a s).

Example types_collection_all_computes_menge_sorted_iterable
  : List.convert.from.iterator
      (Iterable.seed (Menge.Sorted.convert.from.list Nat0.compare (3%n0 :: 1%n0 :: 2%n0 :: [])%list))
    = (1%n0 :: 2%n0 :: 3%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_menge_sorted_iteration_specification
  : forall (A : Type) (compare : A -> A -> Comparison) (s : Menge.Sorted compare),
      List.convert.from.iterator (Iterable.seed s) = Menge.Sorted.convert.into.list s
  := @Menge.Sorted.Law.iteration.specification.

Example types_collection_all_delivers_menge_sorted_membership_notation
  : (Menge.Sorted.insert 2%n0 (Menge.Sorted.insert 1%n0 (Menge.Sorted.empty Nat0.compare))
      contains_member 2%n0)%container
  := Identity.reflexivity true.

Example types_collection_all_computes_menge_sorted_test_equivalent
  : Menge.Sorted.test.equivalent
      (Menge.Sorted.insert 4%n0 (Menge.Sorted.insert 3%n0
        (Menge.Sorted.insert 2%n0 (Menge.Sorted.insert 1%n0 (Menge.Sorted.empty Nat0.compare)))))
      (Menge.Sorted.insert 3%n0 (Menge.Sorted.insert 4%n0
        (Menge.Sorted.insert 2%n0 (Menge.Sorted.insert 1%n0 (Menge.Sorted.empty Nat0.compare)))))
    = true
    /\ Menge.Sorted.test.equivalent
        (Menge.Sorted.insert 1%n0 (Menge.Sorted.empty Nat0.compare))
        (Menge.Sorted.insert 2%n0 (Menge.Sorted.empty Nat0.compare))
        = false
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_collection_all_computes_menge_sorted_equal_to
  : Menge.Sorted.equal_to (Ordered.equal_to Nat0.compare)
      (Menge.Sorted.insert 4%n0 (Menge.Sorted.insert 3%n0
        (Menge.Sorted.insert 2%n0 (Menge.Sorted.insert 1%n0 (Menge.Sorted.empty Nat0.compare)))))
      (Menge.Sorted.insert 3%n0 (Menge.Sorted.insert 4%n0
        (Menge.Sorted.insert 2%n0 (Menge.Sorted.insert 1%n0 (Menge.Sorted.empty Nat0.compare)))))
    = false
  := Identity.reflexivity _.

Example types_collection_all_delivers_menge_sorted_equivalent_equivalence
  : Equivalence (@Menge.Sorted.Equivalent Nat0 Nat0.compare)
  := _.

Example types_collection_all_delivers_menge_sorted_equivalence_reflection
  : forall (s : Menge.Sorted Nat0.compare) (t : Menge.Sorted Nat0.compare),
      Menge.Sorted.test.equivalent s t = true <-> Menge.Sorted.Equivalent s t
  := Menge.Sorted.Law.equivalence.reflection.

Example types_collection_all_delivers_menge_sorted_equivalence_lattice
  : forall (s : Menge.Sorted Nat0.compare) (t : Menge.Sorted Nat0.compare),
      Menge.Sorted.Equivalent s t <-> Lattice.Equivalent s t
  := Menge.Sorted.Law.equivalence.lattice.

Example types_collection_all_delivers_menge_sorted_insertion_commutation
  : forall (a : Nat0) (b : Nat0) (s : Menge.Sorted Nat0.compare),
      Menge.Sorted.Equivalent
        (Menge.Sorted.insert a (Menge.Sorted.insert b s)) (Menge.Sorted.insert b (Menge.Sorted.insert a s))
  := Menge.Sorted.Law.insertion.commutation.

Example types_collection_all_delivers_menge_sorted_insertion_congruence
  : forall (a : Nat0) (s : Menge.Sorted Nat0.compare) (s' : Menge.Sorted Nat0.compare),
      Menge.Sorted.Equivalent s s' ->
      Menge.Sorted.Equivalent (Menge.Sorted.insert a s) (Menge.Sorted.insert a s')
  := Menge.Sorted.Law.insertion.congruence.

Example types_collection_all_delivers_menge_sorted_removal_congruence
  : forall (a : Nat0) (s : Menge.Sorted Nat0.compare) (s' : Menge.Sorted Nat0.compare),
      Menge.Sorted.Equivalent s s' ->
      Menge.Sorted.Equivalent (Menge.Sorted.remove a s) (Menge.Sorted.remove a s')
  := Menge.Sorted.Law.removal.congruence.

Example types_collection_all_delivers_menge_sorted_filtering_congruence
  : forall (p : Nat0 -> Bool) (s : Menge.Sorted Nat0.compare) (s' : Menge.Sorted Nat0.compare),
      Menge.Sorted.Equivalent s s' ->
      Menge.Sorted.Equivalent (Menge.Sorted.filter p s) (Menge.Sorted.filter p s')
  := Menge.Sorted.Law.filtering.congruence.

Example types_collection_all_delivers_menge_sorted_union_congruence
  : forall (s : Menge.Sorted Nat0.compare) (s' : Menge.Sorted Nat0.compare)
      (t : Menge.Sorted Nat0.compare) (t' : Menge.Sorted Nat0.compare),
      Menge.Sorted.Equivalent s s' -> Menge.Sorted.Equivalent t t' ->
      Menge.Sorted.Equivalent (Menge.Sorted.union s t) (Menge.Sorted.union s' t')
  := Menge.Sorted.Law.union.congruence.

Example types_collection_all_delivers_menge_sorted_intersection_congruence
  : forall (s : Menge.Sorted Nat0.compare) (s' : Menge.Sorted Nat0.compare)
      (t : Menge.Sorted Nat0.compare) (t' : Menge.Sorted Nat0.compare),
      Menge.Sorted.Equivalent s s' -> Menge.Sorted.Equivalent t t' ->
      Menge.Sorted.Equivalent (Menge.Sorted.intersection s t) (Menge.Sorted.intersection s' t')
  := Menge.Sorted.Law.intersection.congruence.

Example types_collection_all_delivers_menge_sorted_difference_congruence
  : forall (s : Menge.Sorted Nat0.compare) (s' : Menge.Sorted Nat0.compare)
      (t : Menge.Sorted Nat0.compare) (t' : Menge.Sorted Nat0.compare),
      Menge.Sorted.Equivalent s s' -> Menge.Sorted.Equivalent t t' ->
      Menge.Sorted.Equivalent (Menge.Sorted.difference s t) (Menge.Sorted.difference s' t')
  := Menge.Sorted.Law.difference.congruence.

Example types_collection_all_computes_menge_sorted_lookups
  : Menge.Sorted.minimum
      (Menge.Sorted.convert.from.list Nat0.compare (3%n0 :: 1%n0 :: 5%n0 :: [])%list)
    = Some 1%n0
    /\ Menge.Sorted.maximum
        (Menge.Sorted.convert.from.list Nat0.compare (3%n0 :: 1%n0 :: 5%n0 :: [])%list)
        = Some 5%n0
    /\ Menge.Sorted.floor 4%n0
        (Menge.Sorted.convert.from.list Nat0.compare (3%n0 :: 1%n0 :: 5%n0 :: [])%list)
        = Some 3%n0
    /\ Menge.Sorted.ceiling 4%n0
        (Menge.Sorted.convert.from.list Nat0.compare (3%n0 :: 1%n0 :: 5%n0 :: [])%list)
        = Some 5%n0
    /\ Menge.Sorted.ceiling 6%n0
        (Menge.Sorted.convert.from.list Nat0.compare (3%n0 :: 1%n0 :: 5%n0 :: [])%list)
        = None
  := conjoin (Identity.reflexivity _),
      (conjoin (Identity.reflexivity _),
        (conjoin (Identity.reflexivity _),
          (conjoin (Identity.reflexivity _), (Identity.reflexivity _)))).

Example types_collection_all_delivers_menge_sorted_minimum_absence_specification
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
      (C : Ordered compare lt) (s : Menge.Sorted compare),
      Menge.Sorted.minimum s = None <-> (forall (a : A), Menge.Sorted.test.member a s = false)
  := @Menge.Sorted.Law.minimum.absence.specification.

Example types_collection_all_delivers_menge_sorted_minimum_specification
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
      (C : Ordered compare lt) (a : A) (s : Menge.Sorted compare),
      Menge.Sorted.minimum s = Some a
      <-> Menge.Sorted.test.member a s = true
          /\ (forall (b : A), Menge.Sorted.test.member b s = true -> Closure.Reflexive lt a b)
  := @Menge.Sorted.Law.minimum.specification.

Example types_collection_all_delivers_menge_sorted_maximum_absence_specification
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
      (C : Ordered compare lt) (s : Menge.Sorted compare),
      Menge.Sorted.maximum s = None <-> (forall (a : A), Menge.Sorted.test.member a s = false)
  := @Menge.Sorted.Law.maximum.absence.specification.

Example types_collection_all_delivers_menge_sorted_maximum_specification
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
      (C : Ordered compare lt) (a : A) (s : Menge.Sorted compare),
      Menge.Sorted.maximum s = Some a
      <-> Menge.Sorted.test.member a s = true
          /\ (forall (b : A), Menge.Sorted.test.member b s = true -> Closure.Reflexive lt b a)
  := @Menge.Sorted.Law.maximum.specification.

Example types_collection_all_delivers_menge_sorted_floor_absence_specification
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
      (C : Ordered compare lt) (a : A) (s : Menge.Sorted compare),
      Menge.Sorted.floor a s = None
      <-> (forall (b : A), Menge.Sorted.test.member b s = true -> lt a b)
  := @Menge.Sorted.Law.floor.absence.specification.

Example types_collection_all_delivers_menge_sorted_floor_specification
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
      (C : Ordered compare lt) (a : A) (b : A) (s : Menge.Sorted compare),
      Menge.Sorted.floor a s = Some b
      <-> Menge.Sorted.test.member b s = true
          /\ Closure.Reflexive lt b a
          /\ (forall (c : A),
                lt b c -> Closure.Reflexive lt c a -> Menge.Sorted.test.member c s = false)
  := @Menge.Sorted.Law.floor.specification.

Example types_collection_all_delivers_menge_sorted_ceiling_absence_specification
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
      (C : Ordered compare lt) (a : A) (s : Menge.Sorted compare),
      Menge.Sorted.ceiling a s = None
      <-> (forall (b : A), Menge.Sorted.test.member b s = true -> lt b a)
  := @Menge.Sorted.Law.ceiling.absence.specification.

Example types_collection_all_delivers_menge_sorted_ceiling_specification
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
      (C : Ordered compare lt) (a : A) (b : A) (s : Menge.Sorted compare),
      Menge.Sorted.ceiling a s = Some b
      <-> Menge.Sorted.test.member b s = true
          /\ Closure.Reflexive lt a b
          /\ (forall (c : A),
                lt c b -> Closure.Reflexive lt a c -> Menge.Sorted.test.member c s = false)
  := @Menge.Sorted.Law.ceiling.specification.

Example types_collection_all_delivers_menge_predicate
  : forall (A : Type) (a : A) (s : A -> Prop),
      Menge.Predicate.Contains a s = s a
  := fun (A : Type) (a : A) (s : A -> Prop) . Identity.reflexivity (s a).

Example types_collection_all_delivers_menge_predicate_union_membership
  : forall (A : Type) (b : A) (s : Menge.Predicate A) (t : Menge.Predicate A),
      Menge.Predicate.Contains b (Menge.Predicate.union s t)
      <-> Menge.Predicate.Contains b s \/ Menge.Predicate.Contains b t
  := @Menge.Predicate.Law.union.membership.

Example types_collection_all_delivers_menge_predicate_union_supremum
  : forall (A : Type) (s : Menge.Predicate A) (t : Menge.Predicate A) (u : Menge.Predicate A),
      Menge.Predicate.Included (Menge.Predicate.union s t) u
      <-> (Menge.Predicate.Included s u /\ Menge.Predicate.Included t u)
  := @Menge.Predicate.Law.union.supremum.

Example types_collection_all_delivers_menge_predicate_intersection_membership
  : forall (A : Type) (b : A) (s : Menge.Predicate A) (t : Menge.Predicate A),
      Menge.Predicate.Contains b (Menge.Predicate.intersection s t)
      <-> Menge.Predicate.Contains b s /\ Menge.Predicate.Contains b t
  := @Menge.Predicate.Law.intersection.membership.

Example types_collection_all_delivers_menge_predicate_intersection_infimum
  : forall (A : Type) (s : Menge.Predicate A) (t : Menge.Predicate A) (u : Menge.Predicate A),
      Menge.Predicate.Included u (Menge.Predicate.intersection s t)
      <-> (Menge.Predicate.Included u s /\ Menge.Predicate.Included u t)
  := @Menge.Predicate.Law.intersection.infimum.

Example types_collection_all_delivers_menge_predicate_inclusion_reflexivity
  : forall (A : Type) (s : Menge.Predicate A), Menge.Predicate.Included s s
  := @Menge.Predicate.Law.inclusion.reflexivity.

Example types_collection_all_delivers_menge_predicate_inclusion_transitivity
  : forall (A : Type) (s : Menge.Predicate A) (t : Menge.Predicate A) (u : Menge.Predicate A),
      Menge.Predicate.Included s t -> Menge.Predicate.Included t u -> Menge.Predicate.Included s u
  := @Menge.Predicate.Law.inclusion.transitivity.

Example types_collection_all_delivers_menge_predicate_intersection_union_lattice
  : forall (A : Type),
      Lattice (@Menge.Predicate.Included A) (@Menge.Predicate.intersection A)
        (@Menge.Predicate.union A)
  := fun (A : Type) . _.

Example types_collection_all_delivers_menge_predicate_intersection_union_complete_lattice
  : forall (A : Type),
      Lattice.Complete (@Menge.Predicate.Included A) (@Menge.Predicate.intersection A)
        (@Menge.Predicate.union A)
  := fun (A : Type) . _.

Example types_collection_all_delivers_menge_predicate_lattice_meeting_commutativity
  : forall (A : Type) (s : Menge.Predicate A) (t : Menge.Predicate A),
      Lattice.Equivalent (Menge.Predicate.intersection s t) (Menge.Predicate.intersection t s)
  := fun (A : Type) (s : Menge.Predicate A) (t : Menge.Predicate A) .
      Lattice.Law.meeting.commutativity s t.

Example types_collection_all_delivers_menge_predicate_lattice_complete_infimum
  : forall (A : Type) (S : Menge.Predicate A -> Prop),
      forsome (m : Menge.Predicate A), Lattice.Infimum S m
  := fun (A : Type) (S : Menge.Predicate A -> Prop) . Lattice.Complete.infimum S.

Example types_collection_all_delivers_menge_predicate_knaster_tarski_minimum
  : forsome (x : Menge.Predicate Nat0),
      Lattice.Fixed
        (fun (s : Menge.Predicate Nat0) .
          Menge.Predicate.union
            (fun (n : Nat0) . n = 0%n0)
            (fun (n : Nat0) . forsome (m : Nat0), Menge.Predicate.Contains m s /\ n = (++ m)%n0))
        x
      /\ (forall (n : Nat0), Menge.Predicate.Contains n x).
Proof.
  lemma monotone
    : Lattice.Monotone
        (fun (s : Menge.Predicate Nat0) .
          Menge.Predicate.union
            (fun (n : Nat0) . n = 0%n0)
            (fun (n : Nat0) . forsome (m : Nat0), Menge.Predicate.Contains m s /\ n = (++ m)%n0)).
  {
    simpl Lattice.Monotone in |- *.
    intros s t st.
    simpl Lattice.Below in &st |- *.
    simpl Menge.Predicate.Included in &st |- *.
    intros n h.
    simpl Menge.Predicate.union, Menge.Predicate.Contains in &h |- *.
    match &h with | z | successor end.
    - disj &z, _.
    - match &successor with | m both end.
      match &both with | ms e end.
      ipso (disjoin _, (Exists.introduction &m (conjoin (&st &m &ms), &e))).
  }
  match (Lattice.Complete.Law.Knaster.Tarski.minimum _ &monotone) with | x h end.
  match &h with | fixed _ end.
  exists &x.
  divide et impera.
  - ipso &fixed.
  - simpl Lattice.Fixed, Lattice.Equivalent in &fixed.
    match &fixed with | into _ end.
    simpl Lattice.Below in &into.
    simpl Menge.Predicate.Included in &into.
    lemma step
      : forall (n : Nat0),
          n = 0%n0 \/ (forsome (m : Nat0), Menge.Predicate.Contains m &x /\ n = (++ m)%n0)
          -> Menge.Predicate.Contains n &x.
    {
      intros n h.
      ipso (&into &n &h).
    }
    lemma zero : Menge.Predicate.Contains 0%n0 &x.
    {
      ipso (&step 0%n0 (disjoin (refl 0%n0), _)).
    }
    intro n.
    match &n with | | p end.
    + ipso &zero.
    + match &p with | | p' by IH end per Nat.induction.
      * ipso
          (&step (Nat0.Positive Nat.One)
            (disjoin _, (Exists.introduction 0%n0 (conjoin &zero, (refl _))))).
      * ipso
          (&step (Nat0.Positive (Nat.Successor &p'))
            (disjoin _, (Exists.introduction (Nat0.Positive &p') (conjoin &IH, (refl _))))).
Qed.

Example types_collection_all_delivers_menge_predicate_container
  : forall (A : Type) (a : A) (s : Menge.Predicate A),
      Container.Contains a s = Menge.Predicate.Contains a s
  := fun (A : Type) (a : A) (s : Menge.Predicate A) .
      Identity.reflexivity (Menge.Predicate.Contains a s).

Example types_collection_all_delivers_menge_predicate_membership_notation
  : (Menge.Predicate.union (fun (n : Nat0) . n = 1%n0) (fun (n : Nat0) . n = 2%n0)
      contains_member 2%n0)%container.
Proof.
  simpl Container.Contains, Menge_Predicate_container, Menge.Predicate.Contains in |- *.
  simpl Menge.Predicate.union in |- *.
  simpl Menge.Predicate.Contains in |- *.
  ipso (disjoin _, (refl 2%n0)).
Qed.

Example types_collection_all_computes_bag_sorted_count
  : Bag.Sorted.count 1%n0
      (Bag.Sorted.convert.from.list Nat0.compare (1%n0 :: 2%n0 :: 1%n0 :: [])%list)
    = 2%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_collection_all_computes_bag_sorted_size
  : Bag.Sorted.size
      (Bag.Sorted.convert.from.list Nat0.compare (1%n0 :: 2%n0 :: 1%n0 :: [])%list)
    = 3%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_collection_all_computes_bag_sorted_convert_into_list
  : Bag.Sorted.convert.into.list
      (Bag.Sorted.convert.from.list Nat0.compare (2%n0 :: 1%n0 :: 2%n0 :: [])%list)
    = (1%n0 :: 2%n0 :: 2%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_bag_sorted_intersection
  : Bag.Sorted.convert.into.list
      (Bag.Sorted.intersection
        (Bag.Sorted.convert.from.list Nat0.compare (1%n0 :: 1%n0 :: 2%n0 :: [])%list)
        (Bag.Sorted.convert.from.list Nat0.compare (1%n0 :: 3%n0 :: [])%list))
    = (1%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_bag_sorted_difference
  : Bag.Sorted.convert.into.list
      (Bag.Sorted.difference
        (Bag.Sorted.convert.from.list Nat0.compare (1%n0 :: 1%n0 :: 2%n0 :: [])%list)
        (Bag.Sorted.convert.from.list Nat0.compare (1%n0 :: [])%list))
    = (1%n0 :: 2%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_bag_sorted_test_included
  : Bag.Sorted.test.included
      (Bag.Sorted.convert.from.list Nat0.compare (1%n0 :: [])%list)
      (Bag.Sorted.convert.from.list Nat0.compare (1%n0 :: 1%n0 :: 2%n0 :: [])%list)
    = true
  := Identity.reflexivity _.

Example types_collection_all_computes_bag_sorted_test_included_refusal
  : Bag.Sorted.test.included
      (Bag.Sorted.convert.from.list Nat0.compare (1%n0 :: 1%n0 :: [])%list)
      (Bag.Sorted.convert.from.list Nat0.compare (1%n0 :: [])%list)
    = false
  := Identity.reflexivity _.

Example types_collection_all_computes_bag_sorted_test_member
  : Bag.Sorted.test.member 2%n0
      (Bag.Sorted.convert.from.list Nat0.compare (1%n0 :: 2%n0 :: 1%n0 :: [])%list)
    = true
    /\ Bag.Sorted.test.member 3%n0
        (Bag.Sorted.convert.from.list Nat0.compare (1%n0 :: 2%n0 :: 1%n0 :: [])%list)
        = false
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_collection_all_computes_bag_sorted_distinct
  : Bag.Sorted.convert.into.list
      (Bag.Sorted.distinct
        (Bag.Sorted.convert.from.list Nat0.compare (1%n0 :: 2%n0 :: 1%n0 :: 1%n0 :: [])%list))
    = (1%n0 :: 2%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_bag_sorted_filter
  : Bag.Sorted.convert.into.list
      (Bag.Sorted.filter Nat0.test.even
        (Bag.Sorted.convert.from.list Nat0.compare (1%n0 :: 2%n0 :: 3%n0 :: 2%n0 :: [])%list))
    = (2%n0 :: 2%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_bag_sorted_membership_specification
  : forall (K : Type) (compare : K -> K -> Comparison) (a : K) (x : Bag.Sorted compare),
      Bag.Sorted.test.member a x = true <-> ~ (Bag.Sorted.count a x = Nat0.Fast.Zero)
  := @Bag.Sorted.Law.membership.specification.

Example types_collection_all_delivers_bag_sorted_distinct_specification
  : forall (K : Type) (compare : K -> K -> Comparison) (x : Bag.Sorted compare) (u : K),
      Bag.Sorted.count u (Bag.Sorted.distinct x)
      = Support.iverson Nat0.Fast.Zero 1%nat0_fast (Bag.Sorted.test.member u x)
  := @Bag.Sorted.Law.distinct.specification.

Example types_collection_all_delivers_bag_sorted_filtering_specification
  : forall (K : Type) (compare : K -> K -> Comparison) (lt : K -> K -> Prop) (C : Ordered compare lt)
      (p : K -> Bool) (x : Bag.Sorted compare) (u : K),
      Bag.Sorted.count u (Bag.Sorted.filter p x)
      = Support.iverson Nat0.Fast.Zero (Bag.Sorted.count u x) (p u)
  := @Bag.Sorted.Law.filtering.specification.

Example types_collection_all_delivers_bag_sorted_membership_reflection
  : forall (K : Type) (compare : K -> K -> Comparison) (a : K) (x : Bag.Sorted compare),
      Assert (Bag.Sorted.test.member a x) <-> Bag.Sorted.Contains a x
  := @Bag.Sorted.Law.membership.reflection.

Example types_collection_all_delivers_bag_sorted_union_specification
  : forall (K : Type) (compare : K -> K -> Comparison) (lt : K -> K -> Prop) (C : Ordered compare lt)
      (x : Bag.Sorted compare) (y : Bag.Sorted compare) (u : K),
      Bag.Sorted.count u (Bag.Sorted.union x y)
      = (Bag.Sorted.count u x + Bag.Sorted.count u y)%nat0_fast
  := @Bag.Sorted.Law.union.specification.

Example types_collection_all_delivers_bag_sorted_intersection_specification
  : forall (K : Type) (compare : K -> K -> Comparison) (lt : K -> K -> Prop) (C : Ordered compare lt)
      (x : Bag.Sorted compare) (y : Bag.Sorted compare) (u : K),
      Bag.Sorted.count u (Bag.Sorted.intersection x y)
      = Nat0.Fast.min (Bag.Sorted.count u x) (Bag.Sorted.count u y)
  := @Bag.Sorted.Law.intersection.specification.

Example types_collection_all_delivers_bag_sorted_inclusion_reflection
  : forall (K : Type) (compare : K -> K -> Comparison) (lt : K -> K -> Prop) (C : Ordered compare lt)
      (x : Bag.Sorted compare) (y : Bag.Sorted compare),
      Bag.Sorted.test.included x y = true
      <-> (forall (a : K), (Bag.Sorted.count a x <= Bag.Sorted.count a y)%nat0_fast)
  := @Bag.Sorted.Law.inclusion.reflection.

Example types_collection_all_delivers_bag_sorted_size_insertion
  : forall (K : Type) (compare : K -> K -> Comparison) (lt : K -> K -> Prop) (C : Ordered compare lt)
      (a : K) (x : Bag.Sorted compare),
      Bag.Sorted.size (Bag.Sorted.insert a x) = Nat0.Fast.increment (Bag.Sorted.size x)
  := @Bag.Sorted.Law.size.insertion.

Example types_collection_all_delivers_bag_sorted_insertion_congruence
  : forall (K : Type) (compare : K -> K -> Comparison) (lt : K -> K -> Prop) (C : Ordered compare lt)
      (a : K) (x : Bag.Sorted compare) (x' : Bag.Sorted compare),
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero x x' ->
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero (Bag.Sorted.insert a x) (Bag.Sorted.insert a x')
  := @Bag.Sorted.Law.insertion.congruence.

Example types_collection_all_delivers_bag_sorted_conversion_from_specification
  : forall (K : Type) (compare : K -> K -> Comparison) (lt : K -> K -> Prop) (C : Ordered compare lt)
      (l : List K) (u : K),
      Bag.Sorted.count u (Bag.Sorted.convert.from.list compare l)
      = List.count (fun (b : K) . Ordered.equal_to compare b u) l
  := @Bag.Sorted.Law.conversion.from.specification.

Example types_collection_all_delivers_bag_sorted_conversion_into_specification
  : forall (K : Type) (compare : K -> K -> Comparison) (lt : K -> K -> Prop) (C : Ordered compare lt)
      (x : Bag.Sorted compare) (u : K),
      List.count (fun (b : K) . Ordered.equal_to compare b u) (Bag.Sorted.convert.into.list x)
      = Bag.Sorted.count u x
  := @Bag.Sorted.Law.conversion.into.specification.

Example types_collection_all_computes_bag_sorted_supremum
  : Bag.Sorted.count 1%n0
      (Bag.Sorted.union
        (Bag.Sorted.convert.from.list Nat0.compare (1%n0 :: [])%list)
        (Bag.Sorted.convert.from.list Nat0.compare (1%n0 :: [])%list))
    = 2%nat0_fast_decimal
    /\ Bag.Sorted.count 1%n0
        (Bag.Sorted.supremum
          (Bag.Sorted.convert.from.list Nat0.compare (1%n0 :: [])%list)
          (Bag.Sorted.convert.from.list Nat0.compare (1%n0 :: [])%list))
        = 1%nat0_fast_decimal
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_collection_all_computes_bag_sorted_supremum_convert_into_list
  : Bag.Sorted.convert.into.list
      (Bag.Sorted.supremum
        (Bag.Sorted.convert.from.list Nat0.compare (1%n0 :: 1%n0 :: 2%n0 :: [])%list)
        (Bag.Sorted.convert.from.list Nat0.compare (1%n0 :: 3%n0 :: [])%list))
    = (1%n0 :: 1%n0 :: 2%n0 :: 3%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_bag_sorted_supremum_specification
  : forall (K : Type) (compare : K -> K -> Comparison) (lt : K -> K -> Prop) (C : Ordered compare lt)
      (x : Bag.Sorted compare) (y : Bag.Sorted compare) (u : K),
      Bag.Sorted.count u (Bag.Sorted.supremum x y)
      = Nat0.Fast.max (Bag.Sorted.count u x) (Bag.Sorted.count u y)
  := @Bag.Sorted.Law.supremum.specification.

Example types_collection_all_delivers_bag_sorted_supremum_congruence
  : forall (K : Type) (compare : K -> K -> Comparison) (lt : K -> K -> Prop) (C : Ordered compare lt)
      (x : Bag.Sorted compare) (x' : Bag.Sorted compare) (y : Bag.Sorted compare) (y' : Bag.Sorted compare),
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero x x' ->
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero y y' ->
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero
        (Bag.Sorted.supremum x y) (Bag.Sorted.supremum x' y')
  := @Bag.Sorted.Law.supremum.congruence.

Example types_collection_all_delivers_bag_sorted_supremum_characterization
  : forall (K : Type) (compare : K -> K -> Comparison) (lt : K -> K -> Prop) (C : Ordered compare lt)
      (x : Bag.Sorted compare) (y : Bag.Sorted compare) (z : Bag.Sorted compare),
      Bag.Sorted.Included (Bag.Sorted.supremum x y) z
      <-> (Bag.Sorted.Included x z /\ Bag.Sorted.Included y z)
  := @Bag.Sorted.Law.supremum.characterization.

Example types_collection_all_delivers_bag_sorted_intersection_infimum
  : forall (K : Type) (compare : K -> K -> Comparison) (lt : K -> K -> Prop) (C : Ordered compare lt)
      (x : Bag.Sorted compare) (y : Bag.Sorted compare) (z : Bag.Sorted compare),
      Bag.Sorted.Included z (Bag.Sorted.intersection x y)
      <-> (Bag.Sorted.Included z x /\ Bag.Sorted.Included z y)
  := @Bag.Sorted.Law.intersection.infimum.

Example types_collection_all_delivers_bag_sorted_inclusion_reflexivity
  : forall (K : Type) (compare : K -> K -> Comparison) (x : Bag.Sorted compare), Bag.Sorted.Included x x
  := @Bag.Sorted.Law.inclusion.reflexivity.

Example types_collection_all_delivers_bag_sorted_inclusion_transitivity
  : forall (K : Type) (compare : K -> K -> Comparison) (x : Bag.Sorted compare) (y : Bag.Sorted compare)
      (z : Bag.Sorted compare),
      Bag.Sorted.Included x y -> Bag.Sorted.Included y z -> Bag.Sorted.Included x z
  := @Bag.Sorted.Law.inclusion.transitivity.

Example types_collection_all_delivers_bag_sorted_intersection_supremum_lattice
  : forall (K : Type) (compare : K -> K -> Comparison) (lt : K -> K -> Prop) (C : Ordered compare lt)
      (x : Bag.Sorted compare) (y : Bag.Sorted compare) (z : Bag.Sorted compare),
      Bag.Sorted.Included (Bag.Sorted.supremum x y) z
      <-> (Bag.Sorted.Included x z /\ Bag.Sorted.Included y z)
  := fun (K : Type) (compare : K -> K -> Comparison) (lt : K -> K -> Prop) (C : Ordered compare lt) .
      Lattice.supremum.

Example types_collection_all_delivers_bag_sorted_inclusion_bottom
  : forall (K : Type) (compare : K -> K -> Comparison) (x : Bag.Sorted compare),
      Bag.Sorted.Included (Bag.Sorted.empty compare) x
  := @Bag.Sorted.Law.inclusion.bottom.

Example types_collection_all_delivers_bag_sorted_intersection_supremum_bounded_below_lattice
  : forall (K : Type) (compare : K -> K -> Comparison) (lt : K -> K -> Prop) (C : Ordered compare lt),
      Lattice.Bounded.Below (@Bag.Sorted.Included K compare) (@Bag.Sorted.intersection K compare)
        (@Bag.Sorted.supremum K compare lt C) (Bag.Sorted.empty compare)
  := fun (K : Type) (compare : K -> K -> Comparison) (lt : K -> K -> Prop) (C : Ordered compare lt) .
      _.

Example types_collection_all_delivers_bag_sorted_intersection_supremum_distributive_lattice
  : forall (K : Type) (compare : K -> K -> Comparison) (lt : K -> K -> Prop) (C : Ordered compare lt),
      Lattice.Distributive (@Bag.Sorted.Included K compare) (@Bag.Sorted.intersection K compare)
        (@Bag.Sorted.supremum K compare lt C)
  := fun (K : Type) (compare : K -> K -> Comparison) (lt : K -> K -> Prop) (C : Ordered compare lt) .
      _.

Example types_collection_all_delivers_bag_sorted_lattice_meeting_right_annihilation
  : forall (K : Type) (compare : K -> K -> Comparison) (lt : K -> K -> Prop) (C : Ordered compare lt)
      (x : Bag.Sorted compare),
      Bag.Sorted.Included (Bag.Sorted.intersection x (Bag.Sorted.empty compare)) (Bag.Sorted.empty compare)
      /\ Bag.Sorted.Included
          (Bag.Sorted.empty compare) (Bag.Sorted.intersection x (Bag.Sorted.empty compare))
  := fun (K : Type) (compare : K -> K -> Comparison) (lt : K -> K -> Prop) (C : Ordered compare lt)
      (x : Bag.Sorted compare) .
      Lattice.Bounded.Below.Law.meeting.right.annihilation x.

Example types_collection_all_delivers_bag_sorted_lattice_distributivity
  : forall (K : Type) (compare : K -> K -> Comparison) (lt : K -> K -> Prop) (C : Ordered compare lt)
      (x : Bag.Sorted compare) (y : Bag.Sorted compare) (z : Bag.Sorted compare),
      Bag.Sorted.Included
        (Bag.Sorted.supremum x (Bag.Sorted.intersection y z))
        (Bag.Sorted.intersection (Bag.Sorted.supremum x y) (Bag.Sorted.supremum x z))
      /\ Bag.Sorted.Included
          (Bag.Sorted.intersection (Bag.Sorted.supremum x y) (Bag.Sorted.supremum x z))
          (Bag.Sorted.supremum x (Bag.Sorted.intersection y z))
  := fun (K : Type) (compare : K -> K -> Comparison) (lt : K -> K -> Prop) (C : Ordered compare lt)
      (x : Bag.Sorted compare) (y : Bag.Sorted compare) (z : Bag.Sorted compare) .
      Lattice.Distributive.Law.joining.left.distributivity.over.meeting x y z.

Example types_collection_all_delivers_bag_sorted_sized
  : forall (K : Type) (compare : K -> K -> Comparison) (x : Bag.Sorted compare),
      Sized.cardinality x = Bag.Sorted.size x
  := fun (K : Type) (compare : K -> K -> Comparison) (x : Bag.Sorted compare) .
      Identity.reflexivity (Bag.Sorted.size x).

Example types_collection_all_delivers_bag_sorted_container
  : forall (K : Type) (compare : K -> K -> Comparison) (a : K) (x : Bag.Sorted compare),
      Container.Contains a x = Bag.Sorted.Contains a x
  := fun (K : Type) (compare : K -> K -> Comparison) (a : K) (x : Bag.Sorted compare) .
      Identity.reflexivity (Bag.Sorted.Contains a x).

Example types_collection_all_computes_bag_sorted_iterable
  : List.convert.from.iterator
      (Iterable.seed (Bag.Sorted.convert.from.list Nat0.compare (2%n0 :: 1%n0 :: 2%n0 :: [])%list))
    = (1%n0 :: 2%n0 :: 2%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_bag_sorted_iteration_specification
  : forall (K : Type) (compare : K -> K -> Comparison) (x : Bag.Sorted compare),
      List.convert.from.iterator (Iterable.seed x) = Bag.Sorted.convert.into.list x
  := @Bag.Sorted.Law.iteration.specification.

Example types_collection_all_delivers_bag_sorted_membership_notation
  : (Bag.Sorted.convert.from.list Nat0.compare (1%n0 :: 2%n0 :: 1%n0 :: [])%list
      contains_member 2%n0)%container.
Proof.
  simpl Container.Contains, Bag_Sorted_container, Bag.Sorted.Contains in |- *.
  intro e.
  let proof f : 1%nat0_fast = 0%nat0_fast := &e.
  ex &f quodlibet.
Qed.

Example types_collection_all_delivers_map_sorted
  : Map.Sorted Nat0.compare Bool
  := Map.Sorted.empty Nat0.compare.

Example types_collection_all_computes_map_sorted_convert_into_list
  : Map.Sorted.convert.into.list
      (Map.Sorted.insert 2%n0 false
        (Map.Sorted.insert 3%n0 true
          (Map.Sorted.insert 1%n0 true (Map.Sorted.insert 2%n0 true (Map.Sorted.empty Nat0.compare)))))
    = (Product.introduction 1%n0 true
        :: Product.introduction 2%n0 false
        :: Product.introduction 3%n0 true
        :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_map_sorted_find
  : Map.Sorted.find 2%n0
      (Map.Sorted.insert 2%n0 false
        (Map.Sorted.insert 3%n0 true
          (Map.Sorted.insert 1%n0 true (Map.Sorted.insert 2%n0 true (Map.Sorted.empty Nat0.compare)))))
    = Some false
    /\ Map.Sorted.find 4%n0
        (Map.Sorted.insert 2%n0 false
          (Map.Sorted.insert 3%n0 true
            (Map.Sorted.insert 1%n0 true
              (Map.Sorted.insert 2%n0 true (Map.Sorted.empty Nat0.compare)))))
        = None
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_collection_all_delivers_list_ordered
  : Ordered (List.compare Nat0.compare) (List.LessThan Nat0.compare)
  := _.

Example types_collection_all_delivers_product_ordered
  : Ordered (Product.compare Nat0.compare Nat0.compare) (Product.LessThan Nat0.compare Nat0.compare)
  := _.

Example types_collection_all_computes_product_compare
  : Product.compare Nat0.compare Nat0.compare
      (Product.introduction 1%n0 5%n0) (Product.introduction 2%n0 0%n0)
    = Comparison.Less
    /\ Product.compare Nat0.compare Nat0.compare
        (Product.introduction 1%n0 5%n0) (Product.introduction 1%n0 3%n0)
        = Comparison.Greater
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_collection_all_computes_map_sorted_find_list_key
  : Map.Sorted.find (1%n0 :: 2%n0 :: [])%list
      (Map.Sorted.insert (1%n0 :: 2%n0 :: [])%list true
        (Map.Sorted.insert (1%n0 :: [])%list false
          (Map.Sorted.empty (List.compare Nat0.compare))))
    = Some true
    /\ Map.Sorted.find (2%n0 :: [])%list
        (Map.Sorted.insert (1%n0 :: 2%n0 :: [])%list true
          (Map.Sorted.insert (1%n0 :: [])%list false
            (Map.Sorted.empty (List.compare Nat0.compare))))
        = None
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_collection_all_computes_map_sorted_find_product_key
  : Map.Sorted.find (Product.introduction 1%n0 2%n0)
      (Map.Sorted.insert (Product.introduction 1%n0 2%n0) true
        (Map.Sorted.insert (Product.introduction 2%n0 1%n0) false
          (Map.Sorted.empty (Product.compare Nat0.compare Nat0.compare))))
    = Some true
    /\ Map.Sorted.find (Product.introduction 1%n0 1%n0)
        (Map.Sorted.insert (Product.introduction 1%n0 2%n0) true
          (Map.Sorted.insert (Product.introduction 2%n0 1%n0) false
            (Map.Sorted.empty (Product.compare Nat0.compare Nat0.compare))))
        = None
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_collection_all_computes_map_sorted_test_equivalent
  : Map.Sorted.test.equivalent
      (Map.Sorted.insert 4%n0 40%n0 (Map.Sorted.insert 3%n0 30%n0
        (Map.Sorted.insert 2%n0 20%n0 (Map.Sorted.insert 1%n0 10%n0 (Map.Sorted.empty Nat0.compare)))))
      (Map.Sorted.insert 3%n0 30%n0 (Map.Sorted.insert 4%n0 40%n0
        (Map.Sorted.insert 2%n0 20%n0 (Map.Sorted.insert 1%n0 10%n0 (Map.Sorted.empty Nat0.compare)))))
    = true
    /\ Map.Sorted.test.equivalent
        (Map.Sorted.insert 1%n0 10%n0 (Map.Sorted.empty Nat0.compare))
        (Map.Sorted.insert 1%n0 20%n0 (Map.Sorted.empty Nat0.compare))
        = false
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_collection_all_computes_map_sorted_equal_to
  : Map.Sorted.equal_to
      (Product.equal_to (Product.introduction (Ordered.equal_to Nat0.compare) Bool.equal_to))
      (Map.Sorted.insert 4%n0 true (Map.Sorted.insert 3%n0 true
        (Map.Sorted.insert 2%n0 true (Map.Sorted.insert 1%n0 true (Map.Sorted.empty Nat0.compare)))))
      (Map.Sorted.insert 3%n0 true (Map.Sorted.insert 4%n0 true
        (Map.Sorted.insert 2%n0 true (Map.Sorted.insert 1%n0 true (Map.Sorted.empty Nat0.compare)))))
    = false
  := Identity.reflexivity _.

Example types_collection_all_delivers_map_sorted_equivalent_equivalence
  : Equivalence (@Map.Sorted.Equivalent Nat0 Nat0.compare Bool)
  := _.

Example types_collection_all_delivers_map_sorted_equivalence_reflection
  : forall (m1 : Map.Sorted Nat0.compare Nat0) (m2 : Map.Sorted Nat0.compare Nat0),
      Map.Sorted.test.equivalent m1 m2 = true <-> Map.Sorted.Equivalent m1 m2
  := Map.Sorted.Law.equivalence.reflection.

Example types_collection_all_delivers_map_sorted_insertion_commutation
  : forall (j : Nat0) (k : Nat0) (v : Bool) (w : Bool) (m : Map.Sorted Nat0.compare Bool),
      ~ (j = k) ->
      Map.Sorted.Equivalent
        (Map.Sorted.insert j v (Map.Sorted.insert k w m)) (Map.Sorted.insert k w (Map.Sorted.insert j v m))
  := Map.Sorted.Law.insertion.commutation.

Example types_collection_all_delivers_map_sorted_insertion_congruence
  : forall (k : Nat0) (v : Bool) (m1 : Map.Sorted Nat0.compare Bool) (m2 : Map.Sorted Nat0.compare Bool),
      Map.Sorted.Equivalent m1 m2 ->
      Map.Sorted.Equivalent (Map.Sorted.insert k v m1) (Map.Sorted.insert k v m2)
  := Map.Sorted.Law.insertion.congruence.

Example types_collection_all_delivers_map_sorted_removal_congruence
  : forall (k : Nat0) (m1 : Map.Sorted Nat0.compare Bool) (m2 : Map.Sorted Nat0.compare Bool),
      Map.Sorted.Equivalent m1 m2 ->
      Map.Sorted.Equivalent (Map.Sorted.remove k m1) (Map.Sorted.remove k m2)
  := Map.Sorted.Law.removal.congruence.

Example types_collection_all_delivers_map_sorted_mapping_congruence
  : forall (f : Bool -> Nat0) (m1 : Map.Sorted Nat0.compare Bool) (m2 : Map.Sorted Nat0.compare Bool),
      Map.Sorted.Equivalent m1 m2 ->
      Map.Sorted.Equivalent (Map.Sorted.map f m1) (Map.Sorted.map f m2)
  := Map.Sorted.Law.mapping.congruence.

Example types_collection_all_delivers_map_sorted_filtering_congruence
  : forall (p : Nat0 -> Bool -> Bool) (m1 : Map.Sorted Nat0.compare Bool)
      (m2 : Map.Sorted Nat0.compare Bool),
      Map.Sorted.Equivalent m1 m2 ->
      Map.Sorted.Equivalent (Map.Sorted.filter p m1) (Map.Sorted.filter p m2)
  := Map.Sorted.Law.filtering.congruence.

Example types_collection_all_computes_map_sorted_test_member
  : Map.Sorted.test.member 3%n0
      (Map.Sorted.insert 2%n0 false
        (Map.Sorted.insert 3%n0 true
          (Map.Sorted.insert 1%n0 true (Map.Sorted.insert 2%n0 true (Map.Sorted.empty Nat0.compare)))))
    = true
    /\ Map.Sorted.test.member 4%n0
        (Map.Sorted.insert 2%n0 false
          (Map.Sorted.insert 3%n0 true
            (Map.Sorted.insert 1%n0 true
              (Map.Sorted.insert 2%n0 true (Map.Sorted.empty Nat0.compare)))))
        = false
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_collection_all_computes_map_sorted_size
  : Map.Sorted.size
      (Map.Sorted.insert 2%n0 false
        (Map.Sorted.insert 3%n0 true
          (Map.Sorted.insert 1%n0 true (Map.Sorted.insert 2%n0 true (Map.Sorted.empty Nat0.compare)))))
    = 3%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_collection_all_computes_map_sorted_remove
  : Map.Sorted.convert.into.list
      (Map.Sorted.remove 2%n0
        (Map.Sorted.insert 3%n0 true
          (Map.Sorted.insert 1%n0 true (Map.Sorted.insert 2%n0 true (Map.Sorted.empty Nat0.compare)))))
    = (Product.introduction 1%n0 true :: Product.introduction 3%n0 true :: [])%list
    /\ Map.Sorted.find 2%n0
        (Map.Sorted.remove 2%n0
          (Map.Sorted.insert 3%n0 true
            (Map.Sorted.insert 1%n0 true
              (Map.Sorted.insert 2%n0 true (Map.Sorted.empty Nat0.compare)))))
        = None
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_collection_all_delivers_map_sorted_tree_insertion_projection
  : forall (K : Type) (V : Type) (compare : K -> K -> Comparison) (lt : K -> K -> Prop),
      Ordered compare lt ->
      forall (k : K) (v : V) (t : Tree.Avl (Product K V)),
        Tree.Avl.map Product.first (Map.Sorted.tree.insert compare k v t)
        = Tree.Avl.insert compare k (Tree.Avl.map Product.first t)
  := @Map.Sorted.Law.tree.insertion.projection.

Example types_collection_all_delivers_map_sorted_tree_insertion_validity
  : forall (K : Type) (V : Type) (compare : K -> K -> Comparison) (lt : K -> K -> Prop),
      Ordered compare lt ->
      forall (k : K) (v : V) (t : Tree.Avl (Product K V)),
        Assert (Tree.Avl.test.valid compare (Tree.Avl.map Product.first t)) ->
        Assert (Tree.Avl.test.valid compare (Tree.Avl.map Product.first (Map.Sorted.tree.insert compare k v t)))
  := @Map.Sorted.Law.tree.insertion.validity.

Example types_collection_all_delivers_map_sorted_tree_removal_projection
  : forall (K : Type) (V : Type) (compare : K -> K -> Comparison) (k : K) (t : Tree.Avl (Product K V)),
      Tree.Avl.map Product.first (Map.Sorted.tree.remove compare k t)
      = Tree.Avl.remove compare k (Tree.Avl.map Product.first t)
  := @Map.Sorted.Law.tree.removal.projection.

Example types_collection_all_delivers_map_sorted_tree_removal_validity
  : forall (K : Type) (V : Type) (compare : K -> K -> Comparison) (lt : K -> K -> Prop),
      Ordered compare lt ->
      forall (k : K) (t : Tree.Avl (Product K V)),
        Assert (Tree.Avl.test.valid compare (Tree.Avl.map Product.first t)) ->
        Assert (Tree.Avl.test.valid compare (Tree.Avl.map Product.first (Map.Sorted.tree.remove compare k t)))
  := @Map.Sorted.Law.tree.removal.validity.

Example types_collection_all_delivers_map_sorted_tree_insertion_membership
  : forall (K : Type) (V : Type) (compare : K -> K -> Comparison) (lt : K -> K -> Prop),
      Ordered compare lt ->
      forall (k : K) (v : V) (t : Tree.Avl (Product K V)) (p : Product K V),
        Tree.Avl.Ordered lt (Tree.Avl.map Product.first t) ->
        (Tree.Binary.Contains p (Tree.Avl.convert.into.tree (Map.Sorted.tree.insert compare k v t))
          <-> p = Product.introduction k v
              \/ (Tree.Binary.Contains p (Tree.Avl.convert.into.tree t) /\ ~ (Product.first p = k)))
  := @Map.Sorted.Law.tree.insertion.membership.

Example types_collection_all_delivers_map_sorted_tree_removal_membership
  : forall (K : Type) (V : Type) (compare : K -> K -> Comparison) (lt : K -> K -> Prop),
      Ordered compare lt ->
      forall (k : K) (t : Tree.Avl (Product K V)) (p : Product K V),
        Tree.Avl.Ordered lt (Tree.Avl.map Product.first t) ->
        (Tree.Binary.Contains p (Tree.Avl.convert.into.tree (Map.Sorted.tree.remove compare k t))
          <-> Tree.Binary.Contains p (Tree.Avl.convert.into.tree t) /\ ~ (Product.first p = k))
  := @Map.Sorted.Law.tree.removal.membership.

Example types_collection_all_delivers_map_sorted_tree_search_specification
  : forall (K : Type) (V : Type) (compare : K -> K -> Comparison) (lt : K -> K -> Prop),
      Ordered compare lt ->
      forall (k : K) (v : V) (t : Tree.Avl (Product K V)),
        Tree.Avl.Ordered lt (Tree.Avl.map Product.first t) ->
        (Map.Sorted.tree.find compare k t = Some v
          <-> Tree.Binary.Contains (Product.introduction k v) (Tree.Avl.convert.into.tree t))
  := @Map.Sorted.Law.tree.search.specification.

Example types_collection_all_delivers_map_sorted_conversion_injectivity
  : forall (K : Type) (compare : K -> K -> Comparison) (V : Type)
      (m1 : Map.Sorted compare V) (m2 : Map.Sorted compare V),
      Map.Sorted.convert.into.avl m1 = Map.Sorted.convert.into.avl m2 -> m1 = m2
  := @Map.Sorted.Law.conversion.injectivity.

Example types_collection_all_delivers_map_sorted_conversion_size
  : forall (K : Type) (compare : K -> K -> Comparison) (V : Type) (m : Map.Sorted compare V),
      List.length (Map.Sorted.convert.into.list m) = Map.Sorted.size m
  := @Map.Sorted.Law.conversion.size.

Example types_collection_all_delivers_map_sorted_conversion_order
  : forall (K : Type) (compare : K -> K -> Comparison) (V : Type) (lt : K -> K -> Prop)
      (C : Ordered compare lt) (m : Map.Sorted compare V),
      List.Sorted
        (fun (p : Product K V) (q : Product K V) .
          Ordered.less_than compare (Product.first p) (Product.first q))
        (Map.Sorted.convert.into.list m)
  := @Map.Sorted.Law.conversion.order.

Example types_collection_all_delivers_map_sorted_order
  : forall (K : Type) (compare : K -> K -> Comparison) (V : Type) (lt : K -> K -> Prop)
      (C : Ordered compare lt) (m : Map.Sorted compare V),
      Tree.Avl.Ordered lt (Tree.Avl.map Product.first (Map.Sorted.convert.into.avl m))
  := @Map.Sorted.Law.order.

Example types_collection_all_delivers_map_sorted_emptiness
  : forall (K : Type) (compare : K -> K -> Comparison) (V : Type) (k : K),
      Map.Sorted.find k (@Map.Sorted.empty K compare V) = None
  := @Map.Sorted.Law.emptiness.

Example types_collection_all_delivers_map_sorted_membership_projection
  : forall (K : Type) (compare : K -> K -> Comparison) (V : Type) (k : K) (m : Map.Sorted compare V),
      Map.Sorted.test.member k m
      = Tree.Avl.test.member compare k (Tree.Avl.map Product.first (Map.Sorted.convert.into.avl m))
  := @Map.Sorted.Law.membership.projection.

Example types_collection_all_delivers_map_sorted_membership_specification
  : forall (K : Type) (compare : K -> K -> Comparison) (V : Type) (k : K) (m : Map.Sorted compare V),
      Map.Sorted.test.member k m = true <-> (forsome (v : V), Map.Sorted.find k m = Some v)
  := @Map.Sorted.Law.membership.specification.

Example types_collection_all_delivers_map_sorted_insertion_retrieval
  : forall (K : Type) (compare : K -> K -> Comparison) (V : Type) (lt : K -> K -> Prop)
      (C : Ordered compare lt) (k : K) (v : V) (m : Map.Sorted compare V),
      Map.Sorted.find k (Map.Sorted.insert k v m) = Some v
  := @Map.Sorted.Law.insertion.retrieval.

Example types_collection_all_delivers_map_sorted_insertion_independence
  : forall (K : Type) (compare : K -> K -> Comparison) (V : Type) (lt : K -> K -> Prop)
      (C : Ordered compare lt) (j : K) (k : K) (v : V) (m : Map.Sorted compare V),
      ~ (j = k) -> Map.Sorted.find j (Map.Sorted.insert k v m) = Map.Sorted.find j m
  := @Map.Sorted.Law.insertion.independence.

Example types_collection_all_delivers_map_sorted_insertion_size_growth
  : forall (K : Type) (compare : K -> K -> Comparison) (V : Type) (lt : K -> K -> Prop)
      (C : Ordered compare lt) (k : K) (v : V) (m : Map.Sorted compare V),
      Map.Sorted.test.member k m = false ->
      Map.Sorted.size (Map.Sorted.insert k v m) = (++ (Map.Sorted.size m))%nat0_fast
  := @Map.Sorted.Law.insertion.size.growth.

Example types_collection_all_delivers_map_sorted_insertion_size_invariance
  : forall (K : Type) (compare : K -> K -> Comparison) (V : Type) (lt : K -> K -> Prop)
      (C : Ordered compare lt) (k : K) (v : V) (m : Map.Sorted compare V),
      Map.Sorted.test.member k m = true -> Map.Sorted.size (Map.Sorted.insert k v m) = Map.Sorted.size m
  := @Map.Sorted.Law.insertion.size.invariance.

Example types_collection_all_delivers_map_sorted_removal_absence
  : forall (K : Type) (compare : K -> K -> Comparison) (V : Type) (lt : K -> K -> Prop)
      (C : Ordered compare lt) (k : K) (m : Map.Sorted compare V),
      Map.Sorted.find k (Map.Sorted.remove k m) = None
  := @Map.Sorted.Law.removal.absence.

Example types_collection_all_delivers_map_sorted_removal_independence
  : forall (K : Type) (compare : K -> K -> Comparison) (V : Type) (lt : K -> K -> Prop)
      (C : Ordered compare lt) (j : K) (k : K) (m : Map.Sorted compare V),
      ~ (j = k) -> Map.Sorted.find j (Map.Sorted.remove k m) = Map.Sorted.find j m
  := @Map.Sorted.Law.removal.independence.

Example types_collection_all_delivers_map_sorted_removal_size_shrinkage
  : forall (K : Type) (compare : K -> K -> Comparison) (V : Type) (lt : K -> K -> Prop)
      (C : Ordered compare lt) (k : K) (m : Map.Sorted compare V),
      Map.Sorted.test.member k m = true ->
      (++ (Map.Sorted.size (Map.Sorted.remove k m)))%nat0_fast = Map.Sorted.size m
  := @Map.Sorted.Law.removal.size.shrinkage.

Example types_collection_all_delivers_map_sorted_removal_size_invariance
  : forall (K : Type) (compare : K -> K -> Comparison) (V : Type) (lt : K -> K -> Prop)
      (C : Ordered compare lt) (k : K) (m : Map.Sorted compare V),
      Map.Sorted.test.member k m = false -> Map.Sorted.size (Map.Sorted.remove k m) = Map.Sorted.size m
  := @Map.Sorted.Law.removal.size.invariance.

Example types_collection_all_computes_map_sorted_convert_from_list
  : Map.Sorted.convert.into.list
      (Map.Sorted.convert.from.list Nat0.compare
        (Product.introduction 2%n0 true
          :: Product.introduction 1%n0 false
          :: Product.introduction 2%n0 false
          :: [])%list)
    = (Product.introduction 1%n0 false :: Product.introduction 2%n0 false :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_map_sorted_conversion_list_emptiness
  : forall (K : Type) (compare : K -> K -> Comparison) (V : Type) (lt : K -> K -> Prop)
      (C : Ordered compare lt),
      @Map.Sorted.convert.from.list K compare V lt C []%list = Map.Sorted.empty compare
  := @Map.Sorted.Law.conversion.list.emptiness.

Example types_collection_all_delivers_map_sorted_conversion_list_appending
  : forall (K : Type) (compare : K -> K -> Comparison) (V : Type) (lt : K -> K -> Prop)
      (C : Ordered compare lt) (l : List (Product K V)) (p : Product K V),
      Map.Sorted.convert.from.list compare (List.append l p)
      = Map.Sorted.insert (Product.first p) (Product.second p) (Map.Sorted.convert.from.list compare l)
  := @Map.Sorted.Law.conversion.list.appending.

Example types_collection_all_delivers_map_sorted_conversion_list_retrieval
  : forall (K : Type) (compare : K -> K -> Comparison) (V : Type) (lt : K -> K -> Prop)
      (C : Ordered compare lt) (l : List (Product K V)) (k : K) (v : V),
      Map.Sorted.find k (Map.Sorted.convert.from.list compare (List.append l (Product.introduction k v)))
      = Some v
  := @Map.Sorted.Law.conversion.list.retrieval.

Example types_collection_all_delivers_map_sorted_conversion_list_independence
  : forall (K : Type) (compare : K -> K -> Comparison) (V : Type) (lt : K -> K -> Prop)
      (C : Ordered compare lt) (l : List (Product K V)) (p : Product K V) (j : K),
      ~ (j = Product.first p) ->
      Map.Sorted.find j (Map.Sorted.convert.from.list compare (List.append l p))
      = Map.Sorted.find j (Map.Sorted.convert.from.list compare l)
  := @Map.Sorted.Law.conversion.list.independence.

Example types_collection_all_computes_map_sorted_keys_values_fold
  : Map.Sorted.keys
      (Map.Sorted.insert 2%n0 false
        (Map.Sorted.insert 3%n0 true
          (Map.Sorted.insert 1%n0 true (Map.Sorted.insert 2%n0 true (Map.Sorted.empty Nat0.compare)))))
    = (1%n0 :: 2%n0 :: 3%n0 :: [])%list
    /\ Map.Sorted.values
        (Map.Sorted.insert 2%n0 false
          (Map.Sorted.insert 3%n0 true
            (Map.Sorted.insert 1%n0 true
              (Map.Sorted.insert 2%n0 true (Map.Sorted.empty Nat0.compare)))))
        = (true :: false :: true :: [])%list
    /\ Map.Sorted.fold
        (fun (acc : Nat0) (k : Nat0) (v : Bool) . (acc + k)%n0) 0%n0
        (Map.Sorted.insert 2%n0 false
          (Map.Sorted.insert 3%n0 true
            (Map.Sorted.insert 1%n0 true
              (Map.Sorted.insert 2%n0 true (Map.Sorted.empty Nat0.compare)))))
        = 6%n0
  := conjoin (Identity.reflexivity _), (conjoin (Identity.reflexivity _), (Identity.reflexivity _)).

Example types_collection_all_delivers_map_sorted_keys_order
  : forall (K : Type) (compare : K -> K -> Comparison) (V : Type) (lt : K -> K -> Prop)
      (C : Ordered compare lt) (m : Map.Sorted compare V),
      List.Sorted (Ordered.less_than compare) (Map.Sorted.keys m)
  := @Map.Sorted.Law.keys.order.

Example types_collection_all_delivers_map_sorted_keys_length
  : forall (K : Type) (compare : K -> K -> Comparison) (V : Type) (m : Map.Sorted compare V),
      List.length (Map.Sorted.keys m) = Map.Sorted.size m
  := @Map.Sorted.Law.keys.length.

Example types_collection_all_delivers_map_sorted_keys_membership
  : forall (K : Type) (compare : K -> K -> Comparison) (V : Type) (lt : K -> K -> Prop)
      (C : Ordered compare lt) (k : K) (m : Map.Sorted compare V),
      Map.Sorted.test.member k m = true <-> (Map.Sorted.keys m contains_member k)%container
  := @Map.Sorted.Law.keys.membership.

Example types_collection_all_delivers_map_sorted_values_length
  : forall (K : Type) (compare : K -> K -> Comparison) (V : Type) (m : Map.Sorted compare V),
      List.length (Map.Sorted.values m) = Map.Sorted.size m
  := @Map.Sorted.Law.values.length.

Example types_collection_all_computes_map_sorted_map
  : Map.Sorted.find 2%n0
      (Map.Sorted.map Bool.negate
        (Map.Sorted.insert 2%n0 false
          (Map.Sorted.insert 3%n0 true
            (Map.Sorted.insert 1%n0 true
              (Map.Sorted.insert 2%n0 true (Map.Sorted.empty Nat0.compare))))))
    = Some true
    /\ Map.Sorted.values
        (Map.Sorted.map Bool.negate
          (Map.Sorted.insert 2%n0 false
            (Map.Sorted.insert 3%n0 true
              (Map.Sorted.insert 1%n0 true
                (Map.Sorted.insert 2%n0 true (Map.Sorted.empty Nat0.compare))))))
        = (false :: true :: false :: [])%list
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_collection_all_delivers_map_sorted_contains
  : forall (K : Type) (compare : K -> K -> Comparison) (V : Type) (k : K) (m : Map.Sorted compare V),
      Map.Sorted.Contains k m = (Map.Sorted.test.member k m = true)
  := fun (K : Type) (compare : K -> K -> Comparison) (V : Type) (k : K) (m : Map.Sorted compare V) .
      Identity.reflexivity (Map.Sorted.test.member k m = true).

Example types_collection_all_delivers_map_sorted_sized
  : forall (K : Type) (compare : K -> K -> Comparison) (V : Type) (m : Map.Sorted compare V),
      Sized.cardinality m = Map.Sorted.size m
  := fun (K : Type) (compare : K -> K -> Comparison) (V : Type) (m : Map.Sorted compare V) .
      Identity.reflexivity (Map.Sorted.size m).

Example types_collection_all_delivers_map_sorted_container
  : forall (K : Type) (compare : K -> K -> Comparison) (V : Type) (k : K) (m : Map.Sorted compare V),
      Container.Contains k m = Map.Sorted.Contains k m
  := fun (K : Type) (compare : K -> K -> Comparison) (V : Type) (k : K) (m : Map.Sorted compare V) .
      Identity.reflexivity (Map.Sorted.Contains k m).

Example types_collection_all_computes_map_sorted_iterable
  : List.convert.from.iterator
      (Iterable.seed
        (Map.Sorted.insert 2%n0 false (Map.Sorted.insert 1%n0 true (Map.Sorted.empty Nat0.compare))))
    = ((1%n0, true)%prod :: (2%n0, false)%prod :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_map_sorted_iteration_specification
  : forall (K : Type) (compare : K -> K -> Comparison) (V : Type) (m : Map.Sorted compare V),
      List.convert.from.iterator (Iterable.seed m) = Map.Sorted.convert.into.list m
  := @Map.Sorted.Law.iteration.specification.

Example types_collection_all_delivers_map_sorted_membership_notation
  : (Map.Sorted.insert 2%n0 0%n0 (Map.Sorted.insert 1%n0 5%n0 (Map.Sorted.empty Nat0.compare))
      contains_member 2%n0)%container
  := Identity.reflexivity true.

Example types_collection_all_delivers_tree_avl_mapping_composition
  : forall (A : Type) (B : Type) (C : Type) (f : A -> B) (g : B -> C) (t : Tree.Avl A),
      Tree.Avl.map g (Tree.Avl.map f t) = Tree.Avl.map (fun (a : A) . g (f a)) t
  := @Tree.Avl.Law.mapping.composition.

Example types_collection_all_delivers_tree_avl_mapping_extensionality
  : forall (A : Type) (B : Type) (f : A -> B) (g : A -> B) (t : Tree.Avl A),
      (forall (a : A), f a = g a) -> Tree.Avl.map f t = Tree.Avl.map g t
  := @Tree.Avl.Law.mapping.extensionality.

Example types_collection_all_delivers_tree_avl_mapping_identity
  : forall (A : Type) (t : Tree.Avl A), Tree.Avl.map (fun (a : A) . a) t = t
  := @Tree.Avl.Law.mapping.identity.

Example types_collection_all_computes_tree_avl_minimum_maximum
  : Tree.Avl.minimum
      (Tree.Avl.insert Nat0.compare 5%n0
        (Tree.Avl.insert Nat0.compare 1%n0 (Tree.Avl.insert Nat0.compare 3%n0 Tree.Avl.Leaf)))
    = Some 1%n0
    /\ Tree.Avl.maximum
        (Tree.Avl.insert Nat0.compare 5%n0
          (Tree.Avl.insert Nat0.compare 1%n0 (Tree.Avl.insert Nat0.compare 3%n0 Tree.Avl.Leaf)))
        = Some 5%n0
    /\ Tree.Avl.minimum (@Tree.Avl.Leaf Nat0) = None
  := conjoin (Identity.reflexivity _), (conjoin (Identity.reflexivity _), (Identity.reflexivity _)).

Example types_collection_all_computes_tree_avl_floor_ceiling
  : Tree.Avl.floor Nat0.compare (fun (n : Nat0) . n) 4%n0
      (Tree.Avl.insert Nat0.compare 5%n0
        (Tree.Avl.insert Nat0.compare 1%n0 (Tree.Avl.insert Nat0.compare 3%n0 Tree.Avl.Leaf)))
    = Some 3%n0
    /\ Tree.Avl.ceiling Nat0.compare (fun (n : Nat0) . n) 4%n0
        (Tree.Avl.insert Nat0.compare 5%n0
          (Tree.Avl.insert Nat0.compare 1%n0 (Tree.Avl.insert Nat0.compare 3%n0 Tree.Avl.Leaf)))
        = Some 5%n0
    /\ Tree.Avl.floor Nat0.compare (fun (n : Nat0) . n) 0%n0
        (Tree.Avl.insert Nat0.compare 5%n0
          (Tree.Avl.insert Nat0.compare 1%n0 (Tree.Avl.insert Nat0.compare 3%n0 Tree.Avl.Leaf)))
        = None
  := conjoin (Identity.reflexivity _), (conjoin (Identity.reflexivity _), (Identity.reflexivity _)).

Example types_collection_all_delivers_tree_avl_minimum_absence_specification
  : forall (A : Type) (t : Tree.Avl A),
      Tree.Avl.minimum t = None
      <-> (forall (a : A), ~ Tree.Binary.Contains a (Tree.Avl.convert.into.tree t))
  := @Tree.Avl.Law.minimum.absence.specification.

Example types_collection_all_delivers_tree_avl_minimum_specification
  : forall (A : Type) (K : Type) (compare : K -> K -> Comparison) (lt : K -> K -> Prop),
      Ordered compare lt ->
      forall (key : A -> K) (a : A) (t : Tree.Avl A),
        Tree.Avl.Ordered lt (Tree.Avl.map key t)
        -> (Tree.Avl.minimum t = Some a
            <-> Tree.Binary.Contains a (Tree.Avl.convert.into.tree t)
                /\ (forall (b : A),
                      Tree.Binary.Contains b (Tree.Avl.convert.into.tree t)
                      -> Closure.Reflexive lt (key a) (key b)))
  := @Tree.Avl.Law.minimum.specification.

Example types_collection_all_delivers_tree_avl_maximum_absence_specification
  : forall (A : Type) (t : Tree.Avl A),
      Tree.Avl.maximum t = None
      <-> (forall (a : A), ~ Tree.Binary.Contains a (Tree.Avl.convert.into.tree t))
  := @Tree.Avl.Law.maximum.absence.specification.

Example types_collection_all_delivers_tree_avl_maximum_specification
  : forall (A : Type) (K : Type) (compare : K -> K -> Comparison) (lt : K -> K -> Prop),
      Ordered compare lt ->
      forall (key : A -> K) (a : A) (t : Tree.Avl A),
        Tree.Avl.Ordered lt (Tree.Avl.map key t)
        -> (Tree.Avl.maximum t = Some a
            <-> Tree.Binary.Contains a (Tree.Avl.convert.into.tree t)
                /\ (forall (b : A),
                      Tree.Binary.Contains b (Tree.Avl.convert.into.tree t)
                      -> Closure.Reflexive lt (key b) (key a)))
  := @Tree.Avl.Law.maximum.specification.

Example types_collection_all_delivers_tree_avl_floor_absence_specification
  : forall (A : Type) (K : Type) (compare : K -> K -> Comparison) (lt : K -> K -> Prop),
      Ordered compare lt ->
      forall (key : A -> K) (k : K) (t : Tree.Avl A),
        Tree.Avl.Ordered lt (Tree.Avl.map key t)
        -> (Tree.Avl.floor compare key k t = None
            <-> (forall (a : A),
                  Tree.Binary.Contains a (Tree.Avl.convert.into.tree t) -> lt k (key a)))
  := @Tree.Avl.Law.floor.absence.specification.

Example types_collection_all_delivers_tree_avl_floor_specification
  : forall (A : Type) (K : Type) (compare : K -> K -> Comparison) (lt : K -> K -> Prop),
      Ordered compare lt ->
      forall (key : A -> K) (k : K) (a : A) (t : Tree.Avl A),
        Tree.Avl.Ordered lt (Tree.Avl.map key t)
        -> (Tree.Avl.floor compare key k t = Some a
            <-> Tree.Binary.Contains a (Tree.Avl.convert.into.tree t)
                /\ Closure.Reflexive lt (key a) k
                /\ (forall (b : A),
                      Tree.Binary.Contains b (Tree.Avl.convert.into.tree t)
                      -> lt (key a) (key b) -> ~ Closure.Reflexive lt (key b) k))
  := @Tree.Avl.Law.floor.specification.

Example types_collection_all_delivers_tree_avl_ceiling_absence_specification
  : forall (A : Type) (K : Type) (compare : K -> K -> Comparison) (lt : K -> K -> Prop),
      Ordered compare lt ->
      forall (key : A -> K) (k : K) (t : Tree.Avl A),
        Tree.Avl.Ordered lt (Tree.Avl.map key t)
        -> (Tree.Avl.ceiling compare key k t = None
            <-> (forall (a : A),
                  Tree.Binary.Contains a (Tree.Avl.convert.into.tree t) -> lt (key a) k))
  := @Tree.Avl.Law.ceiling.absence.specification.

Example types_collection_all_delivers_tree_avl_ceiling_specification
  : forall (A : Type) (K : Type) (compare : K -> K -> Comparison) (lt : K -> K -> Prop),
      Ordered compare lt ->
      forall (key : A -> K) (k : K) (a : A) (t : Tree.Avl A),
        Tree.Avl.Ordered lt (Tree.Avl.map key t)
        -> (Tree.Avl.ceiling compare key k t = Some a
            <-> Tree.Binary.Contains a (Tree.Avl.convert.into.tree t)
                /\ Closure.Reflexive lt k (key a)
                /\ (forall (b : A),
                      Tree.Binary.Contains b (Tree.Avl.convert.into.tree t)
                      -> lt (key b) (key a) -> ~ Closure.Reflexive lt k (key b)))
  := @Tree.Avl.Law.ceiling.specification.

Example types_collection_all_computes_tree_avl_link
  : Tree.Binary.convert.into.list
      (Tree.Avl.convert.into.tree
        (Tree.Avl.link
          (Menge.Sorted.convert.into.avl
            (Menge.Sorted.convert.from.list Nat0.compare (1%n0 :: 2%n0 :: 3%n0 :: 4%n0 :: [])%list))
          5%n0
          Tree.Avl.Leaf))
    = (1%n0 :: 2%n0 :: 3%n0 :: 4%n0 :: 5%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_tree_avl_split
  : Tree.Binary.convert.into.list
      (Tree.Avl.convert.into.tree
        (Product.first
          (Tree.Avl.split Nat0.compare (fun (n : Nat0) . n) 3%n0
            (Menge.Sorted.convert.into.avl
              (Menge.Sorted.convert.from.list Nat0.compare
                (1%n0 :: 2%n0 :: 3%n0 :: 4%n0 :: 5%n0 :: [])%list)))))
    = (1%n0 :: 2%n0 :: [])%list
    /\ Product.first
        (Product.second
          (Tree.Avl.split Nat0.compare (fun (n : Nat0) . n) 3%n0
            (Menge.Sorted.convert.into.avl
              (Menge.Sorted.convert.from.list Nat0.compare
                (1%n0 :: 2%n0 :: 3%n0 :: 4%n0 :: 5%n0 :: [])%list))))
        = Some 3%n0
    /\ Tree.Binary.convert.into.list
        (Tree.Avl.convert.into.tree
          (Product.second
            (Product.second
              (Tree.Avl.split Nat0.compare (fun (n : Nat0) . n) 3%n0
                (Menge.Sorted.convert.into.avl
                  (Menge.Sorted.convert.from.list Nat0.compare
                    (1%n0 :: 2%n0 :: 3%n0 :: 4%n0 :: 5%n0 :: [])%list))))))
        = (4%n0 :: 5%n0 :: [])%list
  := conjoin (Identity.reflexivity _),
      (conjoin (Identity.reflexivity _), (Identity.reflexivity _)).

Example types_collection_all_delivers_tree_avl_linking_right_membership
  : forall (A : Type) (l : Tree.Avl A) (a : A) (r : Tree.Avl A) (c : A),
      Tree.Binary.Contains c (Tree.Avl.convert.into.tree (Tree.Avl.link.right l a r))
      <-> Tree.Binary.Contains c (Tree.Avl.convert.into.tree (Tree.Avl.node l a r))
  := @Tree.Avl.Law.linking.right.membership.

Example types_collection_all_delivers_tree_avl_linking_right_measurement
  : forall (A : Type) (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
      Tree.Avl.Measured l -> Tree.Avl.Measured r -> Tree.Avl.Measured (Tree.Avl.link.right l a r)
  := @Tree.Avl.Law.linking.right.measurement.

Example types_collection_all_delivers_tree_avl_linking_right_invariance
  : forall (A : Type) (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
      Tree.Avl.Measured l -> Tree.Avl.Measured r -> Tree.Avl.Balanced l -> Tree.Avl.Balanced r
      -> (Tree.Avl.height r <= Tree.Avl.height l)%nat0_fast
      -> Tree.Avl.Balanced (Tree.Avl.link.right l a r)
        /\ (Tree.Avl.height (Tree.Avl.link.right l a r) = Tree.Avl.height l
            \/ Tree.Avl.height (Tree.Avl.link.right l a r)
                = Nat0.Fast.increment (Tree.Avl.height l))
  := @Tree.Avl.Law.linking.right.invariance.

Example types_collection_all_delivers_tree_avl_linking_right_order
  : forall (A : Type) (lt : A -> A -> Prop),
      (forall (x : A) (y : A) (z : A), lt x y -> lt y z -> lt x z) ->
      forall (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
        Tree.Avl.Ordered lt (Tree.Avl.node l a r) -> Tree.Avl.Ordered lt (Tree.Avl.link.right l a r)
  := @Tree.Avl.Law.linking.right.order.

Example types_collection_all_delivers_tree_avl_linking_left_membership
  : forall (A : Type) (l : Tree.Avl A) (a : A) (r : Tree.Avl A) (c : A),
      Tree.Binary.Contains c (Tree.Avl.convert.into.tree (Tree.Avl.link.left l a r))
      <-> Tree.Binary.Contains c (Tree.Avl.convert.into.tree (Tree.Avl.node l a r))
  := @Tree.Avl.Law.linking.left.membership.

Example types_collection_all_delivers_tree_avl_linking_left_measurement
  : forall (A : Type) (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
      Tree.Avl.Measured l -> Tree.Avl.Measured r -> Tree.Avl.Measured (Tree.Avl.link.left l a r)
  := @Tree.Avl.Law.linking.left.measurement.

Example types_collection_all_delivers_tree_avl_linking_left_invariance
  : forall (A : Type) (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
      Tree.Avl.Measured l -> Tree.Avl.Measured r -> Tree.Avl.Balanced l -> Tree.Avl.Balanced r
      -> (Tree.Avl.height l <= Tree.Avl.height r)%nat0_fast
      -> Tree.Avl.Balanced (Tree.Avl.link.left l a r)
        /\ (Tree.Avl.height (Tree.Avl.link.left l a r) = Tree.Avl.height r
            \/ Tree.Avl.height (Tree.Avl.link.left l a r)
                = Nat0.Fast.increment (Tree.Avl.height r))
  := @Tree.Avl.Law.linking.left.invariance.

Example types_collection_all_delivers_tree_avl_linking_left_order
  : forall (A : Type) (lt : A -> A -> Prop),
      (forall (x : A) (y : A) (z : A), lt x y -> lt y z -> lt x z) ->
      forall (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
        Tree.Avl.Ordered lt (Tree.Avl.node l a r) -> Tree.Avl.Ordered lt (Tree.Avl.link.left l a r)
  := @Tree.Avl.Law.linking.left.order.

Example types_collection_all_delivers_tree_avl_linking_membership
  : forall (A : Type) (l : Tree.Avl A) (a : A) (r : Tree.Avl A) (c : A),
      Tree.Binary.Contains c (Tree.Avl.convert.into.tree (Tree.Avl.link l a r))
      <-> Tree.Binary.Contains c (Tree.Avl.convert.into.tree (Tree.Avl.node l a r))
  := @Tree.Avl.Law.linking.membership.

Example types_collection_all_delivers_tree_avl_linking_preservation_order
  : forall (A : Type) (lt : A -> A -> Prop),
      (forall (x : A) (y : A) (z : A), lt x y -> lt y z -> lt x z) ->
      forall (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
        Tree.Avl.Ordered lt (Tree.Avl.node l a r) -> Tree.Avl.Ordered lt (Tree.Avl.link l a r)
  := @Tree.Avl.Law.linking.preservation.order.

Example types_collection_all_delivers_tree_avl_linking_preservation_measurement
  : forall (A : Type) (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
      Tree.Avl.Measured l -> Tree.Avl.Measured r -> Tree.Avl.Measured (Tree.Avl.link l a r)
  := @Tree.Avl.Law.linking.preservation.measurement.

Example types_collection_all_delivers_tree_avl_linking_preservation_balance
  : forall (A : Type) (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
      Tree.Avl.Measured l -> Tree.Avl.Measured r -> Tree.Avl.Balanced l -> Tree.Avl.Balanced r
      -> Tree.Avl.Balanced (Tree.Avl.link l a r)
  := @Tree.Avl.Law.linking.preservation.balance.

Example types_collection_all_delivers_tree_avl_linking_height
  : forall (A : Type) (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
      Tree.Avl.Measured l -> Tree.Avl.Measured r -> Tree.Avl.Balanced l -> Tree.Avl.Balanced r
      -> Tree.Avl.height (Tree.Avl.link l a r)
        = Nat0.Fast.max (Tree.Avl.height l) (Tree.Avl.height r)
        \/ Tree.Avl.height (Tree.Avl.link l a r)
            = Nat0.Fast.increment (Nat0.Fast.max (Tree.Avl.height l) (Tree.Avl.height r))
  := @Tree.Avl.Law.linking.height.

Example types_collection_all_delivers_tree_avl_mapping_commutation_linking
  : forall (A : Type) (B : Type) (f : A -> B) (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
      Tree.Avl.map f (Tree.Avl.link l a r)
      = Tree.Avl.link (Tree.Avl.map f l) (f a) (Tree.Avl.map f r)
  := @Tree.Avl.Law.mapping.commutation.linking.

Example types_collection_all_delivers_tree_avl_mapping_commutation_splitting
  : forall (A : Type) (B : Type) (K : Type) (compare : K -> K -> Comparison) (key : B -> K)
      (f : A -> B) (k : K) (t : Tree.Avl A),
      Tree.Avl.split compare key k (Tree.Avl.map f t)
      = Product.map.both (Tree.Avl.map f) (Product.map.both (Option.map f) (Tree.Avl.map f))
          (Tree.Avl.split compare (fun (a : A) . key (f a)) k t)
  := @Tree.Avl.Law.mapping.commutation.splitting.

Example types_collection_all_delivers_tree_avl_splitting_below
  : forall (A : Type) (K : Type) (compare : K -> K -> Comparison) (lt : K -> K -> Prop),
      Ordered compare lt ->
      forall (key : A -> K) (k : K) (t : Tree.Avl A) (c : A),
        Tree.Avl.Ordered lt (Tree.Avl.map key t)
        -> (Tree.Binary.Contains c
              (Tree.Avl.convert.into.tree (Product.first (Tree.Avl.split compare key k t)))
            <-> Tree.Binary.Contains c (Tree.Avl.convert.into.tree t) /\ lt (key c) k)
  := @Tree.Avl.Law.splitting.below.

Example types_collection_all_delivers_tree_avl_splitting_middle
  : forall (A : Type) (K : Type) (compare : K -> K -> Comparison) (lt : K -> K -> Prop),
      Ordered compare lt ->
      forall (key : A -> K) (k : K) (t : Tree.Avl A) (b : A),
        Tree.Avl.Ordered lt (Tree.Avl.map key t)
        -> (Product.first (Product.second (Tree.Avl.split compare key k t)) = Some b
            <-> Tree.Binary.Contains b (Tree.Avl.convert.into.tree t) /\ key b = k)
  := @Tree.Avl.Law.splitting.middle.

Example types_collection_all_delivers_tree_avl_splitting_above
  : forall (A : Type) (K : Type) (compare : K -> K -> Comparison) (lt : K -> K -> Prop),
      Ordered compare lt ->
      forall (key : A -> K) (k : K) (t : Tree.Avl A) (c : A),
        Tree.Avl.Ordered lt (Tree.Avl.map key t)
        -> (Tree.Binary.Contains c
              (Tree.Avl.convert.into.tree
                (Product.second (Product.second (Tree.Avl.split compare key k t))))
            <-> Tree.Binary.Contains c (Tree.Avl.convert.into.tree t) /\ lt k (key c))
  := @Tree.Avl.Law.splitting.above.

Example types_collection_all_delivers_tree_avl_splitting_preservation_measurement
  : forall (A : Type) (K : Type) (compare : K -> K -> Comparison) (key : A -> K) (k : K)
      (t : Tree.Avl A),
      Tree.Avl.Measured t
      -> Tree.Avl.Measured (Product.first (Tree.Avl.split compare key k t))
        /\ Tree.Avl.Measured (Product.second (Product.second (Tree.Avl.split compare key k t)))
  := @Tree.Avl.Law.splitting.preservation.measurement.

Example types_collection_all_delivers_tree_avl_splitting_preservation_balance
  : forall (A : Type) (K : Type) (compare : K -> K -> Comparison) (key : A -> K) (k : K)
      (t : Tree.Avl A),
      Tree.Avl.Measured t -> Tree.Avl.Balanced t
      -> Tree.Avl.Balanced (Product.first (Tree.Avl.split compare key k t))
        /\ Tree.Avl.Balanced (Product.second (Product.second (Tree.Avl.split compare key k t)))
  := @Tree.Avl.Law.splitting.preservation.balance.

Example types_collection_all_delivers_tree_avl_splitting_preservation_order
  : forall (A : Type) (K : Type) (compare : K -> K -> Comparison) (lt : K -> K -> Prop),
      Ordered compare lt ->
      forall (key : A -> K) (k : K) (t : Tree.Avl A),
        Tree.Avl.Ordered lt (Tree.Avl.map key t)
        -> Tree.Avl.Ordered lt (Tree.Avl.map key (Product.first (Tree.Avl.split compare key k t)))
          /\ Tree.Avl.Ordered lt
              (Tree.Avl.map key
                (Product.second (Product.second (Tree.Avl.split compare key k t))))
  := @Tree.Avl.Law.splitting.preservation.order.

Example types_collection_all_delivers_map_sorted_tree_mapping_projection
  : forall (K : Type) (V : Type) (W : Type) (f : V -> W) (t : Tree.Avl (Product K V)),
      Tree.Avl.map Product.first (Tree.Avl.map (Product.map.second f) t) = Tree.Avl.map Product.first t
  := @Map.Sorted.Law.tree.mapping.projection.

Example types_collection_all_delivers_map_sorted_tree_mapping_validity
  : forall (K : Type) (V : Type) (W : Type) (compare : K -> K -> Comparison) (f : V -> W)
      (t : Tree.Avl (Product K V)),
      Assert (Tree.Avl.test.valid compare (Tree.Avl.map Product.first t)) ->
      Assert (Tree.Avl.test.valid compare (Tree.Avl.map Product.first (Tree.Avl.map (Product.map.second f) t)))
  := @Map.Sorted.Law.tree.mapping.validity.

Example types_collection_all_delivers_map_sorted_mapping_search
  : forall (K : Type) (compare : K -> K -> Comparison) (V : Type) (W : Type)
      (f : V -> W) (k : K) (m : Map.Sorted compare V),
      Map.Sorted.find k (Map.Sorted.map f m) = Option.map f (Map.Sorted.find k m)
  := @Map.Sorted.Law.mapping.search.

Example types_collection_all_delivers_map_sorted_mapping_keys
  : forall (K : Type) (compare : K -> K -> Comparison) (V : Type) (W : Type)
      (f : V -> W) (m : Map.Sorted compare V),
      Map.Sorted.keys (Map.Sorted.map f m) = Map.Sorted.keys m
  := @Map.Sorted.Law.mapping.keys.

Example types_collection_all_delivers_map_sorted_mapping_values
  : forall (K : Type) (compare : K -> K -> Comparison) (V : Type) (W : Type)
      (f : V -> W) (m : Map.Sorted compare V),
      Map.Sorted.values (Map.Sorted.map f m) = List.map f (Map.Sorted.values m)
  := @Map.Sorted.Law.mapping.values.

Example types_collection_all_delivers_map_sorted_mapping_conversion
  : forall (K : Type) (compare : K -> K -> Comparison) (V : Type) (W : Type)
      (f : V -> W) (m : Map.Sorted compare V),
      Map.Sorted.convert.into.list (Map.Sorted.map f m)
      = List.map (Product.map.second f) (Map.Sorted.convert.into.list m)
  := @Map.Sorted.Law.mapping.conversion.

Example types_collection_all_delivers_map_sorted_mapping_size
  : forall (K : Type) (compare : K -> K -> Comparison) (V : Type) (W : Type)
      (f : V -> W) (m : Map.Sorted compare V),
      Map.Sorted.size (Map.Sorted.map f m) = Map.Sorted.size m
  := @Map.Sorted.Law.mapping.size.

Example types_collection_all_computes_map_sorted_filter
  : Map.Sorted.convert.into.list
      (Map.Sorted.filter (fun (k : Nat0) (b : Bool) . b)
        (Map.Sorted.convert.from.list Nat0.compare
          (Product.introduction 1%n0 true
            :: Product.introduction 2%n0 false
            :: Product.introduction 3%n0 true
            :: [])%list))
    = (Product.introduction 1%n0 true :: Product.introduction 3%n0 true :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_map_sorted_conversion_retrieval
  : forall (K : Type) (compare : K -> K -> Comparison) (V : Type) (lt : K -> K -> Prop)
      (C : Ordered compare lt) (k : K) (v : V) (m : Map.Sorted compare V),
      Map.Sorted.find k m = Some v
      <-> (Map.Sorted.convert.into.list m contains_member (Product.introduction k v))%container
  := @Map.Sorted.Law.conversion.retrieval.

Example types_collection_all_delivers_map_sorted_filtering_retrieval
  : forall (K : Type) (compare : K -> K -> Comparison) (V : Type) (lt : K -> K -> Prop)
      (C : Ordered compare lt) (p : K -> V -> Bool) (k : K) (v : V) (m : Map.Sorted compare V),
      Map.Sorted.find k (Map.Sorted.filter p m) = Some v
      <-> Map.Sorted.find k m = Some v /\ p k v = true
  := @Map.Sorted.Law.filtering.retrieval.

Example types_collection_all_computes_map_sorted_lookups
  : Map.Sorted.minimum
      (Map.Sorted.convert.from.list Nat0.compare
        (Product.introduction 3%n0 false
          :: Product.introduction 1%n0 true
          :: Product.introduction 5%n0 true
          :: [])%list)
    = Some (Product.introduction 1%n0 true)
    /\ Map.Sorted.maximum
        (Map.Sorted.convert.from.list Nat0.compare
          (Product.introduction 3%n0 false
            :: Product.introduction 1%n0 true
            :: Product.introduction 5%n0 true
            :: [])%list)
        = Some (Product.introduction 5%n0 true)
    /\ Map.Sorted.floor 4%n0
        (Map.Sorted.convert.from.list Nat0.compare
          (Product.introduction 3%n0 false
            :: Product.introduction 1%n0 true
            :: Product.introduction 5%n0 true
            :: [])%list)
        = Some (Product.introduction 3%n0 false)
    /\ Map.Sorted.ceiling 4%n0
        (Map.Sorted.convert.from.list Nat0.compare
          (Product.introduction 3%n0 false
            :: Product.introduction 1%n0 true
            :: Product.introduction 5%n0 true
            :: [])%list)
        = Some (Product.introduction 5%n0 true)
    /\ Map.Sorted.floor 0%n0
        (Map.Sorted.convert.from.list Nat0.compare
          (Product.introduction 3%n0 false
            :: Product.introduction 1%n0 true
            :: Product.introduction 5%n0 true
            :: [])%list)
        = None
  := conjoin (Identity.reflexivity _),
      (conjoin (Identity.reflexivity _),
        (conjoin (Identity.reflexivity _),
          (conjoin (Identity.reflexivity _), (Identity.reflexivity _)))).

Example types_collection_all_computes_map_sorted_union
  : Map.Sorted.convert.into.list
      (Map.Sorted.union Bool.and
        (Map.Sorted.convert.from.list Nat0.compare
          (Product.introduction 1%n0 true :: Product.introduction 2%n0 true :: [])%list)
        (Map.Sorted.convert.from.list Nat0.compare
          (Product.introduction 2%n0 false :: Product.introduction 3%n0 true :: [])%list))
    = (Product.introduction 1%n0 true
        :: Product.introduction 2%n0 false
        :: Product.introduction 3%n0 true
        :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_map_sorted_minimum_absence_specification
  : forall (K : Type) (compare : K -> K -> Comparison) (V : Type) (lt : K -> K -> Prop)
      (C : Ordered compare lt) (m : Map.Sorted compare V),
      Map.Sorted.minimum m = None <-> (forall (k : K), Map.Sorted.find k m = None)
  := @Map.Sorted.Law.minimum.absence.specification.

Example types_collection_all_delivers_map_sorted_minimum_specification
  : forall (K : Type) (compare : K -> K -> Comparison) (V : Type) (lt : K -> K -> Prop)
      (C : Ordered compare lt) (k : K) (v : V) (m : Map.Sorted compare V),
      Map.Sorted.minimum m = Some (Product.introduction k v)
      <-> Map.Sorted.find k m = Some v
          /\ (forall (j : K) (w : V), Map.Sorted.find j m = Some w -> Closure.Reflexive lt k j)
  := @Map.Sorted.Law.minimum.specification.

Example types_collection_all_delivers_map_sorted_maximum_absence_specification
  : forall (K : Type) (compare : K -> K -> Comparison) (V : Type) (lt : K -> K -> Prop)
      (C : Ordered compare lt) (m : Map.Sorted compare V),
      Map.Sorted.maximum m = None <-> (forall (k : K), Map.Sorted.find k m = None)
  := @Map.Sorted.Law.maximum.absence.specification.

Example types_collection_all_delivers_map_sorted_maximum_specification
  : forall (K : Type) (compare : K -> K -> Comparison) (V : Type) (lt : K -> K -> Prop)
      (C : Ordered compare lt) (k : K) (v : V) (m : Map.Sorted compare V),
      Map.Sorted.maximum m = Some (Product.introduction k v)
      <-> Map.Sorted.find k m = Some v
          /\ (forall (j : K) (w : V), Map.Sorted.find j m = Some w -> Closure.Reflexive lt j k)
  := @Map.Sorted.Law.maximum.specification.

Example types_collection_all_delivers_map_sorted_floor_absence_specification
  : forall (K : Type) (compare : K -> K -> Comparison) (V : Type) (lt : K -> K -> Prop)
      (C : Ordered compare lt) (k : K) (m : Map.Sorted compare V),
      Map.Sorted.floor k m = None
      <-> (forall (j : K) (w : V), Map.Sorted.find j m = Some w -> lt k j)
  := @Map.Sorted.Law.floor.absence.specification.

Example types_collection_all_delivers_map_sorted_floor_specification
  : forall (K : Type) (compare : K -> K -> Comparison) (V : Type) (lt : K -> K -> Prop)
      (C : Ordered compare lt) (k : K) (k' : K) (v : V) (m : Map.Sorted compare V),
      Map.Sorted.floor k m = Some (Product.introduction k' v)
      <-> Map.Sorted.find k' m = Some v
          /\ Closure.Reflexive lt k' k
          /\ (forall (j : K), lt k' j -> Closure.Reflexive lt j k -> Map.Sorted.find j m = None)
  := @Map.Sorted.Law.floor.specification.

Example types_collection_all_delivers_map_sorted_ceiling_absence_specification
  : forall (K : Type) (compare : K -> K -> Comparison) (V : Type) (lt : K -> K -> Prop)
      (C : Ordered compare lt) (k : K) (m : Map.Sorted compare V),
      Map.Sorted.ceiling k m = None
      <-> (forall (j : K) (w : V), Map.Sorted.find j m = Some w -> lt j k)
  := @Map.Sorted.Law.ceiling.absence.specification.

Example types_collection_all_delivers_map_sorted_ceiling_specification
  : forall (K : Type) (compare : K -> K -> Comparison) (V : Type) (lt : K -> K -> Prop)
      (C : Ordered compare lt) (k : K) (k' : K) (v : V) (m : Map.Sorted compare V),
      Map.Sorted.ceiling k m = Some (Product.introduction k' v)
      <-> Map.Sorted.find k' m = Some v
          /\ Closure.Reflexive lt k k'
          /\ (forall (j : K), lt j k' -> Closure.Reflexive lt k j -> Map.Sorted.find j m = None)
  := @Map.Sorted.Law.ceiling.specification.

Example types_collection_all_delivers_map_sorted_union_retrieval
  : forall (K : Type) (compare : K -> K -> Comparison) (V : Type) (lt : K -> K -> Prop)
      (C : Ordered compare lt) (f : V -> V -> V) (k : K) (m1 : Map.Sorted compare V)
      (m2 : Map.Sorted compare V),
      Map.Sorted.find k (Map.Sorted.union f m1 m2)
      = Option.adjoin f (Map.Sorted.find k m1) (Map.Sorted.find k m2)
  := @Map.Sorted.Law.union.retrieval.

Example types_collection_all_computes_map_sorted_restrict
  : Map.Sorted.convert.into.list
      (Map.Sorted.restrict
        (Interval.introduction Nat0.compare
          (Interval.Endpoint.Closed 2%n0) (Interval.Endpoint.Open (Finite 4%n0)))
        (Map.Sorted.convert.from.list Nat0.compare
          (Product.introduction 1%n0 true
            :: Product.introduction 2%n0 false
            :: Product.introduction 3%n0 true
            :: Product.introduction 4%n0 false
            :: [])%list))
    = (Product.introduction 2%n0 false :: Product.introduction 3%n0 true :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_map_sorted_restrict_infinite_end
  : Map.Sorted.convert.into.list
      (Map.Sorted.restrict
        (Interval.introduction Nat0.compare
          (Interval.Endpoint.Open (Finite 2%n0)) (Interval.Endpoint.Open +inf))
        (Map.Sorted.convert.from.list Nat0.compare
          (Product.introduction 1%n0 true
            :: Product.introduction 2%n0 false
            :: Product.introduction 3%n0 true
            :: Product.introduction 4%n0 false
            :: [])%list))
    = (Product.introduction 3%n0 true :: Product.introduction 4%n0 false :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_map_sorted_restrict_empty
  : Map.Sorted.convert.into.list
      (Map.Sorted.restrict
        (Interval.introduction Nat0.compare
          (Interval.Endpoint.Open +inf) (Interval.Endpoint.Open +inf))
        (Map.Sorted.convert.from.list Nat0.compare
          (Product.introduction 1%n0 true :: Product.introduction 2%n0 false :: [])%list))
    = []%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_map_sorted_tree_restriction_validity
  : forall (K : Type) (V : Type) (compare : K -> K -> Comparison) (lt : K -> K -> Prop),
      Ordered compare lt ->
      forall (i : Interval compare) (t : Tree.Avl (Product K V)),
        Assert (Tree.Avl.test.valid compare (Tree.Avl.map Product.first t))
        -> Assert
            (Tree.Avl.test.valid compare
              (Tree.Avl.map Product.first (Map.Sorted.tree.restrict compare i t)))
  := @Map.Sorted.Law.tree.restriction.validity.

Example types_collection_all_delivers_map_sorted_tree_restriction_membership
  : forall (K : Type) (V : Type) (compare : K -> K -> Comparison) (lt : K -> K -> Prop),
      Ordered compare lt ->
      forall (i : Interval compare) (t : Tree.Avl (Product K V)) (p : Product K V),
        Tree.Avl.Ordered lt (Tree.Avl.map Product.first t) ->
        (Tree.Binary.Contains p (Tree.Avl.convert.into.tree (Map.Sorted.tree.restrict compare i t))
          <-> Tree.Binary.Contains p (Tree.Avl.convert.into.tree t)
              /\ Interval.Contains (Product.first p) i)
  := @Map.Sorted.Law.tree.restriction.membership.

Example types_collection_all_delivers_map_sorted_restriction_retrieval
  : forall (K : Type) (compare : K -> K -> Comparison) (V : Type) (lt : K -> K -> Prop)
      (C : Ordered compare lt) (i : Interval compare) (k : K) (v : V) (m : Map.Sorted compare V),
      Map.Sorted.find k (Map.Sorted.restrict i m) = Some v
      <-> Map.Sorted.find k m = Some v /\ Interval.Contains k i
  := @Map.Sorted.Law.restriction.retrieval.

Example types_collection_all_computes_list_summation
  : List.summation Nat0.add Nat0.Zero Nat0.increment (1%n0 :: 2%n0 :: 3%n0 :: [])%list = 9%n0
  := Identity.reflexivity _.

Example types_collection_all_delivers_list_summation_catamorphism
  : forall (X : Type) (A : Type) (plus : A -> A -> A) (zero : A) (g : X -> A) (l : List X),
      List.summation plus zero g l
      = List.fold.right (fun (x : X) (acc : A) . plus (g x) acc) zero l
  := @List.Law.summation.catamorphism.

Example types_collection_all_delivers_list_summation_specialization
  : forall (l : List Nat0.Fast),
      List.summation Nat0.Fast.add Nat0.Fast.Zero (fun (x : Nat0.Fast) . x) l = List.sum l
      /\ List.summation Nat0.Fast.mul 1%nat0_fast (fun (x : Nat0.Fast) . x) l = List.product l
  := fun (l : List Nat0.Fast) .
      conjoin (List.Law.summation.specialization.sum l), (List.Law.summation.specialization.product l).

Example types_collection_all_delivers_list_summation_mapping
  : forall (X : Type) (Y : Type) (A : Type) (plus : A -> A -> A) (zero : A) (g : Y -> A)
      (phi : X -> Y) (l : List X),
      List.summation plus zero g (List.map phi l)
      = List.summation plus zero (fun (x : X) . g (phi x)) l
  := @List.Law.summation.mapping.

Example types_collection_all_delivers_list_summation_concatenation
  : forall (g : Nat0 -> Nat0) (l1 : List Nat0) (l2 : List Nat0),
      List.summation Nat0.add Nat0.Zero g (l1 ++ l2)%list
      = Nat0.add (List.summation Nat0.add Nat0.Zero g l1) (List.summation Nat0.add Nat0.Zero g l2)
  := List.Law.summation.concatenation.

Example types_collection_all_delivers_list_summation_additivity
  : forall (g1 : Nat0 -> Nat0) (g2 : Nat0 -> Nat0) (l : List Nat0),
      List.summation Nat0.add Nat0.Zero (fun (x : Nat0) . Nat0.add (g1 x) (g2 x)) l
      = Nat0.add (List.summation Nat0.add Nat0.Zero g1 l) (List.summation Nat0.add Nat0.Zero g2 l)
  := List.Law.summation.additivity.

Example types_collection_all_delivers_list_summation_interchange
  : forall (f : Nat0 -> Nat0 -> Nat0) (l1 : List Nat0) (l2 : List Nat0),
      List.summation Nat0.add Nat0.Zero
        (fun (x : Nat0) . List.summation Nat0.add Nat0.Zero (fun (y : Nat0) . f x y) l2) l1
      = List.summation Nat0.add Nat0.Zero
          (fun (y : Nat0) . List.summation Nat0.add Nat0.Zero (fun (x : Nat0) . f x y) l1) l2
  := List.Law.summation.interchange.

(* The counts 3, 5 and 7 at the keys 1, 2 and 3. *)
Example types_collection_all_delivers_map_sorted_annotated
  : Map.Sorted Nat0.compare Nat0
  := Map.Sorted.convert.from.list Nat0.compare
      (Product.introduction 1%n0 3%n0
        :: Product.introduction 2%n0 5%n0
        :: Product.introduction 3%n0 7%n0
        :: [])%list.

Example types_collection_all_computes_map_sorted_annotated_annotation
  : Map.Sorted.Annotated.annotation Nat0.Zero 2%n0 types_collection_all_delivers_map_sorted_annotated = 5%n0
    /\ Map.Sorted.Annotated.annotation Nat0.Zero 4%n0 types_collection_all_delivers_map_sorted_annotated
        = Nat0.Zero
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_collection_all_computes_map_sorted_annotated_singleton
  : Map.Sorted.Annotated.annotation Nat0.Zero 7%n0 (Map.Sorted.Annotated.singleton Nat0.compare 7%n0 4%n0)
    = 4%n0
  := Identity.reflexivity _.

Example types_collection_all_computes_map_sorted_annotated_add
  : Map.Sorted.convert.into.list
      (Map.Sorted.Annotated.add Nat0.add Nat0.Zero types_collection_all_delivers_map_sorted_annotated
        (Map.Sorted.Annotated.singleton Nat0.compare 4%n0 1%n0))
    = (Product.introduction 1%n0 3%n0
        :: Product.introduction 2%n0 5%n0
        :: Product.introduction 3%n0 7%n0
        :: Product.introduction 4%n0 1%n0
        :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_map_sorted_annotated_scale
  : Map.Sorted.convert.into.list
      (Map.Sorted.Annotated.scale Nat0.mul (fun (k : Nat0) . k) types_collection_all_delivers_map_sorted_annotated)
    = (Product.introduction 1%n0 3%n0
        :: Product.introduction 2%n0 10%n0
        :: Product.introduction 3%n0 21%n0
        :: [])%list
  := Identity.reflexivity _.

(* The keys 1 and 3 go to 1, the key 2 to 0. *)
Example types_collection_all_computes_map_sorted_annotated_push_forward
  : Map.Sorted.convert.into.list
      (Map.Sorted.Annotated.push.forward Nat0.add Nat0.Zero Nat0.compare
        (fun (k : Nat0) . Nat0.modulo k (Nat.Successor Nat.One))
        types_collection_all_delivers_map_sorted_annotated)
    = (Product.introduction 0%n0 5%n0 :: Product.introduction 1%n0 10%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_map_sorted_annotated_sum
  : Map.Sorted.Annotated.sum Nat0.add Nat0.Zero types_collection_all_delivers_map_sorted_annotated = 15%n0
  := Identity.reflexivity _.

(* Every two keys go to their sum, with the product of their counts. *)
Example types_collection_all_computes_map_sorted_annotated_convolve
  : Map.Sorted.convert.into.list
      (Map.Sorted.Annotated.convolve Nat0.add Nat0.Zero Nat0.mul Nat0.compare Nat0.add
        types_collection_all_delivers_map_sorted_annotated types_collection_all_delivers_map_sorted_annotated)
    = (Product.introduction 2%n0 9%n0
        :: Product.introduction 3%n0 30%n0
        :: Product.introduction 4%n0 67%n0
        :: Product.introduction 5%n0 70%n0
        :: Product.introduction 6%n0 49%n0
        :: [])%list
    /\ Map.Sorted.Annotated.sum Nat0.add Nat0.Zero
        (Map.Sorted.Annotated.convolve Nat0.add Nat0.Zero Nat0.mul Nat0.compare Nat0.add
          types_collection_all_delivers_map_sorted_annotated types_collection_all_delivers_map_sorted_annotated)
        = 225%n0
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

(* Adding [0] at the key [4] holds one key more and coincides; the normal
 * form drops it again.
 *)
Example types_collection_all_computes_map_sorted_annotated_normalize
  : Map.Sorted.convert.into.list
      (Map.Sorted.Annotated.normalize Nat0.Zero
        (Map.Sorted.Annotated.add Nat0.add Nat0.Zero types_collection_all_delivers_map_sorted_annotated
          (Map.Sorted.Annotated.singleton Nat0.compare 4%n0 Nat0.Zero)))
    = (Product.introduction 1%n0 3%n0
        :: Product.introduction 2%n0 5%n0
        :: Product.introduction 3%n0 7%n0
        :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_map_sorted_annotated_test_coincident
  : Map.Sorted.Annotated.test.coincident Nat0.Zero types_collection_all_delivers_map_sorted_annotated
      (Map.Sorted.Annotated.add Nat0.add Nat0.Zero types_collection_all_delivers_map_sorted_annotated
        (Map.Sorted.Annotated.singleton Nat0.compare 4%n0 Nat0.Zero))
    = true
    /\ Map.Sorted.Annotated.test.coincident Nat0.Zero types_collection_all_delivers_map_sorted_annotated
        (Map.Sorted.Annotated.singleton Nat0.compare 1%n0 3%n0)
        = false
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_collection_all_delivers_list_sortedness_uniqueness
  : forall (A : Type) (lt : A -> A -> Bool),
      (forall (a : A), lt a a = false) ->
      (forall (a : A) (b : A) (c : A), lt a b = true -> lt b c = true -> lt a c = true) ->
      forall (l1 : List A) (l2 : List A),
        List.Sorted lt l1 -> List.Sorted lt l2 ->
        (forall (a : A), (l1 contains_member a <-> l2 contains_member a)%container) ->
        l1 = l2
  := @List.Law.sortedness.uniqueness.

Example types_collection_all_delivers_list_sortedness_filtering
  : forall (A : Type) (le : A -> A -> Bool) (p : A -> Bool) (l : List A),
      List.Sorted le l -> List.Sorted le (List.filter p l)
  := @List.Law.sortedness.filtering.

Example types_collection_all_delivers_map_sorted_insertion_iteration_absence
  : forall (k : Nat0) (m0 : Map.Sorted Nat0.compare Bool) (l : List (Product Nat0 Bool)),
      (forall (v : Bool), ~ (l contains_member (Product.introduction k v))%container) ->
      Map.Sorted.find k
        (List.fold.left
          (fun (m : Map.Sorted Nat0.compare Bool) (p : Product Nat0 Bool) .
            Map.Sorted.insert (Product.first p) (Product.second p) m)
          m0 l)
      = Map.Sorted.find k m0
  := Map.Sorted.Law.insertion.iteration.absence.

Example types_collection_all_delivers_map_sorted_insertion_iteration_presence
  : forall (k : Nat0) (v : Bool) (m0 : Map.Sorted Nat0.compare Bool)
      (l : List (Product Nat0 Bool)),
      List.Sorted
        (fun (p : Product Nat0 Bool) (q : Product Nat0 Bool) .
          Ordered.less_than Nat0.compare (Product.first p) (Product.first q))
        l ->
      (l contains_member (Product.introduction k v))%container ->
      Map.Sorted.find k
        (List.fold.left
          (fun (m : Map.Sorted Nat0.compare Bool) (p : Product Nat0 Bool) .
            Map.Sorted.insert (Product.first p) (Product.second p) m)
          m0 l)
      = Some v
  := Map.Sorted.Law.insertion.iteration.presence.

Example types_collection_all_delivers_map_sorted_annotated_normalization_coincidence
  : forall (m : Map.Sorted Nat0.compare Nat0),
      Map.Sorted.Annotated.Coincident Nat0.Zero (Map.Sorted.Annotated.normalize Nat0.Zero m) m
  := Map.Sorted.Annotated.Law.normalization.coincidence Nat0.Zero.

Example types_collection_all_delivers_map_sorted_annotated_normalization_support
  : forall (m : Map.Sorted Nat0.compare Nat0) (k : Nat0),
      Map.Sorted.test.member k (Map.Sorted.Annotated.normalize Nat0.Zero m)
      = Support.test Nat0.Zero (Map.Sorted.Annotated.annotation Nat0.Zero k m)
  := Map.Sorted.Annotated.Law.normalization.support Nat0.Zero.

Example types_collection_all_delivers_map_sorted_annotated_normalization_canonicity
  : forall (m1 : Map.Sorted Nat0.compare Nat0) (m2 : Map.Sorted Nat0.compare Nat0),
      Map.Sorted.Annotated.Coincident Nat0.Zero m1 m2 ->
      Map.Sorted.Annotated.normalize Nat0.Zero m1 = Map.Sorted.Annotated.normalize Nat0.Zero m2
  := Map.Sorted.Annotated.Law.normalization.canonicity Nat0.Zero.

Example types_collection_all_delivers_map_sorted_annotated_normalization_idempotence
  : forall (m : Map.Sorted Nat0.compare Nat0),
      Map.Sorted.Annotated.normalize Nat0.Zero (Map.Sorted.Annotated.normalize Nat0.Zero m)
      = Map.Sorted.Annotated.normalize Nat0.Zero m
  := Map.Sorted.Annotated.Law.normalization.idempotence Nat0.Zero.

Example types_collection_all_delivers_map_sorted_annotated_coincidence_reflection
  : forall (m1 : Map.Sorted Nat0.compare Nat0) (m2 : Map.Sorted Nat0.compare Nat0),
      Map.Sorted.Annotated.test.coincident Nat0.Zero m1 m2 = true <-> Map.Sorted.Annotated.Coincident Nat0.Zero m1 m2
  := Map.Sorted.Annotated.Law.coincidence.reflection Nat0.Zero.

Example types_collection_all_delivers_map_sorted_annotated_coincidence_symmetry
  : forall (K : Type) (compare : K -> K -> Comparison) (A : Type) (zero : A)
      (m1 : Map.Sorted compare A) (m2 : Map.Sorted compare A),
      Map.Sorted.Annotated.Coincident zero m1 m2 -> Map.Sorted.Annotated.Coincident zero m2 m1
  := @Map.Sorted.Annotated.Law.coincidence.symmetry.

Example types_collection_all_delivers_map_sorted_annotated_singleton_specification
  : forall (k : Nat0) (a : Nat0) (u : Nat0),
      Map.Sorted.Annotated.annotation Nat0.Zero u (Map.Sorted.Annotated.singleton Nat0.compare k a)
      = Support.iverson Nat0.Zero a (Ordered.equal_to Nat0.compare k u)
  := Map.Sorted.Annotated.Law.singleton.specification Nat0.compare Nat0.Zero.

Example types_collection_all_delivers_map_sorted_annotated_pushing_forward_specification
  : forall (h : Nat0 -> Nat0) (m : Map.Sorted Nat0.compare Nat0) (u : Nat0),
      Map.Sorted.Annotated.annotation Nat0.Zero u (Map.Sorted.Annotated.push.forward Nat0.add Nat0.Zero Nat0.compare h m)
      = Map.Sorted.Annotated.sum Nat0.add Nat0.Zero
          (Map.Sorted.Annotated.scale Nat0.mul
            (fun (k : Nat0) .
              Support.iverson Nat0.Zero (Nat0.Positive Nat.One) (Ordered.equal_to Nat0.compare (h k) u))
            m)
  := Map.Sorted.Annotated.Law.pushing.forward.specification.

Example types_collection_all_delivers_map_sorted_annotated_sum_splitting
  : forall (p : Nat0 -> Bool) (m : Map.Sorted Nat0.compare Nat0),
      Map.Sorted.Annotated.sum Nat0.add Nat0.Zero m
      = Nat0.add
          (Map.Sorted.Annotated.sum Nat0.add Nat0.Zero
            (Map.Sorted.Annotated.scale Nat0.mul
              (fun (k : Nat0) . Support.iverson Nat0.Zero (Nat0.Positive Nat.One) (p k)) m))
          (Map.Sorted.Annotated.sum Nat0.add Nat0.Zero
            (Map.Sorted.Annotated.scale Nat0.mul
              (fun (k : Nat0) .
                Support.iverson Nat0.Zero (Nat0.Positive Nat.One) (Bool.negate (p k)))
              m))
  := Map.Sorted.Annotated.Law.sum.splitting.

Example types_collection_all_delivers_map_sorted_annotated_addition_specification
  : forall (m1 : Map.Sorted Nat0.compare Nat0) (m2 : Map.Sorted Nat0.compare Nat0) (u : Nat0),
      Map.Sorted.Annotated.annotation Nat0.Zero u (Map.Sorted.Annotated.add Nat0.add Nat0.Zero m1 m2)
      = Nat0.add (Map.Sorted.Annotated.annotation Nat0.Zero u m1) (Map.Sorted.Annotated.annotation Nat0.Zero u m2)
  := Map.Sorted.Annotated.Law.addition.specification.

Example types_collection_all_delivers_map_sorted_annotated_sum_congruence
  : forall (m1 : Map.Sorted Nat0.compare Nat0) (m2 : Map.Sorted Nat0.compare Nat0),
      Map.Sorted.Annotated.Coincident Nat0.Zero m1 m2 ->
      Map.Sorted.Annotated.sum Nat0.add Nat0.Zero m1 = Map.Sorted.Annotated.sum Nat0.add Nat0.Zero m2
  := Map.Sorted.Annotated.Law.sum.congruence.

Example types_collection_all_delivers_map_sorted_annotated_accumulation_congruence
  : forall (h : Nat0 -> Nat0) (g : Nat0 -> Bool -> Nat0) (m1 : Map.Sorted Nat0.compare Bool)
      (m2 : Map.Sorted Nat0.compare Bool) (init : Map.Sorted Nat0.compare Nat0),
      (forall (k : Nat0), g k false = Nat0.Zero) ->
      Map.Sorted.Annotated.Coincident false m1 m2 ->
      Map.Sorted.Annotated.Coincident Nat0.Zero
        (Map.Sorted.Annotated.accumulate Nat0.add Nat0.Zero h g m1 init)
        (Map.Sorted.Annotated.accumulate Nat0.add Nat0.Zero h g m2 init)
  := Map.Sorted.Annotated.Law.accumulation.congruence false.

Example types_collection_all_delivers_map_sorted_annotated_sum_additivity
  : forall (m1 : Map.Sorted Nat0.compare Nat0) (m2 : Map.Sorted Nat0.compare Nat0),
      Map.Sorted.Annotated.sum Nat0.add Nat0.Zero (Map.Sorted.Annotated.add Nat0.add Nat0.Zero m1 m2)
      = Nat0.add (Map.Sorted.Annotated.sum Nat0.add Nat0.Zero m1) (Map.Sorted.Annotated.sum Nat0.add Nat0.Zero m2)
  := Map.Sorted.Annotated.Law.sum.additivity.

Example types_collection_all_delivers_map_sorted_annotated_sum_homogeneity
  : forall (a : Nat0) (m : Map.Sorted Nat0.compare Nat0),
      Map.Sorted.Annotated.sum Nat0.add Nat0.Zero (Map.Sorted.Annotated.scale Nat0.mul (fun (_ : Nat0) . a) m)
      = Nat0.mul a (Map.Sorted.Annotated.sum Nat0.add Nat0.Zero m)
  := Map.Sorted.Annotated.Law.sum.homogeneity.

Example types_collection_all_delivers_map_sorted_annotated_sum_invariance
  : forall (h : Nat0 -> Nat0) (m : Map.Sorted Nat0.compare Nat0),
      Map.Sorted.Annotated.sum Nat0.add Nat0.Zero (Map.Sorted.Annotated.push.forward Nat0.add Nat0.Zero Nat0.compare h m)
      = Map.Sorted.Annotated.sum Nat0.add Nat0.Zero m
  := Map.Sorted.Annotated.Law.sum.invariance.

Example types_collection_all_delivers_map_sorted_annotated_sum_multiplicativity
  : forall (h : Nat0 -> Nat0 -> Nat0) (m1 : Map.Sorted Nat0.compare Nat0)
      (m2 : Map.Sorted Nat0.compare Nat0),
      Map.Sorted.Annotated.sum Nat0.add Nat0.Zero
        (Map.Sorted.Annotated.convolve Nat0.add Nat0.Zero Nat0.mul Nat0.compare h m1 m2)
      = Nat0.mul (Map.Sorted.Annotated.sum Nat0.add Nat0.Zero m1) (Map.Sorted.Annotated.sum Nat0.add Nat0.Zero m2)
  := Map.Sorted.Annotated.Law.sum.multiplicativity.

Example types_collection_all_delivers_map_sorted_annotated_sum_weighting_convolution
  : forall (f : Nat0 -> Nat0) (h : Nat0 -> Nat0 -> Nat0) (m1 : Map.Sorted Nat0.compare Nat0)
      (m2 : Map.Sorted Nat0.compare Nat0),
      Map.Sorted.Annotated.sum Nat0.add Nat0.Zero
        (Map.Sorted.Annotated.scale Nat0.mul f
          (Map.Sorted.Annotated.convolve Nat0.add Nat0.Zero Nat0.mul Nat0.compare h m1 m2))
      = List.summation Nat0.add Nat0.Zero
          (fun (p1 : Product Nat0 Nat0) .
            List.summation Nat0.add Nat0.Zero
              (fun (p2 : Product Nat0 Nat0) .
                Nat0.mul (f (h (Product.first p1) (Product.first p2)))
                  (Nat0.mul (Product.second p1) (Product.second p2)))
              (Map.Sorted.convert.into.list m2))
          (Map.Sorted.convert.into.list m1)
  := Map.Sorted.Annotated.Law.sum.weighting.convolution.

Example types_collection_all_delivers_map_sorted_annotated_sum_weighting
  : forall (f : Nat0 -> Nat0) (h : Nat0 -> Nat0) (g : Nat0 -> Nat0 -> Nat0)
      (m : Map.Sorted Nat0.compare Nat0) (init : Map.Sorted Nat0.compare Nat0),
      Map.Sorted.Annotated.sum Nat0.add Nat0.Zero
        (Map.Sorted.Annotated.scale Nat0.mul f
          (Map.Sorted.Annotated.accumulate Nat0.add Nat0.Zero h g m init))
      = Nat0.add
          (Map.Sorted.Annotated.sum Nat0.add Nat0.Zero (Map.Sorted.Annotated.scale Nat0.mul f init))
          (List.summation Nat0.add Nat0.Zero
            (fun (p : Product Nat0 Nat0) .
              Nat0.mul (f (h (Product.first p))) (g (Product.first p) (Product.second p)))
            (Map.Sorted.convert.into.list m))
  := Map.Sorted.Annotated.Law.sum.weighting.

Example types_collection_all_delivers_map_sorted_annotated_sum_monotonicity
  : forall (R : Nat0 -> Nat0 -> Prop) (m1 : Map.Sorted Nat0.compare Nat0)
      (m2 : Map.Sorted Nat0.compare Nat0),
      R Nat0.Zero Nat0.Zero ->
      (forall (a : Nat0) (b : Nat0) (c : Nat0) (d : Nat0),
        R a c -> R b d -> R (Nat0.add a b) (Nat0.add c d)) ->
      (forall (k : Nat0),
        R (Map.Sorted.Annotated.annotation Nat0.Zero k m1)
          (Map.Sorted.Annotated.annotation Nat0.Zero k m2)) ->
      R (Map.Sorted.Annotated.sum Nat0.add Nat0.Zero m1) (Map.Sorted.Annotated.sum Nat0.add Nat0.Zero m2)
  := Map.Sorted.Annotated.Law.sum.monotonicity.

Example types_collection_all_delivers_map_sorted_annotated_sum_bound
  : forall (R : Nat0 -> Nat0 -> Prop) (m : Map.Sorted Nat0.compare Nat0) (k : Nat0),
      (forall (a : Nat0), R a a) ->
      (forall (a : Nat0), R Nat0.Zero a) ->
      (forall (a : Nat0) (b : Nat0) (c : Nat0) (d : Nat0),
        R a c -> R b d -> R (Nat0.add a b) (Nat0.add c d)) ->
      R (Map.Sorted.Annotated.annotation Nat0.Zero k m) (Map.Sorted.Annotated.sum Nat0.add Nat0.Zero m)
  := Map.Sorted.Annotated.Law.sum.bound.

Example types_collection_all_delivers_map_sorted_annotated_pushing_forward_composition
  : forall (h1 : Nat0 -> Nat0) (h2 : Nat0 -> Nat0) (m : Map.Sorted Nat0.compare Nat0),
      Map.Sorted.Annotated.Coincident Nat0.Zero
        (Map.Sorted.Annotated.push.forward Nat0.add Nat0.Zero Nat0.compare h2
          (Map.Sorted.Annotated.push.forward Nat0.add Nat0.Zero Nat0.compare h1 m))
        (Map.Sorted.Annotated.push.forward Nat0.add Nat0.Zero Nat0.compare (fun (k : Nat0) . h2 (h1 k)) m)
  := Map.Sorted.Annotated.Law.pushing.forward.composition.

Example types_collection_all_delivers_map_sorted_annotated_scaling_extensionality
  : forall (f : Nat0 -> Nat0) (g : Nat0 -> Nat0) (m : Map.Sorted Nat0.compare Nat0),
      (forall (k : Nat0), f k = g k \/ Map.Sorted.Annotated.annotation Nat0.Zero k m = Nat0.Zero) ->
      Map.Sorted.Annotated.Coincident Nat0.Zero
        (Map.Sorted.Annotated.scale Nat0.mul f m) (Map.Sorted.Annotated.scale Nat0.mul g m)
  := Map.Sorted.Annotated.Law.scaling.extensionality.

Example types_collection_all_delivers_map_sorted_annotated_pushing_forward_extensionality
  : forall (h1 : Nat0 -> Nat0) (h2 : Nat0 -> Nat0) (m : Map.Sorted Nat0.compare Nat0),
      (forall (k : Nat0), h1 k = h2 k \/ Map.Sorted.Annotated.annotation Nat0.Zero k m = Nat0.Zero) ->
      Map.Sorted.Annotated.Coincident Nat0.Zero
        (Map.Sorted.Annotated.push.forward Nat0.add Nat0.Zero Nat0.compare h1 m)
        (Map.Sorted.Annotated.push.forward Nat0.add Nat0.Zero Nat0.compare h2 m)
  := Map.Sorted.Annotated.Law.pushing.forward.extensionality.

Example types_collection_all_delivers_map_sorted_annotated_pushing_forward_monotonicity
  : forall (R : Nat0 -> Nat0 -> Prop) (h : Nat0 -> Nat0) (m1 : Map.Sorted Nat0.compare Nat0)
      (m2 : Map.Sorted Nat0.compare Nat0) (u : Nat0),
      R Nat0.Zero Nat0.Zero ->
      (forall (a : Nat0) (b : Nat0) (c : Nat0) (d : Nat0),
        R a c -> R b d -> R (Nat0.add a b) (Nat0.add c d)) ->
      (forall (k : Nat0),
        R (Map.Sorted.Annotated.annotation Nat0.Zero k m1)
          (Map.Sorted.Annotated.annotation Nat0.Zero k m2)) ->
      R
        (Map.Sorted.Annotated.annotation Nat0.Zero u
          (Map.Sorted.Annotated.push.forward Nat0.add Nat0.Zero Nat0.compare h m1))
        (Map.Sorted.Annotated.annotation Nat0.Zero u
          (Map.Sorted.Annotated.push.forward Nat0.add Nat0.Zero Nat0.compare h m2))
  := Map.Sorted.Annotated.Law.pushing.forward.monotonicity.

Example types_collection_all_delivers_map_sorted_annotated_pushing_forward_inversion
  : forall (h : Nat0 -> Nat0) (g : Nat0 -> Nat0) (m : Map.Sorted Nat0.compare Nat0) (u : Nat0),
      (forall (k : Nat0), g (h k) = k \/ Map.Sorted.Annotated.annotation Nat0.Zero k m = Nat0.Zero) ->
      Map.Sorted.Annotated.annotation Nat0.Zero u
        (Map.Sorted.Annotated.push.forward Nat0.add Nat0.Zero Nat0.compare h m)
      = Support.iverson Nat0.Zero (Map.Sorted.Annotated.annotation Nat0.Zero (g u) m)
          (Ordered.equal_to Nat0.compare (h (g u)) u)
  := Map.Sorted.Annotated.Law.pushing.forward.inversion.

Example types_collection_all_delivers_map_sorted_annotated_convolution_specification
  : forall (h : Nat0 -> Nat0 -> Nat0) (m1 : Map.Sorted Nat0.compare Nat0)
      (m2 : Map.Sorted Nat0.compare Nat0) (u : Nat0),
      Map.Sorted.Annotated.annotation Nat0.Zero u
        (Map.Sorted.Annotated.convolve Nat0.add Nat0.Zero Nat0.mul Nat0.compare h m1 m2)
      = Map.Sorted.Annotated.sum Nat0.add Nat0.Zero
          (Map.Sorted.Annotated.scale Nat0.mul
            (fun (k2 : Nat0) .
              Map.Sorted.Annotated.annotation Nat0.Zero u
                (Map.Sorted.Annotated.push.forward Nat0.add Nat0.Zero Nat0.compare
                  (fun (k1 : Nat0) . h k1 k2) m1))
            m2)
  := Map.Sorted.Annotated.Law.convolution.specification.

Example types_collection_all_delivers_interval
  : Interval Nat0.compare
  := Interval.introduction Nat0.compare
      (Interval.Endpoint.Closed 2%n0) (Interval.Endpoint.Open (Finite 5%n0)).

Example types_collection_all_delivers_interval_endpoint_induction
  : forall (A : Type) (P : Interval.Endpoint A -> Prop),
      (forall (a : A), P (Interval.Endpoint.Closed a)) ->
      (forall (e : Extended A), P (Interval.Endpoint.Open e)) ->
      (forall (b : Interval.Endpoint A), P b)
  := Interval.Endpoint.induction.

Example types_collection_all_delivers_interval_induction
  : forall (A : Type) (compare : A -> A -> Comparison) (P : Interval compare -> Prop),
      (forall (inferior : Interval.Endpoint A) (superior : Interval.Endpoint A),
        P (Interval.introduction compare inferior superior)) ->
      (forall (i : Interval compare), P i)
  := Interval.induction.

Example types_collection_all_computes_interval_endpoint_test_inferior
  : Interval.Endpoint.test.inferior Nat0.compare (Interval.Endpoint.Closed 2%n0) 2%n0 = true
    /\ Interval.Endpoint.test.inferior Nat0.compare (Interval.Endpoint.Open (Finite 2%n0)) 2%n0
        = false
    /\ Interval.Endpoint.test.inferior Nat0.compare (Interval.Endpoint.Open -inf) 0%n0 = true
  := conjoin (Identity.reflexivity _), (conjoin (Identity.reflexivity _), (Identity.reflexivity _)).

Example types_collection_all_computes_interval_endpoint_test_superior
  : Interval.Endpoint.test.superior Nat0.compare (Interval.Endpoint.Closed 5%n0) 5%n0 = true
    /\ Interval.Endpoint.test.superior Nat0.compare (Interval.Endpoint.Open (Finite 5%n0)) 5%n0
        = false
    /\ Interval.Endpoint.test.superior Nat0.compare (Interval.Endpoint.Open +inf) 9%n0 = true
  := conjoin (Identity.reflexivity _), (conjoin (Identity.reflexivity _), (Identity.reflexivity _)).

Example types_collection_all_computes_interval_inferior
  : Interval.inferior
      (Interval.introduction Nat0.compare
        (Interval.Endpoint.Closed 2%n0) (Interval.Endpoint.Open (Finite 5%n0)))
    = Interval.Endpoint.Closed 2%n0
  := Identity.reflexivity _.

Example types_collection_all_computes_interval_superior
  : Interval.superior
      (Interval.introduction Nat0.compare
        (Interval.Endpoint.Closed 2%n0) (Interval.Endpoint.Open (Finite 5%n0)))
    = Interval.Endpoint.Open (Finite 5%n0)
  := Identity.reflexivity _.

Example types_collection_all_computes_interval_test_member
  : Interval.test.member 2%n0
      (Interval.introduction Nat0.compare
        (Interval.Endpoint.Closed 2%n0) (Interval.Endpoint.Open (Finite 5%n0)))
    = true
    /\ Interval.test.member 5%n0
        (Interval.introduction Nat0.compare
          (Interval.Endpoint.Closed 2%n0) (Interval.Endpoint.Open (Finite 5%n0)))
        = false
    /\ Interval.test.member 1%n0
        (Interval.introduction Nat0.compare
          (Interval.Endpoint.Closed 2%n0) (Interval.Endpoint.Open +inf))
        = false
  := conjoin (Identity.reflexivity _), (conjoin (Identity.reflexivity _), (Identity.reflexivity _)).

Example types_collection_all_delivers_interval_container
  : forall (A : Type) (compare : A -> A -> Comparison) (x : A) (i : Interval compare),
      Container.Contains x i = Interval.Contains x i
  := fun (A : Type) (compare : A -> A -> Comparison) (x : A) (i : Interval compare) .
      Identity.reflexivity (Interval.Contains x i).

Example types_collection_all_delivers_interval_membership_notation
  : (Interval.introduction Nat0.compare
      (Interval.Endpoint.Closed 2%n0) (Interval.Endpoint.Open (Finite 5%n0))
      contains_member 3%n0)%container.
Proof.
  simpl Container.Contains, Interval_container, Interval.Contains in |- *.
  simpl in |- *.
  divide et impera.
  - simpl (~ _) in |- *.
    intro e.
    ex &e quodlibet.
  - quod idem est.
Qed.

Example types_collection_all_delivers_interval_endpoint_inferiority_reflection
  : forall (A : Type) (compare : A -> A -> Comparison) (b : Interval.Endpoint A) (x : A),
      Assert (Interval.Endpoint.test.inferior compare b x)
      <-> Interval.Endpoint.Inferior compare b x
  := @Interval.Endpoint.Law.inferiority.reflection.

Example types_collection_all_delivers_interval_endpoint_inferiority_closed_specification
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop) (C : Ordered compare lt)
      (a : A) (x : A),
      Interval.Endpoint.Inferior compare (Interval.Endpoint.Closed a) x <-> Closure.Reflexive lt a x
  := @Interval.Endpoint.Law.inferiority.closed.specification.

Example types_collection_all_delivers_interval_endpoint_inferiority_open_specification
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop) (C : Ordered compare lt)
      (a : A) (x : A),
      Interval.Endpoint.Inferior compare (Interval.Endpoint.Open (Finite a)) x <-> lt a x
  := @Interval.Endpoint.Law.inferiority.open.specification.

Example types_collection_all_delivers_interval_endpoint_inferiority_negative_universality
  : forall (A : Type) (compare : A -> A -> Comparison) (x : A),
      Interval.Endpoint.Inferior compare (Interval.Endpoint.Open -inf) x
  := @Interval.Endpoint.Law.inferiority.negative.universality.

Example types_collection_all_delivers_interval_endpoint_inferiority_positive_exclusion
  : forall (A : Type) (compare : A -> A -> Comparison) (x : A),
      ~ Interval.Endpoint.Inferior compare (Interval.Endpoint.Open +inf) x
  := @Interval.Endpoint.Law.inferiority.positive.exclusion.

Example types_collection_all_delivers_interval_endpoint_superiority_reflection
  : forall (A : Type) (compare : A -> A -> Comparison) (b : Interval.Endpoint A) (x : A),
      Assert (Interval.Endpoint.test.superior compare b x)
      <-> Interval.Endpoint.Superior compare b x
  := @Interval.Endpoint.Law.superiority.reflection.

Example types_collection_all_delivers_interval_endpoint_superiority_closed_specification
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop) (C : Ordered compare lt)
      (c : A) (x : A),
      Interval.Endpoint.Superior compare (Interval.Endpoint.Closed c) x <-> Closure.Reflexive lt x c
  := @Interval.Endpoint.Law.superiority.closed.specification.

Example types_collection_all_delivers_interval_endpoint_superiority_open_specification
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop) (C : Ordered compare lt)
      (c : A) (x : A),
      Interval.Endpoint.Superior compare (Interval.Endpoint.Open (Finite c)) x <-> lt x c
  := @Interval.Endpoint.Law.superiority.open.specification.

Example types_collection_all_delivers_interval_endpoint_superiority_positive_universality
  : forall (A : Type) (compare : A -> A -> Comparison) (x : A),
      Interval.Endpoint.Superior compare (Interval.Endpoint.Open +inf) x
  := @Interval.Endpoint.Law.superiority.positive.universality.

Example types_collection_all_delivers_interval_endpoint_superiority_negative_exclusion
  : forall (A : Type) (compare : A -> A -> Comparison) (x : A),
      ~ Interval.Endpoint.Superior compare (Interval.Endpoint.Open -inf) x
  := @Interval.Endpoint.Law.superiority.negative.exclusion.

Example types_collection_all_delivers_interval_membership_reflection
  : forall (A : Type) (compare : A -> A -> Comparison) (x : A) (i : Interval compare),
      Assert (Interval.test.member x i) <-> Interval.Contains x i
  := @Interval.Law.membership.reflection.

Example types_collection_all_computes_interval_start_finish
  : Interval.start
      (Interval.introduction Nat0.compare
        (Interval.Endpoint.Closed 2%n0) (Interval.Endpoint.Open +inf))
    = Finite 2%n0
    /\ Interval.finish
        (Interval.introduction Nat0.compare
          (Interval.Endpoint.Closed 2%n0) (Interval.Endpoint.Open +inf))
        = +inf
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_collection_all_delivers_interval_bounded
  : Interval.Bounded
      (Interval.introduction Nat0.compare
        (Interval.Endpoint.Closed 2%n0) (Interval.Endpoint.Open (Finite 5%n0)))
  := Exists.introduction 2%n0
      (Exists.introduction 5%n0 (conjoin (Identity.reflexivity _), (Identity.reflexivity _))).

Example types_collection_all_delivers_interval_allen_induction
  : forall (P : Interval.Allen -> Prop),
      P Interval.Allen.before -> P Interval.Allen.meets -> P Interval.Allen.overlaps
      -> P Interval.Allen.starts -> P Interval.Allen.during -> P Interval.Allen.finishes
      -> P Interval.Allen.equals -> P Interval.Allen.finished_by -> P Interval.Allen.contains
      -> P Interval.Allen.started_by -> P Interval.Allen.overlapped_by -> P Interval.Allen.met_by
      -> P Interval.Allen.after
      -> forall (r : Interval.Allen), P r
  := Interval.Allen.induction.

Example types_collection_all_computes_interval_allen_converse
  : Interval.Allen.converse Interval.Allen.meets = Interval.Allen.met_by
    /\ Interval.Allen.converse Interval.Allen.equals = Interval.Allen.equals
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_collection_all_computes_interval_allen_relate_meets
  : Interval.Allen.relate
      (Interval.introduction Nat0.compare
        (Interval.Endpoint.Closed 0%n0) (Interval.Endpoint.Closed 1%n0))
      (Interval.introduction Nat0.compare
        (Interval.Endpoint.Closed 1%n0) (Interval.Endpoint.Closed 2%n0))
    = Interval.Allen.meets
    /\ Interval.Allen.relate
        (Interval.introduction Nat0.compare
          (Interval.Endpoint.Closed 0%n0) (Interval.Endpoint.Open (Finite 1%n0)))
        (Interval.introduction Nat0.compare
          (Interval.Endpoint.Closed 1%n0) (Interval.Endpoint.Closed 2%n0))
        = Interval.Allen.meets
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_collection_all_computes_interval_allen_relate_equals
  : Interval.Allen.relate
      (Interval.introduction Nat0.compare
        (Interval.Endpoint.Closed 0%n0) (Interval.Endpoint.Closed 1%n0))
      (Interval.introduction Nat0.compare
        (Interval.Endpoint.Closed 0%n0) (Interval.Endpoint.Open (Finite 1%n0)))
    = Interval.Allen.equals
  := Identity.reflexivity _.

Example types_collection_all_computes_interval_allen_relate_infinite_end
  : Interval.Allen.relate
      (Interval.introduction Nat0.compare
        (Interval.Endpoint.Closed 2%n0) (Interval.Endpoint.Open +inf))
      (Interval.introduction Nat0.compare
        (Interval.Endpoint.Closed 5%n0) (Interval.Endpoint.Closed 9%n0))
    = Interval.Allen.contains
    /\ Interval.Allen.relate
        (Interval.introduction Nat0.compare
          (Interval.Endpoint.Closed 5%n0) (Interval.Endpoint.Closed 9%n0))
        (Interval.introduction Nat0.compare
          (Interval.Endpoint.Open -inf) (Interval.Endpoint.Open +inf))
        = Interval.Allen.during
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_collection_all_delivers_interval_allen_relation_specification
  : forall (r : Interval.Allen) (i : Interval Nat0.compare) (j : Interval Nat0.compare),
      Interval.Allen.Proper i -> Interval.Allen.Proper j
      -> (Interval.Allen.Holds r i j <-> Interval.Allen.relate i j = r)
  := Interval.Allen.Law.relation.specification Nat0.Nat0_ordered.

Example types_collection_all_delivers_interval_allen_relation_converse
  : forall (i : Interval Nat0.compare) (j : Interval Nat0.compare),
      Interval.Allen.Proper i -> Interval.Allen.Proper j
      -> Interval.Allen.relate j i = Interval.Allen.converse (Interval.Allen.relate i j)
  := Interval.Allen.Law.relation.converse Nat0.Nat0_ordered.

Example types_collection_all_computes_interval_allen_compare
  : Interval.Allen.compare Interval.Allen.before Interval.Allen.after = Comparison.Less
    /\ Interval.Allen.compare Interval.Allen.equals Interval.Allen.equals = Comparison.Equal
    /\ Interval.Allen.compare Interval.Allen.met_by Interval.Allen.meets = Comparison.Greater
  := conjoin (Identity.reflexivity _),
      (conjoin (Identity.reflexivity _), (Identity.reflexivity _)).

Example types_collection_all_delivers_interval_allen_ordered
  : Ordered Interval.Allen.compare Interval.Allen.LessThan
  := _.

Example types_collection_all_delivers_interval_allen_order_strict_transitivity
  : forall (r : Interval.Allen) (s : Interval.Allen) (t : Interval.Allen),
      Interval.Allen.LessThan r s -> Interval.Allen.LessThan s t -> Interval.Allen.LessThan r t
  := @Interval.Allen.Law.order.strict.transitivity.

Example types_collection_all_delivers_interval_allen_comparison_specification
  : forall (r : Interval.Allen) (s : Interval.Allen),
      (Interval.Allen.compare r s = Comparison.Less <-> Interval.Allen.LessThan r s)
      /\ (Interval.Allen.compare r s = Comparison.Equal <-> r = s)
  := Interval.Allen.Law.comparison.specification.

Example types_collection_all_delivers_interval_allen_comparison_antisymmetry
  : forall (r : Interval.Allen) (s : Interval.Allen),
      Interval.Allen.compare r s = Comparison.transpose (Interval.Allen.compare s r)
  := Interval.Allen.Law.comparison.antisymmetry.

Example types_collection_all_computes_interval_allen_compose
  : Interval.Allen.compose Interval.Allen.meets Interval.Allen.meets
    = ({ Interval.Allen.before })%menge
    /\ Menge.Sorted.convert.into.list
        (Interval.Allen.compose Interval.Allen.overlaps Interval.Allen.overlaps)
        = (Interval.Allen.before :: Interval.Allen.meets :: Interval.Allen.overlaps :: [])%list
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_collection_all_computes_interval_allen_compose_membership
  : (Interval.Allen.compose Interval.Allen.during Interval.Allen.contains
      contains_member Interval.Allen.equals)%container
    /\ Menge.Sorted.test.member Interval.Allen.after
        (Interval.Allen.compose Interval.Allen.before Interval.Allen.before)
        = false
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_collection_all_delivers_interval_allen_composition_soundness
  : forall (i : Interval Nat0.compare) (j : Interval Nat0.compare) (k : Interval Nat0.compare),
      Interval.Allen.Proper i -> Interval.Allen.Proper j -> Interval.Allen.Proper k
      -> (Interval.Allen.compose (Interval.Allen.relate i j) (Interval.Allen.relate j k)
          contains_member Interval.Allen.relate i k)%container
  := Interval.Allen.Law.composition.soundness Nat0.Nat0_ordered.

Example types_collection_all_delivers_interval_allen_composition_completeness
  : forall (q0 : Extended Nat0) (q1 : Extended Nat0) (q2 : Extended Nat0) (q3 : Extended Nat0)
      (q4 : Extended Nat0) (q5 : Extended Nat0),
      Extended.LessThan Nat0.compare q0 q1 -> Extended.LessThan Nat0.compare q1 q2
      -> Extended.LessThan Nat0.compare q2 q3 -> Extended.LessThan Nat0.compare q3 q4
      -> Extended.LessThan Nat0.compare q4 q5
      -> forall (r : Interval.Allen) (s : Interval.Allen) (t : Interval.Allen),
        (Interval.Allen.compose r s contains_member t)%container
        -> forsome (i : Interval Nat0.compare) (j : Interval Nat0.compare)
            (k : Interval Nat0.compare),
          Interval.Allen.Proper i /\ Interval.Allen.Proper j /\ Interval.Allen.Proper k
          /\ Interval.Allen.relate i j = r /\ Interval.Allen.relate j k = s
          /\ Interval.Allen.relate i k = t
  := Interval.Allen.Law.composition.completeness Nat0.Nat0_ordered.

Example types_collection_all_delivers_interval_allen_composition_completeness_bounded
  : forall (a0 : Nat0) (a1 : Nat0) (a2 : Nat0) (a3 : Nat0) (a4 : Nat0) (a5 : Nat0),
      (a0 < a1)%n0 -> (a1 < a2)%n0 -> (a2 < a3)%n0 -> (a3 < a4)%n0 -> (a4 < a5)%n0
      -> forall (r : Interval.Allen) (s : Interval.Allen) (t : Interval.Allen),
        (Interval.Allen.compose r s contains_member t)%container
        -> forsome (i : Interval Nat0.compare) (j : Interval Nat0.compare)
            (k : Interval Nat0.compare),
          (Interval.Allen.Proper i /\ Interval.Bounded i)
          /\ (Interval.Allen.Proper j /\ Interval.Bounded j)
          /\ (Interval.Allen.Proper k /\ Interval.Bounded k)
          /\ Interval.Allen.relate i j = r /\ Interval.Allen.relate j k = s
          /\ Interval.Allen.relate i k = t
  := Interval.Allen.Law.composition.completeness.bounded Nat0.Nat0_ordered.

Example types_collection_all_delivers_interval_allen_composition_completeness_unbounded
  : forall (a0 : Nat0) (a1 : Nat0) (a2 : Nat0) (a3 : Nat0),
      (a0 < a1)%n0 -> (a1 < a2)%n0 -> (a2 < a3)%n0
      -> forall (r : Interval.Allen) (s : Interval.Allen) (t : Interval.Allen),
        (Interval.Allen.compose r s contains_member t)%container
        -> forsome (i : Interval Nat0.compare) (j : Interval Nat0.compare)
            (k : Interval Nat0.compare),
          Interval.Allen.Proper i /\ Interval.Allen.Proper j /\ Interval.Allen.Proper k
          /\ Interval.Allen.relate i j = r /\ Interval.Allen.relate j k = s
          /\ Interval.Allen.relate i k = t
  := Interval.Allen.Law.composition.completeness.unbounded Nat0.Nat0_ordered.

Example types_collection_all_range
  : Range Nat0.Fast.increment
      (fun (a : Nat0.Fast) (b : Nat0.Fast) . Nat0.Fast.sub.saturating b a) Nat0.Fast.compare
  := Range.introduction Nat0.Fast.increment
      (fun (a : Nat0.Fast) (b : Nat0.Fast) . Nat0.Fast.sub.saturating b a) Nat0.Fast.compare
      2%nat0_fast_decimal 8%nat0_fast_decimal 3%nat_fast_decimal.

Example types_collection_all_range_inclusive
  : Range.Inclusive Nat0.Fast.increment
      (fun (a : Nat0.Fast) (b : Nat0.Fast) . Nat0.Fast.sub.saturating b a) Nat0.Fast.compare
  := Range.Inclusive.introduction Nat0.Fast.increment
      (fun (a : Nat0.Fast) (b : Nat0.Fast) . Nat0.Fast.sub.saturating b a) Nat0.Fast.compare
      2%nat0_fast_decimal 8%nat0_fast_decimal 3%nat_fast_decimal.

Example types_collection_all_delivers_range_induction
  : forall (A : Type) (step : A -> A) (steps : A -> A -> Nat0.Fast)
      (compare : A -> A -> Comparison) (P : Range step steps compare -> Prop),
      (forall (inferior : A) (superior : A) (stride : Nat.Fast),
        P (Range.introduction step steps compare inferior superior stride)) ->
      (forall (r : Range step steps compare), P r)
  := Range.induction.

Example types_collection_all_computes_range_fields
  : Range.inferior types_collection_all_range = 2%nat0_fast_decimal
    /\ Range.superior types_collection_all_range = 8%nat0_fast_decimal
    /\ Range.stride types_collection_all_range = 3%nat_fast_decimal
  := conjoin (Identity.reflexivity _), (conjoin (Identity.reflexivity _), (Identity.reflexivity _)).

Example types_collection_all_computes_range_advance
  : Range.advance Nat0.Fast.increment 3%nat0_fast_decimal 2%nat0_fast_decimal
    = 5%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_collection_all_computes_range_convert_into_list
  : Range.convert.into.list types_collection_all_range
    = (2%nat0_fast_decimal :: 5%nat0_fast_decimal :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_range_test_member
  : Range.test.member 5%nat0_fast_decimal types_collection_all_range = true
    /\ Range.test.member 8%nat0_fast_decimal types_collection_all_range = false
    /\ Range.test.member 3%nat0_fast_decimal types_collection_all_range = false
  := conjoin (Identity.reflexivity _), (conjoin (Identity.reflexivity _), (Identity.reflexivity _)).

Example types_collection_all_delivers_range_wf
  : forall (A : Type) (step : A -> A),
      WF (fun (s' : A * Nat0.Fast * Nat.Fast) (s : A * Nat0.Fast * Nat.Fast) .
            forsome (a : A), Range.next step s = Some (a, s')%prod)
  := @Range.wf.

Example types_collection_all_delivers_range_iterator
  : forall (A : Type), (A -> A) -> Iterator (A * Nat0.Fast * Nat.Fast) A
  := @Range.iterator.

Example types_collection_all_delivers_range_conversion_iterator_membership
  : forall (A : Type) (step : A -> A) (x : A) (k : Nat0.Fast) (c : A) (d : Nat.Fast),
      List.Contains x (List.convert.from.iterator (I := Range.iterator step) ((c, k), d)%prod)
      <-> forsome (j : Nat0.Fast),
            (j * Nat0.Fast.Positive d < k)%nat0_fast
            /\ x = Range.advance step (j * Nat0.Fast.Positive d)%nat0_fast c
  := @Range.Law.conversion.iterator.membership.

Example types_collection_all_delivers_range_conversion_list_membership
  : forall (A : Type) (step : A -> A) (steps : A -> A -> Nat0.Fast)
      (compare : A -> A -> Comparison) (x : A) (r : Range step steps compare),
      List.Contains x (Range.convert.into.list r) <-> Range.Contains x r
  := @Range.Law.conversion.list.membership.

Example types_collection_all_delivers_range_membership_reflection
  : forall (A : Type) (step : A -> A) (steps : A -> A -> Nat0.Fast)
      (compare : A -> A -> Comparison) (x : A) (r : Range step steps compare),
      (forall (y : A) (z : A), compare y z = Comparison.Equal <-> y = z) ->
      Assert (Range.test.member x r) <-> Range.Contains x r
  := @Range.Law.membership.reflection.

Example types_collection_all_delivers_range_container
  : forall (A : Type) (step : A -> A) (steps : A -> A -> Nat0.Fast)
      (compare : A -> A -> Comparison) (x : A) (r : Range step steps compare),
      Container.Contains x r = Range.Contains x r
  := fun (A : Type) (step : A -> A) (steps : A -> A -> Nat0.Fast)
      (compare : A -> A -> Comparison) (x : A) (r : Range step steps compare) .
      Identity.reflexivity (Range.Contains x r).

Example types_collection_all_computes_range_iterable
  : List.convert.from.iterator (Iterable.seed types_collection_all_range)
    = (2%nat0_fast_decimal :: 5%nat0_fast_decimal :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_range_iteration_specification
  : forall (A : Type) (step : A -> A) (steps : A -> A -> Nat0.Fast)
      (compare : A -> A -> Comparison) (r : Range step steps compare),
      List.convert.from.iterator (Iterable.seed r) = Range.convert.into.list r
  := @Range.Law.iteration.specification.

Example types_collection_all_delivers_range_inclusive_induction
  : forall (A : Type) (step : A -> A) (steps : A -> A -> Nat0.Fast)
      (compare : A -> A -> Comparison) (P : Range.Inclusive step steps compare -> Prop),
      (forall (inferior : A) (superior : A) (stride : Nat.Fast),
        P (Range.Inclusive.introduction step steps compare inferior superior stride)) ->
      (forall (r : Range.Inclusive step steps compare), P r)
  := Range.Inclusive.induction.

Example types_collection_all_computes_range_inclusive_fields
  : Range.Inclusive.inferior types_collection_all_range_inclusive = 2%nat0_fast_decimal
    /\ Range.Inclusive.superior types_collection_all_range_inclusive = 8%nat0_fast_decimal
    /\ Range.Inclusive.stride types_collection_all_range_inclusive = 3%nat_fast_decimal
  := conjoin (Identity.reflexivity _), (conjoin (Identity.reflexivity _), (Identity.reflexivity _)).

Example types_collection_all_computes_range_inclusive_convert_into_list
  : Range.Inclusive.convert.into.list types_collection_all_range_inclusive
    = (2%nat0_fast_decimal :: 5%nat0_fast_decimal :: 8%nat0_fast_decimal :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_range_inclusive_test_member
  : Range.Inclusive.test.member 8%nat0_fast_decimal types_collection_all_range_inclusive = true
    /\ Range.Inclusive.test.member 9%nat0_fast_decimal types_collection_all_range_inclusive
        = false
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_collection_all_delivers_range_inclusive_conversion_list_membership
  : forall (A : Type) (step : A -> A) (steps : A -> A -> Nat0.Fast)
      (compare : A -> A -> Comparison) (x : A) (r : Range.Inclusive step steps compare),
      List.Contains x (Range.Inclusive.convert.into.list r) <-> Range.Inclusive.Contains x r
  := @Range.Inclusive.Law.conversion.list.membership.

Example types_collection_all_delivers_range_inclusive_membership_reflection
  : forall (A : Type) (step : A -> A) (steps : A -> A -> Nat0.Fast)
      (compare : A -> A -> Comparison) (x : A) (r : Range.Inclusive step steps compare),
      (forall (y : A) (z : A), compare y z = Comparison.Equal <-> y = z) ->
      Assert (Range.Inclusive.test.member x r) <-> Range.Inclusive.Contains x r
  := @Range.Inclusive.Law.membership.reflection.

Example types_collection_all_delivers_range_inclusive_container
  : forall (A : Type) (step : A -> A) (steps : A -> A -> Nat0.Fast)
      (compare : A -> A -> Comparison) (x : A) (r : Range.Inclusive step steps compare),
      Container.Contains x r = Range.Inclusive.Contains x r
  := fun (A : Type) (step : A -> A) (steps : A -> A -> Nat0.Fast)
      (compare : A -> A -> Comparison) (x : A) (r : Range.Inclusive step steps compare) .
      Identity.reflexivity (Range.Inclusive.Contains x r).

Example types_collection_all_computes_range_inclusive_iterable
  : List.convert.from.iterator (Iterable.seed types_collection_all_range_inclusive)
    = (2%nat0_fast_decimal :: 5%nat0_fast_decimal :: 8%nat0_fast_decimal :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_range_inclusive_iteration_specification
  : forall (A : Type) (step : A -> A) (steps : A -> A -> Nat0.Fast)
      (compare : A -> A -> Comparison) (r : Range.Inclusive step steps compare),
      List.convert.from.iterator (Iterable.seed r) = Range.Inclusive.convert.into.list r
  := @Range.Inclusive.Law.iteration.specification.

Example types_collection_all_computes_list_test_member
  : List.test.member 3%n0 (1%n0 :: 3%n0 :: 5%n0 :: [])%list = true
    /\ List.test.member 4%n0 (1%n0 :: 3%n0 :: 5%n0 :: [])%list = false
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_collection_all_delivers_list_membership_reflection
  : forall (a : Nat0) (l : List Nat0), Assert (List.test.member a l) <-> Container.Contains a l
  := List.Law.membership.reflection.

Example types_collection_all_computes_list_plus_test_member
  : List.Plus.test.member 3%n0 (List.Plus.Cons 1%n0 (List.Plus.One 3%n0)) = true
    /\ List.Plus.test.member 2%n0 (List.Plus.Cons 1%n0 (List.Plus.One 3%n0)) = false
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_collection_all_delivers_list_plus_membership_reflection
  : forall (a : Nat0) (x : List.Plus Nat0),
      Assert (List.Plus.test.member a x) <-> Container.Contains a x
  := List.Plus.Law.membership.reflection.

Example types_collection_all_computes_list_fixed_test_member
  : List.Fixed.test.member Nat0.Zero types_collection_all_delivers_list_fixed = true
    /\ List.Fixed.test.member 1%n0 types_collection_all_delivers_list_fixed = false
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_collection_all_delivers_list_fixed_membership_reflection
  : forall (n : Nat0) (a : Nat0) (x : List.Fixed n Nat0),
      Assert (List.Fixed.test.member a x) <-> List.Fixed.Contains a x
  := fun (n : Nat0) (a : Nat0) (x : List.Fixed n Nat0) . List.Fixed.Law.membership.reflection a x.

Example types_collection_all_computes_tree_binary_test_member
  : Tree.Binary.test.member 8%n0
      (Tree.Binary.Node
        (Tree.Binary.Node Tree.Binary.Leaf 2%n0 Tree.Binary.Leaf)
        5%n0
        (Tree.Binary.Node Tree.Binary.Leaf 8%n0 Tree.Binary.Leaf))
    = true
    /\ Tree.Binary.test.member 3%n0
        (Tree.Binary.Node
          (Tree.Binary.Node Tree.Binary.Leaf 2%n0 Tree.Binary.Leaf)
          5%n0
          (Tree.Binary.Node Tree.Binary.Leaf 8%n0 Tree.Binary.Leaf))
        = false
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_collection_all_delivers_tree_binary_membership_reflection
  : forall (a : Nat0) (t : Tree.Binary Nat0),
      Assert (Tree.Binary.test.member a t) <-> Tree.Binary.Contains a t
  := Tree.Binary.Law.membership.reflection.

Example types_collection_all_computes_tree_heap_test_member
  : Tree.Heap.test.member 2%n0
      (Tree.Heap.Min.push Nat0.less_than_or_equal_to 2%n0
        (Tree.Heap.Min.push Nat0.less_than_or_equal_to 1%n0
          (Tree.Heap.Min.push Nat0.less_than_or_equal_to 3%n0 Tree.Heap.Leaf)))
    = true
    /\ Tree.Heap.test.member 4%n0
        (Tree.Heap.Min.push Nat0.less_than_or_equal_to 2%n0
          (Tree.Heap.Min.push Nat0.less_than_or_equal_to 1%n0
            (Tree.Heap.Min.push Nat0.less_than_or_equal_to 3%n0 Tree.Heap.Leaf)))
        = false
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_collection_all_delivers_tree_heap_membership_reflection
  : forall (a : Nat0) (h : Tree.Heap Nat0),
      Assert (Tree.Heap.test.member a h) <-> Tree.Heap.Contains a h
  := Tree.Heap.Law.membership.reflection.

Example types_collection_all_graph_directed
  : Graph.Directed Nat0.compare
  := Graph.Directed.convert.from.list Nat0.compare
      (Product.introduction 1%n0 2%n0 :: Product.introduction 2%n0 3%n0
        :: Product.introduction 1%n0 3%n0 :: [])%list.

Example types_collection_all_computes_graph_directed_vertices
  : Graph.Directed.vertices types_collection_all_graph_directed = (1%n0 :: 2%n0 :: 3%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_graph_directed_edges
  : Graph.Directed.edges types_collection_all_graph_directed
    = (Product.introduction 1%n0 2%n0 :: Product.introduction 1%n0 3%n0
        :: Product.introduction 2%n0 3%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_graph_directed_count
  : Graph.Directed.count.vertices types_collection_all_graph_directed = 3%nat0_fast_decimal
    /\ Graph.Directed.count.edges types_collection_all_graph_directed = 3%nat0_fast_decimal
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_collection_all_computes_graph_directed_test_edge
  : Graph.Directed.test.edge 1%n0 2%n0 types_collection_all_graph_directed = true
    /\ Graph.Directed.test.edge 2%n0 1%n0 types_collection_all_graph_directed = false
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_collection_all_computes_graph_directed_remove_vertex
  : Graph.Directed.edges (Graph.Directed.remove.vertex 2%n0 types_collection_all_graph_directed)
    = (Product.introduction 1%n0 3%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_graph_directed_remove_edge
  : Graph.Directed.edges (Graph.Directed.remove.edge 1%n0 3%n0 types_collection_all_graph_directed)
    = (Product.introduction 1%n0 2%n0 :: Product.introduction 2%n0 3%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_graph_directed_test_equivalent
  : Graph.Directed.test.equivalent types_collection_all_graph_directed
      (Graph.Directed.convert.from.list Nat0.compare
        (Product.introduction 1%n0 3%n0 :: Product.introduction 2%n0 3%n0
          :: Product.introduction 1%n0 2%n0 :: [])%list)
    = true
  := Identity.reflexivity _.

Example types_collection_all_computes_graph_directed_sized
  : Sized.test.empty (Graph.Directed.empty Nat0.compare) = true
    /\ Sized.cardinality types_collection_all_graph_directed = 3%nat0_fast_decimal
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_collection_all_delivers_graph_directed_container
  : forall (v : Nat0) (g : Graph.Directed Nat0.compare),
      Container.Contains v g = Graph.Directed.Contains v g
  := fun (v : Nat0) (g : Graph.Directed Nat0.compare) .
      Identity.reflexivity (Graph.Directed.Contains v g).

Example types_collection_all_delivers_graph_directed_equivalence
  : Equivalence (@Graph.Directed.Equivalent Nat0 Nat0.compare)
  := _.

Example types_collection_all_delivers_graph_directed_adjacency_reflection
  : forall (u : Nat0) (v : Nat0) (g : Graph.Directed Nat0.compare),
      Assert (Graph.Directed.test.edge u v g) <-> Graph.Directed.Edge u v g
  := Graph.Directed.Law.adjacency.reflection.

Example types_collection_all_delivers_graph_directed_insertion_edge_adjacency
  : forall (u : Nat0) (v : Nat0) (x : Nat0) (y : Nat0) (g : Graph.Directed Nat0.compare),
      Graph.Directed.test.edge x y (Graph.Directed.insert.edge u v g) = true
      <-> (x = u /\ y = v) \/ Graph.Directed.test.edge x y g = true
  := Graph.Directed.Law.insertion.edge.adjacency.

Example types_collection_all_delivers_graph_directed_removal_vertex_adjacency
  : forall (v : Nat0) (x : Nat0) (y : Nat0) (g : Graph.Directed Nat0.compare),
      Graph.Directed.test.edge x y (Graph.Directed.remove.vertex v g) = true
      <-> Graph.Directed.test.edge x y g = true /\ ~ (x = v) /\ ~ (y = v)
  := Graph.Directed.Law.removal.vertex.adjacency.

Example types_collection_all_delivers_graph_directed_edges_adjacency
  : forall (u : Nat0) (v : Nat0) (g : Graph.Directed Nat0.compare),
      Graph.Directed.test.edge u v g = true
      <-> Container.Contains (Product.introduction u v) (Graph.Directed.edges g)
  := Graph.Directed.Law.edges.adjacency.

Example types_collection_all_delivers_graph_directed_conversion_list_validity
  : forall (l : List (Product Nat0 Nat0)),
      Graph.Directed.Valid (Graph.Directed.convert.from.list Nat0.compare l)
  := Graph.Directed.Law.conversion.list.validity Nat0.compare.

Example types_collection_all_computes_graph_directed_reachable
  : Menge.Sorted.convert.into.list
      (Graph.Directed.reachable 1%n0 types_collection_all_graph_directed)
    = (1%n0 :: 2%n0 :: 3%n0 :: [])%list
    /\ Menge.Sorted.convert.into.list
        (Graph.Directed.reachable 3%n0 types_collection_all_graph_directed)
        = (3%n0 :: [])%list
    /\ Menge.Sorted.convert.into.list
        (Graph.Directed.reachable 9%n0 types_collection_all_graph_directed)
        = (9%n0 :: [])%list
  := conjoin (Identity.reflexivity _), (conjoin (Identity.reflexivity _), (Identity.reflexivity _)).

Example types_collection_all_computes_graph_directed_test_reachable
  : Graph.Directed.test.reachable 1%n0 3%n0 types_collection_all_graph_directed = true
    /\ Graph.Directed.test.reachable 3%n0 1%n0 types_collection_all_graph_directed = false
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_collection_all_delivers_graph_directed_reachability_reflection
  : forall (u : Nat0) (v : Nat0) (g : Graph.Directed Nat0.compare),
      Assert (Graph.Directed.test.reachable u v g) <-> Graph.Directed.Reachable u v g
  := Graph.Directed.Law.reachability.reflection.

Example types_collection_all_computes_graph_directed_sort_topological
  : Graph.Directed.sort.topological types_collection_all_graph_directed
    = Some (1%n0 :: 2%n0 :: 3%n0 :: [])%list
    /\ Graph.Directed.sort.topological
        (Graph.Directed.insert.edge 3%n0 1%n0 types_collection_all_graph_directed)
        = None
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_collection_all_computes_graph_directed_test_acyclic
  : Graph.Directed.test.acyclic types_collection_all_graph_directed = true
    /\ Graph.Directed.test.acyclic
        (Graph.Directed.insert.edge 3%n0 1%n0 types_collection_all_graph_directed)
        = false
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_collection_all_delivers_graph_directed_sorting_topological_soundness
  : forall (g : Graph.Directed Nat0.compare) (l : List Nat0),
      Graph.Directed.sort.topological g = Some l -> Graph.Directed.Topological l g
  := Graph.Directed.Law.sorting.topological.soundness.

Example types_collection_all_delivers_graph_directed_sorting_topological_failure
  : forall (g : Graph.Directed Nat0.compare),
      Graph.Directed.sort.topological g = None <-> ~ Graph.Directed.Acyclic g
  := Graph.Directed.Law.sorting.topological.failure.

Example types_collection_all_delivers_graph_directed_acyclicity_reflection
  : forall (g : Graph.Directed Nat0.compare),
      Assert (Graph.Directed.test.acyclic g) <-> Graph.Directed.Acyclic g
  := Graph.Directed.Law.acyclicity.reflection.

Example types_collection_all_computes_graph_directed_distances
  : Map.Sorted.convert.into.list (Graph.Directed.distances 1%n0 types_collection_all_graph_directed)
    = (Product.introduction 1%n0 0%nat0_fast_decimal
        :: Product.introduction 2%n0 1%nat0_fast_decimal
        :: Product.introduction 3%n0 1%nat0_fast_decimal :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_graph_directed_path_shortest
  : Graph.Directed.path.shortest 1%n0 3%n0 types_collection_all_graph_directed
    = Some (1%n0 :: 3%n0 :: [])%list
    /\ Graph.Directed.path.shortest 3%n0 1%n0 types_collection_all_graph_directed = None
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_collection_all_computes_graph_directed_path_longest
  : Graph.Directed.path.longest types_collection_all_graph_directed
    = Some (1%n0 :: 2%n0 :: 3%n0 :: [])%list
    /\ Graph.Directed.path.longest
        (Graph.Directed.insert.edge 3%n0 1%n0 types_collection_all_graph_directed)
        = None
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_collection_all_delivers_graph_directed_distances_soundness
  : forall (u : Nat0) (v : Nat0) (g : Graph.Directed Nat0.compare) (d : Nat0.Fast),
      Map.Sorted.find v (Graph.Directed.distances u g) = Some d ->
      forsome (l : List Nat0),
        Graph.Directed.Walk l g /\ List.head l = Some u /\ List.last l = Some v
        /\ List.length l = (++ d)%nat0_fast
  := Graph.Directed.Law.distances.soundness.

Example types_collection_all_delivers_graph_directed_distances_minimality
  : forall (u : Nat0) (v : Nat0) (g : Graph.Directed Nat0.compare) (d : Nat0.Fast)
      (l : List Nat0),
      Map.Sorted.find v (Graph.Directed.distances u g) = Some d ->
      Graph.Directed.Walk l g -> List.head l = Some u -> List.last l = Some v ->
      (d < List.length l)%nat0_fast
  := Graph.Directed.Law.distances.minimality.

Example types_collection_all_delivers_graph_directed_distances_failure
  : forall (u : Nat0) (v : Nat0) (g : Graph.Directed Nat0.compare),
      Map.Sorted.find v (Graph.Directed.distances u g) = None
      <-> ~ (forsome (l : List Nat0),
              Graph.Directed.Walk l g /\ List.head l = Some u /\ List.last l = Some v)
  := Graph.Directed.Law.distances.failure.

Example types_collection_all_delivers_graph_directed_paths_shortest_soundness
  : forall (u : Nat0) (v : Nat0) (g : Graph.Directed Nat0.compare) (l : List Nat0),
      Graph.Directed.path.shortest u v g = Some l ->
      Graph.Directed.Walk l g /\ List.head l = Some u /\ List.last l = Some v
  := Graph.Directed.Law.paths.shortest.soundness.

Example types_collection_all_delivers_graph_directed_paths_shortest_minimality
  : forall (u : Nat0) (v : Nat0) (g : Graph.Directed Nat0.compare) (l : List Nat0)
      (l' : List Nat0),
      Graph.Directed.path.shortest u v g = Some l ->
      Graph.Directed.Walk l' g -> List.head l' = Some u -> List.last l' = Some v ->
      (List.length l <= List.length l')%nat0_fast
  := Graph.Directed.Law.paths.shortest.minimality.

Example types_collection_all_delivers_graph_directed_paths_shortest_failure
  : forall (u : Nat0) (v : Nat0) (g : Graph.Directed Nat0.compare),
      Graph.Directed.path.shortest u v g = None
      <-> ~ (forsome (l : List Nat0),
              Graph.Directed.Walk l g /\ List.head l = Some u /\ List.last l = Some v)
  := Graph.Directed.Law.paths.shortest.failure.

Example types_collection_all_delivers_graph_directed_paths_longest_soundness
  : forall (g : Graph.Directed Nat0.compare) (l : List Nat0),
      Graph.Directed.path.longest g = Some l -> Graph.Directed.Walk l g
  := Graph.Directed.Law.paths.longest.soundness.

Example types_collection_all_delivers_graph_directed_paths_longest_maximality
  : forall (g : Graph.Directed Nat0.compare) (l : List Nat0) (l' : List Nat0),
      Graph.Directed.path.longest g = Some l -> Graph.Directed.Walk l' g ->
      (List.length l' <= List.length l)%nat0_fast
  := Graph.Directed.Law.paths.longest.maximality.

Example types_collection_all_delivers_graph_directed_paths_longest_failure
  : forall (g : Graph.Directed Nat0.compare),
      Graph.Directed.path.longest g = None <-> ~ Graph.Directed.Acyclic g
  := Graph.Directed.Law.paths.longest.failure.

Example types_collection_all_delivers_graph_directed_equivalence_reflection
  : forall (g1 : Graph.Directed Nat0.compare) (g2 : Graph.Directed Nat0.compare),
      Graph.Directed.test.equivalent g1 g2 = true <-> Graph.Directed.Equivalent g1 g2
  := Graph.Directed.Law.equivalence.reflection.
