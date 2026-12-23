(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* The countdown iterator below proves its own [wf], which no collection needs. *)
From Principia Require Import Algebra.Absorptive.
From Principia Require Import Algebra.Annihilative.
From Principia Require Import Algebra.Commutative.
From Principia Require Import Algebra.Monoid.
From Principia Require Import Algebra.Projection.
From Principia Require Import Algebra.Semi.Group.
From Principia Require Import Relation.Accessible.
From Principia Require Import Relation.Lattice.
From Principia Require Import Types.Base.Unit.
From Principia Require Import Types.Collection.All.
From Principia Require Import Types.Typeclass.Add.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.
From Principia Require Import Types.Typeclass.Hasher.Polynomial.
From Principia Require Import Types.Typeclass.Implies.
From Principia Require Import Types.Typeclass.Increment.
From Principia Require Import Types.Typeclass.Into.
From Principia Require Import Types.Typeclass.Not.
From Principia Require Import Types.Typeclass.Mul.
From Principia Require Import Types.Typeclass.Or.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Pow.
From Principia Require Import Types.Typeclass.Setoid.Decidable.

Example types_collection_all_delivers
  : forall (A : Type) (a : A), List A
  := fun (A : Type) (a : A) . (a :: [])%list.

Example types_collection_all_delivers_list_section
  : forall (A : Type) (a : A) (l : List A), (::)%list a l = (a :: l)%list
  := fun (A : Type) (a : A) (l : List A) . Identity.reflexivity _.

Example types_collection_all_delivers_list_concat_section
  : forall (A : Type) (l1 : List A) (l2 : List A), (++)%list l1 l2 = (l1 ++ l2)%list
  := fun (A : Type) (l1 : List A) (l2 : List A) . Identity.reflexivity _.

Example types_collection_all_delivers_list_plus_section
  : forall (A : Type) (a : A) (x : List+ A), (::)%list_plus a x = (a :: x)%list_plus
  := fun (A : Type) (a : A) (x : List+ A) . Identity.reflexivity _.

Example types_collection_all_delivers_operations
  : forall (A : Type) (l : List A), List A
  := fun (A : Type) (l : List A) . (l ++ List.Nil)%list.

Example types_collection_all_delivers_sized
  : forall (A : Type) (l : List A), Nat0.Fast
  := fun (A : Type) (l : List A) . Sized.cardinality l.

Example types_collection_all_delivers_membership
  : forall (A : Type) (a : A), Prop
  := fun (A : Type) (a : A) . List.Proposition.BelongsTo a (a :: [])%list.

Example types_collection_all_delivers_list_plus
  : forall (A : Type) (a : A), List+ A
  := fun (A : Type) . List.Plus.Cons \compose.strong List.Plus.Singleton.

Example types_collection_all_delivers_list_plus_head
  : forall (A : Type) (x : List+ A), A
  := fun (A : Type) (x : List+ A) . List.Plus.head x.

Example types_collection_all_delivers_list_plus_last
  : forall (A : Type) (x : List+ A), A
  := fun (A : Type) (x : List+ A) . List.Plus.last x.

Example types_collection_all_delivers_list_plus_length
  : forall (A : Type) (x : List+ A), Nat.Fast
  := fun (A : Type) (x : List+ A) . List.Plus.length x.

Example types_collection_all_delivers_list_plus_into_list
  : forall (A : Type) (x : List+ A), List A
  := fun (A : Type) (x : List+ A) . x \into \List[A].

Example types_collection_all_delivers_list_plus_notations
  : forall (A : Type) (a : A) (x : List+ A), List+ A
  := fun (A : Type) (a : A) (x : List+ A) .
      ((a :: x) ++ [a])%list_plus.

Example types_collection_all_delivers_list_plus_sized
  : forall (A : Type) (x : List+ A), Nat0.Fast
  := fun (A : Type) (x : List+ A) . Sized.cardinality x.

Example types_collection_all_delivers_list_plus_membership
  : forall (A : Type) (a : A), Prop
  := fun (A : Type) . List.Plus.Proposition.BelongsTo \compose.strong List.Plus.Singleton.

Example types_collection_all_delivers_list_plus_functor
  : forall (A : Type) (x : List+ A), List+ A
  := fun (A : Type) (x : List+ A) . Functor.map (\identity) x.

Example types_collection_all_delivers_list_plus_extrema
  : forall (A : Type) (ordering : A -> A -> Bool) (x : List+ A), A
  := fun (A : Type) (ordering : A -> A -> Bool) (x : List+ A) .
      List.Plus.get.maximum.under ordering [List.Plus.get.minimum.under ordering x]%list_plus.

Example types_collection_all_delivers_list_plus_conversion
  : forall (A : Type) (ordering : A -> A -> Bool) (x : List+ A),
      List.get.maximum.under ordering (x \into \List[A])
      = Some (List.Plus.get.maximum.under ordering x)
  := @List.Plus.Law.conversion.get.maximum.under.

Example types_collection_all_delivers_list_heterogeneous
  : List.Heterogeneous (Nat0 :: Bool :: [])%list
  := (Nat0.Zero, true)%list_heterogeneous.

Example types_collection_all_delivers_list_heterogeneous_from_product
  : List.Heterogeneous (Nat0 :: Bool :: [])%list
  := (Nat0.Zero \product true) \into \List.Heterogeneous[Nat0, Bool].

Example types_collection_all_delivers_list_heterogeneous_get
  : forall (types : List Type) (i : Nat0) (x : List.Heterogeneous types),
      Option (List.Heterogeneous.Element i types)
  := @List.Heterogeneous.get.

Example types_collection_all_delivers_list_heterogeneous_concat
  : forall (types1 : List Type) (types2 : List Type),
      List.Heterogeneous types1 -> List.Heterogeneous types2
      -> List.Heterogeneous (types1 ++ types2)%list_heterogeneous_types
  := @List.Heterogeneous.concat.

Example types_collection_all_delivers_list_heterogeneous_conversion
  : forall (A : Type) (B : Type) (p : Product A B),
      ((p \into \List.Heterogeneous[A, B]) \into (A \Product B)) = p
  := @List.Heterogeneous.Law.conversion.product.retraction.

Example types_collection_all_delivers_list_heterogeneous_boundary
  : forall (types : List Type) (x : List.Heterogeneous types),
      List.Heterogeneous.get ((List.length types) \into \Nat0) x = None
  := @List.Heterogeneous.Law.retrieval.boundary.

Example types_collection_all_delivers_list_heterogeneous_splitting
  : forall (types1 : List Type) (types2 : List Type)
      (x : List.Heterogeneous types1) (y : List.Heterogeneous types2),
      List.Heterogeneous.split (List.Heterogeneous.concat x y) = (x \product y)
  := @List.Heterogeneous.Law.splitting.inversion.concatenation.

Example types_collection_all_delivers_list_heterogeneous_concatenation
  : forall (types1 : List Type) (types2 : List Type)
      (z : List.Heterogeneous (types1 ++ types2)%list_heterogeneous_types),
      List.Heterogeneous.concat
        (\pi_1 (List.Heterogeneous.split z)) (\pi_2 (List.Heterogeneous.split z))
      = z
  := @List.Heterogeneous.Law.concatenation.inversion.splitting.

Example types_collection_all_delivers_list_heterogeneous_sized
  : forall (types : List Type), List.Heterogeneous types -> Nat0.Fast
  := fun (types : List Type) (x : List.Heterogeneous types) . Sized.cardinality x.

Example types_collection_all_computes_list_heterogeneous_cardinality
  : Sized.cardinality
    ((Nat0.Zero, true)%list_heterogeneous : List.Heterogeneous (Nat0 :: Bool :: [])%list)
    = 2%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_collection_all_delivers_list_heterogeneous_brackets
  : (forall (types : List Type), \List.Heterogeneous[types] = List.Heterogeneous types)
    /\ \List.Heterogeneous[Nat0, Bool] = List.Heterogeneous (Nat0 :: Bool :: [])%list
    /\ \List.Heterogeneous[Nat0,] = List.Heterogeneous (Nat0 :: [])%list
    /\ \List.Heterogeneous[] = List.Heterogeneous []%list
  := (fun (types : List Type) . Identity.reflexivity _) \conj (Identity.reflexivity _)
       \conj (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_list_heterogeneous_nested
  : List.Heterogeneous (List.Heterogeneous (Nat0 :: [])%list :: Bool :: [])%list
  := ((Nat0.Zero, )%list_heterogeneous, true)%list_heterogeneous.

Fail Example types_collection_all_refuses_list_heterogeneous_as_product
  : List.Heterogeneous (Nat0 :: [])%list
  := (Nat0.Zero \product Unit.introduction).

Fail Example types_collection_all_refuses_list_fixed_as_product
  : List.Fixed (Nat0.Positive Nat.One) Nat0
  := (Nat0.Zero \product Unit.introduction).

Example types_collection_all_delivers_list_fixed
  : List.Fixed (Nat0.Positive (Nat.Successor Nat.One)) Nat0
  := List.Fixed.Cons \verum Nat0.Zero (List.Fixed.Cons \verum Nat0.Zero (List.Fixed.Nil \verum)).

Example types_collection_all_computes_list_fixed_tuple
  : ((1%n0, 2%n0, 3%n0)%list_fixed : List.Fixed 3 Nat0) \into \List[Nat0]
    = (1%n0 :: 2%n0 :: 3%n0 :: [])%list
    /\ ((4%n0, )%list_fixed : List.Fixed 1 Nat0) \into \List[Nat0] = (4%n0 :: [])%list
    /\ (( )%list_fixed : List.Fixed 0 Nat0) \into \List[Nat0] = []%list
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_list_fixed_get
  : forall (n : Nat0) (A : Type), Nat0.Fast -> List.Fixed n A -> Option A
  := @List.Fixed.get.

Example types_collection_all_delivers_list_fixed_conversion
  : forall (n : Nat0) (A : Type) (x : List.Fixed n A),
      (x \into \List[A]) \into Option \List.Fixed[n, A] = Some x
  := @List.Fixed.Law.conversion.list.retraction.

Example types_collection_all_delivers_list_fixed_length
  : forall (n : Nat0) (A : Type) (x : List.Fixed n A),
      List.length (x \into \List[A]) = n \into \Nat0.Fast
  := @List.Fixed.Law.conversion.list.length.

Example types_collection_all_delivers_list_fixed_naturality
  : forall (n : Nat0) (A : Type) (B : Type) (f : A -> B) (x : List.Fixed n A),
      (List.Fixed.map f x) \into \List[B]
      = List.map f (x \into \List[A])
  := @List.Fixed.Law.conversion.list.naturality.

Example types_collection_all_delivers_list_fixed_sized
  : forall (n : Nat0) (A : Type), List.Fixed n A -> Nat0.Fast
  := fun (n : Nat0) (A : Type) (x : List.Fixed n A) . Sized.cardinality x.

Example types_collection_all_delivers_list_fixed_membership
  : forall (n : Nat0) (A : Type), A -> List.Fixed n A -> Prop
  := fun (n : Nat0) (A : Type) (a : A) (x : List.Fixed n A) . List.Fixed.Proposition.BelongsTo a x.

Example types_collection_all_delivers_list_fixed_functor
  : forall (n : Nat0) (A : Type), List.Fixed n A -> List.Fixed n A
  := fun (n : Nat0) (A : Type) (x : List.Fixed n A) . Functor.map (\identity) x.

Example types_collection_all_delivers_list_getting_left
  : forall (A : Type) (i : Nat0.Fast) (l1 : List A) (l2 : List A),
      (i < List.length l1)%nat0_fast -> List.get i (l1 ++ l2)%list = List.get i l1
  := @List.Law.getting.left.invariance.

Example types_collection_all_delivers_list_getting_right
  : forall (A : Type) (i : Nat0.Fast) (l1 : List A) (l2 : List A),
      List.get (List.length l1 + i)%nat0_fast (l1 ++ l2)%list = List.get i l2
  := @List.Law.getting.right.translation.

Example types_collection_all_delivers_list_taking_identity
  : forall (A : Type) (l : List A), List.take (List.length l) l = l
  := @List.Law.taking.identity.

Example types_collection_all_delivers_list_dropping_identity
  : forall (A : Type) (l : List A), List.drop Nat0.Fast.Zero l = l
  := @List.Law.dropping.identity.

Example types_collection_all_computes_list_length
  : List.length (7%n0 :: 8%n0 :: 9%n0 :: [])%list = 3%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_collection_all_computes_list_get
  : List.get 2%nat0_fast_decimal (7%n0 :: 8%n0 :: 9%n0 :: [])%list = Some 9%n0
    /\ List.get 3%nat0_fast_decimal (7%n0 :: 8%n0 :: 9%n0 :: [])%list = None
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_list_set
  : List.set 1%nat0_fast_decimal 9%n0 (5%n0 :: 6%n0 :: 7%n0 :: [])%list = (5%n0 :: 9%n0 :: 7%n0 :: [])%list
    /\ List.set 3%nat0_fast_decimal 9%n0 (5%n0 :: 6%n0 :: 7%n0 :: [])%list = (5%n0 :: 6%n0 :: 7%n0 :: [])%list
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_list_setting_case_base_nil
  : forall (A : Type) (i : Nat0.Fast) (b : A), List.set i b (@List.Nil A) = []%list
  := @List.Law.setting.case.base.nil.

Example types_collection_all_delivers_list_setting_case_base_zero
  : forall (A : Type) (b : A) (a : A) (l : List A),
      List.set Nat0.Fast.Zero b (a :: l)%list = (b :: l)%list
  := @List.Law.setting.case.base.zero.

Example types_collection_all_delivers_list_setting_case_recurrence
  : forall (A : Type) (p : Nat.Fast) (b : A) (a : A) (l : List A),
      List.set (Nat0.Fast.Positive p) b (a :: l)%list
      = (a :: List.set (Nat0.Fast.sub.saturating (Nat0.Fast.Positive p) 1%nat0_fast) b l)%list
  := @List.Law.setting.case.recurrence.

Example types_collection_all_delivers_list_setting_retrieval
  : forall (A : Type) (i : Nat0.Fast) (b : A) (l : List A),
      List.get i (List.set i b l) = ((\left) b) \map (List.get i l)
  := @List.Law.setting.retrieval.

Example types_collection_all_delivers_list_setting_independence
  : forall (A : Type) (i : Nat0.Fast) (j : Nat0.Fast) (b : A) (l : List A),
      ~ (i = j) -> List.get j (List.set i b l) = List.get j l
  := @List.Law.setting.independence.

Example types_collection_all_computes_list_remove
  : List.remove 1%nat0_fast_decimal (5%n0 :: 6%n0 :: 7%n0 :: [])%list = (5%n0 :: 7%n0 :: [])%list
    /\ List.remove 3%nat0_fast_decimal (5%n0 :: 6%n0 :: 7%n0 :: [])%list = (5%n0 :: 6%n0 :: 7%n0 :: [])%list
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_list_removing_case_base_nil
  : forall (A : Type) (i : Nat0.Fast), List.remove i (@List.Nil A) = []%list
  := @List.Law.removing.case.base.nil.

Example types_collection_all_delivers_list_removing_case_base_zero
  : forall (A : Type) (a : A) (l : List A), List.remove Nat0.Fast.Zero (a :: l)%list = l
  := @List.Law.removing.case.base.zero.

Example types_collection_all_delivers_list_removing_case_recurrence
  : forall (A : Type) (p : Nat.Fast) (a : A) (l : List A),
      List.remove (Nat0.Fast.Positive p) (a :: l)%list
      = (a :: List.remove (Nat0.Fast.sub.saturating (Nat0.Fast.Positive p) 1%nat0_fast) l)%list
  := @List.Law.removing.case.recurrence.

Example types_collection_all_delivers_list_removing_absence
  : forall (A : Type) (i : Nat0.Fast) (l : List A), List.get i l = None -> List.remove i l = l
  := @List.Law.removing.absence.

Example types_collection_all_delivers_list_removing_length
  : forall (A : Type) (i : Nat0.Fast) (b : A) (l : List A),
      List.get i l = Some b -> \increment (\cardinality (List.remove i l)) = \cardinality l
  := @List.Law.removing.length.

Example types_collection_all_computes_list_split
  : List.split 2%nat0_fast_decimal (7%n0 :: 8%n0 :: 9%n0 :: [])%list
    = ((7%n0 :: 8%n0 :: [])%list \product (9%n0 :: [])%list)
  := Identity.reflexivity _.

Example types_collection_all_computes_list_repeat
  : List.repeat 5%nat0_fast_decimal true
    = (true :: true :: true :: true :: true :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_list_repeating_specification
  : forall {A : Type} (q : Nat.Fast) (a : A),
      List.repeat (Nat0.Fast.Positive q) a
      = List.repeat.nat (q \into \Nat) a
  := @List.Law.repeating.specification.

Example types_collection_all_computes_list_range_inclusive
  : List.range.inclusive 3%nat0_fast_decimal 6%nat0_fast_decimal
    = (3%nat0_fast_decimal :: 4%nat0_fast_decimal :: 5%nat0_fast_decimal
        :: 6%nat0_fast_decimal :: [])%list
    /\ List.range.inclusive 6%nat0_fast_decimal 3%nat0_fast_decimal = []%list
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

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

Example types_collection_all_delivers_list_order_strict_reflection
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R)
      (l : List A) (m : List A),
      List.precedes l m = true <-> List.Proposition.Precedes R l m
  := @List.Law.order.strict.reflection.

Example types_collection_all_computes_list_precedes_under
  : List.precedes.under (fun (a : Nat0) (b : Nat0) . a \precedes_or_equal_to b)
      (1%n0 :: 2%n0 :: [])%list (1%n0 :: 3%n0 :: [])%list = true
  := Identity.reflexivity _.

Example types_collection_all_computes_list_precedes_under_reversed
  : List.precedes.under (fun (a : Nat0) (b : Nat0) . b \precedes_or_equal_to a)
      (3%n0 :: [])%list (2%n0 :: [])%list = true
  := Identity.reflexivity _.

Example types_collection_all_computes_list_precedes_under_same
  : List.precedes.under (fun (a : Nat0) (b : Nat0) . a \precedes_or_equal_to b)
      (1%n0 :: 2%n0 :: [])%list (1%n0 :: 2%n0 :: [])%list = false
  := Identity.reflexivity _.

Example types_collection_all_delivers_list_order_strict_under_irreflexivity
  : forall (A : Type) (ordering : A -> A -> Bool),
      (forall (a : A) (b : A), ordering a b = true \/ ordering b a = true) ->
      forall (l : List A), List.precedes.under ordering l l = false
  := @List.Law.order.strict.under.irreflexivity.

Example types_collection_all_delivers_list_order_strict_under_transitivity
  : forall (A : Type) (ordering : A -> A -> Bool),
      (forall (a : A) (b : A) (c : A),
        ordering a b = true -> ordering b c = true -> ordering a c = true) ->
      forall (l : List A) (m : List A) (n : List A),
        List.precedes.under ordering l m = true -> List.precedes.under ordering m n = true
        -> List.precedes.under ordering l n = true
  := @List.Law.order.strict.under.transitivity.

Example types_collection_all_delivers_list_order_strict_irreflexivity
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (l : List A),
      ~ (List.Proposition.Precedes R l l)
  := @List.Law.order.strict.irreflexivity.

Example types_collection_all_delivers_list_order_strict_transitivity
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R)
      (l : List A) (m : List A) (n : List A),
      List.Proposition.Precedes R l m -> List.Proposition.Precedes R m n -> List.Proposition.Precedes R l n
  := @List.Law.order.strict.transitivity.

Example types_collection_all_delivers_list_order_strict_trichotomy
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R)
      (l : List A) (m : List A),
      List.Proposition.Precedes R l m \/ l = m \/ List.Proposition.Precedes R m l
  := @List.Law.order.strict.trichotomy.

Example types_collection_all_delivers_list_proposition_precedes_tail
  : List.Proposition.Precedes Nat0.Proposition.LessThan (1%n0 :: 2%n0 :: [])%list (1%n0 :: 2%n0 :: 3%n0 :: [])%list
  := _ \disj ((Identity.reflexivity 1%n0) \conj (_ \disj ((Identity.reflexivity 2%n0) \conj \verum))).

Example types_collection_all_computes_list_proposition_precedes_cons
  : forall (A : Type) (R : A -> A -> Prop) (a : A) (l : List A) (b : A) (m : List A),
      List.Proposition.Precedes R (a :: l)%list (b :: m)%list = (R a b \/ (a = b /\ List.Proposition.Precedes R l m))
  := fun (A : Type) (R : A -> A -> Prop) (a : A) (l : List A) (b : A) (m : List A) .
      Identity.reflexivity _.

Example types_collection_all_delivers_list_proposition_bounded
  : forall (A : Type) (a : A) (n : Nat0), List.Proposition.Bounded (Increment.increment n) (a :: [])%list
  := fun (A : Type) (a : A) (n : Nat0) . List.Law.bounded.ascent n a []%list \verum.

Example types_collection_all_delivers_list_bounded_ascent
  : forall (A : Type) (n : Nat0) (a : A) (l : List A),
      List.Proposition.Bounded n l -> List.Proposition.Bounded (Increment.increment n) (a :: l)%list
  := @List.Law.bounded.ascent.

Example types_collection_all_delivers_list_bounded_inversion
  : forall (A : Type) (n : Nat0) (a : A) (l : List A),
      List.Proposition.Bounded n (a :: l)%list
      -> forsome (m : Nat0), n = Increment.increment m /\ List.Proposition.Bounded m l
  := @List.Law.bounded.inversion.

Example types_collection_all_delivers_list_bounded_descent
  : forall (A : Type) (n : Nat0) (a : A) (l : List A),
      List.Proposition.Bounded (Increment.increment n) (a :: l)%list -> List.Proposition.Bounded n l
  := @List.Law.bounded.descent.

Example types_collection_all_delivers_list_bounded_absurdity
  : forall (A : Type) (a : A) (l : List A), ~ List.Proposition.Bounded 0%n0 (a :: l)%list
  := @List.Law.bounded.absurdity.

Example types_collection_all_delivers_list_bounded_singleton
  : forall (A : Type) (p : Nat) (a : A), List.Proposition.Bounded (p \into \Nat0) (a :: [])%list
  := @List.Law.bounded.singleton.

Example types_collection_all_computes_list_test_bounded
  : List.test.bounded 3%nat0_fast_decimal (7%n0 :: 8%n0 :: 9%n0 :: [])%list = true
    /\ List.test.bounded 2%nat0_fast_decimal (7%n0 :: 8%n0 :: 9%n0 :: [])%list = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_list_bounded_reflection
  : forall (A : Type) (n : Nat0.Fast) (l : List A),
      List.test.bounded n l = true <-> List.Proposition.Bounded (n \into \Nat0) l
  := @List.Law.bounded.reflection.

Example types_collection_all_computes_list_test_sorted
  : List.test.sorted (1%n0 :: 2%n0 :: 2%n0 :: 5%n0 :: [])%list = true
    /\ List.test.sorted (1%n0 :: 3%n0 :: 2%n0 :: [])%list = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_list_test_sorted_under
  : List.test.sorted.under Ordered.precedes (1%n0 :: 2%n0 :: 5%n0 :: [])%list = true
    /\ List.test.sorted.under Ordered.precedes (1%n0 :: 2%n0 :: 2%n0 :: 5%n0 :: [])%list = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_list_sortedness_under_reflection
  : forall (A : Type) (ordering : A -> A -> Bool),
      (forall (a : A) (b : A) (c : A),
        ordering a b = true -> ordering b c = true -> ordering a c = true) ->
      forall (l : List A),
        List.test.sorted.under ordering l = true
        <-> List.Proposition.Sorted (fun (x : A) (y : A) . ordering x y = true) l
  := @List.Law.sortedness.under.reflection.

Example types_collection_all_delivers_list_sortedness_reflection
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (l : List A),
      List.test.sorted l = true <-> List.Proposition.Sorted (Closure.Reflexive R) l
  := @List.Law.sortedness.reflection.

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

Example types_collection_all_computes_tree_binary_into_list
  : forall (A : Type) (a : A) (b : A) (c : A),
      (Tree.Binary.Node
        (Tree.Binary.Node Tree.Binary.Leaf a Tree.Binary.Leaf)
        b
        (Tree.Binary.Node Tree.Binary.Leaf c Tree.Binary.Leaf)) \into \List[A]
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
  := fun (A : Type) (a : A) (t : Tree.Binary A) . Tree.Binary.Proposition.BelongsTo a t.

Example types_collection_all_delivers_tree_binary_quantifiers
  : forall (A : Type) (P : A -> Prop) (t : Tree.Binary A), Prop
  := fun (A : Type) (P : A -> Prop) (t : Tree.Binary A) .
      Tree.Binary.Proposition.All P t /\ Tree.Binary.Proposition.Any P t.

Example types_collection_all_delivers_tree_binary_sized
  : forall (A : Type) (t : Tree.Binary A), Nat0.Fast
  := fun (A : Type) (t : Tree.Binary A) . Sized.cardinality t.

Example types_collection_all_delivers_tree_binary_membership
  : forall (A : Type) (a : A), Prop
  := fun (A : Type) (a : A) .
      Tree.Binary.Proposition.BelongsTo a (Tree.Binary.Node Tree.Binary.Leaf a Tree.Binary.Leaf).

Example types_collection_all_computes_tree_binary_iterable
  : List.collect
      (Iterable.seed
        (Tree.Binary.Node (Tree.Binary.Node Tree.Binary.Leaf 1%n0 Tree.Binary.Leaf) 2%n0
          (Tree.Binary.Node Tree.Binary.Leaf 3%n0 Tree.Binary.Leaf)))
    = (1%n0 :: 2%n0 :: 3%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_tree_binary_iteration_specification
  : forall (A : Type) (t : Tree.Binary A),
      List.collect (Iterable.seed t) = t \into \List[A]
  := @Tree.Binary.Law.iteration.specification.

Example types_collection_all_delivers_tree_binary_functor
  : forall (A : Type) (t : Tree.Binary A), Tree.Binary A
  := fun (A : Type) (t : Tree.Binary A) . Functor.map (\identity) t.

Example types_collection_all_delivers_tree_binary_mapping_identity
  : forall (A : Type) (t : Tree.Binary A), Tree.Binary.map (\identity) t = t
  := Tree.Binary.Law.mapping.identity.

Example types_collection_all_delivers_tree_binary_mapping_composition
  : forall (A : Type) (B : Type) (C : Type) (f : A -> B) (g : B -> C)
      (t : Tree.Binary A),
      Tree.Binary.map g (Tree.Binary.map f t) = Tree.Binary.map (g \compose f) t
  := Tree.Binary.Law.mapping.composition.

Example types_collection_all_delivers_tree_binary_mapping_preservation_size
  : forall (A : Type) (B : Type) (f : A -> B) (t : Tree.Binary A),
      Tree.Binary.size (Tree.Binary.map f t) = Tree.Binary.size t
  := @Tree.Binary.Law.mapping.preservation.size.

Example types_collection_all_delivers_tree_binary_conversion_size
  : forall (A : Type) (t : Tree.Binary A),
      List.length (t \into \List[A]) = Tree.Binary.size t
  := @Tree.Binary.Law.conversion.size.

Example types_collection_all_delivers_tree_binary_conversion_mapping
  : forall (A : Type) (B : Type) (f : A -> B) (t : Tree.Binary A),
      (Tree.Binary.map f t) \into \List[B]
        = List.map f (t \into \List[A])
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
      Tree.Binary.Proposition.BelongsTo a t -> Tree.Binary.Proposition.BelongsTo (f a) (Tree.Binary.map f t)
  := @Tree.Binary.Law.mapping.preservation.membership.

Example types_collection_all_delivers_tree_binary_mirroring_involution
  : forall (A : Type) (t : Tree.Binary A), Tree.Binary.mirror (Tree.Binary.mirror t) = t
  := @Tree.Binary.Law.mirroring.involution.

Example types_collection_all_delivers_tree_binary_size_case_base
  : forall (A : Type), \cardinality (@Tree.Binary.Leaf A) = Nat0.Fast.Zero
  := @Tree.Binary.Law.size.case.base.

Example types_collection_all_delivers_tree_binary_size_case_recurrence
  : forall (A : Type) (l : Tree.Binary A) (a : A) (r : Tree.Binary A),
      \cardinality (Tree.Binary.Node l a r)
      = Increment.increment (\cardinality l + \cardinality r)
  := @Tree.Binary.Law.size.case.recurrence.

Example types_collection_all_delivers_tree_binary_height_case_base
  : forall (A : Type), Tree.Binary.height (@Tree.Binary.Leaf A) = Nat0.Fast.Zero
  := @Tree.Binary.Law.height.case.base.

Example types_collection_all_delivers_tree_binary_height_case_recurrence
  : forall (A : Type) (l : Tree.Binary A) (a : A) (r : Tree.Binary A),
      Tree.Binary.height (Tree.Binary.Node l a r)
      = Increment.increment (Ordered.max (Tree.Binary.height l) (Tree.Binary.height r))
  := @Tree.Binary.Law.height.case.recurrence.

Example types_collection_all_delivers_tree_binary_mapping_case_base
  : forall (A : Type) (B : Type) (f : A -> B), Functor.map f (@Tree.Binary.Leaf A) = Tree.Binary.Leaf
  := @Tree.Binary.Law.mapping.case.base.

Example types_collection_all_delivers_tree_binary_mapping_case_recurrence
  : forall (A : Type) (B : Type) (f : A -> B) (l : Tree.Binary A) (a : A) (r : Tree.Binary A),
      Functor.map f (Tree.Binary.Node l a r)
      = Tree.Binary.Node (Functor.map f l) (f a) (Functor.map f r)
  := @Tree.Binary.Law.mapping.case.recurrence.

Example types_collection_all_delivers_tree_binary_mirroring_case_base
  : forall (A : Type), Tree.Binary.mirror (@Tree.Binary.Leaf A) = Tree.Binary.Leaf
  := @Tree.Binary.Law.mirroring.case.base.

Example types_collection_all_delivers_tree_binary_mirroring_case_recurrence
  : forall (A : Type) (l : Tree.Binary A) (a : A) (r : Tree.Binary A),
      Tree.Binary.mirror (Tree.Binary.Node l a r)
      = Tree.Binary.Node (Tree.Binary.mirror r) a (Tree.Binary.mirror l)
  := @Tree.Binary.Law.mirroring.case.recurrence.

Example types_collection_all_delivers_tree_binary_conversion_case_base
  : forall (A : Type), (@Tree.Binary.Leaf A) \into \List[A] = []%list
  := @Tree.Binary.Law.conversion.into.list.case.base.

Example types_collection_all_delivers_tree_binary_conversion_case_recurrence
  : forall (A : Type) (l : Tree.Binary A) (a : A) (r : Tree.Binary A),
      (Tree.Binary.Node l a r) \into \List[A]
      = ((l \into \List[A]) ++ a :: (r \into \List[A]))%list
  := @Tree.Binary.Law.conversion.into.list.case.recurrence.

Example types_collection_all_delivers_tree_binary_quantification_all_case_base
  : forall (A : Type) (p : A -> Bool), Tree.Binary.test.all p (@Tree.Binary.Leaf A) = true
  := @Tree.Binary.Law.quantification.all.case.base.

Example types_collection_all_delivers_tree_binary_quantification_all_case_recurrence
  : forall (A : Type) (p : A -> Bool) (l : Tree.Binary A) (a : A) (r : Tree.Binary A),
      Tree.Binary.test.all p (Tree.Binary.Node l a r)
      = And.and (Tree.Binary.test.all p l) (And.and (p a) (Tree.Binary.test.all p r))
  := @Tree.Binary.Law.quantification.all.case.recurrence.

Example types_collection_all_delivers_tree_binary_membership_test_case_base
  : forall (A : Type) (C : Comparable A) (a : A), Tree.Binary.belongs_to a (@Tree.Binary.Leaf A) = false
  := @Tree.Binary.Law.membership.test.case.base.

Example types_collection_all_delivers_tree_binary_membership_test_case_recurrence
  : forall (A : Type) (C : Comparable A) (a : A) (l : Tree.Binary A) (b : A) (r : Tree.Binary A),
      Tree.Binary.belongs_to a (Tree.Binary.Node l b r)
      = Or.or (Tree.Binary.belongs_to a l) (Or.or (a == b) (Tree.Binary.belongs_to a r))
  := @Tree.Binary.Law.membership.test.case.recurrence.

Example types_collection_all_delivers_tree_binary_equality_case_base
  : forall (A : Type) (tester : A -> A -> Bool),
      Tree.Binary.equal_to tester (@Tree.Binary.Leaf A) Tree.Binary.Leaf = true
  := @Tree.Binary.Law.equality.case.base.

Example types_collection_all_delivers_tree_binary_equality_case_base_left
  : forall (A : Type) (tester : A -> A -> Bool) (l : Tree.Binary A) (a : A) (r : Tree.Binary A),
      Tree.Binary.equal_to tester Tree.Binary.Leaf (Tree.Binary.Node l a r) = false
  := @Tree.Binary.Law.equality.case.base.left.

Example types_collection_all_delivers_tree_binary_equality_case_base_right
  : forall (A : Type) (tester : A -> A -> Bool) (l : Tree.Binary A) (a : A) (r : Tree.Binary A),
      Tree.Binary.equal_to tester (Tree.Binary.Node l a r) Tree.Binary.Leaf = false
  := @Tree.Binary.Law.equality.case.base.right.

Example types_collection_all_delivers_tree_binary_equality_case_recurrence
  : forall (A : Type) (tester : A -> A -> Bool)
      (l1 : Tree.Binary A) (a1 : A) (r1 : Tree.Binary A)
      (l2 : Tree.Binary A) (a2 : A) (r2 : Tree.Binary A),
      Tree.Binary.equal_to tester (Tree.Binary.Node l1 a1 r1) (Tree.Binary.Node l2 a2 r2)
      = And.and (Tree.Binary.equal_to tester l1 l2)
          (And.and (tester a1 a2) (Tree.Binary.equal_to tester r1 r2))
  := @Tree.Binary.Law.equality.case.recurrence.

Example types_collection_all_delivers_tree_binary_absorbing_case_base
  : forall (A : Type) (S : Type) (Code : Type) (H : Hasher S Code) (absorber : A -> S -> S) (s : S),
      Tree.Binary.hash.absorb absorber Tree.Binary.Leaf s = Hasher.absorb false s
  := @Tree.Binary.Law.absorbing.case.base.

Example types_collection_all_delivers_tree_binary_absorbing_case_recurrence
  : forall (A : Type) (S : Type) (Code : Type) (H : Hasher S Code) (absorber : A -> S -> S)
      (l : Tree.Binary A) (a : A) (r : Tree.Binary A) (s : S),
      Tree.Binary.hash.absorb absorber (Tree.Binary.Node l a r) s
      = Tree.Binary.hash.absorb absorber r
          (absorber a (Tree.Binary.hash.absorb absorber l (Hasher.absorb true s)))
  := @Tree.Binary.Law.absorbing.case.recurrence.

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
      Tree.Binary.Proposition.BelongsTo a (Tree.Binary.mirror t) <-> Tree.Binary.Proposition.BelongsTo a t
  := @Tree.Binary.Law.mirroring.preservation.membership.

Example types_collection_all_delivers_tree_binary_conversion_mirroring
  : forall (A : Type) (t : Tree.Binary A),
      (Tree.Binary.mirror t) \into \List[A]
        = List.reverse (t \into \List[A])
  := @Tree.Binary.Law.conversion.mirroring.

Example types_collection_all_delivers_tree_binary_conversion_membership
  : forall (A : Type) (a : A) (t : Tree.Binary A),
      Tree.Binary.Proposition.BelongsTo a t <-> List.Proposition.BelongsTo a (t \into \List[A])
  := @Tree.Binary.Law.conversion.membership.

Example types_collection_all_delivers_tree_binary_conversion_all
  : forall (A : Type) (P : A -> Prop) (t : Tree.Binary A),
      Tree.Binary.Proposition.All P t <-> List.Proposition.All P (t \into \List[A])
  := @Tree.Binary.Law.conversion.all.

Example types_collection_all_delivers_tree_binary_conversion_any
  : forall (A : Type) (P : A -> Prop) (t : Tree.Binary A),
      Tree.Binary.Proposition.Any P t <-> List.Proposition.Any P (t \into \List[A])
  := @Tree.Binary.Law.conversion.any.

Example types_collection_all_delivers_tree_binary_quantification_all_specification
  : forall (A : Type) (P : A -> Prop) (t : Tree.Binary A),
      Tree.Binary.Proposition.All P t <-> (forall (a : A), Tree.Binary.Proposition.BelongsTo a t -> P a)
  := @Tree.Binary.Law.quantification.all.specification.

Example types_collection_all_delivers_tree_binary_quantification_any_specification
  : forall (A : Type) (P : A -> Prop) (t : Tree.Binary A),
      Tree.Binary.Proposition.Any P t <-> (forsome (a : A), Tree.Binary.Proposition.BelongsTo a t /\ P a)
  := @Tree.Binary.Law.quantification.any.specification.

Example types_collection_all_computes_tree_binary_test_all
  : Tree.Binary.test.all ((\precedes_or_equal_to) 2%n0)
      (Tree.Binary.Node
        (Tree.Binary.Node Tree.Binary.Leaf 2%n0 Tree.Binary.Leaf)
        5%n0
        (Tree.Binary.Node Tree.Binary.Leaf 8%n0 Tree.Binary.Leaf))
    = true
    /\ Tree.Binary.test.all ((\precedes_or_equal_to) 3%n0)
        (Tree.Binary.Node
          (Tree.Binary.Node Tree.Binary.Leaf 2%n0 Tree.Binary.Leaf)
          5%n0
          (Tree.Binary.Node Tree.Binary.Leaf 8%n0 Tree.Binary.Leaf))
        = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_tree_binary_quantification_all_reflection
  : forall (A : Type) (p : A -> Bool) (t : Tree.Binary A),
      Assert (Tree.Binary.test.all p t) <-> Tree.Binary.Proposition.All (Assert \compose p) t
  := @Tree.Binary.Law.quantification.all.reflection.

Example types_collection_all_delivers_tree_bst_ordered
  : forall (A : Type) (R : A -> A -> Prop) (t : Tree.Binary A), Prop
  := fun (A : Type) (R : A -> A -> Prop) (t : Tree.Binary A) . Tree.Bst.Proposition.Ordered R t.

Example types_collection_all_computes_tree_bst_belongs_to
  : Tree.Bst.belongs_to 8%n0
      (Tree.Binary.Node
        (Tree.Binary.Node Tree.Binary.Leaf 2%n0 Tree.Binary.Leaf)
        5%n0
        (Tree.Binary.Node Tree.Binary.Leaf 8%n0 Tree.Binary.Leaf))
    = true
    /\ Tree.Bst.belongs_to 3%n0
        (Tree.Binary.Node
          (Tree.Binary.Node Tree.Binary.Leaf 2%n0 Tree.Binary.Leaf)
          5%n0
          (Tree.Binary.Node Tree.Binary.Leaf 8%n0 Tree.Binary.Leaf))
        = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_tree_bst_search_specification
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R),
      forall (a : A) (t : Tree.Binary A),
        Tree.Bst.Proposition.Ordered R t -> (Tree.Bst.belongs_to a t = true <-> Tree.Binary.Proposition.BelongsTo a t)
  := @Tree.Bst.Law.search.specification.

Example types_collection_all_computes_tree_bst_test_ordered
  : Tree.Bst.test.ordered
      (Tree.Binary.Node
        (Tree.Binary.Node Tree.Binary.Leaf 2%n0 Tree.Binary.Leaf)
        5%n0
        (Tree.Binary.Node Tree.Binary.Leaf 8%n0 Tree.Binary.Leaf))
    = true
    /\ Tree.Bst.test.ordered
        (Tree.Binary.Node
          (Tree.Binary.Node Tree.Binary.Leaf 8%n0 Tree.Binary.Leaf)
          5%n0
          (Tree.Binary.Node Tree.Binary.Leaf 2%n0 Tree.Binary.Leaf))
        = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_tree_bst_order_reflection
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R),
      forall (t : Tree.Binary A), Assert (Tree.Bst.test.ordered t) <-> Tree.Bst.Proposition.Ordered R t
  := @Tree.Bst.Law.order.reflection.

Example types_collection_all_delivers_tree_bst_order_sortedness
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R),
      forall (t : Tree.Binary A),
        Tree.Bst.Proposition.Ordered R t -> List.Proposition.Sorted R (t \into \List[A])
  := @Tree.Bst.Law.order.sortedness.

Example types_collection_all_delivers_tree_bst_order_case_base
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R),
      Tree.Bst.test.ordered (@Tree.Binary.Leaf A) = true
  := @Tree.Bst.Law.order.case.base.

Example types_collection_all_delivers_tree_bst_order_case_recurrence
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R)
      (l : Tree.Binary A) (a : A) (r : Tree.Binary A),
      Tree.Bst.test.ordered (Tree.Binary.Node l a r)
      = And.and (Tree.Binary.test.all (fun (b : A) . b \precedes a) l)
          (And.and (Tree.Binary.test.all (fun (b : A) . a \precedes b) r)
            (And.and (Tree.Bst.test.ordered l) (Tree.Bst.test.ordered r)))
  := @Tree.Bst.Law.order.case.recurrence.

Example types_collection_all_delivers_tree_bst_insertion_case_base
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (a : A),
      Tree.Bst.insert a (@Tree.Binary.Leaf A)
      = Tree.Binary.Node Tree.Binary.Leaf a Tree.Binary.Leaf
  := @Tree.Bst.Law.insertion.case.base.

Example types_collection_all_delivers_tree_bst_insertion_case_recurrence
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R)
      (a : A) (l : Tree.Binary A) (b : A) (r : Tree.Binary A),
      Tree.Bst.insert a (Tree.Binary.Node l b r)
      = match a <=> b with
        | Comparison.Less    => Tree.Binary.Node (Tree.Bst.insert a l) b r
        | Comparison.Equal   => Tree.Binary.Node l b r
        | Comparison.Greater => Tree.Binary.Node l b (Tree.Bst.insert a r)
        end
  := @Tree.Bst.Law.insertion.case.recurrence.

Example types_collection_all_delivers_tree_bst_removing_minimum_case_base
  : forall (A : Type), Tree.Bst.remove.minimum (@Tree.Binary.Leaf A) = Tree.Binary.Leaf
  := @Tree.Bst.Law.removing.minimum.case.base.

Example types_collection_all_delivers_tree_bst_removing_minimum_case_recurrence
  : forall (A : Type) (l : Tree.Binary A) (a : A) (r : Tree.Binary A),
      Tree.Bst.remove.minimum (Tree.Binary.Node l a r)
      = match Tree.Bst.get.minimum l with
        | None   => r
        | Some _ => Tree.Binary.Node (Tree.Bst.remove.minimum l) a r
        end
  := @Tree.Bst.Law.removing.minimum.case.recurrence.

Example types_collection_all_delivers_tree_bst_removing_maximum_case_recurrence
  : forall (A : Type) (l : Tree.Binary A) (a : A) (r : Tree.Binary A),
      Tree.Bst.remove.maximum (Tree.Binary.Node l a r)
      = match Tree.Bst.get.maximum r with
        | None   => l
        | Some _ => Tree.Binary.Node l a (Tree.Bst.remove.maximum r)
        end
  := @Tree.Bst.Law.removing.maximum.case.recurrence.

Example types_collection_all_delivers_tree_bst_removing_case_base
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (a : A),
      Tree.Bst.remove a (@Tree.Binary.Leaf A) = Tree.Binary.Leaf
  := @Tree.Bst.Law.removing.case.base.

Example types_collection_all_delivers_tree_bst_removing_case_recurrence
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R)
      (a : A) (l : Tree.Binary A) (b : A) (r : Tree.Binary A),
      Tree.Bst.remove a (Tree.Binary.Node l b r)
      = match a <=> b with
        | Comparison.Less    => Tree.Binary.Node (Tree.Bst.remove a l) b r
        | Comparison.Equal   => Tree.Bst.join l r
        | Comparison.Greater => Tree.Binary.Node l b (Tree.Bst.remove a r)
        end
  := @Tree.Bst.Law.removing.case.recurrence.

Example types_collection_all_delivers_tree_bst_get_minimum_case_base
  : forall (A : Type), Tree.Bst.get.minimum (@Tree.Binary.Leaf A) = None
  := @Tree.Bst.Law.getting.minimum.case.base.

Example types_collection_all_delivers_tree_bst_get_minimum_case_recurrence
  : forall (A : Type) (l : Tree.Binary A) (a : A) (r : Tree.Binary A),
      Tree.Bst.get.minimum (Tree.Binary.Node l a r)
      = match Tree.Bst.get.minimum l with
        | None   => Some a
        | Some m => Some m
        end
  := @Tree.Bst.Law.getting.minimum.case.recurrence.

Example types_collection_all_delivers_tree_bst_get_maximum_case_base
  : forall (A : Type), Tree.Bst.get.maximum (@Tree.Binary.Leaf A) = None
  := @Tree.Bst.Law.getting.maximum.case.base.

Example types_collection_all_delivers_tree_bst_get_maximum_case_recurrence
  : forall (A : Type) (l : Tree.Binary A) (a : A) (r : Tree.Binary A),
      Tree.Bst.get.maximum (Tree.Binary.Node l a r)
      = match Tree.Bst.get.maximum r with
        | None   => Some a
        | Some m => Some m
        end
  := @Tree.Bst.Law.getting.maximum.case.recurrence.

Example types_collection_all_delivers_tree_bst_floor_case_base
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (a : A),
      Tree.Bst.floor a (@Tree.Binary.Leaf A) = None
  := @Tree.Bst.Law.floor.case.base.

Example types_collection_all_delivers_tree_bst_floor_case_recurrence
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R)
      (a : A) (l : Tree.Binary A) (b : A) (r : Tree.Binary A),
      Tree.Bst.floor a (Tree.Binary.Node l b r)
      = match a <=> b with
        | Comparison.Less    => Tree.Bst.floor a l
        | Comparison.Equal   => Some b
        | Comparison.Greater =>
            match Tree.Bst.floor a r with
            | None   => Some b
            | Some c => Some c
            end
        end
  := @Tree.Bst.Law.floor.case.recurrence.

Example types_collection_all_delivers_tree_bst_ceiling_case_base
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (a : A),
      Tree.Bst.ceiling a (@Tree.Binary.Leaf A) = None
  := @Tree.Bst.Law.ceiling.case.base.

Example types_collection_all_delivers_tree_bst_ceiling_case_recurrence
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R)
      (a : A) (l : Tree.Binary A) (b : A) (r : Tree.Binary A),
      Tree.Bst.ceiling a (Tree.Binary.Node l b r)
      = match a <=> b with
        | Comparison.Less    =>
            match Tree.Bst.ceiling a l with
            | None   => Some b
            | Some c => Some c
            end
        | Comparison.Equal   => Some b
        | Comparison.Greater => Tree.Bst.ceiling a r
        end
  := @Tree.Bst.Law.ceiling.case.recurrence.

Example types_collection_all_computes_list_tests
  : List.test.any (fun (n : Nat0) . (n == 2%n0)) (1%n0 :: 2%n0 :: [])%list = true
    /\ List.test.all (fun (n : Nat0) . (n == 2%n0)) (1%n0 :: 2%n0 :: [])%list = false
    /\ List.test.distinct (1%n0 :: 2%n0 :: [])%list = true
    /\ List.test.distinct (1%n0 :: 2%n0 :: 1%n0 :: [])%list = false
    /\ List.distinct.insert 2%n0 (1%n0 :: 2%n0 :: [])%list = (1%n0 :: 2%n0 :: [])%list
    /\ List.distinct.insert 3%n0 (1%n0 :: 2%n0 :: [])%list = (3%n0 :: 1%n0 :: 2%n0 :: [])%list
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _)
      \conj (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_list_tests_as_their_gates
  : forall (A : Type) (C : Comparable A) (p : A -> Bool) (t : A -> A -> Bool) (a : A) (b : A)
      (l : List A) (m : List A) (x : List.Plus A) (y : List.Plus A),
      List.belongs_to a (b :: l)%list = ((a == b) \or List.belongs_to a l)
      /\ List.test.any p (a :: l)%list = (p a \or List.test.any p l)
      /\ List.test.all p (a :: l)%list = (p a \and List.test.all p l)
      /\ List.test.distinct (a :: l)%list
         = ((\not (List.test.any (fun (c : A) . a == c) l)) \and List.test.distinct l)
      /\ List.equal_to t (a :: l)%list (b :: m)%list = (t a b \and List.equal_to t l m)
      /\ List.Plus.equal_to t (List.Plus.Cons a x) (List.Plus.Cons b y)
         = (t a b \and List.Plus.equal_to t x y)
  := fun (A : Type) (C : Comparable A) (p : A -> Bool) (t : A -> A -> Bool) (a : A) (b : A)
      (l : List A) (m : List A) (x : List.Plus A) (y : List.Plus A) .
      (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _)
      \conj (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_list_filtering_any_monotonicity
  : forall (A : Type) (p : A -> Bool) (q : A -> Bool) (l : List A),
      List.test.any q (List.filter p l) = true -> List.test.any q l = true
  := @List.Law.filtering.any.monotonicity.

Example types_collection_all_delivers_list_distinct_laws
  : forall (A : Type) (R : A -> A -> Prop) (D : Setoid.Decidable R) (a : A) (b : A) (c : A)
      (p : A -> Bool) (l : List A),
      (R b c -> List.test.any (fun (x : A) . b == x) l = List.test.any (fun (x : A) . c == x) l)
      /\ (List.test.any (fun (x : A) . b == x) (List.distinct.insert a l) = true
          <-> R b a \/ List.test.any (fun (x : A) . b == x) l = true)
      /\ (List.test.distinct l = true -> List.test.distinct (List.distinct.insert a l) = true)
      /\ (List.test.distinct l = true -> List.test.distinct (List.filter p l) = true)
      /\ ((forall (x : A) (y : A), R x y -> p x = p y) ->
          List.test.any (fun (x : A) . b == x) (List.filter p l) = true
          <-> List.test.any (fun (x : A) . b == x) l = true /\ p b = true)
  := fun (A : Type) (R : A -> A -> Prop) (D : Setoid.Decidable R) (a : A) (b : A) (c : A)
      (p : A -> Bool) (l : List A) .
      (List.Law.distinct.membership.respect b c l)
      \conj (List.Law.distinct.insertion.membership a b l)
      \conj (List.Law.distinct.insertion.distinctness a l)
      \conj (List.Law.distinct.filtering.distinctness p l)
      \conj (List.Law.distinct.filtering.membership p b l).

Example types_collection_all_delivers_list_sortedness_concatenation
  : forall (A : Type) (R : A -> A -> Prop),
      (forall (a : A) (b : A) (c : A),
        R a b -> R b c -> R a c) ->
      forall (l : List A) (a : A) (m : List A),
        List.Proposition.Sorted R l -> List.Proposition.Sorted R m ->
        List.Proposition.All (fun (b : A) . R b a) l
          -> List.Proposition.All (fun (b : A) . R a b) m ->
        List.Proposition.Sorted R (l ++ a :: m)%list
  := @List.Law.sortedness.concatenation.

Example types_collection_all_delivers_list_sortedness_mapping
  : forall (A : Type) (B : Type) (R : B -> B -> Prop) (f : A -> B) (l : List A),
      List.Proposition.Sorted R (List.map f l)
        <-> List.Proposition.Sorted (fun (a : A) (b : A) . R (f a) (f b)) l
  := @List.Law.sortedness.mapping.

Example types_collection_all_delivers_list_sorted_merge
  : forall (A : Type), (A -> A -> Bool) -> List A -> List A -> List A
  := @List.sorted.merge.under.

Example types_collection_all_delivers_list_sorted_merging_membership
  : forall (A : Type) (ordering : A -> A -> Bool) (l1 : List A) (l2 : List A) (b : A),
      List.Proposition.BelongsTo b (List.sorted.merge.under ordering l1 l2)
      <-> List.Proposition.BelongsTo b l1 \/ List.Proposition.BelongsTo b l2
  := @List.Law.sorted.merging.under.membership.

Example types_collection_all_delivers_list_sorted_merging_length
  : forall (A : Type) (ordering : A -> A -> Bool) (l1 : List A) (l2 : List A),
      List.length (List.sorted.merge.under ordering l1 l2) = (List.length l1 + List.length l2)%nat0_fast
  := @List.Law.sorted.merging.under.length.

Example types_collection_all_delivers_list_sorted_merging_count
  : forall (A : Type) (ordering : A -> A -> Bool) (p : A -> Bool) (l1 : List A) (l2 : List A),
      List.count p (List.sorted.merge.under ordering l1 l2) = (List.count p l1 + List.count p l2)%nat0_fast
  := @List.Law.sorted.merging.under.count.

Example types_collection_all_delivers_list_sorted_merging_sortedness
  : forall (A : Type) (ordering : A -> A -> Bool),
      (forall (a : A) (b : A), ordering a b = true \/ ordering b a = true) ->
      (forall (a : A) (b : A) (c : A),
        ordering a b = true -> ordering b c = true -> ordering a c = true) ->
      forall (l1 : List A) (l2 : List A),
        List.Proposition.Sorted (fun (x : A) (y : A) . ordering x y = true) l1
          -> List.Proposition.Sorted (fun (x : A) (y : A) . ordering x y = true) l2
          -> List.Proposition.Sorted (fun (x : A) (y : A) . ordering x y = true) (List.sorted.merge.under ordering l1 l2)
  := @List.Law.sorted.merging.under.sortedness.

Example types_collection_all_delivers_list_sort_merge
  : forall (A : Type), (A -> A -> Bool) -> List A -> List A
  := @List.sort.merge.under.

Example types_collection_all_delivers_list_sort_merge_step
  : forall (A : Type), (A -> A -> Bool) -> List A -> List (List A) -> List (List A)
  := @List.sort.merge.step.under.

Example types_collection_all_computes_list_sort_merge_step
  : List.sort.merge.step (1%n0 :: [])%list ((2%n0 :: []) :: [])%list
    = ([] :: (1%n0 :: 2%n0 :: []) :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_list_sorting_merge_step_membership
  : forall (A : Type) (ordering : A -> A -> Bool) (s : List (List A)) (l : List A) (b : A),
      List.Proposition.BelongsTo b (List.fold.right (List.sorted.merge.under ordering) List.Nil
          (List.sort.merge.step.under ordering l s))
      <-> List.Proposition.BelongsTo b l
          \/ List.Proposition.BelongsTo b (List.fold.right (List.sorted.merge.under ordering) List.Nil s)
  := @List.Law.sorting.merge.step.under.membership.

Example types_collection_all_delivers_list_sorting_merge_step_length
  : forall (A : Type) (ordering : A -> A -> Bool) (s : List (List A)) (l : List A),
      List.length
        (List.fold.right (List.sorted.merge.under ordering) List.Nil (List.sort.merge.step.under ordering l s))
      = (List.length l
        + List.length (List.fold.right (List.sorted.merge.under ordering) List.Nil s))%nat0_fast
  := @List.Law.sorting.merge.step.under.length.

Example types_collection_all_delivers_list_sorting_merge_step_count
  : forall (A : Type) (ordering : A -> A -> Bool) (p : A -> Bool) (s : List (List A)) (l : List A),
      List.count p
        (List.fold.right (List.sorted.merge.under ordering) List.Nil (List.sort.merge.step.under ordering l s))
      = (List.count p l
        + List.count p (List.fold.right (List.sorted.merge.under ordering) List.Nil s))%nat0_fast
  := @List.Law.sorting.merge.step.under.count.

Example types_collection_all_delivers_list_sorting_merge_step_sortedness
  : forall (A : Type) (ordering : A -> A -> Bool),
      (forall (a : A) (b : A), ordering a b = true \/ ordering b a = true) ->
      (forall (a : A) (b : A) (c : A),
        ordering a b = true -> ordering b c = true -> ordering a c = true) ->
      forall (s : List (List A)) (l : List A),
        List.Proposition.Sorted (fun (x : A) (y : A) . ordering x y = true) l -> List.Proposition.All (List.Proposition.Sorted (fun (x : A) (y : A) . ordering x y = true)) s
        -> List.Proposition.All (List.Proposition.Sorted (fun (x : A) (y : A) . ordering x y = true)) (List.sort.merge.step.under ordering l s)
  := @List.Law.sorting.merge.step.under.sortedness.

Example types_collection_all_delivers_list_sorting_merge_sortedness
  : forall (A : Type) (ordering : A -> A -> Bool),
      (forall (a : A) (b : A), ordering a b = true \/ ordering b a = true) ->
      (forall (a : A) (b : A) (c : A),
        ordering a b = true -> ordering b c = true -> ordering a c = true) ->
      forall (l : List A), List.Proposition.Sorted (fun (x : A) (y : A) . ordering x y = true) (List.sort.merge.under ordering l)
  := @List.Law.sorting.merge.under.sortedness.

Example types_collection_all_computes_list_sort_by_the_instance
  : List.sort.merge (3%n0 :: 1%n0 :: 2%n0 :: [])%list = (1%n0 :: 2%n0 :: 3%n0 :: [])%list
    /\ List.sort.insertion (3%n0 :: 1%n0 :: 2%n0 :: [])%list = (1%n0 :: 2%n0 :: 3%n0 :: [])%list
    /\ List.sorted.insert 2%n0 (1%n0 :: 3%n0 :: [])%list = (1%n0 :: 2%n0 :: 3%n0 :: [])%list
    /\ List.sorted.merge (1%n0 :: 3%n0 :: [])%list (2%n0 :: [])%list = (1%n0 :: 2%n0 :: 3%n0 :: [])%list
    /\ List.get.maximum (3%n0 :: 1%n0 :: 2%n0 :: [])%list = Some 3%n0
    /\ List.get.minimum (3%n0 :: 1%n0 :: 2%n0 :: [])%list = Some 1%n0
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _)
     \conj (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_list_sorting_merge_sortedness_by_the_instance
  : forall (l : List Nat0), List.Proposition.Sorted (Closure.Reflexive Nat0.Proposition.LessThan) (List.sort.merge l)
  := List.Law.sorting.merge.sortedness.

Example types_collection_all_delivers_tree_heap_min_merging_order_by_the_instance
  : forall (h1 : Tree.Heap Nat0) (h2 : Tree.Heap Nat0),
      Tree.Heap.Min.Proposition.Ordered h1 -> Tree.Heap.Min.Proposition.Ordered h2
      -> Tree.Heap.Min.Proposition.Ordered (Tree.Heap.Min.merge h1 h2)
  := Tree.Heap.Min.Law.merging.preservation.order.

Example types_collection_all_delivers_list_sorting_merge_forward_preservation_membership
  : forall (A : Type) (ordering : A -> A -> Bool) (a : A) (l : List A),
      List.Proposition.BelongsTo a (List.sort.merge.under ordering l) -> List.Proposition.BelongsTo a l
  := @List.Law.sorting.merge.under.forward.preservation.membership.

Example types_collection_all_delivers_list_sorting_merge_backward_preservation_membership
  : forall (A : Type) (ordering : A -> A -> Bool) (a : A) (l : List A),
      List.Proposition.BelongsTo a l -> List.Proposition.BelongsTo a (List.sort.merge.under ordering l)
  := @List.Law.sorting.merge.under.backward.preservation.membership.

Example types_collection_all_delivers_list_sorting_merge_preservation_membership
  : forall (A : Type) (ordering : A -> A -> Bool) (a : A) (l : List A),
      List.Proposition.BelongsTo a (List.sort.merge.under ordering l) <-> List.Proposition.BelongsTo a l
  := @List.Law.sorting.merge.under.preservation.membership.

Example types_collection_all_delivers_list_sorting_merge_preservation_length
  : forall (A : Type) (ordering : A -> A -> Bool) (l : List A),
      List.length (List.sort.merge.under ordering l) = List.length l
  := @List.Law.sorting.merge.under.preservation.length.

Example types_collection_all_delivers_list_sorting_merge_preservation_count
  : forall (A : Type) (ordering : A -> A -> Bool) (p : A -> Bool) (l : List A),
      List.count p (List.sort.merge.under ordering l) = List.count p l
  := @List.Law.sorting.merge.under.preservation.count.

Example types_collection_all_delivers_list_sorted_insertion_count
  : forall (A : Type) (ordering : A -> A -> Bool) (p : A -> Bool) (a : A) (l : List A),
      List.count p (List.sorted.insert.under ordering a l) = List.count p (a :: l)%list
  := @List.Law.sorted.insertion.under.count.

Example types_collection_all_delivers_list_sorting_insertion_preservation_count
  : forall (A : Type) (ordering : A -> A -> Bool) (p : A -> Bool) (l : List A),
      List.count p (List.sort.insertion.under ordering l) = List.count p l
  := @List.Law.sorting.insertion.under.preservation.count.

Example types_collection_all_computes_list_sort_merge
  : List.sort.merge
      (5%n0 :: 3%n0 :: 9%n0 :: 1%n0 :: 3%n0 :: 7%n0 :: [])%list
    = (1%n0 :: 3%n0 :: 3%n0 :: 5%n0 :: 7%n0 :: 9%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_list_fold_left
  : List.fold.left
      (\swap List.Cons) []%list (1%n0 :: 2%n0 :: 3%n0 :: [])%list
    = (3%n0 :: 2%n0 :: 1%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_list_zip_with
  : List.zip.f Nat0.add (1%n0 :: 2%n0 :: 3%n0 :: [])%list (10%n0 :: 20%n0 :: [])%list
    = (11%n0 :: 22%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_list_zipping_with_associativity
  : forall (A : Type) (f : A -> A -> A),
      (forall (a : A) (b : A) (c : A), f (f a b) c = f a (f b c)) ->
      forall (l : List A) (m : List A) (n : List A),
        List.zip.f f (List.zip.f f l m) n = List.zip.f f l (List.zip.f f m n)
  := @List.Law.zipping.f.associativity.

Example types_collection_all_delivers_list_zipping_with_left_identity
  : forall (A : Type) (f : A -> A -> A) (g : A -> A),
      (forall (a : A), f (g a) a = a) ->
      forall (l : List A), List.zip.f f (List.map g l) l = l
  := @List.Law.zipping.f.left.identity.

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
  := Monad.bind (1%n0 :: [])%list ((\pure) \compose (\increment)).

Example types_collection_all_computes_list_ap
  : ((\not) :: (\identity) :: [])%list \ap (true :: false :: [])%list
    = (false :: true :: true :: false :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_list_conversion_option_membership
  : forall (A : Type) (o : Option A) (a : A),
      List.Proposition.BelongsTo a (o \into \List[A]) <-> o = Some a
  := @List.Law.conversion.option.membership.

Example types_collection_all_computes_list_from_option
  : (Some 7%n0) \into \List[Nat0] = (7%n0 :: [])%list
    /\ (@None Nat0) \into \List[Nat0] = []%list
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_countdown_curr
  : Nat0 -> Option Nat0
  := fun (n : Nat0) .
      match n with
      | Nat0.Zero       => None
      | Nat0.Positive _ => Some n
      end.

Example types_collection_all_countdown_next
  : Nat0 -> Nat0
  := fun (n : Nat0) .
      match n with
      | Nat0.Zero                       => Nat0.Zero
      | Nat0.Positive Nat.One           => Nat0.Zero
      | Nat0.Positive (Nat.Successor m) => Nat0.Positive m
      end.

Example types_collection_all_countdown_wf
  : WF (fun (s' : Nat0) (s : Nat0) .
          forsome (a : Nat0),
            types_collection_all_countdown_curr s = Some a
            /\ types_collection_all_countdown_next s = s').
Proof.
  let R := fun (s' : Nat0) (s : Nat0) .
    forsome (a : Nat0),
      types_collection_all_countdown_curr s = Some a /\ types_collection_all_countdown_next s = s'.
  lemma zero : Accessible &R Nat0.Zero.
  {
    lemma below : forall (y : Nat0), &R y Nat0.Zero -> Accessible &R y.
    {
      intros y r.
      unfold &R in &r.
      match &r with | a e end.
      match &e with | found moved end.
      ex &found quodlibet.
    }
    ipso (Accessible.introduction &below).
  }
  lemma positive : forall (p : Nat), Accessible &R (Nat0.Positive p).
  {
    intros p.
    match &p with | One | Successor (m by IH) end by Nat.induction.
    - lemma below : forall (y : Nat0), &R y (Nat0.Positive Nat.One) -> Accessible &R y.
      {
        intros y r.
        unfold &R in &r.
        match &r with | a e end.
        match &e with | found moved end.
        simpl &moved.
        leibniz (symm &moved) in |- *.
        ipso &zero.
      }
      ipso (Accessible.introduction &below).
    - lemma below
        : forall (y : Nat0), &R y (Nat0.Positive (Nat.Successor &m)) -> Accessible &R y.
      {
        intros y r.
        unfold &R in &r.
        match &r with | a e end.
        match &e with | found moved end.
        simpl &moved.
        leibniz (symm &moved) in |- *.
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
  := {| Iterator.curr := types_collection_all_countdown_curr;
        Iterator.next := types_collection_all_countdown_next;
        Iterator.wf := types_collection_all_countdown_wf |}.

Example types_collection_all_computes_list_collect
  : List.collect (I := types_collection_all_countdown) 3%n0
    = (3%n0 :: 2%n0 :: 1%n0 :: [])%list
    /\ List.collect (I := types_collection_all_countdown) 0%n0 = []%list
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_list_conversion_iterator_exhaustion
  : forall (S : Type) (A : Type) (I : Iterator S A) (s : S),
      Iterator.curr s = None -> List.collect s = []%list
  := @List.Law.collecting.exhaustion.

Example types_collection_all_delivers_list_conversion_iterator_recurrence
  : forall (S : Type) (A : Type) (I : Iterator S A) (s : S) (a : A),
      Iterator.curr s = Some a
      -> List.collect s = (a :: List.collect (Iterator.next s))%list
  := @List.Law.collecting.recurrence.

Example types_collection_all_delivers_list_conversion_iterator_folding
  : forall (S : Type) (A : Type) (I : Iterator S A) (B : Type) (f : B -> A -> B) (z : B) (s : S),
      Iterator.fold f z s = List.fold.left f z (List.collect s)
  := @List.Law.collecting.folding.

Example types_collection_all_delivers_list_conversion_iterator_fuel_sufficiency
  : forall (S : Type) (A : Type) (I : Iterator S A) (B : Type)
      (fuel : Nat.Fast) (f : B -> A -> B) (z : B) (s : S),
      (List.length (List.collect s) < (fuel \into \Nat0.Fast))%nat0_fast
      -> Iterator.fold.avec.fuel fuel f z s = ((Iterator.fold f z s) \product None)
  := @List.Law.collecting.fuel.sufficiency.

Example types_collection_all_delivers_list_wf
  : forall (A : Type),
      WF (fun (l' : List A) (l : List A) . forsome (a : A), List.head l = Some a /\ List.pop l = l')
  := @List.wf.

Example types_collection_all_delivers_list_iterator
  : forall (A : Type), Iterator (List A) A
  := @List.iterator.

Example types_collection_all_computes_list_iterator
  : List.collect (I := List.iterator) (1%n0 :: 2%n0 :: 3%n0 :: [])%list
    = (1%n0 :: 2%n0 :: 3%n0 :: [])%list
    /\ Iterator.fold (I := List.iterator)
        (fun (acc : Nat0) (a : Nat0) . (acc + a)%n0) 0%n0 (1%n0 :: 2%n0 :: 3%n0 :: [])%list
        = 6%n0
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_list_conversion_iterator_identity
  : forall (A : Type) (l : List A), List.collect (I := List.iterator) l = l
  := @List.Law.collecting.identity.

Example types_collection_all_computes_list_iterable
  : List.collect (Iterable.seed (1%n0 :: 2%n0 :: [])%list) = (1%n0 :: 2%n0 :: [])%list
    /\ Iterator.fold
        (fun (acc : Nat0) (a : Nat0) . (acc + a)%n0) 0%n0 (Iterable.seed (1%n0 :: 2%n0 :: [])%list)
        = 3%n0
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_list_iteration_specification
  : forall (A : Type) (l : List A), List.collect (Iterable.seed l) = l
  := @List.Law.iteration.specification.

Example types_collection_all_computes_list_plus_iterable
  : List.collect (Iterable.seed (List.Plus.Cons 1%n0 (List.Plus.Singleton 2%n0)))
    = (1%n0 :: 2%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_list_plus_iteration_specification
  : forall (A : Type) (x : List+ A),
      List.collect (Iterable.seed x) = x \into \List[A]
  := @List.Plus.Law.iteration.specification.

Example types_collection_all_delivers_list_fixed_iteration_specification
  : forall (n : Nat0) (A : Type) (x : List.Fixed n A),
      List.collect (Iterable.seed x) = x \into \List[A]
  := @List.Fixed.Law.iteration.specification.

Example types_collection_all_delivers_list_folding_right_composition_over_concatenation
  : forall (A : Type) (B : Type) (f : A -> B -> B) (z : B) (l1 : List A) (l2 : List A),
      List.fold.right f z (l1 ++ l2)%list = List.fold.right f (List.fold.right f z l2) l1
  := @List.Law.folding.right.composition.over.concatenation.

Example types_collection_all_delivers_list_folding_left_composition_over_concatenation
  : forall (A : Type) (B : Type) (f : B -> A -> B) (z : B) (l1 : List A) (l2 : List A),
      List.fold.left f z (l1 ++ l2)%list = List.fold.left f (List.fold.left f z l1) l2
  := @List.Law.folding.left.composition.over.concatenation.

Example types_collection_all_delivers_list_folding_left_reversing
  : forall (A : Type) (B : Type) (f : B -> A -> B) (z : B) (l : List A),
      List.fold.left f z l = List.fold.right (\swap f) z (List.reverse l)
  := @List.Law.folding.left.reversing.

Example types_collection_all_computes_list_reverse
  : List.reverse (1%n0 :: 2%n0 :: 3%n0 :: [])%list = (3%n0 :: 2%n0 :: 1%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_list_prepend
  : List.prepend 1%n0 (2%n0 :: 3%n0 :: [])%list = (1%n0 :: 2%n0 :: 3%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_list_append
  : List.append 3%n0 (1%n0 :: 2%n0 :: [])%list = (1%n0 :: 2%n0 :: 3%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_list_reversing_case_base
  : forall (A : Type), List.reverse (@List.Nil A) = []%list
  := @List.Law.reversing.case.base.

Example types_collection_all_delivers_list_reversing_case_recurrence
  : forall (A : Type) (a : A) (l : List A), List.reverse (a :: l)%list = (List.reverse l ++ a :: [])%list
  := @List.Law.reversing.case.recurrence.

Example types_collection_all_delivers_list_reversing_accumulator_generality
  : forall (A : Type) (k : List A) (l : List A),
      List.fold.left (\swap List.Cons) k l = (List.reverse l ++ k)%list
  := @List.Law.reversing.accumulator.generality.

Example types_collection_all_computes_list_map
  : List.map Nat0.increment (1%n0 :: 2%n0 :: 3%n0 :: [])%list = (2%n0 :: 3%n0 :: 4%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_list_mapping_case_base
  : forall (A : Type) (B : Type) (f : A -> B), Functor.map f []%list = []%list
  := @List.Law.mapping.case.base.

Example types_collection_all_delivers_list_mapping_case_recurrence
  : forall (A : Type) (B : Type) (f : A -> B) (a : A) (l : List A),
      Functor.map f (a :: l)%list = (f a :: Functor.map f l)%list
  := @List.Law.mapping.case.recurrence.

Example types_collection_all_delivers_list_mapping_accumulator_generality
  : forall (A : Type) (B : Type) (f : A -> B) (k : List B) (l : List A),
      List.fold.left (\swap (List.Cons \compose f)) k l
      = (List.reverse (List.map f l) ++ k)%list
  := @List.Law.mapping.accumulator.generality.

Example types_collection_all_computes_list_filter
  : List.filter Nat0.test.even (1%n0 :: 2%n0 :: 3%n0 :: 4%n0 :: [])%list = (2%n0 :: 4%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_list_filtering_case_base
  : forall (A : Type) (p : A -> Bool), List.filter p []%list = []%list
  := @List.Law.filtering.case.base.

Example types_collection_all_delivers_list_filtering_case_recurrence
  : forall (A : Type) (p : A -> Bool) (a : A) (l : List A),
      List.filter p (a :: l)%list
      = match p a with
        | true  => (a :: List.filter p l)%list
        | false => List.filter p l
        end
  := @List.Law.filtering.case.recurrence.

Example types_collection_all_delivers_list_filtering_accumulator_generality
  : forall (A : Type) (p : A -> Bool) (k : List A) (l : List A),
      List.fold.left
        (fun (r : List A) (a : A) .
          match p a with
          | true  => (a :: r)%list
          | false => r
          end)
        k l
      = (List.reverse (List.filter p l) ++ k)%list
  := @List.Law.filtering.accumulator.generality.

Example types_collection_all_computes_list_fold_right
  : List.fold.right (fun (a : Nat0) (r : List Nat0) . (a :: r)%list) []%list
      (1%n0 :: 2%n0 :: 3%n0 :: [])%list
    = (1%n0 :: 2%n0 :: 3%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_list_folding_right_case_base
  : forall (A : Type) (B : Type) (f : A -> B -> B) (z : B), List.fold.right f z []%list = z
  := @List.Law.folding.right.case.base.

Example types_collection_all_delivers_list_folding_right_case_recurrence
  : forall (A : Type) (B : Type) (f : A -> B -> B) (z : B) (a : A) (l : List A),
      List.fold.right f z (a :: l)%list = f a (List.fold.right f z l)
  := @List.Law.folding.right.case.recurrence.

Example types_collection_all_delivers_list_application_case_base
  : forall (A : Type) (B : Type) (l : List A), List.ap (@List.Nil (A -> B)) l = []%list
  := @List.Law.application.case.base.

Example types_collection_all_delivers_list_application_case_recurrence
  : forall (A : Type) (B : Type) (f : A -> B) (fs : List (A -> B)) (l : List A),
      List.ap (f :: fs)%list l = (List.map f l ++ List.ap fs l)%list
  := @List.Law.application.case.recurrence.

Example types_collection_all_delivers_list_binding_case_base
  : forall (A : Type) (B : Type) (f : A -> List B), ([]%list \bind f) = []%list
  := @List.Law.binding.case.base.

Example types_collection_all_delivers_list_binding_case_recurrence
  : forall (A : Type) (B : Type) (a : A) (l : List A) (f : A -> List B),
      ((a :: l)%list \bind f) = (f a ++ (l \bind f))%list
  := @List.Law.binding.case.recurrence.

Example types_collection_all_delivers_list_partition_case_base
  : forall (A : Type) (p : A -> Bool), List.partition p []%list = ([]%list \product []%list)
  := @List.Law.partition.case.base.

Example types_collection_all_delivers_list_partition_case_recurrence
  : forall (A : Type) (p : A -> Bool) (a : A) (l : List A),
      List.partition p (a :: l)%list
      = match List.partition p l with
        | (yes \product no) =>
            match p a with
            | true  => ((a :: yes)%list \product no)
            | false => (yes \product (a :: no)%list)
            end
        end
  := @List.Law.partition.case.recurrence.

Example types_collection_all_delivers_list_counting_case_base
  : forall (A : Type) (p : A -> Bool), List.count p []%list = Nat0.Fast.Zero
  := @List.Law.counting.case.base.

Example types_collection_all_delivers_list_counting_case_recurrence
  : forall (A : Type) (p : A -> Bool) (a : A) (l : List A),
      List.count p (a :: l)%list
      = match p a with
        | true  => \increment (List.count p l)
        | false => List.count p l
        end
  := @List.Law.counting.case.recurrence.

Example types_collection_all_delivers_list_counting_accumulator_generality
  : forall (A : Type) (p : A -> Bool) (k : Nat0.Fast) (l : List A),
      List.fold.left
        (fun (k : Nat0.Fast) (a : A) .
          match p a with
          | true  => \increment k
          | false => k
          end)
        k l
      = (List.count p l + k)%nat0_fast
  := @List.Law.counting.accumulator.generality.

Example types_collection_all_delivers_list_sorting_insertion_by_case_base
  : forall (A : Type) (ordering : A -> A -> Bool),
      List.sort.insertion.under ordering []%list = []%list
  := @List.Law.sorting.insertion.under.case.base.

Example types_collection_all_delivers_list_sorting_insertion_by_case_recurrence
  : forall (A : Type) (ordering : A -> A -> Bool) (a : A) (l : List A),
      List.sort.insertion.under ordering (a :: l)%list
      = List.sorted.insert.under ordering a (List.sort.insertion.under ordering l)
  := @List.Law.sorting.insertion.under.case.recurrence.

Example types_collection_all_delivers_list_sorted_deduplication_case_base
  : forall (A : Type) (E : Comparable A), List.sorted.deduplicate (@List.Nil A) = []%list
  := @List.Law.sorted.deduplication.case.base.

Example types_collection_all_delivers_list_sorted_deduplication_case_recurrence
  : forall (A : Type) (E : Comparable A) (a : A) (l : List A),
      List.sorted.deduplicate (a :: l)%list
      = match l with
        | List.Nil => (a :: [])%list
        | List.Cons b _ =>
            match a == b with
            | true  => List.sorted.deduplicate l
            | false => (a :: List.sorted.deduplicate l)%list
            end
        end
  := @List.Law.sorted.deduplication.case.recurrence.

Example types_collection_all_delivers_list_get_maximum_by_case_base
  : forall (A : Type) (ordering : A -> A -> Bool), List.get.maximum.under ordering []%list = None
  := @List.Law.getting.maximum.under.case.base.

Example types_collection_all_delivers_list_get_maximum_by_case_recurrence
  : forall (A : Type) (ordering : A -> A -> Bool) (a : A) (l : List A),
      List.get.maximum.under ordering (a :: l)%list
      = match List.get.maximum.under ordering l with
        | None   => Some a
        | Some m =>
            match ordering a m with
            | true  => Some m
            | false => Some a
            end
        end
  := @List.Law.getting.maximum.under.case.recurrence.

Example types_collection_all_delivers_list_get_minimum_by_case_base
  : forall (A : Type) (ordering : A -> A -> Bool), List.get.minimum.under ordering []%list = None
  := @List.Law.getting.minimum.under.case.base.

Example types_collection_all_delivers_list_get_minimum_by_case_recurrence
  : forall (A : Type) (ordering : A -> A -> Bool) (a : A) (l : List A),
      List.get.minimum.under ordering (a :: l)%list
      = match List.get.minimum.under ordering l with
        | None   => Some a
        | Some m =>
            match ordering a m with
            | true  => Some a
            | false => Some m
            end
        end
  := @List.Law.getting.minimum.under.case.recurrence.

Example types_collection_all_delivers_list_folding_left_map_case_base
  : forall (X : Type) (A : Type) (plus : A -> A -> A) (zero : A) (g : X -> A),
      List.fold.left.map plus zero g []%list = zero
  := @List.Law.folding.left.map.case.base.

Example types_collection_all_delivers_list_folding_left_map_case_recurrence
  : forall (X : Type) (A : Type) (plus : A -> A -> A) (zero : A) (M : Monoid plus zero)
      (g : X -> A) (x : X) (l : List X),
      List.fold.left.map plus zero g (x :: l)%list = plus (g x) (List.fold.left.map plus zero g l)
  := @List.Law.folding.left.map.case.recurrence.

Example types_collection_all_delivers_list_zipping_case_base_left
  : forall (A : Type) (B : Type) (l2 : List B), List.zip (@List.Nil A) l2 = []%list
  := @List.Law.zipping.case.base.left.

Example types_collection_all_delivers_list_zipping_case_base_right
  : forall (A : Type) (B : Type) (l1 : List A), List.zip l1 (@List.Nil B) = []%list
  := @List.Law.zipping.case.base.right.

Example types_collection_all_delivers_list_zipping_case_recurrence
  : forall (A : Type) (B : Type) (a : A) (b : B) (l1 : List A) (l2 : List B),
      List.zip (a :: l1)%list (b :: l2)%list = ((a \product b) :: List.zip l1 l2)%list
  := @List.Law.zipping.case.recurrence.

Example types_collection_all_delivers_list_zipping_with_case_base_left
  : forall (A : Type) (B : Type) (C : Type) (f : A -> B -> C) (l2 : List B),
      List.zip.f f []%list l2 = []%list
  := @List.Law.zipping.f.case.base.left.

Example types_collection_all_delivers_list_zipping_with_case_base_right
  : forall (A : Type) (B : Type) (C : Type) (f : A -> B -> C) (l1 : List A),
      List.zip.f f l1 []%list = []%list
  := @List.Law.zipping.f.case.base.right.

Example types_collection_all_delivers_list_zipping_with_case_recurrence
  : forall (A : Type) (B : Type) (C : Type) (f : A -> B -> C) (a : A) (b : B) (l1 : List A)
      (l2 : List B),
      List.zip.f f (a :: l1)%list (b :: l2)%list = (f a b :: List.zip.f f l1 l2)%list
  := @List.Law.zipping.f.case.recurrence.

Example types_collection_all_delivers_list_taking_case_base_left
  : forall (A : Type) (l : List A), List.take Nat0.Fast.Zero l = []%list
  := @List.Law.taking.case.base.left.

Example types_collection_all_delivers_list_taking_case_base_right
  : forall (A : Type) (n : Nat0.Fast), List.take n (@List.Nil A) = []%list
  := @List.Law.taking.case.base.right.

Example types_collection_all_delivers_list_taking_case_recurrence
  : forall (A : Type) (p : Nat.Fast) (a : A) (l : List A),
      List.take (Nat0.Fast.Positive p) (a :: l)%list
      = (a :: List.take (Nat0.Fast.sub.saturating (Nat0.Fast.Positive p) 1%nat0_fast) l)%list
  := @List.Law.taking.case.recurrence.

Example types_collection_all_computes_list_take_while
  : List.take.while Nat0.test.even (2%n0 :: 4%n0 :: 5%n0 :: 6%n0 :: [])%list = (2%n0 :: 4%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_list_take_while_none
  : List.take.while Nat0.test.even (1%n0 :: 2%n0 :: [])%list = []%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_list_taking_while_case_base
  : forall (A : Type) (p : A -> Bool), List.take.while p (@List.Nil A) = []%list
  := @List.Law.taking.while.case.base.

Example types_collection_all_delivers_list_taking_while_case_recurrence
  : forall (A : Type) (p : A -> Bool) (a : A) (l : List A),
      List.take.while p (a :: l)%list
      = match p a with
        | true  => (a :: List.take.while p l)%list
        | false => []%list
        end
  := @List.Law.taking.while.case.recurrence.

Example types_collection_all_delivers_list_taking_while_concatenation
  : forall (A : Type) (p : A -> Bool) (l : List A),
      (List.take.while p l ++ List.drop.while p l)%list = l
  := @List.Law.taking.while.concatenation.

Example types_collection_all_delivers_list_taking_while_prefix
  : forall (A : Type) (p : A -> Bool) (l : List A),
      forsome (q : List A), l = (List.take.while p l ++ q)%list
  := @List.Law.taking.while.prefix.

Example types_collection_all_delivers_list_repeating_case_base
  : forall (A : Type) (a : A), List.repeat Nat0.Fast.Zero a = []%list
  := @List.Law.repeating.case.base.

Example types_collection_all_delivers_list_repeating_nat_case_base
  : forall (A : Type) (a : A), List.repeat.nat Nat.One a = (a :: [])%list
  := @List.Law.repeating.nat.case.base.

Example types_collection_all_delivers_list_repeating_nat_case_recurrence
  : forall (A : Type) (k : Nat) (a : A),
      List.repeat.nat (Nat.Successor k) a = (a :: List.repeat.nat k a)%list
  := @List.Law.repeating.nat.case.recurrence.

Example types_collection_all_delivers_list_sorted_insertion_by_case_base
  : forall (A : Type) (ordering : A -> A -> Bool) (a : A),
      List.sorted.insert.under ordering a []%list = (a :: [])%list
  := @List.Law.sorted.insertion.under.case.base.

Example types_collection_all_delivers_list_sorted_insertion_by_case_recurrence
  : forall (A : Type) (ordering : A -> A -> Bool) (a : A) (b : A) (l : List A),
      List.sorted.insert.under ordering a (b :: l)%list
      = match ordering a b with
        | true  => (a :: b :: l)%list
        | false => (b :: List.sorted.insert.under ordering a l)%list
        end
  := @List.Law.sorted.insertion.under.case.recurrence.

Example types_collection_all_delivers_list_sorted_merging_by_case_base_left
  : forall (A : Type) (ordering : A -> A -> Bool) (l2 : List A),
      List.sorted.merge.under ordering []%list l2 = l2
  := @List.Law.sorted.merging.under.case.base.left.

Example types_collection_all_delivers_list_sorted_merging_by_case_base_right
  : forall (A : Type) (ordering : A -> A -> Bool) (l1 : List A),
      List.sorted.merge.under ordering l1 []%list = l1
  := @List.Law.sorted.merging.under.case.base.right.

Example types_collection_all_delivers_list_sorted_merging_by_case_recurrence
  : forall (A : Type) (ordering : A -> A -> Bool) (a : A) (b : A) (l1 : List A) (l2 : List A),
      List.sorted.merge.under ordering (a :: l1)%list (b :: l2)%list
      = match ordering a b with
        | true  => (a :: List.sorted.merge.under ordering l1 (b :: l2))%list
        | false => (b :: List.sorted.merge.under ordering (a :: l1) l2)%list
        end
  := @List.Law.sorted.merging.under.case.recurrence.

Example types_collection_all_delivers_list_sorting_merge_step_by_case_base
  : forall (A : Type) (ordering : A -> A -> Bool) (l : List A),
      List.sort.merge.step.under ordering l []%list = (l :: [])%list
  := @List.Law.sorting.merge.step.under.case.base.

Example types_collection_all_delivers_list_sorting_merge_step_by_case_recurrence
  : forall (A : Type) (ordering : A -> A -> Bool) (l : List A) (m : List A) (s : List (List A)),
      List.sort.merge.step.under ordering l (m :: s)%list
      = match m with
        | List.Nil => (l :: s)%list
        | List.Cons _ _ => ([] :: List.sort.merge.step.under ordering (List.sorted.merge.under ordering l m) s)%list
        end
  := @List.Law.sorting.merge.step.under.case.recurrence.

Example types_collection_all_delivers_list_sorted_insert_if_absent_case_base
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (a : A),
      List.sorted.insert_if_absent a []%list = (a :: [])%list
  := @List.Law.sorted.insert_if_absent.case.base.

Example types_collection_all_delivers_list_sorted_insert_if_absent_case_recurrence
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (a : A) (b : A)
      (l : List A),
      List.sorted.insert_if_absent a (b :: l)%list
      = match a <=> b with
        | Comparison.Less    => (a :: b :: l)%list
        | Comparison.Equal   => (b :: l)%list
        | Comparison.Greater => (b :: List.sorted.insert_if_absent a l)%list
        end
  := @List.Law.sorted.insert_if_absent.case.recurrence.

Example types_collection_all_delivers_list_sorted_removing_case_base
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (a : A),
      List.sorted.remove a []%list = []%list
  := @List.Law.sorted.removing.case.base.

Example types_collection_all_delivers_list_sorted_removing_case_recurrence
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (a : A) (b : A)
      (l : List A),
      List.sorted.remove a (b :: l)%list
      = match a <=> b with
        | Comparison.Less    => (b :: l)%list
        | Comparison.Equal   => l
        | Comparison.Greater => (b :: List.sorted.remove a l)%list
        end
  := @List.Law.sorted.removing.case.recurrence.

Example types_collection_all_delivers_list_sorted_union_case_base_left
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (m : List A),
      List.sorted.union []%list m = m
  := @List.Law.sorted.union.case.base.left.

Example types_collection_all_delivers_list_sorted_union_case_base_right
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (l : List A),
      List.sorted.union l []%list = l
  := @List.Law.sorted.union.case.base.right.

Example types_collection_all_delivers_list_sorted_union_case_recurrence
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (a : A) (b : A)
      (l : List A) (m : List A),
      List.sorted.union (a :: l)%list (b :: m)%list
      = match a <=> b with
        | Comparison.Less    => (a :: List.sorted.union l (b :: m))%list
        | Comparison.Equal   => (a :: List.sorted.union l m)%list
        | Comparison.Greater => (b :: List.sorted.union (a :: l) m)%list
        end
  := @List.Law.sorted.union.case.recurrence.

Example types_collection_all_delivers_list_sorted_intersection_case_base_left
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (m : List A),
      List.sorted.intersection []%list m = []%list
  := @List.Law.sorted.intersection.case.base.left.

Example types_collection_all_delivers_list_sorted_intersection_case_base_right
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (l : List A),
      List.sorted.intersection l []%list = []%list
  := @List.Law.sorted.intersection.case.base.right.

Example types_collection_all_delivers_list_sorted_intersection_case_recurrence
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (a : A) (b : A)
      (l : List A) (m : List A),
      List.sorted.intersection (a :: l)%list (b :: m)%list
      = match a <=> b with
        | Comparison.Less    => List.sorted.intersection l (b :: m)%list
        | Comparison.Equal   => (a :: List.sorted.intersection l m)%list
        | Comparison.Greater => List.sorted.intersection (a :: l)%list m
        end
  := @List.Law.sorted.intersection.case.recurrence.

Example types_collection_all_delivers_list_sorted_difference_case_base_left
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (m : List A),
      List.sorted.difference []%list m = []%list
  := @List.Law.sorted.difference.case.base.left.

Example types_collection_all_delivers_list_sorted_difference_case_base_right
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (l : List A),
      List.sorted.difference l []%list = l
  := @List.Law.sorted.difference.case.base.right.

Example types_collection_all_delivers_list_sorted_difference_case_recurrence
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (a : A) (b : A)
      (l : List A) (m : List A),
      List.sorted.difference (a :: l)%list (b :: m)%list
      = match a <=> b with
        | Comparison.Less    => (a :: List.sorted.difference l (b :: m))%list
        | Comparison.Equal   => List.sorted.difference l m
        | Comparison.Greater => List.sorted.difference (a :: l)%list m
        end
  := @List.Law.sorted.difference.case.recurrence.

Example types_collection_all_computes_list_plus_in_linear_passes
  : List.Plus.reverse (List.Plus.Cons 1%n0 (List.Plus.Cons 2%n0 (List.Plus.Singleton 3%n0)))
      = List.Plus.Cons 3%n0 (List.Plus.Cons 2%n0 (List.Plus.Singleton 1%n0))
    /\ (List.Plus.Cons 1%n0 (List.Plus.Singleton 2%n0)) \into \List[Nat0]
      = (1%n0 :: 2%n0 :: [])%list
    /\ List.Plus.length (List.Plus.Cons 1%n0 (List.Plus.Singleton 2%n0)) = 2%nat_fast_decimal
    /\ List.Plus.get.maximum.under Nat0.less_than
         (List.Plus.Cons 2%n0 (List.Plus.Cons 5%n0 (List.Plus.Singleton 3%n0))) = 5%n0
    /\ List.Plus.get.minimum.under Nat0.less_than
         (List.Plus.Cons 2%n0 (List.Plus.Cons 5%n0 (List.Plus.Singleton 3%n0))) = 2%n0
  := Conjunction.introduction (Identity.reflexivity _) (Conjunction.introduction (Identity.reflexivity _) (Conjunction.introduction (Identity.reflexivity _)
       (Conjunction.introduction (Identity.reflexivity _) (Identity.reflexivity _)))).

Example types_collection_all_delivers_list_plus_case_recurrence_laws
  : (forall (A : Type) (a : A) (x : List+ A) (y : List+ A),
       List.Plus.concat (List.Plus.Cons a x) y = List.Plus.Cons a (List.Plus.concat x y))
    /\ (forall (A : Type) (B : Type) (f : A -> B) (a : A) (x : List+ A),
       Functor.map f (List.Plus.Cons a x) = List.Plus.Cons (f a) (Functor.map f x))
    /\ (forall (A : Type) (a : A) (x : List+ A),
       (List.Plus.Cons a x) \into \List[A] = (a :: (x \into \List[A]))%list)
  := Conjunction.introduction (@List.Plus.Law.concatenation.case.recurrence)
       (Conjunction.introduction (@List.Plus.Law.mapping.case.recurrence) (@List.Plus.Law.conversion.into.list.case.recurrence)).

Example types_collection_all_delivers_list_counting_repeating
  : forall (A : Type) (p : A -> Bool) (n : Nat0.Fast) (a : A),
      List.count p (List.repeat n a) = Support.iverson Nat0.Fast.Zero n (p a)
  := @List.Law.counting.repeating.

Example types_collection_all_delivers_list_counting_additivity_over_concatenation
  : forall (A : Type) (p : A -> Bool) (l1 : List A) (l2 : List A),
      List.count p (l1 ++ l2)%list = (List.count p l1 + List.count p l2)%nat0_fast
  := @List.Law.counting.additivity.over.concatenation.

Example types_collection_all_computes_tree_bst_insert
  : Tree.Bst.insert 3%n0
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
  : Tree.Bst.insert 5%n0 (Tree.Binary.Node Tree.Binary.Leaf 5%n0 Tree.Binary.Leaf)
    = Tree.Binary.Node Tree.Binary.Leaf 5%n0 Tree.Binary.Leaf
  := Identity.reflexivity _.

Example types_collection_all_computes_tree_bst_insert_in_order
  : (Tree.Bst.insert 3%n0
      (Tree.Bst.insert 8%n0 (Tree.Bst.insert 5%n0 Tree.Binary.Leaf))) \into \List[Nat0]
    = (3%n0 :: 5%n0 :: 8%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_tree_bst_insertion_all
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R),
      forall (P : A -> Prop) (a : A) (t : Tree.Binary A),
        Tree.Binary.Proposition.All P (Tree.Bst.insert a t) <-> P a /\ Tree.Binary.Proposition.All P t
  := @Tree.Bst.Law.insertion.all.

Example types_collection_all_delivers_tree_bst_insertion_membership
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R),
      forall (a : A) (b : A) (t : Tree.Binary A),
        Tree.Binary.Proposition.BelongsTo b (Tree.Bst.insert a t) <-> b = a \/ Tree.Binary.Proposition.BelongsTo b t
  := @Tree.Bst.Law.insertion.membership.

Example types_collection_all_delivers_tree_bst_insertion_preservation
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R),
      forall (a : A) (t : Tree.Binary A),
        Tree.Bst.Proposition.Ordered R t -> Tree.Bst.Proposition.Ordered R (Tree.Bst.insert a t)
  := @Tree.Bst.Law.insertion.preservation.

Example types_collection_all_delivers_product
  : forall (A : Type) (a : A) (l : List A), A
  := fun (A : Type) (a : A) (l : List A) . \pi_1 (a \product l).

Example types_collection_all_delivers_tree_binary_quantification_all_monotonicity
  : forall (A : Type) (P : A -> Prop) (Q : A -> Prop) (t : Tree.Binary A),
      (forall (a : A), P a -> Q a) -> Tree.Binary.Proposition.All P t -> Tree.Binary.Proposition.All Q t
  := @Tree.Binary.Law.quantification.all.monotonicity.

Example types_collection_all_computes_tree_bst_remove_minimum
  : Tree.Bst.remove.minimum
      (Tree.Binary.Node
        (Tree.Binary.Node Tree.Binary.Leaf 2%n0 Tree.Binary.Leaf)
        5%n0
        (Tree.Binary.Node Tree.Binary.Leaf 8%n0 Tree.Binary.Leaf))
    = Tree.Binary.Node
        Tree.Binary.Leaf
        5%n0
        (Tree.Binary.Node Tree.Binary.Leaf 8%n0 Tree.Binary.Leaf)
    /\ Tree.Bst.remove.maximum
      (Tree.Binary.Node
        (Tree.Binary.Node Tree.Binary.Leaf 2%n0 Tree.Binary.Leaf)
        5%n0
        (Tree.Binary.Node Tree.Binary.Leaf 8%n0 Tree.Binary.Leaf))
    = Tree.Binary.Node
        (Tree.Binary.Node Tree.Binary.Leaf 2%n0 Tree.Binary.Leaf)
        5%n0
        Tree.Binary.Leaf
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_tree_bst_remove_root
  : Tree.Bst.remove 5%n0
      (Tree.Binary.Node
        (Tree.Binary.Node Tree.Binary.Leaf 2%n0 Tree.Binary.Leaf)
        5%n0
        (Tree.Binary.Node Tree.Binary.Leaf 8%n0 Tree.Binary.Leaf))
    = Tree.Binary.Node (Tree.Binary.Node Tree.Binary.Leaf 2%n0 Tree.Binary.Leaf) 8%n0
      Tree.Binary.Leaf
  := Identity.reflexivity _.

Example types_collection_all_computes_tree_bst_remove_absent
  : Tree.Bst.remove 9%n0 (Tree.Binary.Node Tree.Binary.Leaf 5%n0 Tree.Binary.Leaf)
    = Tree.Binary.Node Tree.Binary.Leaf 5%n0 Tree.Binary.Leaf
  := Identity.reflexivity _.

Example types_collection_all_computes_tree_bst_remove_in_order
  : (Tree.Bst.remove 5%n0
      (Tree.Bst.insert 3%n0
        (Tree.Bst.insert 8%n0 (Tree.Bst.insert 5%n0 Tree.Binary.Leaf)))) \into \List[Nat0]
    = (3%n0 :: 8%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_tree_bst_removing_minimum_membership
  : forall (A : Type) (t : Tree.Binary A) (m : A),
      Tree.Bst.get.minimum t = Some m ->
      forall (b : A), Tree.Binary.Proposition.BelongsTo b t <-> b = m \/ Tree.Binary.Proposition.BelongsTo b (Tree.Bst.remove.minimum t)
  := @Tree.Bst.Law.removing.minimum.membership.

Example types_collection_all_delivers_tree_bst_removing_maximum_membership
  : forall (A : Type) (t : Tree.Binary A) (m : A),
      Tree.Bst.get.maximum t = Some m ->
      forall (b : A), Tree.Binary.Proposition.BelongsTo b t <-> b = m \/ Tree.Binary.Proposition.BelongsTo b (Tree.Bst.remove.maximum t)
  := @Tree.Bst.Law.removing.maximum.membership.

Example types_collection_all_delivers_tree_bst_removing_minimum_minimality
  : forall (A : Type) (R : A -> A -> Prop),
      (forall (x : A) (y : A) (z : A), R x y -> R y z -> R x z) ->
      forall (t : Tree.Binary A) (m : A),
        Tree.Bst.Proposition.Ordered R t -> Tree.Bst.get.minimum t = Some m ->
        Tree.Binary.Proposition.All (fun (b : A) . R m b) (Tree.Bst.remove.minimum t)
  := @Tree.Bst.Law.removing.minimum.minimality.

Example types_collection_all_delivers_tree_bst_removing_maximum_maximality
  : forall (A : Type) (R : A -> A -> Prop),
      (forall (x : A) (y : A) (z : A), R x y -> R y z -> R x z) ->
      forall (t : Tree.Binary A) (m : A),
        Tree.Bst.Proposition.Ordered R t -> Tree.Bst.get.maximum t = Some m ->
        Tree.Binary.Proposition.All (fun (b : A) . R b m) (Tree.Bst.remove.maximum t)
  := @Tree.Bst.Law.removing.maximum.maximality.

Example types_collection_all_delivers_tree_bst_removing_minimum_preservation
  : forall (A : Type) (R : A -> A -> Prop) (t : Tree.Binary A),
      Tree.Bst.Proposition.Ordered R t -> Tree.Bst.Proposition.Ordered R (Tree.Bst.remove.minimum t)
  := @Tree.Bst.Law.removing.minimum.preservation.

Example types_collection_all_delivers_tree_bst_removing_maximum_preservation
  : forall (A : Type) (R : A -> A -> Prop) (t : Tree.Binary A),
      Tree.Bst.Proposition.Ordered R t -> Tree.Bst.Proposition.Ordered R (Tree.Bst.remove.maximum t)
  := @Tree.Bst.Law.removing.maximum.preservation.

Example types_collection_all_delivers_tree_bst_joining_membership
  : forall (A : Type) (l : Tree.Binary A) (r : Tree.Binary A) (b : A),
      Tree.Binary.Proposition.BelongsTo b (Tree.Bst.join l r)
      <-> Tree.Binary.Proposition.BelongsTo b l \/ Tree.Binary.Proposition.BelongsTo b r
  := @Tree.Bst.Law.joining.membership.

Example types_collection_all_delivers_tree_bst_joining_preservation
  : forall (A : Type) (R : A -> A -> Prop),
      (forall (x : A) (y : A) (z : A), R x y -> R y z -> R x z) ->
      forall (b : A) (l : Tree.Binary A) (r : Tree.Binary A),
        Tree.Binary.Proposition.All (fun (x : A) . R x b) l ->
        Tree.Binary.Proposition.All (fun (x : A) . R b x) r ->
        Tree.Bst.Proposition.Ordered R l -> Tree.Bst.Proposition.Ordered R r -> Tree.Bst.Proposition.Ordered R (Tree.Bst.join l r)
  := @Tree.Bst.Law.joining.preservation.

Example types_collection_all_delivers_tree_bst_removing_membership
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R),
      forall (a : A) (b : A) (t : Tree.Binary A),
        Tree.Bst.Proposition.Ordered R t ->
        (Tree.Binary.Proposition.BelongsTo b (Tree.Bst.remove a t) <-> Tree.Binary.Proposition.BelongsTo b t /\ ~ (b = a))
  := @Tree.Bst.Law.removing.membership.

Example types_collection_all_delivers_tree_bst_removing_preservation
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R),
      forall (a : A) (t : Tree.Binary A),
        Tree.Bst.Proposition.Ordered R t -> Tree.Bst.Proposition.Ordered R (Tree.Bst.remove a t)
  := @Tree.Bst.Law.removing.preservation.

Example types_collection_all_delivers_tree_avl
  : forall (A : Type) (a : A), Tree.Avl A
  := fun (A : Type) (a : A) . Tree.Avl.Node Tree.Avl.Leaf a Tree.Avl.Leaf 1%nat0_fast.

Example types_collection_all_computes_tree_avl_insert_single_rotation
  : Tree.Avl.insert 3%n0
      (Tree.Avl.insert 2%n0 (Tree.Avl.insert 1%n0 Tree.Avl.Leaf))
    = Tree.Avl.Node
        (Tree.Avl.Node Tree.Avl.Leaf 1%n0 Tree.Avl.Leaf 1%nat0_fast_decimal)
        2%n0
        (Tree.Avl.Node Tree.Avl.Leaf 3%n0 Tree.Avl.Leaf 1%nat0_fast_decimal)
        2%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_collection_all_computes_tree_avl_insert_double_rotation
  : Tree.Avl.insert 2%n0
      (Tree.Avl.insert 1%n0 (Tree.Avl.insert 3%n0 Tree.Avl.Leaf))
    = Tree.Avl.Node
        (Tree.Avl.Node Tree.Avl.Leaf 1%n0 Tree.Avl.Leaf 1%nat0_fast_decimal)
        2%n0
        (Tree.Avl.Node Tree.Avl.Leaf 3%n0 Tree.Avl.Leaf 1%nat0_fast_decimal)
        2%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_collection_all_computes_tree_avl_insert_sorted_height
  : Tree.Avl.height
      (Tree.Avl.insert 7%n0
        (Tree.Avl.insert 6%n0
          (Tree.Avl.insert 5%n0
            (Tree.Avl.insert 4%n0
              (Tree.Avl.insert 3%n0
                (Tree.Avl.insert 2%n0 (Tree.Avl.insert 1%n0 Tree.Avl.Leaf)))))))
    = 3%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_collection_all_computes_tree_avl_into_tree_binary
  : (Tree.Avl.Node Tree.Avl.Leaf 5%n0 Tree.Avl.Leaf 1%nat0_fast_decimal) \into Tree.Binary Nat0
    =Tree.Binary.Node Tree.Binary.Leaf 5%n0 Tree.Binary.Leaf
  := Identity.reflexivity _.

Example types_collection_all_delivers_tree_avl_construction_measurement
  : forall (A : Type) (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
      Tree.Avl.Proposition.Measured l -> Tree.Avl.Proposition.Measured r -> Tree.Avl.Proposition.Measured (Tree.Avl.node l a r)
  := @Tree.Avl.Law.construction.measurement.

Example types_collection_all_delivers_tree_avl_measurement_specification
  : forall (A : Type) (t : Tree.Avl A),
      Tree.Avl.Proposition.Measured t -> Tree.Avl.height t = Tree.Binary.height (t \into Tree.Binary A)
  := @Tree.Avl.Law.measurement.specification.

Example types_collection_all_delivers_tree_avl_rotation_right_measurement
  : forall (A : Type) (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
      Tree.Avl.Proposition.Measured l -> Tree.Avl.Proposition.Measured r -> Tree.Avl.Proposition.Measured (Tree.Avl.rotate.right l a r)
  := @Tree.Avl.Law.rotation.right.measurement.

Example types_collection_all_delivers_tree_avl_rotation_right_balance
  : forall (A : Type) (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
      Tree.Avl.Proposition.Measured l -> Tree.Avl.Proposition.Balanced l -> Tree.Avl.Proposition.Balanced r ->
      Tree.Avl.height l = (\increment (\increment (Tree.Avl.height r)))%nat0_fast
        -> Tree.Avl.Proposition.Balanced (Tree.Avl.rotate.right l a r)
  := @Tree.Avl.Law.rotation.right.balance.

Example types_collection_all_delivers_tree_avl_rotation_right_growth
  : forall (A : Type) (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
      Tree.Avl.Proposition.Measured l
        -> Tree.Avl.Proposition.Balanced l
        -> Tree.Avl.height l = (\increment (\increment (Tree.Avl.height r)))%nat0_fast ->
      Tree.Avl.height (Tree.Avl.rotate.right l a r) = Tree.Avl.height l
      \/ Tree.Avl.height (Tree.Avl.rotate.right l a r) = (\increment (Tree.Avl.height l))%nat0_fast
  := @Tree.Avl.Law.rotation.right.growth.

Example types_collection_all_delivers_tree_avl_rotation_left_measurement
  : forall (A : Type) (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
      Tree.Avl.Proposition.Measured l -> Tree.Avl.Proposition.Measured r -> Tree.Avl.Proposition.Measured (Tree.Avl.rotate.left l a r)
  := @Tree.Avl.Law.rotation.left.measurement.

Example types_collection_all_delivers_tree_avl_rotation_left_balance
  : forall (A : Type) (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
      Tree.Avl.Proposition.Measured r -> Tree.Avl.Proposition.Balanced l -> Tree.Avl.Proposition.Balanced r ->
      Tree.Avl.height r = (\increment (\increment (Tree.Avl.height l)))%nat0_fast
        -> Tree.Avl.Proposition.Balanced (Tree.Avl.rotate.left l a r)
  := @Tree.Avl.Law.rotation.left.balance.

Example types_collection_all_delivers_tree_avl_rotation_left_growth
  : forall (A : Type) (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
      Tree.Avl.Proposition.Measured r
        -> Tree.Avl.Proposition.Balanced r
        -> Tree.Avl.height r = (\increment (\increment (Tree.Avl.height l)))%nat0_fast ->
      Tree.Avl.height (Tree.Avl.rotate.left l a r) = Tree.Avl.height r
      \/ Tree.Avl.height (Tree.Avl.rotate.left l a r) = (\increment (Tree.Avl.height r))%nat0_fast
  := @Tree.Avl.Law.rotation.left.growth.

Example types_collection_all_delivers_tree_avl_balancing_measurement
  : forall (A : Type) (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
      Tree.Avl.Proposition.Measured l -> Tree.Avl.Proposition.Measured r -> Tree.Avl.Proposition.Measured (Tree.Avl.balance l a r)
  := @Tree.Avl.Law.balancing.measurement.

Example types_collection_all_delivers_tree_avl_balancing_balance
  : forall (A : Type) (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
      Tree.Avl.Proposition.Measured l -> Tree.Avl.Proposition.Measured r -> Tree.Avl.Proposition.Balanced l -> Tree.Avl.Proposition.Balanced r ->
      Tree.Avl.height l = Tree.Avl.height r
        \/ Tree.Avl.height l = (\increment (Tree.Avl.height r))%nat0_fast
        \/ Tree.Avl.height r = (\increment (Tree.Avl.height l))%nat0_fast
        \/ Tree.Avl.height l = (\increment (\increment (Tree.Avl.height r)))%nat0_fast
        \/ Tree.Avl.height r = (\increment (\increment (Tree.Avl.height l)))%nat0_fast ->
      Tree.Avl.Proposition.Balanced (Tree.Avl.balance l a r)
  := @Tree.Avl.Law.balancing.balance.

Example types_collection_all_delivers_tree_avl_insertion_preservation_measurement
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (a : A)
        (t : Tree.Avl A),
      Tree.Avl.Proposition.Measured t -> Tree.Avl.Proposition.Measured (Tree.Avl.insert a t)
  := @Tree.Avl.Law.insertion.preservation.measurement.

Example types_collection_all_delivers_tree_avl_insertion_preservation_balance
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (a : A)
        (t : Tree.Avl A),
      Tree.Avl.Proposition.Measured t -> Tree.Avl.Proposition.Balanced t -> Tree.Avl.Proposition.Balanced (Tree.Avl.insert a t)
  := @Tree.Avl.Law.insertion.preservation.balance.

Example types_collection_all_delivers_tree_avl_insertion_growth
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (a : A)
        (t : Tree.Avl A),
      Tree.Avl.Proposition.Measured t -> Tree.Avl.Proposition.Balanced t ->
      Tree.Avl.height (Tree.Avl.insert a t) = Tree.Avl.height t
      \/ Tree.Avl.height (Tree.Avl.insert a t) = (\increment (Tree.Avl.height t))%nat0_fast
  := @Tree.Avl.Law.insertion.growth.

Example types_collection_all_delivers_tree_avl_ordered
  : forall (A : Type) (R : A -> A -> Prop) (t : Tree.Avl A), Prop
  := fun (A : Type) (R : A -> A -> Prop) (t : Tree.Avl A) . Tree.Avl.Proposition.Ordered R t.

Example types_collection_all_computes_tree_avl_belongs_to
  : Tree.Avl.belongs_to 3%n0
      (Tree.Avl.insert 3%n0
        (Tree.Avl.insert 2%n0 (Tree.Avl.insert 1%n0 Tree.Avl.Leaf)))
    = true
    /\ Tree.Avl.belongs_to 4%n0
        (Tree.Avl.insert 3%n0
          (Tree.Avl.insert 2%n0 (Tree.Avl.insert 1%n0 Tree.Avl.Leaf)))
        = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_tree_avl_insert_in_order
  : ((Tree.Avl.insert 1%n0
        (Tree.Avl.insert 3%n0 (Tree.Avl.insert 2%n0 Tree.Avl.Leaf))) \into Tree.Binary Nat0)
      \into \List[Nat0]
    = (1%n0 :: 2%n0 :: 3%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_tree_avl_search_specification
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R),
      forall (a : A) (t : Tree.Avl A),
        Tree.Avl.Proposition.Ordered R t ->
        (Tree.Avl.belongs_to a t = true <-> Tree.Binary.Proposition.BelongsTo a (t \into Tree.Binary A))
  := @Tree.Avl.Law.search.specification.

Example types_collection_all_delivers_tree_avl_rotation_right_membership
  : forall (A : Type) (l : Tree.Avl A) (a : A) (r : Tree.Avl A) (b : A),
      Tree.Binary.Proposition.BelongsTo b ((Tree.Avl.rotate.right l a r) \into Tree.Binary A)
      <-> Tree.Binary.Proposition.BelongsTo b ((Tree.Avl.node l a r) \into Tree.Binary A)
  := @Tree.Avl.Law.rotation.right.membership.

Example types_collection_all_delivers_tree_avl_rotation_right_order
  : forall (A : Type) (R : A -> A -> Prop),
      (forall (x : A) (y : A) (z : A), R x y -> R y z -> R x z) ->
      forall (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
        Tree.Avl.Proposition.Ordered R (Tree.Avl.node l a r) -> Tree.Avl.Proposition.Ordered R (Tree.Avl.rotate.right l a r)
  := @Tree.Avl.Law.rotation.right.order.

Example types_collection_all_delivers_tree_avl_rotation_left_membership
  : forall (A : Type) (l : Tree.Avl A) (a : A) (r : Tree.Avl A) (b : A),
      Tree.Binary.Proposition.BelongsTo b ((Tree.Avl.rotate.left l a r) \into Tree.Binary A)
      <-> Tree.Binary.Proposition.BelongsTo b ((Tree.Avl.node l a r) \into Tree.Binary A)
  := @Tree.Avl.Law.rotation.left.membership.

Example types_collection_all_delivers_tree_avl_rotation_left_order
  : forall (A : Type) (R : A -> A -> Prop),
      (forall (x : A) (y : A) (z : A), R x y -> R y z -> R x z) ->
      forall (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
        Tree.Avl.Proposition.Ordered R (Tree.Avl.node l a r) -> Tree.Avl.Proposition.Ordered R (Tree.Avl.rotate.left l a r)
  := @Tree.Avl.Law.rotation.left.order.

Example types_collection_all_delivers_tree_avl_balancing_membership
  : forall (A : Type) (l : Tree.Avl A) (a : A) (r : Tree.Avl A) (b : A),
      Tree.Binary.Proposition.BelongsTo b ((Tree.Avl.balance l a r) \into Tree.Binary A)
      <-> Tree.Binary.Proposition.BelongsTo b ((Tree.Avl.node l a r) \into Tree.Binary A)
  := @Tree.Avl.Law.balancing.membership.

Example types_collection_all_delivers_tree_avl_balancing_order
  : forall (A : Type) (R : A -> A -> Prop),
      (forall (x : A) (y : A) (z : A), R x y -> R y z -> R x z) ->
      forall (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
        Tree.Avl.Proposition.Ordered R (Tree.Avl.node l a r) -> Tree.Avl.Proposition.Ordered R (Tree.Avl.balance l a r)
  := @Tree.Avl.Law.balancing.order.

Example types_collection_all_delivers_tree_avl_insertion_membership
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R),
      forall (a : A) (b : A) (t : Tree.Avl A),
        Tree.Binary.Proposition.BelongsTo b ((Tree.Avl.insert a t) \into Tree.Binary A)
        <-> b = a \/ Tree.Binary.Proposition.BelongsTo b (t \into Tree.Binary A)
  := @Tree.Avl.Law.insertion.membership.

Example types_collection_all_delivers_tree_avl_insertion_preservation_order
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R),
      forall (a : A) (t : Tree.Avl A),
        Tree.Avl.Proposition.Ordered R t -> Tree.Avl.Proposition.Ordered R (Tree.Avl.insert a t)
  := @Tree.Avl.Law.insertion.preservation.order.

Example types_collection_all_computes_tree_avl_remove_minimum
  : Tree.Avl.remove.minimum
      (Tree.Avl.insert 3%n0
        (Tree.Avl.insert 2%n0 (Tree.Avl.insert 1%n0 Tree.Avl.Leaf)))
    = Tree.Avl.Node Tree.Avl.Leaf 2%n0
        (Tree.Avl.Node Tree.Avl.Leaf 3%n0 Tree.Avl.Leaf 1%nat0_fast_decimal)
        2%nat0_fast_decimal
    /\ Tree.Avl.remove.maximum
      (Tree.Avl.insert 3%n0
        (Tree.Avl.insert 2%n0 (Tree.Avl.insert 1%n0 Tree.Avl.Leaf)))
    = Tree.Avl.Node
        (Tree.Avl.Node Tree.Avl.Leaf 1%n0 Tree.Avl.Leaf 1%nat0_fast_decimal) 2%n0 Tree.Avl.Leaf
        2%nat0_fast_decimal
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_tree_avl_remove_root
  : Tree.Avl.remove 2%n0
      (Tree.Avl.insert 3%n0
        (Tree.Avl.insert 2%n0 (Tree.Avl.insert 1%n0 Tree.Avl.Leaf)))
    = Tree.Avl.Node
        (Tree.Avl.Node Tree.Avl.Leaf 1%n0 Tree.Avl.Leaf 1%nat0_fast_decimal) 3%n0 Tree.Avl.Leaf
        2%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_collection_all_computes_tree_avl_remove_rotation
  : ((Tree.Avl.remove 2%n0
        (Tree.Avl.remove 3%n0
          (Tree.Avl.remove 1%n0
            (Tree.Avl.insert 7%n0
              (Tree.Avl.insert 6%n0
                (Tree.Avl.insert 5%n0
                  (Tree.Avl.insert 4%n0
                    (Tree.Avl.insert 3%n0
                      (Tree.Avl.insert 2%n0
                        (Tree.Avl.insert 1%n0 Tree.Avl.Leaf)))))))))) \into Tree.Binary Nat0)
      \into \List[Nat0]
    = (4%n0 :: 5%n0 :: 6%n0 :: 7%n0 :: [])%list
    /\ Tree.Avl.height
        (Tree.Avl.remove 2%n0
          (Tree.Avl.remove 3%n0
            (Tree.Avl.remove 1%n0
              (Tree.Avl.insert 7%n0
                (Tree.Avl.insert 6%n0
                  (Tree.Avl.insert 5%n0
                    (Tree.Avl.insert 4%n0
                      (Tree.Avl.insert 3%n0
                        (Tree.Avl.insert 2%n0
                          (Tree.Avl.insert 1%n0 Tree.Avl.Leaf))))))))))
        = 3%nat0_fast_decimal
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_tree_avl_removing_minimum_membership
  : forall (A : Type) (t : Tree.Avl A) (m : A),
      Tree.Avl.get.minimum t = Some m ->
      forall (b : A),
        Tree.Binary.Proposition.BelongsTo b (t \into Tree.Binary A)
        <-> b = m \/ Tree.Binary.Proposition.BelongsTo b ((Tree.Avl.remove.minimum t) \into Tree.Binary A)
  := @Tree.Avl.Law.removing.minimum.membership.

Example types_collection_all_delivers_tree_avl_removing_maximum_membership
  : forall (A : Type) (t : Tree.Avl A) (m : A),
      Tree.Avl.get.maximum t = Some m ->
      forall (b : A),
        Tree.Binary.Proposition.BelongsTo b (t \into Tree.Binary A)
        <-> b = m \/ Tree.Binary.Proposition.BelongsTo b ((Tree.Avl.remove.maximum t) \into Tree.Binary A)
  := @Tree.Avl.Law.removing.maximum.membership.

Example types_collection_all_delivers_tree_avl_removing_minimum_minimality
  : forall (A : Type) (R : A -> A -> Prop),
      (forall (x : A) (y : A) (z : A), R x y -> R y z -> R x z) ->
      forall (t : Tree.Avl A) (m : A),
        Tree.Avl.Proposition.Ordered R t -> Tree.Avl.get.minimum t = Some m ->
        Tree.Binary.Proposition.All (fun (b : A) . R m b) ((Tree.Avl.remove.minimum t) \into Tree.Binary A)
  := @Tree.Avl.Law.removing.minimum.minimality.

Example types_collection_all_delivers_tree_avl_removing_maximum_maximality
  : forall (A : Type) (R : A -> A -> Prop),
      (forall (x : A) (y : A) (z : A), R x y -> R y z -> R x z) ->
      forall (t : Tree.Avl A) (m : A),
        Tree.Avl.Proposition.Ordered R t -> Tree.Avl.get.maximum t = Some m ->
        Tree.Binary.Proposition.All (fun (b : A) . R b m) ((Tree.Avl.remove.maximum t) \into Tree.Binary A)
  := @Tree.Avl.Law.removing.maximum.maximality.

Example types_collection_all_delivers_tree_avl_removing_minimum_preservation_order
  : forall (A : Type) (R : A -> A -> Prop),
      (forall (x : A) (y : A) (z : A), R x y -> R y z -> R x z) ->
      forall (t : Tree.Avl A),
        Tree.Avl.Proposition.Ordered R t -> Tree.Avl.Proposition.Ordered R (Tree.Avl.remove.minimum t)
  := @Tree.Avl.Law.removing.minimum.preservation.order.

Example types_collection_all_delivers_tree_avl_removing_minimum_preservation_measurement
  : forall (A : Type) (t : Tree.Avl A),
      Tree.Avl.Proposition.Measured t -> Tree.Avl.Proposition.Measured (Tree.Avl.remove.minimum t)
  := @Tree.Avl.Law.removing.minimum.preservation.measurement.

Example types_collection_all_delivers_tree_avl_removing_minimum_preservation_balance
  : forall (A : Type) (t : Tree.Avl A),
      Tree.Avl.Proposition.Measured t -> Tree.Avl.Proposition.Balanced t -> Tree.Avl.Proposition.Balanced (Tree.Avl.remove.minimum t)
  := @Tree.Avl.Law.removing.minimum.preservation.balance.

Example types_collection_all_delivers_tree_avl_removing_maximum_preservation_balance
  : forall (A : Type) (t : Tree.Avl A),
      Tree.Avl.Proposition.Measured t -> Tree.Avl.Proposition.Balanced t -> Tree.Avl.Proposition.Balanced (Tree.Avl.remove.maximum t)
  := @Tree.Avl.Law.removing.maximum.preservation.balance.

Example types_collection_all_delivers_tree_avl_removing_minimum_shrinkage
  : forall (A : Type) (t : Tree.Avl A),
      Tree.Avl.Proposition.Measured t -> Tree.Avl.Proposition.Balanced t ->
      Tree.Avl.height (Tree.Avl.remove.minimum t) = Tree.Avl.height t
        \/ (\increment (Tree.Avl.height (Tree.Avl.remove.minimum t)))%nat0_fast = Tree.Avl.height t
  := @Tree.Avl.Law.removing.minimum.shrinkage.

Example types_collection_all_delivers_tree_avl_joining_membership
  : forall (A : Type) (l : Tree.Avl A) (r : Tree.Avl A) (b : A),
      Tree.Binary.Proposition.BelongsTo b ((Tree.Avl.join l r) \into Tree.Binary A)
      <-> Tree.Binary.Proposition.BelongsTo b (l \into Tree.Binary A)
        \/ Tree.Binary.Proposition.BelongsTo b (r \into Tree.Binary A)
  := @Tree.Avl.Law.joining.membership.

Example types_collection_all_delivers_tree_avl_joining_preservation_order
  : forall (A : Type) (R : A -> A -> Prop),
      (forall (x : A) (y : A) (z : A), R x y -> R y z -> R x z) ->
      forall (b : A) (l : Tree.Avl A) (r : Tree.Avl A),
        Tree.Binary.Proposition.All (fun (x : A) . R x b) (l \into Tree.Binary A) ->
        Tree.Binary.Proposition.All (fun (x : A) . R b x) (r \into Tree.Binary A) ->
        Tree.Avl.Proposition.Ordered R l -> Tree.Avl.Proposition.Ordered R r -> Tree.Avl.Proposition.Ordered R (Tree.Avl.join l r)
  := @Tree.Avl.Law.joining.preservation.order.

Example types_collection_all_delivers_tree_avl_joining_preservation_measurement
  : forall (A : Type) (l : Tree.Avl A) (r : Tree.Avl A),
      Tree.Avl.Proposition.Measured l -> Tree.Avl.Proposition.Measured r -> Tree.Avl.Proposition.Measured (Tree.Avl.join l r)
  := @Tree.Avl.Law.joining.preservation.measurement.

Example types_collection_all_delivers_tree_avl_joining_preservation_balance
  : forall (A : Type) (l : Tree.Avl A) (r : Tree.Avl A),
      Tree.Avl.Proposition.Measured l -> Tree.Avl.Proposition.Measured r -> Tree.Avl.Proposition.Balanced l -> Tree.Avl.Proposition.Balanced r ->
      Tree.Avl.height l = Tree.Avl.height r
        \/ Tree.Avl.height l = (\increment (Tree.Avl.height r))%nat0_fast
        \/ Tree.Avl.height r = (\increment (Tree.Avl.height l))%nat0_fast ->
      Tree.Avl.Proposition.Balanced (Tree.Avl.join l r)
  := @Tree.Avl.Law.joining.preservation.balance.

Example types_collection_all_delivers_tree_avl_removing_membership
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R),
      forall (a : A) (b : A) (t : Tree.Avl A),
        Tree.Avl.Proposition.Ordered R t ->
        (Tree.Binary.Proposition.BelongsTo b ((Tree.Avl.remove a t) \into Tree.Binary A)
          <-> Tree.Binary.Proposition.BelongsTo b (t \into Tree.Binary A) /\ ~ (b = a))
  := @Tree.Avl.Law.removing.membership.

Example types_collection_all_delivers_tree_avl_removing_preservation_order
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R),
      forall (a : A) (t : Tree.Avl A),
        Tree.Avl.Proposition.Ordered R t -> Tree.Avl.Proposition.Ordered R (Tree.Avl.remove a t)
  := @Tree.Avl.Law.removing.preservation.order.

Example types_collection_all_delivers_tree_avl_removing_preservation_measurement
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (a : A)
        (t : Tree.Avl A),
      Tree.Avl.Proposition.Measured t -> Tree.Avl.Proposition.Measured (Tree.Avl.remove a t)
  := @Tree.Avl.Law.removing.preservation.measurement.

Example types_collection_all_delivers_tree_avl_removing_preservation_balance
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (a : A)
        (t : Tree.Avl A),
      Tree.Avl.Proposition.Measured t -> Tree.Avl.Proposition.Balanced t -> Tree.Avl.Proposition.Balanced (Tree.Avl.remove a t)
  := @Tree.Avl.Law.removing.preservation.balance.

Example types_collection_all_delivers_tree_avl_removing_shrinkage
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (a : A)
        (t : Tree.Avl A),
      Tree.Avl.Proposition.Measured t -> Tree.Avl.Proposition.Balanced t ->
      Tree.Avl.height (Tree.Avl.remove a t) = Tree.Avl.height t
      \/ (\increment (Tree.Avl.height (Tree.Avl.remove a t)))%nat0_fast = Tree.Avl.height t
  := @Tree.Avl.Law.removing.shrinkage.

Example types_collection_all_computes_tree_avl_test_valid
  : Tree.Avl.test.valid
      (Tree.Avl.insert 3%n0
        (Tree.Avl.insert 2%n0 (Tree.Avl.insert 1%n0 Tree.Avl.Leaf)))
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
    /\ Tree.Avl.test.ordered
        (Tree.Avl.Node
          (Tree.Avl.Node Tree.Avl.Leaf 3%n0 Tree.Avl.Leaf 1%nat0_fast_decimal) 2%n0 Tree.Avl.Leaf
          2%nat0_fast_decimal)
        = false
  := (Identity.reflexivity _) \conj
      ((Identity.reflexivity _) \conj
        ((Identity.reflexivity _) \conj (Identity.reflexivity _))).

Example types_collection_all_delivers_tree_avl_measurement_reflection
  : forall (A : Type) (t : Tree.Avl A), Assert (Tree.Avl.test.measured t) <-> Tree.Avl.Proposition.Measured t
  := @Tree.Avl.Law.measurement.reflection.

Example types_collection_all_delivers_tree_avl_equilibrium_reflection
  : forall (A : Type) (t : Tree.Avl A), Assert (Tree.Avl.test.balanced t) <-> Tree.Avl.Proposition.Balanced t
  := @Tree.Avl.Law.equilibrium.reflection.

Example types_collection_all_delivers_tree_avl_order_reflection
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R),
      forall (t : Tree.Avl A), Assert (Tree.Avl.test.ordered t) <-> Tree.Avl.Proposition.Ordered R t
  := @Tree.Avl.Law.order.reflection.

Example types_collection_all_delivers_tree_avl_validity_reflection
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R),
      forall (t : Tree.Avl A),
        Assert (Tree.Avl.test.valid t)
          <-> Tree.Avl.Proposition.Measured t /\ Tree.Avl.Proposition.Balanced t /\ Tree.Avl.Proposition.Ordered R t
  := @Tree.Avl.Law.validity.reflection.

Example types_collection_all_delivers_tree_avl_balancing_size
  : forall (A : Type) (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
      Tree.Binary.size ((Tree.Avl.balance l a r) \into Tree.Binary A)
      = Tree.Binary.size ((Tree.Avl.node l a r) \into Tree.Binary A)
  := @Tree.Avl.Law.balancing.size.

Example types_collection_all_delivers_tree_avl_joining_size
  : forall (A : Type) (l : Tree.Avl A) (r : Tree.Avl A),
      Tree.Binary.size ((Tree.Avl.join l r) \into Tree.Binary A)
      = (Tree.Binary.size (l \into Tree.Binary A)
          + Tree.Binary.size (r \into Tree.Binary A))%nat0_fast
  := @Tree.Avl.Law.joining.size.

Example types_collection_all_delivers_tree_avl_insertion_size_growth
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (a : A)
        (t : Tree.Avl A),
      Tree.Avl.belongs_to a t = false ->
      Tree.Binary.size ((Tree.Avl.insert a t) \into Tree.Binary A)
      = (\increment (Tree.Binary.size (t \into Tree.Binary A)))%nat0_fast
  := @Tree.Avl.Law.insertion.size.growth.

Example types_collection_all_delivers_tree_avl_removing_size_shrinkage
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (a : A)
        (t : Tree.Avl A),
      Tree.Avl.belongs_to a t = true ->
      (\increment (Tree.Binary.size ((Tree.Avl.remove a t) \into Tree.Binary A)))%nat0_fast
      = Tree.Binary.size (t \into Tree.Binary A)
  := @Tree.Avl.Law.removing.size.shrinkage.

Example types_collection_all_computes_tree_avl_insert_present_size
  : Tree.Binary.size
      ((Tree.Avl.insert 1%n0 (Tree.Avl.insert 1%n0 Tree.Avl.Leaf)) \into Tree.Binary Nat0)
    = 1%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_collection_all_computes_tree_avl_map
  : Tree.Avl.map (fun (n : Nat0) . (n + 1)%n0)
      (Tree.Avl.insert 2%n0 (Tree.Avl.insert 1%n0 Tree.Avl.Leaf))
    = Tree.Avl.Node Tree.Avl.Leaf 2%n0
        (Tree.Avl.Node Tree.Avl.Leaf 3%n0 Tree.Avl.Leaf 1%nat0_fast_decimal) 2%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_collection_all_delivers_tree_avl_mapping_invariance_height
  : forall (A : Type) (B : Type) (f : A -> B) (t : Tree.Avl A),
      Tree.Avl.height (Tree.Avl.map f t) = Tree.Avl.height t
  := @Tree.Avl.Law.mapping.invariance.height.

Example types_collection_all_delivers_tree_avl_mapping_commutation_construction
  : forall (A : Type) (B : Type) (f : A -> B) (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
      Tree.Avl.map f (Tree.Avl.node l a r)
        = Tree.Avl.node (Tree.Avl.map f l) (f a) (Tree.Avl.map f r)
  := @Tree.Avl.Law.mapping.commutation.construction.

Example types_collection_all_delivers_tree_avl_mapping_commutation_rotation_right
  : forall (A : Type) (B : Type) (f : A -> B) (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
      Tree.Avl.map f (Tree.Avl.rotate.right l a r)
        = Tree.Avl.rotate.right (Tree.Avl.map f l) (f a) (Tree.Avl.map f r)
  := @Tree.Avl.Law.mapping.commutation.rotation.right.

Example types_collection_all_delivers_tree_avl_mapping_commutation_rotation_left
  : forall (A : Type) (B : Type) (f : A -> B) (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
      Tree.Avl.map f (Tree.Avl.rotate.left l a r)
        = Tree.Avl.rotate.left (Tree.Avl.map f l) (f a) (Tree.Avl.map f r)
  := @Tree.Avl.Law.mapping.commutation.rotation.left.

Example types_collection_all_delivers_tree_avl_mapping_commutation_balancing
  : forall (A : Type) (B : Type) (f : A -> B) (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
      Tree.Avl.map f (Tree.Avl.balance l a r)
        = Tree.Avl.balance (Tree.Avl.map f l) (f a) (Tree.Avl.map f r)
  := @Tree.Avl.Law.mapping.commutation.balancing.

Example types_collection_all_delivers_tree_avl_mapping_commutation_removing_minimum
  : forall (A : Type) (B : Type) (f : A -> B) (t : Tree.Avl A),
      Tree.Avl.remove.minimum (Tree.Avl.map f t) = Tree.Avl.map f (Tree.Avl.remove.minimum t)
  := @Tree.Avl.Law.mapping.commutation.removing.minimum.

Example types_collection_all_delivers_tree_avl_mapping_commutation_joining
  : forall (A : Type) (B : Type) (f : A -> B) (l : Tree.Avl A) (r : Tree.Avl A),
      Tree.Avl.map f (Tree.Avl.join l r) = Tree.Avl.join (Tree.Avl.map f l) (Tree.Avl.map f r)
  := @Tree.Avl.Law.mapping.commutation.joining.

Example types_collection_all_delivers_tree_avl_mapping_commutation_conversion_tree
  : forall (A : Type) (B : Type) (f : A -> B) (t : Tree.Avl A),
      (Tree.Avl.map f t) \into Tree.Binary B
        = Tree.Binary.map f (t \into Tree.Binary A)
  := @Tree.Avl.Law.mapping.commutation.conversion.tree.

Example types_collection_all_delivers_tree_avl_mapping_preservation_measurement
  : forall (A : Type) (B : Type) (f : A -> B) (t : Tree.Avl A),
      Tree.Avl.Proposition.Measured t -> Tree.Avl.Proposition.Measured (Tree.Avl.map f t)
  := @Tree.Avl.Law.mapping.preservation.measurement.

Example types_collection_all_delivers_tree_avl_mapping_preservation_balance
  : forall (A : Type) (B : Type) (f : A -> B) (t : Tree.Avl A),
      Tree.Avl.Proposition.Balanced t -> Tree.Avl.Proposition.Balanced (Tree.Avl.map f t)
  := @Tree.Avl.Law.mapping.preservation.balance.

Example types_collection_all_delivers_tree_avl_mapping_preservation_size
  : forall (A : Type) (B : Type) (f : A -> B) (t : Tree.Avl A),
      Tree.Binary.size ((Tree.Avl.map f t) \into Tree.Binary B)
      = Tree.Binary.size (t \into Tree.Binary A)
  := @Tree.Avl.Law.mapping.preservation.size.

Example types_collection_all_delivers_tree_avl_mapping_preservation_membership
  : forall (A : Type) (B : Type) (f : A -> B) (a : A) (t : Tree.Avl A),
      Tree.Binary.Proposition.BelongsTo a (t \into Tree.Binary A)
      -> Tree.Binary.Proposition.BelongsTo (f a) ((Tree.Avl.map f t) \into Tree.Binary B)
  := @Tree.Avl.Law.mapping.preservation.membership.

Example types_collection_all_delivers_tree_avl_contains
  : forall (A : Type) (a : A) (t : Tree.Avl A),
      (Tree.Avl.Proposition.BelongsTo a t) = (Tree.Binary.Proposition.BelongsTo a (t \into Tree.Binary A))
  := fun (A : Type) (a : A) (t : Tree.Avl A) .
      Identity.reflexivity (Tree.Binary.Proposition.BelongsTo a (t \into Tree.Binary A)).

Example types_collection_all_delivers_tree_avl_sized
  : forall (A : Type) (t : Tree.Avl A),
      Sized.cardinality t = Tree.Binary.size (t \into Tree.Binary A)
  := fun (A : Type) (t : Tree.Avl A) .
      Identity.reflexivity (Tree.Binary.size (t \into Tree.Binary A)).

Example types_collection_all_delivers_tree_avl_membership
  : forall (A : Type) (a : A) (t : Tree.Avl A), Tree.Avl.Proposition.BelongsTo a t = (Tree.Avl.Proposition.BelongsTo a t)
  := fun (A : Type) (a : A) (t : Tree.Avl A) . Identity.reflexivity (Tree.Avl.Proposition.BelongsTo a t).

Example types_collection_all_computes_tree_avl_iterable
  : List.collect
      (Iterable.seed
        (Tree.Avl.insert 2%n0
          (Tree.Avl.insert 1%n0 (Tree.Avl.insert 3%n0 Tree.Avl.Leaf))))
    = (1%n0 :: 2%n0 :: 3%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_tree_avl_iteration_specification
  : forall (A : Type) (t : Tree.Avl A),
      List.collect (Iterable.seed t)
      = (t \into Tree.Binary A) \into \List[A]
  := @Tree.Avl.Law.iteration.specification.

Example types_collection_all_delivers_tree_avl_proposition_belongs_to
  : Tree.Avl.Proposition.BelongsTo 2%n0 (Tree.Avl.insert 2%n0 (Tree.Avl.insert 1%n0 Tree.Avl.Leaf)).
Proof.
  ipso (_ \disj (_ \disj (_ \disj ((refl 2%n0) \disj _)))).
Qed.

Example types_collection_all_computes_tree_heap_min_pop
  : Tree.Heap.peek
      (Tree.Heap.Min.pop
        (Tree.Heap.Min.push 2%n0
          (Tree.Heap.Min.push 1%n0
            (Tree.Heap.Min.push 3%n0 Tree.Heap.Leaf))))
    = Some 2%n0
  := Identity.reflexivity _.

Example types_collection_all_computes_tree_heap_max_pop
  : Tree.Heap.peek
      (Tree.Heap.Max.pop
        (Tree.Heap.Max.push 2%n0
          (Tree.Heap.Max.push 1%n0
            (Tree.Heap.Max.push 3%n0 Tree.Heap.Leaf))))
    = Some 2%n0
  := Identity.reflexivity _.

Example types_collection_all_computes_tree_heap_peek
  : Tree.Heap.peek
      (Tree.Heap.Min.merge
        (Tree.Heap.Min.push 4%n0 Tree.Heap.Leaf)
        (Tree.Heap.Min.push 2%n0 Tree.Heap.Leaf))
    = Some 2%n0
  := Identity.reflexivity _.

Example types_collection_all_delivers_tree_heap_min_merging_preservation_order
  : forall (A : Type) (ordering : A -> A -> Bool),
      (forall (a : A) (b : A), ordering a b = true \/ ordering b a = true) ->
      (forall (a : A) (b : A) (c : A),
        ordering a b = true -> ordering b c = true -> ordering a c = true) ->
      forall (h1 : Tree.Heap A) (h2 : Tree.Heap A),
        Tree.Heap.Min.Proposition.Ordered.Under ordering h1 -> Tree.Heap.Min.Proposition.Ordered.Under ordering h2
        -> Tree.Heap.Min.Proposition.Ordered.Under ordering (Tree.Heap.Min.merge.under ordering h1 h2)
  := @Tree.Heap.Min.Law.merging.under.preservation.order.

Example types_collection_all_delivers_tree_heap_min_merging_preservation_rank
  : forall (A : Type) (ordering : A -> A -> Bool) (h1 : Tree.Heap A) (h2 : Tree.Heap A),
      Tree.Heap.Proposition.Ranked h1
        -> Tree.Heap.Proposition.Ranked h2
        -> Tree.Heap.Proposition.Ranked (Tree.Heap.Min.merge.under ordering h1 h2)
  := @Tree.Heap.Min.Law.merging.under.preservation.rank.

Example types_collection_all_delivers_tree_heap_min_merging_counting
  : forall (A : Type) (ordering : A -> A -> Bool) (p : A -> Bool) (h1 : Tree.Heap A)
        (h2 : Tree.Heap A),
      List.count p ((Tree.Heap.Min.merge.under ordering h1 h2) \into \List[A])
      = (List.count p (h1 \into \List[A])
          + List.count p (h2 \into \List[A]))%nat0_fast
  := @Tree.Heap.Min.Law.merging.under.counting.

Example types_collection_all_delivers_tree_heap_conversion_case_base
  : forall (A : Type), (@Tree.Heap.Leaf A) \into \List[A] = []%list
  := @Tree.Heap.Law.conversion.into.list.case.base.

Example types_collection_all_delivers_tree_heap_conversion_case_recurrence
  : forall (A : Type) (l : Tree.Heap A) (a : A) (r : Tree.Heap A) (n : Nat0.Fast),
      (Tree.Heap.Node l a r n) \into \List[A]
      = ((l \into \List[A]) ++ a :: (r \into \List[A]))%list
  := @Tree.Heap.Law.conversion.into.list.case.recurrence.

Example types_collection_all_delivers_tree_heap_min_peeking_minimality
  : forall (A : Type) (ordering : A -> A -> Bool),
      (forall (a : A) (b : A), ordering a b = true \/ ordering b a = true) ->
      forall (h : Tree.Heap A) (m : A),
        Tree.Heap.Min.Proposition.Ordered.Under ordering h -> Tree.Heap.peek h = Some m
        -> Tree.Heap.Proposition.All (fun (b : A) . ordering m b = true) h
  := @Tree.Heap.Min.Law.peeking.under.minimality.

Example types_collection_all_delivers_tree_heap_min_popping_counting
  : forall (A : Type) (ordering : A -> A -> Bool) (p : A -> Bool) (h : Tree.Heap A) (a : A),
      Tree.Heap.peek h = Some a
      -> List.count p (h \into \List[A])
        = List.count p (a :: ((Tree.Heap.Min.pop.under ordering h) \into \List[A]))%list
  := @Tree.Heap.Min.Law.popping.under.counting.

Example types_collection_all_delivers_tree_heap_max_peeking_maximality
  : forall (A : Type) (ordering : A -> A -> Bool),
      (forall (a : A) (b : A), ordering a b = true \/ ordering b a = true) ->
      forall (h : Tree.Heap A) (m : A),
        Tree.Heap.Max.Proposition.Ordered.Under ordering h -> Tree.Heap.peek h = Some m
        -> Tree.Heap.Proposition.All (fun (b : A) . ordering b m = true) h
  := @Tree.Heap.Max.Law.peeking.under.maximality.

Example types_collection_all_delivers_tree_heap_contains
  : forall (A : Type) (a : A) (h : Tree.Heap A),
      (Tree.Heap.Proposition.BelongsTo a h) = (List.Proposition.BelongsTo a (h \into \List[A]))
  := fun (A : Type) (a : A) (h : Tree.Heap A) .
      Identity.reflexivity (List.Proposition.BelongsTo a (h \into \List[A])).

Example types_collection_all_delivers_tree_heap_sized
  : forall (A : Type) (h : Tree.Heap A),
      Sized.cardinality h = List.length (h \into \List[A])
  := fun (A : Type) (h : Tree.Heap A) .
      Identity.reflexivity (List.length (h \into \List[A])).

Example types_collection_all_delivers_tree_heap_membership
  : forall (A : Type) (a : A) (h : Tree.Heap A), Tree.Heap.Proposition.BelongsTo a h = (Tree.Heap.Proposition.BelongsTo a h)
  := fun (A : Type) (a : A) (h : Tree.Heap A) . Identity.reflexivity (Tree.Heap.Proposition.BelongsTo a h).

Example types_collection_all_delivers_tree_heap_iteration_specification
  : forall (A : Type) (h : Tree.Heap A),
      List.collect (Iterable.seed h) = h \into \List[A]
  := @Tree.Heap.Law.iteration.specification.

Example types_collection_all_delivers_tree_heap_proposition_belongs_to
  : Tree.Heap.Proposition.BelongsTo 2%n0 (Tree.Heap.Min.push 2%n0
      (Tree.Heap.Min.push 1%n0 Tree.Heap.Leaf)).
Proof.
  ipso ((refl 2%n0) \disj _).
Qed.

Example types_collection_all_delivers_menge_ordered
  : Menge.Ordered Nat0
  := Menge.Ordered.empty.

Example types_collection_all_computes_menge_ordered_into_list
  : (Menge.Ordered.insert 2%n0
      (Menge.Ordered.insert 3%n0 (Menge.Ordered.insert 1%n0 (Menge.Ordered.empty))))
      \into \List[Nat0]
    =(1%n0 :: 2%n0 :: 3%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_menge_ordered_empty_notation
  : (Menge.Ordered.empty : Menge.Ordered Nat0) = ({})%menge_ordered
  := Identity.reflexivity _.

Example types_collection_all_computes_menge_ordered_literal
  : ({ 3%n0, 1%n0, 3%n0 })%menge_ordered \into \List[Nat0]
    = (1%n0 :: 3%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_menge_ordered_operation_notations
  : ({ 1%n0, 2%n0 } ++ { 2%n0, 3%n0 })%menge_ordered \into \List[Nat0]
    = (1%n0 :: 2%n0 :: 3%n0 :: [])%list
    /\ ({ 1%n0, 2%n0 } ** { 2%n0, 3%n0 })%menge_ordered \into \List[Nat0]
        = (2%n0 :: [])%list
    /\ ({ 1%n0, 2%n0 } -- { 2%n0, 3%n0 })%menge_ordered \into \List[Nat0]
        = (1%n0 :: [])%list
  := (Identity.reflexivity _) \conj
      ((Identity.reflexivity _) \conj (Identity.reflexivity _)).

Example types_collection_all_computes_menge_ordered_operation_words
  : Menge.Ordered.union { 1%n0, 2%n0 } { 2%n0, 3%n0 }
    = ({ 1%n0, 2%n0 } \union { 2%n0, 3%n0 })%menge_ordered
    /\ Menge.Ordered.intersection { 1%n0, 2%n0 } { 2%n0, 3%n0 }
        = ({ 1%n0, 2%n0 } \intersection { 2%n0, 3%n0 })%menge_ordered
    /\ Menge.Ordered.difference { 1%n0, 2%n0 } { 2%n0, 3%n0 }
        = ({ 1%n0, 2%n0 } \difference { 2%n0, 3%n0 })%menge_ordered
  := (Identity.reflexivity _) \conj
      ((Identity.reflexivity _) \conj (Identity.reflexivity _)).

Example types_collection_all_computes_menge_ordered_belongs_to
  : Menge.Ordered.belongs_to 3%n0
      (Menge.Ordered.insert 2%n0
        (Menge.Ordered.insert 3%n0 (Menge.Ordered.insert 1%n0 (Menge.Ordered.empty))))
    = true
    /\ Menge.Ordered.belongs_to 4%n0
        (Menge.Ordered.insert 2%n0
          (Menge.Ordered.insert 3%n0 (Menge.Ordered.insert 1%n0 (Menge.Ordered.empty))))
        = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_menge_ordered_insert_present
  : Menge.Ordered.insert 1%n0 (Menge.Ordered.insert 1%n0 (Menge.Ordered.empty))
    = Menge.Ordered.insert 1%n0 (Menge.Ordered.empty)
  := Menge.Ordered.Law.extensionality
      (Menge.Ordered.insert 1%n0 (Menge.Ordered.insert 1%n0 (Menge.Ordered.empty)))
      (Menge.Ordered.insert 1%n0 (Menge.Ordered.empty))
      (Identity.reflexivity _).

Example types_collection_all_delivers_menge_ordered_conversion_injectivity
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (s1 : Menge.Ordered A)
        (s2 : Menge.Ordered A),
      s1 \into Tree.Canonical A = s2 \into Tree.Canonical A -> s1 = s2
  := @Menge.Ordered.Law.conversion.injectivity.

Example types_collection_all_delivers_menge_ordered_extensionality
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (s : Menge.Ordered A)
        (t : Menge.Ordered A),
      s \into \List[A] = t \into \List[A] -> s = t
  := @Menge.Ordered.Law.extensionality.

Example types_collection_all_delivers_menge_ordered_membership_extensionality
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (s : Menge.Ordered A)
        (t : Menge.Ordered A),
      (forall (a : A), Menge.Ordered.belongs_to a s = Menge.Ordered.belongs_to a t) -> s = t
  := @Menge.Ordered.Law.membership.extensionality.

Example types_collection_all_delivers_menge_ordered_emptiness
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (a : A),
      \neg (Menge.Ordered.Proposition.BelongsTo a (\empty : Menge.Ordered A))
  := @Menge.Ordered.Law.empty.membership.

Example types_collection_all_delivers_menge_ordered_insertion_membership
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop)
      (O : Ordered R) (a : A) (b : A) (s : Menge.Ordered A),
      Menge.Ordered.Proposition.BelongsTo b (Menge.Ordered.insert a s) <-> b = a \/ Menge.Ordered.Proposition.BelongsTo b s
  := @Menge.Ordered.Law.insertion.membership.

Example types_collection_all_computes_menge_ordered_remove
  : (Menge.Ordered.remove 2%n0
      (Menge.Ordered.insert 2%n0
        (Menge.Ordered.insert 3%n0 (Menge.Ordered.insert 1%n0 (Menge.Ordered.empty)))))
      \into \List[Nat0]
    = (1%n0 :: 3%n0 :: [])%list
    /\ Menge.Ordered.size
        (Menge.Ordered.remove 2%n0
          (Menge.Ordered.insert 2%n0
            (Menge.Ordered.insert 3%n0 (Menge.Ordered.insert 1%n0 (Menge.Ordered.empty)))))
        = 2%nat0_fast_decimal
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_menge_ordered_removing_membership
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop)
      (O : Ordered R) (a : A) (b : A) (s : Menge.Ordered A),
      Menge.Ordered.Proposition.BelongsTo b (Menge.Ordered.remove a s) <-> Menge.Ordered.Proposition.BelongsTo b s /\ ~ (b = a)
  := @Menge.Ordered.Law.removing.membership.

Example types_collection_all_delivers_menge_ordered_conversion_size
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (s : Menge.Ordered A),
      List.length (s \into \List[A]) = Menge.Ordered.size s
  := @Menge.Ordered.Law.conversion.size.

Example types_collection_all_delivers_menge_ordered_insertion_size_growth
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop)
      (O : Ordered R) (a : A) (s : Menge.Ordered A),
      \neg (Menge.Ordered.Proposition.BelongsTo a s) ->
      Menge.Ordered.size (Menge.Ordered.insert a s) = (\increment (Menge.Ordered.size s))%nat0_fast
  := @Menge.Ordered.Law.insertion.size.growth.

Example types_collection_all_delivers_menge_ordered_insertion_size_invariance
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop)
      (O : Ordered R) (a : A) (s : Menge.Ordered A),
      Menge.Ordered.Proposition.BelongsTo a s -> Menge.Ordered.size (Menge.Ordered.insert a s) = Menge.Ordered.size s
  := @Menge.Ordered.Law.insertion.size.invariance.

Example types_collection_all_delivers_menge_ordered_removing_size_shrinkage
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop)
      (O : Ordered R) (a : A) (s : Menge.Ordered A),
      Menge.Ordered.Proposition.BelongsTo a s ->
      (\increment (Menge.Ordered.size (Menge.Ordered.remove a s)))%nat0_fast = Menge.Ordered.size s
  := @Menge.Ordered.Law.removing.size.shrinkage.

Example types_collection_all_delivers_menge_ordered_removing_size_invariance
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop)
      (O : Ordered R) (a : A) (s : Menge.Ordered A),
      \neg (Menge.Ordered.Proposition.BelongsTo a s) -> Menge.Ordered.size (Menge.Ordered.remove a s) = Menge.Ordered.size s
  := @Menge.Ordered.Law.removing.size.invariance.

Example types_collection_all_computes_menge_ordered_from_list_fold
  : ((3%n0 :: 1%n0 :: 3%n0 :: 2%n0 :: [])%list \into Menge.Ordered Nat0) \into \List[Nat0]
    =(1%n0 :: 2%n0 :: 3%n0 :: [])%list
    /\ Menge.Ordered.fold
        (fun (acc : Nat0) (a : Nat0) . (acc + a)%n0) 0%n0
        (((3%n0 :: 1%n0 :: 3%n0 :: 2%n0 :: [])%list \into Menge.Ordered Nat0))
        = 6%n0
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_menge_ordered_conversion_list_case_base
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R),
      ([]%list \into Menge.Ordered A) = Menge.Ordered.empty
  := @Menge.Ordered.Law.conversion.list.case.base.

Example types_collection_all_delivers_menge_ordered_conversion_list_appending
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop)
      (O : Ordered R) (l : List A) (a : A),
      (List.append a l) \into Menge.Ordered A
      = Menge.Ordered.insert a (l \into Menge.Ordered A)
  := @Menge.Ordered.Law.conversion.list.appending.

Example types_collection_all_delivers_menge_ordered_conversion_list_membership
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop)
      (O : Ordered R) (a : A) (l : List A),
      Menge.Ordered.Proposition.BelongsTo a (l \into Menge.Ordered A) <-> List.Proposition.BelongsTo a l
  := @Menge.Ordered.Law.conversion.list.membership.

Example types_collection_all_computes_menge_ordered_operations
  : (Menge.Ordered.union
      ((1%n0 :: 2%n0 :: 3%n0 :: [])%list \into Menge.Ordered Nat0)
      ((3%n0 :: 4%n0 :: [])%list \into Menge.Ordered Nat0)) \into \List[Nat0]
    = (1%n0 :: 2%n0 :: 3%n0 :: 4%n0 :: [])%list
    /\ (Menge.Ordered.intersection
        ((1%n0 :: 2%n0 :: 3%n0 :: [])%list \into Menge.Ordered Nat0)
        ((3%n0 :: 4%n0 :: [])%list \into Menge.Ordered Nat0)) \into \List[Nat0]
        = (3%n0 :: [])%list
    /\ (Menge.Ordered.difference
        ((1%n0 :: 2%n0 :: 3%n0 :: [])%list \into Menge.Ordered Nat0)
        ((3%n0 :: 4%n0 :: [])%list \into Menge.Ordered Nat0)) \into \List[Nat0]
        = (1%n0 :: 2%n0 :: [])%list
    /\ Menge.Ordered.included_in
        ((2%n0 :: 3%n0 :: [])%list \into Menge.Ordered Nat0)
        ((1%n0 :: 2%n0 :: 3%n0 :: [])%list \into Menge.Ordered Nat0)
        = true
  := (Identity.reflexivity _) \conj
      ((Identity.reflexivity _) \conj
        ((Identity.reflexivity _) \conj (Identity.reflexivity _))).

Example types_collection_all_delivers_menge_ordered_insertion_iteration_membership
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop)
      (O : Ordered R) (a : A) (s0 : Menge.Ordered A) (k : List A),
      Menge.Ordered.Proposition.BelongsTo a (List.fold.left (\swap Menge.Ordered.insert) s0 k) <-> Menge.Ordered.Proposition.BelongsTo a s0 \/ List.Proposition.BelongsTo a k
  := @Menge.Ordered.Law.insertion.iteration.membership.

Example types_collection_all_delivers_menge_ordered_conversion_membership
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop)
      (O : Ordered R) (a : A) (s : Menge.Ordered A),
      Menge.Ordered.Proposition.BelongsTo a s <-> List.Proposition.BelongsTo a (s \into \List[A])
  := @Menge.Ordered.Law.conversion.membership.

Example types_collection_all_delivers_menge_ordered_filtering_membership
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop)
      (O : Ordered R) (p : A -> Bool) (b : A) (s : Menge.Ordered A),
      Menge.Ordered.Proposition.BelongsTo b (Menge.Ordered.filter p s) <-> Menge.Ordered.Proposition.BelongsTo b s /\ p b = true
  := @Menge.Ordered.Law.filtering.membership.

Example types_collection_all_delivers_menge_ordered_filtering_size_bound
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop)
      (O : Ordered R) (p : A -> Bool) (s : Menge.Ordered A),
      (Menge.Ordered.size (Menge.Ordered.filter p s) <= Menge.Ordered.size s)%nat0_fast
  := @Menge.Ordered.Law.filtering.size.bound.

Example types_collection_all_delivers_menge_ordered_union_membership
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop)
      (O : Ordered R) (b : A) (s : Menge.Ordered A) (t : Menge.Ordered A),
      Menge.Ordered.Proposition.BelongsTo b (Menge.Ordered.union s t) <-> Menge.Ordered.Proposition.BelongsTo b s \/ Menge.Ordered.Proposition.BelongsTo b t
  := @Menge.Ordered.Law.union.membership.

Example types_collection_all_delivers_menge_ordered_union_size_extensivity
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop)
      (O : Ordered R) (s : Menge.Ordered A) (t : Menge.Ordered A),
      (Menge.Ordered.size s <= Menge.Ordered.size (Menge.Ordered.union s t))%nat0_fast
  := @Menge.Ordered.Law.union.size.extensivity.

Example types_collection_all_delivers_menge_ordered_intersection_membership
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop)
      (O : Ordered R) (b : A) (s : Menge.Ordered A) (t : Menge.Ordered A),
      Menge.Ordered.Proposition.BelongsTo b (Menge.Ordered.intersection s t) <-> Menge.Ordered.Proposition.BelongsTo b s /\ Menge.Ordered.Proposition.BelongsTo b t
  := @Menge.Ordered.Law.intersection.membership.

Example types_collection_all_delivers_menge_ordered_intersection_size_bound
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop)
      (O : Ordered R) (s : Menge.Ordered A) (t : Menge.Ordered A),
      (Menge.Ordered.size (Menge.Ordered.intersection s t) <= Menge.Ordered.size s)%nat0_fast
  := @Menge.Ordered.Law.intersection.size.bound.

Example types_collection_all_delivers_menge_ordered_difference_membership
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop)
      (O : Ordered R) (b : A) (s : Menge.Ordered A) (t : Menge.Ordered A),
      Menge.Ordered.Proposition.BelongsTo b (Menge.Ordered.difference s t) <-> Menge.Ordered.Proposition.BelongsTo b s /\ \neg (Menge.Ordered.Proposition.BelongsTo b t)
  := @Menge.Ordered.Law.difference.membership.

Example types_collection_all_delivers_menge_ordered_inclusion_reflection
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop)
      (O : Ordered R) (s : Menge.Ordered A) (t : Menge.Ordered A),
      Menge.Ordered.included_in s t = true
      <-> (forall (x : A),
        Menge.Ordered.Proposition.BelongsTo x s -> Menge.Ordered.Proposition.BelongsTo x t)
  := @Menge.Ordered.Law.inclusion.reflection.

Example types_collection_all_delivers_menge_ordered_inclusion_reflexivity
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (s : Menge.Ordered A),
      Menge.Ordered.Proposition.IncludedIn s s
  := @Menge.Ordered.Law.inclusion.reflexivity.

Example types_collection_all_delivers_menge_ordered_inclusion_transitivity
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (s : Menge.Ordered A)
        (t : Menge.Ordered A)
      (u : Menge.Ordered A),
      Menge.Ordered.Proposition.IncludedIn s t -> Menge.Ordered.Proposition.IncludedIn t u -> Menge.Ordered.Proposition.IncludedIn s u
  := @Menge.Ordered.Law.inclusion.transitivity.

Example types_collection_all_delivers_menge_ordered_intersection_infimum
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop)
      (O : Ordered R) (s : Menge.Ordered A) (t : Menge.Ordered A) (u : Menge.Ordered A),
      Menge.Ordered.Proposition.IncludedIn u (Menge.Ordered.intersection s t)
      <-> (Menge.Ordered.Proposition.IncludedIn u s /\ Menge.Ordered.Proposition.IncludedIn u t)
  := @Menge.Ordered.Law.intersection.infimum.

Example types_collection_all_delivers_menge_ordered_union_supremum
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop)
      (O : Ordered R) (s : Menge.Ordered A) (t : Menge.Ordered A) (u : Menge.Ordered A),
      Menge.Ordered.Proposition.IncludedIn (Menge.Ordered.union s t) u
      <-> (Menge.Ordered.Proposition.IncludedIn s u /\ Menge.Ordered.Proposition.IncludedIn t u)
  := @Menge.Ordered.Law.union.supremum.

Example types_collection_all_delivers_menge_ordered_inclusion_bottom
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (s : Menge.Ordered A),
      Menge.Ordered.Proposition.IncludedIn Menge.Ordered.empty s
  := @Menge.Ordered.Law.inclusion.bottom.

Example types_collection_all_delivers_menge_ordered_contains
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (a : A)
        (s : Menge.Ordered A),
      (Menge.Ordered.Proposition.BelongsTo a s) = (Menge.Ordered.belongs_to a s = true)
  := fun (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (a : A)
    (s : Menge.Ordered A) .
      Identity.reflexivity (Menge.Ordered.belongs_to a s = true).

Example types_collection_all_delivers_menge_ordered_sized
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (s : Menge.Ordered A),
      Sized.cardinality s = Menge.Ordered.size s
  := fun (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (s : Menge.Ordered A) .
      Identity.reflexivity (Menge.Ordered.size s).

Example types_collection_all_delivers_menge_ordered_membership
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (a : A)
        (s : Menge.Ordered A),
      Menge.Ordered.Proposition.BelongsTo a s = (Menge.Ordered.Proposition.BelongsTo a s)
  := fun (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (a : A)
    (s : Menge.Ordered A) .
      Identity.reflexivity (Menge.Ordered.Proposition.BelongsTo a s).

Example types_collection_all_computes_menge_ordered_iterable
  : List.collect
      (Iterable.seed (((3%n0 :: 1%n0 :: 2%n0 :: [])%list \into Menge.Ordered Nat0)))
    = (1%n0 :: 2%n0 :: 3%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_menge_ordered_iteration_specification
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (s : Menge.Ordered A),
      List.collect (Iterable.seed s) = s \into \List[A]
  := @Menge.Ordered.Law.iteration.specification.

Example types_collection_all_delivers_menge_ordered_proposition_belongs_to
  : Menge.Ordered.Proposition.BelongsTo 2%n0 (Menge.Ordered.insert 2%n0 (Menge.Ordered.insert 1%n0 (Menge.Ordered.empty)))
  := Identity.reflexivity true.

Example types_collection_all_computes_menge_ordered_equal_to
  : ((Menge.Ordered.insert 4%n0 (Menge.Ordered.insert 3%n0
        (Menge.Ordered.insert 2%n0 (Menge.Ordered.insert 1%n0 (Menge.Ordered.empty)))))
      == (Menge.Ordered.insert 3%n0 (Menge.Ordered.insert 4%n0
        (Menge.Ordered.insert 2%n0 (Menge.Ordered.insert 1%n0 (Menge.Ordered.empty))))))
    = true
    /\ ((Menge.Ordered.insert 1%n0 (Menge.Ordered.empty))
        == (Menge.Ordered.insert 2%n0 (Menge.Ordered.empty)))
        = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_menge_ordered_equality_reflection
  : forall (s : Menge.Ordered Nat0) (t : Menge.Ordered Nat0),
      Menge.Ordered.equal_to s t = true <-> s = t
  := Menge.Ordered.Law.equality.reflection.

Example types_collection_all_delivers_menge_ordered_insertion_commutation
  : forall (a : Nat0) (b : Nat0) (s : Menge.Ordered Nat0),
      Menge.Ordered.insert a (Menge.Ordered.insert b s)
        = Menge.Ordered.insert b (Menge.Ordered.insert a s)
  := Menge.Ordered.Law.insertion.commutation.

Example types_collection_all_delivers_menge_ordered_intersection_left_distributivity_over_union
  : forall (s : Menge.Ordered Nat0) (t : Menge.Ordered Nat0) (u : Menge.Ordered Nat0),
      (s ** (t ++ u))%menge_ordered = ((s ** t) ++ (s ** u))%menge_ordered
  := Menge.Ordered.Law.intersection.left.distributivity.over.union.

Example types_collection_all_delivers_menge_ordered_inclusion_antisymmetry
  : forall (s : Menge.Ordered Nat0) (t : Menge.Ordered Nat0),
      Menge.Ordered.Proposition.IncludedIn s t -> Menge.Ordered.Proposition.IncludedIn t s -> s = t
  := Menge.Ordered.Law.inclusion.antisymmetry.

Example types_collection_all_computes_menge_ordered_notations
  : let s : Menge.Ordered Nat0 := { 3%n0, 1%n0, 2%n0, 3%n0 }%menge_ordered in
    let t : Menge.Ordered Nat0 := { 2%n0, 4%n0 }%menge_ordered in
    (s ++ t)%menge_ordered \into \List[Nat0] = (1%n0 :: 2%n0 :: 3%n0 :: 4%n0 :: [])%list
    /\ (s \union t)%menge_ordered \into \List[Nat0] = (1%n0 :: 2%n0 :: 3%n0 :: 4%n0 :: [])%list
    /\ (s ** t)%menge_ordered \into \List[Nat0] = (2%n0 :: [])%list
    /\ (s \intersection t)%menge_ordered \into \List[Nat0] = (2%n0 :: [])%list
    /\ (s -- t)%menge_ordered \into \List[Nat0] = (1%n0 :: 3%n0 :: [])%list
    /\ (s \difference t)%menge_ordered \into \List[Nat0] = (1%n0 :: 3%n0 :: [])%list
    /\ ({}%menge_ordered : Menge.Ordered Nat0) \into \List[Nat0] = []%list
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _)
      \conj (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _)
      \conj (Identity.reflexivity _).

Example types_collection_all_computes_menge_ordered_order
  : ({ 1%n0, 5%n0 }%menge_ordered \precedes ({ 2%n0 }%menge_ordered : Menge.Ordered Nat0)) = true
    /\ ({ 2%n0 }%menge_ordered \precedes ({ 1%n0, 5%n0 }%menge_ordered : Menge.Ordered Nat0))
      = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_menge_ordered_order_strict_reflection
  : forall (s : Menge.Ordered Nat0) (t : Menge.Ordered Nat0),
      Menge.Ordered.precedes s t = true <-> Menge.Ordered.Proposition.Precedes s t
  := Menge.Ordered.Law.order.strict.reflection.

Example types_collection_all_delivers_menge_ordered_order_strict_trichotomy
  : forall (s : Menge.Ordered Nat0) (t : Menge.Ordered Nat0),
      Menge.Ordered.Proposition.Precedes s t \/ s = t \/ Menge.Ordered.Proposition.Precedes t s
  := Menge.Ordered.Law.order.strict.trichotomy.

Example types_collection_all_delivers_menge_ordered_membership_reflection
  : forall (a : Nat0) (s : Menge.Ordered Nat0),
      Menge.Ordered.belongs_to a s = true <-> Menge.Ordered.Proposition.BelongsTo a s
  := Menge.Ordered.Law.membership.reflection.

Example types_collection_all_delivers_menge_ordered_membership_by_reflection
  : Menge.Ordered.Proposition.BelongsTo 2%n0 ({ 1%n0, 2%n0 }%menge_ordered : Menge.Ordered Nat0).
Proof.
  per reflexionem Menge.Ordered.Law.membership.reflection.
Qed.

Example types_collection_all_computes_menge_ordered_instances
  : let s : Menge.Ordered Nat0 := { 3%n0, 1%n0, 2%n0 }%menge_ordered in
    Sized.cardinality s = 3%nat0_fast_decimal /\ (s == s) = true
    /\ Hash.digest Hasher.Polynomial s
       = Hash.digest Hasher.Polynomial (s \into Tree.Canonical Nat0)
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_menge_operations
  : let s : Menge Nat0 := { 3%n0, 1%n0, 2%n0, 3%n0 }%menge in
    let t : Menge Nat0 := { 2%n0, 4%n0 }%menge in
    Sized.cardinality s = 3%nat0_fast_decimal
    /\ (s == { 1%n0, 2%n0, 3%n0 }%menge) = true
    /\ ((s ++ t)%menge == { 1%n0, 2%n0, 3%n0, 4%n0 }%menge) = true
    /\ ((s \union t)%menge == (s ++ t)%menge) = true
    /\ ((s ** t)%menge == { 2%n0 }%menge) = true
    /\ ((s -- t)%menge == { 1%n0, 3%n0 }%menge) = true
    /\ Menge.belongs_to 4%n0 s = false
    /\ Menge.belongs_to 1%n0 (Menge.remove 1%n0 s) = false
    /\ (s == t) = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _)
      \conj (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _)
      \conj (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_menge_of_menge
  : let s : Menge Nat0 := { 1%n0, 2%n0 }%menge in
    Sized.cardinality ({ s, { 2%n0, 1%n0 }%menge }%menge : Menge (Menge Nat0)) = 1%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_collection_all_delivers_menge_membership_reflection
  : Menge.Proposition.BelongsTo 2%n0 ({ 1%n0, 2%n0 }%menge : Menge Nat0).
Proof.
  per reflexionem Menge.Law.membership.reflection.
Qed.

Example types_collection_all_delivers_menge_inclusion_reflection
  : Menge.Proposition.IncludedIn ({ 2%n0 }%menge : Menge Nat0) ({ 1%n0, 2%n0 }%menge).
Proof.
  per reflexionem Menge.Law.inclusion.reflection.
Qed.

Example types_collection_all_delivers_menge_membership_respect
  : forall (A : Type) (R : A -> A -> Prop) (D : Setoid.Decidable R) (a : A) (b : A) (s : Menge A),
      R a b -> Menge.belongs_to a s = Menge.belongs_to b s
  := @Menge.Law.membership.respect.

Example types_collection_all_delivers_menge_insertion_membership
  : forall (A : Type) (R : A -> A -> Prop) (D : Setoid.Decidable R) (a : A) (b : A) (s : Menge A),
      Menge.Proposition.BelongsTo b (Menge.insert a s) <-> R b a \/ Menge.Proposition.BelongsTo b s
  := @Menge.Law.insertion.membership.

Example types_collection_all_delivers_menge_removing_membership
  : forall (A : Type) (R : A -> A -> Prop) (D : Setoid.Decidable R) (a : A) (b : A) (s : Menge A),
      Menge.Proposition.BelongsTo b (Menge.remove a s) <-> Menge.Proposition.BelongsTo b s /\ ~ (R b a)
  := @Menge.Law.removing.membership.

Example types_collection_all_delivers_menge_filtering_membership
  : forall (A : Type) (R : A -> A -> Prop) (D : Setoid.Decidable R) (p : A -> Bool) (b : A)
        (s : Menge A),
      (forall (x : A) (y : A), R x y -> p x = p y) ->
      Menge.Proposition.BelongsTo b (Menge.filter p s) <-> Menge.Proposition.BelongsTo b s /\ p b = true
  := @Menge.Law.filtering.membership.

Example types_collection_all_delivers_menge_union_membership
  : forall (A : Type) (R : A -> A -> Prop) (D : Setoid.Decidable R) (b : A) (s : Menge A)
        (t : Menge A),
      Menge.Proposition.BelongsTo b (Menge.union s t) <-> Menge.Proposition.BelongsTo b s \/ Menge.Proposition.BelongsTo b t
  := @Menge.Law.union.membership.

Example types_collection_all_delivers_menge_intersection_membership
  : forall (A : Type) (R : A -> A -> Prop) (D : Setoid.Decidable R) (b : A) (s : Menge A)
        (t : Menge A),
      Menge.Proposition.BelongsTo b (Menge.intersection s t) <-> Menge.Proposition.BelongsTo b s /\ Menge.Proposition.BelongsTo b t
  := @Menge.Law.intersection.membership.

Example types_collection_all_delivers_menge_difference_membership
  : forall (A : Type) (R : A -> A -> Prop) (D : Setoid.Decidable R) (b : A) (s : Menge A)
        (t : Menge A),
      Menge.Proposition.BelongsTo b (Menge.difference s t) <-> Menge.Proposition.BelongsTo b s /\ \neg (Menge.Proposition.BelongsTo b t)
  := @Menge.Law.difference.membership.

Example types_collection_all_delivers_menge_equality_reflection
  : forall (s : Menge Nat0) (t : Menge Nat0), (s == t) = true <-> Menge.Proposition.Equivalent s t
  := Menge.Law.equality.reflection.

Example types_collection_all_delivers_menge_iteration_specification
  : forall (s : Menge Nat0),
        List.collect (Iterable.seed s) = s \into \List[Nat0]
  := Menge.Law.iteration.specification.

Example types_collection_all_computes_menge_bool_conversion
  : { Unit.introduction }%menge \into \Bool = true
    /\ (Menge.empty : Menge Unit) \into \Bool = false
    /\ (true \into Menge \Unit) \into \List[\Unit] = (Unit.introduction :: [])%list
    /\ (false \into Menge \Unit) \into \List[\Unit] = []%list
  := Identity.reflexivity _ \conj Identity.reflexivity _ \conj Identity.reflexivity _
       \conj Identity.reflexivity _.

Example types_collection_all_delivers_menge_conversion_bool
  : (forall (b : Bool), (b \into Menge \Unit) \into \Bool = b)
    /\ (forall (s : Menge Unit), (s \into \Bool) \into Menge \Unit = s)
    /\ (forall (s : Menge Unit) (t : Menge Unit),
          (Menge.union s t) \into \Bool
          = (s \into \Bool) \or (t \into \Bool))
    /\ (forall (s : Menge Unit) (t : Menge Unit),
          Menge.Proposition.IncludedIn s t
          <-> ((s \into \Bool) \implies (t \into \Bool)) = true)
  := Menge.Law.conversion.bool.retraction \conj Menge.Law.conversion.bool.section
       \conj Menge.Law.conversion.bool.union \conj Menge.Law.conversion.bool.inclusion.

Example types_collection_all_computes_menge_ordered_lookups
  : Menge.Ordered.get.minimum
      (((3%n0 :: 1%n0 :: 5%n0 :: [])%list \into Menge.Ordered Nat0))
    = Some 1%n0
    /\ Menge.Ordered.get.maximum
        (((3%n0 :: 1%n0 :: 5%n0 :: [])%list \into Menge.Ordered Nat0))
        = Some 5%n0
    /\ Menge.Ordered.floor 4%n0
        (((3%n0 :: 1%n0 :: 5%n0 :: [])%list \into Menge.Ordered Nat0))
        = Some 3%n0
    /\ Menge.Ordered.ceiling 4%n0
        (((3%n0 :: 1%n0 :: 5%n0 :: [])%list \into Menge.Ordered Nat0))
        = Some 5%n0
    /\ Menge.Ordered.ceiling 6%n0
        (((3%n0 :: 1%n0 :: 5%n0 :: [])%list \into Menge.Ordered Nat0))
        = None
  := (Identity.reflexivity _) \conj
      ((Identity.reflexivity _) \conj
        ((Identity.reflexivity _) \conj
          ((Identity.reflexivity _) \conj (Identity.reflexivity _)))).

Example types_collection_all_delivers_menge_ordered_get_minimum_absence_specification
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop)
      (O : Ordered R) (s : Menge.Ordered A),
      Menge.Ordered.get.minimum s = None <-> (forall (a : A), \neg (Menge.Ordered.Proposition.BelongsTo a s))
  := @Menge.Ordered.Law.getting.minimum.absence.specification.

Example types_collection_all_delivers_menge_ordered_get_minimum_specification
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop)
      (O : Ordered R) (a : A) (s : Menge.Ordered A),
      Menge.Ordered.get.minimum s = Some a
      <-> Menge.Ordered.Proposition.BelongsTo a s
          /\ (forall (b : A), Menge.Ordered.Proposition.BelongsTo b s -> Closure.Reflexive R a b)
  := @Menge.Ordered.Law.getting.minimum.specification.

Example types_collection_all_delivers_menge_ordered_get_maximum_absence_specification
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop)
      (O : Ordered R) (s : Menge.Ordered A),
      Menge.Ordered.get.maximum s = None <-> (forall (a : A), \neg (Menge.Ordered.Proposition.BelongsTo a s))
  := @Menge.Ordered.Law.getting.maximum.absence.specification.

Example types_collection_all_delivers_menge_ordered_get_maximum_specification
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop)
      (O : Ordered R) (a : A) (s : Menge.Ordered A),
      Menge.Ordered.get.maximum s = Some a
      <-> Menge.Ordered.Proposition.BelongsTo a s
          /\ (forall (b : A), Menge.Ordered.Proposition.BelongsTo b s -> Closure.Reflexive R b a)
  := @Menge.Ordered.Law.getting.maximum.specification.

Example types_collection_all_delivers_menge_ordered_floor_absence_specification
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop)
      (O : Ordered R) (a : A) (s : Menge.Ordered A),
      Menge.Ordered.floor a s = None
      <-> (forall (b : A), Menge.Ordered.Proposition.BelongsTo b s -> R a b)
  := @Menge.Ordered.Law.floor.absence.specification.

Example types_collection_all_delivers_menge_ordered_floor_specification
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop)
      (O : Ordered R) (a : A) (b : A) (s : Menge.Ordered A),
      Menge.Ordered.floor a s = Some b
      <-> Menge.Ordered.Proposition.BelongsTo b s
          /\ Closure.Reflexive R b a
          /\ (forall (c : A),
                R b c -> Closure.Reflexive R c a -> \neg (Menge.Ordered.Proposition.BelongsTo c s))
  := @Menge.Ordered.Law.floor.specification.

Example types_collection_all_delivers_menge_ordered_ceiling_absence_specification
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop)
      (O : Ordered R) (a : A) (s : Menge.Ordered A),
      Menge.Ordered.ceiling a s = None
      <-> (forall (b : A), Menge.Ordered.Proposition.BelongsTo b s -> R b a)
  := @Menge.Ordered.Law.ceiling.absence.specification.

Example types_collection_all_delivers_menge_ordered_ceiling_specification
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop)
      (O : Ordered R) (a : A) (b : A) (s : Menge.Ordered A),
      Menge.Ordered.ceiling a s = Some b
      <-> Menge.Ordered.Proposition.BelongsTo b s
          /\ Closure.Reflexive R a b
          /\ (forall (c : A),
                R c b -> Closure.Reflexive R a c -> \neg (Menge.Ordered.Proposition.BelongsTo c s))
  := @Menge.Ordered.Law.ceiling.specification.

Example types_collection_all_computes_multiset_avl_count
  : Multiset.Avl.count 1%n0
      (((1%n0 :: 2%n0 :: 1%n0 :: [])%list \into Multiset.Avl Nat0))
    = 2%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_collection_all_computes_multiset_avl_size
  : Multiset.Avl.size
      (((1%n0 :: 2%n0 :: 1%n0 :: [])%list \into Multiset.Avl Nat0))
    = 3%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_collection_all_computes_multiset_avl_into_list
  : ((2%n0 :: 1%n0 :: 2%n0 :: [])%list \into Multiset.Avl Nat0) \into \List[Nat0]
    =(1%n0 :: 2%n0 :: 2%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_multiset_avl_intersection
  : (Multiset.Avl.intersection
      ((1%n0 :: 1%n0 :: 2%n0 :: [])%list \into Multiset.Avl Nat0)
      ((1%n0 :: 3%n0 :: [])%list \into Multiset.Avl Nat0)) \into \List[Nat0]
    = (1%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_multiset_avl_difference
  : (Multiset.Avl.difference
      ((1%n0 :: 1%n0 :: 2%n0 :: [])%list \into Multiset.Avl Nat0)
      ((1%n0 :: [])%list \into Multiset.Avl Nat0)) \into \List[Nat0]
    = (1%n0 :: 2%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_multiset_avl_included_in
  : Multiset.Avl.included_in
      (((1%n0 :: [])%list \into Multiset.Avl Nat0))
      (((1%n0 :: 1%n0 :: 2%n0 :: [])%list \into Multiset.Avl Nat0))
    = true
  := Identity.reflexivity _.

Example types_collection_all_computes_multiset_avl_included_in_refusal
  : Multiset.Avl.included_in
      (((1%n0 :: 1%n0 :: [])%list \into Multiset.Avl Nat0))
      (((1%n0 :: [])%list \into Multiset.Avl Nat0))
    = false
  := Identity.reflexivity _.

Example types_collection_all_computes_multiset_avl_belongs_to
  : Multiset.Avl.belongs_to 2%n0
      (((1%n0 :: 2%n0 :: 1%n0 :: [])%list \into Multiset.Avl Nat0))
    = true
    /\ Multiset.Avl.belongs_to 3%n0
        (((1%n0 :: 2%n0 :: 1%n0 :: [])%list \into Multiset.Avl Nat0))
        = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_multiset_avl_distinct
  : (Multiset.Avl.distinct
      ((1%n0 :: 2%n0 :: 1%n0 :: 1%n0 :: [])%list \into Multiset.Avl Nat0)) \into \List[Nat0]
    = (1%n0 :: 2%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_multiset_avl_filter
  : (Multiset.Avl.filter Nat0.test.even
      ((1%n0 :: 2%n0 :: 3%n0 :: 2%n0 :: [])%list \into Multiset.Avl Nat0)) \into \List[Nat0]
    = (2%n0 :: 2%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_multiset_avl_membership_specification
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (a : K)
        (x : Multiset.Avl K),
      Multiset.Avl.Proposition.BelongsTo a x <-> ~ (Multiset.Avl.count a x = Nat0.Fast.Zero)
  := @Multiset.Avl.Law.membership.specification.

Example types_collection_all_delivers_multiset_avl_distinct_specification
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (x : Multiset.Avl K)
        (u : K),
      Multiset.Avl.count u (Multiset.Avl.distinct x)
      = Support.iverson Nat0.Fast.Zero 1%nat0_fast (Multiset.Avl.belongs_to u x)
  := @Multiset.Avl.Law.distinct.specification.

Example types_collection_all_delivers_multiset_avl_filtering_specification
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R)
      (p : K -> Bool) (x : Multiset.Avl K) (u : K),
      Multiset.Avl.count u (Multiset.Avl.filter p x)
      = Support.iverson Nat0.Fast.Zero (Multiset.Avl.count u x) (p u)
  := @Multiset.Avl.Law.filtering.specification.

Example types_collection_all_delivers_multiset_avl_membership_reflection
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (a : K)
        (x : Multiset.Avl K),
      Assert (Multiset.Avl.belongs_to a x) <-> Multiset.Avl.Proposition.BelongsTo a x
  := @Multiset.Avl.Law.membership.reflection.

Example types_collection_all_delivers_multiset_avl_union_specification
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R)
      (x : Multiset.Avl K) (y : Multiset.Avl K) (u : K),
      Multiset.Avl.count u (Multiset.Avl.union x y)
      = (Multiset.Avl.count u x + Multiset.Avl.count u y)%nat0_fast
  := @Multiset.Avl.Law.union.specification.

Example types_collection_all_delivers_multiset_avl_intersection_specification
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R)
      (x : Multiset.Avl K) (y : Multiset.Avl K) (u : K),
      Multiset.Avl.count u (Multiset.Avl.intersection x y)
      = \min (Multiset.Avl.count u x) (Multiset.Avl.count u y)
  := @Multiset.Avl.Law.intersection.specification.

Example types_collection_all_delivers_multiset_avl_inclusion_reflection
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R)
      (x : Multiset.Avl K) (y : Multiset.Avl K),
      Multiset.Avl.included_in x y = true
      <-> (forall (a : K), (Multiset.Avl.count a x <= Multiset.Avl.count a y)%nat0_fast)
  := @Multiset.Avl.Law.inclusion.reflection.

Example types_collection_all_delivers_multiset_avl_size_specification
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R)
      (x : Multiset.Avl A),
      \cardinality x = Multiset.Avl.size x
  := @Multiset.Avl.Law.size.specification.

Example types_collection_all_delivers_multiset_avl_size_insertion
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R)
      (a : K) (x : Multiset.Avl K),
      Multiset.Avl.size (Multiset.Avl.insert a x) = Nat0.Fast.increment (Multiset.Avl.size x)
  := @Multiset.Avl.Law.size.insertion.

Example types_collection_all_delivers_multiset_avl_insertion_congruence
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R)
      (a : K) (x : Multiset.Avl K) (x' : Multiset.Avl K),
      Multiset.Avl.Proposition.Equivalent x x' ->
      Multiset.Avl.Proposition.Equivalent (Multiset.Avl.insert a x) (Multiset.Avl.insert a x')
  := @Multiset.Avl.Law.insertion.congruence.

Example types_collection_all_delivers_multiset_avl_conversion_from_specification
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R)
      (l : List K) (u : K),
      Multiset.Avl.count u (l \into Multiset.Avl K)
      = List.count (fun (b : K) . (b == u)) l
  := @Multiset.Avl.Law.conversion.from.specification.

Example types_collection_all_delivers_multiset_avl_conversion_into_specification
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R)
      (x : Multiset.Avl K) (u : K),
      List.count (fun (b : K) . (b == u)) (x \into \List[K])
      = Multiset.Avl.count u x
  := @Multiset.Avl.Law.conversion.into.specification.

Example types_collection_all_computes_multiset_avl_supremum
  : Multiset.Avl.count 1%n0
      (Multiset.Avl.union
        (((1%n0 :: [])%list \into Multiset.Avl Nat0))
        (((1%n0 :: [])%list \into Multiset.Avl Nat0)))
    = 2%nat0_fast_decimal
    /\ Multiset.Avl.count 1%n0
        (Multiset.Avl.supremum
          (((1%n0 :: [])%list \into Multiset.Avl Nat0))
          (((1%n0 :: [])%list \into Multiset.Avl Nat0)))
        = 1%nat0_fast_decimal
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_multiset_avl_supremum_into_list
  : (Multiset.Avl.supremum
      ((1%n0 :: 1%n0 :: 2%n0 :: [])%list \into Multiset.Avl Nat0)
      ((1%n0 :: 3%n0 :: [])%list \into Multiset.Avl Nat0)) \into \List[Nat0]
    = (1%n0 :: 1%n0 :: 2%n0 :: 3%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_multiset_avl_supremum_specification
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R)
      (x : Multiset.Avl K) (y : Multiset.Avl K) (u : K),
      Multiset.Avl.count u (Multiset.Avl.supremum x y)
      = \max (Multiset.Avl.count u x) (Multiset.Avl.count u y)
  := @Multiset.Avl.Law.supremum.specification.

Example types_collection_all_delivers_multiset_avl_supremum_congruence
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R)
      (x : Multiset.Avl K) (x' : Multiset.Avl K) (y : Multiset.Avl K) (y' : Multiset.Avl K),
      Multiset.Avl.Proposition.Equivalent x x' ->
      Multiset.Avl.Proposition.Equivalent y y' ->
      Multiset.Avl.Proposition.Equivalent
        (Multiset.Avl.supremum x y) (Multiset.Avl.supremum x' y')
  := @Multiset.Avl.Law.supremum.congruence.

Example types_collection_all_delivers_multiset_avl_supremum_characterization
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R)
      (x : Multiset.Avl K) (y : Multiset.Avl K) (z : Multiset.Avl K),
      Multiset.Avl.Proposition.IncludedIn (Multiset.Avl.supremum x y) z
      <-> (Multiset.Avl.Proposition.IncludedIn x z /\ Multiset.Avl.Proposition.IncludedIn y z)
  := @Multiset.Avl.Law.supremum.characterization.

Example types_collection_all_delivers_multiset_avl_intersection_infimum
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R)
      (x : Multiset.Avl K) (y : Multiset.Avl K) (z : Multiset.Avl K),
      Multiset.Avl.Proposition.IncludedIn z (Multiset.Avl.intersection x y)
      <-> (Multiset.Avl.Proposition.IncludedIn z x /\ Multiset.Avl.Proposition.IncludedIn z y)
  := @Multiset.Avl.Law.intersection.infimum.

Example types_collection_all_delivers_multiset_avl_inclusion_reflexivity
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (x : Multiset.Avl K),
        Multiset.Avl.Proposition.IncludedIn x x
  := @Multiset.Avl.Law.inclusion.reflexivity.

Example types_collection_all_delivers_multiset_avl_inclusion_transitivity
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (x : Multiset.Avl K)
        (y : Multiset.Avl K)
      (z : Multiset.Avl K),
      Multiset.Avl.Proposition.IncludedIn x y -> Multiset.Avl.Proposition.IncludedIn y z -> Multiset.Avl.Proposition.IncludedIn x z
  := @Multiset.Avl.Law.inclusion.transitivity.

Example types_collection_all_delivers_multiset_avl_inclusion_bottom
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (x : Multiset.Avl K),
      Multiset.Avl.Proposition.IncludedIn Multiset.Avl.empty x
  := @Multiset.Avl.Law.inclusion.bottom.

Example types_collection_all_delivers_multiset_avl_sized
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (x : Multiset.Avl K),
      Sized.cardinality x = Multiset.Avl.size x
  := fun (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (x : Multiset.Avl K) .
      Identity.reflexivity (Multiset.Avl.size x).

Example types_collection_all_delivers_multiset_avl_membership
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (a : K)
        (x : Multiset.Avl K),
      Multiset.Avl.Proposition.BelongsTo a x = (Multiset.Avl.Proposition.BelongsTo a x)
  := fun (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (a : K)
    (x : Multiset.Avl K) .
      Identity.reflexivity (Multiset.Avl.Proposition.BelongsTo a x).

Example types_collection_all_computes_multiset_avl_iterable
  : List.collect
      (Iterable.seed (((2%n0 :: 1%n0 :: 2%n0 :: [])%list \into Multiset.Avl Nat0)))
    = (1%n0 :: 2%n0 :: 2%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_multiset_avl_iteration_specification
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (x : Multiset.Avl K),
      List.collect (Iterable.seed x) = x \into \List[K]
  := @Multiset.Avl.Law.iteration.specification.

Example types_collection_all_delivers_multiset_avl_proposition_belongs_to
  : Multiset.Avl.Proposition.BelongsTo 2%n0 ((1%n0 :: 2%n0 :: 1%n0 :: [])%list \into Multiset.Avl Nat0).
Proof.
  intro e.
  let proof f
    : 1%nat0_fast = 0%nat0_fast
    := &e.
  ex &f quodlibet.
Qed.

Example types_collection_all_computes_multiset_avl_cardinality
  : Sized.cardinality (Multiset.Avl.insert 1%n0 (Multiset.Avl.singleton 1%n0)) = 2%nat0_fast_decimal
  := Identity.reflexivity _.

Fail Example types_collection_all_refuses_multiset_avl_as_map
  : Map.Avl Nat0 Nat.Fast
  := Multiset.Avl.singleton 1%n0.

Example types_collection_all_computes_multiset_ordered_cardinality
  : Sized.cardinality (Multiset.Ordered.insert 1%n0 (Multiset.Ordered.singleton 1%n0))
    = 2%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_collection_all_computes_multiset_ordered_count
  : Multiset.Ordered.count 1%n0
    (((1%n0 :: 2%n0 :: 1%n0 :: [])%list \into Multiset.Ordered Nat0))
    = 2%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_collection_all_computes_multiset_ordered_size
  : Multiset.Ordered.size (((1%n0 :: 2%n0 :: 1%n0 :: [])%list \into Multiset.Ordered Nat0))
    = 3%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_collection_all_computes_multiset_ordered_union
  : Multiset.Ordered.count 1%n0
    (Multiset.Ordered.union (((1%n0 :: 2%n0 :: 1%n0 :: [])%list \into Multiset.Ordered Nat0))
      (((1%n0 :: 3%n0 :: [])%list \into Multiset.Ordered Nat0)))
    = 3%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_collection_all_computes_multiset_ordered_intersection
  : Multiset.Ordered.count 1%n0
    (Multiset.Ordered.intersection
      (((1%n0 :: 2%n0 :: 1%n0 :: [])%list \into Multiset.Ordered Nat0))
      (((1%n0 :: 3%n0 :: [])%list \into Multiset.Ordered Nat0)))
    = 1%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_collection_all_computes_multiset_ordered_supremum
  : Multiset.Ordered.count 1%n0
    (Multiset.Ordered.supremum
      (((1%n0 :: 2%n0 :: 1%n0 :: [])%list \into Multiset.Ordered Nat0))
      (((1%n0 :: 3%n0 :: [])%list \into Multiset.Ordered Nat0)))
    = 2%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_collection_all_computes_multiset_ordered_difference
  : Multiset.Ordered.count 1%n0
    (Multiset.Ordered.difference
      (((1%n0 :: 2%n0 :: 1%n0 :: [])%list \into Multiset.Ordered Nat0))
      (((1%n0 :: 3%n0 :: [])%list \into Multiset.Ordered Nat0)))
    = 1%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_collection_all_computes_multiset_ordered_belongs_to
  : Multiset.Ordered.belongs_to 2%n0
    (((1%n0 :: 2%n0 :: 1%n0 :: [])%list \into Multiset.Ordered Nat0))
    = true
    /\ Multiset.Ordered.belongs_to 3%n0
      (((1%n0 :: 2%n0 :: 1%n0 :: [])%list \into Multiset.Ordered Nat0))
      = false
  := Conjunction.introduction (Identity.reflexivity _) (Identity.reflexivity _).

Example types_collection_all_computes_multiset_ordered_included_in
  : Multiset.Ordered.included_in (((1%n0 :: [])%list \into Multiset.Ordered Nat0))
    (((1%n0 :: 2%n0 :: 1%n0 :: [])%list \into Multiset.Ordered Nat0))
    = true
    /\ Multiset.Ordered.included_in
      (((1%n0 :: 2%n0 :: 1%n0 :: [])%list \into Multiset.Ordered Nat0))
      (((1%n0 :: 3%n0 :: [])%list \into Multiset.Ordered Nat0))
      = false
  := Conjunction.introduction (Identity.reflexivity _) (Identity.reflexivity _).

Example types_collection_all_computes_multiset_cardinality
  : Sized.cardinality (Multiset.insert 1%n0 (Multiset.singleton 1%n0)) = 2%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_collection_all_computes_multiset_count
  : Multiset.count 1%n0 (((1%n0 :: 2%n0 :: 1%n0 :: [])%list \into Multiset Nat0))
    = 2%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_collection_all_computes_multiset_size
  : Multiset.size (((1%n0 :: 2%n0 :: 1%n0 :: [])%list \into Multiset Nat0))
    = 3%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_collection_all_computes_multiset_union
  : Multiset.count 1%n0
    (Multiset.union (((1%n0 :: 2%n0 :: 1%n0 :: [])%list \into Multiset Nat0))
      (((1%n0 :: 3%n0 :: [])%list \into Multiset Nat0)))
    = 3%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_collection_all_computes_multiset_intersection
  : Multiset.count 1%n0
    (Multiset.intersection (((1%n0 :: 2%n0 :: 1%n0 :: [])%list \into Multiset Nat0))
      (((1%n0 :: 3%n0 :: [])%list \into Multiset Nat0)))
    = 1%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_collection_all_computes_multiset_supremum
  : Multiset.count 1%n0
    (Multiset.supremum (((1%n0 :: 2%n0 :: 1%n0 :: [])%list \into Multiset Nat0))
      (((1%n0 :: 3%n0 :: [])%list \into Multiset Nat0)))
    = 2%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_collection_all_computes_multiset_difference
  : Multiset.count 1%n0
    (Multiset.difference (((1%n0 :: 2%n0 :: 1%n0 :: [])%list \into Multiset Nat0))
      (((1%n0 :: 3%n0 :: [])%list \into Multiset Nat0)))
    = 1%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_collection_all_computes_multiset_belongs_to
  : Multiset.belongs_to 2%n0 (((1%n0 :: 2%n0 :: 1%n0 :: [])%list \into Multiset Nat0)) = true
    /\ Multiset.belongs_to 3%n0 (((1%n0 :: 2%n0 :: 1%n0 :: [])%list \into Multiset Nat0))
      = false
  := Conjunction.introduction (Identity.reflexivity _) (Identity.reflexivity _).

Example types_collection_all_computes_multiset_included_in
  : Multiset.included_in (((1%n0 :: [])%list \into Multiset Nat0))
    (((1%n0 :: 2%n0 :: 1%n0 :: [])%list \into Multiset Nat0))
    = true
    /\ Multiset.included_in (((1%n0 :: 2%n0 :: 1%n0 :: [])%list \into Multiset Nat0))
      (((1%n0 :: 3%n0 :: [])%list \into Multiset Nat0))
      = false
  := Conjunction.introduction (Identity.reflexivity _) (Identity.reflexivity _).

Example types_collection_all_computes_multiset_ordered_equal_to
  : Multiset.Ordered.equal_to (((1%n0 :: 2%n0 :: [])%list \into Multiset.Ordered Nat0))
      (((2%n0 :: 1%n0 :: [])%list \into Multiset.Ordered Nat0))
    = true
  := Identity.reflexivity _.

Example types_collection_all_computes_multiset_equal_to
  : Multiset.equal_to (((1%n0 :: 2%n0 :: [])%list \into Multiset Nat0))
      (((2%n0 :: 1%n0 :: [])%list \into Multiset Nat0))
    = true
  := Identity.reflexivity _.

Example types_collection_all_delivers_map_avl
  : Map.Avl Nat0 Bool
  := Map.Avl.empty.

Example types_collection_all_computes_map_avl_into_list
  : (Map.Avl.insert (2%n0 \product false)
      (Map.Avl.insert (3%n0 \product true)
        (Map.Avl.insert (1%n0 \product true)
          (Map.Avl.insert (2%n0 \product true) (Map.Avl.empty)))))
      \into \List[Nat0 \Product Bool]
    =((1%n0 \product true)
        :: (2%n0 \product false)
        :: (3%n0 \product true)
        :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_map_avl_find
  : Map.Avl.find 2%n0
      (Map.Avl.insert (2%n0 \product false)
        (Map.Avl.insert (3%n0 \product true)
          (Map.Avl.insert (1%n0 \product true)
            (Map.Avl.insert (2%n0 \product true) (Map.Avl.empty)))))
    = Some false
    /\ Map.Avl.find 4%n0
        (Map.Avl.insert (2%n0 \product false)
          (Map.Avl.insert (3%n0 \product true)
            (Map.Avl.insert (1%n0 \product true)
              (Map.Avl.insert (2%n0 \product true) (Map.Avl.empty)))))
        = None
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_list_ordered
  : Ordered (List.Proposition.Precedes Nat0.Proposition.LessThan)
  := _.

Example types_collection_all_delivers_product_ordered
  : Ordered (Product.Proposition.Precedes Nat0.Proposition.LessThan Nat0.Proposition.LessThan)
  := _.

Example types_collection_all_computes_product_compare
  : ((1%n0 \product 5%n0) <=> (2%n0 \product 0%n0))
    = Comparison.Less
    /\ ((1%n0 \product 5%n0) <=> (1%n0 \product 3%n0))
        = Comparison.Greater
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_map_avl_find_list_key
  : Map.Avl.find (1%n0 :: 2%n0 :: [])%list
      (Map.Avl.insert ((1%n0 :: 2%n0 :: [])%list \product true)
        (Map.Avl.insert ((1%n0 :: [])%list \product false)
          Map.Avl.empty))
    = Some true
    /\ Map.Avl.find (2%n0 :: [])%list
        (Map.Avl.insert ((1%n0 :: 2%n0 :: [])%list \product true)
          (Map.Avl.insert ((1%n0 :: [])%list \product false)
            Map.Avl.empty))
        = None
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_map_avl_find_product_key
  : Map.Avl.find (1%n0 \product 2%n0)
      (Map.Avl.insert ((1%n0 \product 2%n0) \product true)
        (Map.Avl.insert ((2%n0 \product 1%n0) \product false)
          Map.Avl.empty))
    = Some true
    /\ Map.Avl.find (1%n0 \product 1%n0)
        (Map.Avl.insert ((1%n0 \product 2%n0) \product true)
          (Map.Avl.insert ((2%n0 \product 1%n0) \product false)
            Map.Avl.empty))
        = None
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

(* [==] reads the pairs, not the trees: the first two maps take their keys in
 * two orders, and the last two differ in a value and in a key.
 *)
Example types_collection_all_computes_map_avl_equality
  : ((Map.Avl.insert (4%n0 \product 40%n0) (Map.Avl.insert (3%n0 \product 30%n0)
        (Map.Avl.insert (2%n0 \product 20%n0)
          (Map.Avl.insert (1%n0 \product 10%n0) (Map.Avl.empty)))))
      == (Map.Avl.insert (3%n0 \product 30%n0) (Map.Avl.insert (4%n0 \product 40%n0)
        (Map.Avl.insert (2%n0 \product 20%n0)
          (Map.Avl.insert (1%n0 \product 10%n0) (Map.Avl.empty))))))
    = true
    /\ ((Map.Avl.insert (1%n0 \product 10%n0) (Map.Avl.empty))
        == (Map.Avl.insert (1%n0 \product 20%n0) (Map.Avl.empty)))
        = false
    /\ ((Map.Avl.insert (1%n0 \product 10%n0) (Map.Avl.empty))
        ==
          (Map.Avl.insert (2%n0 \product 20%n0)
            (Map.Avl.insert (1%n0 \product 10%n0) (Map.Avl.empty))))
        = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_map_avl_equivalent_setoid
  : Setoid (@Map.Avl.Proposition.Equivalent Nat0 _ _ _ Bool)
  := _.

Example types_collection_all_delivers_map_avl_equivalent_setoid_decidable
  : Setoid.Decidable (@Map.Avl.Proposition.Equivalent Nat0 _ _ _ Bool)
  := _.

Example types_collection_all_delivers_map_avl_equality_reflection
  : forall (m1 : Map.Avl Nat0 Nat0) (m2 : Map.Avl Nat0 Nat0),
      (m1 == m2) = true <-> Map.Avl.Proposition.Equivalent m1 m2
  := Map.Avl.Law.equality.reflection.

Example types_collection_all_delivers_map_avl_insertion_commutation
  : forall (j : Nat0) (k : Nat0) (v : Bool) (w : Bool) (m : Map.Avl Nat0 Bool),
      ~ (j = k) ->
      Map.Avl.Proposition.Equivalent
        (Map.Avl.insert (j \product v) (Map.Avl.insert (k \product w) m))
          (Map.Avl.insert (k \product w) (Map.Avl.insert (j \product v) m))
  := Map.Avl.Law.insertion.commutation.

Example types_collection_all_delivers_map_avl_insertion_congruence
  : forall (k : Nat0) (v : Bool) (m1 : Map.Avl Nat0 Bool) (m2 : Map.Avl Nat0 Bool),
      Map.Avl.Proposition.Equivalent m1 m2 ->
      Map.Avl.Proposition.Equivalent (Map.Avl.insert (k \product v) m1) (Map.Avl.insert (k \product v) m2)
  := Map.Avl.Law.insertion.congruence.

Example types_collection_all_delivers_map_avl_removing_congruence
  : forall (k : Nat0) (m1 : Map.Avl Nat0 Bool) (m2 : Map.Avl Nat0 Bool),
      Map.Avl.Proposition.Equivalent m1 m2 ->
      Map.Avl.Proposition.Equivalent (Map.Avl.remove k m1) (Map.Avl.remove k m2)
  := Map.Avl.Law.removing.congruence.

Example types_collection_all_delivers_map_avl_mapping_congruence
  : forall (f : Bool -> Nat0) (m1 : Map.Avl Nat0 Bool) (m2 : Map.Avl Nat0 Bool),
      Map.Avl.Proposition.Equivalent m1 m2 ->
      Map.Avl.Proposition.Equivalent (Map.Avl.map f m1) (Map.Avl.map f m2)
  := Map.Avl.Law.mapping.congruence.

Example types_collection_all_delivers_map_avl_filtering_congruence
  : forall (p : Nat0 -> Bool -> Bool) (m1 : Map.Avl Nat0 Bool)
      (m2 : Map.Avl Nat0 Bool),
      Map.Avl.Proposition.Equivalent m1 m2 ->
      Map.Avl.Proposition.Equivalent (Map.Avl.filter p m1) (Map.Avl.filter p m2)
  := Map.Avl.Law.filtering.congruence.

Example types_collection_all_computes_map_avl_belongs_to
  : Map.Avl.belongs_to 3%n0
      (Map.Avl.insert (2%n0 \product false)
        (Map.Avl.insert (3%n0 \product true)
          (Map.Avl.insert (1%n0 \product true)
            (Map.Avl.insert (2%n0 \product true) (Map.Avl.empty)))))
    = true
    /\ Map.Avl.belongs_to 4%n0
        (Map.Avl.insert (2%n0 \product false)
          (Map.Avl.insert (3%n0 \product true)
            (Map.Avl.insert (1%n0 \product true)
              (Map.Avl.insert (2%n0 \product true) (Map.Avl.empty)))))
        = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_map_avl_size
  : Map.Avl.size
      (Map.Avl.insert (2%n0 \product false)
        (Map.Avl.insert (3%n0 \product true)
          (Map.Avl.insert (1%n0 \product true)
            (Map.Avl.insert (2%n0 \product true) (Map.Avl.empty)))))
    = 3%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_collection_all_computes_map_avl_remove
  : (Map.Avl.remove 2%n0
      (Map.Avl.insert (3%n0 \product true)
        (Map.Avl.insert (1%n0 \product true)
          (Map.Avl.insert (2%n0 \product true) (Map.Avl.empty)))))
      \into \List[Nat0 \Product Bool]
    = ((1%n0 \product true) :: (3%n0 \product true) :: [])%list
    /\ Map.Avl.find 2%n0
        (Map.Avl.remove 2%n0
          (Map.Avl.insert (3%n0 \product true)
            (Map.Avl.insert (1%n0 \product true)
              (Map.Avl.insert (2%n0 \product true) (Map.Avl.empty)))))
        = None
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_map_avl_tree_insertion_projection
  : forall (K : Type) (V : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R),
      forall (k : K) (v : V) (t : Tree.Avl (Product K V)),
        Tree.Avl.map \pi_1 (Map.Avl.tree.insert k v t)
        = Tree.Avl.insert k (Tree.Avl.map \pi_1 t)
  := @Map.Avl.Law.tree.insertion.projection.

Example types_collection_all_delivers_map_avl_tree_insertion_validity
  : forall (K : Type) (V : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R),
      forall (k : K) (v : V) (t : Tree.Avl (Product K V)),
        Assert (Tree.Avl.test.valid (Tree.Avl.map \pi_1 t)) ->
        Assert (Tree.Avl.test.valid (Tree.Avl.map \pi_1 (Map.Avl.tree.insert k v t)))
  := @Map.Avl.Law.tree.insertion.validity.

Example types_collection_all_delivers_map_avl_tree_removing_projection
  : forall (K : Type) (V : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (k : K)
        (t : Tree.Avl (Product K V)),
      Tree.Avl.map \pi_1 (Map.Avl.tree.remove k t)
      = Tree.Avl.remove k (Tree.Avl.map \pi_1 t)
  := @Map.Avl.Law.tree.removing.projection.

Example types_collection_all_delivers_map_avl_tree_removing_validity
  : forall (K : Type) (V : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R),
      forall (k : K) (t : Tree.Avl (Product K V)),
        Assert (Tree.Avl.test.valid (Tree.Avl.map \pi_1 t)) ->
        Assert (Tree.Avl.test.valid (Tree.Avl.map \pi_1 (Map.Avl.tree.remove k t)))
  := @Map.Avl.Law.tree.removing.validity.

Example types_collection_all_delivers_map_avl_tree_insertion_membership
  : forall (K : Type) (V : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R),
      forall (k : K) (v : V) (t : Tree.Avl (Product K V)) (p : Product K V),
        Tree.Avl.Proposition.Ordered R (Tree.Avl.map \pi_1 t) ->
        (Tree.Binary.Proposition.BelongsTo p ((Map.Avl.tree.insert k v t) \into Tree.Binary (K \Product V))
          <-> p = (k \product v)
              \/ (Tree.Binary.Proposition.BelongsTo p (t \into Tree.Binary (K \Product V))
                  /\ ~ (\pi_1 p = k)))
  := @Map.Avl.Law.tree.insertion.membership.

Example types_collection_all_delivers_map_avl_tree_removing_membership
  : forall (K : Type) (V : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R),
      forall (k : K) (t : Tree.Avl (Product K V)) (p : Product K V),
        Tree.Avl.Proposition.Ordered R (Tree.Avl.map \pi_1 t) ->
        (Tree.Binary.Proposition.BelongsTo p ((Map.Avl.tree.remove k t) \into Tree.Binary (K \Product V))
          <-> Tree.Binary.Proposition.BelongsTo p (t \into Tree.Binary (K \Product V)) /\ ~ (\pi_1 p = k))
  := @Map.Avl.Law.tree.removing.membership.

Example types_collection_all_delivers_map_avl_tree_search_specification
  : forall (K : Type) (V : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R),
      forall (k : K) (v : V) (t : Tree.Avl (Product K V)),
        Tree.Avl.Proposition.Ordered R (Tree.Avl.map \pi_1 t) ->
        (Map.Avl.tree.find k t = Some v
          <-> Tree.Binary.Proposition.BelongsTo (k \product v) (t \into Tree.Binary (K \Product V)))
  := @Map.Avl.Law.tree.search.specification.

Example types_collection_all_delivers_map_avl_conversion_injectivity
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (V : Type)
      (m1 : Map.Avl K V) (m2 : Map.Avl K V),
      m1 \into Tree.Avl (K \Product V) = m2 \into Tree.Avl (K \Product V) -> m1 = m2
  := @Map.Avl.Law.conversion.injectivity.

Example types_collection_all_delivers_map_avl_conversion_size
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (V : Type)
        (m : Map.Avl K V),
      List.length (m \into \List[K \Product V]) = Map.Avl.size m
  := @Map.Avl.Law.conversion.size.

Example types_collection_all_delivers_map_avl_conversion_order
  : forall (K : Type) (E : Comparable K) (V : Type) (R : K -> K -> Prop)
      (O : Ordered R) (m : Map.Avl K V),
      List.Proposition.Sorted
        (fun (p : Product K V) (q : Product K V) .
          R (\pi_1 p) (\pi_1 q))
        (m \into \List[K \Product V])
  := @Map.Avl.Law.conversion.order.

Example types_collection_all_delivers_map_avl_order
  : forall (K : Type) (E : Comparable K) (V : Type) (R : K -> K -> Prop)
      (O : Ordered R) (m : Map.Avl K V),
      Tree.Avl.Proposition.Ordered R (Tree.Avl.map \pi_1 (m \into Tree.Avl (K \Product V)))
  := @Map.Avl.Law.order.

Example types_collection_all_delivers_map_avl_emptiness
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (V : Type) (k : K),
      Map.Avl.find k (@Map.Avl.empty K E R O V) = None
  := @Map.Avl.Law.empty.search.

Example types_collection_all_delivers_map_avl_membership_projection
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (V : Type) (k : K)
        (m : Map.Avl K V),
      Map.Avl.belongs_to k m
      = Tree.Avl.belongs_to k (Tree.Avl.map \pi_1 (m \into Tree.Avl (K \Product V)))
  := @Map.Avl.Law.membership.projection.

Example types_collection_all_delivers_map_avl_membership_specification
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (V : Type) (k : K)
        (m : Map.Avl K V),
      Map.Avl.Proposition.BelongsTo k m <-> (forsome (v : V), Map.Avl.find k m = Some v)
  := @Map.Avl.Law.membership.specification.

Example types_collection_all_delivers_map_avl_insertion_retrieval
  : forall (K : Type) (E : Comparable K) (V : Type) (R : K -> K -> Prop)
      (O : Ordered R) (k : K) (v : V) (m : Map.Avl K V),
      Map.Avl.find k (Map.Avl.insert (k \product v) m) = Some v
  := @Map.Avl.Law.insertion.retrieval.

Example types_collection_all_delivers_map_avl_insertion_independence
  : forall (K : Type) (E : Comparable K) (V : Type) (R : K -> K -> Prop)
      (O : Ordered R) (j : K) (k : K) (v : V) (m : Map.Avl K V),
      ~ (j = k) -> Map.Avl.find j (Map.Avl.insert (k \product v) m) = Map.Avl.find j m
  := @Map.Avl.Law.insertion.independence.

Example types_collection_all_delivers_map_avl_size_specification
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (V : Type)
      (m : Map.Avl K V),
      \cardinality m = Map.Avl.size m
  := @Map.Avl.Law.size.specification.

Example types_collection_all_delivers_map_avl_insertion_size_growth
  : forall (K : Type) (E : Comparable K) (V : Type) (R : K -> K -> Prop)
      (O : Ordered R) (k : K) (v : V) (m : Map.Avl K V),
      \neg (Map.Avl.Proposition.BelongsTo k m) ->
      Map.Avl.size (Map.Avl.insert (k \product v) m) = (\increment (Map.Avl.size m))%nat0_fast
  := @Map.Avl.Law.insertion.size.growth.

Example types_collection_all_delivers_map_avl_insertion_size_invariance
  : forall (K : Type) (E : Comparable K) (V : Type) (R : K -> K -> Prop)
      (O : Ordered R) (k : K) (v : V) (m : Map.Avl K V),
      Map.Avl.Proposition.BelongsTo k m -> Map.Avl.size (Map.Avl.insert (k \product v) m) = Map.Avl.size m
  := @Map.Avl.Law.insertion.size.invariance.

Example types_collection_all_delivers_map_avl_removing_absence
  : forall (K : Type) (E : Comparable K) (V : Type) (R : K -> K -> Prop)
      (O : Ordered R) (k : K) (m : Map.Avl K V),
      Map.Avl.find k (Map.Avl.remove k m) = None
  := @Map.Avl.Law.removing.absence.

Example types_collection_all_delivers_map_avl_removing_independence
  : forall (K : Type) (E : Comparable K) (V : Type) (R : K -> K -> Prop)
      (O : Ordered R) (j : K) (k : K) (m : Map.Avl K V),
      ~ (j = k) -> Map.Avl.find j (Map.Avl.remove k m) = Map.Avl.find j m
  := @Map.Avl.Law.removing.independence.

Example types_collection_all_delivers_map_avl_removing_size_shrinkage
  : forall (K : Type) (E : Comparable K) (V : Type) (R : K -> K -> Prop)
      (O : Ordered R) (k : K) (m : Map.Avl K V),
      Map.Avl.Proposition.BelongsTo k m -> (\increment (Map.Avl.size (Map.Avl.remove k m)))%nat0_fast = Map.Avl.size m
  := @Map.Avl.Law.removing.size.shrinkage.

Example types_collection_all_delivers_map_avl_removing_size_invariance
  : forall (K : Type) (E : Comparable K) (V : Type) (R : K -> K -> Prop)
      (O : Ordered R) (k : K) (m : Map.Avl K V),
      \neg (Map.Avl.Proposition.BelongsTo k m) -> Map.Avl.size (Map.Avl.remove k m) = Map.Avl.size m
  := @Map.Avl.Law.removing.size.invariance.

Example types_collection_all_computes_map_avl_from_list
  : (((2%n0 \product true)
        :: (1%n0 \product false)
        :: (2%n0 \product false)
        :: [])%list \into Map.Avl Nat0 Bool) \into \List[Nat0 \Product Bool]
    = ((1%n0 \product false) :: (2%n0 \product false) :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_map_avl_conversion_list_case_base
  : forall (K : Type) (E : Comparable K) (V : Type) (R : K -> K -> Prop)
      (O : Ordered R),
      ([]%list \into Map.Avl K V) = Map.Avl.empty
  := @Map.Avl.Law.conversion.list.case.base.

Example types_collection_all_delivers_map_avl_conversion_list_appending
  : forall (K : Type) (E : Comparable K) (V : Type) (R : K -> K -> Prop)
      (O : Ordered R) (l : List (Product K V)) (p : Product K V),
      (List.append p l) \into Map.Avl K V
      = Map.Avl.insert ((\pi_1 p) \product (\pi_2 p)) (l \into Map.Avl K V)
  := @Map.Avl.Law.conversion.list.appending.

Example types_collection_all_delivers_map_avl_conversion_list_retrieval
  : forall (K : Type) (E : Comparable K) (V : Type) (R : K -> K -> Prop)
      (O : Ordered R) (l : List (Product K V)) (k : K) (v : V),
      Map.Avl.find k ((List.append (k \product v) l) \into Map.Avl K V)
      = Some v
  := @Map.Avl.Law.conversion.list.retrieval.

Example types_collection_all_delivers_map_avl_conversion_list_independence
  : forall (K : Type) (E : Comparable K) (V : Type) (R : K -> K -> Prop)
      (O : Ordered R) (l : List (Product K V)) (p : Product K V) (j : K),
      ~ (j = \pi_1 p) ->
      Map.Avl.find j ((List.append p l) \into Map.Avl K V)
      = Map.Avl.find j (l \into Map.Avl K V)
  := @Map.Avl.Law.conversion.list.independence.

Example types_collection_all_computes_map_avl_keys_values_fold
  : Map.Avl.keys.list
      (Map.Avl.insert (2%n0 \product false)
        (Map.Avl.insert (3%n0 \product true)
          (Map.Avl.insert (1%n0 \product true)
            (Map.Avl.insert (2%n0 \product true) (Map.Avl.empty)))))
    = (1%n0 :: 2%n0 :: 3%n0 :: [])%list
    /\ Map.Avl.values
        (Map.Avl.insert (2%n0 \product false)
          (Map.Avl.insert (3%n0 \product true)
            (Map.Avl.insert (1%n0 \product true)
              (Map.Avl.insert (2%n0 \product true) (Map.Avl.empty)))))
        = (true :: false :: true :: [])%list
    /\ Map.Avl.fold
        (fun (acc : Nat0) (k : Nat0) (v : Bool) . (acc + k)%n0) 0%n0
        (Map.Avl.insert (2%n0 \product false)
          (Map.Avl.insert (3%n0 \product true)
            (Map.Avl.insert (1%n0 \product true)
              (Map.Avl.insert (2%n0 \product true) (Map.Avl.empty)))))
        = 6%n0
  := (Identity.reflexivity _) \conj ((Identity.reflexivity _) \conj (Identity.reflexivity _)).

Example types_collection_all_delivers_map_avl_keys_order
  : forall (K : Type) (E : Comparable K) (V : Type) (R : K -> K -> Prop)
      (O : Ordered R) (m : Map.Avl K V),
      List.Proposition.Sorted R (Map.Avl.keys.list m)
  := @Map.Avl.Law.keys.list.order.

Example types_collection_all_delivers_map_avl_keys_length
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (V : Type)
        (m : Map.Avl K V),
      List.length (Map.Avl.keys.list m) = Map.Avl.size m
  := @Map.Avl.Law.keys.list.length.

Example types_collection_all_delivers_map_avl_keys_membership
  : forall (K : Type) (E : Comparable K) (V : Type) (R : K -> K -> Prop)
      (O : Ordered R) (k : K) (m : Map.Avl K V),
      Map.Avl.Proposition.BelongsTo k m <-> List.Proposition.BelongsTo k (Map.Avl.keys.list m)
  := @Map.Avl.Law.keys.list.membership.

Example types_collection_all_delivers_map_avl_values_length
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (V : Type)
        (m : Map.Avl K V),
      List.length (Map.Avl.values m) = Map.Avl.size m
  := @Map.Avl.Law.values.length.

Example types_collection_all_computes_map_avl_map
  : Map.Avl.find 2%n0
      (Map.Avl.map (\not)
        (Map.Avl.insert (2%n0 \product false)
          (Map.Avl.insert (3%n0 \product true)
            (Map.Avl.insert (1%n0 \product true)
              (Map.Avl.insert (2%n0 \product true) (Map.Avl.empty))))))
    = Some true
    /\ Map.Avl.values
        (Map.Avl.map (\not)
          (Map.Avl.insert (2%n0 \product false)
            (Map.Avl.insert (3%n0 \product true)
              (Map.Avl.insert (1%n0 \product true)
                (Map.Avl.insert (2%n0 \product true) (Map.Avl.empty))))))
        = (false :: true :: false :: [])%list
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_map_avl_contains
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (V : Type) (k : K)
        (m : Map.Avl K V),
      (Map.Avl.Proposition.BelongsTo k m) = (Map.Avl.belongs_to k m = true)
  := fun (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (V : Type) (k : K)
    (m : Map.Avl K V) .
      Identity.reflexivity (Map.Avl.belongs_to k m = true).

Example types_collection_all_delivers_map_avl_sized
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (V : Type)
        (m : Map.Avl K V),
      Sized.cardinality m = Map.Avl.size m
  := fun (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (V : Type)
    (m : Map.Avl K V) .
      Identity.reflexivity (Map.Avl.size m).

Example types_collection_all_delivers_map_avl_membership
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (V : Type) (k : K)
        (m : Map.Avl K V),
      Map.Avl.Proposition.BelongsTo k m = (Map.Avl.Proposition.BelongsTo k m)
  := fun (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (V : Type) (k : K)
    (m : Map.Avl K V) .
      Identity.reflexivity (Map.Avl.Proposition.BelongsTo k m).

Example types_collection_all_computes_map_avl_iterable
  : List.collect
      (Iterable.seed
        (Map.Avl.insert (2%n0 \product false)
          (Map.Avl.insert (1%n0 \product true) (Map.Avl.empty))))
    = ((1%n0 \product true) :: (2%n0 \product false) :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_map_avl_iteration_specification
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (V : Type)
        (m : Map.Avl K V),
      List.collect (Iterable.seed m) = m \into \List[K \Product V]
  := @Map.Avl.Law.iteration.specification.

Example types_collection_all_delivers_map_avl_proposition_belongs_to
  : Map.Avl.Proposition.BelongsTo 2%n0 (Map.Avl.insert (2%n0 \product 0%n0)
      (Map.Avl.insert (1%n0 \product 5%n0) (Map.Avl.empty)))
  := Identity.reflexivity true.

Example types_collection_all_delivers_tree_avl_mapping_composition
  : forall (A : Type) (B : Type) (C : Type) (f : A -> B) (g : B -> C) (t : Tree.Avl A),
      Tree.Avl.map g (Tree.Avl.map f t) = Tree.Avl.map (g \compose f) t
  := @Tree.Avl.Law.mapping.composition.

Example types_collection_all_delivers_tree_avl_mapping_extensionality
  : forall (A : Type) (B : Type) (f : A -> B) (g : A -> B) (t : Tree.Avl A),
      (forall (a : A), f a = g a) -> Tree.Avl.map f t = Tree.Avl.map g t
  := @Tree.Avl.Law.mapping.extensionality.

Example types_collection_all_delivers_tree_avl_mapping_identity
  : forall (A : Type) (t : Tree.Avl A), Tree.Avl.map (\identity) t = t
  := @Tree.Avl.Law.mapping.identity.

Example types_collection_all_computes_tree_avl_get_minimum_maximum
  : Tree.Avl.get.minimum
      (Tree.Avl.insert 5%n0
        (Tree.Avl.insert 1%n0 (Tree.Avl.insert 3%n0 Tree.Avl.Leaf)))
    = Some 1%n0
    /\ Tree.Avl.get.maximum
        (Tree.Avl.insert 5%n0
          (Tree.Avl.insert 1%n0 (Tree.Avl.insert 3%n0 Tree.Avl.Leaf)))
        = Some 5%n0
    /\ Tree.Avl.get.minimum (@Tree.Avl.Leaf Nat0) = None
  := (Identity.reflexivity _) \conj ((Identity.reflexivity _) \conj (Identity.reflexivity _)).

Example types_collection_all_computes_tree_avl_floor_ceiling
  : Tree.Avl.floor (\identity) 4%n0
      (Tree.Avl.insert 5%n0
        (Tree.Avl.insert 1%n0 (Tree.Avl.insert 3%n0 Tree.Avl.Leaf)))
    = Some 3%n0
    /\ Tree.Avl.ceiling (\identity) 4%n0
        (Tree.Avl.insert 5%n0
          (Tree.Avl.insert 1%n0 (Tree.Avl.insert 3%n0 Tree.Avl.Leaf)))
        = Some 5%n0
    /\ Tree.Avl.floor (\identity) 0%n0
        (Tree.Avl.insert 5%n0
          (Tree.Avl.insert 1%n0 (Tree.Avl.insert 3%n0 Tree.Avl.Leaf)))
        = None
  := (Identity.reflexivity _) \conj ((Identity.reflexivity _) \conj (Identity.reflexivity _)).

Example types_collection_all_delivers_tree_avl_get_minimum_absence_specification
  : forall (A : Type) (t : Tree.Avl A),
      Tree.Avl.get.minimum t = None
      <-> (forall (a : A), \neg (Tree.Binary.Proposition.BelongsTo a (t \into Tree.Binary A)))
  := @Tree.Avl.Law.getting.minimum.absence.specification.

Example types_collection_all_delivers_tree_avl_get_minimum_specification
  : forall (A : Type) (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R),
      forall (key : A -> K) (a : A) (t : Tree.Avl A),
        Tree.Avl.Proposition.Ordered R (Tree.Avl.map key t)
        -> (Tree.Avl.get.minimum t = Some a
            <-> Tree.Binary.Proposition.BelongsTo a (t \into Tree.Binary A)
                /\ (forall (b : A),
                      Tree.Binary.Proposition.BelongsTo b (t \into Tree.Binary A)
                      -> Closure.Reflexive R (key a) (key b)))
  := @Tree.Avl.Law.getting.minimum.specification.

Example types_collection_all_delivers_tree_avl_get_maximum_absence_specification
  : forall (A : Type) (t : Tree.Avl A),
      Tree.Avl.get.maximum t = None
      <-> (forall (a : A), \neg (Tree.Binary.Proposition.BelongsTo a (t \into Tree.Binary A)))
  := @Tree.Avl.Law.getting.maximum.absence.specification.

Example types_collection_all_delivers_tree_avl_get_maximum_specification
  : forall (A : Type) (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R),
      forall (key : A -> K) (a : A) (t : Tree.Avl A),
        Tree.Avl.Proposition.Ordered R (Tree.Avl.map key t)
        -> (Tree.Avl.get.maximum t = Some a
            <-> Tree.Binary.Proposition.BelongsTo a (t \into Tree.Binary A)
                /\ (forall (b : A),
                      Tree.Binary.Proposition.BelongsTo b (t \into Tree.Binary A)
                      -> Closure.Reflexive R (key b) (key a)))
  := @Tree.Avl.Law.getting.maximum.specification.

Example types_collection_all_delivers_tree_avl_floor_absence_specification
  : forall (A : Type) (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R),
      forall (key : A -> K) (k : K) (t : Tree.Avl A),
        Tree.Avl.Proposition.Ordered R (Tree.Avl.map key t)
        -> (Tree.Avl.floor key k t = None
            <-> (forall (a : A),
                  Tree.Binary.Proposition.BelongsTo a (t \into Tree.Binary A) -> R k (key a)))
  := @Tree.Avl.Law.floor.absence.specification.

Example types_collection_all_delivers_tree_avl_floor_specification
  : forall (A : Type) (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R),
      forall (key : A -> K) (k : K) (a : A) (t : Tree.Avl A),
        Tree.Avl.Proposition.Ordered R (Tree.Avl.map key t)
        -> (Tree.Avl.floor key k t = Some a
            <-> Tree.Binary.Proposition.BelongsTo a (t \into Tree.Binary A)
                /\ Closure.Reflexive R (key a) k
                /\ (forall (b : A),
                      Tree.Binary.Proposition.BelongsTo b (t \into Tree.Binary A)
                      -> R (key a) (key b) -> ~ Closure.Reflexive R (key b) k))
  := @Tree.Avl.Law.floor.specification.

Example types_collection_all_delivers_tree_avl_ceiling_absence_specification
  : forall (A : Type) (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R),
      forall (key : A -> K) (k : K) (t : Tree.Avl A),
        Tree.Avl.Proposition.Ordered R (Tree.Avl.map key t)
        -> (Tree.Avl.ceiling key k t = None
            <-> (forall (a : A),
                  Tree.Binary.Proposition.BelongsTo a (t \into Tree.Binary A) -> R (key a) k))
  := @Tree.Avl.Law.ceiling.absence.specification.

Example types_collection_all_delivers_tree_avl_ceiling_specification
  : forall (A : Type) (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R),
      forall (key : A -> K) (k : K) (a : A) (t : Tree.Avl A),
        Tree.Avl.Proposition.Ordered R (Tree.Avl.map key t)
        -> (Tree.Avl.ceiling key k t = Some a
            <-> Tree.Binary.Proposition.BelongsTo a (t \into Tree.Binary A)
                /\ Closure.Reflexive R k (key a)
                /\ (forall (b : A),
                      Tree.Binary.Proposition.BelongsTo b (t \into Tree.Binary A)
                      -> R (key b) (key a) -> ~ Closure.Reflexive R k (key b)))
  := @Tree.Avl.Law.ceiling.specification.

Example types_collection_all_computes_tree_avl_link
  : ((Tree.Avl.link
        (List.fold.left (\swap Tree.Avl.insert) Tree.Avl.Leaf
            (1%n0 :: 2%n0 :: 3%n0 :: 4%n0 :: [])%list)
        5%n0
        Tree.Avl.Leaf) \into Tree.Binary Nat0) \into \List[Nat0]
    = (1%n0 :: 2%n0 :: 3%n0 :: 4%n0 :: 5%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_tree_avl_split
  : ((\pi_1
        (Tree.Avl.split (\identity) 3%n0
          (List.fold.left (\swap Tree.Avl.insert) Tree.Avl.Leaf
            (1%n0 :: 2%n0 :: 3%n0 :: 4%n0 :: 5%n0 :: [])%list))) \into Tree.Binary Nat0)
      \into \List[Nat0]
    = (1%n0 :: 2%n0 :: [])%list
    /\ \pi_1
        (\pi_2
          (Tree.Avl.split (\identity) 3%n0
            (List.fold.left (\swap Tree.Avl.insert) Tree.Avl.Leaf
              (1%n0 :: 2%n0 :: 3%n0 :: 4%n0 :: 5%n0 :: [])%list)))
        = Some 3%n0
    /\ ((\pi_2
          (\pi_2
            (Tree.Avl.split (\identity) 3%n0
              (List.fold.left (\swap Tree.Avl.insert)
                Tree.Avl.Leaf
            (1%n0 :: 2%n0 :: 3%n0 :: 4%n0 :: 5%n0 :: [])%list)))) \into Tree.Binary Nat0)
        \into \List[Nat0]
        = (4%n0 :: 5%n0 :: [])%list
  := (Identity.reflexivity _) \conj
      ((Identity.reflexivity _) \conj (Identity.reflexivity _)).

Example types_collection_all_delivers_tree_avl_linking_right_membership
  : forall (A : Type) (l : Tree.Avl A) (a : A) (r : Tree.Avl A) (c : A),
      Tree.Binary.Proposition.BelongsTo c ((Tree.Avl.link.right l a r) \into Tree.Binary A)
      <-> Tree.Binary.Proposition.BelongsTo c ((Tree.Avl.node l a r) \into Tree.Binary A)
  := @Tree.Avl.Law.linking.right.membership.

Example types_collection_all_delivers_tree_avl_linking_right_measurement
  : forall (A : Type) (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
      Tree.Avl.Proposition.Measured l -> Tree.Avl.Proposition.Measured r -> Tree.Avl.Proposition.Measured (Tree.Avl.link.right l a r)
  := @Tree.Avl.Law.linking.right.measurement.

Example types_collection_all_delivers_tree_avl_linking_right_invariance
  : forall (A : Type) (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
      Tree.Avl.Proposition.Measured l -> Tree.Avl.Proposition.Measured r -> Tree.Avl.Proposition.Balanced l -> Tree.Avl.Proposition.Balanced r
      -> (Tree.Avl.height r <= Tree.Avl.height l)%nat0_fast
      -> Tree.Avl.Proposition.Balanced (Tree.Avl.link.right l a r)
        /\ (Tree.Avl.height (Tree.Avl.link.right l a r) = Tree.Avl.height l
            \/ Tree.Avl.height (Tree.Avl.link.right l a r)
                = Nat0.Fast.increment (Tree.Avl.height l))
  := @Tree.Avl.Law.linking.right.invariance.

Example types_collection_all_delivers_tree_avl_linking_right_order
  : forall (A : Type) (R : A -> A -> Prop),
      (forall (x : A) (y : A) (z : A), R x y -> R y z -> R x z) ->
      forall (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
        Tree.Avl.Proposition.Ordered R (Tree.Avl.node l a r) -> Tree.Avl.Proposition.Ordered R (Tree.Avl.link.right l a r)
  := @Tree.Avl.Law.linking.right.order.

Example types_collection_all_delivers_tree_avl_linking_left_membership
  : forall (A : Type) (l : Tree.Avl A) (a : A) (r : Tree.Avl A) (c : A),
      Tree.Binary.Proposition.BelongsTo c ((Tree.Avl.link.left l a r) \into Tree.Binary A)
      <-> Tree.Binary.Proposition.BelongsTo c ((Tree.Avl.node l a r) \into Tree.Binary A)
  := @Tree.Avl.Law.linking.left.membership.

Example types_collection_all_delivers_tree_avl_linking_left_measurement
  : forall (A : Type) (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
      Tree.Avl.Proposition.Measured l -> Tree.Avl.Proposition.Measured r -> Tree.Avl.Proposition.Measured (Tree.Avl.link.left l a r)
  := @Tree.Avl.Law.linking.left.measurement.

Example types_collection_all_delivers_tree_avl_linking_left_invariance
  : forall (A : Type) (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
      Tree.Avl.Proposition.Measured l -> Tree.Avl.Proposition.Measured r -> Tree.Avl.Proposition.Balanced l -> Tree.Avl.Proposition.Balanced r
      -> (Tree.Avl.height l <= Tree.Avl.height r)%nat0_fast
      -> Tree.Avl.Proposition.Balanced (Tree.Avl.link.left l a r)
        /\ (Tree.Avl.height (Tree.Avl.link.left l a r) = Tree.Avl.height r
            \/ Tree.Avl.height (Tree.Avl.link.left l a r)
                = Nat0.Fast.increment (Tree.Avl.height r))
  := @Tree.Avl.Law.linking.left.invariance.

Example types_collection_all_delivers_tree_avl_linking_left_order
  : forall (A : Type) (R : A -> A -> Prop),
      (forall (x : A) (y : A) (z : A), R x y -> R y z -> R x z) ->
      forall (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
        Tree.Avl.Proposition.Ordered R (Tree.Avl.node l a r) -> Tree.Avl.Proposition.Ordered R (Tree.Avl.link.left l a r)
  := @Tree.Avl.Law.linking.left.order.

Example types_collection_all_delivers_tree_avl_linking_membership
  : forall (A : Type) (l : Tree.Avl A) (a : A) (r : Tree.Avl A) (c : A),
      Tree.Binary.Proposition.BelongsTo c ((Tree.Avl.link l a r) \into Tree.Binary A)
      <-> Tree.Binary.Proposition.BelongsTo c ((Tree.Avl.node l a r) \into Tree.Binary A)
  := @Tree.Avl.Law.linking.membership.

Example types_collection_all_delivers_tree_avl_linking_preservation_order
  : forall (A : Type) (R : A -> A -> Prop),
      (forall (x : A) (y : A) (z : A), R x y -> R y z -> R x z) ->
      forall (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
        Tree.Avl.Proposition.Ordered R (Tree.Avl.node l a r) -> Tree.Avl.Proposition.Ordered R (Tree.Avl.link l a r)
  := @Tree.Avl.Law.linking.preservation.order.

Example types_collection_all_delivers_tree_avl_linking_preservation_measurement
  : forall (A : Type) (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
      Tree.Avl.Proposition.Measured l -> Tree.Avl.Proposition.Measured r -> Tree.Avl.Proposition.Measured (Tree.Avl.link l a r)
  := @Tree.Avl.Law.linking.preservation.measurement.

Example types_collection_all_delivers_tree_avl_linking_preservation_balance
  : forall (A : Type) (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
      Tree.Avl.Proposition.Measured l -> Tree.Avl.Proposition.Measured r -> Tree.Avl.Proposition.Balanced l -> Tree.Avl.Proposition.Balanced r
      -> Tree.Avl.Proposition.Balanced (Tree.Avl.link l a r)
  := @Tree.Avl.Law.linking.preservation.balance.

Example types_collection_all_delivers_tree_avl_linking_height
  : forall (A : Type) (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
      Tree.Avl.Proposition.Measured l -> Tree.Avl.Proposition.Measured r -> Tree.Avl.Proposition.Balanced l -> Tree.Avl.Proposition.Balanced r
      -> Tree.Avl.height (Tree.Avl.link l a r)
        = \max (Tree.Avl.height l) (Tree.Avl.height r)
        \/ Tree.Avl.height (Tree.Avl.link l a r)
            = Nat0.Fast.increment (\max (Tree.Avl.height l) (Tree.Avl.height r))
  := @Tree.Avl.Law.linking.height.

Example types_collection_all_delivers_tree_avl_mapping_commutation_linking
  : forall (A : Type) (B : Type) (f : A -> B) (l : Tree.Avl A) (a : A) (r : Tree.Avl A),
      Tree.Avl.map f (Tree.Avl.link l a r)
      = Tree.Avl.link (Tree.Avl.map f l) (f a) (Tree.Avl.map f r)
  := @Tree.Avl.Law.mapping.commutation.linking.

Example types_collection_all_delivers_tree_avl_mapping_commutation_splitting
  : forall (A : Type) (B : Type) (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R)
        (key : B -> K)
      (f : A -> B) (k : K) (t : Tree.Avl A),
      Tree.Avl.split key k (Tree.Avl.map f t)
      = Product.map (Tree.Avl.map f) (Product.map (Option.map f) (Tree.Avl.map f))
          (Tree.Avl.split (key \compose f) k t)
  := @Tree.Avl.Law.mapping.commutation.splitting.

Example types_collection_all_delivers_tree_avl_splitting_below
  : forall (A : Type) (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R),
      forall (key : A -> K) (k : K) (t : Tree.Avl A) (c : A),
        Tree.Avl.Proposition.Ordered R (Tree.Avl.map key t)
        -> (Tree.Binary.Proposition.BelongsTo c ((\pi_1 (Tree.Avl.split key k t)) \into Tree.Binary A)
            <-> Tree.Binary.Proposition.BelongsTo c (t \into Tree.Binary A) /\ R (key c) k)
  := @Tree.Avl.Law.splitting.below.

Example types_collection_all_delivers_tree_avl_splitting_middle
  : forall (A : Type) (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R),
      forall (key : A -> K) (k : K) (t : Tree.Avl A) (b : A),
        Tree.Avl.Proposition.Ordered R (Tree.Avl.map key t)
        -> (\pi_1 (\pi_2 (Tree.Avl.split key k t)) = Some b
            <-> Tree.Binary.Proposition.BelongsTo b (t \into Tree.Binary A) /\ key b = k)
  := @Tree.Avl.Law.splitting.middle.

Example types_collection_all_delivers_tree_avl_splitting_above
  : forall (A : Type) (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R),
      forall (key : A -> K) (k : K) (t : Tree.Avl A) (c : A),
        Tree.Avl.Proposition.Ordered R (Tree.Avl.map key t)
        -> (Tree.Binary.Proposition.BelongsTo c ((\pi_2 (\pi_2 (Tree.Avl.split key k t))) \into Tree.Binary A)
            <-> Tree.Binary.Proposition.BelongsTo c (t \into Tree.Binary A) /\ R k (key c))
  := @Tree.Avl.Law.splitting.above.

Example types_collection_all_delivers_tree_avl_splitting_preservation_measurement
  : forall (A : Type) (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R)
        (key : A -> K) (k : K)
      (t : Tree.Avl A),
      Tree.Avl.Proposition.Measured t
      -> Tree.Avl.Proposition.Measured (\pi_1 (Tree.Avl.split key k t))
        /\ Tree.Avl.Proposition.Measured (\pi_2 (\pi_2 (Tree.Avl.split key k t)))
  := @Tree.Avl.Law.splitting.preservation.measurement.

Example types_collection_all_delivers_tree_avl_splitting_preservation_balance
  : forall (A : Type) (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R)
        (key : A -> K) (k : K)
      (t : Tree.Avl A),
      Tree.Avl.Proposition.Measured t -> Tree.Avl.Proposition.Balanced t
      -> Tree.Avl.Proposition.Balanced (\pi_1 (Tree.Avl.split key k t))
        /\ Tree.Avl.Proposition.Balanced (\pi_2 (\pi_2 (Tree.Avl.split key k t)))
  := @Tree.Avl.Law.splitting.preservation.balance.

Example types_collection_all_delivers_tree_avl_splitting_preservation_order
  : forall (A : Type) (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R),
      forall (key : A -> K) (k : K) (t : Tree.Avl A),
        Tree.Avl.Proposition.Ordered R (Tree.Avl.map key t)
        -> Tree.Avl.Proposition.Ordered R (Tree.Avl.map key (\pi_1 (Tree.Avl.split key k t)))
          /\ Tree.Avl.Proposition.Ordered R
              (Tree.Avl.map key
                (\pi_2 (\pi_2 (Tree.Avl.split key k t))))
  := @Tree.Avl.Law.splitting.preservation.order.

Example types_collection_all_computes_tree_canonical_build
  : Tree.Canonical.build (1%n0 :: 2%n0 :: 3%n0 :: 4%n0 :: 5%n0 :: [])%list
    = Tree.Binary.Node
        (Tree.Binary.Node Tree.Binary.Leaf 1%n0
          (Tree.Binary.Node Tree.Binary.Leaf 2%n0 Tree.Binary.Leaf))
        3%n0
        (Tree.Binary.Node Tree.Binary.Leaf 4%n0
          (Tree.Binary.Node Tree.Binary.Leaf 5%n0 Tree.Binary.Leaf))
  := Identity.reflexivity _.

Example types_collection_all_computes_tree_canonical_test_canonical
  : Tree.Canonical.test.canonical
      (Tree.Canonical.build (1%n0 :: 2%n0 :: 3%n0 :: 4%n0 :: 5%n0 :: [])%list)
    = true
  := Identity.reflexivity _.

Example types_collection_all_computes_tree_canonical_test_canonical_refusal
  : Tree.Canonical.test.canonical
      (Tree.Binary.Node
        (Tree.Binary.Node (Tree.Binary.Node Tree.Binary.Leaf 1%n0 Tree.Binary.Leaf) 2%n0
          Tree.Binary.Leaf)
        3%n0
        (Tree.Binary.Node Tree.Binary.Leaf 4%n0 Tree.Binary.Leaf))
    = false
  := Identity.reflexivity _.

Example types_collection_all_computes_tree_canonical_belongs_to
  : let t : Tree.Canonical Nat0 :=
      Tree.Canonical.introduction
        (Tree.Canonical.build (1%n0 :: 2%n0 :: 3%n0 :: 4%n0 :: 5%n0 :: [])%list) \verum in
    Tree.Canonical.belongs_to 4%n0 t = true /\ Tree.Canonical.belongs_to 6%n0 t = false
  := Identity.reflexivity _ \conj Identity.reflexivity _.

Example types_collection_all_computes_tree_canonical_into_list
  : let t : Tree.Canonical Nat0 :=
      Tree.Canonical.introduction
        (Tree.Canonical.build (1%n0 :: 2%n0 :: 3%n0 :: 4%n0 :: 5%n0 :: [])%list) \verum in
    t \into \List[Nat0] = (1%n0 :: 2%n0 :: 3%n0 :: 4%n0 :: 5%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_tree_canonical_instances
  : let t : Tree.Canonical Nat0 :=
      Tree.Canonical.introduction
        (Tree.Canonical.build (1%n0 :: 2%n0 :: 3%n0 :: 4%n0 :: 5%n0 :: [])%list) \verum in
    Sized.cardinality t = 5%nat0_fast_decimal /\ (t == t) = true
    /\ Hash.digest Hasher.Polynomial t
       = Hash.digest Hasher.Polynomial (t \into Tree.Binary Nat0)
  := Identity.reflexivity _ \conj Identity.reflexivity _ \conj Identity.reflexivity _.

Example types_collection_all_computes_tree_canonical_height
  : Tree.Binary.height (Tree.Canonical.build (List.range 0%nat0_fast 2000%nat0_fast_decimal))
    = 11%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_collection_all_delivers_tree_canonical_building_flattening
  : forall (l : List Nat0), (Tree.Canonical.build l) \into \List[Nat0] = l
  := Tree.Canonical.Law.building.flattening.

Example types_collection_all_delivers_tree_canonical_building_canonicity
  : forall (l : List Nat0),
      List.Proposition.Sorted Nat0.Proposition.LessThan l -> Tree.Canonical.test.canonical (Tree.Canonical.build l) = true
  := Tree.Canonical.Law.building.canonicity.

Example types_collection_all_delivers_tree_canonical_building_height
  : forall (l : List Nat0),
      (2%nat0_fast_decimal ^ Tree.Binary.height (Tree.Canonical.build l)
        <= 2%nat0_fast_decimal * List.length l + 1)%nat0_fast
  := Tree.Canonical.Law.building.height.

Example types_collection_all_delivers_tree_canonical_extensionality
  : forall (s : Tree.Canonical Nat0) (t : Tree.Canonical Nat0),
      s \into \List[Nat0] = t \into \List[Nat0] -> s = t
  := Tree.Canonical.Law.extensionality.

Example types_collection_all_delivers_tree_canonical_membership_reflection
  : forall (a : Nat0) (t : Tree.Canonical Nat0),
      Tree.Canonical.belongs_to a t = true <-> Tree.Canonical.Proposition.BelongsTo a t
  := Tree.Canonical.Law.membership.reflection.

Example types_collection_all_delivers_tree_canonical_equality_reflection
  : forall (s : Tree.Canonical Nat0) (t : Tree.Canonical Nat0), (s == t) = true <-> s = t
  := Comparable.Law.equality.reflection.

Example types_collection_all_delivers_map_avl_tree_mapping_projection
  : forall (K : Type) (V : Type) (W : Type) (f : V -> W) (t : Tree.Avl (Product K V)),
      Tree.Avl.map \pi_1 (Tree.Avl.map (Product.map.second f) t) = Tree.Avl.map \pi_1 t
  := @Map.Avl.Law.tree.mapping.projection.

Example types_collection_all_delivers_map_avl_tree_mapping_validity
  : forall (K : Type) (V : Type) (W : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R)
        (f : V -> W)
      (t : Tree.Avl (Product K V)),
      Assert (Tree.Avl.test.valid (Tree.Avl.map \pi_1 t)) ->
      Assert (Tree.Avl.test.valid (Tree.Avl.map \pi_1 (Tree.Avl.map (Product.map.second f) t)))
  := @Map.Avl.Law.tree.mapping.validity.

Example types_collection_all_delivers_map_avl_mapping_search
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (V : Type) (W : Type)
      (f : V -> W) (k : K) (m : Map.Avl K V),
      Map.Avl.find k (Map.Avl.map f m) = Option.map f (Map.Avl.find k m)
  := @Map.Avl.Law.mapping.search.

Example types_collection_all_delivers_map_avl_mapping_keys
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (V : Type) (W : Type)
      (f : V -> W) (m : Map.Avl K V),
      Map.Avl.keys.list (Map.Avl.map f m) = Map.Avl.keys.list m
  := @Map.Avl.Law.mapping.keys.

Example types_collection_all_delivers_map_avl_mapping_values
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (V : Type) (W : Type)
      (f : V -> W) (m : Map.Avl K V),
      Map.Avl.values (Map.Avl.map f m) = List.map f (Map.Avl.values m)
  := @Map.Avl.Law.mapping.values.

Example types_collection_all_delivers_map_avl_mapping_conversion
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (V : Type) (W : Type)
      (f : V -> W) (m : Map.Avl K V),
      (Map.Avl.map f m) \into \List[K \Product W]
      = List.map (Product.map.second f) (m \into \List[K \Product V])
  := @Map.Avl.Law.mapping.conversion.

Example types_collection_all_delivers_map_avl_mapping_size
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (V : Type) (W : Type)
      (f : V -> W) (m : Map.Avl K V),
      Map.Avl.size (Map.Avl.map f m) = Map.Avl.size m
  := @Map.Avl.Law.mapping.size.

Example types_collection_all_computes_map_avl_filter
  : (Map.Avl.filter (fun (k : Nat0) . (\identity))
      (((1%n0 \product true)
          :: (2%n0 \product false)
          :: (3%n0 \product true)
          :: [])%list \into Map.Avl Nat0 Bool)) \into \List[Nat0 \Product Bool]
    =((1%n0 \product true) :: (3%n0 \product true) :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_map_avl_conversion_retrieval
  : forall (K : Type) (E : Comparable K) (V : Type) (R : K -> K -> Prop)
      (O : Ordered R) (k : K) (v : V) (m : Map.Avl K V),
      Map.Avl.find k m = Some v
      <-> List.Proposition.BelongsTo (k \product v) (m \into \List[K \Product V])
  := @Map.Avl.Law.conversion.retrieval.

Example types_collection_all_delivers_map_avl_filtering_retrieval
  : forall (K : Type) (E : Comparable K) (V : Type) (R : K -> K -> Prop)
      (O : Ordered R) (p : K -> V -> Bool) (k : K) (v : V) (m : Map.Avl K V),
      Map.Avl.find k (Map.Avl.filter p m) = Some v
      <-> Map.Avl.find k m = Some v /\ p k v = true
  := @Map.Avl.Law.filtering.retrieval.

Example types_collection_all_computes_map_avl_lookups
  : Map.Avl.get.minimum
      (((3%n0 \product false)
          :: (1%n0 \product true)
          :: (5%n0 \product true)
          :: [])%list \into Map.Avl Nat0 Bool)
    = Some (1%n0 \product true)
    /\ Map.Avl.get.maximum
        (((3%n0 \product false)
            :: (1%n0 \product true)
            :: (5%n0 \product true)
            :: [])%list \into Map.Avl Nat0 Bool)
        = Some (5%n0 \product true)
    /\ Map.Avl.floor 4%n0
        (((3%n0 \product false)
            :: (1%n0 \product true)
            :: (5%n0 \product true)
            :: [])%list \into Map.Avl Nat0 Bool)
        = Some (3%n0 \product false)
    /\ Map.Avl.ceiling 4%n0
        (((3%n0 \product false)
            :: (1%n0 \product true)
            :: (5%n0 \product true)
            :: [])%list \into Map.Avl Nat0 Bool)
        = Some (5%n0 \product true)
    /\ Map.Avl.floor 0%n0
        (((3%n0 \product false)
            :: (1%n0 \product true)
            :: (5%n0 \product true)
            :: [])%list \into Map.Avl Nat0 Bool)
        = None
  := (Identity.reflexivity _) \conj
      ((Identity.reflexivity _) \conj
        ((Identity.reflexivity _) \conj
          ((Identity.reflexivity _) \conj (Identity.reflexivity _)))).

Example types_collection_all_computes_map_avl_union
  : (Map.Avl.union (\and)
      (((1%n0 \product true) :: (2%n0 \product true) :: [])%list \into Map.Avl Nat0 Bool)
      (((2%n0 \product false) :: (3%n0 \product true) :: [])%list \into Map.Avl Nat0 Bool))
      \into \List[Nat0 \Product Bool]
    =((1%n0 \product true)
        :: (2%n0 \product false)
        :: (3%n0 \product true)
        :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_map_avl_get_minimum_absence_specification
  : forall (K : Type) (E : Comparable K) (V : Type) (R : K -> K -> Prop)
      (O : Ordered R) (m : Map.Avl K V),
      Map.Avl.get.minimum m = None <-> (forall (k : K), Map.Avl.find k m = None)
  := @Map.Avl.Law.getting.minimum.absence.specification.

Example types_collection_all_delivers_map_avl_get_minimum_specification
  : forall (K : Type) (E : Comparable K) (V : Type) (R : K -> K -> Prop)
      (O : Ordered R) (k : K) (v : V) (m : Map.Avl K V),
      Map.Avl.get.minimum m = Some (k \product v)
      <-> Map.Avl.find k m = Some v
          /\ (forall (j : K) (w : V), Map.Avl.find j m = Some w -> Closure.Reflexive R k j)
  := @Map.Avl.Law.getting.minimum.specification.

Example types_collection_all_delivers_map_avl_get_maximum_absence_specification
  : forall (K : Type) (E : Comparable K) (V : Type) (R : K -> K -> Prop)
      (O : Ordered R) (m : Map.Avl K V),
      Map.Avl.get.maximum m = None <-> (forall (k : K), Map.Avl.find k m = None)
  := @Map.Avl.Law.getting.maximum.absence.specification.

Example types_collection_all_delivers_map_avl_get_maximum_specification
  : forall (K : Type) (E : Comparable K) (V : Type) (R : K -> K -> Prop)
      (O : Ordered R) (k : K) (v : V) (m : Map.Avl K V),
      Map.Avl.get.maximum m = Some (k \product v)
      <-> Map.Avl.find k m = Some v
          /\ (forall (j : K) (w : V), Map.Avl.find j m = Some w -> Closure.Reflexive R j k)
  := @Map.Avl.Law.getting.maximum.specification.

Example types_collection_all_delivers_map_avl_floor_absence_specification
  : forall (K : Type) (E : Comparable K) (V : Type) (R : K -> K -> Prop)
      (O : Ordered R) (k : K) (m : Map.Avl K V),
      Map.Avl.floor k m = None
      <-> (forall (j : K) (w : V), Map.Avl.find j m = Some w -> R k j)
  := @Map.Avl.Law.floor.absence.specification.

Example types_collection_all_delivers_map_avl_floor_specification
  : forall (K : Type) (E : Comparable K) (V : Type) (R : K -> K -> Prop)
      (O : Ordered R) (k : K) (k' : K) (v : V) (m : Map.Avl K V),
      Map.Avl.floor k m = Some (k' \product v)
      <-> Map.Avl.find k' m = Some v
          /\ Closure.Reflexive R k' k
          /\ (forall (j : K), R k' j -> Closure.Reflexive R j k -> Map.Avl.find j m = None)
  := @Map.Avl.Law.floor.specification.

Example types_collection_all_delivers_map_avl_ceiling_absence_specification
  : forall (K : Type) (E : Comparable K) (V : Type) (R : K -> K -> Prop)
      (O : Ordered R) (k : K) (m : Map.Avl K V),
      Map.Avl.ceiling k m = None
      <-> (forall (j : K) (w : V), Map.Avl.find j m = Some w -> R j k)
  := @Map.Avl.Law.ceiling.absence.specification.

Example types_collection_all_delivers_map_avl_ceiling_specification
  : forall (K : Type) (E : Comparable K) (V : Type) (R : K -> K -> Prop)
      (O : Ordered R) (k : K) (k' : K) (v : V) (m : Map.Avl K V),
      Map.Avl.ceiling k m = Some (k' \product v)
      <-> Map.Avl.find k' m = Some v
          /\ Closure.Reflexive R k k'
          /\ (forall (j : K), R j k' -> Closure.Reflexive R k j -> Map.Avl.find j m = None)
  := @Map.Avl.Law.ceiling.specification.

Example types_collection_all_delivers_map_avl_union_retrieval
  : forall (K : Type) (E : Comparable K) (V : Type) (R : K -> K -> Prop)
      (O : Ordered R) (f : V -> V -> V) (k : K) (m1 : Map.Avl K V)
      (m2 : Map.Avl K V),
      Map.Avl.find k (Map.Avl.union f m1 m2)
      = Option.adjoin f (Map.Avl.find k m1) (Map.Avl.find k m2)
  := @Map.Avl.Law.union.retrieval.

Example types_collection_all_computes_map_avl_restrict
  : (Map.Avl.restrict
      (Interval.introduction
        (Interval.Endpoint.Closed 2%n0) (Interval.Endpoint.Open (Finite 4%n0)))
      (((1%n0 \product true)
          :: (2%n0 \product false)
          :: (3%n0 \product true)
          :: (4%n0 \product false)
          :: [])%list \into Map.Avl Nat0 Bool)) \into \List[Nat0 \Product Bool]
    =((2%n0 \product false) :: (3%n0 \product true) :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_map_avl_restrict_infinite_end
  : (Map.Avl.restrict
      (Interval.introduction
        (Interval.Endpoint.Open (Finite 2%n0)) (Interval.Endpoint.Open +inf))
      (((1%n0 \product true)
          :: (2%n0 \product false)
          :: (3%n0 \product true)
          :: (4%n0 \product false)
          :: [])%list \into Map.Avl Nat0 Bool)) \into \List[Nat0 \Product Bool]
    =((3%n0 \product true) :: (4%n0 \product false) :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_map_avl_restrict_empty
  : (Map.Avl.restrict
      (Interval.introduction
        (Interval.Endpoint.Open +inf) (Interval.Endpoint.Open +inf))
      (((1%n0 \product true) :: (2%n0 \product false) :: [])%list \into Map.Avl Nat0 Bool))
      \into \List[Nat0 \Product Bool]
    = []%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_map_avl_tree_restriction_validity
  : forall (K : Type) (V : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R),
      forall (i : Interval K) (t : Tree.Avl (Product K V)),
        Assert (Tree.Avl.test.valid (Tree.Avl.map \pi_1 t))
        -> Assert
            (Tree.Avl.test.valid
              (Tree.Avl.map \pi_1 (Map.Avl.tree.restrict i t)))
  := @Map.Avl.Law.tree.restriction.validity.

Example types_collection_all_delivers_map_avl_tree_restriction_membership
  : forall (K : Type) (V : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R),
      forall (i : Interval K) (t : Tree.Avl (Product K V)) (p : Product K V),
        Tree.Avl.Proposition.Ordered R (Tree.Avl.map \pi_1 t) ->
        (Tree.Binary.Proposition.BelongsTo p ((Map.Avl.tree.restrict i t) \into Tree.Binary (K \Product V))
          <-> Tree.Binary.Proposition.BelongsTo p (t \into Tree.Binary (K \Product V))
              /\ Interval.Proposition.BelongsTo (\pi_1 p) i)
  := @Map.Avl.Law.tree.restriction.membership.

Example types_collection_all_delivers_map_avl_restriction_retrieval
  : forall (K : Type) (E : Comparable K) (V : Type) (R : K -> K -> Prop)
      (O : Ordered R) (i : Interval K) (k : K) (v : V) (m : Map.Avl K V),
      Map.Avl.find k (Map.Avl.restrict i m) = Some v
      <-> Map.Avl.find k m = Some v /\ Interval.Proposition.BelongsTo k i
  := @Map.Avl.Law.restriction.retrieval.

Example types_collection_all_computes_list_fold_left_map
  : List.fold.left.map Nat0.add Nat0.Zero Nat0.increment (1%n0 :: 2%n0 :: 3%n0 :: [])%list = 9%n0
  := Identity.reflexivity _.

Example types_collection_all_delivers_list_folding_duality
  : forall (X : Type) (A : Type) (plus : A -> A -> A) (zero : A) (M : Monoid plus zero)
      (g : X -> A) (l : List X),
      List.fold.left (fun (acc : A) (x : X) . plus acc (g x)) zero l
      = List.fold.right (plus \compose g) zero l
  := @List.Law.folding.duality.

Example types_collection_all_delivers_list_sum_catamorphism
  : forall (A : Type) (I : Add A A A) (zero : A) (M : Monoid (\add) zero) (l : List A),
      List.sum l = List.fold.right (\add) zero l
  := @List.Law.sum.catamorphism.

Example types_collection_all_delivers_list_sum_additivity_over_concatenation
  : forall (A : Type) (I : Add A A A) (zero : A) (M : Monoid (\add) zero)
      (l1 : List A) (l2 : List A),
      List.sum (l1 ++ l2)%list = List.sum l1 \add List.sum l2
  := @List.Law.sum.additivity.over.concatenation.

Example types_collection_all_computes_list_sum
  : List.sum (1%nat0_fast_decimal :: 2%nat0_fast_decimal :: 3%nat0_fast_decimal :: [])%list
    = 6%nat0_fast_decimal
    /\ List.sum (@List.Nil Nat0.Fast) = Nat0.Fast.Zero
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_list_product_catamorphism
  : forall (A : Type) (I : Mul A A A) (one : A) (M : Monoid (\mul) one) (l : List A),
      List.product l = List.fold.right (\mul) one l
  := @List.Law.product.catamorphism.

Example types_collection_all_delivers_list_product_multiplicativity_over_concatenation
  : forall (A : Type) (I : Mul A A A) (one : A) (M : Monoid (\mul) one)
      (l1 : List A) (l2 : List A),
      List.product (l1 ++ l2)%list = List.product l1 \mul List.product l2
  := @List.Law.product.multiplicativity.over.concatenation.

Example types_collection_all_computes_list_product
  : List.product (2%nat0_fast_decimal :: 3%nat0_fast_decimal :: 4%nat0_fast_decimal :: [])%list
    = 24%nat0_fast_decimal
    /\ List.product (@List.Nil Nat0.Fast) = 1%nat0_fast
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_list_folding_left_map_catamorphism
  : forall (X : Type) (A : Type) (plus : A -> A -> A) (zero : A) (M : Monoid plus zero)
      (g : X -> A) (l : List X),
      List.fold.left.map plus zero g l
      = List.fold.right (plus \compose g) zero l
  := @List.Law.folding.left.map.catamorphism.

Example types_collection_all_delivers_list_folding_left_map_specialization
  : forall (A : Type) (I : Add A A A) (zero : A) (M : Monoid (\add) zero) (l : List A),
      List.fold.left.map (\add) zero (\identity) l = List.sum l
  := @List.Law.folding.left.map.specialization.sum.

Example types_collection_all_delivers_list_folding_left_map_specialization_product
  : forall (A : Type) (I : Mul A A A) (one : A) (M : Monoid (\mul) one) (l : List A),
      List.fold.left.map (\mul) one (\identity) l = List.product l
  := @List.Law.folding.left.map.specialization.product.

Example types_collection_all_delivers_list_folding_left_map_mapping
  : forall (X : Type) (Y : Type) (A : Type) (plus : A -> A -> A) (zero : A) (g : Y -> A)
      (phi : X -> Y) (l : List X),
      List.fold.left.map plus zero g (List.map phi l)
      = List.fold.left.map plus zero (g \compose phi) l
  := @List.Law.folding.left.map.mapping.

Example types_collection_all_delivers_list_folding_left_map_concatenation
  : forall (g : Nat0 -> Nat0) (l1 : List Nat0) (l2 : List Nat0),
      List.fold.left.map Nat0.add Nat0.Zero g (l1 ++ l2)%list
      = Nat0.add (List.fold.left.map Nat0.add Nat0.Zero g l1) (List.fold.left.map Nat0.add Nat0.Zero g l2)
  := List.Law.folding.left.map.concatenation.

Example types_collection_all_delivers_list_folding_left_map_additivity
  : forall (g1 : Nat0 -> Nat0) (g2 : Nat0 -> Nat0) (l : List Nat0),
      List.fold.left.map Nat0.add Nat0.Zero (fun (x : Nat0) . Nat0.add (g1 x) (g2 x)) l
      = Nat0.add (List.fold.left.map Nat0.add Nat0.Zero g1 l) (List.fold.left.map Nat0.add Nat0.Zero g2 l)
  := List.Law.folding.left.map.additivity.

Example types_collection_all_delivers_list_folding_left_map_interchange
  : forall (f : Nat0 -> Nat0 -> Nat0) (l1 : List Nat0) (l2 : List Nat0),
      List.fold.left.map Nat0.add Nat0.Zero
        (fun (x : Nat0) . List.fold.left.map Nat0.add Nat0.Zero (fun (y : Nat0) . f x y) l2) l1
      = List.fold.left.map Nat0.add Nat0.Zero
          (fun (y : Nat0) . List.fold.left.map Nat0.add Nat0.Zero (fun (x : Nat0) . f x y) l1) l2
  := List.Law.folding.left.map.interchange.

(* The counts 3, 5 and 7 at the keys 1, 2 and 3. *)
Example types_collection_all_delivers_map_avl_annotated
  : Map.Avl Nat0 Nat0
  := ((1%n0 \product 3%n0)
        :: (2%n0 \product 5%n0)
        :: (3%n0 \product 7%n0)
        :: [])%list \into Map.Avl Nat0 Nat0.

Example types_collection_all_computes_map_avl_annotated_annotation
  : Map.Avl.Annotated.annotation Nat0.Zero 2%n0 types_collection_all_delivers_map_avl_annotated
    = 5%n0
    /\ Map.Avl.Annotated.annotation Nat0.Zero 4%n0 types_collection_all_delivers_map_avl_annotated
        = Nat0.Zero
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_map_avl_annotated_singleton
  : Map.Avl.Annotated.annotation Nat0.Zero 7%n0 (Map.Avl.Annotated.singleton 7%n0 4%n0)
    = 4%n0
  := Identity.reflexivity _.

Example types_collection_all_computes_map_avl_annotated_add
  : (Map.Avl.Annotated.add Nat0.add Nat0.Zero types_collection_all_delivers_map_avl_annotated
      (Map.Avl.Annotated.singleton 4%n0 1%n0)) \into \List[Nat0 \Product Nat0]
    =((1%n0 \product 3%n0)
        :: (2%n0 \product 5%n0)
        :: (3%n0 \product 7%n0)
        :: (4%n0 \product 1%n0)
        :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_map_avl_annotated_scale
  : (Map.Avl.Annotated.scale Nat0.mul (\identity)
      types_collection_all_delivers_map_avl_annotated) \into \List[Nat0 \Product Nat0]
    =((1%n0 \product 3%n0)
        :: (2%n0 \product 10%n0)
        :: (3%n0 \product 21%n0)
        :: [])%list
  := Identity.reflexivity _.

(* The keys 1 and 3 go to 1, the key 2 to 0. *)
Example types_collection_all_computes_map_avl_annotated_push_forward
  : (Map.Avl.Annotated.push.forward Nat0.add Nat0.Zero
      (fun (k : Nat0) . Nat0.modulo k (Nat.Successor Nat.One))
      types_collection_all_delivers_map_avl_annotated) \into \List[Nat0 \Product Nat0]
    =((0%n0 \product 5%n0) :: (1%n0 \product 10%n0) :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_map_avl_annotated_sum
  : Map.Avl.Annotated.sum Nat0.add Nat0.Zero types_collection_all_delivers_map_avl_annotated = 15%n0
  := Identity.reflexivity _.

(* Every two keys go to their sum, with the product of their counts. *)
Example types_collection_all_computes_map_avl_annotated_convolve
  : (Map.Avl.Annotated.convolve Nat0.add Nat0.Zero Nat0.mul Nat0.add
      types_collection_all_delivers_map_avl_annotated
        types_collection_all_delivers_map_avl_annotated) \into \List[Nat0 \Product Nat0]
    =((2%n0 \product 9%n0)
        :: (3%n0 \product 30%n0)
        :: (4%n0 \product 67%n0)
        :: (5%n0 \product 70%n0)
        :: (6%n0 \product 49%n0)
        :: [])%list
    /\ Map.Avl.Annotated.sum Nat0.add Nat0.Zero
        (Map.Avl.Annotated.convolve Nat0.add Nat0.Zero Nat0.mul Nat0.add
          types_collection_all_delivers_map_avl_annotated
            types_collection_all_delivers_map_avl_annotated)
        = 225%n0
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

(* Adding [0] at the key [4] holds one key more and coincides; the normal
 * form drops it again.
 *)
Example types_collection_all_computes_map_avl_annotated_normalize
  : (Map.Avl.Annotated.normalize Nat0.Zero
      (Map.Avl.Annotated.add Nat0.add Nat0.Zero types_collection_all_delivers_map_avl_annotated
        (Map.Avl.Annotated.singleton 4%n0 Nat0.Zero))) \into \List[Nat0 \Product Nat0]
    =((1%n0 \product 3%n0)
        :: (2%n0 \product 5%n0)
        :: (3%n0 \product 7%n0)
        :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_map_avl_annotated_test_coincident
  : Map.Avl.Annotated.test.coincident Nat0.Zero types_collection_all_delivers_map_avl_annotated
      (Map.Avl.Annotated.add Nat0.add Nat0.Zero types_collection_all_delivers_map_avl_annotated
        (Map.Avl.Annotated.singleton 4%n0 Nat0.Zero))
    = true
    /\ Map.Avl.Annotated.test.coincident Nat0.Zero types_collection_all_delivers_map_avl_annotated
        (Map.Avl.Annotated.singleton 1%n0 3%n0)
        = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_list_sortedness_uniqueness
  : forall (A : Type) (R : A -> A -> Prop),
      (forall (a : A), ~ R a a) ->
      (forall (a : A) (b : A) (c : A),
        R a b -> R b c -> R a c) ->
      forall (l1 : List A) (l2 : List A),
        List.Proposition.Sorted R l1 -> List.Proposition.Sorted R l2 ->
        (forall (a : A), (List.Proposition.BelongsTo a l1 <-> List.Proposition.BelongsTo a l2)) ->
        l1 = l2
  := @List.Law.sortedness.uniqueness.

Example types_collection_all_delivers_list_sortedness_filtering
  : forall (A : Type) (R : A -> A -> Prop) (p : A -> Bool) (l : List A),
      List.Proposition.Sorted R l -> List.Proposition.Sorted R (List.filter p l)
  := @List.Law.sortedness.filtering.

Example types_collection_all_delivers_list_sortedness_monotonicity
  : forall (A : Type) (R : A -> A -> Prop) (S : A -> A -> Prop),
      (forall (a : A) (b : A), R a b -> S a b) ->
      forall (l : List A), List.Proposition.Sorted R l -> List.Proposition.Sorted S l
  := @List.Law.sortedness.monotonicity.

Example types_collection_all_delivers_list_sortedness_order_strict_reflection
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (l : List A),
      List.Proposition.Sorted (fun (x : A) (y : A) . (x \precedes y) = true) l <-> List.Proposition.Sorted R l
  := @List.Law.sortedness.order.strict.reflection.

Example types_collection_all_delivers_list_sortedness_order_reflection
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (l : List A),
      List.Proposition.Sorted (fun (x : A) (y : A) . (x \precedes_or_equal_to y) = true) l
      <-> List.Proposition.Sorted (Closure.Reflexive R) l
  := @List.Law.sortedness.order.reflection.

Example types_collection_all_computes_list_proposition_sorted_singleton
  : List.Proposition.Sorted Nat0.Proposition.LessThan (1%n0 :: [])%list
  := \verum \conj \verum.

Example types_collection_all_delivers_map_avl_insertion_iteration_absence
  : forall (k : Nat0) (m0 : Map.Avl Nat0 Bool) (l : List (Product Nat0 Bool)),
      (forall (v : Bool), ~ (List.Proposition.BelongsTo (k \product v) l)) ->
      Map.Avl.find k
        (List.fold.left
          (fun (m : Map.Avl Nat0 Bool) (p : Product Nat0 Bool) .
            Map.Avl.insert ((\pi_1 p) \product (\pi_2 p)) m)
          m0 l)
      = Map.Avl.find k m0
  := Map.Avl.Law.insertion.iteration.absence.

Example types_collection_all_delivers_map_avl_insertion_iteration_presence
  : forall (k : Nat0) (v : Bool) (m0 : Map.Avl Nat0 Bool)
      (l : List (Product Nat0 Bool)),
      List.Proposition.Sorted
        (fun (p : Product Nat0 Bool) (q : Product Nat0 Bool) .
          Nat0.Proposition.LessThan (\pi_1 p) (\pi_1 q))
        l ->
      List.Proposition.BelongsTo (k \product v) l ->
      Map.Avl.find k
        (List.fold.left
          (fun (m : Map.Avl Nat0 Bool) (p : Product Nat0 Bool) .
            Map.Avl.insert ((\pi_1 p) \product (\pi_2 p)) m)
          m0 l)
      = Some v
  := Map.Avl.Law.insertion.iteration.presence.

Example types_collection_all_delivers_map_avl_annotated_normalization_coincidence
  : forall (m : Map.Avl Nat0 Nat0),
      Map.Avl.Annotated.Proposition.Coincident Nat0.Zero (Map.Avl.Annotated.normalize Nat0.Zero m) m
  := Map.Avl.Annotated.Law.normalization.coincidence Nat0.Zero.

Example types_collection_all_delivers_map_avl_annotated_normalization_support
  : forall (m : Map.Avl Nat0 Nat0) (k : Nat0),
      Map.Avl.belongs_to k (Map.Avl.Annotated.normalize Nat0.Zero m)
      = Support.test Nat0.Zero (Map.Avl.Annotated.annotation Nat0.Zero k m)
  := Map.Avl.Annotated.Law.normalization.support Nat0.Zero.

Example types_collection_all_delivers_map_avl_annotated_normalization_canonicity
  : forall (m1 : Map.Avl Nat0 Nat0) (m2 : Map.Avl Nat0 Nat0),
      Map.Avl.Annotated.Proposition.Coincident Nat0.Zero m1 m2 ->
      Map.Avl.Annotated.normalize Nat0.Zero m1 = Map.Avl.Annotated.normalize Nat0.Zero m2
  := Map.Avl.Annotated.Law.normalization.canonicity Nat0.Zero.

Example types_collection_all_delivers_map_avl_annotated_normalization_idempotence
  : forall (m : Map.Avl Nat0 Nat0),
      Map.Avl.Annotated.normalize Nat0.Zero (Map.Avl.Annotated.normalize Nat0.Zero m)
      = Map.Avl.Annotated.normalize Nat0.Zero m
  := Map.Avl.Annotated.Law.normalization.idempotence Nat0.Zero.

Example types_collection_all_delivers_map_avl_annotated_coincidence_reflection
  : forall (m1 : Map.Avl Nat0 Nat0) (m2 : Map.Avl Nat0 Nat0),
      Map.Avl.Annotated.test.coincident Nat0.Zero m1 m2 = true
        <-> Map.Avl.Annotated.Proposition.Coincident Nat0.Zero m1 m2
  := Map.Avl.Annotated.Law.coincidence.reflection Nat0.Zero.

Example types_collection_all_delivers_map_avl_annotated_coincidence_symmetry
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (A : Type) (zero : A)
      (m1 : Map.Avl K A) (m2 : Map.Avl K A),
      Map.Avl.Annotated.Proposition.Coincident zero m1 m2 -> Map.Avl.Annotated.Proposition.Coincident zero m2 m1
  := @Map.Avl.Annotated.Law.coincidence.symmetry.

Example types_collection_all_delivers_map_avl_annotated_singleton_specification
  : forall (k : Nat0) (a : Nat0) (u : Nat0),
      Map.Avl.Annotated.annotation Nat0.Zero u (Map.Avl.Annotated.singleton k a)
      = Support.iverson Nat0.Zero a (k == u)
  := Map.Avl.Annotated.Law.singleton.specification Nat0.Zero.

Example types_collection_all_delivers_map_avl_annotated_pushing_forward_specification
  : forall (h : Nat0 -> Nat0) (m : Map.Avl Nat0 Nat0) (u : Nat0),
      Map.Avl.Annotated.annotation Nat0.Zero u
        (Map.Avl.Annotated.push.forward Nat0.add Nat0.Zero h m)
      = Map.Avl.Annotated.sum Nat0.add Nat0.Zero
          (Map.Avl.Annotated.scale Nat0.mul
            (fun (k : Nat0) .
              Support.iverson Nat0.Zero (Nat0.Positive Nat.One) ((h k) == u))
            m)
  := Map.Avl.Annotated.Law.pushing.forward.specification.

Example types_collection_all_delivers_map_avl_annotated_sum_splitting
  : forall (p : Nat0 -> Bool) (m : Map.Avl Nat0 Nat0),
      Map.Avl.Annotated.sum Nat0.add Nat0.Zero m
      = Nat0.add
          (Map.Avl.Annotated.sum Nat0.add Nat0.Zero
            (Map.Avl.Annotated.scale Nat0.mul
              (Support.iverson Nat0.Zero (Nat0.Positive Nat.One) \compose p) m))
          (Map.Avl.Annotated.sum Nat0.add Nat0.Zero
            (Map.Avl.Annotated.scale Nat0.mul
              (fun (k : Nat0) .
                Support.iverson Nat0.Zero (Nat0.Positive Nat.One) (\not (p k)))
              m))
  := Map.Avl.Annotated.Law.sum.splitting.

Example types_collection_all_delivers_map_avl_annotated_addition_specification
  : forall (m1 : Map.Avl Nat0 Nat0) (m2 : Map.Avl Nat0 Nat0) (u : Nat0),
      Map.Avl.Annotated.annotation Nat0.Zero u (Map.Avl.Annotated.add Nat0.add Nat0.Zero m1 m2)
      = Nat0.add (Map.Avl.Annotated.annotation Nat0.Zero u m1)
        (Map.Avl.Annotated.annotation Nat0.Zero u m2)
  := Map.Avl.Annotated.Law.addition.specification.

Example types_collection_all_delivers_map_avl_annotated_sum_congruence
  : forall (m1 : Map.Avl Nat0 Nat0) (m2 : Map.Avl Nat0 Nat0),
      Map.Avl.Annotated.Proposition.Coincident Nat0.Zero m1 m2 ->
      Map.Avl.Annotated.sum Nat0.add Nat0.Zero m1 = Map.Avl.Annotated.sum Nat0.add Nat0.Zero m2
  := Map.Avl.Annotated.Law.sum.congruence.

Example types_collection_all_delivers_map_avl_annotated_accumulation_congruence
  : forall (h : Nat0 -> Nat0) (g : Nat0 -> Bool -> Nat0) (m1 : Map.Avl Nat0 Bool)
      (m2 : Map.Avl Nat0 Bool) (init : Map.Avl Nat0 Nat0),
      (forall (k : Nat0), g k false = Nat0.Zero) ->
      Map.Avl.Annotated.Proposition.Coincident false m1 m2 ->
      Map.Avl.Annotated.Proposition.Coincident Nat0.Zero
        (Map.Avl.Annotated.accumulate Nat0.add Nat0.Zero h g m1 init)
        (Map.Avl.Annotated.accumulate Nat0.add Nat0.Zero h g m2 init)
  := Map.Avl.Annotated.Law.accumulation.congruence false.

Example types_collection_all_delivers_map_avl_annotated_sum_additivity
  : forall (m1 : Map.Avl Nat0 Nat0) (m2 : Map.Avl Nat0 Nat0),
      Map.Avl.Annotated.sum Nat0.add Nat0.Zero (Map.Avl.Annotated.add Nat0.add Nat0.Zero m1 m2)
      = Nat0.add (Map.Avl.Annotated.sum Nat0.add Nat0.Zero m1)
        (Map.Avl.Annotated.sum Nat0.add Nat0.Zero m2)
  := Map.Avl.Annotated.Law.sum.additivity.

Example types_collection_all_delivers_map_avl_annotated_sum_homogeneity
  : forall (a : Nat0) (m : Map.Avl Nat0 Nat0),
      Map.Avl.Annotated.sum Nat0.add Nat0.Zero
        (Map.Avl.Annotated.scale Nat0.mul (fun (_ : Nat0) . a) m)
      = Nat0.mul a (Map.Avl.Annotated.sum Nat0.add Nat0.Zero m)
  := Map.Avl.Annotated.Law.sum.homogeneity.

Example types_collection_all_delivers_map_avl_annotated_sum_invariance
  : forall (h : Nat0 -> Nat0) (m : Map.Avl Nat0 Nat0),
      Map.Avl.Annotated.sum Nat0.add Nat0.Zero
        (Map.Avl.Annotated.push.forward Nat0.add Nat0.Zero h m)
      = Map.Avl.Annotated.sum Nat0.add Nat0.Zero m
  := Map.Avl.Annotated.Law.sum.invariance.

Example types_collection_all_delivers_map_avl_annotated_sum_multiplicativity
  : forall (h : Nat0 -> Nat0 -> Nat0) (m1 : Map.Avl Nat0 Nat0)
      (m2 : Map.Avl Nat0 Nat0),
      Map.Avl.Annotated.sum Nat0.add Nat0.Zero
        (Map.Avl.Annotated.convolve Nat0.add Nat0.Zero Nat0.mul h m1 m2)
      = Nat0.mul (Map.Avl.Annotated.sum Nat0.add Nat0.Zero m1)
        (Map.Avl.Annotated.sum Nat0.add Nat0.Zero m2)
  := Map.Avl.Annotated.Law.sum.multiplicativity.

Example types_collection_all_delivers_map_avl_annotated_sum_weighting_convolution
  : forall (f : Nat0 -> Nat0) (h : Nat0 -> Nat0 -> Nat0) (m1 : Map.Avl Nat0 Nat0)
      (m2 : Map.Avl Nat0 Nat0),
      Map.Avl.Annotated.sum Nat0.add Nat0.Zero
        (Map.Avl.Annotated.scale Nat0.mul f
          (Map.Avl.Annotated.convolve Nat0.add Nat0.Zero Nat0.mul h m1 m2))
      = List.fold.left.map Nat0.add Nat0.Zero
          (fun (p1 : Product Nat0 Nat0) .
            List.fold.left.map Nat0.add Nat0.Zero
              (fun (p2 : Product Nat0 Nat0) .
                Nat0.mul (f (h (\pi_1 p1) (\pi_1 p2)))
                  (Nat0.mul (\pi_2 p1) (\pi_2 p2)))
              (m2 \into \List[Nat0 \Product Nat0]))
          (m1 \into \List[Nat0 \Product Nat0])
  := Map.Avl.Annotated.Law.sum.weighting.convolution.

Example types_collection_all_delivers_map_avl_annotated_sum_weighting
  : forall (f : Nat0 -> Nat0) (h : Nat0 -> Nat0) (g : Nat0 -> Nat0 -> Nat0)
      (m : Map.Avl Nat0 Nat0) (init : Map.Avl Nat0 Nat0),
      Map.Avl.Annotated.sum Nat0.add Nat0.Zero
        (Map.Avl.Annotated.scale Nat0.mul f
          (Map.Avl.Annotated.accumulate Nat0.add Nat0.Zero h g m init))
      = Nat0.add
          (Map.Avl.Annotated.sum Nat0.add Nat0.Zero (Map.Avl.Annotated.scale Nat0.mul f init))
          (List.fold.left.map Nat0.add Nat0.Zero
            (fun (p : Product Nat0 Nat0) .
              Nat0.mul (f (h (\pi_1 p))) (g (\pi_1 p) (\pi_2 p)))
            (m \into \List[Nat0 \Product Nat0]))
  := Map.Avl.Annotated.Law.sum.weighting.

Example types_collection_all_delivers_map_avl_annotated_sum_monotonicity
  : forall (R : Nat0 -> Nat0 -> Prop) (m1 : Map.Avl Nat0 Nat0)
      (m2 : Map.Avl Nat0 Nat0),
      R Nat0.Zero Nat0.Zero ->
      (forall (a : Nat0) (b : Nat0) (c : Nat0) (d : Nat0),
        R a c -> R b d -> R (Nat0.add a b) (Nat0.add c d)) ->
      (forall (k : Nat0),
        R (Map.Avl.Annotated.annotation Nat0.Zero k m1)
          (Map.Avl.Annotated.annotation Nat0.Zero k m2)) ->
      R (Map.Avl.Annotated.sum Nat0.add Nat0.Zero m1) (Map.Avl.Annotated.sum Nat0.add Nat0.Zero m2)
  := Map.Avl.Annotated.Law.sum.monotonicity.

Example types_collection_all_delivers_map_avl_annotated_sum_bound
  : forall (R : Nat0 -> Nat0 -> Prop) (m : Map.Avl Nat0 Nat0) (k : Nat0),
      (forall (a : Nat0), R a a) ->
      (forall (a : Nat0), R Nat0.Zero a) ->
      (forall (a : Nat0) (b : Nat0) (c : Nat0) (d : Nat0),
        R a c -> R b d -> R (Nat0.add a b) (Nat0.add c d)) ->
      R (Map.Avl.Annotated.annotation Nat0.Zero k m) (Map.Avl.Annotated.sum Nat0.add Nat0.Zero m)
  := Map.Avl.Annotated.Law.sum.bound.

Example types_collection_all_delivers_map_avl_annotated_pushing_forward_composition
  : forall (h1 : Nat0 -> Nat0) (h2 : Nat0 -> Nat0) (m : Map.Avl Nat0 Nat0),
      Map.Avl.Annotated.Proposition.Coincident Nat0.Zero
        (Map.Avl.Annotated.push.forward Nat0.add Nat0.Zero h2
          (Map.Avl.Annotated.push.forward Nat0.add Nat0.Zero h1 m))
        (Map.Avl.Annotated.push.forward Nat0.add Nat0.Zero (h2 \compose h1) m)
  := Map.Avl.Annotated.Law.pushing.forward.composition.

Example types_collection_all_delivers_map_avl_annotated_scaling_extensionality
  : forall (f : Nat0 -> Nat0) (g : Nat0 -> Nat0) (m : Map.Avl Nat0 Nat0),
      (forall (k : Nat0), f k = g k \/ Map.Avl.Annotated.annotation Nat0.Zero k m = Nat0.Zero) ->
      Map.Avl.Annotated.Proposition.Coincident Nat0.Zero
        (Map.Avl.Annotated.scale Nat0.mul f m) (Map.Avl.Annotated.scale Nat0.mul g m)
  := Map.Avl.Annotated.Law.scaling.extensionality.

Example types_collection_all_delivers_map_avl_annotated_pushing_forward_extensionality
  : forall (h1 : Nat0 -> Nat0) (h2 : Nat0 -> Nat0) (m : Map.Avl Nat0 Nat0),
      (forall (k : Nat0), h1 k = h2 k \/ Map.Avl.Annotated.annotation Nat0.Zero k m = Nat0.Zero) ->
      Map.Avl.Annotated.Proposition.Coincident Nat0.Zero
        (Map.Avl.Annotated.push.forward Nat0.add Nat0.Zero h1 m)
        (Map.Avl.Annotated.push.forward Nat0.add Nat0.Zero h2 m)
  := Map.Avl.Annotated.Law.pushing.forward.extensionality.

Example types_collection_all_delivers_map_avl_annotated_pushing_forward_monotonicity
  : forall (R : Nat0 -> Nat0 -> Prop) (h : Nat0 -> Nat0) (m1 : Map.Avl Nat0 Nat0)
      (m2 : Map.Avl Nat0 Nat0) (u : Nat0),
      R Nat0.Zero Nat0.Zero ->
      (forall (a : Nat0) (b : Nat0) (c : Nat0) (d : Nat0),
        R a c -> R b d -> R (Nat0.add a b) (Nat0.add c d)) ->
      (forall (k : Nat0),
        R (Map.Avl.Annotated.annotation Nat0.Zero k m1)
          (Map.Avl.Annotated.annotation Nat0.Zero k m2)) ->
      R
        (Map.Avl.Annotated.annotation Nat0.Zero u
          (Map.Avl.Annotated.push.forward Nat0.add Nat0.Zero h m1))
        (Map.Avl.Annotated.annotation Nat0.Zero u
          (Map.Avl.Annotated.push.forward Nat0.add Nat0.Zero h m2))
  := Map.Avl.Annotated.Law.pushing.forward.monotonicity.

Example types_collection_all_delivers_map_avl_annotated_pushing_forward_inversion
  : forall (h : Nat0 -> Nat0) (g : Nat0 -> Nat0) (m : Map.Avl Nat0 Nat0) (u : Nat0),
      (forall (k : Nat0), g (h k) = k \/ Map.Avl.Annotated.annotation Nat0.Zero k m = Nat0.Zero) ->
      Map.Avl.Annotated.annotation Nat0.Zero u
        (Map.Avl.Annotated.push.forward Nat0.add Nat0.Zero h m)
      = Support.iverson Nat0.Zero (Map.Avl.Annotated.annotation Nat0.Zero (g u) m)
          ((h (g u)) == u)
  := Map.Avl.Annotated.Law.pushing.forward.inversion.

Example types_collection_all_delivers_map_avl_annotated_convolution_specification
  : forall (h : Nat0 -> Nat0 -> Nat0) (m1 : Map.Avl Nat0 Nat0)
      (m2 : Map.Avl Nat0 Nat0) (u : Nat0),
      Map.Avl.Annotated.annotation Nat0.Zero u
        (Map.Avl.Annotated.convolve Nat0.add Nat0.Zero Nat0.mul h m1 m2)
      = Map.Avl.Annotated.sum Nat0.add Nat0.Zero
          (Map.Avl.Annotated.scale Nat0.mul
            (fun (k2 : Nat0) .
              Map.Avl.Annotated.annotation Nat0.Zero u
                (Map.Avl.Annotated.push.forward Nat0.add Nat0.Zero
                  (fun (k1 : Nat0) . h k1 k2) m1))
            m2)
  := Map.Avl.Annotated.Law.convolution.specification.

Example types_collection_all_delivers_interval
  : Interval Nat0
  := Interval.introduction
      (Interval.Endpoint.Closed 2%n0) (Interval.Endpoint.Open (Finite 5%n0)).

Example types_collection_all_delivers_interval_endpoint_induction
  : forall (A : Type) (P : Interval.Endpoint A -> Prop),
      (forall (a : A), P (Interval.Endpoint.Closed a)) ->
      (forall (e : Extended A), P (Interval.Endpoint.Open e)) ->
      (forall (b : Interval.Endpoint A), P b)
  := Interval.Endpoint.induction.

Example types_collection_all_delivers_interval_induction
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R)
        (P : Interval A -> Prop),
      (forall (inferior : Interval.Endpoint A) (superior : Interval.Endpoint A),
        P (Interval.introduction inferior superior)) ->
      (forall (i : Interval A), P i)
  := Interval.induction.

Example types_collection_all_computes_interval_endpoint_test_inferior
  : Interval.Endpoint.test.inferior (Interval.Endpoint.Closed 2%n0) 2%n0 = true
    /\ Interval.Endpoint.test.inferior (Interval.Endpoint.Open (Finite 2%n0)) 2%n0
        = false
    /\ Interval.Endpoint.test.inferior (Interval.Endpoint.Open -inf) 0%n0 = true
  := (Identity.reflexivity _) \conj ((Identity.reflexivity _) \conj (Identity.reflexivity _)).

Example types_collection_all_computes_interval_endpoint_test_superior
  : Interval.Endpoint.test.superior (Interval.Endpoint.Closed 5%n0) 5%n0 = true
    /\ Interval.Endpoint.test.superior (Interval.Endpoint.Open (Finite 5%n0)) 5%n0
        = false
    /\ Interval.Endpoint.test.superior (Interval.Endpoint.Open +inf) 9%n0 = true
  := (Identity.reflexivity _) \conj ((Identity.reflexivity _) \conj (Identity.reflexivity _)).

Example types_collection_all_computes_interval_inferior
  : Interval.inferior
      (Interval.introduction
        (Interval.Endpoint.Closed 2%n0) (Interval.Endpoint.Open (Finite 5%n0)))
    = Interval.Endpoint.Closed 2%n0
  := Identity.reflexivity _.

Example types_collection_all_computes_interval_superior
  : Interval.superior
      (Interval.introduction
        (Interval.Endpoint.Closed 2%n0) (Interval.Endpoint.Open (Finite 5%n0)))
    = Interval.Endpoint.Open (Finite 5%n0)
  := Identity.reflexivity _.

Example types_collection_all_computes_interval_belongs_to
  : Interval.belongs_to 2%n0
      (Interval.introduction
        (Interval.Endpoint.Closed 2%n0) (Interval.Endpoint.Open (Finite 5%n0)))
    = true
    /\ Interval.belongs_to 5%n0
        (Interval.introduction
          (Interval.Endpoint.Closed 2%n0) (Interval.Endpoint.Open (Finite 5%n0)))
        = false
    /\ Interval.belongs_to 1%n0
        (Interval.introduction
          (Interval.Endpoint.Closed 2%n0) (Interval.Endpoint.Open +inf))
        = false
  := (Identity.reflexivity _) \conj ((Identity.reflexivity _) \conj (Identity.reflexivity _)).

Example types_collection_all_delivers_interval_membership
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (x : A)
        (i : Interval A),
      Interval.Proposition.BelongsTo x i = (Interval.Proposition.BelongsTo x i)
  := fun (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (x : A)
    (i : Interval A) .
      Identity.reflexivity (Interval.Proposition.BelongsTo x i).

Example types_collection_all_delivers_interval_proposition_belongs_to
  : Interval.Proposition.BelongsTo 3%n0 (Interval.introduction
      (Interval.Endpoint.Closed 2%n0) (Interval.Endpoint.Open (Finite 5%n0))).
Proof.
  per reflexionem Interval.Law.membership.reflection.
Qed.

Example types_collection_all_delivers_interval_endpoint_inferiority_reflection
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R)
        (b : Interval.Endpoint A) (x : A),
      Assert (Interval.Endpoint.test.inferior b x)
      <-> Interval.Endpoint.Proposition.Inferior R b x
  := @Interval.Endpoint.Law.inferiority.reflection.

Example types_collection_all_delivers_interval_endpoint_inferiority_closed_specification
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R)
      (a : A) (x : A),
      Interval.Endpoint.Proposition.Inferior R (Interval.Endpoint.Closed a) x <-> Closure.Reflexive R a x
  := @Interval.Endpoint.Law.inferiority.closed.specification.

Example types_collection_all_delivers_interval_endpoint_inferiority_open_specification
  : forall (A : Type) (R : A -> A -> Prop)
      (a : A) (x : A),
      Interval.Endpoint.Proposition.Inferior R (Interval.Endpoint.Open (Finite a)) x <-> R a x
  := @Interval.Endpoint.Law.inferiority.open.specification.

Example types_collection_all_delivers_interval_endpoint_inferiority_negative_universality
  : forall (A : Type) (R : A -> A -> Prop) (x : A),
      Interval.Endpoint.Proposition.Inferior R (Interval.Endpoint.Open -inf) x
  := @Interval.Endpoint.Law.inferiority.negative.universality.

Example types_collection_all_delivers_interval_endpoint_inferiority_positive_exclusion
  : forall (A : Type) (R : A -> A -> Prop) (x : A),
      ~ Interval.Endpoint.Proposition.Inferior R (Interval.Endpoint.Open +inf) x
  := @Interval.Endpoint.Law.inferiority.positive.exclusion.

Example types_collection_all_delivers_interval_endpoint_superiority_reflection
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R)
        (b : Interval.Endpoint A) (x : A),
      Assert (Interval.Endpoint.test.superior b x)
      <-> Interval.Endpoint.Proposition.Superior R b x
  := @Interval.Endpoint.Law.superiority.reflection.

Example types_collection_all_delivers_interval_endpoint_superiority_closed_specification
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R)
      (c : A) (x : A),
      Interval.Endpoint.Proposition.Superior R (Interval.Endpoint.Closed c) x <-> Closure.Reflexive R x c
  := @Interval.Endpoint.Law.superiority.closed.specification.

Example types_collection_all_delivers_interval_endpoint_superiority_open_specification
  : forall (A : Type) (R : A -> A -> Prop)
      (c : A) (x : A),
      Interval.Endpoint.Proposition.Superior R (Interval.Endpoint.Open (Finite c)) x <-> R x c
  := @Interval.Endpoint.Law.superiority.open.specification.

Example types_collection_all_delivers_interval_endpoint_superiority_positive_universality
  : forall (A : Type) (R : A -> A -> Prop) (x : A),
      Interval.Endpoint.Proposition.Superior R (Interval.Endpoint.Open +inf) x
  := @Interval.Endpoint.Law.superiority.positive.universality.

Example types_collection_all_delivers_interval_endpoint_superiority_negative_exclusion
  : forall (A : Type) (R : A -> A -> Prop) (x : A),
      ~ Interval.Endpoint.Proposition.Superior R (Interval.Endpoint.Open -inf) x
  := @Interval.Endpoint.Law.superiority.negative.exclusion.

Example types_collection_all_delivers_interval_membership_reflection
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (x : A)
        (i : Interval A),
      Assert (Interval.belongs_to x i) <-> Interval.Proposition.BelongsTo x i
  := @Interval.Law.membership.reflection.

Example types_collection_all_computes_interval_start_finish
  : Interval.start
      (Interval.introduction
        (Interval.Endpoint.Closed 2%n0) (Interval.Endpoint.Open +inf))
    = Finite 2%n0
    /\ Interval.finish
        (Interval.introduction
          (Interval.Endpoint.Closed 2%n0) (Interval.Endpoint.Open +inf))
        = +inf
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_interval_proposition_bounded
  : Interval.Proposition.Bounded
      (Interval.introduction
        (Interval.Endpoint.Closed 2%n0) (Interval.Endpoint.Open (Finite 5%n0)))
  := Exists.introduction 2%n0
      (Exists.introduction 5%n0 ((Identity.reflexivity _) \conj (Identity.reflexivity _))).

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
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_interval_allen_relate_meets
  : Interval.Allen.relate
      (Interval.introduction
        (Interval.Endpoint.Closed 0%n0) (Interval.Endpoint.Closed 1%n0))
      (Interval.introduction
        (Interval.Endpoint.Closed 1%n0) (Interval.Endpoint.Closed 2%n0))
    = Interval.Allen.meets
    /\ Interval.Allen.relate
        (Interval.introduction
          (Interval.Endpoint.Closed 0%n0) (Interval.Endpoint.Open (Finite 1%n0)))
        (Interval.introduction
          (Interval.Endpoint.Closed 1%n0) (Interval.Endpoint.Closed 2%n0))
        = Interval.Allen.meets
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_interval_allen_relate_equals
  : Interval.Allen.relate
      (Interval.introduction
        (Interval.Endpoint.Closed 0%n0) (Interval.Endpoint.Closed 1%n0))
      (Interval.introduction
        (Interval.Endpoint.Closed 0%n0) (Interval.Endpoint.Open (Finite 1%n0)))
    = Interval.Allen.equals
  := Identity.reflexivity _.

Example types_collection_all_computes_interval_allen_relate_infinite_end
  : Interval.Allen.relate
      (Interval.introduction
        (Interval.Endpoint.Closed 2%n0) (Interval.Endpoint.Open +inf))
      (Interval.introduction
        (Interval.Endpoint.Closed 5%n0) (Interval.Endpoint.Closed 9%n0))
    = Interval.Allen.contains
    /\ Interval.Allen.relate
        (Interval.introduction
          (Interval.Endpoint.Closed 5%n0) (Interval.Endpoint.Closed 9%n0))
        (Interval.introduction
          (Interval.Endpoint.Open -inf) (Interval.Endpoint.Open +inf))
        = Interval.Allen.during
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_interval_allen_test_composition_sound
  : Interval.Allen.test.composition.sound (0%n0 :: 1%n0 :: 2%n0 :: [])%list = true
  := Identity.reflexivity _.

Example types_collection_all_computes_interval_allen_test_composition_realizable
  : Interval.Allen.test.composition.realizable Interval.Allen.composition.places
      Interval.Allen.before Interval.Allen.meets Interval.Allen.before = true
    /\ Interval.Allen.test.composition.realizable Interval.Allen.composition.places
         Interval.Allen.before Interval.Allen.meets Interval.Allen.after = false
  := Conjunction.introduction (Identity.reflexivity _) (Identity.reflexivity _).

Example types_collection_all_computes_interval_allen_test_composition_complete
  : Interval.Allen.test.composition.complete Interval.Allen.meets Interval.Allen.during = true
  := Identity.reflexivity _.

Example types_collection_all_delivers_interval_allen_relation_specification
  : forall (r : Interval.Allen) (i : Interval Nat0) (j : Interval Nat0),
      Interval.Allen.Proposition.Proper i -> Interval.Allen.Proposition.Proper j
      -> (Interval.Allen.Proposition.Holds r i j <-> Interval.Allen.relate i j = r)
  := @Interval.Allen.Law.relation.specification Nat0 _ _ _.

Example types_collection_all_delivers_interval_allen_relation_converse
  : forall (i : Interval Nat0) (j : Interval Nat0),
      Interval.Allen.Proposition.Proper i -> Interval.Allen.Proposition.Proper j
      -> Interval.Allen.relate j i = Interval.Allen.converse (Interval.Allen.relate i j)
  := @Interval.Allen.Law.relation.converse Nat0 _ _ _.

Example types_collection_all_computes_interval_allen_compare
  : (Interval.Allen.before <=> Interval.Allen.after) = Comparison.Less
    /\ (Interval.Allen.equals <=> Interval.Allen.equals) = Comparison.Equal
    /\ (Interval.Allen.met_by <=> Interval.Allen.meets) = Comparison.Greater
  := (Identity.reflexivity _) \conj
      ((Identity.reflexivity _) \conj (Identity.reflexivity _)).

Example types_collection_all_delivers_interval_allen_ordered
  : Ordered Interval.Allen.Proposition.Precedes
  := _.

Example types_collection_all_delivers_interval_allen_order_strict_transitivity
  : forall (r : Interval.Allen) (s : Interval.Allen) (t : Interval.Allen),
      Interval.Allen.Proposition.Precedes r s -> Interval.Allen.Proposition.Precedes s t -> Interval.Allen.Proposition.Precedes r t
  := @Interval.Allen.Law.order.strict.transitivity.

Example types_collection_all_delivers_interval_allen_equality_reflection
  : forall (r : Interval.Allen) (s : Interval.Allen),
      Interval.Allen.equal_to r s = true <-> r = s
  := Interval.Allen.Law.equality.reflection.

Example types_collection_all_delivers_interval_allen_order_strict_reflection
  : forall (r : Interval.Allen) (s : Interval.Allen),
      Interval.Allen.precedes r s = true <-> Interval.Allen.Proposition.Precedes r s
  := Interval.Allen.Law.order.strict.reflection.

Example types_collection_all_delivers_interval_allen_order_strict_irreflexivity
  : forall (r : Interval.Allen), ~ (Interval.Allen.Proposition.Precedes r r)
  := Interval.Allen.Law.order.strict.irreflexivity.

Example types_collection_all_delivers_interval_allen_order_strict_trichotomy
  : forall (r : Interval.Allen) (s : Interval.Allen),
      Interval.Allen.Proposition.Precedes r s \/ r = s \/ Interval.Allen.Proposition.Precedes s r
  := Interval.Allen.Law.order.strict.trichotomy.

Example types_collection_all_computes_interval_allen_compose
  : Interval.Allen.compose Interval.Allen.meets Interval.Allen.meets
    = ({ Interval.Allen.before })%menge_ordered
    /\ (Interval.Allen.compose Interval.Allen.overlaps Interval.Allen.overlaps)
        \into \List[Interval.Allen]
        =(Interval.Allen.before :: Interval.Allen.meets :: Interval.Allen.overlaps :: [])%list
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_interval_allen_compose_membership
  : Menge.Ordered.Proposition.BelongsTo Interval.Allen.equals (Interval.Allen.compose Interval.Allen.during Interval.Allen.contains)
    /\ Menge.Ordered.belongs_to Interval.Allen.after
        (Interval.Allen.compose Interval.Allen.before Interval.Allen.before)
        = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_interval_allen_composition_soundness
  : forall (i : Interval Nat0) (j : Interval Nat0) (k : Interval Nat0),
      Interval.Allen.Proposition.Proper i -> Interval.Allen.Proposition.Proper j -> Interval.Allen.Proposition.Proper k
      -> Menge.Ordered.Proposition.BelongsTo (Interval.Allen.relate i k) (Interval.Allen.compose (Interval.Allen.relate i j) (Interval.Allen.relate j k))
  := @Interval.Allen.Law.composition.soundness Nat0 _ _ _.

Example types_collection_all_delivers_interval_allen_composition_completeness
  : forall (q0 : Extended Nat0) (q1 : Extended Nat0) (q2 : Extended Nat0) (q3 : Extended Nat0)
      (q4 : Extended Nat0) (q5 : Extended Nat0),
      (q0 <=> q1) = Comparison.Less -> (q1 <=> q2) = Comparison.Less
      -> (q2 <=> q3) = Comparison.Less -> (q3 <=> q4) = Comparison.Less
      -> (q4 <=> q5) = Comparison.Less
      -> forall (r : Interval.Allen) (s : Interval.Allen) (t : Interval.Allen),
        Menge.Ordered.Proposition.BelongsTo t (Interval.Allen.compose r s)
        -> forsome (i : Interval Nat0) (j : Interval Nat0)
            (k : Interval Nat0),
          Interval.Allen.Proposition.Proper i /\ Interval.Allen.Proposition.Proper j /\ Interval.Allen.Proposition.Proper k
          /\ Interval.Allen.relate i j = r /\ Interval.Allen.relate j k = s
          /\ Interval.Allen.relate i k = t
  := @Interval.Allen.Law.composition.completeness Nat0 _ _ _.

Example types_collection_all_delivers_interval_allen_composition_completeness_bounded
  : forall (a0 : Nat0) (a1 : Nat0) (a2 : Nat0) (a3 : Nat0) (a4 : Nat0) (a5 : Nat0),
      (a0 < a1)%n0 -> (a1 < a2)%n0 -> (a2 < a3)%n0 -> (a3 < a4)%n0 -> (a4 < a5)%n0
      -> forall (r : Interval.Allen) (s : Interval.Allen) (t : Interval.Allen),
        Menge.Ordered.Proposition.BelongsTo t (Interval.Allen.compose r s)
        -> forsome (i : Interval Nat0) (j : Interval Nat0)
            (k : Interval Nat0),
          (Interval.Allen.Proposition.Proper i /\ Interval.Proposition.Bounded i)
          /\ (Interval.Allen.Proposition.Proper j /\ Interval.Proposition.Bounded j)
          /\ (Interval.Allen.Proposition.Proper k /\ Interval.Proposition.Bounded k)
          /\ Interval.Allen.relate i j = r /\ Interval.Allen.relate j k = s
          /\ Interval.Allen.relate i k = t
  := @Interval.Allen.Law.composition.completeness.bounded Nat0 _ _ _.

Example types_collection_all_delivers_interval_allen_composition_completeness_unbounded
  : forall (a0 : Nat0) (a1 : Nat0) (a2 : Nat0) (a3 : Nat0),
      (a0 < a1)%n0 -> (a1 < a2)%n0 -> (a2 < a3)%n0
      -> forall (r : Interval.Allen) (s : Interval.Allen) (t : Interval.Allen),
        Menge.Ordered.Proposition.BelongsTo t (Interval.Allen.compose r s)
        -> forsome (i : Interval Nat0) (j : Interval Nat0)
            (k : Interval Nat0),
          Interval.Allen.Proposition.Proper i /\ Interval.Allen.Proposition.Proper j /\ Interval.Allen.Proposition.Proper k
          /\ Interval.Allen.relate i j = r /\ Interval.Allen.relate j k = s
          /\ Interval.Allen.relate i k = t
  := @Interval.Allen.Law.composition.completeness.unbounded Nat0 _ _ _.

Example types_collection_all_range
  : Range Nat0.Fast.increment
      (\swap Nat0.Fast.sub.saturating)
  := Range.introduction Nat0.Fast.increment
      (\swap Nat0.Fast.sub.saturating)
      2%nat0_fast_decimal 8%nat0_fast_decimal 3%nat_fast_decimal.

Example types_collection_all_range_inclusive
  : Range.Inclusive Nat0.Fast.increment
      (\swap Nat0.Fast.sub.saturating)
  := Range.Inclusive.introduction Nat0.Fast.increment
      (\swap Nat0.Fast.sub.saturating)
      2%nat0_fast_decimal 8%nat0_fast_decimal 3%nat_fast_decimal.

Example types_collection_all_delivers_range_induction
  : forall (A : Type) (E : Comparable A) (step : A -> A) (steps : A -> A -> Nat0.Fast)
      (P : Range step steps -> Prop),
      (forall (inferior : A) (superior : A) (stride : Nat.Fast),
        P (Range.introduction step steps inferior superior stride)) ->
      (forall (r : Range step steps), P r)
  := Range.induction.

Example types_collection_all_computes_range_fields
  : Range.inferior types_collection_all_range = 2%nat0_fast_decimal
    /\ Range.superior types_collection_all_range = 8%nat0_fast_decimal
    /\ Range.stride types_collection_all_range = 3%nat_fast_decimal
  := (Identity.reflexivity _) \conj ((Identity.reflexivity _) \conj (Identity.reflexivity _)).

Example types_collection_all_computes_range_advance
  : Range.advance Nat0.Fast.increment 3%nat0_fast_decimal 2%nat0_fast_decimal
    = 5%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_collection_all_computes_range_into_list
  : types_collection_all_range \into \List[Nat0.Fast]
    =(2%nat0_fast_decimal :: 5%nat0_fast_decimal :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_range_belongs_to
  : Range.belongs_to 5%nat0_fast_decimal types_collection_all_range = true
    /\ Range.belongs_to 8%nat0_fast_decimal types_collection_all_range = false
    /\ Range.belongs_to 3%nat0_fast_decimal types_collection_all_range = false
  := (Identity.reflexivity _) \conj ((Identity.reflexivity _) \conj (Identity.reflexivity _)).

Example types_collection_all_delivers_range_wf
  : forall (A : Type) (step : A -> A),
      WF (fun (s' : A \Product Nat0.Fast \Product Nat.Fast)
        (s : A \Product Nat0.Fast \Product Nat.Fast) .
            forsome (a : A), Range.curr s = Some a /\ Range.next step s = s')
  := @Range.wf.

Example types_collection_all_delivers_range_iterator
  : forall (A : Type), (A -> A) -> Iterator (A \Product Nat0.Fast \Product Nat.Fast) A
  := @Range.iterator.

Example types_collection_all_delivers_range_conversion_iterator_membership
  : forall (A : Type) (step : A -> A) (x : A) (k : Nat0.Fast) (c : A) (d : Nat.Fast),
      List.Proposition.BelongsTo x (List.collect (I := Range.iterator step) ((c \product k) \product d))
      <-> forsome (j : Nat0.Fast),
            (j * Nat0.Fast.Positive d < k)%nat0_fast
            /\ x = Range.advance step (j * Nat0.Fast.Positive d)%nat0_fast c
  := @Range.Law.collecting.membership.

Example types_collection_all_delivers_range_conversion_list_membership
  : forall (A : Type) (E : Comparable A) (step : A -> A) (steps : A -> A -> Nat0.Fast)
      (x : A) (r : Range step steps),
      List.Proposition.BelongsTo x (r \into \List[A]) <-> Range.Proposition.BelongsTo x r
  := @Range.Law.conversion.list.membership.

Example types_collection_all_delivers_range_membership_reflection
  : forall (A : Type) (E : Comparable A) (step : A -> A) (steps : A -> A -> Nat0.Fast)
      (x : A) (r : Range step steps),
      Assert (Range.belongs_to x r) <-> Range.Proposition.BelongsTo x r
  := @Range.Law.membership.reflection.

Example types_collection_all_delivers_range_membership
  : forall (A : Type) (E : Comparable A) (step : A -> A) (steps : A -> A -> Nat0.Fast)
      (x : A) (r : Range step steps),
      Range.Proposition.BelongsTo x r = (Range.Proposition.BelongsTo x r)
  := fun (A : Type) (E : Comparable A) (step : A -> A) (steps : A -> A -> Nat0.Fast)
      (x : A) (r : Range step steps) .
      Identity.reflexivity (Range.Proposition.BelongsTo x r).

Example types_collection_all_computes_range_iterable
  : List.collect (Iterable.seed types_collection_all_range)
    = (2%nat0_fast_decimal :: 5%nat0_fast_decimal :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_range_iteration_specification
  : forall (A : Type) (E : Comparable A) (step : A -> A) (steps : A -> A -> Nat0.Fast)
      (r : Range step steps),
      List.collect (Iterable.seed r) = r \into \List[A]
  := @Range.Law.iteration.specification.

Example types_collection_all_delivers_range_inclusive_induction
  : forall (A : Type) (E : Comparable A) (step : A -> A) (steps : A -> A -> Nat0.Fast)
      (P : Range.Inclusive step steps -> Prop),
      (forall (inferior : A) (superior : A) (stride : Nat.Fast),
        P (Range.Inclusive.introduction step steps inferior superior stride)) ->
      (forall (r : Range.Inclusive step steps), P r)
  := Range.Inclusive.induction.

Example types_collection_all_computes_range_inclusive_fields
  : Range.Inclusive.inferior types_collection_all_range_inclusive = 2%nat0_fast_decimal
    /\ Range.Inclusive.superior types_collection_all_range_inclusive = 8%nat0_fast_decimal
    /\ Range.Inclusive.stride types_collection_all_range_inclusive = 3%nat_fast_decimal
  := (Identity.reflexivity _) \conj ((Identity.reflexivity _) \conj (Identity.reflexivity _)).

Example types_collection_all_computes_range_inclusive_into_list
  : types_collection_all_range_inclusive \into \List[Nat0.Fast]
    =(2%nat0_fast_decimal :: 5%nat0_fast_decimal :: 8%nat0_fast_decimal :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_range_inclusive_belongs_to
  : Range.Inclusive.belongs_to 8%nat0_fast_decimal types_collection_all_range_inclusive = true
    /\ Range.Inclusive.belongs_to 9%nat0_fast_decimal types_collection_all_range_inclusive
        = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_range_inclusive_conversion_list_membership
  : forall (A : Type) (E : Comparable A) (step : A -> A) (steps : A -> A -> Nat0.Fast)
      (x : A) (r : Range.Inclusive step steps),
      List.Proposition.BelongsTo x (r \into \List[A]) <-> Range.Inclusive.Proposition.BelongsTo x r
  := @Range.Inclusive.Law.conversion.list.membership.

Example types_collection_all_delivers_range_inclusive_membership_reflection
  : forall (A : Type) (E : Comparable A) (step : A -> A) (steps : A -> A -> Nat0.Fast)
      (x : A) (r : Range.Inclusive step steps),
      Assert (Range.Inclusive.belongs_to x r) <-> Range.Inclusive.Proposition.BelongsTo x r
  := @Range.Inclusive.Law.membership.reflection.

Example types_collection_all_delivers_range_inclusive_membership
  : forall (A : Type) (E : Comparable A) (step : A -> A) (steps : A -> A -> Nat0.Fast)
      (x : A) (r : Range.Inclusive step steps),
      Range.Inclusive.Proposition.BelongsTo x r = (Range.Inclusive.Proposition.BelongsTo x r)
  := fun (A : Type) (E : Comparable A) (step : A -> A) (steps : A -> A -> Nat0.Fast)
      (x : A) (r : Range.Inclusive step steps) .
      Identity.reflexivity (Range.Inclusive.Proposition.BelongsTo x r).

Example types_collection_all_computes_range_inclusive_iterable
  : List.collect (Iterable.seed types_collection_all_range_inclusive)
    = (2%nat0_fast_decimal :: 5%nat0_fast_decimal :: 8%nat0_fast_decimal :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_range_inclusive_iteration_specification
  : forall (A : Type) (E : Comparable A) (step : A -> A) (steps : A -> A -> Nat0.Fast)
      (r : Range.Inclusive step steps),
      List.collect (Iterable.seed r) = r \into \List[A]
  := @Range.Inclusive.Law.iteration.specification.

Example types_collection_all_computes_list_belongs_to
  : List.belongs_to 3%n0 (1%n0 :: 3%n0 :: 5%n0 :: [])%list = true
    /\ List.belongs_to 4%n0 (1%n0 :: 3%n0 :: 5%n0 :: [])%list = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_list_membership_reflection
  : forall (a : Nat0) (l : List Nat0), Assert (List.belongs_to a l) <-> List.Proposition.BelongsTo a l
  := List.Law.membership.reflection.

Example types_collection_all_computes_list_plus_belongs_to
  : List.Plus.belongs_to 3%n0 (List.Plus.Cons 1%n0 (List.Plus.Singleton 3%n0)) = true
    /\ List.Plus.belongs_to 2%n0 (List.Plus.Cons 1%n0 (List.Plus.Singleton 3%n0)) = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_list_plus_membership_reflection
  : forall (a : Nat0) (x : List.Plus Nat0),
      Assert (List.Plus.belongs_to a x) <-> List.Plus.Proposition.BelongsTo a x
  := List.Plus.Law.membership.reflection.

Example types_collection_all_computes_list_fixed_belongs_to
  : List.Fixed.belongs_to Nat0.Zero types_collection_all_delivers_list_fixed = true
    /\ List.Fixed.belongs_to 1%n0 types_collection_all_delivers_list_fixed = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_list_fixed_membership_reflection
  : forall (n : Nat0) (a : Nat0) (x : List.Fixed n Nat0),
      Assert (List.Fixed.belongs_to a x) <-> List.Fixed.Proposition.BelongsTo a x
  := fun (n : Nat0) (a : Nat0) (x : List.Fixed n Nat0) . List.Fixed.Law.membership.reflection a x.

Example types_collection_all_computes_tree_binary_belongs_to
  : Tree.Binary.belongs_to 8%n0
      (Tree.Binary.Node
        (Tree.Binary.Node Tree.Binary.Leaf 2%n0 Tree.Binary.Leaf)
        5%n0
        (Tree.Binary.Node Tree.Binary.Leaf 8%n0 Tree.Binary.Leaf))
    = true
    /\ Tree.Binary.belongs_to 3%n0
        (Tree.Binary.Node
          (Tree.Binary.Node Tree.Binary.Leaf 2%n0 Tree.Binary.Leaf)
          5%n0
          (Tree.Binary.Node Tree.Binary.Leaf 8%n0 Tree.Binary.Leaf))
        = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_tree_binary_membership_reflection
  : forall (a : Nat0) (t : Tree.Binary Nat0),
      Assert (Tree.Binary.belongs_to a t) <-> Tree.Binary.Proposition.BelongsTo a t
  := Tree.Binary.Law.membership.reflection.

Example types_collection_all_computes_tree_heap_belongs_to
  : Tree.Heap.belongs_to 2%n0
      (Tree.Heap.Min.push 2%n0
        (Tree.Heap.Min.push 1%n0
          (Tree.Heap.Min.push 3%n0 Tree.Heap.Leaf)))
    = true
    /\ Tree.Heap.belongs_to 4%n0
        (Tree.Heap.Min.push 2%n0
          (Tree.Heap.Min.push 1%n0
            (Tree.Heap.Min.push 3%n0 Tree.Heap.Leaf)))
        = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_tree_heap_membership_reflection
  : forall (a : Nat0) (h : Tree.Heap Nat0),
      Assert (Tree.Heap.belongs_to a h) <-> Tree.Heap.Proposition.BelongsTo a h
  := Tree.Heap.Law.membership.reflection.

Example types_collection_all_graph_directed
  : Graph.Directed Nat0
  := ((1%n0 \product 2%n0) :: (2%n0 \product 3%n0)
        :: (1%n0 \product 3%n0) :: [])%list \into Graph.Directed Nat0.

Example types_collection_all_computes_graph_directed_vertices
  : Graph.Directed.vertices types_collection_all_graph_directed = (1%n0 :: 2%n0 :: 3%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_graph_directed_edges
  : Graph.Directed.edges types_collection_all_graph_directed
    = ((1%n0 \product 2%n0) :: (1%n0 \product 3%n0)
        :: (2%n0 \product 3%n0) :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_graph_directed_count
  : Graph.Directed.count.vertices types_collection_all_graph_directed = 3%nat0_fast_decimal
    /\ Graph.Directed.count.edges types_collection_all_graph_directed = 3%nat0_fast_decimal
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_graph_directed_test_edge
  : Graph.Directed.test.edge 1%n0 2%n0 types_collection_all_graph_directed = true
    /\ Graph.Directed.test.edge 2%n0 1%n0 types_collection_all_graph_directed = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_graph_directed_remove_vertex
  : Graph.Directed.edges (Graph.Directed.remove.vertex 2%n0 types_collection_all_graph_directed)
    = ((1%n0 \product 3%n0) :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_graph_directed_remove_edge
  : Graph.Directed.edges (Graph.Directed.remove.edge 1%n0 3%n0 types_collection_all_graph_directed)
    = ((1%n0 \product 2%n0) :: (2%n0 \product 3%n0) :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_graph_directed_equality
  : (types_collection_all_graph_directed
      == (((1%n0 \product 3%n0) :: (2%n0 \product 3%n0)
             :: (1%n0 \product 2%n0) :: [])%list \into Graph.Directed Nat0)) = true
    /\ (types_collection_all_graph_directed == Graph.Directed.empty) = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_graph_directed_sized
  : Sized.test.empty (Graph.Directed.empty : Graph.Directed Nat0) = true
    /\ Sized.cardinality types_collection_all_graph_directed = 3%nat0_fast_decimal
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_graph_directed_cardinality
  : \cardinality
      (Graph.Directed.insert.edge 1%n0 2%n0
        (Graph.Directed.insert.edge 2%n0 3%n0 Graph.Directed.empty))
    = 3%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_collection_all_delivers_graph_directed_insert_edge
  : Graph.Directed Nat0
  := Graph.Directed.insert.edge 1%n0 2%n0 Graph.Directed.empty.

Fail Example types_collection_all_refuses_graph_directed_as_map
  : Map.Ordered Nat0 (Menge.Ordered Nat0)
  := Graph.Directed.insert.edge 1%n0 2%n0 Graph.Directed.empty.

Example types_collection_all_delivers_graph_directed_membership
  : forall (v : Nat0) (g : Graph.Directed Nat0),
      Graph.Directed.Proposition.BelongsTo v g = (Graph.Directed.Proposition.BelongsTo v g)
  := fun (v : Nat0) (g : Graph.Directed Nat0) .
      Identity.reflexivity (Graph.Directed.Proposition.BelongsTo v g).

Example types_collection_all_delivers_graph_directed_comparable
  : Comparable (Graph.Directed Nat0)
  := _.

Example types_collection_all_delivers_graph_directed_ordered
  : Ordered (@Graph.Directed.Proposition.Precedes Nat0 _ _ _)
  := _.

Example types_collection_all_delivers_graph_directed_adjacency_reflection
  : forall (u : Nat0) (v : Nat0) (g : Graph.Directed Nat0),
      Assert (Graph.Directed.test.edge u v g) <-> Graph.Directed.Proposition.Edge u v g
  := Graph.Directed.Law.adjacency.reflection.

Example types_collection_all_delivers_graph_directed_insertion_edge_adjacency
  : forall (u : Nat0) (v : Nat0) (x : Nat0) (y : Nat0) (g : Graph.Directed Nat0),
      Graph.Directed.test.edge x y (Graph.Directed.insert.edge u v g) = true
      <-> (x = u /\ y = v) \/ Graph.Directed.test.edge x y g = true
  := Graph.Directed.Law.insertion.edge.adjacency.

Example types_collection_all_delivers_graph_directed_removing_vertex_adjacency
  : forall (v : Nat0) (x : Nat0) (y : Nat0) (g : Graph.Directed Nat0),
      Graph.Directed.test.edge x y (Graph.Directed.remove.vertex v g) = true
      <-> Graph.Directed.test.edge x y g = true /\ ~ (x = v) /\ ~ (y = v)
  := Graph.Directed.Law.removing.vertex.adjacency.

Example types_collection_all_delivers_graph_directed_edges_adjacency
  : forall (u : Nat0) (v : Nat0) (g : Graph.Directed Nat0),
      Graph.Directed.test.edge u v g = true
      <-> List.Proposition.BelongsTo (u \product v) (Graph.Directed.edges g)
  := Graph.Directed.Law.edges.adjacency.

Example types_collection_all_delivers_graph_directed_conversion_list_validity
  : forall (l : List (Product Nat0 Nat0)),
      Graph.Directed.Proposition.Valid (l \into Graph.Directed Nat0)
  := Graph.Directed.Law.conversion.list.validity.

Example types_collection_all_computes_graph_directed_reachable
  : (Graph.Directed.Search.Depth.reachable.vertices 1%n0 types_collection_all_graph_directed)
      \into \List[Nat0]
    = (1%n0 :: 2%n0 :: 3%n0 :: [])%list
    /\ (Graph.Directed.Search.Depth.reachable.vertices 3%n0 types_collection_all_graph_directed)
        \into \List[Nat0]
        = (3%n0 :: [])%list
    /\ (Graph.Directed.Search.Depth.reachable.vertices 9%n0 types_collection_all_graph_directed)
        \into \List[Nat0]
        = (9%n0 :: [])%list
  := (Identity.reflexivity _) \conj ((Identity.reflexivity _) \conj (Identity.reflexivity _)).

Example types_collection_all_computes_graph_directed_test_reachable
  : Graph.Directed.Search.Depth.test.reachable 1%n0 3%n0 types_collection_all_graph_directed = true
    /\ Graph.Directed.Search.Depth.test.reachable 3%n0 1%n0 types_collection_all_graph_directed
      = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_graph_directed_reachability_reflection
  : forall (u : Nat0) (v : Nat0) (g : Graph.Directed Nat0),
      Assert (Graph.Directed.Search.Depth.test.reachable u v g) <-> Graph.Directed.Proposition.Reachable u v g
  := Graph.Directed.Search.Depth.Law.reachability.reflection.

Example types_collection_all_computes_graph_directed_sort_topological
  : Graph.Directed.Topological.sort types_collection_all_graph_directed
    = Some (1%n0 :: 2%n0 :: 3%n0 :: [])%list
    /\ Graph.Directed.Topological.sort
        (Graph.Directed.insert.edge 3%n0 1%n0 types_collection_all_graph_directed)
        = None
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_graph_directed_test_acyclic
  : Graph.Directed.Topological.test.acyclic types_collection_all_graph_directed = true
    /\ Graph.Directed.Topological.test.acyclic
        (Graph.Directed.insert.edge 3%n0 1%n0 types_collection_all_graph_directed)
        = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_graph_directed_sorting_topological_soundness
  : forall (g : Graph.Directed Nat0) (l : List Nat0),
      Graph.Directed.Topological.sort g = Some l -> Graph.Directed.Topological.Proposition.Ordering l g
  := Graph.Directed.Topological.Law.sorting.soundness.

Example types_collection_all_delivers_graph_directed_sorting_topological_failure
  : forall (g : Graph.Directed Nat0),
      Graph.Directed.Topological.sort g = None <-> ~ Graph.Directed.Proposition.Acyclic g
  := Graph.Directed.Topological.Law.sorting.failure.

Example types_collection_all_delivers_graph_directed_acyclicity_reflection
  : forall (g : Graph.Directed Nat0),
      Assert (Graph.Directed.Topological.test.acyclic g) <-> Graph.Directed.Proposition.Acyclic g
  := Graph.Directed.Topological.Law.acyclicity.reflection.

Example types_collection_all_computes_graph_directed_distances
  : (Graph.Directed.Search.Breadth.distances 1%n0 types_collection_all_graph_directed)
      \into \List[Nat0 \Product Nat0.Fast]
    =((1%n0 \product 0%nat0_fast_decimal)
        :: (2%n0 \product 1%nat0_fast_decimal)
        :: (3%n0 \product 1%nat0_fast_decimal) :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_graph_directed_path_shortest
  : Graph.Directed.Search.Breadth.path.shortest 1%n0 3%n0 types_collection_all_graph_directed
    = Some (1%n0 :: 3%n0 :: [])%list
    /\ Graph.Directed.Search.Breadth.path.shortest 3%n0 1%n0 types_collection_all_graph_directed
      = None
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_graph_directed_walking_inversion
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (x : K) (y : K)
      (l : List K) (g : Graph.Directed K),
      Graph.Directed.Walk (x :: y :: l)%list g
      -> Graph.Directed.Proposition.BelongsTo x g /\ Graph.Directed.Proposition.Edge x y g /\ Graph.Directed.Walk (y :: l)%list g
  := fun (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (x : K) (y : K)
      (l : List K) (g : Graph.Directed K) (h : Graph.Directed.Walk (x :: y :: l)%list g) .
      Graph.Directed.Law.walking.inversion h.

Example types_collection_all_delivers_graph_directed_walking_reverse_inversion
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (x : K) (y : K)
      (l : List K) (g : Graph.Directed K),
      Graph.Directed.Walk.Reverse (x :: y :: l)%list g
      -> Graph.Directed.Proposition.BelongsTo x g /\ Graph.Directed.Proposition.Edge y x g /\ Graph.Directed.Walk.Reverse (y :: l)%list g
  := fun (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (x : K) (y : K)
      (l : List K) (g : Graph.Directed K) (h : Graph.Directed.Walk.Reverse (x :: y :: l)%list g) .
      Graph.Directed.Law.walking.reverse.inversion h.

Example types_collection_all_computes_graph_directed_path_longest
  : Graph.Directed.Topological.path.longest types_collection_all_graph_directed
    = Some (1%n0 :: 2%n0 :: 3%n0 :: [])%list
    /\ Graph.Directed.Topological.path.longest
        (Graph.Directed.insert.edge 3%n0 1%n0 types_collection_all_graph_directed)
        = None
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_graph_directed_distances_soundness
  : forall (u : Nat0) (v : Nat0) (g : Graph.Directed Nat0) (d : Nat0.Fast),
      Map.Avl.find v (Graph.Directed.Search.Breadth.distances u g) = Some d ->
      forsome (l : List Nat0),
        Graph.Directed.Walk l g /\ List.head l = Some u /\ List.last l = Some v
        /\ List.length l = (\increment d)%nat0_fast
  := Graph.Directed.Search.Breadth.Law.distances.soundness.

Example types_collection_all_delivers_graph_directed_distances_minimality
  : forall (u : Nat0) (v : Nat0) (g : Graph.Directed Nat0) (d : Nat0.Fast)
      (l : List Nat0),
      Map.Avl.find v (Graph.Directed.Search.Breadth.distances u g) = Some d ->
      Graph.Directed.Walk l g -> List.head l = Some u -> List.last l = Some v ->
      (d < List.length l)%nat0_fast
  := Graph.Directed.Search.Breadth.Law.distances.minimality.

Example types_collection_all_delivers_graph_directed_distances_failure
  : forall (u : Nat0) (v : Nat0) (g : Graph.Directed Nat0),
      Map.Avl.find v (Graph.Directed.Search.Breadth.distances u g) = None
      <-> ~ (forsome (l : List Nat0),
              Graph.Directed.Walk l g /\ List.head l = Some u /\ List.last l = Some v)
  := Graph.Directed.Search.Breadth.Law.distances.failure.

Example types_collection_all_delivers_graph_directed_paths_shortest_soundness
  : forall (u : Nat0) (v : Nat0) (g : Graph.Directed Nat0) (l : List Nat0),
      Graph.Directed.Search.Breadth.path.shortest u v g = Some l ->
      Graph.Directed.Walk l g /\ List.head l = Some u /\ List.last l = Some v
  := Graph.Directed.Search.Breadth.Law.paths.shortest.soundness.

Example types_collection_all_delivers_graph_directed_paths_shortest_minimality
  : forall (u : Nat0) (v : Nat0) (g : Graph.Directed Nat0) (l : List Nat0)
      (l' : List Nat0),
      Graph.Directed.Search.Breadth.path.shortest u v g = Some l ->
      Graph.Directed.Walk l' g -> List.head l' = Some u -> List.last l' = Some v ->
      (List.length l <= List.length l')%nat0_fast
  := Graph.Directed.Search.Breadth.Law.paths.shortest.minimality.

Example types_collection_all_delivers_graph_directed_paths_shortest_failure
  : forall (u : Nat0) (v : Nat0) (g : Graph.Directed Nat0),
      Graph.Directed.Search.Breadth.path.shortest u v g = None
      <-> ~ (forsome (l : List Nat0),
              Graph.Directed.Walk l g /\ List.head l = Some u /\ List.last l = Some v)
  := Graph.Directed.Search.Breadth.Law.paths.shortest.failure.

Example types_collection_all_delivers_graph_directed_paths_longest_soundness
  : forall (g : Graph.Directed Nat0) (l : List Nat0),
      Graph.Directed.Topological.path.longest g = Some l -> Graph.Directed.Walk l g
  := Graph.Directed.Topological.Law.paths.longest.soundness.

Example types_collection_all_delivers_graph_directed_paths_longest_maximality
  : forall (g : Graph.Directed Nat0) (l : List Nat0) (l' : List Nat0),
      Graph.Directed.Topological.path.longest g = Some l -> Graph.Directed.Walk l' g ->
      (List.length l' <= List.length l)%nat0_fast
  := Graph.Directed.Topological.Law.paths.longest.maximality.

Example types_collection_all_delivers_graph_directed_paths_longest_failure
  : forall (g : Graph.Directed Nat0),
      Graph.Directed.Topological.path.longest g = None <-> ~ Graph.Directed.Proposition.Acyclic g
  := Graph.Directed.Topological.Law.paths.longest.failure.

Example types_collection_all_delivers_graph_directed_extensionality
  : forall (g1 : Graph.Directed Nat0) (g2 : Graph.Directed Nat0),
      (forall (v : Nat0), Graph.Directed.belongs_to v g1 = Graph.Directed.belongs_to v g2)
      -> (forall (u : Nat0) (v : Nat0),
        Graph.Directed.test.edge u v g1 = Graph.Directed.test.edge u v g2)
      -> g1 = g2
  := Graph.Directed.Law.extensionality.

(* Map.Ordered: each guard computes one side and compares it with a literal. *)

Example types_collection_all_delivers_map_ordered
  : Map.Ordered Nat0 Nat0
  := Map.Ordered.empty.

(* The keys come in any order and a second value at a key replaces the first. *)
Example types_collection_all_computes_map_ordered_into_list
  : (Map.Ordered.insert (2%n0 \product 20%n0)
      (Map.Ordered.insert (3%n0 \product 30%n0)
        (Map.Ordered.insert (1%n0 \product 10%n0)
          (Map.Ordered.insert (2%n0 \product 99%n0) Map.Ordered.empty))))
      \into \List[Nat0 \Product Nat0]
    =((1%n0 \product 10%n0) :: (2%n0 \product 20%n0) :: (3%n0 \product 30%n0) :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_map_ordered_find
  : Map.Ordered.find 2%n0
      (((3%n0 \product 30%n0) :: (2%n0 \product 20%n0) :: (1%n0 \product 10%n0) :: [])%list
        \into Map.Ordered Nat0 Nat0)
    = Some 20%n0
    /\ Map.Ordered.find 4%n0
        (((3%n0 \product 30%n0) :: (2%n0 \product 20%n0) :: (1%n0 \product 10%n0) :: [])%list
          \into Map.Ordered Nat0 Nat0)
        = None
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

(* Of two pairs with one key the later stands. *)
Example types_collection_all_computes_map_ordered_from_list
  : (((2%n0 \product 1%n0) :: (1%n0 \product 5%n0) :: (2%n0 \product 7%n0) :: [])%list
      \into Map.Ordered Nat0 Nat0) \into \List[Nat0 \Product Nat0]
    =((1%n0 \product 5%n0) :: (2%n0 \product 7%n0) :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_map_ordered_remove
  : Map.Ordered.keys.list
      (Map.Ordered.remove 2%n0
        (((1%n0 \product 10%n0) :: (2%n0 \product 20%n0) :: (3%n0 \product 30%n0) :: [])%list
          \into Map.Ordered Nat0 Nat0))
    = (1%n0 :: 3%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_map_ordered_union_intersection
  : (Map.Ordered.union Nat0.add
      (((1%n0 \product 1%n0) :: (2%n0 \product 2%n0) :: [])%list \into Map.Ordered Nat0 Nat0)
      (((2%n0 \product 5%n0) :: (3%n0 \product 3%n0) :: [])%list \into Map.Ordered Nat0 Nat0))
      \into \List[Nat0 \Product Nat0]
    = ((1%n0 \product 1%n0) :: (2%n0 \product 7%n0) :: (3%n0 \product 3%n0) :: [])%list
    /\ (Map.Ordered.intersection Nat0.add
          (((1%n0 \product 1%n0) :: (2%n0 \product 2%n0) :: [])%list \into Map.Ordered Nat0 Nat0)
          (((2%n0 \product 5%n0) :: (3%n0 \product 3%n0) :: [])%list \into Map.Ordered Nat0 Nat0))
        \into \List[Nat0 \Product Nat0]
        =((2%n0 \product 7%n0) :: [])%list
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_map_ordered_floor_ceiling
  : Map.Ordered.floor 4%n0
      (((1%n0 \product 10%n0) :: (3%n0 \product 30%n0) :: (5%n0 \product 50%n0) :: [])%list
        \into Map.Ordered Nat0 Nat0)
    = Some (3%n0 \product 30%n0)
    /\ Map.Ordered.ceiling 4%n0
        (((1%n0 \product 10%n0) :: (3%n0 \product 30%n0) :: (5%n0 \product 50%n0) :: [])%list
          \into Map.Ordered Nat0 Nat0)
        = Some (5%n0 \product 50%n0)
    /\ Map.Ordered.floor 0%n0
        (((1%n0 \product 10%n0) :: (3%n0 \product 30%n0) :: (5%n0 \product 50%n0) :: [])%list
          \into Map.Ordered Nat0 Nat0)
        = None
    /\ Map.Ordered.get.minimum
        (((3%n0 \product 30%n0) :: (5%n0 \product 50%n0) :: (1%n0 \product 10%n0) :: [])%list
          \into Map.Ordered Nat0 Nat0)
        = Some (1%n0 \product 10%n0)
    /\ Map.Ordered.get.maximum
        (((3%n0 \product 30%n0) :: (5%n0 \product 50%n0) :: (1%n0 \product 10%n0) :: [])%list
          \into Map.Ordered Nat0 Nat0)
        = Some (5%n0 \product 50%n0)
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _)
       \conj (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_map_ordered_map_filter_size
  : Map.Ordered.values
      (Map.Ordered.map Nat0.increment
        (((1%n0 \product 10%n0) :: (2%n0 \product 20%n0) :: [])%list \into Map.Ordered Nat0 Nat0))
    = (11%n0 :: 21%n0 :: [])%list
    /\ Map.Ordered.keys.list
        (Map.Ordered.filter (fun (k : Nat0) (v : Nat0) . (k \precedes 2%n0))
          (((1%n0 \product 10%n0) :: (2%n0 \product 20%n0) :: [])%list
            \into Map.Ordered Nat0 Nat0))
        = (1%n0 :: [])%list
    /\ \cardinality
        (((1%n0 \product 10%n0) :: (2%n0 \product 20%n0) :: (1%n0 \product 30%n0) :: [])%list
          \into Map.Ordered Nat0 Nat0)
        = 2%nat0_fast_decimal
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _).

(* [==] is [=]: one mapping gives one tree, whatever order its keys came in. *)
Example types_collection_all_computes_map_ordered_equality_and_order
  : ((((1%n0 \product 10%n0) :: (2%n0 \product 20%n0) :: [])%list \into Map.Ordered Nat0 Nat0)
      == (((2%n0 \product 20%n0) :: (1%n0 \product 10%n0) :: [])%list \into Map.Ordered Nat0 Nat0))
    = true
    /\ ((((1%n0 \product 10%n0) :: [])%list \into Map.Ordered Nat0 Nat0)
        \precedes (((1%n0 \product 20%n0) :: [])%list \into Map.Ordered Nat0 Nat0))
        = true
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_map_ordered_comparable
  : Comparable (Map.Ordered Nat0 Nat0)
  := _.

Example types_collection_all_delivers_map_ordered_setoid_decidable
  : Setoid.Decidable (@Identity (Map.Ordered Nat0 Nat0))
  := _.

Example types_collection_all_delivers_map_ordered_hash
  : Hash (Map.Ordered Nat0 Nat0)
  := _.

Example types_collection_all_delivers_map_ordered_sized
  : Sized (Map.Ordered Nat0 Nat0)
  := _.

Example types_collection_all_delivers_map_ordered_membership
  : Membership (Map.Ordered Nat0 Nat0) Nat0
  := _.

Example types_collection_all_delivers_map_ordered_iterable
  : Iterable (Map.Ordered Nat0 Nat0) (Nat0 \Product Nat0)
  := _.

Example types_collection_all_delivers_map_ordered_included_partial_order
  : Order.Partial (Map.Ordered.Proposition.IncludedIn : Map.Ordered Nat0 Nat0 -> Map.Ordered Nat0 Nat0 -> Prop)
  := _.

Example types_collection_all_delivers_map_ordered_ordered
  : Ordered (@Map.Ordered.Proposition.Precedes Nat0 _ _ _ Nat0 _ _ _)
  := _.

Example types_collection_all_delivers_map_ordered_extensionality
  : forall (m1 : Map.Ordered Nat0 Nat0) (m2 : Map.Ordered Nat0 Nat0),
      (forall (k : Nat0), Map.Ordered.find k m1 = Map.Ordered.find k m2) -> m1 = m2
  := Map.Ordered.Law.extensionality.

Example types_collection_all_delivers_map_ordered_union_retrieval
  : forall (k : Nat0) (m1 : Map.Ordered Nat0 Nat0) (m2 : Map.Ordered Nat0 Nat0),
      Map.Ordered.find k (Map.Ordered.union Nat0.add m1 m2)
      = Option.adjoin Nat0.add (Map.Ordered.find k m1) (Map.Ordered.find k m2)
  := Map.Ordered.Law.union.retrieval Nat0.add.

(* A map whose values have no order is no [Map.Ordered]. *)
Fail Example types_collection_all_refuses_map_ordered_function_values
  : Map.Ordered Nat0 (Nat0 -> Nat0)
  := Map.Ordered.empty.

Example types_collection_all_delivers_map_ordered_conversion_list_appending
  : forall (l : List (Nat0 \Product Nat0)) (p : Nat0 \Product Nat0),
      (List.append p l) \into Map.Ordered Nat0 Nat0
      = Map.Ordered.insert p (l \into Map.Ordered Nat0 Nat0)
  := Map.Ordered.Law.conversion.list.appending.

Example types_collection_all_delivers_map_ordered_insertion_size_growth
  : forall (k : Nat0) (v : Nat0) (m : Map.Ordered Nat0 Nat0),
      \neg (Map.Ordered.Proposition.BelongsTo k m)
      -> Map.Ordered.size (Map.Ordered.insert (k \product v) m)
         = (\increment (Map.Ordered.size m))%nat0_fast
  := Map.Ordered.Law.insertion.size.growth.

(* Of many pairs at one key the last stands, in a list long enough to merge runs. *)
Example types_collection_all_computes_map_ordered_from_list_runs
  : (((5%n0 \product 1%n0) :: (3%n0 \product 1%n0) :: (5%n0 \product 2%n0)
        :: (1%n0 \product 1%n0) :: (3%n0 \product 2%n0) :: (5%n0 \product 3%n0) :: [])%list
      \into Map.Ordered Nat0 Nat0) \into \List[Nat0 \Product Nat0]
    =((1%n0 \product 1%n0) :: (3%n0 \product 2%n0) :: (5%n0 \product 3%n0) :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_map_ordered_list_insertion_case_base
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (V : Type)
      (p : K \Product V),
      Map.Ordered.list.insert p []%list = (p :: [])%list
  := @Map.Ordered.Law.list.insertion.case.base.

Example types_collection_all_delivers_map_ordered_list_insertion_case_recurrence
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (V : Type)
      (p : K \Product V) (q : K \Product V) (l : List (K \Product V)),
      Map.Ordered.list.insert p (q :: l)%list
      = match Product.first p <=> Product.first q with
        | Comparison.Less    => (p :: q :: l)%list
        | Comparison.Equal   => (p :: l)%list
        | Comparison.Greater => (q :: Map.Ordered.list.insert p l)%list
        end
  := @Map.Ordered.Law.list.insertion.case.recurrence.

Example types_collection_all_delivers_map_ordered_list_removing_case_base
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (V : Type) (k : K),
      Map.Ordered.list.remove k (@List.Nil (K \Product V)) = []%list
  := @Map.Ordered.Law.list.removing.case.base.

Example types_collection_all_delivers_map_ordered_list_removing_case_recurrence
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (V : Type) (k : K)
      (q : K \Product V) (l : List (K \Product V)),
      Map.Ordered.list.remove k (q :: l)%list
      = match k <=> Product.first q with
        | Comparison.Less    => (q :: l)%list
        | Comparison.Equal   => l
        | Comparison.Greater => (q :: Map.Ordered.list.remove k l)%list
        end
  := @Map.Ordered.Law.list.removing.case.recurrence.

Example types_collection_all_delivers_map_ordered_list_merging_case_base_left
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (V : Type)
      (f : V -> V -> V) (m : List (K \Product V)),
      Map.Ordered.list.merge f []%list m = m
  := @Map.Ordered.Law.list.merging.case.base.left.

Example types_collection_all_delivers_map_ordered_list_merging_case_base_right
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (V : Type)
      (f : V -> V -> V) (l : List (K \Product V)),
      Map.Ordered.list.merge f l []%list = l
  := @Map.Ordered.Law.list.merging.case.base.right.

Example types_collection_all_delivers_map_ordered_list_merging_case_recurrence
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (V : Type)
      (f : V -> V -> V) (p : K \Product V) (q : K \Product V) (l : List (K \Product V))
      (m : List (K \Product V)),
      Map.Ordered.list.merge f (p :: l)%list (q :: m)%list
      = match Product.first p <=> Product.first q with
        | Comparison.Less    => (p :: Map.Ordered.list.merge f l (q :: m))%list
        | Comparison.Equal   =>
            ((Product.first p \product f (Product.second p) (Product.second q))
              :: Map.Ordered.list.merge f l m)%list
        | Comparison.Greater => (q :: Map.Ordered.list.merge f (p :: l) m)%list
        end
  := @Map.Ordered.Law.list.merging.case.recurrence.

Example types_collection_all_delivers_map_ordered_list_intersecting_case_base_left
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (V : Type)
      (f : V -> V -> V) (m : List (K \Product V)),
      Map.Ordered.list.intersect f []%list m = []%list
  := @Map.Ordered.Law.list.intersecting.case.base.left.

Example types_collection_all_delivers_map_ordered_list_intersecting_case_base_right
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (V : Type)
      (f : V -> V -> V) (l : List (K \Product V)),
      Map.Ordered.list.intersect f l []%list = []%list
  := @Map.Ordered.Law.list.intersecting.case.base.right.

Example types_collection_all_delivers_map_ordered_list_intersecting_case_recurrence
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (V : Type)
      (f : V -> V -> V) (p : K \Product V) (q : K \Product V) (l : List (K \Product V))
      (m : List (K \Product V)),
      Map.Ordered.list.intersect f (p :: l)%list (q :: m)%list
      = match Product.first p <=> Product.first q with
        | Comparison.Less    => Map.Ordered.list.intersect f l (q :: m)%list
        | Comparison.Equal   =>
            ((Product.first p \product f (Product.second p) (Product.second q))
              :: Map.Ordered.list.intersect f l m)%list
        | Comparison.Greater => Map.Ordered.list.intersect f (p :: l)%list m
        end
  := @Map.Ordered.Law.list.intersecting.case.recurrence.

Example types_collection_all_delivers_map_ordered_list_stacking_push_case_base
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (V : Type)
      (r : List (K \Product V)),
      Map.Ordered.list.push r []%list = (Some r :: [])%list
  := @Map.Ordered.Law.list.stacking.push.case.base.

Example types_collection_all_delivers_map_ordered_list_stacking_push_case_recurrence
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (V : Type)
      (r : List (K \Product V)) (o : Option (List (K \Product V)))
      (s : List (Option (List (K \Product V)))),
      Map.Ordered.list.push r (o :: s)%list
      = match o with
        | None   => (Some r :: s)%list
        | Some q =>
            (None :: Map.Ordered.list.push (Map.Ordered.list.merge (\right) q r) s)%list
        end
  := @Map.Ordered.Law.list.stacking.push.case.recurrence.

Example types_collection_all_delivers_map_ordered_list_stacking_flush_case_base
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (V : Type),
      Map.Ordered.list.flush (@List.Nil (Option (List (K \Product V)))) = []%list
  := @Map.Ordered.Law.list.stacking.flush.case.base.

Example types_collection_all_delivers_map_ordered_list_stacking_flush_case_recurrence
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (V : Type)
      (o : Option (List (K \Product V))) (s : List (Option (List (K \Product V)))),
      Map.Ordered.list.flush (o :: s)%list
      = match o with
        | None   => Map.Ordered.list.flush s
        | Some r => Map.Ordered.list.merge (\right) (Map.Ordered.list.flush s) r
        end
  := @Map.Ordered.Law.list.stacking.flush.case.recurrence.

Example types_collection_all_computes_map_avl_intersection_inclusion
  : (Map.Avl.intersection Nat0.add
      (Map.Avl.insert (2%n0 \product 2%n0) (Map.Avl.insert (1%n0 \product 1%n0) Map.Avl.empty))
      (Map.Avl.insert (3%n0 \product 3%n0) (Map.Avl.insert (2%n0 \product 5%n0) Map.Avl.empty)))
      \into \List[Nat0 \Product Nat0]
    =((2%n0 \product 7%n0) :: [])%list
    /\ Map.Avl.included_in
        (Map.Avl.insert (1%n0 \product 1%n0) Map.Avl.empty)
        (Map.Avl.insert (2%n0 \product 2%n0) (Map.Avl.insert (1%n0 \product 1%n0) Map.Avl.empty))
        = true
    /\ Map.Avl.included_in
        (Map.Avl.insert (1%n0 \product 9%n0) Map.Avl.empty)
        (Map.Avl.insert (2%n0 \product 2%n0) (Map.Avl.insert (1%n0 \product 1%n0) Map.Avl.empty))
        = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _).

(* [extend] adds a pair where its key is absent and leaves the value where it is present. *)
Example types_collection_all_computes_map_extend
  : Map.Avl.find 1%n0
    (Map.Avl.extend (1%n0 \product 9%n0) (Map.Avl.insert (1%n0 \product 1%n0) Map.Avl.empty))
    = Some 1%n0
    /\ Map.Avl.find 2%n0
      (Map.Avl.extend (2%n0 \product 9%n0) (Map.Avl.insert (1%n0 \product 1%n0) Map.Avl.empty))
        = Some 9%n0
    /\ (Map.Ordered.extend (1%n0 \product 9%n0)
          (Map.Ordered.extend (2%n0 \product 2%n0)
            (Map.Ordered.insert (1%n0 \product 1%n0) Map.Ordered.empty)))
        \into \List[Nat0 \Product Nat0]
        =((1%n0 \product 1%n0) :: (2%n0 \product 2%n0) :: [])%list
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_map_avl_included_pre_order
  : Order.Pre (Map.Avl.Proposition.IncludedIn : Map.Avl Nat0 Nat0 -> Map.Avl Nat0 Nat0 -> Prop)
  := _.

Example types_collection_all_delivers_map_avl_union_associativity
  : forall (m1 : Map.Avl Nat0 Nat0) (m2 : Map.Avl Nat0 Nat0) (m3 : Map.Avl Nat0 Nat0),
      Map.Avl.Proposition.Equivalent
        (Map.Avl.union Nat0.add (Map.Avl.union Nat0.add m1 m2) m3)
        (Map.Avl.union Nat0.add m1 (Map.Avl.union Nat0.add m2 m3))
  := Map.Avl.Law.union.associativity Nat0.add.

(* Map: each guard computes one side and compares it with a literal. *)

Example types_collection_all_delivers_map
  : Map Nat0 Nat0
  := Map.empty.

(* A second value at a key replaces the first; the newest pair stands at the front. *)
Example types_collection_all_computes_map_insert_find
  : (Map.insert (2%n0 \product 20%n0)
      (Map.insert (3%n0 \product 30%n0)
        (Map.insert (2%n0 \product 99%n0) Map.empty))) \into \List[Nat0 \Product Nat0]
    =((2%n0 \product 20%n0) :: (3%n0 \product 30%n0) :: [])%list
    /\ Map.find 3%n0
        (Map.insert (2%n0 \product 20%n0) (Map.insert (3%n0 \product 30%n0) Map.empty))
        = Some 30%n0
    /\ Map.find 4%n0
        (Map.insert (2%n0 \product 20%n0) (Map.insert (3%n0 \product 30%n0) Map.empty))
        = None
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _).

(* Of two pairs with one key the later stands. *)
Example types_collection_all_computes_map_from_list
  : Map.find 2%n0
      (((2%n0 \product 1%n0) :: (1%n0 \product 5%n0) :: (2%n0 \product 7%n0) :: [])%list
        \into Map Nat0 Nat0)
    = Some 7%n0
    /\ Map.size
        (((2%n0 \product 1%n0) :: (1%n0 \product 5%n0) :: (2%n0 \product 7%n0) :: [])%list
          \into Map Nat0 Nat0)
        =2%nat0_fast_decimal
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_map_remove_extend
  : Map.keys.list
      (Map.remove 2%n0
        (((1%n0 \product 10%n0) :: (2%n0 \product 20%n0) :: (3%n0 \product 30%n0) :: [])%list
          \into Map Nat0 Nat0))
    = (3%n0 :: 1%n0 :: [])%list
    /\ Map.find 1%n0 (Map.extend (1%n0 \product 9%n0) (Map.insert (1%n0 \product 1%n0) Map.empty))
        = Some 1%n0
    /\ Map.find 2%n0 (Map.extend (2%n0 \product 9%n0) (Map.insert (1%n0 \product 1%n0) Map.empty))
        = Some 9%n0
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_map_union_intersection
  : (Map.union Nat0.add
      ((((1%n0 \product 1%n0) :: (2%n0 \product 2%n0) :: [])%list \into Map Nat0 Nat0))
      ((((2%n0 \product 5%n0) :: (3%n0 \product 3%n0) :: [])%list \into Map Nat0 Nat0))
     == (((3%n0 \product 3%n0) :: (2%n0 \product 7%n0) :: (1%n0 \product 1%n0) :: [])%list
          \into Map Nat0 Nat0))
    = true
    /\ (Map.intersection Nat0.add
        ((((1%n0 \product 1%n0) :: (2%n0 \product 2%n0) :: [])%list \into Map Nat0 Nat0))
        ((((2%n0 \product 5%n0) :: (3%n0 \product 3%n0) :: [])%list \into Map Nat0 Nat0))
       == (((2%n0 \product 7%n0) :: [])%list \into Map Nat0 Nat0))
        = true
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_map_map_filter
  : Map.values
      (Map.map Nat0.increment
        ((((1%n0 \product 10%n0) :: (2%n0 \product 20%n0) :: [])%list \into Map Nat0 Nat0)))
    = (21%n0 :: 11%n0 :: [])%list
    /\ Map.keys.list
        (Map.filter (fun (k : Nat0) (v : Nat0) . (k \precedes 2%n0))
          ((((1%n0 \product 10%n0) :: (2%n0 \product 20%n0) :: [])%list \into Map Nat0 Nat0)))
        = (1%n0 :: [])%list
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

(* [==] compares the mapping, not the order of the list: one more key or one other value is
 * a different mapping.
 *)
Example types_collection_all_computes_map_equality
  : ((((1%n0 \product 10%n0) :: (2%n0 \product 20%n0) :: [])%list \into Map Nat0 Nat0)
      == (((2%n0 \product 20%n0) :: (1%n0 \product 10%n0) :: [])%list \into Map Nat0 Nat0))
    = true
    /\ ((((1%n0 \product 10%n0) :: (2%n0 \product 20%n0) :: [])%list \into Map Nat0 Nat0)
        == (((1%n0 \product 10%n0) :: (2%n0 \product 20%n0) :: (3%n0 \product 30%n0) :: [])%list
            \into Map Nat0 Nat0))
        = false
    /\ ((((1%n0 \product 10%n0) :: (2%n0 \product 20%n0) :: [])%list \into Map Nat0 Nat0)
        == (((1%n0 \product 10%n0) :: (2%n0 \product 21%n0) :: [])%list \into Map Nat0 Nat0))
        = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_map_setoid_decidable
  : Setoid.Decidable (@Map.Proposition.Equivalent Nat0 _ _ Nat0)
  := _.

Example types_collection_all_delivers_map_sized
  : Sized (Map Nat0 Nat0)
  := _.

Example types_collection_all_delivers_map_membership
  : Membership (Map Nat0 Nat0) Nat0
  := _.

Example types_collection_all_delivers_map_iterable
  : Iterable (Map Nat0 Nat0) (Nat0 \Product Nat0)
  := _.

Example types_collection_all_delivers_map_included_pre_order
  : Order.Pre (Map.Proposition.IncludedIn : Map Nat0 Nat0 -> Map Nat0 Nat0 -> Prop)
  := _.

(* One mapping can sit in two lists, so [==] decides [Equivalent] and not [=]. *)
Fail Example types_collection_all_refuses_map_comparable
  : Comparable (Map Nat0 Nat0)
  := _.

Example types_collection_all_delivers_map_insertion_membership
  : forall (K : Type) (R : K -> K -> Prop) (D : Setoid.Decidable R) (V : Type)
      (j : K) (k : K) (v : V) (m : Map K V),
      Map.Proposition.BelongsTo j (Map.insert (k \product v) m) <-> R j k \/ Map.Proposition.BelongsTo j m
  := @Map.Law.insertion.membership.

Example types_collection_all_delivers_map_filtering_retrieval
  : forall (K : Type) (R : K -> K -> Prop) (D : Setoid.Decidable R) (V : Type)
      (p : K -> V -> Bool) (k : K) (v : V) (m : Map K V),
      (forall (k1 : K) (k2 : K) (w : V), R k1 k2 -> p k1 w = p k2 w)
      -> (Map.find k (Map.filter p m) = Some v <-> Map.find k m = Some v /\ p k v = true)
  := @Map.Law.filtering.retrieval.

Example types_collection_all_delivers_map_union_retrieval
  : forall (k : Nat0) (m1 : Map Nat0 Nat0) (m2 : Map Nat0 Nat0),
      Map.find k (Map.union Nat0.add m1 m2)
      = Option.adjoin Nat0.add (Map.find k m1) (Map.find k m2)
  := Map.Law.union.retrieval Nat0.add.

Example types_collection_all_delivers_map_intersection_commutativity
  : forall (m1 : Map Nat0 Nat0) (m2 : Map Nat0 Nat0),
      Map.Proposition.Equivalent (Map.intersection Nat0.add m1 m2) (Map.intersection Nat0.add m2 m1)
  := Map.Law.intersection.commutativity Nat0.add.

(* [keys.menge] is the keys of a map as a set. *)
Example types_collection_all_computes_map_keys_menge
  : (Map.Ordered.keys.menge
      (((3%n0 \product 30%n0) :: (1%n0 \product 10%n0) :: [])%list
        \into Map.Ordered Nat0 Nat0)) \into \List[Nat0]
    = (1%n0 :: 3%n0 :: [])%list
    /\ (Map.Avl.keys.menge
          (Map.Avl.insert (2%n0 \product true)
            (Map.Avl.insert (1%n0 \product false) Map.Avl.empty))) \into \List[Nat0]
        =(1%n0 :: 2%n0 :: [])%list
    /\ (Map.keys.menge
          ((((2%n0 \product 20%n0) :: (1%n0 \product 10%n0) :: [])%list \into Map Nat0 Nat0))
        == ({ 1%n0, 2%n0 }%menge : Menge Nat0))
        = true
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_map_keys_menge_union
  : forall (m1 : Map Nat0 Nat0) (m2 : Map Nat0 Nat0),
      Menge.Proposition.Equivalent (Map.keys.menge (Map.union Nat0.add m1 m2))
        (Menge.union (Map.keys.menge m1) (Map.keys.menge m2))
  := Map.Law.keys.menge.union Nat0.add.

(* A map written in place; of two pairs at one key the later stands. *)
Example types_collection_all_computes_map_notations
  : Map.find 1%n0
      ({ 1%n0 \mapsto 10%n0, 2%n0 \mapsto 20%n0, 1%n0 \mapsto 30%n0 }%map : Map Nat0 Nat0)
    = Some 30%n0
    /\ ({ 2%n0 \mapsto true, 1%n0 \mapsto false }%map_avl : Map.Avl Nat0 Bool)
        \into \List[Nat0 \Product Bool]
        =((1%n0 \product false) :: (2%n0 \product true) :: [])%list
    /\ (({ 2%n0 \mapsto 20%n0, 1%n0 \mapsto 10%n0 }%map_ordered : Map.Ordered Nat0 Nat0)
        == Map.Ordered.insert (1%n0 \product 10%n0)
             (Map.Ordered.insert (2%n0 \product 20%n0) Map.Ordered.empty))
        = true
    /\ Map.size ({}%map : Map Nat0 Nat0) = 0%nat0_fast_decimal
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _)
       \conj (Identity.reflexivity _).

Example types_collection_all_delivers_list_heterogeneous_empty_hash
  : Hash (List.Heterogeneous []%list)
  := _.

Example types_collection_all_delivers_list_heterogeneous_hash
  : Hash (List.Heterogeneous (Bool :: Nat0 :: [])%list)
  := _.

Example types_collection_all_computes_list_heterogeneous_hash_absorb
  : Hash.digest Hasher.Polynomial
      ((true, 3%n0)%list_heterogeneous : List.Heterogeneous (Bool :: Nat0 :: [])%list)
    = Hash.digest Hasher.Polynomial (true \product 3%n0)
  := Identity.reflexivity _.

Example types_collection_all_delivers_list_heterogeneous_empty_ordered
  : Ordered (fun (_ : List.Heterogeneous []%list) (_ : List.Heterogeneous []%list) . Falsum)
  := _.

Example types_collection_all_delivers_list_heterogeneous_ordered
  : Ordered
      (List.Heterogeneous.Proposition.Precedes Nat0.Proposition.LessThan
        (fun (_ : List.Heterogeneous []%list) (_ : List.Heterogeneous []%list) . Falsum))
  := _.

Example types_collection_all_computes_list_heterogeneous_precedes
  : let x : List.Heterogeneous (Nat0 :: Nat0 :: [])%list := (1%n0, 5%n0)%list_heterogeneous in
    let y : List.Heterogeneous (Nat0 :: Nat0 :: [])%list := (1%n0, 3%n0)%list_heterogeneous in
    let z : List.Heterogeneous (Nat0 :: Nat0 :: [])%list := (2%n0, 0%n0)%list_heterogeneous in
    List.Heterogeneous.precedes x z = true /\ List.Heterogeneous.precedes y x = true
    /\ List.Heterogeneous.precedes x y = false /\ List.Heterogeneous.precedes x x = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _)
       \conj (Identity.reflexivity _).

Example types_collection_all_computes_list_heterogeneous_compare
  : let x : List.Heterogeneous (Nat0 :: Nat0 :: [])%list := (1%n0, 5%n0)%list_heterogeneous in
    let y : List.Heterogeneous (Nat0 :: Nat0 :: [])%list := (2%n0, 0%n0)%list_heterogeneous in
    (x <=> y) = Comparison.Less /\ (y <=> x) = Comparison.Greater /\ (x <=> x) = Comparison.Equal
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_list_plus_bind
  : List.Plus.bind (1%n0 :: [2%n0])%list_plus
      (fun (n : Nat0) . (n :: [Nat0.mul 10%n0 n])%list_plus)
    = (1%n0 :: 10%n0 :: 2%n0 :: [20%n0])%list_plus
  := Identity.reflexivity _.

Example types_collection_all_computes_list_plus_ap
  : List.Plus.ap ((\not) :: [(\identity)])%list_plus (true :: [false])%list_plus
    = (false :: true :: true :: [false])%list_plus
  := Identity.reflexivity _.

Example types_collection_all_delivers_list_plus_applicative
  : Applicative List.Plus
  := _.

Example types_collection_all_computes_list_plus_applicative
  : ((\not) :: [(\identity)])%list_plus \ap (\pure true)
    = (false :: [true])%list_plus
  := Identity.reflexivity _.

Example types_collection_all_delivers_list_plus_monad
  : Monad List.Plus
  := _.

Example types_collection_all_computes_list_plus_monad
  : (1%n0 :: [2%n0])%list_plus \bind ((\pure) \compose (\increment))
    = (2%n0 :: [3%n0])%list_plus
  := Identity.reflexivity _.

Example types_collection_all_computes_list_plus_precedes
  : List.Plus.precedes (1%n0 :: [2%n0])%list_plus (1%n0 :: 2%n0 :: [0%n0])%list_plus = true
    /\ List.Plus.precedes (1%n0 :: [3%n0])%list_plus (1%n0 :: 2%n0 :: [0%n0])%list_plus = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_list_plus_order_strict_reflection
  : forall (x : List+ Nat0) (y : List+ Nat0),
      List.Plus.precedes x y = true <-> List.Plus.Proposition.Precedes Nat0.Proposition.LessThan x y
  := List.Plus.Law.order.strict.reflection.

Example types_collection_all_delivers_list_plus_ordered
  : Ordered (List.Plus.Proposition.Precedes Nat0.Proposition.LessThan)
  := _.

Example types_collection_all_computes_list_plus_ordered
  : ((1%n0 :: [2%n0])%list_plus \precedes (1%n0 :: 2%n0 :: [0%n0])%list_plus) = true
    /\ ((2%n0 :: [0%n0])%list_plus \precedes (1%n0 :: [5%n0])%list_plus) = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_list_plus_conversion_injectivity
  : forall (A : Type) (x : List+ A) (y : List+ A),
      x \into \List[A] = y \into \List[A] -> x = y
  := @List.Plus.Law.conversion.injectivity.

Example types_collection_all_computes_list_fixed_repeat
  : (List.Fixed.repeat (Nat0.Positive (Nat.Successor Nat.One)) 7%n0) \into \List[Nat0]
    = (7%n0 :: 7%n0 :: [])%list
    /\ (List.Fixed.repeat Nat0.Zero 7%n0) \into \List[Nat0] = []%list
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_list_fixed_repeating_conversion
  : forall (n : Nat0) (A : Type) (a : A),
      (List.Fixed.repeat n a) \into \List[A]
      = List.repeat (n \into \Nat0.Fast) a
  := @List.Fixed.Law.repeating.conversion.

Example types_collection_all_computes_list_fixed_ap
  : (List.Fixed.ap
      (List.Fixed.Cons (n := Nat0.Positive (Nat.Successor Nat.One)) \verum (\identity)
        (List.Fixed.Cons \verum (fun (_ : Nat0) . 5%n0) (List.Fixed.Nil \verum)))
      (List.Fixed.Cons \verum 1%n0 (List.Fixed.Cons \verum 2%n0 (List.Fixed.Nil \verum))))
      \into \List[Nat0]
    =(1%n0 :: 5%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_list_fixed_applicative
  : forall (n : Nat0), Applicative (List.Fixed n)
  := fun (n : Nat0) . _.

Example types_collection_all_computes_list_fixed_applicative
  : (Applicative.ap
      (Applicative.pure (F := List.Fixed (Nat0.Positive (Nat.Successor Nat.One)))
        (fun (a : Nat0) . (a + 1)%n0))
      types_collection_all_delivers_list_fixed) \into \List[Nat0]
    =(1%n0 :: 1%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_list_fixed_application_homomorphism
  : forall (n : Nat0) (A : Type) (B : Type) (f : A -> B) (a : A),
      List.Fixed.ap (List.Fixed.repeat n f) (List.Fixed.repeat n a)
      = List.Fixed.repeat n (f a)
  := @List.Fixed.Law.application.homomorphism.

Example types_collection_all_delivers_list_fixed_precedes
  : forall (n : Nat0) (A : Type) (R : A -> A -> Prop) (x : List.Fixed n A) (y : List.Fixed n A),
      List.Fixed.Proposition.Precedes R x y = List.Proposition.Precedes R (x \into \List[A])
        (y \into \List[A])
  := fun (n : Nat0) (A : Type) (R : A -> A -> Prop) (x : List.Fixed n A) (y : List.Fixed n A) .
       Identity.reflexivity _.

Example types_collection_all_computes_list_fixed_precedes
  : List.Fixed.precedes
      (List.Fixed.Cons (n := Nat0.Positive (Nat.Successor Nat.One)) \verum 1%n0
        (List.Fixed.Cons \verum 2%n0 (List.Fixed.Nil \verum)))
      (List.Fixed.Cons \verum 1%n0 (List.Fixed.Cons \verum 3%n0 (List.Fixed.Nil \verum)))
    = true
  := Identity.reflexivity _.

Example types_collection_all_delivers_list_fixed_ordered
  : forall (n : Nat0) (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R),
      Ordered (@List.Fixed.Proposition.Precedes n A R)
  := fun (n : Nat0) (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) . _.

Example types_collection_all_computes_list_fixed_order
  : let x : List.Fixed (Nat0.Positive (Nat.Successor Nat.One)) Nat0 :=
      List.Fixed.Cons \verum 1%n0 (List.Fixed.Cons \verum 2%n0 (List.Fixed.Nil \verum)) in
    let y : List.Fixed (Nat0.Positive (Nat.Successor Nat.One)) Nat0 :=
      List.Fixed.Cons \verum 1%n0 (List.Fixed.Cons \verum 3%n0 (List.Fixed.Nil \verum)) in
    (x \precedes y) = true /\ (y \precedes x) = false /\ (x \precedes x) = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_list_fixed_order_strict_trichotomy
  : forall (n : Nat0) (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R)
      (x : List.Fixed n A) (y : List.Fixed n A),
      List.Fixed.Proposition.Precedes R x y \/ x = y \/ List.Fixed.Proposition.Precedes R y x
  := @List.Fixed.Law.order.strict.trichotomy.

Example types_collection_all_delivers_list_fixed_mapping_case_base
  : forall (n : Nat0) (A : Type) (B : Type) (f : A -> B) (e : Nat0.Proposition.Zero n),
      List.Fixed.map f (List.Fixed.Nil (A := A) e) = List.Fixed.Nil e
  := @List.Fixed.Law.mapping.case.base.

Example types_collection_all_delivers_list_fixed_mapping_case_recurrence
  : forall (n : Nat0) (A : Type) (B : Type) (f : A -> B) (c : Nat0.Proposition.Positive n) (a : A)
      (x : List.Fixed (Nat0.decrement.saturating n) A),
      List.Fixed.map f (List.Fixed.Cons c a x) = List.Fixed.Cons c (f a) (List.Fixed.map f x)
  := @List.Fixed.Law.mapping.case.recurrence.

Example types_collection_all_delivers_list_fixed_conversion_list_into_case_base
  : forall (n : Nat0) (A : Type) (e : Nat0.Proposition.Zero n),
      (List.Fixed.Nil (A := A) e) \into \List[A] = []%list
  := @List.Fixed.Law.conversion.into.list.case.base.

Example types_collection_all_delivers_list_fixed_conversion_list_into_case_recurrence
  : forall (n : Nat0) (A : Type) (c : Nat0.Proposition.Positive n) (a : A)
      (x : List.Fixed (Nat0.decrement.saturating n) A),
      (List.Fixed.Cons c a x) \into \List[A] = (a :: (x \into \List[A]))%list
  := @List.Fixed.Law.conversion.into.list.case.recurrence.

Example types_collection_all_delivers_list_fixed_conversion_list_from_case_recurrence
  : forall (A : Type) (j : Nat) (a : A) (l : List A),
      (a :: l)%list \into Option \List.Fixed[j \into \Nat0, A]
      = Option.map (List.Fixed.Cons (n := j \into \Nat0) Verum.introduction a)
          (l \into Option \List.Fixed[Nat0.decrement.saturating (j \into \Nat0), A])
  := @List.Fixed.Law.conversion.from.list.case.recurrence.

Example types_collection_all_delivers_list_fixed_repeating_nat_case_base
  : forall (A : Type) (a : A),
      List.Fixed.repeat.nat Nat.One a = List.Fixed.Cons Verum.introduction a (List.Fixed.Nil Verum.introduction)
  := @List.Fixed.Law.repeating.nat.case.base.

Example types_collection_all_delivers_list_fixed_repeating_nat_case_recurrence
  : forall (A : Type) (k : Nat) (a : A),
      List.Fixed.repeat.nat (Nat.Successor k) a
      = List.Fixed.Cons Verum.introduction a (List.Fixed.repeat.nat k a)
  := @List.Fixed.Law.repeating.nat.case.recurrence.

Example types_collection_all_delivers_list_fixed_application_case_base
  : forall (n : Nat0) (A : Type) (B : Type) (fs : List.Fixed n (A -> B)) (e : Nat0.Proposition.Zero n),
      List.Fixed.ap fs (List.Fixed.Nil e) = List.Fixed.Nil e
  := @List.Fixed.Law.application.case.base.

Example types_collection_all_delivers_list_fixed_application_case_recurrence
  : forall (n : Nat0) (A : Type) (B : Type) (c' : Nat0.Proposition.Positive n) (f : A -> B)
      (fs : List.Fixed (Nat0.decrement.saturating n) (A -> B)) (c : Nat0.Proposition.Positive n) (a : A)
      (x : List.Fixed (Nat0.decrement.saturating n) A),
      List.Fixed.ap (List.Fixed.Cons c' f fs) (List.Fixed.Cons c a x)
      = List.Fixed.Cons c (f a) (List.Fixed.ap fs x)
  := @List.Fixed.Law.application.case.recurrence.

Example types_collection_all_computes_list_fixed_map_and_ap
  : (List.Fixed.map (fun (k : Nat0) . (k + 1)%n0) ((1%n0, 2%n0, 3%n0)%list_fixed : List.Fixed 3 Nat0))
      \into \List[Nat0]
    = (2%n0 :: 3%n0 :: 4%n0 :: [])%list
    /\ (List.Fixed.ap (List.Fixed.repeat 2 (fun (k : Nat0) . (k * 2)%n0))
          ((5%n0, 6%n0)%list_fixed : List.Fixed 2 Nat0)) \into \List[Nat0]
       =(10%n0 :: 12%n0 :: [])%list
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_menge_avl_empty
  : (Menge.Avl.empty : Menge.Avl Nat0) \into \List[Nat0] = []%list
  := Identity.reflexivity _.

Example types_collection_all_computes_menge_avl_insert
  : (Menge.Avl.insert 2%n0 (Menge.Avl.insert 1%n0 (Menge.Avl.insert 2%n0 Menge.Avl.empty)))
      \into \List[Nat0]
    =(1%n0 :: 2%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_menge_avl_remove
  : (Menge.Avl.remove 2%n0 ((3%n0 :: 2%n0 :: 1%n0 :: [])%list \into Menge.Avl Nat0))
      \into \List[Nat0]
    =(1%n0 :: 3%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_menge_avl_filter
  : (Menge.Avl.filter Nat0.test.even
      ((1%n0 :: 2%n0 :: 3%n0 :: 4%n0 :: [])%list \into Menge.Avl Nat0)) \into \List[Nat0]
    =(2%n0 :: 4%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_menge_avl_into_list
  : (Menge.Avl.insert 1%n0 (Menge.Avl.insert 3%n0 (Menge.Avl.insert 2%n0 Menge.Avl.empty)))
      \into \List[Nat0]
    =(1%n0 :: 2%n0 :: 3%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_menge_avl_from_list
  : ((3%n0 :: 1%n0 :: 3%n0 :: 2%n0 :: [])%list \into Menge.Avl Nat0) \into \List[Nat0]
    =(1%n0 :: 2%n0 :: 3%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_menge_avl_size
  : Menge.Avl.size (((3%n0 :: 1%n0 :: 3%n0 :: 2%n0 :: [])%list \into Menge.Avl Nat0))
    = 3%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_collection_all_computes_menge_avl_fold
  : Menge.Avl.fold (\swap List.Cons) []%list
      (((3%n0 :: 1%n0 :: 2%n0 :: [])%list \into Menge.Avl Nat0))
    = (3%n0 :: 2%n0 :: 1%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_menge_avl_belongs_to
  : Menge.Avl.belongs_to 2%n0 (((1%n0 :: 2%n0 :: [])%list \into Menge.Avl Nat0)) = true
    /\ Menge.Avl.belongs_to 3%n0 (((1%n0 :: 2%n0 :: [])%list \into Menge.Avl Nat0))
        = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_menge_avl_included_in
  : Menge.Avl.included_in
      (((2%n0 :: [])%list \into Menge.Avl Nat0))
      (((1%n0 :: 2%n0 :: [])%list \into Menge.Avl Nat0))
    = true
    /\ Menge.Avl.included_in
        (((1%n0 :: 2%n0 :: [])%list \into Menge.Avl Nat0))
        (((2%n0 :: [])%list \into Menge.Avl Nat0))
        = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_menge_avl_contains
  : Menge.Avl.Proposition.BelongsTo 2%n0 ((1%n0 :: 2%n0 :: [])%list \into Menge.Avl Nat0)
  := Identity.reflexivity _.

Example types_collection_all_delivers_menge_avl_included
  : Menge.Avl.Proposition.IncludedIn ((2%n0 :: [])%list \into Menge.Avl Nat0) ((1%n0 :: 2%n0 :: [])%list \into Menge.Avl Nat0).
Proof.
  per reflexionem Menge.Avl.Law.inclusion.reflection.
Qed.

Example types_collection_all_computes_menge_avl_union
  : (Menge.Avl.union
      ((1%n0 :: 2%n0 :: [])%list \into Menge.Avl Nat0)
      ((2%n0 :: 3%n0 :: [])%list \into Menge.Avl Nat0)) \into \List[Nat0]
    =(1%n0 :: 2%n0 :: 3%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_menge_avl_intersection
  : (Menge.Avl.intersection
      ((1%n0 :: 2%n0 :: [])%list \into Menge.Avl Nat0)
      ((2%n0 :: 3%n0 :: [])%list \into Menge.Avl Nat0)) \into \List[Nat0]
    =(2%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_menge_avl_difference
  : (Menge.Avl.difference
      ((1%n0 :: 2%n0 :: [])%list \into Menge.Avl Nat0)
      ((2%n0 :: 3%n0 :: [])%list \into Menge.Avl Nat0)) \into \List[Nat0]
    =(1%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_menge_avl_get_minimum
  : Menge.Avl.get.minimum (((3%n0 :: 1%n0 :: 5%n0 :: [])%list \into Menge.Avl Nat0))
    = Some 1%n0
    /\ Menge.Avl.get.minimum (Menge.Avl.empty : Menge.Avl Nat0) = None
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_menge_avl_get_maximum
  : Menge.Avl.get.maximum (((3%n0 :: 1%n0 :: 5%n0 :: [])%list \into Menge.Avl Nat0))
    = Some 5%n0
    /\ Menge.Avl.get.maximum (Menge.Avl.empty : Menge.Avl Nat0) = None
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_menge_avl_floor
  : Menge.Avl.floor 4%n0 (((3%n0 :: 1%n0 :: 5%n0 :: [])%list \into Menge.Avl Nat0))
    = Some 3%n0
    /\ Menge.Avl.floor 0%n0 (((3%n0 :: 1%n0 :: 5%n0 :: [])%list \into Menge.Avl Nat0))
        = None
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_menge_avl_ceiling
  : Menge.Avl.ceiling 4%n0 (((3%n0 :: 1%n0 :: 5%n0 :: [])%list \into Menge.Avl Nat0))
    = Some 5%n0
    /\ Menge.Avl.ceiling 6%n0 (((3%n0 :: 1%n0 :: 5%n0 :: [])%list \into Menge.Avl Nat0))
        = None
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_menge_avl_equivalent
  : Menge.Avl.Proposition.Equivalent
      (((1%n0 :: 2%n0 :: 3%n0 :: [])%list \into Menge.Avl Nat0))
      (((3%n0 :: 2%n0 :: 1%n0 :: [])%list \into Menge.Avl Nat0)).
Proof.
  per reflexionem Menge.Avl.Law.equality.reflection.
Qed.

Example types_collection_all_computes_menge_avl_equal_to
  : Menge.Avl.equal_to
      (((1%n0 :: 2%n0 :: 3%n0 :: [])%list \into Menge.Avl Nat0))
      (((3%n0 :: 2%n0 :: 1%n0 :: [])%list \into Menge.Avl Nat0))
    = true
    /\ Menge.Avl.equal_to
        (((1%n0 :: 2%n0 :: [])%list \into Menge.Avl Nat0))
        (((1%n0 :: 3%n0 :: [])%list \into Menge.Avl Nat0))
        = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_menge_avl_hash_absorb
  : let s : Menge.Avl Nat0 := ((3%n0 :: 1%n0 :: 2%n0 :: [])%list \into Menge.Avl Nat0) in
    Menge.Avl.hash.absorb s (Hasher.initial (S := Hasher.Polynomial))
    = Hash.absorb (s \into \List[Nat0]) (Hasher.initial (S := Hasher.Polynomial))
  := Identity.reflexivity _.

Example types_collection_all_computes_menge_avl_sized
  : Sized.cardinality (((3%n0 :: 1%n0 :: 3%n0 :: [])%list \into Menge.Avl Nat0))
    = 2%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_collection_all_computes_menge_avl_iterable
  : List.collect
      (Iterable.seed (((2%n0 :: 1%n0 :: 2%n0 :: [])%list \into Menge.Avl Nat0)))
    = (1%n0 :: 2%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_delivers_menge_avl_membership
  : Menge.Avl.Proposition.BelongsTo 2%n0 ((1%n0 :: 2%n0 :: [])%list \into Menge.Avl Nat0).
Proof.
  per reflexionem Menge.Avl.Law.membership.reflection.
Qed.

Example types_collection_all_delivers_menge_avl_equivalent_setoid
  : Setoid (@Menge.Avl.Proposition.Equivalent Nat0 _ _ _)
  := _.

Example types_collection_all_computes_menge_avl_equivalent_setoid_decidable
  : (((1%n0 :: 2%n0 :: [])%list \into Menge.Avl Nat0)
      == ((2%n0 :: 1%n0 :: [])%list \into Menge.Avl Nat0))
    = true
  := Identity.reflexivity _.

Example types_collection_all_computes_menge_avl_hash
  : Hash.digest Hasher.Polynomial
      (((1%n0 :: 2%n0 :: 3%n0 :: [])%list \into Menge.Avl Nat0))
    = Hash.digest Hasher.Polynomial
        (((3%n0 :: 2%n0 :: 1%n0 :: [])%list \into Menge.Avl Nat0))
  := Identity.reflexivity _.

Example types_collection_all_computes_list_emptiable
  : (\empty : List Nat0) = List.Nil
  := Identity.reflexivity _.

Example types_collection_all_computes_list_fixed_emptiable
  : (\empty : List.Fixed 0 Nat0) = List.Fixed.Nil (n := Nat0.Zero) \verum
  := Identity.reflexivity _.

Example types_collection_all_computes_list_heterogeneous_emptiable
  : (\empty : \List.Heterogeneous[]) = List.Heterogeneous.Nil (types := List.Nil) \verum
  := Identity.reflexivity _.

Example types_collection_all_computes_menge_emptiable
  : (\empty : Menge Nat0) = Menge.empty
  := Identity.reflexivity _.

Example types_collection_all_computes_menge_avl_emptiable
  : (\empty : Menge.Avl Nat0) = Menge.Avl.empty
  := Identity.reflexivity _.

Example types_collection_all_computes_menge_ordered_emptiable
  : (\empty : Menge.Ordered Nat0) = Menge.Ordered.empty
  := Identity.reflexivity _.

Example types_collection_all_computes_map_emptiable
  : (\empty : Map Nat0 Bool) = Map.empty
  := Identity.reflexivity _.

Example types_collection_all_computes_map_avl_emptiable
  : (\empty : Map.Avl Nat0 Bool) = Map.Avl.empty
  := Identity.reflexivity _.

Example types_collection_all_computes_map_ordered_emptiable
  : (\empty : Map.Ordered Nat0 Nat0) = Map.Ordered.empty
  := Identity.reflexivity _.

Example types_collection_all_computes_multiset_emptiable
  : (\empty : Multiset Nat0) = Multiset.empty
  := Identity.reflexivity _.

Example types_collection_all_computes_multiset_avl_emptiable
  : (\empty : Multiset.Avl Nat0) = Multiset.Avl.empty
  := Identity.reflexivity _.

Example types_collection_all_computes_multiset_ordered_emptiable
  : (\empty : Multiset.Ordered Nat0) = Multiset.Ordered.empty
  := Identity.reflexivity _.

Example types_collection_all_computes_graph_directed_emptiable
  : (\empty : Graph.Directed Nat0) = Graph.Directed.empty
  := Identity.reflexivity _.

Fail Definition types_collection_all_refuses_emptiable_unknown_type := \empty.

Fail Definition types_collection_all_refuses_emptiable_list_fixed_two
  : List.Fixed 2 Nat0
  := \empty.

Example types_collection_all_computes_menge_avl_empty_notation
  : (Menge.Avl.empty : Menge.Avl Nat0) = ({})%menge_avl
  := Identity.reflexivity _.

Example types_collection_all_computes_menge_avl_literal
  : { 3%n0, 1%n0, 3%n0 }%menge_avl \into \List[Nat0] = (1%n0 :: 3%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_menge_avl_operation_notations
  : ({ 1%n0, 2%n0 } ++ { 2%n0, 3%n0 })%menge_avl \into \List[Nat0]
    = (1%n0 :: 2%n0 :: 3%n0 :: [])%list
    /\ ({ 1%n0, 2%n0 } ** { 2%n0, 3%n0 })%menge_avl \into \List[Nat0]
        = (2%n0 :: [])%list
    /\ ({ 1%n0, 2%n0 } -- { 2%n0, 3%n0 })%menge_avl \into \List[Nat0]
        = (1%n0 :: [])%list
  := (Identity.reflexivity _) \conj
      ((Identity.reflexivity _) \conj (Identity.reflexivity _)).

Example types_collection_all_computes_menge_avl_operation_words
  : Menge.Avl.union { 1%n0, 2%n0 }%menge_avl { 2%n0, 3%n0 }%menge_avl
    = ({ 1%n0, 2%n0 } \union { 2%n0, 3%n0 })%menge_avl
    /\ Menge.Avl.intersection { 1%n0, 2%n0 }%menge_avl { 2%n0, 3%n0 }%menge_avl
        = ({ 1%n0, 2%n0 } \intersection { 2%n0, 3%n0 })%menge_avl
    /\ Menge.Avl.difference { 1%n0, 2%n0 }%menge_avl { 2%n0, 3%n0 }%menge_avl
        = ({ 1%n0, 2%n0 } \difference { 2%n0, 3%n0 })%menge_avl
  := (Identity.reflexivity _) \conj
      ((Identity.reflexivity _) \conj (Identity.reflexivity _)).

Example types_collection_all_computes_multiset_literal
  : (Multiset.empty : Multiset Nat0) = ({})%multiset
    /\ Multiset.count 1%n0 { 1%n0, 1%n0, 2%n0 }%multiset = 2%nat0_fast_decimal
    /\ Multiset.count 2%n0 { 1%n0, 1%n0, 2%n0 }%multiset = 1%nat0_fast_decimal
  := (Identity.reflexivity _) \conj
      ((Identity.reflexivity _) \conj (Identity.reflexivity _)).

Example types_collection_all_computes_multiset_avl_literal
  : (Multiset.Avl.empty : Multiset.Avl Nat0) = ({})%multiset_avl
    /\ Multiset.Avl.count 1%n0 { 1%n0, 1%n0, 2%n0 }%multiset_avl = 2%nat0_fast_decimal
    /\ Multiset.Avl.count 2%n0 { 1%n0, 1%n0, 2%n0 }%multiset_avl = 1%nat0_fast_decimal
  := (Identity.reflexivity _) \conj
      ((Identity.reflexivity _) \conj (Identity.reflexivity _)).

Example types_collection_all_computes_multiset_ordered_literal
  : (Multiset.Ordered.empty : Multiset.Ordered Nat0) = ({})%multiset_ordered
    /\ Multiset.Ordered.count 1%n0 { 1%n0, 1%n0, 2%n0 }%multiset_ordered = 2%nat0_fast_decimal
    /\ Multiset.Ordered.count 2%n0 { 1%n0, 1%n0, 2%n0 }%multiset_ordered = 1%nat0_fast_decimal
  := (Identity.reflexivity _) \conj
      ((Identity.reflexivity _) \conj (Identity.reflexivity _)).

Example types_collection_all_reads_menge_avl_braces_by_type
  : Menge.Avl Nat0
  := {}.

Example types_collection_all_reads_map_braces_by_type
  : Map Nat0 Bool
  := {}.

Example types_collection_all_reads_map_avl_braces_by_type
  : Map.Avl Nat0 Bool
  := {}.

Example types_collection_all_reads_map_ordered_braces_by_type
  : Map.Ordered Nat0 Nat0
  := {}.

Example types_collection_all_reads_multiset_braces_by_type
  : Multiset Nat0
  := { 1%n0, 1%n0 }.

Example types_collection_all_reads_multiset_avl_braces_by_type
  : Multiset.Avl Nat0
  := {}.

Example types_collection_all_reads_multiset_ordered_braces_by_type
  : Multiset.Ordered Nat0
  := {}.

Example types_collection_all_delivers_inclusion_specification
  : (forall (s : Menge Nat0) (t : Menge Nat0),
      Menge.Proposition.IncludedIn s t <-> (forall (a : Nat0), Menge.Proposition.BelongsTo a s -> Menge.Proposition.BelongsTo a t))
    /\ (forall (s : Menge.Avl Nat0) (t : Menge.Avl Nat0),
         Menge.Avl.Proposition.IncludedIn s t <-> (forall (a : Nat0), Menge.Avl.Proposition.BelongsTo a s -> Menge.Avl.Proposition.BelongsTo a t))
    /\ (forall (s : Menge.Ordered Nat0) (t : Menge.Ordered Nat0),
         Menge.Ordered.Proposition.IncludedIn s t <-> (forall (a : Nat0), Menge.Ordered.Proposition.BelongsTo a s -> Menge.Ordered.Proposition.BelongsTo a t))
    /\ (forall (m1 : Map Nat0 Bool) (m2 : Map Nat0 Bool),
         Map.Proposition.IncludedIn m1 m2
         <-> (forall (k : Nat0) (v : Bool), Map.find k m1 = Some v -> Map.find k m2 = Some v))
    /\ (forall (m1 : Map.Avl Nat0 Bool) (m2 : Map.Avl Nat0 Bool),
         Map.Avl.Proposition.IncludedIn m1 m2
         <-> (forall (k : Nat0) (v : Bool),
               Map.Avl.find k m1 = Some v -> Map.Avl.find k m2 = Some v))
    /\ (forall (m1 : Map.Ordered Nat0 Nat0) (m2 : Map.Ordered Nat0 Nat0),
         Map.Ordered.Proposition.IncludedIn m1 m2
         <-> (forall (k : Nat0) (v : Nat0),
               Map.Ordered.find k m1 = Some v -> Map.Ordered.find k m2 = Some v))
    /\ (forall (x : Multiset Nat0) (y : Multiset Nat0),
         Multiset.Proposition.IncludedIn x y
         <-> (forall (a : Nat0), (Multiset.count a x <= Multiset.count a y)%nat0_fast))
    /\ (forall (x : Multiset.Avl Nat0) (y : Multiset.Avl Nat0),
         Multiset.Avl.Proposition.IncludedIn x y
         <-> (forall (a : Nat0), (Multiset.Avl.count a x <= Multiset.Avl.count a y)%nat0_fast))
    /\ (forall (x : Multiset.Ordered Nat0) (y : Multiset.Ordered Nat0),
         Multiset.Ordered.Proposition.IncludedIn x y
         <-> (forall (a : Nat0),
               (Multiset.Ordered.count a x <= Multiset.Ordered.count a y)%nat0_fast))
  := Menge.Law.inclusion.specification \conj Menge.Avl.Law.inclusion.specification
       \conj Menge.Ordered.Law.inclusion.specification \conj Map.Law.inclusion.specification
       \conj Map.Avl.Law.inclusion.specification \conj Map.Ordered.Law.inclusion.specification
       \conj Multiset.Law.inclusion.specification \conj Multiset.Avl.Law.inclusion.specification
       \conj Multiset.Ordered.Law.inclusion.specification.

Example types_collection_all_computes_inclusion_reversed
  : Menge.Proposition.IncludedIn ({ 2%n0 }%menge) ({ 1%n0, 2%n0 }%menge : Menge Nat0).
Proof.
  per reflexionem Menge.Law.inclusion.reflection.
Qed.

Example types_collection_all_delivers_list_membership_cases
  : (forall (A : Type) (a : A), (List.Proposition.BelongsTo a ([]%list : \List[A])) = Falsum)
    /\ (forall (A : Type) (a : A) (b : A) (l : \List[A]),
         (List.Proposition.BelongsTo a (b :: l)%list) = (a = b \/ List.Proposition.BelongsTo a l))
  := @List.Law.membership.case.base \conj @List.Law.membership.case.recurrence.

Example types_collection_all_delivers_list_plus_membership_cases
  : (forall (A : Type) (a : A) (b : A), (List.Plus.Proposition.BelongsTo a (List.Plus.Singleton b)) = (a = b))
    /\ (forall (A : Type) (a : A) (b : A) (x : \List.Plus[A]),
         (List.Plus.Proposition.BelongsTo a (b :: x)%list_plus) = (a = b \/ List.Plus.Proposition.BelongsTo a x))
  := @List.Plus.Law.membership.case.base \conj @List.Plus.Law.membership.case.recurrence.

Example types_collection_all_delivers_list_plus_conversion_list_base
  : forall (A : Type) (a : A), (List.Plus.Singleton a) \into \List[A] = (a :: [])%list
  := @List.Plus.Law.conversion.into.list.case.base.

Example types_collection_all_delivers_tree_binary_membership_cases
  : (forall (A : Type) (a : A), (Tree.Binary.Proposition.BelongsTo a (Tree.Binary.Leaf : Tree.Binary A)) = Falsum)
    /\ (forall (A : Type) (a : A) (l : Tree.Binary A) (b : A) (r : Tree.Binary A),
         (Tree.Binary.Proposition.BelongsTo a (Tree.Binary.Node l b r)) = (Tree.Binary.Proposition.BelongsTo a l \/ a = b \/ Tree.Binary.Proposition.BelongsTo a r))
  := @Tree.Binary.Law.membership.case.base \conj @Tree.Binary.Law.membership.case.recurrence.

Example types_collection_all_delivers_tree_avl_conversion_membership
  : (forall (A : Type) (a : A) (l : Tree.Avl A) (b : A) (r : Tree.Avl A) (h : Nat0.Fast),
      (Tree.Binary.Proposition.BelongsTo a ((Tree.Avl.Node l b r h) \into Tree.Binary A))
      = (Tree.Binary.Proposition.BelongsTo a (l \into Tree.Binary A) \/ a = b \/ Tree.Binary.Proposition.BelongsTo a (r \into Tree.Binary A)))
    /\ (forall (A : Type) (a : A) (l : Tree.Avl A) (b : A) (r : Tree.Avl A),
         (Tree.Binary.Proposition.BelongsTo a ((Tree.Avl.node l b r) \into Tree.Binary A))
         = (Tree.Binary.Proposition.BelongsTo a (l \into Tree.Binary A) \/ a = b \/ Tree.Binary.Proposition.BelongsTo a (r \into Tree.Binary A)))
  := @Tree.Avl.Law.conversion.membership.case.recurrence
       \conj @Tree.Avl.Law.conversion.membership.construction.

Example types_collection_all_delivers_membership_specification_by_conversion
  : (forall (n : Nat0) (A : Type) (a : A) (x : List.Fixed n A), List.Fixed.Proposition.BelongsTo a x <-> List.Proposition.BelongsTo a (x \into \List[A]))
    /\ (forall (A : Type) (a : A) (h : Tree.Heap A), Tree.Heap.Proposition.BelongsTo a h <-> List.Proposition.BelongsTo a (h \into \List[A]))
    /\ (forall (A : Type) (a : A) (t : Tree.Avl A), Tree.Avl.Proposition.BelongsTo a t <-> Tree.Binary.Proposition.BelongsTo a (t \into Tree.Binary A))
    /\ (forall (a : Nat0) (t : Tree.Canonical Nat0), Tree.Canonical.Proposition.BelongsTo a t <-> List.Proposition.BelongsTo a (t \into \List[Nat0]))
  := @List.Fixed.Law.membership.specification \conj @Tree.Heap.Law.membership.specification
       \conj @Tree.Avl.Law.membership.specification \conj Tree.Canonical.Law.membership.specification.

Example types_collection_all_delivers_map_membership_specification
  : (forall (k : Nat0) (m : Map Nat0 Bool), Map.Proposition.BelongsTo k m <-> (forsome (v : Bool), Map.find k m = Some v))
    /\ (forall (k : Nat0) (m : Map.Avl Nat0 Bool),
         Map.Avl.Proposition.BelongsTo k m <-> (forsome (v : Bool), Map.Avl.find k m = Some v))
    /\ (forall (k : Nat0) (m : Map.Ordered Nat0 Nat0),
         Map.Ordered.Proposition.BelongsTo k m <-> (forsome (v : Nat0), Map.Ordered.find k m = Some v))
  := Map.Law.membership.specification \conj Map.Avl.Law.membership.specification
       \conj Map.Ordered.Law.membership.specification.

Example types_collection_all_delivers_map_membership_absence
  : (forall (k : Nat0) (m : Map Nat0 Bool), \neg (Map.Proposition.BelongsTo k m) <-> Map.find k m = None)
    /\ (forall (k : Nat0) (m : Map.Avl Nat0 Bool), \neg (Map.Avl.Proposition.BelongsTo k m) <-> Map.Avl.find k m = None)
    /\ (forall (k : Nat0) (m : Map.Ordered Nat0 Nat0), \neg (Map.Ordered.Proposition.BelongsTo k m) <-> Map.Ordered.find k m = None)
  := Map.Law.membership.absence \conj Map.Avl.Law.membership.absence
       \conj Map.Ordered.Law.membership.absence.

Example types_collection_all_delivers_map_membership_reflection
  : (forall (k : Nat0) (m : Map Nat0 Bool), Map.belongs_to k m = true <-> Map.Proposition.BelongsTo k m)
    /\ (forall (k : Nat0) (m : Map.Avl Nat0 Bool), Map.Avl.belongs_to k m = true <-> Map.Avl.Proposition.BelongsTo k m)
    /\ (forall (k : Nat0) (m : Map.Ordered Nat0 Nat0),
         Map.Ordered.belongs_to k m = true <-> Map.Ordered.Proposition.BelongsTo k m)
  := Map.Law.membership.reflection \conj Map.Avl.Law.membership.reflection
       \conj Map.Ordered.Law.membership.reflection.

Example types_collection_all_delivers_multiset_membership_specification
  : (forall (a : Nat0) (x : Multiset Nat0), Multiset.Proposition.BelongsTo a x <-> ~ (Multiset.count a x = Nat0.Fast.Zero))
    /\ (forall (a : Nat0) (x : Multiset.Avl Nat0),
         Multiset.Avl.Proposition.BelongsTo a x <-> ~ (Multiset.Avl.count a x = Nat0.Fast.Zero))
    /\ (forall (a : Nat0) (x : Multiset.Ordered Nat0),
         Multiset.Ordered.Proposition.BelongsTo a x <-> ~ (Multiset.Ordered.count a x = Nat0.Fast.Zero))
  := Multiset.Law.membership.specification \conj Multiset.Avl.Law.membership.specification
       \conj Multiset.Ordered.Law.membership.specification.

Example types_collection_all_delivers_menge_membership_specification
  : forall (a : Nat0) (s : Menge Nat0),
      Menge.Proposition.BelongsTo a s <-> List.test.any (fun (b : Nat0) . a == b) (s \into \List[Nat0]) = true
  := Menge.Law.membership.specification.

Example types_collection_all_delivers_interval_membership_specification
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (x : A)
      (i : Interval A),
      Interval.Proposition.BelongsTo x i
      <-> (Interval.Endpoint.Proposition.Inferior R (Interval.inferior i) x
            /\ Interval.Endpoint.Proposition.Superior R (Interval.superior i) x)
  := @Interval.Law.membership.specification.

Example types_collection_all_delivers_range_membership_specification
  : forall (A : Type) (E : Comparable A) (step : A -> A) (steps : A -> A -> Nat0.Fast)
      (x : A) (r : Range step steps),
      Range.Proposition.BelongsTo x r
      <-> (forsome (j : Nat0.Fast),
            (Mul.mul j (Range.stride r \into Nat0.Fast)
              < steps (Range.inferior r) (Range.superior r))%nat0_fast
            /\ x = Range.advance step (Mul.mul j (Range.stride r \into Nat0.Fast)) (Range.inferior r))
  := @Range.Law.membership.specification.

Example types_collection_all_delivers_range_inclusive_membership_specification
  : forall (A : Type) (E : Comparable A) (step : A -> A) (steps : A -> A -> Nat0.Fast)
      (x : A) (r : Range.Inclusive step steps),
      Range.Inclusive.Proposition.BelongsTo x r
      <-> (forsome (j : Nat0.Fast),
            (Mul.mul j (Range.Inclusive.stride r \into Nat0.Fast)
              <= steps (Range.Inclusive.inferior r) (Range.Inclusive.superior r))%nat0_fast
            /\ x = Range.advance step (Mul.mul j (Range.Inclusive.stride r \into Nat0.Fast))
                    (Range.Inclusive.inferior r))
  := @Range.Inclusive.Law.membership.specification.

Example types_collection_all_delivers_list_sections
  : (forall (l : List Nat0) (k : List Nat0), (++)%list l k = (l ++ k)%list)
    /\ (forall (x : List.Plus Nat0) (y : List.Plus Nat0), (++)%list_plus x y = (x ++ y)%list_plus)
    /\ (forall (k : Nat0) (v : Nat0), (\mapsto)%map k v = (k \mapsto v)%map)
  := (fun (l : List Nat0) (k : List Nat0) . Identity.reflexivity _)
       \conj (fun (x : List.Plus Nat0) (y : List.Plus Nat0) . Identity.reflexivity _)
       \conj (fun (k : Nat0) (v : Nat0) . Identity.reflexivity _).

Example types_collection_all_delivers_list_sorting_merge_step_under_folding_absorption
  : forall (A : Type) (ordering : A -> A -> Bool) (l : List A) (d : A) (m' : List A)
      (s : List (List A)),
      List.fold.right (List.sorted.merge.under ordering) []%list
        (List.sort.merge.step.under ordering l ((d :: m') :: s)%list)
      = List.fold.right (List.sorted.merge.under ordering) []%list
          (List.sort.merge.step.under ordering (List.sorted.merge.under ordering l (d :: m')%list) s)
  := @List.Law.sorting.merge.step.under.folding.absorption.

Example types_collection_all_delivers_list_sorting_merge_step_under_folding_recurrence
  : forall (A : Type) (ordering : A -> A -> Bool) (m : List A) (s : List (List A)),
      List.fold.right (List.sorted.merge.under ordering) []%list (m :: s)%list
      = List.sorted.merge.under ordering m
          (List.fold.right (List.sorted.merge.under ordering) []%list s)
  := @List.Law.sorting.merge.step.under.folding.recurrence.

Example types_collection_all_delivers_list_sorted_deduplication_head
  : forall (A : Type) (E : Comparable A) (b : A) (t : List A),
      forsome (u : List A), List.sorted.deduplicate (b :: t)%list = (b :: u)%list
  := @List.Law.sorted.deduplication.head.

Example types_collection_all_computes_list_plus_fold_right
  : List.Plus.fold.right (fun (a : Nat0) (r : List Nat0) . (a :: r)%list) []%list
      (3%n0 :: 1%n0 :: [2%n0])%list_plus
    = (3%n0 :: 1%n0 :: 2%n0 :: [])%list
  := Identity.reflexivity _.

Example types_collection_all_computes_list_plus_fold_left_map
  : List.Plus.fold.left.map Nat0.add 0%n0 (Nat0.mul 10%n0) (3%n0 :: 1%n0 :: [2%n0])%list_plus
    = 60%n0
  := Identity.reflexivity _.

Example types_collection_all_computes_list_plus_tail
  : List.Plus.tail (5%n0 :: 6%n0 :: [7%n0])%list_plus = (6%n0 :: 7%n0 :: [])%list
    /\ List.Plus.tail [5%n0]%list_plus = []%list
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_list_plus_initial
  : List.Plus.initial (5%n0 :: 6%n0 :: [7%n0])%list_plus = (5%n0 :: 6%n0 :: [])%list
    /\ List.Plus.initial [5%n0]%list_plus = []%list
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_list_plus_prepend_append
  : List.Plus.prepend 4%n0 (5%n0 :: [6%n0])%list_plus = (4%n0 :: 5%n0 :: [6%n0])%list_plus
    /\ List.Plus.append 7%n0 (5%n0 :: [6%n0])%list_plus = (5%n0 :: 6%n0 :: [7%n0])%list_plus
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_list_plus_repeat
  : List.Plus.repeat 3%nat_fast_decimal 7%n0 = (7%n0 :: 7%n0 :: [7%n0])%list_plus
    /\ List.Plus.repeat 1%nat_fast_decimal 7%n0 = [7%n0]%list_plus
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_list_plus_zip
  : List.Plus.zip (5%n0 :: 6%n0 :: [7%n0])%list_plus (true :: [false])%list_plus
    = ((5%n0 \product true) :: [6%n0 \product false])%list_plus
    /\ List.Plus.zip.f Nat0.add (5%n0 :: 6%n0 :: [7%n0])%list_plus (3%n0 :: 1%n0 :: [2%n0])%list_plus
       = (8%n0 :: 7%n0 :: [9%n0])%list_plus
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_list_plus_unzip
  : List.Plus.unzip ((5%n0 \product true) :: [6%n0 \product false])%list_plus
    = ((5%n0 :: [6%n0])%list_plus \product (true :: [false])%list_plus)
  := Identity.reflexivity _.

Example types_collection_all_computes_list_plus_filter_partition
  : List.Plus.filter (Nat0.less_than 5%n0) (5%n0 :: 6%n0 :: [7%n0])%list_plus
    = (6%n0 :: 7%n0 :: [])%list
    /\ List.Plus.filter (Nat0.less_than 9%n0) (5%n0 :: 6%n0 :: [7%n0])%list_plus = []%list
    /\ List.Plus.partition (Nat0.less_than 5%n0) (5%n0 :: 6%n0 :: [7%n0])%list_plus
       = ((6%n0 :: 7%n0 :: [])%list \product (5%n0 :: [])%list)
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_list_plus_get_set_remove
  : List.Plus.get 1%nat0_fast_decimal (5%n0 :: 6%n0 :: [7%n0])%list_plus = Some 6%n0
    /\ List.Plus.get 3%nat0_fast_decimal (5%n0 :: 6%n0 :: [7%n0])%list_plus = None
    /\ List.Plus.set 1%nat0_fast_decimal 9%n0 (5%n0 :: 6%n0 :: [7%n0])%list_plus
       = (5%n0 :: 9%n0 :: [7%n0])%list_plus
    /\ List.Plus.set 0%nat0_fast_decimal 9%n0 (5%n0 :: 6%n0 :: [7%n0])%list_plus
       = (9%n0 :: 6%n0 :: [7%n0])%list_plus
    /\ List.Plus.set 3%nat0_fast_decimal 9%n0 (5%n0 :: 6%n0 :: [7%n0])%list_plus
       = (5%n0 :: 6%n0 :: [7%n0])%list_plus
    /\ List.Plus.remove 1%nat0_fast_decimal (5%n0 :: 6%n0 :: [7%n0])%list_plus
       = (5%n0 :: 7%n0 :: [])%list
    /\ List.Plus.remove 0%nat0_fast_decimal [5%n0]%list_plus = []%list
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _)
     \conj (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _)
     \conj (Identity.reflexivity _).

Example types_collection_all_computes_list_plus_take_drop_split
  : List.Plus.take 2%nat0_fast_decimal (5%n0 :: 6%n0 :: [7%n0])%list_plus = (5%n0 :: 6%n0 :: [])%list
    /\ List.Plus.take 0%nat0_fast_decimal (5%n0 :: 6%n0 :: [7%n0])%list_plus = []%list
    /\ List.Plus.take.while (fun (n : Nat0) . Nat0.less_than n 7%n0) (5%n0 :: 6%n0 :: [7%n0])%list_plus
       = (5%n0 :: 6%n0 :: [])%list
    /\ List.Plus.drop 2%nat0_fast_decimal (5%n0 :: 6%n0 :: [7%n0])%list_plus = (7%n0 :: [])%list
    /\ List.Plus.drop.while (fun (n : Nat0) . Nat0.less_than n 7%n0) (5%n0 :: 6%n0 :: [7%n0])%list_plus
       = (7%n0 :: [])%list
    /\ List.Plus.split 1%nat0_fast_decimal (5%n0 :: 6%n0 :: [7%n0])%list_plus
       = ((5%n0 :: [])%list \product (6%n0 :: 7%n0 :: [])%list)
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _)
     \conj (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_list_plus_count_sum_product
  : List.Plus.count (fun (n : Nat0) . Nat0.less_than n 7%n0) (5%n0 :: 6%n0 :: [7%n0])%list_plus
    = 2%nat0_fast_decimal
    /\ List.Plus.sum (1%nat0_fast_decimal :: 2%nat0_fast_decimal :: [3%nat0_fast_decimal])%list_plus
       = 6%nat0_fast_decimal
    /\ List.Plus.product (2%nat0_fast_decimal :: 3%nat0_fast_decimal :: [4%nat0_fast_decimal])%list_plus
       = 24%nat0_fast_decimal
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_list_plus_sorted_insert
  : List.Plus.sorted.insert 6%n0 (5%n0 :: 6%n0 :: [7%n0])%list_plus
    = (5%n0 :: 6%n0 :: 6%n0 :: [7%n0])%list_plus
    /\ List.Plus.sorted.insert 4%n0 (5%n0 :: [6%n0])%list_plus = (4%n0 :: 5%n0 :: [6%n0])%list_plus
    /\ List.Plus.sorted.insert 9%n0 [5%n0]%list_plus = (5%n0 :: [9%n0])%list_plus
    /\ List.Plus.sorted.insert.under (fun (a : Nat0) (b : Nat0) . b \precedes_or_equal_to a) 6%n0
         (7%n0 :: [5%n0])%list_plus
       = (7%n0 :: 6%n0 :: [5%n0])%list_plus
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _)
     \conj (Identity.reflexivity _).

Example types_collection_all_computes_list_plus_sorted_merge
  : List.Plus.sorted.merge (1%n0 :: [4%n0])%list_plus (2%n0 :: [3%n0])%list_plus
    = (1%n0 :: 2%n0 :: 3%n0 :: [4%n0])%list_plus
    /\ List.Plus.sorted.merge.under (fun (a : Nat0) (b : Nat0) . b \precedes_or_equal_to a)
         (4%n0 :: [1%n0])%list_plus (3%n0 :: [2%n0])%list_plus
       = (4%n0 :: 3%n0 :: 2%n0 :: [1%n0])%list_plus
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_list_plus_sorted_set
  : List.Plus.sorted.insert_if_absent 6%n0 (5%n0 :: 6%n0 :: [7%n0])%list_plus
    = (5%n0 :: 6%n0 :: [7%n0])%list_plus
    /\ List.Plus.sorted.insert_if_absent 4%n0 (5%n0 :: [6%n0])%list_plus
       = (4%n0 :: 5%n0 :: [6%n0])%list_plus
    /\ List.Plus.sorted.insert_if_absent 8%n0 (5%n0 :: [6%n0])%list_plus
       = (5%n0 :: 6%n0 :: [8%n0])%list_plus
    /\ List.Plus.sorted.remove 6%n0 (5%n0 :: 6%n0 :: [7%n0])%list_plus = (5%n0 :: 7%n0 :: [])%list
    /\ List.Plus.sorted.remove 5%n0 [5%n0]%list_plus = []%list
    /\ List.Plus.sorted.union (1%n0 :: [3%n0])%list_plus (2%n0 :: [3%n0])%list_plus
       = (1%n0 :: 2%n0 :: [3%n0])%list_plus
    /\ List.Plus.sorted.intersection (1%n0 :: [3%n0])%list_plus (2%n0 :: [3%n0])%list_plus
       = (3%n0 :: [])%list
    /\ List.Plus.sorted.difference (1%n0 :: [3%n0])%list_plus (2%n0 :: [3%n0])%list_plus
       = (1%n0 :: [])%list
    /\ List.Plus.sorted.deduplicate (1%n0 :: 1%n0 :: 2%n0 :: [2%n0])%list_plus
       = (1%n0 :: [2%n0])%list_plus
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _)
     \conj (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _)
     \conj (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_list_plus_sort
  : List.Plus.sort.insertion (3%n0 :: 1%n0 :: [2%n0])%list_plus = (1%n0 :: 2%n0 :: [3%n0])%list_plus
    /\ List.Plus.sort.merge (3%n0 :: 1%n0 :: [2%n0])%list_plus = (1%n0 :: 2%n0 :: [3%n0])%list_plus
    /\ List.Plus.sort.insertion.under (fun (a : Nat0) (b : Nat0) . b \precedes_or_equal_to a)
         (3%n0 :: 1%n0 :: [2%n0])%list_plus
       = (3%n0 :: 2%n0 :: [1%n0])%list_plus
    /\ List.Plus.sort.merge.under (fun (a : Nat0) (b : Nat0) . b \precedes_or_equal_to a)
         (1%n0 :: 3%n0 :: [2%n0])%list_plus
       = (3%n0 :: 2%n0 :: [1%n0])%list_plus
    /\ List.Plus.sort.merge [5%n0]%list_plus = [5%n0]%list_plus
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _)
     \conj (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_list_plus_precedes_under
  : List.Plus.precedes.under (fun (a : Nat0) (b : Nat0) . a \precedes_or_equal_to b) (1%n0 :: [2%n0])%list_plus
      (1%n0 :: 2%n0 :: [0%n0])%list_plus
    = true
  := Identity.reflexivity _.

Example types_collection_all_computes_list_plus_distinct_insert
  : List.Plus.distinct.insert 6%n0 (5%n0 :: 6%n0 :: [7%n0])%list_plus
    = (5%n0 :: 6%n0 :: [7%n0])%list_plus
    /\ List.Plus.distinct.insert 9%n0 (5%n0 :: [6%n0])%list_plus = (9%n0 :: 5%n0 :: [6%n0])%list_plus
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_list_plus_test
  : List.Plus.test.any (Nat0.less_than 6%n0) (5%n0 :: 6%n0 :: [7%n0])%list_plus = true
    /\ List.Plus.test.all (Nat0.less_than 6%n0) (5%n0 :: 6%n0 :: [7%n0])%list_plus = false
    /\ List.Plus.test.all (Nat0.less_than 4%n0) (5%n0 :: 6%n0 :: [7%n0])%list_plus = true
    /\ List.Plus.test.distinct (5%n0 :: 6%n0 :: [7%n0])%list_plus = true
    /\ List.Plus.test.distinct (5%n0 :: [5%n0])%list_plus = false
    /\ List.Plus.test.bounded 3%nat0_fast_decimal (5%n0 :: 6%n0 :: [7%n0])%list_plus = true
    /\ List.Plus.test.bounded 2%nat0_fast_decimal (5%n0 :: 6%n0 :: [7%n0])%list_plus = false
    /\ List.Plus.test.sorted (5%n0 :: 6%n0 :: [6%n0])%list_plus = true
    /\ List.Plus.test.sorted (3%n0 :: 1%n0 :: [2%n0])%list_plus = false
    /\ List.Plus.test.sorted.under Nat0.less_than (5%n0 :: 6%n0 :: [6%n0])%list_plus = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _)
     \conj (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _)
     \conj (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _)
     \conj (Identity.reflexivity _).

Example types_collection_all_delivers_list_plus_propositions
  : forall (A : Type) (P : A -> Prop) (R : A -> A -> Prop) (n : Nat0) (x : List+ A),
      (List.Plus.Proposition.Any P x <-> List.Proposition.Any P (x \into \List[A]))
      /\ (List.Plus.Proposition.All P x <-> List.Proposition.All P (x \into \List[A]))
      /\ (List.Plus.Proposition.Sorted R x <-> List.Proposition.Sorted R (x \into \List[A]))
      /\ (List.Plus.Proposition.Bounded n x <-> List.Proposition.Bounded n (x \into \List[A]))
  := fun (A : Type) (P : A -> Prop) (R : A -> A -> Prop) (n : Nat0) (x : List+ A) .
       (Biconditional.Law.reflexivity _) \conj (Biconditional.Law.reflexivity _)
       \conj (Biconditional.Law.reflexivity _) \conj (Biconditional.Law.reflexivity _).

Example types_collection_all_delivers_list_plus_conversion_into_list_decomposition
  : forall (A : Type) (x : List+ A),
      x \into \List[A] = (List.Plus.head x :: List.Plus.tail x)%list
  := @List.Plus.Law.conversion.into.list.decomposition.

Example types_collection_all_delivers_list_plus_conversion_fold
  : forall (A : Type) (B : Type) (x : List+ A),
      (forall (f : B -> A -> B) (z : B),
         List.fold.left f z (x \into \List[A]) = List.Plus.fold.left f z x)
      /\ (forall (f : A -> B -> B) (z : B),
            List.fold.right f z (x \into \List[A]) = List.Plus.fold.right f z x)
      /\ (forall (plus : B -> B -> B) (z : B) (g : A -> B),
            List.fold.left.map plus z g (x \into \List[A]) = List.Plus.fold.left.map plus z g x)
  := fun (A : Type) (B : Type) (x : List+ A) .
       (fun (f : B -> A -> B) (z : B) . List.Plus.Law.conversion.fold.left f z x)
       \conj (fun (f : A -> B -> B) (z : B) . List.Plus.Law.conversion.fold.right f z x)
       \conj (fun (plus : B -> B -> B) (z : B) (g : A -> B) .
                List.Plus.Law.conversion.fold.left.map plus z g x).

Example types_collection_all_delivers_list_plus_conversion_map
  : forall (A : Type) (B : Type) (f : A -> B) (x : List+ A),
      (f \map x) \into \List[B] = f \map (x \into \List[A])
  := @List.Plus.Law.conversion.map.

Example types_collection_all_delivers_list_plus_conversion_append
  : forall (A : Type) (a : A) (x : List+ A),
      (List.Plus.append a x) \into \List[A] = List.append a (x \into \List[A])
  := @List.Plus.Law.conversion.append.

Example types_collection_all_delivers_list_plus_conversion_repeat
  : forall (A : Type) (n : Nat.Fast) (a : A),
      (List.Plus.repeat n a) \into \List[A] = List.repeat (n \into Nat0.Fast) a
  := @List.Plus.Law.conversion.repeat.

Example types_collection_all_delivers_list_plus_conversion_zip
  : forall (A : Type) (B : Type) (x1 : List+ A) (x2 : List+ B),
      (List.Plus.zip x1 x2) \into \List[A \Product B]
      = List.zip (x1 \into \List[A]) (x2 \into \List[B])
  := @List.Plus.Law.conversion.zip.

Example types_collection_all_delivers_list_plus_conversion_zip_f
  : forall (A : Type) (B : Type) (C : Type) (g : A -> B -> C) (x1 : List+ A) (x2 : List+ B),
      (List.Plus.zip.f g x1 x2) \into \List[C]
      = List.zip.f g (x1 \into \List[A]) (x2 \into \List[B])
  := @List.Plus.Law.conversion.zip.f.

Example types_collection_all_delivers_list_plus_conversion_unzip
  : forall (A : Type) (B : Type) (x : List+ (A \Product B)),
      ((\pi_1 (List.Plus.unzip x)) \into \List[A]) \product ((\pi_2 (List.Plus.unzip x)) \into \List[B])
      = List.unzip (x \into \List[A \Product B])
  := @List.Plus.Law.conversion.unzip.

Example types_collection_all_delivers_list_plus_conversion_set
  : forall (A : Type) (i : Nat0.Fast) (b : A) (x : List+ A),
      (List.Plus.set i b x) \into \List[A] = List.set i b (x \into \List[A])
  := @List.Plus.Law.conversion.set.

Example types_collection_all_delivers_list_plus_conversion_sum_product
  : forall (x : List+ Nat0.Fast),
      List.sum (x \into \List[Nat0.Fast]) = List.Plus.sum x
      /\ List.product (x \into \List[Nat0.Fast]) = List.Plus.product x
  := fun (x : List+ Nat0.Fast) .
       (List.Plus.Law.conversion.sum x) \conj (List.Plus.Law.conversion.product x).

Example types_collection_all_delivers_list_plus_conversion_sorted_insert
  : forall (a : Nat0) (x : List+ Nat0),
      (forall (ordering : Nat0 -> Nat0 -> Bool),
         (List.Plus.sorted.insert.under ordering a x) \into \List[Nat0]
         = List.sorted.insert.under ordering a (x \into \List[Nat0]))
      /\ (List.Plus.sorted.insert a x) \into \List[Nat0] = List.sorted.insert a (x \into \List[Nat0])
  := fun (a : Nat0) (x : List+ Nat0) .
       (fun (ordering : Nat0 -> Nat0 -> Bool) .
          List.Plus.Law.conversion.sorted.insert.under ordering a x)
       \conj (List.Plus.Law.conversion.sorted.insert a x).

Example types_collection_all_delivers_list_plus_conversion_sorted_merge
  : forall (x1 : List+ Nat0) (x2 : List+ Nat0),
      (forall (ordering : Nat0 -> Nat0 -> Bool),
         (List.Plus.sorted.merge.under ordering x1 x2) \into \List[Nat0]
         = List.sorted.merge.under ordering (x1 \into \List[Nat0]) (x2 \into \List[Nat0]))
      /\ (List.Plus.sorted.merge x1 x2) \into \List[Nat0]
         = List.sorted.merge (x1 \into \List[Nat0]) (x2 \into \List[Nat0])
  := fun (x1 : List+ Nat0) (x2 : List+ Nat0) .
       (fun (ordering : Nat0 -> Nat0 -> Bool) .
          List.Plus.Law.conversion.sorted.merge.under ordering x1 x2)
       \conj (List.Plus.Law.conversion.sorted.merge x1 x2).

Example types_collection_all_delivers_list_plus_conversion_sorted_set
  : forall (a : Nat0) (x1 : List+ Nat0) (x2 : List+ Nat0),
      (List.Plus.sorted.insert_if_absent a x1) \into \List[Nat0]
      = List.sorted.insert_if_absent a (x1 \into \List[Nat0])
      /\ (List.Plus.sorted.union x1 x2) \into \List[Nat0]
         = List.sorted.union (x1 \into \List[Nat0]) (x2 \into \List[Nat0])
      /\ (List.Plus.sorted.deduplicate x1) \into \List[Nat0]
         = List.sorted.deduplicate (x1 \into \List[Nat0])
  := fun (a : Nat0) (x1 : List+ Nat0) (x2 : List+ Nat0) .
       (List.Plus.Law.conversion.sorted.insert_if_absent a x1)
       \conj (List.Plus.Law.conversion.sorted.union x1 x2)
       \conj (List.Plus.Law.conversion.sorted.deduplicate x1).

Example types_collection_all_delivers_list_plus_conversion_sort
  : forall (x : List+ Nat0),
      (forall (ordering : Nat0 -> Nat0 -> Bool),
         (List.Plus.sort.insertion.under ordering x) \into \List[Nat0]
         = List.sort.insertion.under ordering (x \into \List[Nat0]))
      /\ (List.Plus.sort.insertion x) \into \List[Nat0] = List.sort.insertion (x \into \List[Nat0])
      /\ (forall (ordering : Nat0 -> Nat0 -> Bool),
            (List.Plus.sort.merge.under ordering x) \into \List[Nat0]
            = List.sort.merge.under ordering (x \into \List[Nat0]))
      /\ (List.Plus.sort.merge x) \into \List[Nat0] = List.sort.merge (x \into \List[Nat0])
  := fun (x : List+ Nat0) .
       (fun (ordering : Nat0 -> Nat0 -> Bool) . List.Plus.Law.conversion.sort.insertion.under ordering x)
       \conj (List.Plus.Law.conversion.sort.insertion x)
       \conj (fun (ordering : Nat0 -> Nat0 -> Bool) .
                List.Plus.Law.conversion.sort.merge.under ordering x)
       \conj (List.Plus.Law.conversion.sort.merge x).

Example types_collection_all_delivers_list_plus_conversion_distinct_insert
  : forall (a : Nat0) (x : List+ Nat0),
      (List.Plus.distinct.insert a x) \into \List[Nat0] = List.distinct.insert a (x \into \List[Nat0])
  := List.Plus.Law.conversion.distinct.insert.

Example types_collection_all_delivers_list_plus_bounded_reflection
  : forall (A : Type) (n : Nat0.Fast) (x : List+ A),
      List.Plus.test.bounded n x = true <-> List.Plus.Proposition.Bounded (n \into Nat0) x
  := @List.Plus.Law.bounded.reflection.

Example types_collection_all_delivers_list_plus_quantification_reflection
  : forall (A : Type) (p : A -> Bool) (x : List+ A),
      (List.Plus.test.all p x = true
       <-> List.Plus.Proposition.All (fun (a : A) . p a = true) x)
      /\ (List.Plus.test.any p x = true
          <-> List.Plus.Proposition.Any (fun (a : A) . p a = true) x)
  := fun (A : Type) (p : A -> Bool) (x : List+ A) .
       (List.Plus.Law.quantification.all.reflection p x)
       \conj (List.Plus.Law.quantification.any.reflection p x).

Example types_collection_all_delivers_list_plus_sortedness_reflection
  : forall (x : List+ Nat0),
      List.Plus.test.sorted x = true
      <-> List.Plus.Proposition.Sorted (Closure.Reflexive Nat0.Proposition.LessThan) x
  := List.Plus.Law.sortedness.reflection.

Example types_collection_all_delivers_list_plus_sortedness_under_reflection
  : forall (A : Type) (ordering : A -> A -> Bool),
      (forall (a : A) (b : A) (c : A),
         ordering a b = true -> ordering b c = true -> ordering a c = true) ->
      forall (x : List+ A),
        List.Plus.test.sorted.under ordering x = true
        <-> List.Plus.Proposition.Sorted (fun (a : A) (b : A) . ordering a b = true) x
  := @List.Plus.Law.sortedness.under.reflection.

Example types_collection_all_computes_list_fixed_set
  : List.Fixed.set 1%nat0_fast_decimal 9%n0 ((5%n0, 6%n0, 7%n0)%list_fixed : List.Fixed 3%n0 Nat0)
    = (5%n0, 9%n0, 7%n0)%list_fixed
    /\ List.Fixed.set 3%nat0_fast_decimal 9%n0 ((5%n0, 6%n0, 7%n0)%list_fixed : List.Fixed 3%n0 Nat0)
       = (5%n0, 6%n0, 7%n0)%list_fixed
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_list_fixed_reverse
  : List.Fixed.reverse ((5%n0, 6%n0, 7%n0)%list_fixed : List.Fixed 3%n0 Nat0)
    = (7%n0, 6%n0, 5%n0)%list_fixed
    /\ List.Fixed.reverse (( )%list_fixed : List.Fixed 0%n0 Nat0) = ( )%list_fixed
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_list_fixed_zip
  : List.Fixed.zip ((5%n0, 6%n0)%list_fixed : List.Fixed 2%n0 Nat0)
      ((true, false)%list_fixed : List.Fixed 2%n0 Bool)
    = ((5%n0 \product true), (6%n0 \product false))%list_fixed
    /\ List.Fixed.zip.f Nat0.add ((5%n0, 6%n0, 7%n0)%list_fixed : List.Fixed 3%n0 Nat0)
         ((3%n0, 1%n0, 2%n0)%list_fixed : List.Fixed 3%n0 Nat0)
       = (8%n0, 7%n0, 9%n0)%list_fixed
    /\ List.Fixed.unzip
         (((5%n0 \product true), (6%n0 \product false))%list_fixed
           : List.Fixed 2%n0 (Nat0 \Product Bool))
       = (((5%n0, 6%n0)%list_fixed : List.Fixed 2%n0 Nat0)
           \product ((true, false)%list_fixed : List.Fixed 2%n0 Bool))
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_list_fixed_fold
  : List.Fixed.fold.left (fun (r : List Nat0) (a : Nat0) . (a :: r)%list) []%list
      ((5%n0, 6%n0, 7%n0)%list_fixed : List.Fixed 3%n0 Nat0)
    = (7%n0 :: 6%n0 :: 5%n0 :: [])%list
    /\ List.Fixed.fold.right (fun (a : Nat0) (r : List Nat0) . (a :: r)%list) []%list
         ((5%n0, 6%n0, 7%n0)%list_fixed : List.Fixed 3%n0 Nat0)
       = (5%n0 :: 6%n0 :: 7%n0 :: [])%list
    /\ List.Fixed.fold.left.map Nat0.add 0%n0 (Nat0.mul 10%n0)
         ((3%n0, 1%n0, 2%n0)%list_fixed : List.Fixed 3%n0 Nat0)
       = 60%n0
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_list_fixed_count_sum_product
  : List.Fixed.count (fun (n : Nat0) . Nat0.less_than n 7%n0)
      ((5%n0, 6%n0, 7%n0)%list_fixed : List.Fixed 3%n0 Nat0)
    = 2%nat0_fast_decimal
    /\ List.Fixed.sum
         ((1%nat0_fast_decimal, 2%nat0_fast_decimal, 3%nat0_fast_decimal)%list_fixed
           : List.Fixed 3%n0 Nat0.Fast)
       = 6%nat0_fast_decimal
    /\ List.Fixed.product
         ((2%nat0_fast_decimal, 3%nat0_fast_decimal, 4%nat0_fast_decimal)%list_fixed
           : List.Fixed 3%n0 Nat0.Fast)
       = 24%nat0_fast_decimal
    /\ List.Fixed.sum (( )%list_fixed : List.Fixed 0%n0 Nat0.Fast) = Nat0.Fast.Zero
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _)
     \conj (Identity.reflexivity _).

Example types_collection_all_computes_list_fixed_get_extrema
  : List.Fixed.get.maximum ((3%n0, 1%n0, 2%n0)%list_fixed : List.Fixed 3%n0 Nat0) = Some 3%n0
    /\ List.Fixed.get.minimum ((3%n0, 1%n0, 2%n0)%list_fixed : List.Fixed 3%n0 Nat0) = Some 1%n0
    /\ List.Fixed.get.maximum (( )%list_fixed : List.Fixed 0%n0 Nat0) = None
    /\ List.Fixed.get.maximum.under (fun (a : Nat0) (b : Nat0) . b \precedes_or_equal_to a)
         ((3%n0, 1%n0, 2%n0)%list_fixed : List.Fixed 3%n0 Nat0)
       = Some 1%n0
    /\ List.Fixed.get.minimum.under (fun (a : Nat0) (b : Nat0) . b \precedes_or_equal_to a)
         ((3%n0, 1%n0, 2%n0)%list_fixed : List.Fixed 3%n0 Nat0)
       = Some 3%n0
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _)
     \conj (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_list_fixed_sort
  : List.Fixed.sort.insertion ((3%n0, 1%n0, 2%n0)%list_fixed : List.Fixed 3%n0 Nat0)
    = (1%n0, 2%n0, 3%n0)%list_fixed
    /\ List.Fixed.sort.merge ((3%n0, 1%n0, 2%n0)%list_fixed : List.Fixed 3%n0 Nat0)
       = (1%n0, 2%n0, 3%n0)%list_fixed
    /\ List.Fixed.sort.insertion.under (fun (a : Nat0) (b : Nat0) . b \precedes_or_equal_to a)
         ((3%n0, 1%n0, 2%n0)%list_fixed : List.Fixed 3%n0 Nat0)
       = (3%n0, 2%n0, 1%n0)%list_fixed
    /\ List.Fixed.sort.merge.under (fun (a : Nat0) (b : Nat0) . b \precedes_or_equal_to a)
         ((1%n0, 3%n0, 2%n0)%list_fixed : List.Fixed 3%n0 Nat0)
       = (3%n0, 2%n0, 1%n0)%list_fixed
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _)
     \conj (Identity.reflexivity _).

Example types_collection_all_computes_list_fixed_precedes_under
  : List.Fixed.precedes.under (fun (a : Nat0) (b : Nat0) . a \precedes_or_equal_to b)
      ((3%n0, 1%n0, 2%n0)%list_fixed : List.Fixed 3%n0 Nat0)
      ((5%n0, 6%n0, 7%n0)%list_fixed : List.Fixed 3%n0 Nat0)
    = true
  := Identity.reflexivity _.

Example types_collection_all_computes_list_fixed_test
  : List.Fixed.test.any (Nat0.less_than 6%n0) ((5%n0, 6%n0, 7%n0)%list_fixed : List.Fixed 3%n0 Nat0)
    = true
    /\ List.Fixed.test.all (Nat0.less_than 6%n0)
         ((5%n0, 6%n0, 7%n0)%list_fixed : List.Fixed 3%n0 Nat0)
       = false
    /\ List.Fixed.test.distinct ((5%n0, 6%n0, 7%n0)%list_fixed : List.Fixed 3%n0 Nat0) = true
    /\ List.Fixed.test.distinct ((5%n0, 5%n0)%list_fixed : List.Fixed 2%n0 Nat0) = false
    /\ List.Fixed.test.sorted ((5%n0, 6%n0, 6%n0)%list_fixed : List.Fixed 3%n0 Nat0) = true
    /\ List.Fixed.test.sorted ((3%n0, 1%n0, 2%n0)%list_fixed : List.Fixed 3%n0 Nat0) = false
    /\ List.Fixed.test.sorted.under Nat0.less_than
         ((5%n0, 6%n0, 6%n0)%list_fixed : List.Fixed 3%n0 Nat0)
       = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _)
     \conj (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _)
     \conj (Identity.reflexivity _).

Example types_collection_all_delivers_list_fixed_propositions
  : forall (n : Nat0) (A : Type) (P : A -> Prop) (R : A -> A -> Prop) (x : List.Fixed n A),
      (List.Fixed.Proposition.Any P x <-> List.Proposition.Any P (x \into \List[A]))
      /\ (List.Fixed.Proposition.All P x <-> List.Proposition.All P (x \into \List[A]))
      /\ (List.Fixed.Proposition.Sorted R x <-> List.Proposition.Sorted R (x \into \List[A]))
  := fun (n : Nat0) (A : Type) (P : A -> Prop) (R : A -> A -> Prop) (x : List.Fixed n A) .
       (Biconditional.Law.reflexivity _) \conj (Biconditional.Law.reflexivity _)
       \conj (Biconditional.Law.reflexivity _).

Example types_collection_all_delivers_list_fixed_setting
  : forall (n : Nat0) (A : Type) (i : Nat0.Fast) (j : Nat0.Fast) (b : A) (x : List.Fixed n A),
      List.Fixed.get i (List.Fixed.set i b x) = Option.map (fun (_ : A) . b) (List.Fixed.get i x)
      /\ (~ (i = j) -> List.Fixed.get j (List.Fixed.set i b x) = List.Fixed.get j x)
  := fun (n : Nat0) (A : Type) (i : Nat0.Fast) (j : Nat0.Fast) (b : A) (x : List.Fixed n A) .
       (List.Fixed.Law.setting.retrieval i b x)
       \conj (List.Fixed.Law.setting.independence i j b x).

Example types_collection_all_delivers_list_fixed_conversion_set
  : forall (n : Nat0) (A : Type) (i : Nat0.Fast) (b : A) (x : List.Fixed n A),
      (List.Fixed.set i b x) \into \List[A] = List.set i b (x \into \List[A])
  := @List.Fixed.Law.conversion.set.

Example types_collection_all_delivers_list_fixed_conversion_reverse
  : forall (n : Nat0) (A : Type) (x : List.Fixed n A),
      (List.Fixed.reverse x) \into \List[A] = List.reverse (x \into \List[A])
  := @List.Fixed.Law.conversion.reverse.

Example types_collection_all_delivers_list_fixed_conversion_zip
  : forall (n : Nat0) (A : Type) (B : Type) (x1 : List.Fixed n A) (x2 : List.Fixed n B),
      (List.Fixed.zip x1 x2) \into \List[A \Product B]
      = List.zip (x1 \into \List[A]) (x2 \into \List[B])
  := @List.Fixed.Law.conversion.zip.

Example types_collection_all_delivers_list_fixed_conversion_zip_f
  : forall (n : Nat0) (A : Type) (B : Type) (C : Type) (g : A -> B -> C) (x1 : List.Fixed n A)
      (x2 : List.Fixed n B),
      (List.Fixed.zip.f g x1 x2) \into \List[C]
      = List.zip.f g (x1 \into \List[A]) (x2 \into \List[B])
  := @List.Fixed.Law.conversion.zip.f.

Example types_collection_all_delivers_list_fixed_conversion_unzip
  : forall (n : Nat0) (A : Type) (B : Type) (x : List.Fixed n (A \Product B)),
      ((\pi_1 (List.Fixed.unzip x)) \into \List[A]) \product ((\pi_2 (List.Fixed.unzip x)) \into \List[B])
      = List.unzip (x \into \List[A \Product B])
  := @List.Fixed.Law.conversion.unzip.

Example types_collection_all_delivers_list_fixed_conversion_sort
  : forall (n : Nat0) (x : List.Fixed n Nat0),
      (forall (ordering : Nat0 -> Nat0 -> Bool),
         (List.Fixed.sort.insertion.under ordering x) \into \List[Nat0]
         = List.sort.insertion.under ordering (x \into \List[Nat0]))
      /\ (List.Fixed.sort.insertion x) \into \List[Nat0] = List.sort.insertion (x \into \List[Nat0])
      /\ (forall (ordering : Nat0 -> Nat0 -> Bool),
            (List.Fixed.sort.merge.under ordering x) \into \List[Nat0]
            = List.sort.merge.under ordering (x \into \List[Nat0]))
      /\ (List.Fixed.sort.merge x) \into \List[Nat0] = List.sort.merge (x \into \List[Nat0])
  := fun (n : Nat0) (x : List.Fixed n Nat0) .
       (fun (ordering : Nat0 -> Nat0 -> Bool) .
          List.Fixed.Law.conversion.sort.insertion.under ordering x)
       \conj (List.Fixed.Law.conversion.sort.insertion x)
       \conj (fun (ordering : Nat0 -> Nat0 -> Bool) .
                List.Fixed.Law.conversion.sort.merge.under ordering x)
       \conj (List.Fixed.Law.conversion.sort.merge x).

Example types_collection_all_delivers_list_fixed_quantification_reflection
  : forall (n : Nat0) (A : Type) (p : A -> Bool) (x : List.Fixed n A),
      (List.Fixed.test.all p x = true
       <-> List.Fixed.Proposition.All (fun (a : A) . p a = true) x)
      /\ (List.Fixed.test.any p x = true
          <-> List.Fixed.Proposition.Any (fun (a : A) . p a = true) x)
  := fun (n : Nat0) (A : Type) (p : A -> Bool) (x : List.Fixed n A) .
       (List.Fixed.Law.quantification.all.reflection p x)
       \conj (List.Fixed.Law.quantification.any.reflection p x).

Example types_collection_all_delivers_list_fixed_sortedness_reflection
  : forall (n : Nat0) (x : List.Fixed n Nat0),
      List.Fixed.test.sorted x = true
      <-> List.Fixed.Proposition.Sorted (Closure.Reflexive Nat0.Proposition.LessThan) x
  := fun (n : Nat0) (x : List.Fixed n Nat0) . List.Fixed.Law.sortedness.reflection x.

Example types_collection_all_delivers_list_fixed_sortedness_under_reflection
  : forall (n : Nat0) (A : Type) (ordering : A -> A -> Bool),
      (forall (a : A) (b : A) (c : A),
         ordering a b = true -> ordering b c = true -> ordering a c = true) ->
      forall (x : List.Fixed n A),
        List.Fixed.test.sorted.under ordering x = true
        <-> List.Fixed.Proposition.Sorted (fun (a : A) (b : A) . ordering a b = true) x
  := @List.Fixed.Law.sortedness.under.reflection.

Example types_collection_all_computes_list_heterogeneous_first_rest
  : List.Heterogeneous.first ((1%n0, true)%list_heterogeneous : \List.Heterogeneous[Nat0, Bool]) = 1%n0
    /\ List.Heterogeneous.rest ((1%n0, true)%list_heterogeneous : \List.Heterogeneous[Nat0, Bool])
       = ((true, )%list_heterogeneous : \List.Heterogeneous[Bool,])
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_computes_list_heterogeneous_set
  : (List.Heterogeneous.set 0%n0 9%n0
       ((1%n0, true)%list_heterogeneous : \List.Heterogeneous[Nat0, Bool])
     : \List.Heterogeneous[Nat0, Bool])
    = (9%n0, true)%list_heterogeneous
    /\ (List.Heterogeneous.set 1%n0 false
          ((1%n0, true)%list_heterogeneous : \List.Heterogeneous[Nat0, Bool])
        : \List.Heterogeneous[Nat0, Bool])
       = (1%n0, false)%list_heterogeneous
    /\ (List.Heterogeneous.set 2%n0 Unit.introduction
          ((1%n0, true)%list_heterogeneous : \List.Heterogeneous[Nat0, Bool])
        : \List.Heterogeneous[Nat0, Bool])
       = (1%n0, true)%list_heterogeneous
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_collection_all_delivers_list_heterogeneous_projection
  : forall (A : Type) (types : List Type) (x : List.Heterogeneous (A :: types)%list),
      List.Heterogeneous.Cons (types := (A :: types)%list) (List.Heterogeneous.first x)
        (List.Heterogeneous.rest x)
      = x
  := @List.Heterogeneous.Law.projection.surjectivity.

Example types_collection_all_delivers_list_heterogeneous_projection_first_rest
  : forall (A : Type) (types : List Type) (a : A) (x : List.Heterogeneous types),
      List.Heterogeneous.first (types := types) (a :: x)%list_heterogeneous = a
      /\ List.Heterogeneous.rest (A := A) (a :: x)%list_heterogeneous = x
  := fun (A : Type) (types : List Type) (a : A) (x : List.Heterogeneous types) .
       (List.Heterogeneous.Law.projection.first a x)
       \conj (List.Heterogeneous.Law.projection.rest a x).

Example types_collection_all_delivers_list_heterogeneous_retrieval_case_recurrence
  : forall (A : Type) (types : List Type) (i : Nat) (a : A) (x : List.Heterogeneous types),
      List.Heterogeneous.get (types := (A :: types)%list) (Nat0.Positive Nat.One)
        (a :: x)%list_heterogeneous
      = List.Heterogeneous.get Nat0.Zero x
      /\ List.Heterogeneous.get (types := (A :: types)%list) (Nat0.Positive (Nat.Successor i))
           (a :: x)%list_heterogeneous
         = List.Heterogeneous.get (i \into Nat0) x
  := fun (A : Type) (types : List Type) (i : Nat) (a : A) (x : List.Heterogeneous types) .
       (List.Heterogeneous.Law.retrieval.case.recurrence.one a x)
       \conj (List.Heterogeneous.Law.retrieval.case.recurrence.successor i a x).

Example types_collection_all_delivers_list_heterogeneous_setting_retrieval
  : forall (types : List Type) (i : Nat0) (b : List.Heterogeneous.Element i types)
      (x : List.Heterogeneous types),
      List.Heterogeneous.get i (List.Heterogeneous.set i b x)
      = Option.map (fun (_ : List.Heterogeneous.Element i types) . b) (List.Heterogeneous.get i x)
  := @List.Heterogeneous.Law.setting.retrieval.
