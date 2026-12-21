(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Types.All.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Into.
From Principia Require Import Types.Typeclass.Not.
From Principia Require Import Types.Typeclass.Or.
From Principia Require Import Types.Typeclass.Xor.

Example types_all_delivers_some
  : forall (A : Type) (B : Type) (f : A -> B) (a : A),
      ~ (true = false) -> Option.map f (Some a) = Some (f a)
  := fun (A : Type) (B : Type) (f : A -> B) (a : A) (_ : ~ (true = false)) .
      Identity.reflexivity (Some (f a)).

Example types_all_delivers_none
  : forall (A : Type),
      Option.map (\identity) (None : Option A) = None
  := fun (A : Type) .
      Identity.reflexivity None.

Example types_all_delivers_option_mapping_none
  : forall (A : Type) (B : Type) (f : A -> B), Functor.map f (None : Option A) = None
  := @Option.Law.mapping.none.

Example types_all_delivers_option_binding_none
  : forall (A : Type) (B : Type) (f : A -> Option B), (None \bind f) = None
  := @Option.Law.binding.none.

Example types_all_delivers_option_binding_some
  : forall (A : Type) (B : Type) (a : A) (f : A -> Option B), ((Some a) \bind f) = f a
  := @Option.Law.binding.some.

Example types_all_delivers_option_binding_left_identity
  : forall (A : Type) (B : Type) (a : A) (f : A -> Option B), Option.bind (Some a) f = f a
  := @Option.Law.binding.left.identity.

Example types_all_delivers_option_binding_right_identity
  : forall (A : Type) (o : Option A), Option.bind o (fun (a : A) . Some a) = o
  := @Option.Law.binding.right.identity.

Example types_all_delivers_option_binding_associativity
  : forall (A : Type) (B : Type) (C : Type) (o : Option A) (f : A -> Option B)
      (g : B -> Option C),
      Option.bind (Option.bind o f) g = Option.bind o (fun (a : A) . Option.bind (f a) g)
  := @Option.Law.binding.associativity.

Example types_all_computes_option_bind
  : Option.bind (Some true)
      (fun (b : Bool) . match b with | true => None | false => Some b end)
    = None
  := Identity.reflexivity _.

Example types_all_computes_option_bind_of_a_value
  : Option.bind (Some false) (Some \compose (\not)) = Some true
  := Identity.reflexivity _.

Example types_all_delivers_option_unwrapping_or_retraction
  : forall (A : Type) (d : A) (a : A), Option.unwrap.or d (Some a) = a
  := @Option.Law.unwrapping.or.retraction.

Example types_all_delivers_option_unwrapping_or_fallback
  : forall (A : Type) (d : A), Option.unwrap.or d None = d
  := @Option.Law.unwrapping.or.fallback.

Example types_all_delivers_option_unwrapping_retraction
  : forall (A : Type) (a : A) (h : ~ (Some a = None)), Option.unwrap (Some a) h = a
  := @Option.Law.unwrapping.retraction.

Example types_all_delivers_option_unwrapping_restoration
  : forall (A : Type) (o : Option A) (h : ~ (o = None)), Some (Option.unwrap o h) = o
  := @Option.Law.unwrapping.restoration.

Example types_all_delivers_option_unwrapping_irrelevance
  : forall (A : Type) (o : Option A) (h1 : ~ (o = None)) (h2 : ~ (o = None)),
      Option.unwrap o h1 = Option.unwrap o h2
  := @Option.Law.unwrapping.irrelevance.

Example types_all_delivers_option_classification_some_specification
  : forall (A : Type) (o : Option A),
      Option.test.some o = true <-> forsome (a : A), o = Some a
  := @Option.Law.classification.some.specification.

Example types_all_delivers_option_classification_none_specification
  : forall (A : Type) (o : Option A), Option.test.none o = true <-> o = None
  := @Option.Law.classification.none.specification.

Example types_all_computes_option_test_some
  : Option.test.some (Some true) = true /\ Option.test.some (@None Bool) = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_all_computes_option_test_none
  : Option.test.none (Some true) = false /\ Option.test.none (@None Bool) = true
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_all_delivers_option_unwrap_or_of_a_value
  : Option.unwrap.or false (Some true) = true
  := Identity.reflexivity true.

Example types_all_delivers_some_is_not_none
  : ~ (Some true = None).
Proof.
  quod est absurdum.
Qed.

Example types_all_delivers_option_unwrap_of_a_value
  : Option.unwrap (Some true) types_all_delivers_some_is_not_none = true
  := Identity.reflexivity true.

Example types_all_delivers_result_distinctness
  : forall (E : Type) (A : Type) (a : A) (e : E), ~ (Ok a = Error e)
  := @Result.Law.distinctness.

Example types_all_delivers_result_ok_injectivity
  : forall (E : Type) (A : Type) (a : A) (b : A), @Ok E A a = Ok b -> a = b
  := @Result.Law.ok.injectivity.

Example types_all_delivers_result_error_injectivity
  : forall (E : Type) (A : Type) (e : E) (f : E), @Error E A e = Error f -> e = f
  := @Result.Law.error.injectivity.

Example types_all_delivers_result_mapping_identity
  : forall (E : Type) (A : Type) (r : Result E A), Result.map (\identity) r = r
  := @Result.Law.mapping.identity.

Example types_all_delivers_result_mapping_composition
  : forall (E : Type) (A : Type) (B : Type) (C : Type) (f : A -> B) (g : B -> C)
      (r : Result E A),
      Result.map g (Result.map f r) = Result.map (g \compose f) r
  := @Result.Law.mapping.composition.

Example types_all_delivers_result_mapping_error_identity
  : forall (E : Type) (A : Type) (r : Result E A), Result.map.error (\identity) r = r
  := @Result.Law.mapping.error.identity.

Example types_all_delivers_result_mapping_error_composition
  : forall (E : Type) (F : Type) (G : Type) (A : Type) (f : E -> F) (g : F -> G)
      (r : Result E A),
      Result.map.error g (Result.map.error f r) = Result.map.error (g \compose f) r
  := @Result.Law.mapping.error.composition.

Example types_all_delivers_result_binding_left_identity
  : forall (E : Type) (A : Type) (B : Type) (a : A) (f : A -> Result E B),
      Result.bind (Ok a) f = f a
  := @Result.Law.binding.left.identity.

Example types_all_delivers_result_binding_right_identity
  : forall (E : Type) (A : Type) (r : Result E A),
      Result.bind r (fun (a : A) . Ok a) = r
  := @Result.Law.binding.right.identity.

Example types_all_delivers_result_binding_associativity
  : forall (E : Type) (A : Type) (B : Type) (C : Type) (r : Result E A)
      (f : A -> Result E B) (g : B -> Result E C),
      Result.bind (Result.bind r f) g = Result.bind r (fun (a : A) . Result.bind (f a) g)
  := @Result.Law.binding.associativity.

Example types_all_delivers_result_unwrapping_or_retraction
  : forall (E : Type) (A : Type) (d : A) (a : A), Result.unwrap.or d (@Ok E A a) = a
  := @Result.Law.unwrapping.or.retraction.

Example types_all_delivers_result_unwrapping_or_fallback
  : forall (E : Type) (A : Type) (d : A) (e : E), Result.unwrap.or d (@Error E A e) = d
  := @Result.Law.unwrapping.or.fallback.

Example types_all_delivers_result_classification_ok_specification
  : forall (E : Type) (A : Type) (r : Result E A),
      Result.test.ok r = true <-> forsome (a : A), r = Ok a
  := @Result.Law.classification.ok.specification.

Example types_all_delivers_result_classification_error_specification
  : forall (E : Type) (A : Type) (r : Result E A),
      Result.test.error r = true <-> forsome (e : E), r = Error e
  := @Result.Law.classification.error.specification.

Example types_all_delivers_result_conversion_option_retraction
  : forall (E : Type) (A : Type) (e : E) (o : Option A),
      (Result.interpret.option e o) \into Option A = o
  := @Result.Law.interpretation.option.retraction.

Example types_all_delivers_result_conversion_option_specification
  : forall (E : Type) (A : Type) (r : Result E A) (a : A),
      (r \into Option A) = Some a <-> r = Ok a
  := @Result.Law.conversion.option.specification.

Example types_all_delivers_result_equality_reflection
  : forall (E : Type) (A : Type) (CA : Comparable A) (CE : Comparable E)
      (r1 : Result E A) (r2 : Result E A),
      Result.equal_to ((==) \product (==)) r1 r2 = true <-> r1 = r2
  := @Result.Law.equality.reflection.

Example types_all_delivers_result_comparable
  : forall (E : Type) (A : Type) (CA : Comparable A) (CE : Comparable E)
      (a : Result E A) (b : Result E A),
      ((a == b) = true <-> a = b) /\ ((a == b) = false <-> ~ (a = b))
  := fun (E : Type) (A : Type) (CA : Comparable A) (CE : Comparable E)
      (a : Result E A) (b : Result E A) .
      (Setoid.Decidable.reflection a b) \conj (Setoid.Decidable.Law.equality.refutation a b).

Example types_all_delivers_result_functor
  : Result Nat0 Bool
  := Functor.map (F := Result Nat0) (\not) (Ok true).

Example types_all_delivers_result_monad
  : Result Nat0 Bool
  := Monad.bind (F := Result Nat0) (Ok true)
      ((\pure) \compose (\not)).

Example types_all_computes_result_map
  : Result.map (\not) (@Ok Nat0 Bool true) = Ok false
  := Identity.reflexivity _.

Example types_all_computes_result_map_of_an_error
  : Result.map (\not) (@Error Nat0 Bool Nat0.Zero) = Error Nat0.Zero
  := Identity.reflexivity _.

Example types_all_computes_result_map_error
  : Result.map.error Nat0.increment (@Error Nat0 Bool Nat0.Zero)
    = Error (Nat0.increment Nat0.Zero)
  := Identity.reflexivity _.

Example types_all_computes_result_bind
  : Result.bind (@Ok Nat0 Bool true)
      (fun (b : Bool) . match b with | true => Error Nat0.Zero | false => Ok b end)
    = Error Nat0.Zero
  := Identity.reflexivity _.

Example types_all_computes_result_bind_of_an_error
  : Result.bind (@Error Nat0 Bool Nat0.Zero) (Ok \compose (\not))
    = Error Nat0.Zero
  := Identity.reflexivity _.

Example types_all_computes_result_unwrap_or
  : Result.unwrap.or false (@Error Nat0 Bool Nat0.Zero) = false
  := Identity.reflexivity _.

Example types_all_computes_result_test_ok
  : Result.test.ok (@Ok Nat0 Bool true) = true
  := Identity.reflexivity _.

Example types_all_computes_result_test_error
  : Result.test.error (@Ok Nat0 Bool true) = false
  := Identity.reflexivity _.

Example types_all_computes_result_into_option
  : (@Error Nat0 Bool Nat0.Zero) \into Option Bool = None
  := Identity.reflexivity _.

Example types_all_computes_result_interpret_option
  : Result.interpret.option Nat0.Zero (@None Bool) = @Error Nat0 Bool Nat0.Zero
  := Identity.reflexivity _.

Example types_all_computes_result_equal
  : ((@Ok Nat0 Bool true) == (Error Nat0.Zero)) = false
  := Identity.reflexivity _.

Example types_all_delivers_product
  : Bool \Product Bool
  := (true  \product false).

Example types_all_delivers_first
  : forall (A : Type) (a : A) (b : A), \pi_1 (a  \product b) = a
  := fun (A : Type) (a : A) (b : A) . Identity.reflexivity a.

Example types_all_delivers_projections
  : Bool \Product Bool
  := (\pi_2 (true  \product false)  \product \pi_1 (true  \product false)).

Example types_all_delivers_product_bifunctor
  : Bool \Product Bool
  := Bifunctor.map (\identity) (\identity) (true  \product false).

Example types_all_delivers_product_monoid
  : forall (p : Bool \Product Bool),
      Product.direct (\and) (\or) (true  \product false) p = p
      /\ Product.direct (\and) (\or) p (true  \product false) = p
  := Monoid.identity.

Example types_all_delivers_coproduct
  : Bool \Coproduct Bool
  := (true \coproduct _).

Example types_all_delivers_copair
  : forall (A : Type) (B : Type) (f : A -> Bool) (g : B -> Bool) (b : B),
      Coproduct.copair f g (_ \coproduct b) = g b
  := fun (A : Type) (B : Type) (f : A -> Bool) (g : B -> Bool) (b : B) .
      Identity.reflexivity (g b).

Example types_all_delivers_coproduct_bifunctor
  : Bool \Coproduct Bool
  := Bifunctor.map (\identity) (\identity) (_ \coproduct true).

Example types_all_delivers_unit
  : forall (u : Unit), u = Unit.introduction
  := Unit.Law.surjectivity.

Example types_all_delivers_empty
  : Void -> Bool
  := Void.elimination Bool.

Example types_all_delivers_nat
  : Nat
  := Nat.Successor Nat.One.

Example types_all_delivers_zero
  : Nat0
  := Nat0.Zero.

Example types_all_delivers_positive
  : Nat0
  := Nat0.Positive Nat.One.

Example types_all_delivers_add
  : Nat0
  := Nat0.add (Nat0.Positive (Nat.add Nat.One Nat.One)) Nat0.Zero.

Example types_all_delivers_instances
  : forall (x : Nat) (y : Nat) (z : Nat) (w : Nat0),
      Nat.add (Nat.add x y) z = Nat.add x (Nat.add y z)
  := fun (x : Nat) (y : Nat) (z : Nat) (_ : Nat0) .
      Associative.associativity x y z.

Example types_all_delivers_monoid
  : forall (w : Nat0),
      Nat0.add Nat0.Zero w = w /\ Nat0.add w Nat0.Zero = w
  := Monoid.identity.

Example types_all_delivers_cancellative
  : forall (x : Nat) (y : Nat) (z : Nat),
      (Nat.add x y = Nat.add x z -> y = z) /\ (Nat.add x y = Nat.add z y -> x = z)
  := Cancellative.cancellativity.

Example types_all_delivers_cancellative_with_zero
  : forall (x : Nat0) (y : Nat0) (z : Nat0),
      (Nat0.add x y = Nat0.add x z -> y = z)
      /\ (Nat0.add x y = Nat0.add z y -> x = z)
  := Cancellative.cancellativity.

Example types_all_delivers_nat_operations
  : Nat
  := (Nat.One + Nat.One * Nat.Successor Nat.One)%n.

Example types_all_delivers_nat0_operations
  : Nat0
  := (Nat0.Zero + Nat0.Positive Nat.One * Nat0.Positive Nat.One)%n0.

Example types_all_delivers_power
  : Nat
  := Nat.power (Nat.Successor Nat.One) Nat.One.

Example types_all_delivers_power_notation
  : Nat
  := (Nat.Successor Nat.One ^ Nat.One)%n.

Example types_all_delivers_nat0_power_notation
  : Nat0
  := (Nat0.Positive Nat.One ^ Nat0.Zero)%n0.

Example types_all_delivers_sub
  : Option Nat
  := Nat.sub (Nat.Successor Nat.One) Nat.One.

Example types_all_delivers_mul_monoid
  : forall (n : Nat), Nat.mul Nat.One n = n /\ Nat.mul n Nat.One = n
  := Monoid.identity.

Example types_all_delivers_commutative
  : forall (p1 : Nat \Product Bool) (p2 : Nat \Product Bool),
      Product.direct Nat.mul (\xor) p1 p2
      = Product.direct Nat.mul (\xor) p2 p1
  := Commutative.commutativity.

Example types_all_delivers_functor
  : Option Bool
  := Functor.map (\identity) (Some true).

Example types_all_delivers_monad
  : Option Bool
  := Monad.bind (Some true) ((\pure) \compose (\not)).

Example types_all_computes_monad
  : Monad.bind (Some true) ((\pure) \compose (\not)) = Some false
  := Identity.reflexivity _.

Example types_all_delivers_bool_operations
  : Bool
  := ((true \or false) \and (\not false \xor true)).

Example types_all_delivers_bool_monoids
  : forall (b : Bool), true \and b = b /\ b \and true = b
  := Monoid.identity.

Example types_all_delivers_bool_bridge
  : forall (b1 : Bool) (b2 : Bool),
      Assert (b1 \and b2) <-> Assert b1 /\ Assert b2
  := Assert.Law.conjunction.

Example types_all_delivers_assert_uniqueness
  : forall (b : Bool) (p : Assert b) (q : Assert b), p = q
  := Assert.Law.uniqueness.

Example types_all_delivers_assert_guarding_evaluation
  : forall (X : Type) (b : Bool) (f : Assert b -> X) (p : Assert b),
      Assert.guard b f = Some (f p)
  := @Assert.Law.guarding.evaluation.

Example types_all_delivers_assert_guarding_inversion
  : forall (X : Type) (b : Bool) (f : Assert b -> X) (x : X),
      Assert.guard b f = Some x -> forsome (p : Assert b), f p = x
  := @Assert.Law.guarding.inversion.

Example types_all_computes_assert_guard
  : Assert.guard true (fun (_ : Assert true) . false) = Some false
    /\ Assert.guard false (fun (_ : Assert false) . false) = None
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_all_delivers_list
  : List Bool
  := (List.Cons true List.Nil ++ List.Cons false List.Nil)%list.

Example types_all_delivers_list_monoid
  : forall (A : Type) (l : List A),
      (List.Nil ++ l)%list = l /\ (l ++ List.Nil)%list = l
  := fun (A : Type) . Monoid.identity.

Example types_all_delivers_empty_list
  : List Bool
  := []%list.

Example types_all_delivers_cons
  : List Bool
  := (true :: false :: [])%list.

Example types_all_delivers_list_functor
  : List Bool
  := Functor.map (\identity) (List.Cons true List.Nil).

Example types_all_delivers_in
  : Prop
  := true \in List.Cons true List.Nil.

Example types_all_delivers_ni
  : Prop
  := List.Cons true List.Nil \ni true.

Example types_all_delivers_notin
  : Prop
  := true \notin List.Nil.

Example types_all_delivers_notni
  : Prop
  := @List.Nil Bool \notni true.

Example types_all_delivers_nat_order
  : Prop
  := (Nat.One < Nat.Successor Nat.One)%n.

Example types_all_delivers_nat0_order
  : Prop
  := (Nat0.Zero <= Nat0.Positive Nat.One)%n0.

Example types_all_delivers_reversed_order
  : Prop
  := (Nat.Successor Nat.One > Nat.One)%n /\ (Nat0.Positive Nat.One >= Nat0.Zero)%n0.

Example types_all_delivers_compare
  : Comparison
  := (Nat.One <=> (Nat.Successor Nat.One)).

Example types_all_delivers_equal_to
  : Bool
  := (Nat0.Zero == Nat0.Zero).

Example types_all_delivers_ordered_specifications
  : forall (m : Nat) (n : Nat),
      ((m <=> n) = Comparison.Less <-> Nat.Proposition.LessThan m n)
    /\ ((m <=> n) = Comparison.Greater <-> Nat.Proposition.LessThan n m)
  := fun (m : Nat) (n : Nat) .
      (Ordered.Law.comparison.strict.specification m n) \conj
        (Ordered.Law.comparison.strict.transposition.specification m n).

Example types_all_delivers_ordered
  : forall (m : Nat) (n : Nat), (m < n \/ m = n \/ n < m)%n
  := Ordered.trichotomy.

Example types_all_delivers_closure_inclusion
  : forall (m : Nat) (n : Nat), Nat.Proposition.LessThan m n -> Closure.Reflexive Nat.Proposition.LessThan m n
  := Closure.Reflexive.Law.inclusion.

Example types_all_delivers_closure_negation
  : forall (m : Nat) (n : Nat),
      ~ (Nat.Proposition.LessThan m n) <-> Closure.Reflexive Nat.Proposition.LessThan n m
  := Closure.Reflexive.Law.negation.

Example types_all_delivers_ordered_refutation
  : forall (m : Nat) (n : Nat),
      (m \precedes_or_equal_to n) = false <-> Nat.Proposition.LessThan n m
  := Ordered.Law.order.refutation.

Example types_all_delivers_ordered_equality_refutation
  : forall (m : Nat) (n : Nat), (m == n) = false <-> ~ (m = n)
  := Setoid.Decidable.Law.equality.refutation.

Example types_all_delivers_ordered_strict_reflection
  : forall (m : Nat) (n : Nat), (m \precedes n) = true <-> Nat.Proposition.LessThan m n
  := Ordered.reflection.

Example types_all_delivers_ordered_strict_refutation
  : forall (m : Nat) (n : Nat),
      (m \precedes n) = false <-> Closure.Reflexive Nat.Proposition.LessThan n m
  := Ordered.Law.order.strict.refutation.

Example types_all_delivers_ordered_strict_complement
  : forall (m : Nat) (n : Nat),
      (m \precedes n) = \not (n \precedes_or_equal_to m)
  := Ordered.Law.order.strict.complement.

Example types_all_computes_ordered_precedes
  : ((Nat0.Positive Nat.One) \precedes (Nat0.Positive (Nat.Successor Nat.One))) = true
  := Identity.reflexivity _.

Example types_all_computes_ordered_precedes_refusal
  : (Nat0.Zero \precedes Nat0.Zero) = false
  := Identity.reflexivity _.

Example types_all_delivers_closure_left_absorption
  : forall (l : Nat) (m : Nat) (n : Nat),
      Closure.Reflexive Nat.Proposition.LessThan l m -> Nat.Proposition.LessThan m n -> Nat.Proposition.LessThan l n
  := fun (l : Nat) (m : Nat) (n : Nat) . @Closure.Reflexive.Law.left.absorption _ _ _ l m n.

Example types_all_delivers_closure_right_absorption
  : forall (l : Nat) (m : Nat) (n : Nat),
      Nat.Proposition.LessThan l m -> Closure.Reflexive Nat.Proposition.LessThan m n -> Nat.Proposition.LessThan l n
  := fun (l : Nat) (m : Nat) (n : Nat) . @Closure.Reflexive.Law.right.absorption _ _ _ l m n.

Example types_all_delivers_precedes_or_equal_to_closure
  : Nat0.Proposition.LessThanOrEqualTo = Closure.Reflexive Nat0.Proposition.LessThan
  := Identity.reflexivity Nat0.Proposition.LessThanOrEqualTo.

Example types_all_delivers_precedes_or_equal_to_total_order
  : Order.Total Nat0.Proposition.LessThanOrEqualTo
  := Closure_Reflexive_total_order.

Example types_all_delivers_precedes_or_equal_to_antisymmetry
  : forall (m : Nat0) (n : Nat0), (m <= n -> n <= m -> m = n)%n0
  := Antisymmetric.antisymmetry.

Example types_all_delivers_ordered_min
  : forall (m : Nat0) (n : Nat0),
      \min m n = \min n m
  := Ordered.Law.minimum.commutativity.

Example types_all_delivers_total_order
  : forall (m : Nat) (n : Nat), (m <= n \/ n <= m)%n
  := Total.totality.

Example types_all_delivers_strict_partial_order
  : forall (n : Nat0), ~ (n < n)%n0
  := Irreflexive.irreflexivity.

Example types_all_delivers_strict_total_order
  : forall (m : Integer) (n : Integer),
      (m < n \/ m = n \/ n < m)%z
  := Trichotomous.trichotomy.

Example types_all_delivers_max_monoid
  : forall (n : Nat0),
      \max Nat0.Zero n = n /\ \max n Nat0.Zero = n
  := Monoid.identity.

Example types_all_delivers_nat_max_monoid
  : forall (n : Nat), \max Nat.One n = n /\ \max n Nat.One = n
  := Monoid.identity.

Example types_all_delivers_division
  : Nat0 \Product Nat0
  := ((Nat0.divide (Nat0.Positive Nat.One) Nat.One)
    \product (Nat0.modulo (Nat0.Positive Nat.One) Nat.One)).

Example types_all_delivers_get
  : Option Bool
  := List.get Nat0.Fast.Zero (List.Cons true List.Nil).

Example types_all_delivers_split_at
  : List Bool \Product List Bool
  := List.split.index 1%nat0_fast (List.Cons true (List.Cons false List.Nil)).

Example types_all_delivers_repeat
  : List Bool
  := List.repeat 1%nat0_fast true.

Example types_all_delivers_list_sum_nat0_fast
  : Nat0.Fast
  := Nat0.Fast.add (List.sum (List.Cons 1%nat0_fast List.Nil)) (List.product (@List.Nil Nat0.Fast)).

Example types_all_delivers_count
  : Nat0.Fast
  := List.count (\identity) (List.Cons true List.Nil).

Example types_all_delivers_sorting
  : forall (l : List Nat0),
      List.Proposition.Sorted (Closure.Reflexive Nat0.Proposition.LessThan) (List.sort.insertion l)
  := List.Law.sorting.insertion.sortedness.

Example types_all_delivers_integer
  : Integer
  := Integer.add (Integer.Negative Nat.One) (Integer.Positive Nat.One).

Example types_all_delivers_integer_operations
  : Integer
  := (Integer.Zero + Integer.Negative Nat.One * Integer.Positive Nat.One)%z.

Example types_all_delivers_integer_order
  : Prop
  := (Integer.Negative Nat.One < Integer.Zero)%z /\ (Integer.Positive Nat.One >= Integer.Zero)%z.

Example types_all_delivers_integer_monoid
  : forall (x : Integer), Integer.add Integer.Zero x = x /\ Integer.add x Integer.Zero = x
  := Monoid.identity.

Example types_all_delivers_integer_mul_monoid
  : forall (x : Integer),
      Integer.mul (Integer.Positive Nat.One) x = x /\ Integer.mul x (Integer.Positive Nat.One) = x
  := Monoid.identity.

Example types_all_delivers_integer_cancellative
  : forall (x : Integer) (y : Integer) (z : Integer),
      (Integer.add x y = Integer.add x z -> y = z)
      /\ (Integer.add x y = Integer.add z y -> x = z)
  := Cancellative.cancellativity.

Example types_all_delivers_integer_total_order
  : forall (m : Integer) (n : Integer), (m <= n \/ n <= m)%z
  := Total.totality.

Example types_all_delivers_integer_embedding
  : Integer
  := (Nat0.Positive Nat.One) \into Integer.

Example types_all_delivers_integer_equal_to
  : Bool
  := ((Integer.Negative Nat.One) == (Integer.negate (Integer.Positive Nat.One))).

Example types_all_delivers_range
  : List Nat0.Fast
  := List.range 1%nat0_fast 2%nat0_fast_decimal.

Example types_all_delivers_range_inclusive
  : List Nat0.Fast
  := List.range.inclusive Nat0.Fast.Zero 1%nat0_fast.

Example types_all_delivers_extrema
  : Option Nat0 \Product Option Nat0
  := ((List.get.maximum (List.Cons Nat0.Zero List.Nil))
    \product (List.get.minimum (List.Cons Nat0.Zero List.Nil))).

Example types_all_delivers_gauss
  : Nat0.Fast.mul 2%nat0_fast_decimal (List.sum (List.range Nat0.Fast.Zero 2%nat0_fast_decimal))
    = Nat0.Fast.mul 1%nat0_fast 2%nat0_fast_decimal
  := List.Law.ranging.sum.closed.form Nat.Fast.Unity.

Example types_all_delivers_divides
  : Prop
  := Nat0.Proposition.Divides (Nat0.Positive Nat.One) Nat0.Zero.

Example types_all_delivers_divides_partial_order
  : forall (m : Nat0) (n : Nat0),
      Nat0.Proposition.Divides m n -> Nat0.Proposition.Divides n m -> m = n
  := Antisymmetric.antisymmetry.

Example types_all_delivers_parity
  : Prop
  := Nat0.Proposition.Even Nat0.Zero /\ Integer.Proposition.Odd (Integer.Negative Nat.One).

Example types_all_delivers_semiring
  : forall (n : Nat0),
      Nat0.mul Nat0.Zero n = Nat0.Zero
      /\ Nat0.mul n Nat0.Zero = Nat0.Zero
  := Annihilative.annihilativity.

Example types_all_delivers_bool_or_and_semiring
  : forall (b1 : Bool) (b2 : Bool) (b3 : Bool),
      b1 \and (b2 \or b3) = (b1 \and b2) \or (b1 \and b3)
      /\ (b2 \or b3) \and b1 = (b2 \and b1) \or (b3 \and b1)
  := Distributive.distributivity.

Example types_all_delivers_bool_or_and_distributive
  : forall (b1 : Bool) (b2 : Bool) (b3 : Bool),
      b1 \or (b2 \and b3) = (b1 \or b2) \and (b1 \or b3)
      /\ (b2 \and b3) \or b1 = (b2 \or b1) \and (b3 \or b1)
  := Distributive.distributivity.

Example types_all_delivers_bool_and_xor_distributive
  : Distributive (A := Bool) (\and) (\xor)
  := _.

Example types_all_delivers_bool_not_homomorphisms
  : Monoid.Homomorphism (\and) true (\or) false (\not)
    /\ Monoid.Homomorphism (\or) false (\and) true (\not)
  := _ \conj _.

Example types_all_delivers_nat0_conical_semiring
  : forall (m : Nat0) (n : Nat0),
      Nat0.add m n = Nat0.Zero -> m = Nat0.Zero /\ n = Nat0.Zero
  := Semi.Ring.Conical.conicality.

Example types_all_delivers_nat0_integral_semiring
  : forall (m : Nat0) (n : Nat0),
      Nat0.mul m n = Nat0.Zero -> m = Nat0.Zero \/ n = Nat0.Zero
  := Semi.Ring.Integral.integrality.

Example types_all_delivers_nat0_fast_conical_semiring
  : forall (m : Nat0.Fast) (n : Nat0.Fast),
      Nat0.Fast.add m n = Nat0.Fast.Zero -> m = Nat0.Fast.Zero /\ n = Nat0.Fast.Zero
  := Semi.Ring.Conical.conicality.

Example types_all_delivers_nat0_fast_integral_semiring
  : forall (m : Nat0.Fast) (n : Nat0.Fast),
      Nat0.Fast.mul m n = Nat0.Fast.Zero -> m = Nat0.Fast.Zero \/ n = Nat0.Fast.Zero
  := Semi.Ring.Integral.integrality.

Example types_all_delivers_bool_or_and_conical_semiring
  : forall (b1 : Bool) (b2 : Bool),
      b1 \or b2 = false -> b1 = false /\ b2 = false
  := Semi.Ring.Conical.conicality.

Example types_all_delivers_bool_or_and_integral_semiring
  : forall (b1 : Bool) (b2 : Bool),
      b1 \and b2 = false -> b1 = false \/ b2 = false
  := Semi.Ring.Integral.integrality.

Example types_all_computes_nat0_tropical_add
  : Tropical.Semi.Ring.add (\min) (Tropical.Semi.Ring.Finite 3%n0) (Tropical.Semi.Ring.Finite 5%n0)
    = Tropical.Semi.Ring.Finite 3%n0
    /\ Tropical.Semi.Ring.add (\min) Tropical.Semi.Ring.Infinity (Tropical.Semi.Ring.Finite 5%n0)
        = Tropical.Semi.Ring.Finite 5%n0
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_all_computes_nat0_tropical_mul
  : Tropical.Semi.Ring.mul Nat0.add (Tropical.Semi.Ring.Finite 3%n0)
    (Tropical.Semi.Ring.Finite 5%n0)
    = Tropical.Semi.Ring.Finite 8%n0
    /\ Tropical.Semi.Ring.mul Nat0.add Tropical.Semi.Ring.Infinity (Tropical.Semi.Ring.Finite 5%n0)
        = Tropical.Semi.Ring.Infinity
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_all_delivers_nat0_tropical_semiring
  : forall (x : Tropical.Semi.Ring Nat0) (y : Tropical.Semi.Ring Nat0)
    (z : Tropical.Semi.Ring Nat0),
      Tropical.Semi.Ring.mul Nat0.add x (Tropical.Semi.Ring.add (\min) y z)
      = Tropical.Semi.Ring.add (\min)
          (Tropical.Semi.Ring.mul Nat0.add x y) (Tropical.Semi.Ring.mul Nat0.add x z)
      /\ Tropical.Semi.Ring.mul Nat0.add (Tropical.Semi.Ring.add (\min) y z) x
          = Tropical.Semi.Ring.add (\min)
              (Tropical.Semi.Ring.mul Nat0.add y x) (Tropical.Semi.Ring.mul Nat0.add z x)
  := Distributive.distributivity.

Example types_all_delivers_nat0_tropical_idempotent_semiring
  : forall (x : Tropical.Semi.Ring Nat0), Tropical.Semi.Ring.add (\min) x x = x
  := Idempotent.idempotence.

Example types_all_delivers_nat0_tropical_conical_semiring
  : forall (x : Tropical.Semi.Ring Nat0) (y : Tropical.Semi.Ring Nat0),
      Tropical.Semi.Ring.add (\min) x y = Tropical.Semi.Ring.Infinity
      -> x = Tropical.Semi.Ring.Infinity /\ y = Tropical.Semi.Ring.Infinity
  := Semi.Ring.Conical.conicality.

Example types_all_delivers_nat0_tropical_integral_semiring
  : forall (x : Tropical.Semi.Ring Nat0) (y : Tropical.Semi.Ring Nat0),
      Tropical.Semi.Ring.mul Nat0.add x y = Tropical.Semi.Ring.Infinity
      -> x = Tropical.Semi.Ring.Infinity \/ y = Tropical.Semi.Ring.Infinity
  := Semi.Ring.Integral.integrality.

Example types_all_delivers_ordered_min_idempotent
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (x : A),
      \min x x = x
  := fun (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) .
      Idempotent.idempotence.

Example types_all_delivers_ordered_max_idempotent
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (x : A),
      \max x x = x
  := fun (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) .
      Idempotent.idempotence.

Example types_all_delivers_ordered_min_semigroup_commutative
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R),
      Semi.Group (@Ordered.min A E R O) /\ Commutative (@Ordered.min A E R O)
  := fun (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) .
      _ \conj _.

Example types_all_delivers_ordered_max_semigroup_commutative
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R),
      Semi.Group (@Ordered.max A E R O) /\ Commutative (@Ordered.max A E R O)
  := fun (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) .
      _ \conj _.

Example types_all_delivers_option_adjoin_ordered_min
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R),
      Monoid.Abelian (Option.adjoin (@Ordered.min A E R O)) None
      /\ Idempotent (Option.adjoin (@Ordered.min A E R O))
  := fun (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) .
      _ \conj _.

Example types_all_delivers_option_adjoin_ordered_max
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R),
      Monoid.Abelian (Option.adjoin (@Ordered.max A E R O)) None
      /\ Idempotent (Option.adjoin (@Ordered.max A E R O))
  := fun (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) .
      _ \conj _.

Example types_all_delivers_option_adjoin_rational_add
  : Monoid.Abelian (Option.adjoin Rational.add) None
  := _.

Example types_all_computes_option_adjoin
  : Option.adjoin (\min) (Some 3%n0) (Some 5%n0) = Some 3%n0
    /\ Option.adjoin (\max) None (Some 5%n0) = Some 5%n0
    /\ Option.adjoin Nat0.add (Some 2%n0) (Some 3%n0) = Some 5%n0
  := (Identity.reflexivity _) \conj ((Identity.reflexivity _) \conj (Identity.reflexivity _)).

Example types_all_delivers_ordered_lattice
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R),
      Lattice (Closure.Reflexive R) (@Ordered.min A E R O) (@Ordered.max A E R O)
  := fun (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) .
      Ordered.Law.lattice.

Example types_all_delivers_menge_ordered_lattice_of_inclusion
  : forall (s : Menge.Ordered Nat) (t : Menge.Ordered Nat),
      (s [= t)%lattice = (s \included_in t)
  := fun (s : Menge.Ordered Nat) (t : Menge.Ordered Nat) .
      Identity.reflexivity (s \included_in t).

Example types_all_delivers_nat0_fast_lattice
  : forall (m : Nat0.Fast) (n : Nat0.Fast), (m [= n)%lattice = (m <= n)%nat0_fast
  := fun (m : Nat0.Fast) (n : Nat0.Fast) . Identity.reflexivity (m <= n)%nat0_fast.

Example types_all_delivers_number_lattices
  : forall (p : Nat) (q : Nat) (b : Nat.Fast) (c : Nat.Fast) (z : Integer) (w : Integer)
      (r : Rational) (s : Rational) (r' : Rational.Fast) (s' : Rational.Fast)
      (x : Bin.Signed) (y : Bin.Signed),
      ((p [= q)%lattice = (p <= q)%n)
      /\ ((b [= c)%lattice = (b <= c)%nat_fast)
      /\ ((z [= w)%lattice = (z <= w)%z)
      /\ ((r [= s)%lattice = (r <= s)%q)
      /\ ((r' [= s')%lattice = (r' <= s')%q_fast)
      /\ ((x [= y)%lattice = (x <= y)%b)
  := fun (p : Nat) (q : Nat) (b : Nat.Fast) (c : Nat.Fast) (z : Integer) (w : Integer)
      (r : Rational) (s : Rational) (r' : Rational.Fast) (s' : Rational.Fast)
      (x : Bin.Signed) (y : Bin.Signed) .
      Identity.reflexivity _ \conj Identity.reflexivity _ \conj Identity.reflexivity _
        \conj Identity.reflexivity _ \conj Identity.reflexivity _ \conj Identity.reflexivity _.

Fail Definition types_all_refuses_lattice_not_declared
  := fun (l : List Nat) (m : List Nat) . (l [= m)%lattice.

Example types_all_delivers_nat0_lattice
  : forall (m : Nat0) (n : Nat0),
      (m [= n)%lattice = (m <= n)%n0 /\ \min m (\max m n) = m
  := fun (m : Nat0) (n : Nat0) .
      (Identity.reflexivity (m <= n)%n0) \conj
        (Lattice.Law.equivalence.antisymmetry (\min m (\max m n)) m
          (Lattice.Law.meeting.absorption m n)).

Example types_all_delivers_nat0_lattice_divisibility
  : forall (a : Nat0) (b : Nat0), Nat0.gcd a (Nat0.lcm a b) = a
  := fun (a : Nat0) (b : Nat0) .
      Lattice.Law.equivalence.antisymmetry (L := Nat0.Law.lattice.divisibility)
        (Nat0.gcd a (Nat0.lcm a b)) a
        (Lattice.Law.meeting.absorption (L := Nat0.Law.lattice.divisibility) a b).

Example types_all_computes_comparison_notations
  : (3 == 3)%n0 = true /\ (2 =/= 3)%n0 = true /\ (2 <=> 3)%n0 = Comparison.Less
    /\ (2 \precedes 3)%n0 = true /\ (3 \precedes_or_equal_to 3)%n0 = true
    /\ (3 \succeeds 2)%n0 = true /\ (2 \succeeds_or_equal_to 3)%n0 = false
    /\ (\max 4 9 2)%n0 = 9%n0 /\ (\min 4 9 2)%n0 = 2%n0 /\ (\max 1 5)%n0 = 5%n0
    /\ (\max) 1%n0 5%n0 = 5%n0 /\ (\precedes) 1%n0 2%n0 = true /\ (==) 1%n0 1%n0 = true
  := Identity.reflexivity _ \conj Identity.reflexivity _ \conj Identity.reflexivity _
      \conj Identity.reflexivity _ \conj Identity.reflexivity _ \conj Identity.reflexivity _
      \conj Identity.reflexivity _ \conj Identity.reflexivity _ \conj Identity.reflexivity _
      \conj Identity.reflexivity _ \conj Identity.reflexivity _ \conj Identity.reflexivity _
      \conj Identity.reflexivity _.

Example types_all_delivers_comparable_inequality_reflection
  : forall (a : Nat0) (b : Nat0), (a =/= b) = true <-> ~ (a = b)
  := Setoid.Decidable.Law.inequality.reflection.

(* [<=>] is one token, and [<=] and the [=>] of a [match] are read as before. *)
Example types_all_delivers_order_beside_compare
  : forall (m : Nat0) (n : Nat0), (m <= n)%n0 -> (m <= n)%n0
  := fun (m : Nat0) (n : Nat0) (h : (m <= n)%n0) . match h with | x => x end.

Example types_all_delivers_ordered_lattice_distributivity
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R),
      Lattice.Distributive (Closure.Reflexive R) (@Ordered.min A E R O) (@Ordered.max A E R O)
  := fun (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) .
      Ordered.Law.lattice.distributivity.

Example types_all_delivers_nat0_min_max_bounded_below_lattice
  : Lattice.Bounded.Below (Closure.Reflexive Nat0.Proposition.LessThan) (\min) (\max) Nat0.Zero
  := _.

Example types_all_delivers_nat0_lattice_bounded_below
  : forall (n : Nat0), \max n Nat0.Zero = n
  := fun (n : Nat0) .
      Lattice.Law.equivalence.antisymmetry (\max n Nat0.Zero) n
        (Lattice.Bounded.Below.Law.joining.right.identity n).

Example types_all_delivers_nat0_lattice_distributivity
  : forall (m : Nat0) (n : Nat0) (k : Nat0),
      \min m (\max n k) = \max (\min m n) (\min m k)
  := fun (m : Nat0) (n : Nat0) (k : Nat0) .
      Lattice.Law.equivalence.antisymmetry (\min m (\max n k))
        (\max (\min m n) (\min m k))
        (Lattice.Distributive.Law.meeting.left.distributivity.over.joining m n k).

Example types_all_delivers_kleene3_lattice_meeting_right_identity
  : forall (v : Kleene3), \min v Kleene3.true = v
  := fun (v : Kleene3) .
      Lattice.Law.equivalence.antisymmetry (\min v Kleene3.true) v
        (Lattice.Bounded.Above.Law.meeting.right.identity v).

Example types_all_delivers_nat0_lattice_divisibility_bounded
  : forall (a : Nat0), Nat0.gcd a 1%n0 = 1%n0 /\ Nat0.lcm a 0%n0 = 0%n0
  := fun (a : Nat0) .
      (Lattice.Law.equivalence.antisymmetry (Nat0.gcd a 1%n0) 1%n0
          (Lattice.Bounded.Below.Law.meeting.right.annihilation
            (B
              := Lattice.Bounded.bounded_below_lattice (T := Nat0.Law.lattice.divisibility.bounded))
              a)) \conj
        (Lattice.Law.equivalence.antisymmetry (Nat0.lcm a 0%n0) 0%n0
          (Lattice.Bounded.Above.Law.joining.right.annihilation
            (B
              := Lattice.Bounded.bounded_above_lattice (T := Nat0.Law.lattice.divisibility.bounded))
              a)).

Example types_all_delivers_nat0_lattice_divisibility_distributive
  : forall (a : Nat0) (b : Nat0) (c : Nat0),
      Nat0.gcd a (Nat0.lcm b c) = Nat0.lcm (Nat0.gcd a b) (Nat0.gcd a c)
      /\ Nat0.lcm a (Nat0.gcd b c) = Nat0.gcd (Nat0.lcm a b) (Nat0.lcm a c)
  := fun (a : Nat0) (b : Nat0) (c : Nat0) .
      (Lattice.Law.equivalence.antisymmetry (Nat0.gcd a (Nat0.lcm b c))
          (Nat0.lcm (Nat0.gcd a b) (Nat0.gcd a c))
          (Lattice.Distributive.Law.meeting.left.distributivity.over.joining
            (D := Nat0.Law.lattice.divisibility.distributive) a b c)) \conj
        (Lattice.Law.equivalence.antisymmetry (Nat0.lcm a (Nat0.gcd b c))
          (Nat0.gcd (Nat0.lcm a b) (Nat0.lcm a c))
          (Lattice.Distributive.Law.joining.left.distributivity.over.meeting
            (D := Nat0.Law.lattice.divisibility.distributive) a b c)).

Example types_all_delivers_nat_min_idempotent
  : forall (n : Nat), \min n n = n
  := Idempotent.idempotence.

Example types_all_delivers_nat0_max_idempotent
  : forall (n : Nat0), \max n n = n
  := Idempotent.idempotence.

Example types_all_delivers_nat_fast_min_idempotent
  : forall (p : Nat.Fast), \min p p = p
  := Idempotent.idempotence.

Example types_all_delivers_nat0_fast_max_idempotent
  : forall (n : Nat0.Fast), \max n n = n
  := Idempotent.idempotence.

Example types_all_delivers_integer_min_idempotent
  : forall (x : Integer), \min x x = x
  := Idempotent.idempotence.

Example types_all_delivers_bool_and_idempotent
  : forall (b : Bool), b \and b = b
  := Idempotent.idempotence.

Example types_all_delivers_bool_or_idempotent
  : forall (b : Bool), b \or b = b
  := Idempotent.idempotence.

Example types_all_delivers_nat0_fast_and_idempotent
  : forall (n : Nat0.Fast), Nat0.Fast.and n n = n
  := Idempotent.idempotence.

Example types_all_delivers_nat0_fast_or_idempotent
  : forall (n : Nat0.Fast), Nat0.Fast.or n n = n
  := Idempotent.idempotence.

Example types_all_delivers_kleene3_strong_and_idempotent
  : forall (v : Kleene3), Kleene3.Strong.and v v = v
  := Idempotent.idempotence.

Example types_all_delivers_kleene3_strong_or_idempotent
  : forall (v : Kleene3), Kleene3.Strong.or v v = v
  := Idempotent.idempotence.

Example types_all_delivers_kleene3_weak_and_idempotent
  : forall (v : Kleene3), Kleene3.Weak.and v v = v
  := Idempotent.idempotence.

Example types_all_delivers_kleene3_weak_or_idempotent
  : forall (v : Kleene3), Kleene3.Weak.or v v = v
  := Idempotent.idempotence.

Example types_all_computes_kleene3_strong_all
  : Kleene3.Strong.all (Kleene3.true :: Kleene3.unknown :: Kleene3.false :: [])%list
    = Kleene3.false
  := Identity.reflexivity _.

Example types_all_computes_kleene3_weak_all
  : Kleene3.Weak.all (Kleene3.true :: Kleene3.unknown :: Kleene3.false :: [])%list
    = Kleene3.unknown
  := Identity.reflexivity _.

Example types_all_computes_kleene3_strong_any
  : Kleene3.Strong.any (Kleene3.false :: Kleene3.unknown :: Kleene3.true :: [])%list
    = Kleene3.true
  := Identity.reflexivity _.

Example types_all_computes_kleene3_weak_any
  : Kleene3.Weak.any (Kleene3.false :: Kleene3.unknown :: Kleene3.true :: [])%list
    = Kleene3.unknown
  := Identity.reflexivity _.

Example types_all_delivers_kleene3_strong_all_distributivity_over_concatenation
  : forall (l1 : List Kleene3) (l2 : List Kleene3),
      Kleene3.Strong.all (l1 ++ l2)%list
      = Kleene3.Strong.and (Kleene3.Strong.all l1) (Kleene3.Strong.all l2)
  := Kleene3.Strong.Law.all.distributivity.over.concatenation.

Example types_all_delivers_kleene3_strong_all_truth_specification
  : forall (l : List Kleene3),
      Kleene3.Strong.all l = Kleene3.true <-> List.Proposition.All (fun (v : Kleene3) . v = Kleene3.true) l
  := Kleene3.Strong.Law.all.truth.specification.

Example types_all_delivers_kleene3_strong_all_falsity_specification
  : forall (l : List Kleene3),
      Kleene3.Strong.all l = Kleene3.false <-> List.Proposition.Any (fun (v : Kleene3) . v = Kleene3.false) l
  := Kleene3.Strong.Law.all.falsity.specification.

Example types_all_delivers_kleene3_weak_all_unknown_specification
  : forall (l : List Kleene3),
      Kleene3.Weak.all l = Kleene3.unknown
      <-> List.Proposition.Any (fun (v : Kleene3) . v = Kleene3.unknown) l
  := Kleene3.Weak.Law.all.unknown.specification.

Example types_all_delivers_kleene3_strong_any_truth_specification
  : forall (l : List Kleene3),
      Kleene3.Strong.any l = Kleene3.true <-> List.Proposition.Any (fun (v : Kleene3) . v = Kleene3.true) l
  := Kleene3.Strong.Law.any.truth.specification.

Example types_all_delivers_kleene3_weak_any_unknown_specification
  : forall (l : List Kleene3),
      Kleene3.Weak.any l = Kleene3.unknown
      <-> List.Proposition.Any (fun (v : Kleene3) . v = Kleene3.unknown) l
  := Kleene3.Weak.Law.any.unknown.specification.

Example types_all_delivers_kleene3_weak_any_de_morgan
  : forall (l : List Kleene3),
      Kleene3.not (Kleene3.Weak.any l) = Kleene3.Weak.all (List.map Kleene3.not l)
  := Kleene3.Weak.Law.any.De.Morgan.

Example types_all_delivers_kleene3_strong_all_conversion
  : forall (l : List Bool),
      (List.fold.left.map (\and) true (\identity) l) \into Kleene3
      = Kleene3.Strong.all (List.map (\into Kleene3) l)
  := Kleene3.Strong.Law.all.conversion.

Example types_all_delivers_kleene3_weak_all_information_monotonicity
  : forall (X : Type) (f : X -> Kleene3) (g : X -> Kleene3) (l : List X),
      List.Proposition.All (fun (x : X) . (f x [= g x)%k3) l
      -> (Kleene3.Weak.all (List.map f l) [= Kleene3.Weak.all (List.map g l))%k3
  := @Kleene3.Weak.Law.all.information.monotonicity.

Example types_all_computes_power_nat
  : Power.nat (\max) 5%n 3%n = 3%n
  := Identity.reflexivity _.

Example types_all_computes_power_nat0
  : Power.nat0 Nat0.add Nat0.Zero 3%n0 4%n0 = 12%n0
  := Identity.reflexivity _.

Example types_all_computes_power_nat_fast
  : Power.nat.fast Nat.Fast.mul 10%nat_fast_decimal 2%nat_fast_decimal = 1024%nat_fast_decimal
  := Identity.reflexivity _.

Example types_all_computes_power_nat0_fast
  : Power.nat0.fast Nat0.Fast.add Nat0.Fast.Zero 1000000%nat0_fast_decimal 3%nat0_fast_decimal
    = 3000000%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_all_delivers_power_nat0_exponent_addition
  : forall (x : Nat0) (a : Nat0) (b : Nat0),
      Nat0.mul (Power.nat0 Nat0.mul (Nat0.Positive Nat.One) a x)
              (Power.nat0 Nat0.mul (Nat0.Positive Nat.One) b x)
      = Power.nat0 Nat0.mul (Nat0.Positive Nat.One) (a + b)%n0 x
  := Power.Law.nat0.exponent.addition.

Example types_all_delivers_power_nat0_exponent_multiplication
  : forall (x : Nat0) (a : Nat0) (b : Nat0),
      Power.nat0 Nat0.add Nat0.Zero b (Power.nat0 Nat0.add Nat0.Zero a x)
      = Power.nat0 Nat0.add Nat0.Zero (a * b)%n0 x
  := Power.Law.nat0.exponent.multiplication.

Example types_all_delivers_power_nat0_identity
  : forall (k : Nat0), Power.nat0 (\and) true k true = true
  := Power.Law.nat0.identity.

Example types_all_delivers_power_nat0_distributivity
  : forall (x : Nat0) (y : Nat0) (a : Nat0),
      Power.nat0 Nat0.add Nat0.Zero a (Nat0.add x y)
      = Nat0.add (Power.nat0 Nat0.add Nat0.Zero a x) (Power.nat0 Nat0.add Nat0.Zero a y)
  := Power.Law.nat0.distributivity.

Example types_all_delivers_power_nat0_idempotence
  : forall (x : Bool) (a : Nat0), ~ (a = Nat0.Zero) -> Power.nat0 (\or) false a x = x
  := Power.Law.nat0.idempotence.

Example types_all_delivers_power_nat0_repeating
  : forall (x : Nat0) (a : Nat0),
      Power.nat0 Nat0.add Nat0.Zero a x
      = List.fold.right Nat0.add Nat0.Zero (List.repeat (a \into Nat0.Fast) x)
  := Power.Law.nat0.repeating.

Example types_all_delivers_power_nat_fast_conversion
  : forall (x : Nat) (k : Nat.Fast), Power.nat.fast Nat.add k x
    = Power.nat Nat.add (k \into Nat) x
  := Power.Law.nat.fast.conversion.

Example types_all_delivers_power_nat0_fast_conversion
  : forall (x : Nat0) (k : Nat0.Fast),
      Power.nat0.fast Nat0.add Nat0.Zero k x
        = Power.nat0 Nat0.add Nat0.Zero (k \into Nat0) x
  := Power.Law.nat0.fast.conversion.

Example types_all_delivers_power_nat_specialization
  : forall (m : Nat) (k : Nat), Power.nat Nat.mul k m = Nat.power m k
  := Power.Law.nat.specialization.

Example types_all_delivers_power_nat0_specialization
  : forall (m : Nat0) (k : Nat0), Power.nat0 Nat0.mul (Nat0.Positive Nat.One) k m = Nat0.power m k
  := Power.Law.nat0.specialization.

Example types_all_delivers_power_nat_fast_specialization
  : forall (m : Nat.Fast) (k : Nat.Fast), Power.nat.fast Nat.Fast.mul k m = Nat.Fast.power m k
  := Power.Law.nat.fast.specialization.

Example types_all_delivers_power_nat0_fast_specialization
  : forall (m : Nat0.Fast) (k : Nat0.Fast), Power.nat0.fast Nat0.Fast.mul
    (Nat0.Fast.Positive Nat.Fast.Unity) k m
    = Nat0.Fast.power m k
  := Power.Law.nat0.fast.specialization.

Example types_all_delivers_power_nat0_support
  : forall (x : Bool) (a : Nat0),
      Power.nat0 (\or) false a x
      = Power.nat0 (\or) false (Support.indicator Nat0.Zero (Nat0.Positive Nat.One) a) x
  := Power.Law.nat0.support.

Example types_all_delivers_power_nat_fast_idempotence
  : forall (x : Bool) (k : Nat.Fast), Power.nat.fast (\or) k x = x
  := Power.Law.nat.fast.idempotence.

Example types_all_delivers_power_nat0_fast_idempotence
  : forall (x : Bool) (a : Nat0.Fast), ~ (a = Nat0.Fast.Zero) -> Power.nat0.fast (\or) false a x = x
  := Power.Law.nat0.fast.idempotence.

Example types_all_delivers_power_nat0_fast_support
  : forall (x : Bool) (a : Nat0.Fast),
      Power.nat0.fast (\or) false a x
      = Power.nat0.fast (\or) false
        (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) a) x
  := Power.Law.nat0.fast.support.

Example types_all_computes_support_test
  : Support.test Nat0.Zero 7%n0 = true
  := Identity.reflexivity _.

Example types_all_computes_support_indicator
  : Support.indicator Nat0.Zero 1%n0 7%n0 = 1%n0
  := Identity.reflexivity _.

Example types_all_computes_support_complement_indicator
  : Support.complement.indicator false true true = false
  := Identity.reflexivity _.

Example types_all_delivers_support_testing_reflection
  : forall (x : Nat0), Support.test Nat0.Zero x = true <-> ~ (x = Nat0.Zero)
  := Support.Law.testing.reflection Nat0.Zero.

Example types_all_delivers_support_testing_refutation
  : forall (x : Nat0), Support.test Nat0.Zero x = false <-> x = Nat0.Zero
  := Support.Law.testing.refutation Nat0.Zero.

Example types_all_delivers_support_testing_homomorphism
  : ~ (Nat0.Positive Nat.One = Nat0.Zero)
    -> Semi.Ring.Homomorphism Nat0.add Nat0.Zero Nat0.mul (Nat0.Positive Nat.One)
        (\or) false (\and) true (Support.test Nat0.Zero)
  := Support.Law.testing.homomorphism.

Example types_all_delivers_support_indicator_specification
  : forall (x : Nat0),
      Support.indicator Nat0.Zero (Nat0.Positive Nat.One) x = Nat0.Zero <-> x = Nat0.Zero
  := Support.Law.indicator.specification.

Example types_all_delivers_support_indicator_idempotence
  : forall (x : Nat0),
      Support.indicator Nat0.Zero (Nat0.Positive Nat.One)
        (Support.indicator Nat0.Zero (Nat0.Positive Nat.One) x)
      = Support.indicator Nat0.Zero (Nat0.Positive Nat.One) x
      /\ Nat0.mul (Support.indicator Nat0.Zero (Nat0.Positive Nat.One) x)
          (Support.indicator Nat0.Zero (Nat0.Positive Nat.One) x)
          = Support.indicator Nat0.Zero (Nat0.Positive Nat.One) x
  := Support.Law.indicator.idempotence.

Example types_all_delivers_support_indicator_complementarity
  : forall (b : Bool),
      (Support.indicator false true b) \or (Support.complement.indicator false true b) = true
      /\ (Support.indicator false true b) \and (Support.complement.indicator false true b)
          = false
  := Support.Law.indicator.complementarity.

(* The support of the sum is the sum of the supports: [Support.test] is a
 * homomorphism, and [mapping.homomorphism] carries it through [sum].
 *)
Example types_all_delivers_map_avl_annotated_mapping_homomorphism
  : ~ (Nat0.Positive Nat.One = Nat0.Zero) ->
    forall (m : Map.Avl Nat0 Nat0),
      Map.Avl.Annotated.sum (\or) false (Map.Avl.Annotated.map (Support.test Nat0.Zero) m)
      = Support.test Nat0.Zero (Map.Avl.Annotated.sum Nat0.add Nat0.Zero m)
  := fun (n : ~ (Nat0.Positive Nat.One = Nat0.Zero)) (m : Map.Avl Nat0 Nat0) .
      Map.Avl.Annotated.Law.mapping.homomorphism (Support.test Nat0.Zero) m
        (Support.Law.testing.homomorphism n).

Example types_all_delivers_group
  : forall (x : Integer),
      Integer.add (Integer.negate x) x = Integer.Zero
      /\ Integer.add x (Integer.negate x) = Integer.Zero
  := Group.inverse.

Example types_all_delivers_ring
  : forall (x : Integer) (y : Integer) (z : Integer),
      Integer.mul x (Integer.add y z) = Integer.add (Integer.mul x y) (Integer.mul x z)
      /\ Integer.mul (Integer.add y z) x = Integer.add (Integer.mul y x) (Integer.mul z x)
  := Distributive.distributivity.

Example types_all_delivers_rational_fast_ordered
  : forall (x : Rational.Fast) (y : Rational.Fast),
      (x <=> y) = Comparison.transpose (y <=> x)
  := Ordered.Law.comparison.antisymmetry.

Example types_all_delivers_rational_fast_add_monoid
  : forall (x : Rational.Fast),
      Rational.Fast.add Rational.Fast.Zero x = x /\ Rational.Fast.add x Rational.Fast.Zero = x
  := Monoid.identity.

Example types_all_delivers_rational_fast_add_commutative
  : forall (x : Rational.Fast) (y : Rational.Fast), Rational.Fast.add x y = Rational.Fast.add y x
  := Commutative.commutativity.

Example types_all_delivers_rational_fast_mul_monoid
  : forall (x : Rational.Fast),
      Rational.Fast.mul Rational.Fast.One x = x /\ Rational.Fast.mul x Rational.Fast.One = x
  := Monoid.identity.

Example types_all_delivers_rational_fast_mul_commutative
  : forall (x : Rational.Fast) (y : Rational.Fast), Rational.Fast.mul x y = Rational.Fast.mul y x
  := Commutative.commutativity.

Example types_all_delivers_rational_fast_add_group
  : forall (x : Rational.Fast),
      Rational.Fast.add (Rational.Fast.negate x) x = Rational.Fast.Zero
      /\ Rational.Fast.add x (Rational.Fast.negate x) = Rational.Fast.Zero
  := Group.inverse.

Example types_all_delivers_rational_fast_add_abelian_group
  : Commutative Rational.Fast.add
  := Group.Abelian.commutativity.

Example types_all_delivers_rational_fast_ring
  : forall (x : Rational.Fast) (y : Rational.Fast) (z : Rational.Fast),
      Rational.Fast.mul x (Rational.Fast.add y z)
      = Rational.Fast.add (Rational.Fast.mul x y) (Rational.Fast.mul x z)
      /\ Rational.Fast.mul (Rational.Fast.add y z) x
          = Rational.Fast.add (Rational.Fast.mul y x) (Rational.Fast.mul z x)
  := Distributive.distributivity.

Example types_all_delivers_semiring_from_ring
  : forall (x : Integer),
      Integer.mul Integer.Zero x = Integer.Zero
      /\ Integer.mul x Integer.Zero = Integer.Zero
  := Annihilative.annihilativity.

Example types_all_delivers_ring_negation
  : forall (x : Integer) (y : Integer),
      Integer.mul (Integer.negate x) y = Integer.negate (Integer.mul x y)
  := Ring.Law.multiplication.left.negation.

Example types_all_delivers_boolean_ring
  : forall (b1 : Bool) (b2 : Bool) (b3 : Bool),
      b1 \and (b2 \xor b3) = (b1 \and b2) \xor (b1 \and b3)
      /\ (b2 \xor b3) \and b1 = (b2 \and b1) \xor (b3 \and b1)
  := Distributive.distributivity.

Example types_all_delivers_mul_cancellative
  : forall (x : Nat) (y : Nat) (z : Nat),
      (Nat.mul x y = Nat.mul x z -> y = z) /\ (Nat.mul x y = Nat.mul z y -> x = z)
  := Cancellative.cancellativity.

Example types_all_delivers_functor_identity
  : forall (F : Type -> Type) (t : Functor F) (A : Type) (x : F A),
      Functor.map (\identity) x = x
  := fun (F : Type -> Type) (t : Functor F) . Functor.identity.

Example types_all_delivers_functor_composition
  : forall (F : Type -> Type) (t : Functor F)
      (A : Type) (B : Type) (C : Type) (f : A -> B) (g : B -> C) (x : F A),
      Functor.map g (Functor.map f x) = Functor.map (g \compose f) x
  := fun (F : Type -> Type) (t : Functor F) . Functor.composition.

Example types_all_delivers_bifunctor_identity
  : forall (F : Type -> Type -> Type) (t : Bifunctor F) (A : Type) (B : Type) (x : F A B),
      Bifunctor.map (\identity) (\identity) x = x
  := fun (F : Type -> Type -> Type) (t : Bifunctor F) . Bifunctor.identity.

Example types_all_delivers_bifunctor_composition
  : forall (F : Type -> Type -> Type) (t : Bifunctor F)
      (A : Type) (B : Type) (C : Type) (D : Type) (E : Type) (G : Type)
      (f1 : A -> C) (f2 : B -> D) (g1 : C -> E) (g2 : D -> G) (x : F A B),
      Bifunctor.map g1 g2 (Bifunctor.map f1 f2 x)
      = Bifunctor.map (g1 \compose f1) (g2 \compose f2) x
  := fun (F : Type -> Type -> Type) (t : Bifunctor F) . Bifunctor.composition.

Example types_all_delivers_monad_identity
  : forall (F : Type -> Type) (t : Monad F) (A : Type) (B : Type) (a : A) (f : A -> F B)
      (m : F A),
      Monad.bind (Applicative.pure a) f = f a /\ Monad.bind m (fun (x : A) . Applicative.pure x) = m
  := fun (F : Type -> Type) (t : Monad F) . Monad.identity.

Example types_all_delivers_monad_associativity
  : forall (F : Type -> Type) (t : Monad F)
      (A : Type) (B : Type) (C : Type) (m : F A) (f : A -> F B) (g : B -> F C),
      Monad.bind (Monad.bind m f) g = Monad.bind m (fun (a : A) . Monad.bind (f a) g)
  := fun (F : Type -> Type) (t : Monad F) . Monad.associativity.

Example types_all_delivers_monad_application
  : forall (F : Type -> Type) (t : Monad F) (A : Type) (B : Type) (fs : F (A -> B)) (xs : F A),
      Applicative.ap fs xs
      = Monad.bind fs (fun (f : A -> B) . Monad.bind xs ((\pure) \compose f))
  := fun (F : Type -> Type) (t : Monad F) . Monad.application.

Example types_all_delivers_applicative_identity
  : forall (F : Type -> Type) (t : Applicative F) (A : Type) (x : F A),
      Applicative.ap (Applicative.pure (\identity)) x = x
  := fun (F : Type -> Type) (t : Applicative F) . Applicative.identity.

Example types_all_delivers_applicative_composition
  : forall (F : Type -> Type) (t : Applicative F) (A : Type) (B : Type) (C : Type)
      (u : F (B -> C)) (v : F (A -> B)) (w : F A),
      Applicative.ap
        (Applicative.ap
          (Applicative.ap (Applicative.pure (\compose)) u) v)
        w
      = Applicative.ap u (Applicative.ap v w)
  := fun (F : Type -> Type) (t : Applicative F) . Applicative.composition.

Example types_all_delivers_applicative_homomorphism
  : forall (F : Type -> Type) (t : Applicative F) (A : Type) (B : Type) (f : A -> B) (a : A),
      Applicative.ap (Applicative.pure f) (Applicative.pure a) = Applicative.pure (F := F) (f a)
  := fun (F : Type -> Type) (t : Applicative F) . Applicative.homomorphism.

Example types_all_delivers_applicative_interchange
  : forall (F : Type -> Type) (t : Applicative F) (A : Type) (B : Type) (u : F (A -> B)) (a : A),
      Applicative.ap u (Applicative.pure a)
      = Applicative.ap (Applicative.pure (fun (f : A -> B) . f a)) u
  := fun (F : Type -> Type) (t : Applicative F) . Applicative.interchange.

Example types_all_delivers_applicative_mapping
  : forall (F : Type -> Type) (t : Applicative F) (A : Type) (B : Type) (f : A -> B) (x : F A),
      Functor.map f x = Applicative.ap (Applicative.pure f) x
  := fun (F : Type -> Type) (t : Applicative F) . Applicative.mapping.

Example types_all_delivers_functor_extensionality
  : forall (F : Type -> Type) (t : Functor F) (A : Type) (B : Type) (f : A -> B) (g : A -> B)
      (x : F A),
      (forall (a : A), f a = g a) -> Functor.map f x = Functor.map g x
  := fun (F : Type -> Type) (t : Functor F) . Functor.extensionality.

Example types_all_delivers_functor_mapping_identity
  : forall (F : Type -> Type) (t : Functor F) (A : Type) (f : A -> A) (x : F A),
      (forall (a : A), f a = a) -> Functor.map f x = x
  := @Functor.Law.mapping.identity.

Example types_all_delivers_functor_mapping_composition
  : forall (F : Type -> Type) (t : Functor F) (A : Type) (B : Type) (C : Type) (f : A -> B)
      (g : B -> C) (h : A -> C) (x : F A),
      (forall (a : A), h a = g (f a)) -> Functor.map g (Functor.map f x) = Functor.map h x
  := @Functor.Law.mapping.composition.

Example types_all_delivers_functor_mapping_involution
  : forall (F : Type -> Type) (t : Functor F) (A : Type) (f : A -> A) (x : F A),
      (forall (a : A), f (f a) = a) -> Functor.map f (Functor.map f x) = x
  := @Functor.Law.mapping.involution.

Example types_all_delivers_applicative_mapping_homomorphism
  : forall (F : Type -> Type) (t : Applicative F) (A : Type) (B : Type) (f : A -> B) (a : A),
      Functor.map f (Applicative.pure (F := F) a) = Applicative.pure (f a)
  := @Applicative.Law.mapping.homomorphism.

Example types_all_delivers_applicative_mapping_interchange
  : forall (F : Type -> Type) (t : Applicative F) (A : Type) (B : Type) (u : F (A -> B)) (a : A),
      Applicative.ap u (Applicative.pure a) = Functor.map (fun (f : A -> B) . f a) u
  := @Applicative.Law.mapping.interchange.

Example types_all_delivers_applicative_application_naturality
  : forall (F : Type -> Type) (t : Applicative F) (A : Type) (B : Type) (C : Type) (g : B -> C)
      (u : F (A -> B)) (v : F A),
      Functor.map g (Applicative.ap u v)
      = Applicative.ap (Functor.map ((\compose) g) u) v
  := @Applicative.Law.application.naturality.

Example types_all_delivers_monad_binding_left_identity
  : forall (F : Type -> Type) (t : Monad F) (A : Type) (B : Type) (a : A) (f : A -> F B),
      Monad.bind (Applicative.pure a) f = f a
  := @Monad.Law.binding.left.identity.

Example types_all_delivers_monad_binding_right_identity
  : forall (F : Type -> Type) (t : Monad F) (A : Type) (m : F A),
      Monad.bind m (fun (a : A) . Applicative.pure a) = m
  := @Monad.Law.binding.right.identity.

Example types_all_delivers_monad_binding_mapping
  : forall (F : Type -> Type) (t : Monad F) (A : Type) (B : Type) (f : A -> B) (m : F A),
      Functor.map f m = Monad.bind m ((\pure) \compose f)
  := @Monad.Law.binding.mapping.

Example types_all_delivers_bifunctor_mapping_left_composition
  : forall (F : Type -> Type -> Type) (t : Bifunctor F) (A : Type) (B : Type) (C : Type)
      (D : Type) (f : A -> B) (g : B -> C) (x : F A D),
      Bifunctor.map g (\identity) (Bifunctor.map f (\identity) x)
      = Bifunctor.map (g \compose f) (\identity) x
  := @Bifunctor.Law.mapping.left.composition.

Example types_all_delivers_bifunctor_mapping_right_composition
  : forall (F : Type -> Type -> Type) (t : Bifunctor F) (A : Type) (B : Type) (C : Type)
      (D : Type) (f : B -> C) (g : C -> D) (x : F A B),
      Bifunctor.map (\identity) g (Bifunctor.map (\identity) f x)
      = Bifunctor.map (\identity) (g \compose f) x
  := @Bifunctor.Law.mapping.right.composition.

Example types_all_delivers_bifunctor_mapping_commutation
  : forall (F : Type -> Type -> Type) (t : Bifunctor F) (A : Type) (B : Type) (C : Type)
      (D : Type) (f : A -> C) (g : B -> D) (x : F A B),
      Bifunctor.map f (\identity) (Bifunctor.map (\identity) g x)
      = Bifunctor.map (\identity) g (Bifunctor.map f (\identity) x)
  := @Bifunctor.Law.mapping.commutation.

Example types_all_delivers_ordered_transitivity
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (l : A) (m : A)
    (n : A),
      R l m -> R m n -> R l n
  := fun (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) .
      Ordered.transitivity.

Example types_all_delivers_ordered_comparison_specification
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (m : A) (n : A),
      ((m <=> n) = Comparison.Less <-> R m n) /\ ((m <=> n) = Comparison.Equal <-> m = n)
  := fun (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) .
      Ordered.Law.comparison.specification.

Example types_all_delivers_ordered_antisymmetry
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) (m : A) (n : A),
      (m <=> n) = Comparison.transpose (n <=> m)
  := fun (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R) .
      Ordered.Law.comparison.antisymmetry.

Example types_all_delivers_ordered_strict_transposition
  : forall (m : Nat) (n : Nat),
      (m \succeeds n) = (n \precedes m)
  := Ordered.Law.order.strict.transposition.

Example types_all_delivers_ordered_transposition
  : forall (m : Nat) (n : Nat),
      (m \succeeds_or_equal_to n) = (n \precedes_or_equal_to m)
  := Ordered.Law.order.transposition.

Example types_all_computes_ordered_succeeds
  : ((Nat0.Positive (Nat.Successor Nat.One)) \succeeds (Nat0.Positive Nat.One)) = true
  := Identity.reflexivity _.

Example types_all_computes_ordered_succeeds_refusal
  : (Nat0.Zero \succeeds Nat0.Zero) = false
  := Identity.reflexivity _.

Example types_all_computes_ordered_succeeds_or_equal_to
  : (Nat0.Zero \succeeds_or_equal_to Nat0.Zero) = true
  := Identity.reflexivity _.

Example types_all_computes_ordered_succeeds_or_equal_to_refusal
  : (Nat0.Zero \succeeds_or_equal_to (Nat0.Positive Nat.One)) = false
  := Identity.reflexivity _.

Example types_all_delivers_nat_tests
  : forall (m : Nat) (n : Nat),
      (m \succeeds n) = (n \precedes m)
      /\ (m \succeeds_or_equal_to n) = (n \precedes_or_equal_to m)
  := fun (m : Nat) (n : Nat) .
      (Ordered.Law.order.strict.transposition m n) \conj (Ordered.Law.order.transposition m n).

Example types_all_delivers_nat0_tests
  : forall (m : Nat0) (n : Nat0),
      (m \succeeds n) = (n \precedes m)
      /\ (m \succeeds_or_equal_to n) = (n \precedes_or_equal_to m)
  := fun (m : Nat0) (n : Nat0) .
      (Ordered.Law.order.strict.transposition m n) \conj (Ordered.Law.order.transposition m n).

Example types_all_delivers_integer_tests
  : forall (m : Integer) (n : Integer),
      (m \succeeds n) = (n \precedes m)
      /\ (m \succeeds_or_equal_to n) = (n \precedes_or_equal_to m)
  := fun (m : Integer) (n : Integer) .
      (Ordered.Law.order.strict.transposition m n) \conj (Ordered.Law.order.transposition m n).

Example types_all_delivers_rational_tests
  : forall (m : Rational) (n : Rational),
      (m \succeeds n) = (n \precedes m)
      /\ (m \succeeds_or_equal_to n) = (n \precedes_or_equal_to m)
  := fun (m : Rational) (n : Rational) .
      (Ordered.Law.order.strict.transposition m n) \conj (Ordered.Law.order.transposition m n).

Example types_all_delivers_nat_fast_tests
  : forall (m : Nat.Fast) (n : Nat.Fast),
      (m \succeeds n) = (n \precedes m)
      /\ (m \succeeds_or_equal_to n) = (n \precedes_or_equal_to m)
  := fun (m : Nat.Fast) (n : Nat.Fast) .
      (Ordered.Law.order.strict.transposition m n) \conj (Ordered.Law.order.transposition m n).

Example types_all_delivers_nat0_fast_tests
  : forall (m : Nat0.Fast) (n : Nat0.Fast),
      (m \succeeds n) = (n \precedes m)
      /\ (m \succeeds_or_equal_to n) = (n \precedes_or_equal_to m)
  := fun (m : Nat0.Fast) (n : Nat0.Fast) .
      (Ordered.Law.order.strict.transposition m n) \conj (Ordered.Law.order.transposition m n).

Example types_all_delivers_bin_signed_tests
  : forall (m : Bin.Signed) (n : Bin.Signed),
      (m \succeeds n) = (n \precedes m)
      /\ (m \succeeds_or_equal_to n) = (n \precedes_or_equal_to m)
  := fun (m : Bin.Signed) (n : Bin.Signed) .
      (Ordered.Law.order.strict.transposition m n) \conj (Ordered.Law.order.transposition m n).

Example types_all_delivers_kleene3_tests
  : forall (m : Kleene3) (n : Kleene3),
      (m \succeeds n) = (n \precedes m)
      /\ (m \succeeds_or_equal_to n) = (n \precedes_or_equal_to m)
  := fun (m : Kleene3) (n : Kleene3) .
      (Ordered.Law.order.strict.transposition m n) \conj (Ordered.Law.order.transposition m n).

Example types_all_delivers_rational_equal_to_min_max
  : forall (m : Rational) (n : Rational),
      ((m == n) = true <-> m = n)
      /\ \min m n = \min n m /\ \max m n = \max n m
  := fun (m : Rational) (n : Rational) .
      (Setoid.Decidable.reflection m n) \conj
        ((Ordered.Law.minimum.commutativity m n) \conj (Ordered.Law.maximum.commutativity m n)).

Example types_all_delivers_kleene3_equal_to_min_max
  : forall (m : Kleene3) (n : Kleene3),
      ((m == n) = true <-> m = n)
      /\ \min m n = \min n m /\ \max m n = \max n m
  := fun (m : Kleene3) (n : Kleene3) .
      (Setoid.Decidable.reflection m n) \conj
        ((Ordered.Law.minimum.commutativity m n) \conj (Ordered.Law.maximum.commutativity m n)).

Example types_all_delivers_comparable_reflection
  : forall (A : Type) (C : Comparable A) (a : A) (b : A),
      (a == b) = true <-> a = b
  := fun (A : Type) (C : Comparable A) .
      Setoid.Decidable.reflection.

Example types_all_delivers_comparable_equality_reflexivity
  : forall (A : Type) (C : Comparable A) (a : A),
      (a == a) = true
  := fun (A : Type) (C : Comparable A) .
      Setoid.Decidable.Law.equality.reflexivity.

Example types_all_delivers_comparable_equality_refutation
  : forall (A : Type) (C : Comparable A) (a : A) (b : A),
      (a == b) = false <-> ~ (a = b)
  := fun (A : Type) (C : Comparable A) .
      Setoid.Decidable.Law.equality.refutation.

Example types_all_delivers_comparable_equality_symmetry
  : forall (A : Type) (C : Comparable A) (a : A) (b : A),
      (a == b) = (b == a)
  := fun (A : Type) (C : Comparable A) .
      Setoid.Decidable.Law.equality.symmetry.

Example types_all_delivers_bool_and_truth_specification
  : forall (b1 : Bool) (b2 : Bool), b1 \and b2 = true <-> b1 = true /\ b2 = true
  := Bool.Law.and.truth.specification.

Example types_all_delivers_list_equality_local_reflection
  : forall (A : Type) (tester : A -> A -> Bool) (l : List A),
      List.Proposition.All (fun (a : A) . forall (b : A), tester a b = true <-> a = b) l ->
      forall (m : List A), List.equal_to tester l m = true <-> l = m
  := @List.Law.equality.local.reflection.

Example types_all_delivers_product_equality_local_reflection
  : forall (A : Type) (B : Type) (tester : (A -> A -> Bool) \Product (B -> B -> Bool))
      (p : A \Product B),
      (forall (a : A),
        \pi_1 tester (\pi_1 p) a = true <-> \pi_1 p = a) ->
      (forall (b : B),
        \pi_2 tester (\pi_2 p) b = true <-> \pi_2 p = b) ->
      forall (q : A \Product B), Product.equal_to tester p q = true <-> p = q
  := @Product.Law.equality.local.reflection.

Example types_all_computes_equal_of_two_numbers
  : (Nat0.Zero == Nat0.Zero) = true
  := Identity.reflexivity _.

Example types_all_computes_equal_of_two_distinct_numbers
  : (Nat0.Zero == (Nat0.Positive Nat.One)) = false
  := Identity.reflexivity _.

Example types_all_computes_equal_of_two_lists
  : ((true :: false :: [])%list == (true :: false :: [])%list) = true
  := Identity.reflexivity _.

Example types_all_computes_equal_of_two_lists_of_lists
  : (((true :: [])%list :: [])%list == ((false :: [])%list :: [])%list) = false
  := Identity.reflexivity _.

Example types_all_computes_equal_of_two_pairs
  : ((true \product Nat0.Zero) == (true \product Nat0.Zero)) = true
  := Identity.reflexivity _.

Example types_all_computes_equal_of_two_options
  : ((Some true) == None) = false
  := Identity.reflexivity _.

Example types_all_delivers_bool_comparable
  : forall (a : Bool) (b : Bool),
      ((a == b) = true <-> a = b) /\ ((a == b) = false <-> ~ (a = b))
  := fun (a : Bool) (b : Bool) .
      (Setoid.Decidable.reflection a b) \conj (Setoid.Decidable.Law.equality.refutation a b).

Example types_all_delivers_comparison_comparable
  : forall (a : Comparison) (b : Comparison),
      ((a == b) = true <-> a = b)
      /\ ((a == b) = false <-> ~ (a = b))
  := fun (a : Comparison) (b : Comparison) .
      (Setoid.Decidable.reflection a b) \conj (Setoid.Decidable.Law.equality.refutation a b).

Example types_all_delivers_unit_comparable
  : forall (a : Unit) (b : Unit),
      ((a == b) = true <-> a = b) /\ ((a == b) = false <-> ~ (a = b))
  := fun (a : Unit) (b : Unit) .
      (Setoid.Decidable.reflection a b) \conj (Setoid.Decidable.Law.equality.refutation a b).

Example types_all_delivers_empty_comparable
  : forall (a : Void) (b : Void),
      ((a == b) = true <-> a = b) /\ ((a == b) = false <-> ~ (a = b))
  := fun (a : Void) (b : Void) .
      (Setoid.Decidable.reflection a b) \conj (Setoid.Decidable.Law.equality.refutation a b).

Example types_all_delivers_nat_comparable
  : forall (a : Nat) (b : Nat),
      ((a == b) = true <-> a = b) /\ ((a == b) = false <-> ~ (a = b))
  := fun (a : Nat) (b : Nat) .
      (Setoid.Decidable.reflection a b) \conj (Setoid.Decidable.Law.equality.refutation a b).

Example types_all_delivers_nat0_comparable
  : forall (a : Nat0) (b : Nat0),
      ((a == b) = true <-> a = b) /\ ((a == b) = false <-> ~ (a = b))
  := fun (a : Nat0) (b : Nat0) .
      (Setoid.Decidable.reflection a b) \conj (Setoid.Decidable.Law.equality.refutation a b).

Example types_all_delivers_integer_comparable
  : forall (a : Integer) (b : Integer),
      ((a == b) = true <-> a = b) /\ ((a == b) = false <-> ~ (a = b))
  := fun (a : Integer) (b : Integer) .
      (Setoid.Decidable.reflection a b) \conj (Setoid.Decidable.Law.equality.refutation a b).

Example types_all_delivers_rational_comparable
  : forall (a : Rational) (b : Rational),
      ((a == b) = true <-> a = b) /\ ((a == b) = false <-> ~ (a = b))
  := fun (a : Rational) (b : Rational) .
      (Setoid.Decidable.reflection a b) \conj (Setoid.Decidable.Law.equality.refutation a b).

Example types_all_delivers_nat_fast_comparable
  : forall (a : Nat.Fast) (b : Nat.Fast),
      ((a == b) = true <-> a = b) /\ ((a == b) = false <-> ~ (a = b))
  := fun (a : Nat.Fast) (b : Nat.Fast) .
      (Setoid.Decidable.reflection a b) \conj (Setoid.Decidable.Law.equality.refutation a b).

Example types_all_delivers_nat0_fast_comparable
  : forall (a : Nat0.Fast) (b : Nat0.Fast),
      ((a == b) = true <-> a = b) /\ ((a == b) = false <-> ~ (a = b))
  := fun (a : Nat0.Fast) (b : Nat0.Fast) .
      (Setoid.Decidable.reflection a b) \conj (Setoid.Decidable.Law.equality.refutation a b).

Example types_all_delivers_bin_signed_comparable
  : forall (a : Bin.Signed) (b : Bin.Signed),
      ((a == b) = true <-> a = b) /\ ((a == b) = false <-> ~ (a = b))
  := fun (a : Bin.Signed) (b : Bin.Signed) .
      (Setoid.Decidable.reflection a b) \conj (Setoid.Decidable.Law.equality.refutation a b).

Example types_all_delivers_kleene3_comparable
  : forall (a : Kleene3) (b : Kleene3),
      ((a == b) = true <-> a = b) /\ ((a == b) = false <-> ~ (a = b))
  := fun (a : Kleene3) (b : Kleene3) .
      (Setoid.Decidable.reflection a b) \conj (Setoid.Decidable.Law.equality.refutation a b).

Example types_all_delivers_list_comparable
  : forall (A : Type) (C : Comparable A)
      (a : List A) (b : List A),
      ((a == b) = true <-> a = b) /\ ((a == b) = false <-> ~ (a = b))
  := fun (A : Type) (C : Comparable A)
      (a : List A) (b : List A) .
      (Setoid.Decidable.reflection a b) \conj (Setoid.Decidable.Law.equality.refutation a b).

Example types_all_computes_well_founded_recursion_on_the_length
  : @WF.recursion _ _ (fun (_ : List Nat) . Nat0)
      (WF.induced.preservation (<)%n0
        (fun (m : List Nat) . (List.length m) \into Nat0)
        Nat0_less_than_well_founded)
      (fun (l : List Nat)
        (recurse
          : forall (y : List Nat),
              Induced (<)%n0 (fun (m : List Nat) . (List.length m) \into Nat0) y l
              -> Nat0) .
        match l as l0
          return
            (forall (y : List Nat),
              Induced (<)%n0 (fun (m : List Nat) . (List.length m) \into Nat0) y l0
              -> Nat0)
            -> Nat0
        with
        | []%list =>
            fun (_ : forall (y : List Nat),
                  Induced (<)%n0 (fun (m : List Nat) . (List.length m) \into Nat0)
                    y []%list
                  -> Nat0) .
              0%n0
        | (c :: l')%list =>
            fun (r : forall (y : List Nat),
                  Induced (<)%n0 (fun (m : List Nat) . (List.length m) \into Nat0)
                    y (c :: l')%list
                  -> Nat0) .
              Nat0.increment
                (r l'
                  (Induced.introduction (Identity.Leibniz
                    (fun (n : Nat0.Fast) .
                      ((List.length l') \into Nat0 < n \into Nat0)%n0)
                    (Identity.symmetry (List.Law.length.case.recurrence c l'))
                    (Identity.Leibniz
                      (fun (n : Nat0) . ((List.length l') \into Nat0 < n)%n0)
                      (Identity.symmetry (Nat0.Fast.Law.conversion.incrementation (List.length l')))
                      (Nat0.Law.incrementation.order.extensivity
                        ((List.length l') \into Nat0))))))
        end recurse)
      (Nat.One :: Nat.One :: Nat.One :: [])%list
    = 3%n0
  := Identity.reflexivity _.

Example types_all_delivers_sigma_induction
  : forall (A : Type) (B : A -> Type) (P : Sigma A B -> Prop),
      (forall (a : A) (b : B a), P (Sigma.introduction a b)) ->
      forall (s : Sigma A B), P s
  := Sigma.induction.

Example types_all_delivers_sigma_introduction_injectivity
  : forall (A : Type) (B : A -> Type) (a1 : A) (b1 : B a1) (a2 : A) (b2 : B a2),
      Sigma.introduction a1 b1 = Sigma.introduction a2 b2 -> a1 = a2
  := fun (A : Type) (B : A -> Type) (a1 : A) (b1 : B a1) (a2 : A) (b2 : B a2) .
      @Sigma.Law.injectivity A B a1 b1 a2 b2.

Example types_all_delivers_sigma_introduction_surjectivity
  : forall (A : Type) (B : A -> Type) (s : Sigma A B),
      s = Sigma.introduction (Sigma.witness s) (Sigma.evidence s)
  := fun (A : Type) (B : A -> Type) . @Sigma.Law.surjectivity A B.

Example types_all_computes_sigma_witness
  : Sigma.witness
      (@Sigma.introduction Nat0 (fun (n : Nat0) . n = n) 3%n0 (Identity.reflexivity _))
    = 3%n0
  := Identity.reflexivity _.

Example types_all_delivers_list_plus_comparable
  : forall (A : Type) (C : Comparable A)
      (a : List+ A) (b : List+ A),
      ((a == b) = true <-> a = b)
      /\ ((a == b) = false <-> ~ (a = b))
  := fun (A : Type) (C : Comparable A)
      (a : List+ A) (b : List+ A) .
      (Setoid.Decidable.reflection a b) \conj (Setoid.Decidable.Law.equality.refutation a b).

Example types_all_delivers_list_fixed_comparable
  : forall (n : Nat0) (A : Type) (C : Comparable A) (x : List.Fixed n A) (y : List.Fixed n A),
      (x == y) = true <-> x = y
  := fun (n : Nat0) (A : Type) (C : Comparable A) (x : List.Fixed n A) (y : List.Fixed n A) .
      Setoid.Decidable.reflection x y.

Example types_all_delivers_list_heterogeneous_comparable
  : List.Heterogeneous (Nat0 :: Bool :: [])%list
    -> List.Heterogeneous (Nat0 :: Bool :: [])%list -> Bool
  := (==).

Example types_all_delivers_option_comparable
  : forall (A : Type) (C : Comparable A)
      (a : Option A) (b : Option A),
      ((a == b) = true <-> a = b) /\ ((a == b) = false <-> ~ (a = b))
  := fun (A : Type) (C : Comparable A)
      (a : Option A) (b : Option A) .
      (Setoid.Decidable.reflection a b) \conj (Setoid.Decidable.Law.equality.refutation a b).

Example types_all_delivers_tree_binary_comparable
  : forall (A : Type) (C : Comparable A)
      (a : Tree.Binary A) (b : Tree.Binary A),
      ((a == b) = true <-> a = b)
      /\ ((a == b) = false <-> ~ (a = b))
  := fun (A : Type) (C : Comparable A)
      (a : Tree.Binary A) (b : Tree.Binary A) .
      (Setoid.Decidable.reflection a b) \conj (Setoid.Decidable.Law.equality.refutation a b).

Example types_all_delivers_tree_avl_comparable
  : forall (A : Type) (C : Comparable A)
      (a : Tree.Avl A) (b : Tree.Avl A),
      ((a == b) = true <-> a = b) /\ ((a == b) = false <-> ~ (a = b))
  := fun (A : Type) (C : Comparable A)
      (a : Tree.Avl A) (b : Tree.Avl A) .
      (Setoid.Decidable.reflection a b) \conj (Setoid.Decidable.Law.equality.refutation a b).

Example types_all_delivers_menge_ordered_comparable
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R)
      (a : Menge.Ordered A) (b : Menge.Ordered A),
      ((a == b) = true <-> a = b)
      /\ ((a == b) = false <-> ~ (a = b))
  := fun (A : Type) (E : Comparable A) (R : A -> A -> Prop) (O : Ordered R)
      (a : Menge.Ordered A) (b : Menge.Ordered A) .
      (Setoid.Decidable.reflection a b) \conj (Setoid.Decidable.Law.equality.refutation a b).

(* A map's [==] decides [Map.Avl.Proposition.Equivalent], not [=]: two trees of one
 * mapping are two values.
 *)
Example types_all_delivers_map_avl_setoid_decidable
  : forall (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (V : Type)
      (CV : Comparable V)
      (a : Map.Avl K V) (b : Map.Avl K V),
      ((a == b) = true <-> Map.Avl.Proposition.Equivalent a b)
      /\ ((a == b) = false <-> ~ (Map.Avl.Proposition.Equivalent a b))
  := fun (K : Type) (E : Comparable K) (R : K -> K -> Prop) (O : Ordered R) (V : Type)
      (CV : Comparable V)
      (a : Map.Avl K V) (b : Map.Avl K V) .
      (Setoid.Decidable.reflection a b) \conj (Setoid.Decidable.Law.equality.refutation a b).

Example types_all_computes_map_avl_equal
  : ((Map.Avl.insert (2%n0 \product true) (Map.Avl.insert (1%n0 \product false) Map.Avl.empty)) ==
      (Map.Avl.insert (2%n0 \product true) (Map.Avl.insert (1%n0 \product false) Map.Avl.empty)))
    = true
    /\ ((Map.Avl.insert (2%n0 \product true) (Map.Avl.insert (1%n0 \product false) Map.Avl.empty))
      ==
        (Map.Avl.insert (2%n0 \product false) (Map.Avl.insert (1%n0 \product false) Map.Avl.empty)))
        = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_all_delivers_product_comparable
  : forall (A : Type) (B : Type)
      (CA : Comparable A) (CB : Comparable B)
      (a : A \Product B) (b : A \Product B),
      ((a == b) = true <-> a = b) /\ ((a == b) = false <-> ~ (a = b))
  := fun (A : Type) (B : Type)
      (CA : Comparable A) (CB : Comparable B)
      (a : A \Product B) (b : A \Product B) .
      (Setoid.Decidable.reflection a b) \conj (Setoid.Decidable.Law.equality.refutation a b).

Example types_all_delivers_coproduct_comparable
  : forall (A : Type) (B : Type)
      (CA : Comparable A) (CB : Comparable B)
      (a : Coproduct A B) (b : Coproduct A B),
      ((a == b) = true <-> a = b)
      /\ ((a == b) = false <-> ~ (a = b))
  := fun (A : Type) (B : Type)
      (CA : Comparable A) (CB : Comparable B)
      (a : Coproduct A B) (b : Coproduct A B) .
      (Setoid.Decidable.reflection a b) \conj (Setoid.Decidable.Law.equality.refutation a b).

Example types_all_delivers_numeral_decimal_digits_induction
  : forall (P : Literal.DEC.Unsigned -> Prop),
      P Literal.DEC.Unsigned.End ->
      (forall (d : Literal.DEC.Unsigned), P d -> P (Literal.DEC.Unsigned.Zero d)) ->
      (forall (d : Literal.DEC.Unsigned), P d -> P (Literal.DEC.Unsigned.One d)) ->
      (forall (d : Literal.DEC.Unsigned), P d -> P (Literal.DEC.Unsigned.Two d)) ->
      (forall (d : Literal.DEC.Unsigned), P d -> P (Literal.DEC.Unsigned.Three d)) ->
      (forall (d : Literal.DEC.Unsigned), P d -> P (Literal.DEC.Unsigned.Four d)) ->
      (forall (d : Literal.DEC.Unsigned), P d -> P (Literal.DEC.Unsigned.Five d)) ->
      (forall (d : Literal.DEC.Unsigned), P d -> P (Literal.DEC.Unsigned.Six d)) ->
      (forall (d : Literal.DEC.Unsigned), P d -> P (Literal.DEC.Unsigned.Seven d)) ->
      (forall (d : Literal.DEC.Unsigned), P d -> P (Literal.DEC.Unsigned.Eight d)) ->
      (forall (d : Literal.DEC.Unsigned), P d -> P (Literal.DEC.Unsigned.Nine d)) ->
      (forall (d : Literal.DEC.Unsigned), P d)
  := Literal.DEC.Unsigned.induction.

Example types_all_delivers_numeral_hexadecimal_digits_equality_reflection
  : forall (d1 : Literal.HEX.Unsigned) (d2 : Literal.HEX.Unsigned),
      Literal.HEX.Unsigned.equal_to d1 d2 = true <-> d1 = d2
  := Literal.HEX.Unsigned.Law.equality.reflection.

Example types_all_computes_numeral_equal_of_one_number
  : ((Nat0.Fast.represent.numeral 111%nat0_fast) ==
    (Nat0.Fast.represent.numeral 111%nat0_fast))
    = true
  := Identity.reflexivity _.

Example types_all_computes_numeral_equal_of_two_spellings
  : ((Literal.DEC.Unsigned.Zero
        (Literal.DEC.Unsigned.Zero
          (Literal.DEC.Unsigned.Seven Literal.DEC.Unsigned.End))) ==
      (Literal.DEC.Unsigned.Seven Literal.DEC.Unsigned.End))
    = false
  := Identity.reflexivity _.

Example types_all_delivers_numeral_decimal_digits_comparable
  : forall (a : Literal.DEC.Unsigned) (b : Literal.DEC.Unsigned),
      ((a == b) = true <-> a = b)
      /\ ((a == b) = false <-> ~ (a = b))
  := fun (a : Literal.DEC.Unsigned) (b : Literal.DEC.Unsigned) .
      (Setoid.Decidable.reflection a b) \conj (Setoid.Decidable.Law.equality.refutation a b).

Example types_all_delivers_numeral_decimal_signed_comparable
  : forall (a : Literal.DEC.Signed) (b : Literal.DEC.Signed),
      ((a == b) = true <-> a = b)
      /\ ((a == b) = false <-> ~ (a = b))
  := fun (a : Literal.DEC.Signed) (b : Literal.DEC.Signed) .
      (Setoid.Decidable.reflection a b) \conj (Setoid.Decidable.Law.equality.refutation a b).

Example types_all_delivers_numeral_decimal_fractional_comparable
  : forall (a : Literal.DEC.Fractional) (b : Literal.DEC.Fractional),
      ((a == b) = true <-> a = b)
      /\ ((a == b) = false <-> ~ (a = b))
  := fun (a : Literal.DEC.Fractional) (b : Literal.DEC.Fractional) .
      (Setoid.Decidable.reflection a b) \conj (Setoid.Decidable.Law.equality.refutation a b).

Example types_all_delivers_numeral_hexadecimal_digits_comparable
  : forall (a : Literal.HEX.Unsigned) (b : Literal.HEX.Unsigned),
      ((a == b) = true <-> a = b)
      /\ ((a == b) = false <-> ~ (a = b))
  := fun (a : Literal.HEX.Unsigned) (b : Literal.HEX.Unsigned) .
      (Setoid.Decidable.reflection a b) \conj (Setoid.Decidable.Law.equality.refutation a b).

Example types_all_delivers_numeral_hexadecimal_signed_comparable
  : forall (a : Literal.HEX.Signed) (b : Literal.HEX.Signed),
      ((a == b) = true <-> a = b)
      /\ ((a == b) = false <-> ~ (a = b))
  := fun (a : Literal.HEX.Signed) (b : Literal.HEX.Signed) .
      (Setoid.Decidable.reflection a b) \conj (Setoid.Decidable.Law.equality.refutation a b).

Example types_all_delivers_numeral_hexadecimal_fractional_comparable
  : forall (a : Literal.HEX.Fractional) (b : Literal.HEX.Fractional),
      ((a == b) = true <-> a = b)
      /\ ((a == b) = false <-> ~ (a = b))
  := fun (a : Literal.HEX.Fractional) (b : Literal.HEX.Fractional) .
      (Setoid.Decidable.reflection a b) \conj (Setoid.Decidable.Law.equality.refutation a b).

Example types_all_delivers_numeral_unsigned_comparable
  : forall (a : Literal.Unsigned) (b : Literal.Unsigned),
      ((a == b) = true <-> a = b)
      /\ ((a == b) = false <-> ~ (a = b))
  := fun (a : Literal.Unsigned) (b : Literal.Unsigned) .
      (Setoid.Decidable.reflection a b) \conj (Setoid.Decidable.Law.equality.refutation a b).

Example types_all_delivers_numeral_signed_comparable
  : forall (a : Literal.Signed) (b : Literal.Signed),
      ((a == b) = true <-> a = b)
      /\ ((a == b) = false <-> ~ (a = b))
  := fun (a : Literal.Signed) (b : Literal.Signed) .
      (Setoid.Decidable.reflection a b) \conj (Setoid.Decidable.Law.equality.refutation a b).

Example types_all_delivers_numeral_fractional_comparable
  : forall (a : Literal.Fractional) (b : Literal.Fractional),
      ((a == b) = true <-> a = b)
      /\ ((a == b) = false <-> ~ (a = b))
  := fun (a : Literal.Fractional) (b : Literal.Fractional) .
      (Setoid.Decidable.reflection a b) \conj (Setoid.Decidable.Law.equality.refutation a b).

Example types_all_delivers_map_avl_annotated_coincident_setoid
  : forall (zero : Nat0) (m1 : Map.Avl Nat0 Nat0) (m2 : Map.Avl Nat0 Nat0),
      Map.Avl.Annotated.Proposition.Coincident zero m1 m2 -> Map.Avl.Annotated.Proposition.Coincident zero m2 m1
  := fun (zero : Nat0) (m1 : Map.Avl Nat0 Nat0) (m2 : Map.Avl Nat0 Nat0) .
      Symmetric.symmetry m1 m2.

Example types_all_computes_extended_compare_negative_infinity
  : (<=>) -inf (Finite 0%n0) = Comparison.Less
  := Identity.reflexivity _.

Example types_all_computes_extended_compare_positive_infinity
  : (<=>) (Finite 3%n0) +inf = Comparison.Less
  := Identity.reflexivity _.

Example types_all_computes_extended_compare_infinities
  : (<=>) (+inf : Extended Nat0) -inf = Comparison.Greater
  := Identity.reflexivity _.

Example types_all_computes_extended_compare_finite
  : ((Finite 5%n0) <=> (Finite 2%n0)) = Comparison.Greater
  := Identity.reflexivity _.

Example types_all_delivers_extended_order_strict_reflection
  : forall (p : Extended Nat0) (q : Extended Nat0),
      Extended.precedes p q = true <-> Extended.Proposition.Precedes Nat0.Proposition.LessThan p q
  := Extended.Law.order.strict.reflection.

Example types_all_delivers_extended_order_strict_irreflexivity
  : forall (p : Extended Nat0), ~ (Extended.Proposition.Precedes Nat0.Proposition.LessThan p p)
  := Extended.Law.order.strict.irreflexivity.

Example types_all_delivers_extended_order_strict_transitivity
  : forall (p : Extended Nat0) (q : Extended Nat0) (r : Extended Nat0),
      Extended.Proposition.Precedes Nat0.Proposition.LessThan p q -> Extended.Proposition.Precedes Nat0.Proposition.LessThan q r
      -> Extended.Proposition.Precedes Nat0.Proposition.LessThan p r
  := Extended.Law.order.strict.transitivity.

Example types_all_delivers_extended_order_strict_trichotomy
  : forall (p : Extended Nat0) (q : Extended Nat0),
      Extended.Proposition.Precedes Nat0.Proposition.LessThan p q \/ p = q \/ Extended.Proposition.Precedes Nat0.Proposition.LessThan q p
  := Extended.Law.order.strict.trichotomy.

Example types_all_delivers_extended_ordered
  : forall (p : Extended Nat0), (p <=> p) = Comparison.Equal
  := Ordered.Law.comparison.reflexivity.

Example types_all_delivers_extended_finite_injectivity
  : forall (a : Nat0) (b : Nat0), Finite a = Finite b -> a = b
  := fun (a : Nat0) (b : Nat0) (e : Finite a = Finite b) . Extended.Law.finite.injectivity e.

Example types_all_delivers_extended_order_embedding
  : forall (a : Nat0) (b : Nat0),
      Extended.Proposition.Precedes Nat0.Proposition.LessThan (Finite a) (Finite b) <-> Nat0.Proposition.LessThan a b
  := Extended.Law.order.embedding Nat0.Proposition.LessThan.

Example types_all_delivers_extended_order_bottom
  : forall (e : Extended Nat0), Closure.Reflexive (Extended.Proposition.Precedes Nat0.Proposition.LessThan) -inf e
  := Extended.Law.order.bottom Nat0.Proposition.LessThan.

Example types_all_delivers_extended_order_top
  : forall (e : Extended Nat0), Closure.Reflexive (Extended.Proposition.Precedes Nat0.Proposition.LessThan) e +inf
  := Extended.Law.order.top Nat0.Proposition.LessThan.

Example types_all_delivers_extended_minimum_annihilativity
  : forall (e : Extended Nat0), (\min) -inf e = -inf /\ (\min) e -inf = -inf
  := Annihilative.annihilativity.

Example types_all_delivers_extended_maximum_annihilativity
  : forall (e : Extended Nat0), (\max) +inf e = +inf /\ (\max) e +inf = +inf
  := Annihilative.annihilativity.

Example types_all_delivers_lattice_absorptive
  : forall (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A),
      Lattice le meet join -> Order.Partial le -> Absorptive meet join
  := fun (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (l : Lattice le meet join) (p : Order.Partial le) . _.

Example types_all_delivers_nat0_min_max_absorptivity
  : forall (m : Nat0) (n : Nat0),
      \min m (\max m n) = m /\ \max m (\min m n) = m
  := Absorptive.absorptivity.

Example types_all_delivers_kleene3_strong_absorptivity
  : forall (v1 : Kleene3) (v2 : Kleene3),
      Kleene3.Strong.and v1 (Kleene3.Strong.or v1 v2) = v1
      /\ Kleene3.Strong.or v1 (Kleene3.Strong.and v1 v2) = v1
  := Absorptive.absorptivity.

Example types_all_delivers_kleene3_strong_all_case_base
  : Kleene3.Strong.all List.Nil = Kleene3.true
  := Kleene3.Strong.Law.all.case.base.

Example types_all_delivers_kleene3_strong_all_case_recurrence
  : forall (v : Kleene3) (l : List Kleene3),
      Kleene3.Strong.all (List.Cons v l) = (v \and Kleene3.Strong.all l)%k3_strong
  := Kleene3.Strong.Law.all.case.recurrence.

Example types_all_delivers_kleene3_strong_any_case_base
  : Kleene3.Strong.any List.Nil = Kleene3.false
  := Kleene3.Strong.Law.any.case.base.

Example types_all_delivers_kleene3_strong_any_case_recurrence
  : forall (v : Kleene3) (l : List Kleene3),
      Kleene3.Strong.any (List.Cons v l) = (v \or Kleene3.Strong.any l)%k3_strong
  := Kleene3.Strong.Law.any.case.recurrence.

Example types_all_delivers_kleene3_weak_all_case_base
  : Kleene3.Weak.all List.Nil = Kleene3.true
  := Kleene3.Weak.Law.all.case.base.

Example types_all_delivers_kleene3_weak_all_case_recurrence
  : forall (v : Kleene3) (l : List Kleene3),
      Kleene3.Weak.all (List.Cons v l) = (v \and Kleene3.Weak.all l)%k3_weak
  := Kleene3.Weak.Law.all.case.recurrence.

Example types_all_delivers_kleene3_weak_any_case_base
  : Kleene3.Weak.any List.Nil = Kleene3.false
  := Kleene3.Weak.Law.any.case.base.

Example types_all_delivers_kleene3_weak_any_case_recurrence
  : forall (v : Kleene3) (l : List Kleene3),
      Kleene3.Weak.any (List.Cons v l) = (v \or Kleene3.Weak.any l)%k3_weak
  := Kleene3.Weak.Law.any.case.recurrence.

Example types_all_delivers_extended_min_abelian_monoid
  : Monoid.Abelian (Ordered.min (A := Extended Nat0)) +inf
  := _.

Example types_all_delivers_extended_max_abelian_monoid
  : Monoid.Abelian (Ordered.max (A := Extended Nat0)) -inf
  := _.

Example types_all_delivers_extended_min_idempotent
  : Idempotent (Ordered.min (A := Extended Nat0))
  := _.

Example types_all_delivers_extended_min_max_distributive_lattice
  : Lattice.Distributive
      (Closure.Reflexive (Extended.Proposition.Precedes Nat0.Proposition.LessThan))
      (Ordered.min (A := Extended Nat0)) (Ordered.max (A := Extended Nat0))
  := _.

Example types_all_delivers_extended_min_max_bounded_lattice
  : Lattice.Bounded
      (Closure.Reflexive (Extended.Proposition.Precedes Nat0.Proposition.LessThan))
      (Ordered.min (A := Extended Nat0)) (Ordered.max (A := Extended Nat0))
      -inf +inf
  := _.

Example types_all_computes_extended_minimum
  : (\min) +inf (Finite 3%n0) = Finite 3%n0
  := Identity.reflexivity _.

Example types_all_delivers_extended_equality_reflection
  : forall (p : Extended Nat0) (q : Extended Nat0),
      Extended.equal_to (==) p q = true <-> p = q
  := Extended.Law.equality.reflection.

Example types_all_computes_extended_map
  : Extended.map (fun (n : Nat0) . (n + 1)%n0) (Finite 2%n0) = Finite 3%n0
  := Identity.reflexivity _.

Example types_all_computes_list_hash
  : Hash.digest Hasher.Polynomial (1%n0 :: 2%n0 :: [])%list = 3418550939315663610%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_all_computes_list_hash_octet
  : Hash.digest Hasher.Polynomial.Octet (1%n0 :: 2%n0 :: [])%list = 1000226000670%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_all_delivers_rational_field
  : Field Rational.add Rational.Zero Rational.negate Rational.mul Rational.One Rational.reciprocal
  := _.

Example types_all_delivers_rational_fast_field
  : Field Rational.Fast.add Rational.Fast.Zero Rational.Fast.negate
      Rational.Fast.mul Rational.Fast.One Rational.Fast.reciprocal
  := _.

Example types_all_delivers_rational_integral_semiring
  : Semi.Ring.Integral Rational.add Rational.Zero Rational.mul Rational.One
  := _.

Example types_all_delivers_bool_or_and_semifield
  : Semi.Field (\or) false (\and) true (\identity)
  := _.

Example types_all_delivers_integer_tropical_semifield
  : Semi.Field (Tropical.Semi.Ring.add (\min)) Tropical.Semi.Ring.Infinity
      (Tropical.Semi.Ring.mul Integer.add) (Tropical.Semi.Ring.Finite Integer.Zero)
      (Tropical.Semi.Ring.inverse Integer.negate)
  := _.

Example types_all_computes_rational_reciprocal
  : Rational.reciprocal (Rational.make 2%z 3%n) = Rational.make 3%z 2%n
    /\ Rational.reciprocal Rational.Zero = Rational.Zero
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_all_delivers_list_length_homomorphism
  : forall (A : Type) (l : List A) (m : List A),
      List.length (List.concat l m) = Nat0.Fast.add (List.length l) (List.length m)
  := fun (A : Type) . Semi.Group.Homomorphism.preservation.

Example types_all_computes_list_hash_mersenne
  : Hash.digest Hasher.Polynomial.Mersenne (1%n0 :: 2%n0 :: [])%list
    = 2273206794279108291%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_all_computes_integer_hash
  : Hash.digest Hasher.Polynomial (-3)%z = Hash.digest Hasher.Polynomial (true \product 3%n0)
  := Identity.reflexivity _.

Example types_all_computes_kleene3_hash
  : Hash.digest Hasher.Polynomial Kleene3.unknown = Hash.digest Hasher.Polynomial Comparison.Equal
  := Identity.reflexivity _.

Example types_all_computes_extended_hash
  : Hash.digest Hasher.Polynomial (Finite 3%n0)
    = Hash.digest Hasher.Polynomial (Comparison.Equal \product 3%n0)
  := Identity.reflexivity _.

Example types_all_computes_list_plus_hash
  : Hash.digest Hasher.Polynomial (1%n0 :: [2%n0])%list_plus
    = Hash.digest Hasher.Polynomial (1%n0 :: 2%n0 :: [])%list
  := Identity.reflexivity _.

Example types_all_delivers_rational_hash
  : forall (x : Rational),
      Hash.digest Hasher.Polynomial x
      = Hash.digest Hasher.Polynomial (Rational.numerator x \product Rational.denominator x)
  := fun (x : Rational) . Identity.reflexivity _.

Example types_all_computes_tree_binary_hash
  : Hash.digest Hasher.Polynomial (Tree.Binary.Leaf (A := Nat0))
    = Hash.digest Hasher.Polynomial false
  := Identity.reflexivity _.

Example types_all_delivers_the_type_words
  : (\Nat = Nat) /\ (\Nat0 = Nat0) /\ (\Nat.Fast = Nat.Fast) /\ (\Nat0.Fast = Nat0.Fast)
    /\ (\Integer = Integer) /\ (\Rational = Rational) /\ (\Rational.Fast = Rational.Fast)
    /\ (\Void = Void) /\ (\Unit = Unit) /\ (\Bool = Bool)
    /\ (forall (A : Type) (R : A -> A -> Prop), \Setoid.Decidable R = Setoid.Decidable R)
    /\ (Nat0 \Assignment Bool = Assignment Nat0 Bool)
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _)
       \conj (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _)
       \conj (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _)
       \conj (Identity.reflexivity _)
       \conj (fun (A : Type) (R : A -> A -> Prop) . Identity.reflexivity _)
       \conj (Identity.reflexivity _).

Example types_all_computes_assignment_word
  : Assignment.key (1%n0 \assignment true) = 1%n0
  := Identity.reflexivity _.

Example types_all_delivers_type_sections
  : forall (A : Type) (B : Type) (I : A \Into B) (J : B \Into A),
      ((\Product) A B = (A \Product B)) /\ ((\Coproduct) A B = (A \Coproduct B))
      /\ ((\Assignment) A B = (A \Assignment B)) /\ ((\Into) A B = (A \Into B))
      /\ ((\Isomorphic) A B = (A \Isomorphic B))
  := fun (A : Type) (B : Type) (I : A \Into B) (J : B \Into A) .
       Identity.reflexivity _ \conj Identity.reflexivity _ \conj Identity.reflexivity _
       \conj Identity.reflexivity _ \conj Identity.reflexivity _.

Example types_all_delivers_arithmetic_sections
  : forall (m : Nat0) (n : Nat0) (p : Nat),
      ((+) m n = m + n) /\ ((-) m n = m - n) /\ (( * ) m n = m * n) /\ ((/.) m p = m /. p)
      /\ ((%.) m p = m %. p) /\ ((^) m n = m ^ n) /\ ((\assignment) m n = (m \assignment n))
  := fun (m : Nat0) (n : Nat0) (p : Nat) .
       Identity.reflexivity _ \conj Identity.reflexivity _ \conj Identity.reflexivity _
       \conj Identity.reflexivity _ \conj Identity.reflexivity _ \conj Identity.reflexivity _
       \conj Identity.reflexivity _.

Example types_all_delivers_order_sections
  : forall (m : Nat0) (n : Nat0),
      ((<)%n0 m n = (m < n)%n0) /\ ((>)%n0 m n = (m > n)%n0)
      /\ ((<=)%n0 m n = (m <= n)%n0) /\ ((>=)%n0 m n = (m >= n)%n0)
      /\ (([=)%lattice m n = (m [= n)%lattice) /\ (([[)%lattice m n = (m [[ n)%lattice)
  := fun (m : Nat0) (n : Nat0) .
       Identity.reflexivity _ \conj Identity.reflexivity _ \conj Identity.reflexivity _
       \conj Identity.reflexivity _ \conj Identity.reflexivity _ \conj Identity.reflexivity _.

Example types_all_delivers_kleene3_weak_sections
  : forall (v : Kleene3) (w : Kleene3),
      ((\and)%k3_weak v w = (v \and w)%k3_weak) /\ ((\or)%k3_weak v w = (v \or w)%k3_weak)
      /\ ((\implies)%k3_weak v w = (v \implies w)%k3_weak)
      /\ (([=)%k3_weak v w = (v [= w)%k3_weak)
  := fun (v : Kleene3) (w : Kleene3) .
       Identity.reflexivity _ \conj Identity.reflexivity _ \conj Identity.reflexivity _
       \conj Identity.reflexivity _.

Example types_all_delivers_set_sections
  : forall (s : Menge.Ordered Nat0) (t : Menge.Ordered Nat0),
      ((\union)%menge_ordered s t = (s \union t)%menge_ordered)
      /\ ((++)%menge_ordered s t = (s ++ t)%menge_ordered)
      /\ ((\intersection)%menge_ordered s t = (s \intersection t)%menge_ordered)
      /\ (( ** )%menge_ordered s t = (s ** t)%menge_ordered)
      /\ ((\difference)%menge_ordered s t = (s \difference t)%menge_ordered)
      /\ ((--)%menge_ordered s t = (s -- t)%menge_ordered)
  := fun (s : Menge.Ordered Nat0) (t : Menge.Ordered Nat0) .
       Identity.reflexivity _ \conj Identity.reflexivity _ \conj Identity.reflexivity _
       \conj Identity.reflexivity _ \conj Identity.reflexivity _ \conj Identity.reflexivity _.
