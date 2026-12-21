(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* [Relation.Lattice] names the class and its notation, which the umbrella does
 * not export; the [Bool] instance under guard comes from the umbrella.
 *)
From Principia Require Import Algebra.Commutative.
From Principia Require Import Relation.Lattice.
From Principia Require Import Types.Base.All.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Implies.
From Principia Require Import Types.Typeclass.Into.
From Principia Require Import Types.Typeclass.Nand.
From Principia Require Import Types.Typeclass.Nimplies.
From Principia Require Import Types.Typeclass.Nor.
From Principia Require Import Types.Typeclass.Not.
From Principia Require Import Types.Typeclass.Or.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Xnor.
From Principia Require Import Types.Typeclass.Xor.

Example types_base_all_delivers_bool
  : Bool
  := true.

Example types_base_all_delivers_bool_words
  : (\not true \or false \and true) = false
    /\ (true \nand true) = false /\ (false \nor false) = true
    /\ (true \xnor false) = false /\ (true \xor false \xnor true) = true
    /\ (true \implies false) = false /\ (false \implies false) = true
    /\ (true \nimplies false) = true /\ (true \and false \implies false) = true
    /\ (false \implies true \implies false) = true
  := Identity.reflexivity _ \conj Identity.reflexivity _ \conj Identity.reflexivity _
      \conj Identity.reflexivity _ \conj Identity.reflexivity _ \conj Identity.reflexivity _
      \conj Identity.reflexivity _ \conj Identity.reflexivity _ \conj Identity.reflexivity _
      \conj Identity.reflexivity _.

Fail Example types_base_all_refuses_bool_words_on_propositions
  : Bool
  := Verum \and Verum.

Example types_base_all_delivers_bool_not_by_itself
  : (\not) = Bool.not /\ (fun (f : Bool -> Bool) . f true) (\not) = false
    /\ (\not \not true) = true
  := Identity.reflexivity _ \conj Identity.reflexivity _ \conj Identity.reflexivity _.

Example types_base_all_delivers_bool_lattice
  : forall (a : Bool) (b : Bool), (a \and b [= a /\ a [= a \or b)%lattice
  := fun (a : Bool) (b : Bool) .
      (Lattice.Law.meeting.left.intensivity a b) \conj (Lattice.Law.joining.left.extensivity a b).

Example types_base_all_delivers_bool_lattice_order
  : (false [= true)%lattice /\ ~ (true [= false)%lattice
  := (fun (_ : false = true) . Identity.reflexivity true) \conj
      (fun (h : (true [= false)%lattice) .
        Bool.Law.distinctness.backward (h (Identity.reflexivity true))).

Example types_base_all_delivers_bool_dichotomy
  : forall (b : Bool), b = true \/ b = false
  := Bool.Law.dichotomy.

Example types_base_all_delivers_bool_falsity_specification
  : forall (b : Bool), b = false <-> ~ (b = true)
  := Bool.Law.falsity.specification.

Example types_base_all_delivers_bool_truth_extensionality
  : forall (b1 : Bool) (b2 : Bool), (b1 = true <-> b2 = true) -> b1 = b2
  := Bool.Law.truth.extensionality.

Example types_base_all_delivers_bool_or_not_truth
  : forall (b1 : Bool) (b2 : Bool),
      (b1 \or b2 = true <-> b1 = true \/ b2 = true) /\ (\not b1 = true <-> b1 = false)
  := fun (b1 : Bool) (b2 : Bool) .
      (Bool.Law.or.truth.specification b1 b2) \conj (Bool.Law.not.truth.specification b1).

Example types_base_all_delivers_bool_and_or_bounded_lattice
  : Lattice.Bounded Bool.Proposition.PrecedesOrEqualTo (\and) (\or) false true
  := _.

Example types_base_all_delivers_bool_and_or_distributive_lattice
  : Lattice.Distributive Bool.Proposition.PrecedesOrEqualTo (\and) (\or)
  := _.

Example types_base_all_delivers_bool_lattice_meeting_right_annihilation
  : forall (a : Bool), Lattice.Proposition.Equivalent (a \and false) false
  := Lattice.Bounded.Below.Law.meeting.right.annihilation.

Example types_base_all_delivers_bool_lattice_joining_right_annihilation
  : forall (a : Bool), Lattice.Proposition.Equivalent (a \or true) true
  := Lattice.Bounded.Above.Law.joining.right.annihilation.

Example types_base_all_delivers_bool_lattice_distributivity
  : forall (a : Bool) (b : Bool) (c : Bool),
      Lattice.Proposition.Equivalent (a \and (b \or c)) ((a \and b) \or (a \and c))
  := Lattice.Distributive.Law.meeting.left.distributivity.over.joining.

Example types_base_all_delivers_bool_and_idempotence
  : forall (b : Bool), b \and b = b
  := Bool.Law.and.idempotence.

Example types_base_all_delivers_bool_or_idempotence
  : forall (b : Bool), b \or b = b
  := Bool.Law.or.idempotence.

Example types_base_all_delivers_bool_and_annihilation
  : forall (b : Bool), false \and b = false /\ b \and false = false
  := Bool.Law.and.annihilativity.

Example types_base_all_delivers_bool_and_left_distributivity_over_or
  : forall (b1 : Bool) (b2 : Bool) (b3 : Bool),
      b1 \and (b2 \or b3) = (b1 \and b2) \or (b1 \and b3)
  := Bool.Law.and.left.distributivity.over.or.

Example types_base_all_delivers_bool_and_right_distributivity_over_or
  : forall (b1 : Bool) (b2 : Bool) (b3 : Bool),
      (b2 \or b3) \and b1 = (b2 \and b1) \or (b3 \and b1)
  := Bool.Law.and.right.distributivity.over.or.

Example types_base_all_delivers_bool_and_distributivity_over_or
  : forall (b1 : Bool) (b2 : Bool) (b3 : Bool),
      b1 \and (b2 \or b3) = (b1 \and b2) \or (b1 \and b3)
      /\ (b2 \or b3) \and b1 = (b2 \and b1) \or (b3 \and b1)
  := Bool.Law.and.distributivity.over.or.

Example types_base_all_delivers_bool_or_conicality
  : forall (b1 : Bool) (b2 : Bool),
      b1 \or b2 = false -> b1 = false /\ b2 = false
  := Bool.Law.or.conicality.

Example types_base_all_delivers_bool_and_integrality
  : forall (b1 : Bool) (b2 : Bool),
      b1 \and b2 = false -> b1 = false \/ b2 = false
  := Bool.Law.and.integrality.

Example types_base_all_delivers_comparison
  : Comparison
  := Comparison.Equal.

Example types_base_all_delivers_kleene3
  : Kleene3
  := Kleene3.unknown.

Example types_base_all_delivers_kleene3_strong_without_excluded_middle
  : (Kleene3.unknown \or \not Kleene3.unknown)%k3_strong = Kleene3.unknown
  := Identity.reflexivity Kleene3.unknown.

Example types_base_all_delivers_kleene3_strong_without_noncontradiction
  : (Kleene3.unknown \and \not Kleene3.unknown)%k3_strong = Kleene3.unknown
  := Identity.reflexivity Kleene3.unknown.

Example types_base_all_delivers_kleene3_strong_de_morgan
  : forall (v1 : Kleene3) (v2 : Kleene3),
      (\not (v1 \and v2))%k3_strong = (\not v1 \or \not v2)%k3_strong
  := Kleene3.Strong.Law.not.De.Morgan.and.

Example types_base_all_delivers_bool_into_kleene3
  : true \into Kleene3 = Kleene3.true
  := Identity.reflexivity Kleene3.true.

Example types_base_all_delivers_kleene3_strong_implication_unknown
  : Kleene3.Strong.implies Kleene3.unknown Kleene3.unknown = Kleene3.unknown
  := Identity.reflexivity Kleene3.unknown.

Example types_base_all_delivers_kleene3_conversion_exclusion
  : forall (b : Bool), ~ (b \into Kleene3 = Kleene3.unknown)
  := Kleene3.Law.conversion.exclusion.

Example types_base_all_delivers_kleene3_compare
  : (Kleene3.unknown <=> Kleene3.true) = Comparison.Less
  := Identity.reflexivity Comparison.Less.

Example types_base_all_delivers_kleene3_truth_order
  : (Kleene3.false < Kleene3.true)%k3
  := \verum.

Example types_base_all_delivers_kleene3_truth_strict_transitivity
  : forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      (v1 < v2)%k3 -> (v2 < v3)%k3 -> (v1 < v3)%k3
  := @Kleene3.Law.truth.strict.transitivity.

Example types_base_all_delivers_kleene3_truth_bottom
  : forall (v : Kleene3), (Kleene3.false <= v)%k3
  := Kleene3.Law.truth.bottom.

Example types_base_all_delivers_kleene3_truth_top
  : forall (v : Kleene3), (v <= Kleene3.true)%k3
  := Kleene3.Law.truth.top.

Example types_base_all_delivers_kleene3_min_max_bounded_lattice
  : Lattice.Bounded Kleene3.Proposition.TruthPrecedesOrEqualTo (\min) (\max)
      Kleene3.false Kleene3.true
  := _.

Example types_base_all_delivers_kleene3_lattice_meeting_right_identity
  : forall (v : Kleene3), Lattice.Proposition.Equivalent (\min v Kleene3.true) v
  := Lattice.Bounded.Above.Law.meeting.right.identity.

Example types_base_all_delivers_kleene3_lattice_joining_right_identity
  : forall (v : Kleene3), Lattice.Proposition.Equivalent (\max v Kleene3.false) v
  := Lattice.Bounded.Below.Law.joining.right.identity.

Example types_base_all_delivers_kleene3_strong_and_minimum
  : forall (v1 : Kleene3) (v2 : Kleene3), (v1 \and v2)%k3_strong = \min v1 v2
  := Kleene3.Strong.Law.and.minimum.

Example types_base_all_delivers_kleene3_strong_or_maximum
  : forall (v1 : Kleene3) (v2 : Kleene3), (v1 \or v2)%k3_strong = \max v1 v2
  := Kleene3.Strong.Law.or.maximum.

Example types_base_all_delivers_kleene3_strong_kleene_condition
  : forall (v1 : Kleene3) (v2 : Kleene3), (v1 \and \not v1 <= v2 \or \not v2)%k3_strong
  := Kleene3.Strong.Law.not.normality.

Example types_base_all_delivers_kleene3_information_bottom
  : forall (v : Kleene3), (Kleene3.unknown [= v)%k3
  := Kleene3.Law.information.bottom.

Example types_base_all_delivers_kleene3_information_incomparability
  : ~ ((Kleene3.true [= Kleene3.false)%k3) /\ ~ ((Kleene3.false [= Kleene3.true)%k3)
  := Kleene3.Law.information.incomparability.

Example types_base_all_delivers_kleene3_strong_information_monotonicity_and
  : forall (v1 : Kleene3) (v1' : Kleene3) (v2 : Kleene3) (v2' : Kleene3),
      (v1 [= v1')%k3 -> (v2 [= v2')%k3 -> (v1 \and v2 [= v1' \and v2')%k3_strong
  := @Kleene3.Strong.Law.information.monotonicity.and.

Example types_base_all_delivers_kleene3_strong_information_monotonicity_implication
  : forall (v1 : Kleene3) (v1' : Kleene3) (v2 : Kleene3) (v2' : Kleene3),
      (v1 [= v1')%k3 -> (v2 [= v2')%k3 ->
      (Kleene3.Strong.implies v1 v2 [= Kleene3.Strong.implies v1' v2')%k3
  := @Kleene3.Strong.Law.information.monotonicity.implication.

Example types_base_all_delivers_kleene3_strong_and_truth_specification
  : forall (v1 : Kleene3) (v2 : Kleene3),
      (v1 \and v2)%k3_strong = Kleene3.true <-> v1 = Kleene3.true /\ v2 = Kleene3.true
  := Kleene3.Strong.Law.and.truth.specification.

Example types_base_all_delivers_kleene3_strong_and_falsity_specification
  : forall (v1 : Kleene3) (v2 : Kleene3),
      (v1 \and v2)%k3_strong = Kleene3.false <-> v1 = Kleene3.false \/ v2 = Kleene3.false
  := Kleene3.Strong.Law.and.falsity.specification.

Example types_base_all_delivers_kleene3_strong_or_truth_specification
  : forall (v1 : Kleene3) (v2 : Kleene3),
      (v1 \or v2)%k3_strong = Kleene3.true <-> v1 = Kleene3.true \/ v2 = Kleene3.true
  := Kleene3.Strong.Law.or.truth.specification.

Example types_base_all_delivers_kleene3_strong_or_falsity_specification
  : forall (v1 : Kleene3) (v2 : Kleene3),
      (v1 \or v2)%k3_strong = Kleene3.false <-> v1 = Kleene3.false /\ v2 = Kleene3.false
  := Kleene3.Strong.Law.or.falsity.specification.

Example types_base_all_delivers_kleene3_not_truth_specification
  : forall (v : Kleene3), (\not v)%k3 = Kleene3.true <-> v = Kleene3.false
  := Kleene3.Law.not.truth.specification.

Example types_base_all_delivers_kleene3_not_falsity_specification
  : forall (v : Kleene3), (\not v)%k3 = Kleene3.false <-> v = Kleene3.true
  := Kleene3.Law.not.falsity.specification.

Example types_base_all_delivers_kleene3_not_unknown_specification
  : forall (v : Kleene3), (\not v)%k3 = Kleene3.unknown <-> v = Kleene3.unknown
  := Kleene3.Law.not.unknown.specification.

Example types_base_all_delivers_kleene3_conversion_truth_specification
  : forall (b : Bool), b \into Kleene3 = Kleene3.true <-> b = true
  := Kleene3.Law.conversion.truth.specification.

Example types_base_all_delivers_kleene3_conversion_falsity_specification
  : forall (b : Bool), b \into Kleene3 = Kleene3.false <-> b = false
  := Kleene3.Law.conversion.falsity.specification.

Example types_base_all_delivers_kleene3_conversion_retraction
  : forall (b : Bool), (b \into Kleene3) \into Option \Bool = Option.Some b
  := Kleene3.Law.conversion.retraction.

Example types_base_all_delivers_kleene3_conversion_inversion
  : forall (v : Kleene3) (b : Bool),
      v \into Option \Bool = Option.Some b <-> v = b \into Kleene3
  := Kleene3.Law.conversion.inversion.

Example types_base_all_delivers_kleene3_conversion_unknown_specification
  : forall (v : Kleene3), v \into Option \Bool = Option.None <-> v = Kleene3.unknown
  := Kleene3.Law.conversion.unknown.specification.

Example types_base_all_delivers_kleene3_test_truth_specification
  : forall (v : Kleene3), Kleene3.test.true v = true <-> v = Kleene3.true
  := Kleene3.Law.testing.truth.specification.

Example types_base_all_delivers_kleene3_test_falsity_specification
  : forall (v : Kleene3), Kleene3.test.not.false v = false <-> v = Kleene3.false
  := Kleene3.Law.testing.falsity.specification.

Example types_base_all_delivers_kleene3_test_weakening
  : forall (v : Kleene3), Kleene3.test.true v = true -> Kleene3.test.not.false v = true
  := Kleene3.Law.testing.weakening.

Example types_base_all_delivers_kleene3_test_absorption
  : forall (v : Kleene3),
      (Kleene3.test.not.false v) \and (Kleene3.test.true v) = Kleene3.test.true v
  := Kleene3.Law.testing.absorption.

Example types_base_all_delivers_kleene3_test_truth_conversion
  : forall (b : Bool), Kleene3.test.true (b \into Kleene3) = b
  := Kleene3.Law.testing.truth.conversion.

Example types_base_all_delivers_kleene3_test_falsity_conversion
  : forall (b : Bool), Kleene3.test.not.false (b \into Kleene3) = b
  := Kleene3.Law.testing.falsity.conversion.

Example types_base_all_delivers_kleene3_strong_test_truth_and
  : forall (v1 : Kleene3) (v2 : Kleene3),
      Kleene3.test.true (v1 \and v2)%k3_strong
      = (Kleene3.test.true v1) \and (Kleene3.test.true v2)
  := Kleene3.Strong.Law.testing.truth.and.

Example types_base_all_delivers_kleene3_strong_test_truth_or
  : forall (v1 : Kleene3) (v2 : Kleene3),
      Kleene3.test.true (v1 \or v2)%k3_strong
      = (Kleene3.test.true v1) \or (Kleene3.test.true v2)
  := Kleene3.Strong.Law.testing.truth.or.

Example types_base_all_delivers_kleene3_strong_test_falsity_and
  : forall (v1 : Kleene3) (v2 : Kleene3),
      Kleene3.test.not.false (v1 \and v2)%k3_strong
      = (Kleene3.test.not.false v1) \and (Kleene3.test.not.false v2)
  := Kleene3.Strong.Law.testing.falsity.and.

Example types_base_all_delivers_kleene3_strong_test_falsity_or
  : forall (v1 : Kleene3) (v2 : Kleene3),
      Kleene3.test.not.false (v1 \or v2)%k3_strong
      = (Kleene3.test.not.false v1) \or (Kleene3.test.not.false v2)
  := Kleene3.Strong.Law.testing.falsity.or.

Example types_base_all_delivers_kleene3_test_truth_not
  : forall (v : Kleene3),
      Kleene3.test.true (\not v)%k3 = \not (Kleene3.test.not.false v)
  := Kleene3.Law.testing.truth.not.

Example types_base_all_delivers_kleene3_test_falsity_not
  : forall (v : Kleene3),
      Kleene3.test.not.false (\not v)%k3 = \not (Kleene3.test.true v)
  := Kleene3.Law.testing.falsity.not.

Example types_base_all_computes_kleene3_into_option_bool_unknown
  : Kleene3.unknown \into Option \Bool = Option.None
  := Identity.reflexivity _.

Example types_base_all_computes_kleene3_test_true_unknown
  : Kleene3.test.true Kleene3.unknown = false
  := Identity.reflexivity _.

Example types_base_all_computes_kleene3_test_not_false_unknown
  : Kleene3.test.not.false Kleene3.unknown = true
  := Identity.reflexivity _.

Example types_base_all_computes_kleene3_weak_and_unknown_false
  : (Kleene3.unknown \and Kleene3.false)%k3_weak = Kleene3.unknown
  := Identity.reflexivity _.

Example types_base_all_computes_kleene3_weak_or_unknown_true
  : (Kleene3.unknown \or Kleene3.true)%k3_weak = Kleene3.unknown
  := Identity.reflexivity _.

Example types_base_all_computes_kleene3_weak_without_absorption
  : (Kleene3.false \and (Kleene3.false \or Kleene3.unknown))%k3_weak = Kleene3.unknown
  := Identity.reflexivity _.

Example types_base_all_delivers_kleene3_weak_de_morgan
  : forall (v1 : Kleene3) (v2 : Kleene3),
      (\not (v1 \and v2))%k3_weak = (\not v1 \or \not v2)%k3_weak
  := Kleene3.Weak.Law.not.De.Morgan.and.

Example types_base_all_delivers_kleene3_weak_kleene_condition
  : forall (v1 : Kleene3) (v2 : Kleene3), (v1 \and \not v1 <= v2 \or \not v2)%k3_weak
  := Kleene3.Weak.Law.not.normality.

Example types_base_all_delivers_kleene3_weak_and_annihilation
  : forall (v : Kleene3),
      (Kleene3.unknown \and v)%k3_weak = Kleene3.unknown
    /\ (v \and Kleene3.unknown)%k3_weak = Kleene3.unknown
  := Kleene3.Weak.Law.and.annihilativity.

Example types_base_all_delivers_kleene3_weak_or_annihilation
  : forall (v : Kleene3),
      (Kleene3.unknown \or v)%k3_weak = Kleene3.unknown
    /\ (v \or Kleene3.unknown)%k3_weak = Kleene3.unknown
  := Kleene3.Weak.Law.or.annihilativity.

Example types_base_all_delivers_kleene3_weak_and_unknown_specification
  : forall (v1 : Kleene3) (v2 : Kleene3),
      (v1 \and v2)%k3_weak = Kleene3.unknown <-> v1 = Kleene3.unknown \/ v2 = Kleene3.unknown
  := Kleene3.Weak.Law.and.unknown.specification.

Example types_base_all_delivers_kleene3_weak_or_unknown_specification
  : forall (v1 : Kleene3) (v2 : Kleene3),
      (v1 \or v2)%k3_weak = Kleene3.unknown <-> v1 = Kleene3.unknown \/ v2 = Kleene3.unknown
  := Kleene3.Weak.Law.or.unknown.specification.

Example types_base_all_delivers_kleene3_weak_and_truth_specification
  : forall (v1 : Kleene3) (v2 : Kleene3),
      (v1 \and v2)%k3_weak = Kleene3.true <-> v1 = Kleene3.true /\ v2 = Kleene3.true
  := Kleene3.Weak.Law.and.truth.specification.

Example types_base_all_delivers_kleene3_weak_or_falsity_specification
  : forall (v1 : Kleene3) (v2 : Kleene3),
      (v1 \or v2)%k3_weak = Kleene3.false <-> v1 = Kleene3.false /\ v2 = Kleene3.false
  := Kleene3.Weak.Law.or.falsity.specification.

Example types_base_all_delivers_kleene3_weak_information_monotonicity_and
  : forall (v1 : Kleene3) (v1' : Kleene3) (v2 : Kleene3) (v2' : Kleene3),
      (v1 [= v1')%k3 -> (v2 [= v2')%k3 -> (v1 \and v2 [= v1' \and v2')%k3_weak
  := @Kleene3.Weak.Law.information.monotonicity.and.

Example types_base_all_delivers_kleene3_weak_information_approximation_and
  : forall (v1 : Kleene3) (v2 : Kleene3),
      (Kleene3.Weak.and v1 v2 [= Kleene3.Strong.and v1 v2)%k3
  := Kleene3.Weak.Law.information.approximation.and.

Example types_base_all_delivers_kleene3_weak_information_approximation_or
  : forall (v1 : Kleene3) (v2 : Kleene3),
      (Kleene3.Weak.or v1 v2 [= Kleene3.Strong.or v1 v2)%k3
  := Kleene3.Weak.Law.information.approximation.or.

Example types_base_all_delivers_kleene3_weak_information_approximation_implication
  : forall (v1 : Kleene3) (v2 : Kleene3),
      (Kleene3.Weak.implies v1 v2 [= Kleene3.Strong.implies v1 v2)%k3
  := Kleene3.Weak.Law.information.approximation.implication.

Example types_base_all_delivers_unit
  : Unit
  := Unit.introduction.

Example types_base_all_delivers_empty
  : forall (A : Type), Void -> A
  := fun (A : Type) . Void.elimination A.

Example types_base_all_computes_kleene3_and_by_the_strong_logic
  : Kleene3.unknown \and Kleene3.false = Kleene3.false
  := Identity.reflexivity _.

Example types_base_all_computes_kleene3_weak_and_by_its_scope
  : (Kleene3.unknown \and Kleene3.false)%k3_weak = Kleene3.unknown
  := Identity.reflexivity _.

Example types_base_all_computes_kleene3_or_by_the_strong_logic
  : Kleene3.unknown \or Kleene3.true = Kleene3.true
  := Identity.reflexivity _.

Example types_base_all_computes_kleene3_weak_or_by_its_scope
  : (Kleene3.unknown \or Kleene3.true)%k3_weak = Kleene3.unknown
  := Identity.reflexivity _.

Example types_base_all_computes_kleene3_not
  : \not Kleene3.unknown = Kleene3.unknown
  := Identity.reflexivity _.

Example types_base_all_computes_kleene3_implies_by_the_strong_logic
  : Kleene3.false \implies Kleene3.unknown = Kleene3.true
  := Identity.reflexivity _.

Example types_base_all_computes_kleene3_weak_implies_by_its_scope
  : (Kleene3.false \implies Kleene3.unknown)%k3_weak = Kleene3.unknown
  := Identity.reflexivity _.

Example types_base_all_delivers_commutativity_of_every_and
  : forall (A : Type) (I : And A A A) (C : Commutative (A := A) (\and)) (a : A) (b : A),
      a \and b = b \and a
  := fun (A : Type) (I : And A A A) (C : Commutative (A := A) (\and)) (a : A) (b : A) .
       Commutative.commutativity a b.

Example types_base_all_delivers_commutativity_of_kleene3_and
  : forall (a : Kleene3) (b : Kleene3), a \and b = b \and a
  := fun (a : Kleene3) (b : Kleene3) . Commutative.commutativity a b.

Example types_base_all_delivers_commutativity_of_every_or
  : forall (A : Type) (I : Or A A A) (C : Commutative (A := A) (\or)) (a : A) (b : A),
      a \or b = b \or a
  := fun (A : Type) (I : Or A A A) (C : Commutative (A := A) (\or)) (a : A) (b : A) .
       Commutative.commutativity a b.

Example types_base_all_delivers_commutativity_of_every_xor
  : forall (A : Type) (I : Xor A A A) (C : Commutative (A := A) (\xor)) (a : A) (b : A),
      a \xor b = b \xor a
  := fun (A : Type) (I : Xor A A A) (C : Commutative (A := A) (\xor)) (a : A) (b : A) .
       Commutative.commutativity a b.

Example types_base_all_delivers_commutativity_of_kleene3_or
  : forall (a : Kleene3) (b : Kleene3), a \or b = b \or a
  := fun (a : Kleene3) (b : Kleene3) . Commutative.commutativity a b.
