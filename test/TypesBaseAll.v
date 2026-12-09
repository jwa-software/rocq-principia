(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* [Relation.Lattice] names the class and its notation, which the umbrella does
 * not export; the [Bool] instance under guard comes from the umbrella.
 *)
From Principia Require Import Relation.Lattice.
From Principia Require Import Types.Base.All.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Ordered.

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

Example types_base_all_delivers_bool_lattice
  : forall (a : Bool) (b : Bool), (Bool.and a b [= a /\ a [= Bool.or a b)%lattice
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

Example types_base_all_delivers_bool_and_or_bounded_lattice
  : Lattice.Bounded Bool.LessThanOrEqualTo Bool.and Bool.or false true
  := _.

Example types_base_all_delivers_bool_and_or_distributive_lattice
  : Lattice.Distributive Bool.LessThanOrEqualTo Bool.and Bool.or
  := _.

Example types_base_all_delivers_bool_lattice_meeting_right_annihilation
  : forall (a : Bool), Lattice.Equivalent (Bool.and a false) false
  := Lattice.Bounded.Below.Law.meeting.right.annihilation.

Example types_base_all_delivers_bool_lattice_joining_right_annihilation
  : forall (a : Bool), Lattice.Equivalent (Bool.or a true) true
  := Lattice.Bounded.Above.Law.joining.right.annihilation.

Example types_base_all_delivers_bool_lattice_distributivity
  : forall (a : Bool) (b : Bool) (c : Bool),
      Lattice.Equivalent (Bool.and a (Bool.or b c)) (Bool.or (Bool.and a b) (Bool.and a c))
  := Lattice.Distributive.Law.meeting.left.distributivity.over.joining.

Example types_base_all_delivers_bool_conjunction_idempotence
  : forall (b : Bool), Bool.and b b = b
  := Bool.Law.AND.idempotence.

Example types_base_all_delivers_bool_disjunction_idempotence
  : forall (b : Bool), Bool.or b b = b
  := Bool.Law.OR.idempotence.

Example types_base_all_delivers_bool_conjunction_annihilation
  : forall (b : Bool), Bool.and false b = false /\ Bool.and b false = false
  := Bool.Law.AND.annihilativity.

Example types_base_all_delivers_bool_conjunction_left_distributivity_over_disjunction
  : forall (b1 : Bool) (b2 : Bool) (b3 : Bool),
      Bool.and b1 (Bool.or b2 b3) = Bool.or (Bool.and b1 b2) (Bool.and b1 b3)
  := Bool.Law.AND.left.distributivity.over.OR.

Example types_base_all_delivers_bool_conjunction_right_distributivity_over_disjunction
  : forall (b1 : Bool) (b2 : Bool) (b3 : Bool),
      Bool.and (Bool.or b2 b3) b1 = Bool.or (Bool.and b2 b1) (Bool.and b3 b1)
  := Bool.Law.AND.right.distributivity.over.OR.

Example types_base_all_delivers_bool_conjunction_distributivity_over_disjunction
  : forall (b1 : Bool) (b2 : Bool) (b3 : Bool),
      Bool.and b1 (Bool.or b2 b3) = Bool.or (Bool.and b1 b2) (Bool.and b1 b3)
      /\ Bool.and (Bool.or b2 b3) b1 = Bool.or (Bool.and b2 b1) (Bool.and b3 b1)
  := Bool.Law.AND.distributivity.over.OR.

Example types_base_all_delivers_bool_disjunction_conicality
  : forall (b1 : Bool) (b2 : Bool),
      Bool.or b1 b2 = false -> b1 = false /\ b2 = false
  := Bool.Law.OR.conicality.

Example types_base_all_delivers_bool_conjunction_integrality
  : forall (b1 : Bool) (b2 : Bool),
      Bool.and b1 b2 = false -> b1 = false \/ b2 = false
  := Bool.Law.AND.integrality.

Example types_base_all_delivers_comparison
  : Comparison
  := Comparison.Equal.

Example types_base_all_delivers_kleene3
  : Kleene3
  := Kleene3.unknown.

Example types_base_all_delivers_kleene3_strong_without_excluded_middle
  : (Kleene3.unknown || ! Kleene3.unknown)%k3_strong = Kleene3.unknown
  := Identity.reflexivity Kleene3.unknown.

Example types_base_all_delivers_kleene3_strong_without_noncontradiction
  : (Kleene3.unknown && ! Kleene3.unknown)%k3_strong = Kleene3.unknown
  := Identity.reflexivity Kleene3.unknown.

Example types_base_all_delivers_kleene3_strong_de_morgan
  : forall (v1 : Kleene3) (v2 : Kleene3),
      (! (v1 && v2))%k3_strong = (! v1 || ! v2)%k3_strong
  := Kleene3.Strong.Law.negation.De.Morgan.conjunction.

Example types_base_all_delivers_kleene3_convert_from_bool
  : Kleene3.convert.from.bool true = Kleene3.true
  := Identity.reflexivity Kleene3.true.

Example types_base_all_delivers_kleene3_strong_implication_unknown
  : Kleene3.Strong.implies Kleene3.unknown Kleene3.unknown = Kleene3.unknown
  := Identity.reflexivity Kleene3.unknown.

Example types_base_all_delivers_kleene3_conversion_exclusion
  : forall (b : Bool), ~ (Kleene3.convert.from.bool b = Kleene3.unknown)
  := Kleene3.Law.conversion.exclusion.

Example types_base_all_delivers_kleene3_compare
  : Ordered.compare Kleene3.unknown Kleene3.true = Comparison.Less
  := Identity.reflexivity Comparison.Less.

Example types_base_all_delivers_kleene3_truth_order
  : (Kleene3.false < Kleene3.true)%k3
  := I.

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
  : Lattice.Bounded Kleene3.TruthLessThanOrEqualTo Ordered.min Ordered.max
      Kleene3.false Kleene3.true
  := _.

Example types_base_all_delivers_kleene3_lattice_meeting_right_identity
  : forall (v : Kleene3), Lattice.Equivalent (Ordered.min v Kleene3.true) v
  := Lattice.Bounded.Above.Law.meeting.right.identity.

Example types_base_all_delivers_kleene3_lattice_joining_right_identity
  : forall (v : Kleene3), Lattice.Equivalent (Ordered.max v Kleene3.false) v
  := Lattice.Bounded.Below.Law.joining.right.identity.

Example types_base_all_delivers_kleene3_strong_conjunction_minimum
  : forall (v1 : Kleene3) (v2 : Kleene3), (v1 && v2)%k3_strong = Ordered.min v1 v2
  := Kleene3.Strong.Law.conjunction.minimum.

Example types_base_all_delivers_kleene3_strong_disjunction_maximum
  : forall (v1 : Kleene3) (v2 : Kleene3), (v1 || v2)%k3_strong = Ordered.max v1 v2
  := Kleene3.Strong.Law.disjunction.maximum.

Example types_base_all_delivers_kleene3_strong_kleene_condition
  : forall (v1 : Kleene3) (v2 : Kleene3), (v1 && ! v1 <= v2 || ! v2)%k3_strong
  := Kleene3.Strong.Law.negation.normality.

Example types_base_all_delivers_kleene3_information_bottom
  : forall (v : Kleene3), (Kleene3.unknown [= v)%k3
  := Kleene3.Law.information.bottom.

Example types_base_all_delivers_kleene3_information_incomparability
  : ~ ((Kleene3.true [= Kleene3.false)%k3) /\ ~ ((Kleene3.false [= Kleene3.true)%k3)
  := Kleene3.Law.information.incomparability.

Example types_base_all_delivers_kleene3_strong_information_monotonicity_conjunction
  : forall (v1 : Kleene3) (v1' : Kleene3) (v2 : Kleene3) (v2' : Kleene3),
      (v1 [= v1')%k3 -> (v2 [= v2')%k3 -> (v1 && v2 [= v1' && v2')%k3_strong
  := @Kleene3.Strong.Law.information.monotonicity.conjunction.

Example types_base_all_delivers_kleene3_strong_information_monotonicity_implication
  : forall (v1 : Kleene3) (v1' : Kleene3) (v2 : Kleene3) (v2' : Kleene3),
      (v1 [= v1')%k3 -> (v2 [= v2')%k3 ->
      (Kleene3.Strong.implies v1 v2 [= Kleene3.Strong.implies v1' v2')%k3
  := @Kleene3.Strong.Law.information.monotonicity.implication.

Example types_base_all_delivers_kleene3_strong_conjunction_truth_specification
  : forall (v1 : Kleene3) (v2 : Kleene3),
      (v1 && v2)%k3_strong = Kleene3.true <-> v1 = Kleene3.true /\ v2 = Kleene3.true
  := Kleene3.Strong.Law.conjunction.truth.specification.

Example types_base_all_delivers_kleene3_strong_conjunction_falsity_specification
  : forall (v1 : Kleene3) (v2 : Kleene3),
      (v1 && v2)%k3_strong = Kleene3.false <-> v1 = Kleene3.false \/ v2 = Kleene3.false
  := Kleene3.Strong.Law.conjunction.falsity.specification.

Example types_base_all_delivers_kleene3_strong_disjunction_truth_specification
  : forall (v1 : Kleene3) (v2 : Kleene3),
      (v1 || v2)%k3_strong = Kleene3.true <-> v1 = Kleene3.true \/ v2 = Kleene3.true
  := Kleene3.Strong.Law.disjunction.truth.specification.

Example types_base_all_delivers_kleene3_strong_disjunction_falsity_specification
  : forall (v1 : Kleene3) (v2 : Kleene3),
      (v1 || v2)%k3_strong = Kleene3.false <-> v1 = Kleene3.false /\ v2 = Kleene3.false
  := Kleene3.Strong.Law.disjunction.falsity.specification.

Example types_base_all_delivers_kleene3_negation_truth_specification
  : forall (v : Kleene3), (! v)%k3 = Kleene3.true <-> v = Kleene3.false
  := Kleene3.Law.negation.truth.specification.

Example types_base_all_delivers_kleene3_negation_falsity_specification
  : forall (v : Kleene3), (! v)%k3 = Kleene3.false <-> v = Kleene3.true
  := Kleene3.Law.negation.falsity.specification.

Example types_base_all_delivers_kleene3_negation_unknown_specification
  : forall (v : Kleene3), (! v)%k3 = Kleene3.unknown <-> v = Kleene3.unknown
  := Kleene3.Law.negation.unknown.specification.

Example types_base_all_delivers_kleene3_conversion_truth_specification
  : forall (b : Bool), Kleene3.convert.from.bool b = Kleene3.true <-> b = true
  := Kleene3.Law.conversion.truth.specification.

Example types_base_all_delivers_kleene3_conversion_falsity_specification
  : forall (b : Bool), Kleene3.convert.from.bool b = Kleene3.false <-> b = false
  := Kleene3.Law.conversion.falsity.specification.

Example types_base_all_delivers_kleene3_conversion_retraction
  : forall (b : Bool), Kleene3.convert.into.bool (Kleene3.convert.from.bool b) = Option.Some b
  := Kleene3.Law.conversion.retraction.

Example types_base_all_delivers_kleene3_conversion_inversion
  : forall (v : Kleene3) (b : Bool),
      Kleene3.convert.into.bool v = Option.Some b <-> v = Kleene3.convert.from.bool b
  := Kleene3.Law.conversion.inversion.

Example types_base_all_delivers_kleene3_conversion_unknown_specification
  : forall (v : Kleene3), Kleene3.convert.into.bool v = Option.None <-> v = Kleene3.unknown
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
      Bool.and (Kleene3.test.not.false v) (Kleene3.test.true v) = Kleene3.test.true v
  := Kleene3.Law.testing.absorption.

Example types_base_all_delivers_kleene3_test_truth_conversion
  : forall (b : Bool), Kleene3.test.true (Kleene3.convert.from.bool b) = b
  := Kleene3.Law.testing.truth.conversion.

Example types_base_all_delivers_kleene3_test_falsity_conversion
  : forall (b : Bool), Kleene3.test.not.false (Kleene3.convert.from.bool b) = b
  := Kleene3.Law.testing.falsity.conversion.

Example types_base_all_delivers_kleene3_strong_test_truth_conjunction
  : forall (v1 : Kleene3) (v2 : Kleene3),
      Kleene3.test.true (v1 && v2)%k3_strong
      = Bool.and (Kleene3.test.true v1) (Kleene3.test.true v2)
  := Kleene3.Strong.Law.testing.truth.conjunction.

Example types_base_all_delivers_kleene3_strong_test_truth_disjunction
  : forall (v1 : Kleene3) (v2 : Kleene3),
      Kleene3.test.true (v1 || v2)%k3_strong
      = Bool.or (Kleene3.test.true v1) (Kleene3.test.true v2)
  := Kleene3.Strong.Law.testing.truth.disjunction.

Example types_base_all_delivers_kleene3_strong_test_falsity_conjunction
  : forall (v1 : Kleene3) (v2 : Kleene3),
      Kleene3.test.not.false (v1 && v2)%k3_strong
      = Bool.and (Kleene3.test.not.false v1) (Kleene3.test.not.false v2)
  := Kleene3.Strong.Law.testing.falsity.conjunction.

Example types_base_all_delivers_kleene3_strong_test_falsity_disjunction
  : forall (v1 : Kleene3) (v2 : Kleene3),
      Kleene3.test.not.false (v1 || v2)%k3_strong
      = Bool.or (Kleene3.test.not.false v1) (Kleene3.test.not.false v2)
  := Kleene3.Strong.Law.testing.falsity.disjunction.

Example types_base_all_delivers_kleene3_test_truth_negation
  : forall (v : Kleene3),
      Kleene3.test.true (! v)%k3 = Bool.not (Kleene3.test.not.false v)
  := Kleene3.Law.testing.truth.negation.

Example types_base_all_delivers_kleene3_test_falsity_negation
  : forall (v : Kleene3),
      Kleene3.test.not.false (! v)%k3 = Bool.not (Kleene3.test.true v)
  := Kleene3.Law.testing.falsity.negation.

Example types_base_all_computes_kleene3_convert_into_bool_unknown
  : Kleene3.convert.into.bool Kleene3.unknown = Option.None
  := Identity.reflexivity _.

Example types_base_all_computes_kleene3_test_true_unknown
  : Kleene3.test.true Kleene3.unknown = false
  := Identity.reflexivity _.

Example types_base_all_computes_kleene3_test_not_false_unknown
  : Kleene3.test.not.false Kleene3.unknown = true
  := Identity.reflexivity _.

Example types_base_all_computes_kleene3_weak_and_unknown_false
  : (Kleene3.unknown && Kleene3.false)%k3_weak = Kleene3.unknown
  := Identity.reflexivity _.

Example types_base_all_computes_kleene3_weak_or_unknown_true
  : (Kleene3.unknown || Kleene3.true)%k3_weak = Kleene3.unknown
  := Identity.reflexivity _.

Example types_base_all_computes_kleene3_weak_without_absorption
  : (Kleene3.false && (Kleene3.false || Kleene3.unknown))%k3_weak = Kleene3.unknown
  := Identity.reflexivity _.

Example types_base_all_delivers_kleene3_weak_de_morgan
  : forall (v1 : Kleene3) (v2 : Kleene3),
      (! (v1 && v2))%k3_weak = (! v1 || ! v2)%k3_weak
  := Kleene3.Weak.Law.negation.De.Morgan.conjunction.

Example types_base_all_delivers_kleene3_weak_kleene_condition
  : forall (v1 : Kleene3) (v2 : Kleene3), (v1 && ! v1 <= v2 || ! v2)%k3_weak
  := Kleene3.Weak.Law.negation.normality.

Example types_base_all_delivers_kleene3_weak_conjunction_annihilation
  : forall (v : Kleene3),
      (Kleene3.unknown && v)%k3_weak = Kleene3.unknown
    /\ (v && Kleene3.unknown)%k3_weak = Kleene3.unknown
  := Kleene3.Weak.Law.conjunction.annihilativity.

Example types_base_all_delivers_kleene3_weak_disjunction_annihilation
  : forall (v : Kleene3),
      (Kleene3.unknown || v)%k3_weak = Kleene3.unknown
    /\ (v || Kleene3.unknown)%k3_weak = Kleene3.unknown
  := Kleene3.Weak.Law.disjunction.annihilativity.

Example types_base_all_delivers_kleene3_weak_conjunction_unknown_specification
  : forall (v1 : Kleene3) (v2 : Kleene3),
      (v1 && v2)%k3_weak = Kleene3.unknown <-> v1 = Kleene3.unknown \/ v2 = Kleene3.unknown
  := Kleene3.Weak.Law.conjunction.unknown.specification.

Example types_base_all_delivers_kleene3_weak_disjunction_unknown_specification
  : forall (v1 : Kleene3) (v2 : Kleene3),
      (v1 || v2)%k3_weak = Kleene3.unknown <-> v1 = Kleene3.unknown \/ v2 = Kleene3.unknown
  := Kleene3.Weak.Law.disjunction.unknown.specification.

Example types_base_all_delivers_kleene3_weak_conjunction_truth_specification
  : forall (v1 : Kleene3) (v2 : Kleene3),
      (v1 && v2)%k3_weak = Kleene3.true <-> v1 = Kleene3.true /\ v2 = Kleene3.true
  := Kleene3.Weak.Law.conjunction.truth.specification.

Example types_base_all_delivers_kleene3_weak_disjunction_falsity_specification
  : forall (v1 : Kleene3) (v2 : Kleene3),
      (v1 || v2)%k3_weak = Kleene3.false <-> v1 = Kleene3.false /\ v2 = Kleene3.false
  := Kleene3.Weak.Law.disjunction.falsity.specification.

Example types_base_all_delivers_kleene3_weak_information_monotonicity_conjunction
  : forall (v1 : Kleene3) (v1' : Kleene3) (v2 : Kleene3) (v2' : Kleene3),
      (v1 [= v1')%k3 -> (v2 [= v2')%k3 -> (v1 && v2 [= v1' && v2')%k3_weak
  := @Kleene3.Weak.Law.information.monotonicity.conjunction.

Example types_base_all_delivers_kleene3_weak_information_approximation_conjunction
  : forall (v1 : Kleene3) (v2 : Kleene3),
      (Kleene3.Weak.and v1 v2 [= Kleene3.Strong.and v1 v2)%k3
  := Kleene3.Weak.Law.information.approximation.conjunction.

Example types_base_all_delivers_kleene3_weak_information_approximation_disjunction
  : forall (v1 : Kleene3) (v2 : Kleene3),
      (Kleene3.Weak.or v1 v2 [= Kleene3.Strong.or v1 v2)%k3
  := Kleene3.Weak.Law.information.approximation.disjunction.

Example types_base_all_delivers_kleene3_weak_information_approximation_implication
  : forall (v1 : Kleene3) (v2 : Kleene3),
      (Kleene3.Weak.implies v1 v2 [= Kleene3.Strong.implies v1 v2)%k3
  := Kleene3.Weak.Law.information.approximation.implication.

Example types_base_all_delivers_unit
  : Unit
  := Unit.introduction.

Example types_base_all_delivers_empty
  : forall (A : Type), Empty -> A
  := fun (A : Type) . Empty.elimination A.
