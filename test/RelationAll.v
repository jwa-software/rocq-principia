(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.All.
From Principia Require Import Relation.All.
From principia_test Require Import Refusal.

Example relation_all_delivers
  : forall (A : Type) (R : A -> A -> Prop),
      Reflexive R -> Irreflexive R -> Symmetric R
      -> Antisymmetric R -> Transitive R -> Total R -> Trichotomous R
      -> Equivalence R -> Order.Pre R -> Order.Partial.Strict R -> Order.Total.Strict R
      -> Order.Partial R -> Order.Total R -> ~ Falsum -> Verum
  := fun (A : Type) (R : A -> A -> Prop)
      (_ : Reflexive R) (_ : Irreflexive R) (_ : Symmetric R)
      (_ : Antisymmetric R) (_ : Transitive R) (_ : Total R) (_ : Trichotomous R)
      (_ : Equivalence R) (_ : Order.Pre R) (_ : Order.Partial.Strict R)
      (_ : Order.Total.Strict R) (_ : Order.Partial R) (_ : Order.Total R) (_ : ~ Falsum) . I.

Example relation_all_delivers_well_founded
  : forall (A : Type) (R : A -> A -> Prop), WF R -> Verum
  := fun (A : Type) (R : A -> A -> Prop) (_ : WF R) . I.

Example relation_all_delivers_accessibility
  : forall (A : Type) (R : A -> A -> Prop) (w : WF R) (x : A),
      Accessible R x
  := fun (A : Type) (R : A -> A -> Prop) (w : WF R) (x : A) .
      WF.accessibility x.

Example relation_all_delivers_accessible_descend
  : forall (A : Type) (R : A -> A -> Prop) (x : A) (y : A),
      Accessible R x -> R y x -> Accessible R y
  := fun (A : Type) (R : A -> A -> Prop) (x : A) (y : A) . Accessible.descend.

Example relation_all_delivers_well_founded_recursion
  : forall (A : Type) (R : A -> A -> Prop) (w : WF R) (x : A), Verum
  := fun (A : Type) (R : A -> A -> Prop) (w : WF R) .
      WF.recursion (fun (x : A) (_ : forall (y : A), R y x -> Verum) . I).

Example relation_all_delivers_well_founded_induced_preservation
  : forall (A : Type) (B : Type) (f : A -> B) (R : B -> B -> Prop),
      WF R -> WF (Induced R f)
  := fun (A : Type) (B : Type) (f : A -> B) (R : B -> B -> Prop) .
      WF.induced.preservation R f.

Example relation_all_delivers_induced_rules
  : forall (A : Type) (B : Type) (f : A -> B) (R : B -> B -> Prop) (y : A) (x : A),
      (R (f y) (f x) -> Induced R f y x) /\ (Induced R f y x -> R (f y) (f x))
  := fun (A : Type) (B : Type) (f : A -> B) (R : B -> B -> Prop) (y : A) (x : A) .
      conjoin Induced.Law.introduction, Induced.Law.elimination.

Example relation_all_delivers_extensional
  : forall (A : Type) (R : A -> A -> Prop) (P : A -> Type) (step : Induction.Step R P),
      Induction.Step.Extensional step -> Verum
  := fun (A : Type) (R : A -> A -> Prop) (P : A -> Type) (step : Induction.Step R P)
      (_ : Induction.Step.Extensional step) . I.

Example relation_all_delivers_accessible_recursion_independence
  : forall (A : Type) (R : A -> A -> Prop) (P : A -> Type) (step : Induction.Step R P),
      Induction.Step.Extensional step ->
      (forall (x : A) (a : Accessible R x) (b : Accessible R x),
        Accessible.recursion step x a = Accessible.recursion step x b)
  := fun (A : Type) (R : A -> A -> Prop) (P : A -> Type) (step : Induction.Step R P) .
      Accessible.Law.recursion.independence.

Example relation_all_delivers_well_founded_recursion_unfolding
  : forall (A : Type) (R : A -> A -> Prop) (P : A -> Type) (W : WF R)
      (step : Induction.Step R P),
      Induction.Step.Extensional step ->
      (forall (x : A),
        WF.recursion step x
        = step x (fun (y : A) (r : R y x) . WF.recursion step y))
  := fun (A : Type) (R : A -> A -> Prop) (P : A -> Type) (W : WF R)
      (step : Induction.Step R P) .
      WF.Law.recursion.unfolding.

Example relation_all_delivers_order_projections
  : forall (A : Type) (R : A -> A -> Prop) (t : Order.Total R) (x : A),
      R x x
  := fun (A : Type) (R : A -> A -> Prop) (t : Order.Total R) (x : A) .
      Reflexive.reflexivity x.

Example relation_all_delivers_projections
  : forall (A : Type) (R : A -> A -> Prop) (e : Equivalence R) (x : A),
      R x x
  := fun (A : Type) (R : A -> A -> Prop) (e : Equivalence R) (x : A) .
      Reflexive.reflexivity x.

Example relation_all_delivers_identity_instance
  : forall (A : Type) (x : A) (y : A), x = y -> y = x
  := fun (A : Type) (x : A) (y : A) . Symmetric.symmetry x y.

Example relation_all_delivers_biconditional_instance
  : forall (P : Prop) (Q : Prop) (S : Prop),
      (P <-> Q) -> (Q <-> S) -> (P <-> S)
  := fun (P : Prop) (Q : Prop) (S : Prop) . Transitive.transitivity P Q S.

Example relation_all_delivers_equivalence_reflexivity
  : forall (A : Type) (R : A -> A -> Prop) (e : Equivalence R) (x : A), R x x
  := fun (A : Type) (R : A -> A -> Prop) (e : Equivalence R) . Reflexive.reflexivity.

Example relation_all_delivers_equivalence_symmetry
  : forall (A : Type) (R : A -> A -> Prop) (e : Equivalence R) (x : A) (y : A),
      R x y -> R y x
  := fun (A : Type) (R : A -> A -> Prop) (e : Equivalence R) . Symmetric.symmetry.

Example relation_all_delivers_equivalence_transitivity
  : forall (A : Type) (R : A -> A -> Prop) (e : Equivalence R) (x : A) (y : A) (z : A),
      R x y -> R y z -> R x z
  := fun (A : Type) (R : A -> A -> Prop) (e : Equivalence R) . Transitive.transitivity.

Example relation_all_delivers_closure
  : forall (A : Type) (R : A -> A -> Prop) (s : Order.Total.Strict R) (m : A) (n : A),
      (~ R m n <-> Closure.Reflexive R n m) /\ Order.Total (Closure.Reflexive R)
  := fun (A : Type) (R : A -> A -> Prop) (s : Order.Total.Strict R) (m : A) (n : A) .
      conjoin (Closure.Reflexive.Law.negation m n), Closure_Reflexive_total_order.

Example relation_all_delivers_induced_reflexivity
  : forall (A : Type) (B : Type) (f : A -> B) (R : B -> B -> Prop),
      Reflexive R -> Reflexive (Induced R f)
  := fun (A : Type) (B : Type) (f : A -> B) (R : B -> B -> Prop) .
      Induced.Law.reflexivity R f.

Example relation_all_delivers_induced_irreflexivity
  : forall (A : Type) (B : Type) (f : A -> B) (R : B -> B -> Prop),
      Irreflexive R -> Irreflexive (Induced R f)
  := fun (A : Type) (B : Type) (f : A -> B) (R : B -> B -> Prop) .
      Induced.Law.irreflexivity R f.

Example relation_all_delivers_induced_symmetry
  : forall (A : Type) (B : Type) (f : A -> B) (R : B -> B -> Prop),
      Symmetric R -> Symmetric (Induced R f)
  := fun (A : Type) (B : Type) (f : A -> B) (R : B -> B -> Prop) .
      Induced.Law.symmetry R f.

Example relation_all_delivers_induced_transitivity
  : forall (A : Type) (B : Type) (f : A -> B) (R : B -> B -> Prop),
      Transitive R -> Transitive (Induced R f)
  := fun (A : Type) (B : Type) (f : A -> B) (R : B -> B -> Prop) .
      Induced.Law.transitivity R f.

Example relation_all_delivers_lattice
  : forall (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A),
      Lattice le meet join -> Order.Pre le
  := fun (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (L : Lattice le meet join) . Lattice.pre.

Example relation_all_delivers_lattice_below
  : forall (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (L : Lattice le meet join) (a : A) (b : A),
      (a [= b)%lattice = le a b
  := fun (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (L : Lattice le meet join) (a : A) (b : A) .
      Identity.reflexivity (le a b).

Example relation_all_delivers_lattice_strictly_below
  : forall (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (L : Lattice le meet join) (a : A) (b : A),
      (a [[ b)%lattice = (a [= b /\ ~ (b [= a))%lattice
  := fun (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (L : Lattice le meet join) (a : A) (b : A) .
      Identity.reflexivity (Lattice.StrictlyBelow a b).

Example relation_all_delivers_lattice_equivalent
  : forall (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (L : Lattice le meet join) (a : A) (b : A),
      Lattice.Equivalent a b = (a [= b /\ b [= a)%lattice
  := fun (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (L : Lattice le meet join) (a : A) (b : A) .
      Identity.reflexivity (Lattice.Equivalent a b).

Example relation_all_delivers_lattice_bounds
  : forall (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (L : Lattice le meet join) (a : A) (b : A) (c : A),
      (meet a b [= a /\ meet a b [= b)%lattice
      /\ (a [= join a b /\ b [= join a b)%lattice
      /\ ((c [= a)%lattice -> (c [= b)%lattice -> (c [= meet a b)%lattice)
      /\ ((a [= c)%lattice -> (b [= c)%lattice -> (join a b [= c)%lattice)
  := fun (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (L : Lattice le meet join) (a : A) (b : A) (c : A) .
      conjoin
        (conjoin (Lattice.Law.meeting.left.intensivity a b), (Lattice.Law.meeting.right.intensivity a b)),
        (conjoin
          (conjoin (Lattice.Law.joining.left.extensivity a b), (Lattice.Law.joining.right.extensivity a b)),
          (conjoin (Lattice.Law.meeting.universality a b c), (Lattice.Law.joining.universality a b c))).

Example relation_all_delivers_lattice_meeting_laws
  : forall (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (L : Lattice le meet join) (a : A) (a' : A) (b : A) (b' : A) (c : A),
      Lattice.Equivalent (meet a b) (meet b a)
      /\ Lattice.Equivalent (meet (meet a b) c) (meet a (meet b c))
      /\ Lattice.Equivalent (meet a a) a
      /\ ((a [= a')%lattice -> (b [= b')%lattice -> (meet a b [= meet a' b')%lattice)
  := fun (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (L : Lattice le meet join) (a : A) (a' : A) (b : A) (b' : A) (c : A) .
      conjoin
        (Lattice.Law.meeting.commutativity a b),
        (conjoin
          (Lattice.Law.meeting.associativity a b c),
          (conjoin (Lattice.Law.meeting.idempotence a), (Lattice.Law.meeting.monotonicity a a' b b'))).

Example relation_all_delivers_lattice_duality
  : forall (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A),
      Lattice le meet join -> Lattice (fun (a : A) (b : A) . le b a) join meet
  := fun (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A) .
      Lattice.Law.duality.

Example relation_all_delivers_lattice_joining_laws
  : forall (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (L : Lattice le meet join) (a : A) (a' : A) (b : A) (b' : A) (c : A),
      Lattice.Equivalent (join a b) (join b a)
      /\ Lattice.Equivalent (join (join a b) c) (join a (join b c))
      /\ Lattice.Equivalent (join a a) a
      /\ ((a [= a')%lattice -> (b [= b')%lattice -> (join a b [= join a' b')%lattice)
  := fun (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (L : Lattice le meet join) (a : A) (a' : A) (b : A) (b' : A) (c : A) .
      conjoin
        (Lattice.Law.joining.commutativity a b),
        (conjoin
          (Lattice.Law.joining.associativity a b c),
          (conjoin (Lattice.Law.joining.idempotence a), (Lattice.Law.joining.monotonicity a a' b b'))).

Example relation_all_delivers_lattice_absorption
  : forall (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (L : Lattice le meet join) (a : A) (b : A),
      Lattice.Equivalent (meet a (join a b)) a /\ Lattice.Equivalent (join a (meet a b)) a
  := fun (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (L : Lattice le meet join) (a : A) (b : A) .
      conjoin (Lattice.Law.meeting.absorption a b), (Lattice.Law.joining.absorption a b).

Example relation_all_delivers_lattice_equivalence
  : forall (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (L : Lattice le meet join) (a : A) (b : A) (c : A),
      Lattice.Equivalent a a
      /\ (Lattice.Equivalent a b -> Lattice.Equivalent b a)
      /\ (Lattice.Equivalent a b -> Lattice.Equivalent b c -> Lattice.Equivalent a c)
  := fun (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (L : Lattice le meet join) (a : A) (b : A) (c : A) .
      conjoin
        (Lattice.Law.equivalence.reflexivity a),
        (conjoin (Lattice.Law.equivalence.symmetry a b), (Lattice.Law.equivalence.transitivity a b c)).

Example relation_all_delivers_lattice_antisymmetry
  : forall (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (L : Lattice le meet join) (P : Order.Partial le) (a : A) (b : A),
      Lattice.Equivalent a b -> a = b
  := fun (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (L : Lattice le meet join) (P : Order.Partial le) . Lattice.Law.equivalence.antisymmetry.

Example relation_all_delivers_lattice_instances
  : forall (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A),
      Lattice le meet join -> Order.Partial le
      -> (Semi.Group meet /\ Commutative meet /\ Idempotent meet)
      /\ (Semi.Group join /\ Commutative join /\ Idempotent join)
  := fun (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (L : Lattice le meet join) (P : Order.Partial le) .
      conjoin
        (conjoin
          Lattice_meet_semi_group,
          (conjoin Lattice_meet_commutative, Lattice_meet_idempotent)),
        (conjoin
          Lattice_join_semi_group,
          (conjoin Lattice_join_commutative, Lattice_join_idempotent)).

Example relation_all_delivers_lattice_equalities
  : forall (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (L : Lattice le meet join) (P : Order.Partial le) (a : A) (b : A),
      meet a b = meet b a /\ join a a = a
  := fun (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (L : Lattice le meet join) (P : Order.Partial le) (a : A) (b : A) .
      conjoin (Commutative.commutativity a b), (Idempotent.idempotence a).

Example relation_all_delivers_lattice_bounded_below
  : forall (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (bottom : A),
      Lattice.Bounded.Below le meet join bottom -> Lattice le meet join
  := fun (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (bottom : A) (B : Lattice.Bounded.Below le meet join bottom) .
      Lattice.Bounded.Below.lattice.

Example relation_all_delivers_lattice_bounded_below_laws
  : forall (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (bottom : A) (B : Lattice.Bounded.Below le meet join bottom) (a : A),
      (bottom [= a)%lattice
      /\ Lattice.Equivalent (meet a bottom) bottom
      /\ Lattice.Equivalent (join a bottom) a
  := fun (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (bottom : A) (B : Lattice.Bounded.Below le meet join bottom) (a : A) .
      conjoin
        (Lattice.Bounded.Below.bottom a),
        (conjoin
          (Lattice.Bounded.Below.Law.meeting.right.annihilation a),
          (Lattice.Bounded.Below.Law.joining.right.identity a)).

Example relation_all_delivers_lattice_bounded_above
  : forall (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (top : A),
      Lattice.Bounded.Above le meet join top -> Lattice le meet join
  := fun (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (top : A) (B : Lattice.Bounded.Above le meet join top) .
      Lattice.Bounded.Above.lattice.

Example relation_all_delivers_lattice_bounded_above_laws
  : forall (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (top : A) (B : Lattice.Bounded.Above le meet join top) (a : A),
      (a [= top)%lattice
      /\ Lattice.Equivalent (meet a top) a
      /\ Lattice.Equivalent (join a top) top
  := fun (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (top : A) (B : Lattice.Bounded.Above le meet join top) (a : A) .
      conjoin
        (Lattice.Bounded.Above.top a),
        (conjoin
          (Lattice.Bounded.Above.Law.meeting.right.identity a),
          (Lattice.Bounded.Above.Law.joining.right.annihilation a)).

Example relation_all_delivers_lattice_bounded
  : forall (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (bottom : A) (top : A),
      Lattice.Bounded le meet join bottom top
      -> Lattice.Bounded.Below le meet join bottom /\ Lattice.Bounded.Above le meet join top
  := fun (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (bottom : A) (top : A) (B : Lattice.Bounded le meet join bottom top) .
      conjoin Lattice.Bounded.below, Lattice.Bounded.above.

Example relation_all_delivers_lattice_distributive
  : forall (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A),
      Lattice.Distributive le meet join -> Lattice le meet join
  := fun (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (D : Lattice.Distributive le meet join) .
      Lattice.Distributive.lattice.

Example relation_all_delivers_lattice_distributive_laws
  : forall (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (D : Lattice.Distributive le meet join) (a : A) (b : A) (c : A),
      Lattice.Equivalent (meet a (join b c)) (join (meet a b) (meet a c))
      /\ Lattice.Equivalent (join a (meet b c)) (meet (join a b) (join a c))
  := fun (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (D : Lattice.Distributive le meet join) (a : A) (b : A) (c : A) .
      conjoin
        (Lattice.Distributive.Law.meeting.left.distributivity.over.joining a b c),
        (Lattice.Distributive.Law.joining.left.distributivity.over.meeting a b c).

Example relation_all_delivers_lattice_infimum
  : forall (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (L : Lattice le meet join) (S : A -> Prop) (m : A),
      Lattice.Infimum S m
      = (forall (c : A), (c [= m)%lattice <-> (forall (a : A), S a -> (c [= a)%lattice))
  := fun (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (L : Lattice le meet join) (S : A -> Prop) (m : A) .
      Identity.reflexivity (Lattice.Infimum S m).

Example relation_all_delivers_lattice_supremum
  : forall (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (L : Lattice le meet join) (S : A -> Prop) (m : A),
      Lattice.Supremum S m
      = (forall (c : A), (m [= c)%lattice <-> (forall (a : A), S a -> (a [= c)%lattice))
  := fun (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (L : Lattice le meet join) (S : A -> Prop) (m : A) .
      Identity.reflexivity (Lattice.Supremum S m).

Example relation_all_delivers_lattice_monotone
  : forall (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (L : Lattice le meet join) (f : A -> A),
      Lattice.Monotone f = (forall (a : A) (b : A), (a [= b)%lattice -> (f a [= f b)%lattice)
  := fun (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (L : Lattice le meet join) (f : A -> A) .
      Identity.reflexivity (Lattice.Monotone f).

Example relation_all_delivers_lattice_fixed
  : forall (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (L : Lattice le meet join) (f : A -> A) (x : A),
      Lattice.Fixed f x = Lattice.Equivalent (f x) x
  := fun (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (L : Lattice le meet join) (f : A -> A) (x : A) .
      Identity.reflexivity (Lattice.Fixed f x).

Example relation_all_delivers_lattice_complete
  : forall (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A),
      Lattice.Complete le meet join -> Lattice le meet join
  := fun (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (C : Lattice.Complete le meet join) .
      Lattice.Complete.lattice.

Example relation_all_delivers_lattice_complete_laws
  : forall (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (C : Lattice.Complete le meet join) (S : A -> Prop),
      (forsome (m : A), Lattice.Infimum S m) /\ (forsome (m : A), Lattice.Supremum S m)
  := fun (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (C : Lattice.Complete le meet join) (S : A -> Prop) .
      conjoin (Lattice.Complete.infimum S), (Lattice.Complete.supremum S).

Example relation_all_delivers_lattice_complete_duality
  : forall (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A),
      Lattice.Complete le meet join -> Lattice.Complete (fun (a : A) (b : A) . le b a) join meet
  := fun (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A) .
      Lattice.Complete.Law.duality.

Example relation_all_delivers_lattice_complete_knaster_tarski
  : forall (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (C : Lattice.Complete le meet join) (f : A -> A),
      Lattice.Monotone f
      -> (forsome (x : A),
            Lattice.Fixed f x /\ (forall (y : A), Lattice.Fixed f y -> (x [= y)%lattice))
      /\ (forsome (x : A),
            Lattice.Fixed f x /\ (forall (y : A), Lattice.Fixed f y -> (y [= x)%lattice))
  := fun (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (C : Lattice.Complete le meet join) (f : A -> A) (monotone : Lattice.Monotone f) .
      conjoin
        (Lattice.Complete.Law.Knaster.Tarski.minimum f monotone),
        (Lattice.Complete.Law.Knaster.Tarski.maximum f monotone).

Example relation_all_delivers_euclid_below
  : forall (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (L : Lattice le meet join) (a : A) (b : A) (c : A) (d : A),
      (a [= b)%lattice -> b = c -> (c [= d)%lattice -> (a [= d)%lattice.
Proof.
  intros A le meet join L a b c d h e k.
  euclid &a
    [= &b   per &h
    =  &c   per &e
    [= &d   per &k.
Qed.

Example relation_all_delivers_euclid_below_by_laws
  : forall (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (L : Lattice le meet join) (a : A) (b : A) (c : A),
      (meet (meet a b) c [= a)%lattice.
Proof.
  intros A le meet join L a b c.
  euclid &meet (&meet &a &b) &c
    [= &meet &a &b   per Lattice.Law.meeting.left.intensivity (&meet &a &b) &c
    [= &a            per Lattice.Law.meeting.left.intensivity &a &b.
Qed.

Example relation_all_delivers_euclid_strictly_below
  : forall (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (L : Lattice le meet join) (a : A) (b : A) (c : A),
      a = b -> (b [[ c)%lattice -> (a [[ c)%lattice.
Proof.
  intros A le meet join L a b c e h.
  euclid &a
    =  &b   per &e
    [[ &c   per &h
    |- s.
  ipso &s.
Qed.

Example relation_all_delivers_euclid_strictly_below_chain
  : forall (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (L : Lattice le meet join) (a : A) (b : A) (c : A),
      (a [[ b)%lattice -> (b [[ c)%lattice -> (a [[ c)%lattice.
Proof.
  intros A le meet join L a b c s t.
  euclid &a
    [[ &b   per &s
    [[ &c   per &t.
Qed.

Example relation_all_delivers_euclid_strictly_below_with_below
  : forall (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (L : Lattice le meet join) (a : A) (b : A) (c : A) (d : A),
      (a [= b)%lattice -> (b [[ c)%lattice -> (c [= d)%lattice -> (a [[ d)%lattice.
Proof.
  intros A le meet join L a b c d u s w.
  euclid &a
    [= &b   per &u
    [[ &c   per &s
    [= &d   per &w.
Qed.

Example relation_all_delivers_euclid_lattice_refusing
  : forall (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (L : Lattice le meet join) (a : A) (b : A) (c : A),
      (a [[ b)%lattice -> (b [= c)%lattice -> (b [= c)%lattice.
Proof.
  intros A le meet join L a b c s w.
  refuses "euclid, step 1: s proves (Lattice.StrictlyBelow a b), which is not (Lattice.Below a b)"
    euclid &a
    [= &b   per &s
    |- h.
  refuses "euclid, step 1: w proves (Lattice.Below b c), which is not (Lattice.StrictlyBelow a b)"
    euclid &a
    [[ &b   per &w
    |- h.
  refuses "euclid, step 1: s proves (Lattice.StrictlyBelow a b), and Lattice.StrictlyBelow has no
           instance of @Order.Partial.Strict.T; write the step with the relation's own symbol"
    euclid &a
    < &b   per &s
    |- h.
  refuses "euclid, step 1: w proves (Lattice.Below b c), and Lattice.Below has no instance of
           @Order.Partial.Strict.T; write the step with the relation's own symbol"
    euclid &b
    <= &c   per &w
    |- h.
  euclid &b
    [= &c   per &w.
Qed.

Example relation_all_delivers_lattice_order_strict_laws
  : forall (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (L : Lattice le meet join) (a : A) (b : A) (c : A),
      ((a [[ b)%lattice -> (b [[ c)%lattice -> (a [[ c)%lattice)
      /\ ((a [= b)%lattice -> (b [[ c)%lattice -> (a [[ c)%lattice)
      /\ ((a [[ b)%lattice -> (b [= c)%lattice -> (a [[ c)%lattice)
  := fun (A : Type) (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A)
      (L : Lattice le meet join) (a : A) (b : A) (c : A) .
      conjoin
        (Lattice.Law.order.strict.transitivity a b c),
        (conjoin
          Lattice.Law.order.strict.left.absorption,
          Lattice.Law.order.strict.right.absorption).
