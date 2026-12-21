(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Relation.Closure.

Example relation_closure_delivers_specification
  : forall (A : Type) (R : A -> A -> Prop) (x : A) (y : A),
      Closure.Reflexive R x y <-> x = y \/ R x y
  := fun (A : Type) (R : A -> A -> Prop) . Closure.Reflexive.Law.specification.

Example relation_closure_delivers_same
  : forall (A : Type) (R : A -> A -> Prop) (x : A) (y : A), x = y -> Closure.Reflexive R x y
  := fun (A : Type) (R : A -> A -> Prop) (x : A) (y : A) (e : x = y) .
      Closure.Reflexive.Same e.

Example relation_closure_delivers_step
  : forall (A : Type) (R : A -> A -> Prop) (x : A) (y : A), R x y -> Closure.Reflexive R x y
  := fun (A : Type) (R : A -> A -> Prop) (x : A) (y : A) (r : R x y) .
      Closure.Reflexive.Step r.

Example relation_closure_delivers_induction
  : forall (A : Type) (R : A -> A -> Prop) (x : A) (y : A) (P : Closure.Reflexive R x y -> Prop),
      (forall (e : x = y), P (Closure.Reflexive.Same e)) ->
      (forall (r : R x y), P (Closure.Reflexive.Step r)) ->
      forall (t : Closure.Reflexive R x y), P t
  := Closure.Reflexive.induction.

Example relation_closure_delivers_order_classes
  : forall (A : Type) (R : A -> A -> Prop),
      Order.Partial.Strict R -> Order.Total.Strict R -> Order.Partial R -> Order.Total R
      -> Verum
  := fun (A : Type) (R : A -> A -> Prop)
      (_ : Order.Partial.Strict R) (_ : Order.Total.Strict R) (_ : Order.Partial R)
      (_ : Order.Total R) . \verum.

Example relation_closure_delivers_reflexivity
  : forall (A : Type) (R : A -> A -> Prop) (x : A), Closure.Reflexive R x x
  := fun (A : Type) (R : A -> A -> Prop) . Closure.Reflexive.Law.reflexivity.

Example relation_closure_delivers_inclusion
  : forall (A : Type) (R : A -> A -> Prop) (x : A) (y : A), R x y -> Closure.Reflexive R x y
  := fun (A : Type) (R : A -> A -> Prop) . Closure.Reflexive.Law.inclusion.

Example relation_closure_delivers_transitivity
  : forall (A : Type) (R : A -> A -> Prop) (t : Transitive R) (l : A) (m : A) (n : A),
      Closure.Reflexive R l m -> Closure.Reflexive R m n -> Closure.Reflexive R l n
  := fun (A : Type) (R : A -> A -> Prop) (t : Transitive R) .
      Closure.Reflexive.Law.transitivity.

Example relation_closure_delivers_left_absorption
  : forall (A : Type) (R : A -> A -> Prop) (t : Transitive R) (l : A) (m : A) (n : A),
      Closure.Reflexive R l m -> R m n -> R l n
  := fun (A : Type) (R : A -> A -> Prop) (t : Transitive R) (l : A) (m : A) (n : A) .
      Closure.Reflexive.Law.left.absorption.

Example relation_closure_delivers_right_absorption
  : forall (A : Type) (R : A -> A -> Prop) (t : Transitive R) (l : A) (m : A) (n : A),
      R l m -> Closure.Reflexive R m n -> R l n
  := fun (A : Type) (R : A -> A -> Prop) (t : Transitive R) (l : A) (m : A) (n : A) .
      Closure.Reflexive.Law.right.absorption.

Example relation_closure_delivers_antisymmetry
  : forall (A : Type) (R : A -> A -> Prop) (s : Order.Partial.Strict R) (m : A) (n : A),
      Closure.Reflexive R m n -> Closure.Reflexive R n m -> m = n
  := fun (A : Type) (R : A -> A -> Prop) (s : Order.Partial.Strict R) .
      Closure.Reflexive.Law.antisymmetry.

Example relation_closure_delivers_totality
  : forall (A : Type) (R : A -> A -> Prop) (t : Trichotomous R) (m : A) (n : A),
      Closure.Reflexive R m n \/ Closure.Reflexive R n m
  := fun (A : Type) (R : A -> A -> Prop) (t : Trichotomous R) .
      Closure.Reflexive.Law.totality.

Example relation_closure_delivers_negation
  : forall (A : Type) (R : A -> A -> Prop) (s : Order.Total.Strict R) (m : A) (n : A),
      ~ R m n <-> Closure.Reflexive R n m
  := fun (A : Type) (R : A -> A -> Prop) (s : Order.Total.Strict R) .
      Closure.Reflexive.Law.negation.

Example relation_closure_delivers_partial_order
  : forall (A : Type) (R : A -> A -> Prop) (s : Order.Partial.Strict R),
      Order.Partial (Closure.Reflexive R)
  := fun (A : Type) (R : A -> A -> Prop) (s : Order.Partial.Strict R) .
      Closure_Reflexive_partial_order.

Example relation_closure_delivers_total_order
  : forall (A : Type) (R : A -> A -> Prop) (s : Order.Total.Strict R),
      Order.Total (Closure.Reflexive R)
  := fun (A : Type) (R : A -> A -> Prop) (s : Order.Total.Strict R) .
      Closure_Reflexive_total_order.

(* The class fields at the closure are found through the two instances. *)

Example relation_closure_delivers_partial_order_antisymmetry
  : forall (A : Type) (R : A -> A -> Prop) (s : Order.Partial.Strict R) (m : A) (n : A),
      Closure.Reflexive R m n -> Closure.Reflexive R n m -> m = n
  := fun (A : Type) (R : A -> A -> Prop) (s : Order.Partial.Strict R) .
      Antisymmetric.antisymmetry.

Example relation_closure_delivers_total_order_totality
  : forall (A : Type) (R : A -> A -> Prop) (s : Order.Total.Strict R) (m : A) (n : A),
      Closure.Reflexive R m n \/ Closure.Reflexive R n m
  := fun (A : Type) (R : A -> A -> Prop) (s : Order.Total.Strict R) .
      Total.totality.

Example relation_closure_delivers_transitive_inclusion
  : forall (A : Type) (R : A -> A -> Prop) (x : A) (y : A), R x y -> Closure.Transitive R x y
  := @Closure.Transitive.Law.inclusion.

Example relation_closure_delivers_transitive_extension
  : forall (A : Type) (R : A -> A -> Prop) (x : A) (y : A) (z : A),
      R x y -> R y z -> Closure.Transitive R x z
  := fun (A : Type) (R : A -> A -> Prop) (x : A) (y : A) (z : A) (a : R x y) (b : R y z) .
      Closure.Transitive.Extension R x y z a (Closure.Transitive.Step R y z b).

Example relation_closure_delivers_transitive_transitivity
  : forall (A : Type) (R : A -> A -> Prop) (x : A) (y : A) (z : A),
      Closure.Transitive R x y -> Closure.Transitive R y z -> Closure.Transitive R x z
  := fun (A : Type) (R : A -> A -> Prop) . Transitive.transitivity.

Example relation_closure_delivers_transitive_induction
  : forall (A : Type) (R : A -> A -> Prop)
      (P : forall (x : A) (y : A), Closure.Transitive R x y -> Prop),
      (forall (x : A) (y : A) (r : R x y), P x y (Closure.Transitive.Step R x y r)) ->
      (forall (x : A) (y : A) (z : A) (r : R x y) (u : Closure.Transitive R y z),
        P y z u -> P x z (Closure.Transitive.Extension R x y z r u)) ->
      forall (x : A) (y : A) (t : Closure.Transitive R x y), P x y t
  := Closure.Transitive.induction.
