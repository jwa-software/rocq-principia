(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Relation.Order.

Example relation_order_delivers
  : forall (A : Type) (R : A -> A -> Prop),
      Order.Pre R -> Order.Partial.Strict R -> Order.Total.Strict R -> Order.Partial R
      -> Order.Total R -> ~ Falsum -> Verum
  := fun (A : Type) (R : A -> A -> Prop)
      (_ : Order.Pre R) (_ : Order.Partial.Strict R) (_ : Order.Total.Strict R)
      (_ : Order.Partial R) (_ : Order.Total R) (_ : ~ Falsum) . \verum.

Example relation_order_delivers_preorder_reflexivity
  : forall (A : Type) (R : A -> A -> Prop) (p : Order.Pre R) (x : A), R x x
  := fun (A : Type) (R : A -> A -> Prop) (p : Order.Pre R) . Reflexive.reflexivity.

Example relation_order_delivers_preorder_transitivity
  : forall (A : Type) (R : A -> A -> Prop) (p : Order.Pre R) (x : A) (y : A) (z : A),
      R x y -> R y z -> R x z
  := fun (A : Type) (R : A -> A -> Prop) (p : Order.Pre R) . Transitive.transitivity.

Example relation_order_delivers_partial_order_preorder
  : forall (A : Type) (R : A -> A -> Prop), Order.Partial R -> Order.Pre R
  := fun (A : Type) (R : A -> A -> Prop) (p : Order.Partial R) . Order.Partial.pre_order.

Example relation_order_delivers_trichotomy
  : forall (A : Type) (R : A -> A -> Prop) (s : Order.Total.Strict R) (x : A) (y : A),
      R x y \/ x = y \/ R y x
  := fun (A : Type) (R : A -> A -> Prop) (s : Order.Total.Strict R) (x : A) (y : A) .
      Trichotomous.trichotomy x y.

Example relation_order_delivers_projections
  : forall (A : Type) (R : A -> A -> Prop) (t : Order.Total R) (x : A) (y : A),
      R x y \/ R y x
  := fun (A : Type) (R : A -> A -> Prop) (t : Order.Total R) (x : A) (y : A) .
      Total.totality x y.

Example relation_order_delivers_partial_order_reflexivity
  : forall (A : Type) (R : A -> A -> Prop) (p : Order.Partial R) (x : A), R x x
  := fun (A : Type) (R : A -> A -> Prop) (p : Order.Partial R) . Reflexive.reflexivity.

Example relation_order_delivers_partial_order_antisymmetry
  : forall (A : Type) (R : A -> A -> Prop) (p : Order.Partial R) (x : A) (y : A),
      R x y -> R y x -> x = y
  := fun (A : Type) (R : A -> A -> Prop) (p : Order.Partial R) . Antisymmetric.antisymmetry.

Example relation_order_delivers_partial_order_transitivity
  : forall (A : Type) (R : A -> A -> Prop) (p : Order.Partial R) (x : A) (y : A) (z : A),
      R x y -> R y z -> R x z
  := fun (A : Type) (R : A -> A -> Prop) (p : Order.Partial R) . Transitive.transitivity.

Example relation_order_delivers_strict_partial_order_irreflexivity
  : forall (A : Type) (R : A -> A -> Prop) (s : Order.Partial.Strict R) (x : A), ~ R x x
  := fun (A : Type) (R : A -> A -> Prop) (s : Order.Partial.Strict R) . Irreflexive.irreflexivity.

Example relation_order_delivers_strict_partial_order_transitivity
  : forall (A : Type) (R : A -> A -> Prop) (s : Order.Partial.Strict R) (x : A) (y : A) (z : A),
      R x y -> R y z -> R x z
  := fun (A : Type) (R : A -> A -> Prop) (s : Order.Partial.Strict R) . Transitive.transitivity.

Example relation_order_delivers_strict_partial_order_asymmetry
  : forall (A : Type) (R : A -> A -> Prop) (s : Order.Partial.Strict R) (x : A) (y : A),
      R x y -> ~ R y x
  := fun (A : Type) (R : A -> A -> Prop) (s : Order.Partial.Strict R) .
      Order.Partial.Strict.Law.asymmetry.

Example relation_order_delivers_strict_total_order_asymmetry
  : forall (A : Type) (R : A -> A -> Prop) (s : Order.Total.Strict R) (x : A) (y : A),
      R x y -> ~ R y x
  := fun (A : Type) (R : A -> A -> Prop) (s : Order.Total.Strict R) .
      Order.Partial.Strict.Law.asymmetry.

Example relation_order_delivers_strict_total_order_irreflexivity
  : forall (A : Type) (R : A -> A -> Prop) (s : Order.Total.Strict R) (x : A), ~ R x x
  := fun (A : Type) (R : A -> A -> Prop) (s : Order.Total.Strict R) . Irreflexive.irreflexivity.

Example relation_order_delivers_total_order_reflexivity
  : forall (A : Type) (R : A -> A -> Prop) (t : Order.Total R) (x : A), R x x
  := fun (A : Type) (R : A -> A -> Prop) (t : Order.Total R) . Reflexive.reflexivity.
