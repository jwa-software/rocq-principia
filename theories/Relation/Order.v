(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Export Core.All.
From Principia Require Export Relation.Antisymmetric.
From Principia Require Export Relation.Irreflexive.
From Principia Require Export Relation.Reflexive.
From Principia Require Export Relation.Total.
From Principia Require Export Relation.Transitive.
From Principia Require Export Relation.Trichotomous.

(* The orders are read under [Order]: [Order.Pre R] is a preorder,
 * [Order.Partial R] a partial order, [Order.Total.Strict R] a strict total
 * order. Inside [Module Order] the name [Total] is [Order.Total], so the
 * property of totality is written [Relation.Total.Total].
 *)
Module Order. (* Order *)

Module Pre. (* Order.Pre *)

(* Order.Pre.T *)
Class T {A : \Universe} (R : A -> A -> \Prop) : \Prop :=
  { reflexivity  :: Reflexive  R
  ; transitivity :: Transitive R }.

#[global]
Hint Mode T ! - : typeclass_instances.

#[export]
Abbreviation Pre := T.

End Pre. (* Order.Pre *)

#[export]
Abbreviation Pre := Pre.T.

Module Partial. (* Order.Partial *)

(* Order.Partial.T *)
Class T {A : \Universe} (R : A -> A -> \Prop) : \Prop :=
  { pre_order    :: Order.Pre     R
  ; antisymmetry :: Antisymmetric R }.

#[global]
Hint Mode T ! - : typeclass_instances.

#[export]
Abbreviation Partial := T.

Module Strict. (* Order.Partial.Strict *)

(* Order.Partial.Strict.T *)
Class T {A : \Universe} (R : A -> A -> \Prop) : \Prop :=
  { irreflexivity :: Irreflexive R
  ; transitivity  :: Transitive  R }.

#[global]
Hint Mode T ! - : typeclass_instances.

#[export]
Abbreviation Strict := T.

Module Law. (* Order.Partial.Strict.Law *)

(* From [R x y] and [R y x], transitivity gives [R x x], which irreflexivity
 * refuses.
 *)
(* Order.Partial.Strict.Law.asymmetry *)
Theorem asymmetry
  : \forall {A : \Universe} {R : A -> A -> \Prop} {S : Strict R} (x : A) (y : A),
      R x y -> \neg R y x.
Proof.
  intros A R S x y forward.
  unfold (\neg _) in |- *.
  intro backward.
  ex (Irreflexive.irreflexivity &x (Transitive.transitivity &x &y &x &forward &backward))
    quodlibet.
Qed.

End Law. (* Order.Partial.Strict.Law *)

End Strict. (* Order.Partial.Strict *)

#[export]
Abbreviation Strict := Strict.T.

End Partial. (* Order.Partial *)

#[export]
Abbreviation Partial := Partial.T.

Module Total. (* Order.Total *)

(* Order.Total.T *)
Class T {A : \Universe} (R : A -> A -> \Prop) : \Prop :=
  { partial_order :: Order.Partial        R
  ; totality      :: Relation.Total.Total R }.

#[global]
Hint Mode T ! - : typeclass_instances.

#[export]
Abbreviation Total := T.

Module Strict. (* Order.Total.Strict *)

(* Order.Total.Strict.T *)
Class T {A : \Universe} (R : A -> A -> \Prop) : \Prop :=
  { strict_partial_order :: Order.Partial.Strict R
  ; trichotomy           :: Trichotomous         R }.

#[global]
Hint Mode T ! - : typeclass_instances.

#[export]
Abbreviation Strict := T.

End Strict. (* Order.Total.Strict *)

#[export]
Abbreviation Strict := Strict.T.

End Total. (* Order.Total *)

#[export]
Abbreviation Total := Total.T.

End Order. (* Order *)

#[export]
Existing Instance Order.Pre.reflexivity.
#[export]
Existing Instance Order.Pre.transitivity.
#[export]
Existing Instance Order.Partial.pre_order.
#[export]
Existing Instance Order.Partial.antisymmetry.
#[export]
Existing Instance Order.Partial.Strict.irreflexivity.
#[export]
Existing Instance Order.Partial.Strict.transitivity.
#[export]
Existing Instance Order.Total.partial_order.
#[export]
Existing Instance Order.Total.totality.
#[export]
Existing Instance Order.Total.Strict.strict_partial_order.
#[export]
Existing Instance Order.Total.Strict.trichotomy.
