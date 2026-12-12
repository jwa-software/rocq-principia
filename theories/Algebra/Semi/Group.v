(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Export Algebra.Associative.
From Principia Require Import Algebra.Magma.
From Principia Require Import Core.All.

Module Semi. (* Semi *)

Module Group. (* Semi.Group *)

(* Semi.Group.T *)
Class T {A : \Universe} (op : A -> A -> A) : \Prop :=
  { magma
    :: Magma op
  ; associativity
    :: Associative op }.

#[global]
Hint Mode T ! - : typeclass_instances.

#[export]
Abbreviation Group := T.

Module Law. (* Semi.Group.Law *)

(* Semi.Group.Law.reassociation *)
Theorem reassociation
  : \forall {A : \Universe} {op : A -> A -> A} {S : Group op} (w : A) (x : A) (y : A) (z : A),
      op (op w x) (op y z) = op w (op (op x y) z).
Proof.
  intros A op S w x y z.
  leibniz?
    (Associative.associativity &w &x (&op &y &z)),
    (Associative.associativity &x &y &z)
    in |- *.
  quod idem est.
Qed.

End Law. (* Semi.Group.Law *)

Module Homomorphism. (* Semi.Group.Homomorphism *)

(* [f] carries the operation of one side to that of the other. As
 * [Commutative] does, the class names the operations only and holds no
 * [Semi.Group] of either side.
 *)
(* Semi.Group.Homomorphism.T *)
Class T {A : \Universe} {B : \Universe} (op : A -> A -> A) (op' : B -> B -> B) (f : A -> B)
  : \Prop :=
  { preservation
    : \forall (x : A) (y : A), f (op x y) = op' (f x) (f y) }.

#[global]
Hint Mode T ! - - - - : typeclass_instances.

#[export]
Abbreviation Homomorphism := T.

Module Law. (* Semi.Group.Homomorphism.Law *)

(* Semi.Group.Homomorphism.Law.identity *)
Theorem identity
  : \forall {A : \Universe} {op : A -> A -> A}, Homomorphism op op (\fun (x : A) . x).
Proof.
  intros A op.
  ipso {| preservation := \fun (x : A) (y : A) . Identity.reflexivity (op x y) |}.
Qed.

(* Semi.Group.Homomorphism.Law.composition *)
Theorem composition
  : \forall {A : \Universe} {B : \Universe} {C : \Universe}
      {op : A -> A -> A} {op' : B -> B -> B} {op'' : C -> C -> C} {f : A -> B} {g : B -> C},
      Homomorphism op op' f
      -> Homomorphism op' op'' g
      -> Homomorphism op op'' (\fun (x : A) . g (f x)).
Proof.
  intros A B C op op' op'' f g F G.
  match &F with | fp end.
  match &G with | gp end.
  lemma product
    : \forall (x : &A) (y : &A), &g (&f (&op x y)) = &op'' (&g (&f x)) (&g (&f y)).
  {
    intros x y.
    leibniz
      -> (&fp &x &y),
      -> (&gp (&f &x) (&f &y))
      in |- *.
    quod idem est.
  }
  ipso {| preservation := &product |}.
Qed.

End Law. (* Semi.Group.Homomorphism.Law *)

End Homomorphism. (* Semi.Group.Homomorphism *)

#[export]
Abbreviation Homomorphism := Homomorphism.T.

End Group. (* Semi.Group *)

#[export]
Abbreviation Group := Group.T.

End Semi. (* Semi *)

#[export]
Existing Instance Semi.Group.magma.
#[export]
Existing Instance Semi.Group.associativity.
