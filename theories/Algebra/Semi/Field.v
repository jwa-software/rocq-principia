(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Commutative.
From Principia Require Import Algebra.Monoid.
From Principia Require Import Algebra.Semi.Group.
From Principia Require Import Algebra.Semi.Ring.
From Principia Require Import Core.All.

Module Semi. (* Semi *)

Module Field. (* Semi.Field *)

(* A commutative semiring in which every value but [zero] has an inverse
 * under [mul]. [inverse] is a function on all of [A]: its value at [zero]
 * is the instance's to choose, and no law speaks of it.
 *)
(* Semi.Field.T *)
Class T {A : \Universe}
        (add : A -> A -> A) (zero : A) (mul : A -> A -> A) (one : A) (inverse : A -> A)
        : \Prop :=
  { semi_ring
    :: Semi.Ring add zero mul one
  ; commutativity
    :: Commutative mul
  ; inversion
    : \forall (x : A), \neg (x = zero) -> mul x (inverse x) = one
  ; nontriviality
    : \neg (zero = one) }.

#[global]
Hint Mode T ! - - - - - : typeclass_instances.

#[export]
Abbreviation Field := T.

Module Law. (* Semi.Field.Law *)

Module inversion. (* Semi.Field.Law.inversion *)

(* The inverse is also an inverse from the left. *)
(* Semi.Field.Law.inversion.symmetry *)
Theorem symmetry
  : \forall {A : \Universe} {add : A -> A -> A} {zero : A} {mul : A -> A -> A} {one : A}
      {inverse : A -> A} {F : Field add zero mul one inverse} (x : A),
      \neg (x = zero) -> mul (inverse x) x = one.
Proof.
  intros A add zero mul one inverse F x n.
  leibniz (Commutative.commutativity (op := &mul) (&inverse &x) &x) in |- *.
  ipso (inversion &x &n).
Qed.

End inversion. (* Semi.Field.Law.inversion *)

(* A product is [zero] only when a factor is: a factor that is not [zero]
 * has an inverse, which takes the product back to the other factor. Telling
 * a value from [zero] is the argument [decision].
 *)
(* Semi.Field.Law.integrality *)
Theorem integrality
  : \forall {A : \Universe} {add : A -> A -> A} {zero : A} {mul : A -> A -> A} {one : A}
      {inverse : A -> A} {F : Field add zero mul one inverse},
      (\forall (x : A), x = zero \Disjunction (\neg (x = zero)))
      -> \forall (x : A) (y : A), mul x y = zero -> x = zero \Disjunction y = zero.
Proof.
  intros A add zero mul one inverse F decision x y h.
  match (&decision &x) with | z | n end.
  - ipso (&z \disj _).
  - lemma u : &mul (&inverse &x) &x = &one.
    {
      ipso (inversion.symmetry &x &n).
    }
    lemma w : &y = &zero.
    {
      match (Monoid.identity (op := &mul) &y) with | l _ end.
      leibniz?
        &l,
        &u,
        (Associative.associativity (op := &mul) (&inverse &x) &x &y),
        &h
        in |- *.
      match (Annihilative.annihilativity (op := &mul) (&inverse &x)) with | _ r end.
      ipso &r.
    }
    ipso (_ \disj &w).
Qed.

End Law. (* Semi.Field.Law *)

End Field. (* Semi.Field *)

#[export]
Abbreviation Field := Field.T.

End Semi. (* Semi *)

#[export]
Existing Instance Semi.Field.semi_ring.
#[export]
Existing Instance Semi.Field.commutativity.
