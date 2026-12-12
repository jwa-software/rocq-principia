(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Export Algebra.Distributive.
From Principia Require Import Algebra.Group.
From Principia Require Import Algebra.Monoid.
From Principia Require Import Algebra.Semi.Ring.
From Principia Require Import Core.All.

Module Ring. (* Ring *)

(* Ring.T *)
Class T {A : \Universe}
        (add : A -> A -> A) (zero : A) (negate : A -> A)
        (mul : A -> A -> A) (one : A)
        : \Prop :=
  { abelian_group
    :: Group.Abelian add zero negate
  ; monoid
    :: Monoid mul one
  ; distributivity
    :: Distributive mul add }.

#[global]
Hint Mode T ! - - - - - : typeclass_instances.

#[export]
Abbreviation Ring := T.

Module Law. (* Ring.Law *)

(* The field of [Semi.Ring], so that every ring is an instance of it:
 * [mul zero x] is [mul (add zero zero) x], twice itself, and the only
 * value that is twice itself in a group is its identity.
 *)
(* Ring.Law.annihilativity *)
Theorem annihilativity
  : \forall {A : \Universe} {add : A -> A -> A} {zero : A} {negate : A -> A}
      {mul : A -> A -> A} {one : A} {R : Ring add zero negate mul one} (x : A),
      mul zero x = zero \Conjunction mul x zero = zero.
Proof.
  intros A add zero negate mul one R x.
  match (Monoid.identity (op := &add) &zero) with | z _ end.
  match (Distributive.distributivity &x &zero &zero) with | l r end.
  leibniz &z in l.
  leibniz &z in r.
  divide et impera.
  - ipso (Monoid.Law.identity.criterion.idempotence (Identity.symmetry &r)).
  - ipso (Monoid.Law.identity.criterion.idempotence (Identity.symmetry &l)).
Qed.

(* [x] is [mul one x], which is [mul zero x], which is [zero]. *)
(* Ring.Law.triviality *)
Theorem triviality
  : \forall {A : \Universe} {add : A -> A -> A} {zero : A} {negate : A -> A}
      {mul : A -> A -> A} {one : A} {R : Ring add zero negate mul one} (x : A),
      one = zero -> x = zero.
Proof.
  intros A add zero negate mul one R x h.
  match (Monoid.identity (op := &mul) &x) with | l _ end.
  leibniz?
    &l,
    &h
    in |- *.
  match (annihilativity &x) with | a _ end.
  ipso &a.
Qed.

Module multiplication. (* Ring.Law.multiplication *)

Module left. (* Ring.Law.multiplication.left *)

(* [add (mul x y) (mul (negate x) y)] is [mul zero y], so the second
 * summand is the inverse of the first.
 *)
(* Ring.Law.multiplication.left.negation *)
Theorem negation
  : \forall {A : \Universe} {add : A -> A -> A} {zero : A} {negate : A -> A}
      {mul : A -> A -> A} {one : A} {R : Ring add zero negate mul one} (x : A) (y : A),
      mul (negate x) y = negate (mul x y).
Proof.
  intros A add zero negate mul one R x y.
  lemma sum : &add (&mul &x &y) (&mul (&negate &x) &y) = &zero.
  {
    match (Distributive.distributivity &y &x (&negate &x)) with | _ d end.
    match (Group.inverse (op := &add) &x) with | _ i end.
    match (annihilativity &y) with | a _ end.
    euclid &add (&mul &x &y) (&mul (&negate &x) &y)
      = &mul (&add &x (&negate &x)) &y   per &d
      = &mul &zero &y                    per &i
      = &zero                            per &a.
  }
  ipso (Group.Law.inversion.uniqueness.right &sum).
Qed.

End left. (* Ring.Law.multiplication.left *)

Module right. (* Ring.Law.multiplication.right *)

(* Ring.Law.multiplication.right.negation *)
Theorem negation
  : \forall {A : \Universe} {add : A -> A -> A} {zero : A} {negate : A -> A}
      {mul : A -> A -> A} {one : A} {R : Ring add zero negate mul one} (x : A) (y : A),
      mul x (negate y) = negate (mul x y).
Proof.
  intros A add zero negate mul one R x y.
  lemma sum : &add (&mul &x &y) (&mul &x (&negate &y)) = &zero.
  {
    match (Distributive.distributivity &x &y (&negate &y)) with | d _ end.
    match (Group.inverse (op := &add) &y) with | _ i end.
    match (annihilativity &x) with | _ a end.
    euclid &add (&mul &x &y) (&mul &x (&negate &y))
      = &mul &x (&add &y (&negate &y))   per &d
      = &mul &x &zero                    per &i
      = &zero                            per &a.
  }
  ipso (Group.Law.inversion.uniqueness.right &sum).
Qed.

End right. (* Ring.Law.multiplication.right *)

Module distributivity. (* Ring.Law.multiplication.distributivity *)

Module over. (* Ring.Law.multiplication.distributivity.over *)

(* Both sides in one law, as [distributivity] has them: each side needs the
 * negation law of the other.
 *)
(* Ring.Law.multiplication.distributivity.over.difference *)
Theorem difference
  : \forall {A : \Universe} {add : A -> A -> A} {zero : A} {negate : A -> A}
      {mul : A -> A -> A} {one : A} {R : Ring add zero negate mul one}
      (x : A) (y : A) (z : A),
      mul x (add y (negate z)) = add (mul x y) (negate (mul x z))
      \Conjunction mul (add y (negate z)) x = add (mul y x) (negate (mul z x)).
Proof.
  intros A add zero negate mul one R x y z.
  match (Distributive.distributivity &x &y (&negate &z)) with | l r end.
  divide et impera.
  - leibniz
      -> &l,
      -> (multiplication.right.negation &x &z)
      in |- *.
    quod idem est.
  - leibniz
      -> &r,
      -> (multiplication.left.negation &z &x)
      in |- *.
    quod idem est.
Qed.

End over. (* Ring.Law.multiplication.distributivity.over *)

End distributivity. (* Ring.Law.multiplication.distributivity *)

Module negation. (* Ring.Law.multiplication.negation *)

(* Ring.Law.multiplication.negation.double *)
Theorem double
  : \forall {A : \Universe} {add : A -> A -> A} {zero : A} {negate : A -> A}
      {mul : A -> A -> A} {one : A} {R : Ring add zero negate mul one} (x : A) (y : A),
      mul (negate x) (negate y) = mul x y.
Proof.
  intros A add zero negate mul one R x y.
  euclid &mul (&negate &x) (&negate &y)
    = &negate (&mul &x (&negate &y))   per multiplication.left.negation &x (&negate &y)
    = &negate (&negate (&mul &x &y))   per multiplication.right.negation &x &y
    = &mul &x &y
        per Group.Law.inversion.involution (op := &add) (&mul &x &y).
Qed.

(* Ring.Law.multiplication.negation.identity *)
Theorem identity
  : \forall {A : \Universe} {add : A -> A -> A} {zero : A} {negate : A -> A}
      {mul : A -> A -> A} {one : A} {R : Ring add zero negate mul one},
      mul (negate one) (negate one) = one.
Proof.
  intros A add zero negate mul one R.
  leibniz (multiplication.negation.double &one &one) in |- *.
  match (Monoid.identity (op := &mul) &one) with | l _ end.
  ipso &l.
Qed.

End negation. (* Ring.Law.multiplication.negation *)

End multiplication. (* Ring.Law.multiplication *)

Module negation. (* Ring.Law.negation *)

Module specification. (* Ring.Law.negation.specification *)

(* Ring.Law.negation.specification.left *)
Theorem left
  : \forall {A : \Universe} {add : A -> A -> A} {zero : A} {negate : A -> A}
      {mul : A -> A -> A} {one : A} {R : Ring add zero negate mul one} (x : A),
      negate x = mul (negate one) x.
Proof.
  intros A add zero negate mul one R x.
  leibniz (multiplication.left.negation &one &x) in |- *.
  match (Monoid.identity (op := &mul) &x) with | l _ end.
  leibniz &l in |- *.
  quod idem est.
Qed.

(* Ring.Law.negation.specification.right *)
Theorem right
  : \forall {A : \Universe} {add : A -> A -> A} {zero : A} {negate : A -> A}
      {mul : A -> A -> A} {one : A} {R : Ring add zero negate mul one} (x : A),
      negate x = mul x (negate one).
Proof.
  intros A add zero negate mul one R x.
  leibniz (multiplication.right.negation &x &one) in |- *.
  match (Monoid.identity (op := &mul) &x) with | _ r end.
  leibniz &r in |- *.
  quod idem est.
Qed.

End specification. (* Ring.Law.negation.specification *)

End negation. (* Ring.Law.negation *)

End Law. (* Ring.Law *)

Module Homomorphism. (* Ring.Homomorphism *)

(* [f] carries the sums, products and constants of one ring to those of
 * another; the negatives follow, by [Ring.Homomorphism.Law.negation].
 *)
(* Ring.Homomorphism.T *)
Class T {A : \Universe} {B : \Universe}
        (add  : A -> A -> A) (zero  : A) (negate  : A -> A) (mul  : A -> A -> A) (one  : A)
        (add' : B -> B -> B) (zero' : B) (negate' : B -> B) (mul' : B -> B -> B) (one' : B)
        (f : A -> B)
        : \Prop :=
  { semi_ring_homomorphism
    :: Semi.Ring.Homomorphism add zero mul one add' zero' mul' one' f }.

#[global]
Hint Mode T ! - - - - - - - - - - - - : typeclass_instances.

#[export]
Abbreviation Homomorphism := T.

Module Law. (* Ring.Homomorphism.Law *)

(* Ring.Homomorphism.Law.identity *)
Theorem identity
  : \forall {A : \Universe} {add : A -> A -> A} {zero : A} {negate : A -> A}
      {mul : A -> A -> A} {one : A},
      Homomorphism add zero negate mul one add zero negate mul one (\fun (x : A) . x).
Proof.
  intros A add zero negate mul one.
  ipso {| semi_ring_homomorphism :=Semi.Ring.Homomorphism.Law.identity |}.
Qed.

(* Ring.Homomorphism.Law.composition *)
Theorem composition
  : \forall {A : \Universe} {B : \Universe} {C : \Universe}
      {add   : A -> A -> A} {zero   : A} {negate   : A -> A} {mul   : A -> A -> A} {one   : A}
      {add'  : B -> B -> B} {zero'  : B} {negate'  : B -> B} {mul'  : B -> B -> B} {one'  : B}
      {add'' : C -> C -> C} {zero'' : C} {negate'' : C -> C} {mul'' : C -> C -> C} {one'' : C}
      {f : A -> B} {g : B -> C},
      Homomorphism add zero negate mul one add' zero' negate' mul' one' f
      -> Homomorphism add' zero' negate' mul' one' add'' zero'' negate'' mul'' one'' g
      -> Homomorphism add zero negate mul one add'' zero'' negate'' mul'' one''
           (\fun (x : A) . g (f x)).
Proof.
  intros A B C add zero negate mul one add' zero' negate' mul' one'
    add'' zero'' negate'' mul'' one'' f g F G.
  match &F with | fh end.
  match &G with | gh end.
  ipso {| semi_ring_homomorphism :=Semi.Ring.Homomorphism.Law.composition &fh &gh |}.
Qed.

(* [f (negate x)] added to [f x] is [f zero], which is [zero'], so it is the
 * negative of [f x].
 *)
(* Ring.Homomorphism.Law.negation *)
Theorem negation
  : \forall {A : \Universe} {B : \Universe}
      {add  : A -> A -> A} {zero  : A} {negate  : A -> A} {mul  : A -> A -> A} {one  : A}
      {add' : B -> B -> B} {zero' : B} {negate' : B -> B} {mul' : B -> B -> B} {one' : B}
      {R : Ring add zero negate mul one} {R' : Ring add' zero' negate' mul' one'} {f : A -> B}
      {H : Homomorphism add zero negate mul one add' zero' negate' mul' one' f} (x : A),
      f (negate x) = negate' (f x).
Proof.
  intros A B add zero negate mul one add' zero' negate' mul' one' R R' f H x.
  match &H with | h end.
  match &h with | a _ end.
  match &a with | d end.
  match &d with | s z end.
  lemma sum : &add' (&f (&negate &x)) (&f &x) = &zero'.
  {
    leibniz (symm (&s (&negate &x) &x)) in |- *.
    match (Group.inverse (op := &add) &x) with | l _ end.
    leibniz
      -> &l,
      -> &z
      in |- *.
    quod idem est.
  }
  ipso (Group.Law.inversion.uniqueness.left &sum).
Qed.

End Law. (* Ring.Homomorphism.Law *)

End Homomorphism. (* Ring.Homomorphism *)

#[export]
Abbreviation Homomorphism := Homomorphism.T.

End Ring. (* Ring *)

#[export]
Abbreviation Ring := Ring.T.

#[export]
Existing Instance Ring.abelian_group.
#[export]
Existing Instance Ring.monoid.
#[export]
Existing Instance Ring.distributivity.
#[export]
Existing Instance Ring.Homomorphism.semi_ring_homomorphism.

#[export]
Instance Ring_semiring
  : \forall {A : \Universe} {add : A -> A -> A} {zero : A} {negate : A -> A}
      {mul : A -> A -> A} {one : A},
      Ring add zero negate mul one -> Semi.Ring add zero mul one :=
  \fun {A : \Universe} {add : A -> A -> A} {zero : A} {negate : A -> A}
    {mul : A -> A -> A} {one : A} (R : Ring add zero negate mul one) .
    ({| Semi.Ring.abelian_monoid := Group_Abelian_abelian_monoid Ring.abelian_group
      ; Semi.Ring.monoid         := Ring.monoid
      ; Semi.Ring.distributivity := Ring.distributivity
      ; Semi.Ring.annihilativity
        := {| Annihilative.annihilativity := Ring.Law.annihilativity |} |}).
