(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Export Algebra.Additive.
From Principia Require Export Algebra.Annihilative.
From Principia Require Export Algebra.Distributive.
From Principia Require Import Algebra.Idempotent.
From Principia Require Import Algebra.Monoid.
From Principia Require Export Algebra.Multiplicative.
From Principia Require Import Core.All.

Module Semi. (* Semi *)

Module Ring. (* Semi.Ring *)

(* Semi.Ring.T *)
Class T {A : \Universe}
        (add : A -> A -> A) (zero : A)
        (mul : A -> A -> A) (one  : A)
        : \Prop :=
  { abelian_monoid
    :: Monoid.Abelian add zero
  ; monoid
    :: Monoid mul one
  ; distributivity
    :: Distributive mul add
  ; annihilativity
    :: Annihilative mul zero }.

#[global]
Hint Mode T ! - - - - : typeclass_instances.

#[export]
Abbreviation Ring := T.

Module Homomorphism. (* Semi.Ring.Homomorphism *)

(* [f] carries the sums, products and constants of one semiring to those of
 * another. As [Commutative] does, the class names the operations only and
 * holds no [Semi.Ring] of either side.
 *)
(* Semi.Ring.Homomorphism.T *)
Class T {A : \Universe} {B : \Universe}
        (add  : A -> A -> A) (zero  : A) (mul  : A -> A -> A) (one  : A)
        (add' : B -> B -> B) (zero' : B) (mul' : B -> B -> B) (one' : B)
        (f : A -> B)
        : \Prop :=
  { additivity
    :: Additive add zero add' zero' f
  ; multiplicativity
    :: Multiplicative mul one mul' one' f }.

#[global]
Hint Mode T ! - - - - - - - - - - : typeclass_instances.

#[export]
Abbreviation Homomorphism := T.

Module Law. (* Semi.Ring.Homomorphism.Law *)

(* Semi.Ring.Homomorphism.Law.identity *)
Theorem identity
  : \forall {A : \Universe} {add : A -> A -> A} {zero : A} {mul : A -> A -> A} {one : A},
      Homomorphism add zero mul one add zero mul one (\fun (x : A) . x).
Proof.
  intros A add zero mul one.
  ipso {| additivity := Additive.Law.identity
        ; multiplicativity := Multiplicative.Law.identity |}.
Qed.

(* Semi.Ring.Homomorphism.Law.composition *)
Theorem composition
  : \forall {A : \Universe} {B : \Universe} {C : \Universe}
      {add   : A -> A -> A} {zero   : A} {mul   : A -> A -> A} {one   : A}
      {add'  : B -> B -> B} {zero'  : B} {mul'  : B -> B -> B} {one'  : B}
      {add'' : C -> C -> C} {zero'' : C} {mul'' : C -> C -> C} {one'' : C}
      {f : A -> B} {g : B -> C},
      Homomorphism add zero mul one add' zero' mul' one' f
      -> Homomorphism add' zero' mul' one' add'' zero'' mul'' one'' g
      -> Homomorphism add zero mul one add'' zero'' mul'' one'' (\fun (x : A) . g (f x)).
Proof.
  intros A B C add zero mul one add' zero' mul' one' add'' zero'' mul'' one'' f g F G.
  match &F with | fa fm end.
  match &G with | ga gm end.
  ipso {| additivity := Additive.Law.composition &fa &ga
        ; multiplicativity := Multiplicative.Law.composition &fm &gm |}.
Qed.

End Law. (* Semi.Ring.Homomorphism.Law *)

End Homomorphism. (* Semi.Ring.Homomorphism *)

#[export]
Abbreviation Homomorphism := Homomorphism.T.

Module Conical. (* Semi.Ring.Conical *)

(* A sum is [zero] only when both terms are. A ring is never conical unless
 * trivial: [add x (negate x)] is [zero] for every [x].
 *)
(* Semi.Ring.Conical.T *)
Class T {A : \Universe}
        (add : A -> A -> A) (zero : A)
        (mul : A -> A -> A) (one  : A)
        : \Prop :=
  { semi_ring
    :: Ring add zero mul one
  ; conicality
    : \forall (x : A) (y : A),
      add x y = zero -> x = zero \Conjunction y = zero }.

#[global]
Hint Mode T ! - - - - : typeclass_instances.

#[export]
Abbreviation Conical := T.

End Conical. (* Semi.Ring.Conical *)

#[export]
Abbreviation Conical := Conical.T.

Module Integral. (* Semi.Ring.Integral *)

(* A product is [zero] only when a factor is. *)
(* Semi.Ring.Integral.T *)
Class T {A : \Universe}
        (add : A -> A -> A) (zero : A)
        (mul : A -> A -> A) (one  : A)
        : \Prop :=
  { semi_ring
    :: Ring add zero mul one
  ; integrality
    : \forall (x : A) (y : A),
      mul x y = zero -> x = zero \Disjunction y = zero }.

#[global]
Hint Mode T ! - - - - : typeclass_instances.

#[export]
Abbreviation Integral := T.

End Integral. (* Semi.Ring.Integral *)

#[export]
Abbreviation Integral := Integral.T.

Module Idempotent. (* Semi.Ring.Idempotent *)

(* A semiring whose sum is idempotent, [add x x = x]: [min] and [\add], [max]
 * and [\mul], [or] and [and] on [Bool]. It is never a ring unless trivial: an
 * inverse [y] of [x] under [add] gives [x = add x (add x y) = add x y = zero].
 *)
(* Semi.Ring.Idempotent.T *)
Class T {A : \Universe}
        (add : A -> A -> A) (zero : A)
        (mul : A -> A -> A) (one  : A)
        : \Prop :=
  { semi_ring
    :: Ring add zero mul one
  ; idempotence
    :: Idempotent add }.

#[global]
Hint Mode T ! - - - - : typeclass_instances.

#[export]
Abbreviation Idempotent := T.

End Idempotent. (* Semi.Ring.Idempotent *)

#[export]
Abbreviation Idempotent := Idempotent.T.

Module Law. (* Semi.Ring.Law *)

(* Semi.Ring.Law.expansion *)
Theorem expansion
  : \forall {A : \Universe} {add : A -> A -> A} {zero : A} {mul : A -> A -> A} {one : A}
      {S : Ring add zero mul one} (w : A) (x : A) (y : A) (z : A),
      mul (add w x) (add y z) = add (add (mul w y) (mul w z)) (add (mul x y) (mul x z)).
Proof.
  intros A add zero mul one S w x y z.
  match (Distributive.distributivity (&add &y &z) &w &x) with | _ r end.
  match (Distributive.distributivity &w &y &z) with | v _ end.
  match (Distributive.distributivity &x &y &z) with | u _ end.
  euclid &mul (&add &w &x) (&add &y &z)
    = &add (&mul &w (&add &y &z)) (&mul &x (&add &y &z))                       per &r
    = &add (&add (&mul &w &y) (&mul &w &z)) (&mul &x (&add &y &z))             per &v
    = &add (&add (&mul &w &y) (&mul &w &z)) (&add (&mul &x &y) (&mul &x &z))   per &u.
Qed.

End Law. (* Semi.Ring.Law *)

End Ring. (* Semi.Ring *)

#[export]
Abbreviation Ring := Ring.T.

End Semi. (* Semi *)

#[export]
Existing Instance Semi.Ring.abelian_monoid.
#[export]
Existing Instance Semi.Ring.monoid.
#[export]
Existing Instance Semi.Ring.distributivity.
#[export]
Existing Instance Semi.Ring.annihilativity.
#[export]
Existing Instance Semi.Ring.Conical.semi_ring.
#[export]
Existing Instance Semi.Ring.Integral.semi_ring.
#[export]
Existing Instance Semi.Ring.Idempotent.semi_ring.
#[export]
Existing Instance Semi.Ring.Idempotent.idempotence.
#[export]
Existing Instance Semi.Ring.Homomorphism.additivity.
#[export]
Existing Instance Semi.Ring.Homomorphism.multiplicativity.
