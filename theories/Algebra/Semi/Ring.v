(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Export Algebra.Annihilative.
From Principia Require Export Algebra.Distributive.
From Principia Require Import Algebra.Idempotent.
From Principia Require Import Algebra.Monoid.
From Principia Require Import Core.All.

Module Semi. (* Semi *)

Module Ring. (* Semi.Ring *)

(* Semi.Ring.T *)
Class T {A : Type}
        (add : A -> A -> A) (zero : A)
        (mul : A -> A -> A) (one  : A)
        : Prop :=
  { abelian_monoid
    :: Monoid.Abelian add zero
  ; monoid
    :: Monoid mul one
  ; distributivity
    :: Distributive mul add
  ; annihilativity
    :: Annihilative mul zero }.

Abbreviation Ring := T.

Module Homomorphism. (* Semi.Ring.Homomorphism *)

(* [f] carries the sums, products and constants of one semiring to those of
 * another. As [Commutative] does, the class names the operations only and
 * holds no [Semi.Ring] of either side.
 *)
(* Semi.Ring.Homomorphism.T *)
Class T {A : Type} {B : Type}
        (add  : A -> A -> A) (zero  : A) (mul  : A -> A -> A) (one  : A)
        (add' : B -> B -> B) (zero' : B) (mul' : B -> B -> B) (one' : B)
        (f : A -> B)
        : Prop :=
  { additivity
    : (forall (x : A) (y : A), f (add x y) = add' (f x) (f y)) /\ f zero = zero'
  ; multiplicativity
    : (forall (x : A) (y : A), f (mul x y) = mul' (f x) (f y)) /\ f one = one' }.

Abbreviation Homomorphism := T.

Module Law. (* Semi.Ring.Homomorphism.Law *)

(* Semi.Ring.Homomorphism.Law.identity *)
Theorem identity
  : forall {A : Type} {add : A -> A -> A} {zero : A} {mul : A -> A -> A} {one : A},
      Homomorphism add zero mul one add zero mul one (fun (x : A) . x).
Proof.
  intros A add zero mul one.
  divide et impera.
  - divide et impera.
    + intros x y.
      quod idem est.
    + quod idem est.
  - divide et impera.
    + intros x y.
      quod idem est.
    + quod idem est.
Qed.

(* Semi.Ring.Homomorphism.Law.composition *)
Theorem composition
  : forall {A : Type} {B : Type} {C : Type}
      {add   : A -> A -> A} {zero   : A} {mul   : A -> A -> A} {one   : A}
      {add'  : B -> B -> B} {zero'  : B} {mul'  : B -> B -> B} {one'  : B}
      {add'' : C -> C -> C} {zero'' : C} {mul'' : C -> C -> C} {one'' : C}
      {f : A -> B} {g : B -> C},
      Homomorphism add zero mul one add' zero' mul' one' f
      -> Homomorphism add' zero' mul' one' add'' zero'' mul'' one'' g
      -> Homomorphism add zero mul one add'' zero'' mul'' one'' (fun (x : A) . g (f x)).
Proof.
  intros A B C add zero mul one add' zero' mul' one' add'' zero'' mul'' one'' f g F G.
  match &F with | fa fm end.
  match &G with | ga gm end.
  match &fa with | fs fz end.
  match &fm with | fp fo end.
  match &ga with | gs gz end.
  match &gm with | gp go end.
  divide et impera.
  - divide et impera.
    + intros x y.
      leibniz (&fs &x &y), (&gs (&f &x) (&f &y)) in |- *.
      quod idem est.
    + leibniz &fz, &gz in |- *.
      quod idem est.
  - divide et impera.
    + intros x y.
      leibniz (&fp &x &y), (&gp (&f &x) (&f &y)) in |- *.
      quod idem est.
    + leibniz &fo, &go in |- *.
      quod idem est.
Qed.

End Law. (* Semi.Ring.Homomorphism.Law *)

End Homomorphism. (* Semi.Ring.Homomorphism *)

Abbreviation Homomorphism := Homomorphism.T.

Module Conical. (* Semi.Ring.Conical *)

(* A sum is [zero] only when both terms are. A ring is never conical unless
 * trivial: [add x (negate x)] is [zero] for every [x].
 *)
(* Semi.Ring.Conical.T *)
Class T {A : Type}
        (add : A -> A -> A) (zero : A)
        (mul : A -> A -> A) (one  : A)
        : Prop :=
  { semiring
    :: Ring add zero mul one
  ; conicality
    : forall (x : A) (y : A),
      add x y = zero -> x = zero /\ y = zero }.

Abbreviation Conical := T.

End Conical. (* Semi.Ring.Conical *)

Abbreviation Conical := Conical.T.

Module Integral. (* Semi.Ring.Integral *)

(* A product is [zero] only when a factor is. *)
(* Semi.Ring.Integral.T *)
Class T {A : Type}
        (add : A -> A -> A) (zero : A)
        (mul : A -> A -> A) (one  : A)
        : Prop :=
  { semiring
    :: Ring add zero mul one
  ; integrality
    : forall (x : A) (y : A),
      mul x y = zero -> x = zero \/ y = zero }.

Abbreviation Integral := T.

End Integral. (* Semi.Ring.Integral *)

Abbreviation Integral := Integral.T.

Module Idempotent. (* Semi.Ring.Idempotent *)

(* A semiring whose sum is idempotent, [add x x = x]: [min] and [+], [max]
 * and [*], [or] and [and] on [Bool]. It is never a ring unless trivial: an
 * inverse [y] of [x] under [add] gives [x = add x (add x y) = add x y = zero].
 *)
(* Semi.Ring.Idempotent.T *)
Class T {A : Type}
        (add : A -> A -> A) (zero : A)
        (mul : A -> A -> A) (one  : A)
        : Prop :=
  { semiring
    :: Ring add zero mul one
  ; idempotent
    :: Idempotent add }.

Abbreviation Idempotent := T.

End Idempotent. (* Semi.Ring.Idempotent *)

Abbreviation Idempotent := Idempotent.T.

Module Law. (* Semi.Ring.Law *)

(* Semi.Ring.Law.expansion *)
Theorem expansion
  : forall {A : Type} {add : A -> A -> A} {zero : A} {mul : A -> A -> A} {one : A}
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

Abbreviation Ring := Ring.T.

End Semi. (* Semi *)

#[export] Existing Instance Semi.Ring.abelian_monoid.
#[export] Existing Instance Semi.Ring.monoid.
#[export] Existing Instance Semi.Ring.distributivity.
#[export] Existing Instance Semi.Ring.annihilativity.
#[export] Existing Instance Semi.Ring.Conical.semiring.
#[export] Existing Instance Semi.Ring.Integral.semiring.
#[export] Existing Instance Semi.Ring.Idempotent.semiring.
#[export] Existing Instance Semi.Ring.Idempotent.idempotent.
