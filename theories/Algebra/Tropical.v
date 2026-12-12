(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Commutative.
From Principia Require Import Algebra.Group.
From Principia Require Import Algebra.Idempotent.
From Principia Require Import Algebra.Monoid.
From Principia Require Import Algebra.Semi.Field.
From Principia Require Import Algebra.Semi.Group.
From Principia Require Import Algebra.Semi.Ring.
From Principia Require Import Core.All.

#[local]
Unset Elimination Schemes.

Module Tropical. (* Tropical *)

Module Semi. (* Tropical.Semi *)

Module Ring. (* Tropical.Semi.Ring *)

(* [A] and one more value, [Infinity], which [add] leaves alone and [mul]
 * keeps.
 *)
(* Tropical.Semi.Ring.T *)
Inductive T (A : \Universe) : \Universe :=
  | Finite : A -> T A
  | Infinity : T A.

#[global]
Arguments Finite {A} a.
#[global]
Arguments Infinity {A}.

#[export]
Abbreviation Ring := T.

(* [min] on two finite values; [Infinity] changes nothing. *)
(* Tropical.Semi.Ring.add *)
(* [(A -> A -> A) -> Ring A -> Ring A -> Ring A] *)
Definition add := \fun {A : \Universe} (min : A -> A -> A) (x : Ring A) (y : Ring A) .
  match x with
  | Finite a =>
      match y with
      | Finite b => Finite (min a b)
      | Infinity => x
      end
  | Infinity => y
  end.

(* [plus] on two finite values; [Infinity] when either is. *)
(* Tropical.Semi.Ring.mul *)
(* [(A -> A -> A) -> Ring A -> Ring A -> Ring A] *)
Definition mul := \fun {A : \Universe} (plus : A -> A -> A) (x : Ring A) (y : Ring A) .
  match x with
  | Finite a =>
      match y with
      | Finite b => Finite (plus a b)
      | Infinity => Infinity
      end
  | Infinity => Infinity
  end.

(* [negate] on a finite value, its inverse under [mul] when [negate] inverts
 * [plus]. [Infinity], which has no inverse, is sent to itself.
 *)
(* Tropical.Semi.Ring.inverse *)
(* [(A -> A) -> Ring A -> Ring A] *)
Definition inverse := \fun {A : \Universe} (negate : A -> A) (x : Ring A) .
  match x with
  | Finite a => Finite (negate a)
  | Infinity => Infinity
  end.

Module Law. (* Tropical.Semi.Ring.Law *)

(* The zero of the sum, [Infinity], is not the one of the product. *)
(* Tropical.Semi.Ring.Law.nontriviality *)
Theorem nontriviality
  : \forall {A : \Universe} (zero : A), \neg (Infinity = Finite zero).
Proof.
  intros A zero e.
  ex &e quodlibet.
Qed.

Module addition. (* Tropical.Semi.Ring.Law.addition *)

(* Tropical.Semi.Ring.Law.addition.associativity *)
Theorem associativity
  : \forall {A : \Universe} {min : A -> A -> A} {S : Semi.Group min}
      (x : Ring A) (y : Ring A) (z : Ring A),
      add min (add min x y) z = add min x (add min y z).
Proof.
  intros A min S x y z.
  match &x with | a | end; match &y with | b | end; match &z with | c | end;
    simpl.
  - leibniz (Associative.associativity &a &b &c) in |- *.
    quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
Qed.

(* Tropical.Semi.Ring.Law.addition.commutativity *)
Theorem commutativity
  : \forall {A : \Universe} {min : A -> A -> A} {C : Commutative min} (x : Ring A) (y : Ring A),
      add min x y = add min y x.
Proof.
  intros A min C x y.
  match &x with | a | end; match &y with | b | end; simpl.
  - leibniz (Commutative.commutativity &a &b) in |- *.
    quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
Qed.

(* Tropical.Semi.Ring.Law.addition.identity *)
Theorem identity
  : \forall {A : \Universe} {min : A -> A -> A} (x : Ring A),
      add min Infinity x = x \Conjunction add min x Infinity = x.
Proof.
  intros A min x.
  match &x with | a | end; simpl; divide et impera; quod idem est.
Qed.

(* Tropical.Semi.Ring.Law.addition.idempotence *)
Theorem idempotence
  : \forall {A : \Universe} {min : A -> A -> A} {D : Idempotent min} (x : Ring A),
      add min x x = x.
Proof.
  intros A min D x.
  match &x with | a | end; simpl.
  - leibniz (Idempotent.idempotence &a) in |- *.
    quod idem est.
  - quod idem est.
Qed.

(* A sum of finite values is finite, so a sum is [Infinity] only when both
 * terms are.
 *)
(* Tropical.Semi.Ring.Law.addition.conicality *)
Theorem conicality
  : \forall {A : \Universe} {min : A -> A -> A} (x : Ring A) (y : Ring A),
      add min x y = Infinity -> x = Infinity \Conjunction y = Infinity.
Proof.
  intros A min x y e.
  match &x with | a | end; match &y with | b | end; simpl &e.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - divide et impera; quod idem est.
Qed.

End addition. (* Tropical.Semi.Ring.Law.addition *)

Module multiplication. (* Tropical.Semi.Ring.Law.multiplication *)

(* Tropical.Semi.Ring.Law.multiplication.associativity *)
Theorem associativity
  : \forall {A : \Universe} {plus : A -> A -> A} {S : Semi.Group plus}
      (x : Ring A) (y : Ring A) (z : Ring A),
      mul plus (mul plus x y) z = mul plus x (mul plus y z).
Proof.
  intros A plus S x y z.
  match &x with | a | end; match &y with | b | end; match &z with | c | end;
    simpl.
  - leibniz (Associative.associativity &a &b &c) in |- *.
    quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
Qed.

(* Tropical.Semi.Ring.Law.multiplication.commutativity *)
Theorem commutativity
  : \forall {A : \Universe} {plus : A -> A -> A} {C : Commutative plus} (x : Ring A) (y : Ring A),
      mul plus x y = mul plus y x.
Proof.
  intros A plus C x y.
  match &x with | a | end; match &y with | b | end; simpl.
  - leibniz (Commutative.commutativity &a &b) in |- *.
    quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
Qed.

(* Tropical.Semi.Ring.Law.multiplication.identity *)
Theorem identity
  : \forall {A : \Universe} {plus : A -> A -> A} {zero : A} {M : Monoid plus zero} (x : Ring A),
      mul plus (Finite zero) x = x \Conjunction mul plus x (Finite zero) = x.
Proof.
  intros A plus zero M x.
  match &x with | a | end; simpl.
  - match (Monoid.identity &a) with | l r end.
    leibniz
      -> &l,
      -> &r
      in |- *.
    divide et impera; quod idem est.
  - divide et impera; quod idem est.
Qed.

(* Tropical.Semi.Ring.Law.multiplication.annihilativity *)
Theorem annihilativity
  : \forall {A : \Universe} {plus : A -> A -> A} (x : Ring A),
      mul plus Infinity x = Infinity \Conjunction mul plus x Infinity = Infinity.
Proof.
  intros A plus x.
  match &x with | a | end; simpl; divide et impera; quod idem est.
Qed.

(* A product of finite values is finite, so a product is [Infinity] only
 * when a factor is.
 *)
(* Tropical.Semi.Ring.Law.multiplication.integrality *)
Theorem integrality
  : \forall {A : \Universe} {plus : A -> A -> A} (x : Ring A) (y : Ring A),
      mul plus x y = Infinity -> x = Infinity \Disjunction y = Infinity.
Proof.
  intros A plus x y e.
  match &x with | a | end; match &y with | b | end; simpl &e.
  - ex &e quodlibet.
  - ipso (_ \disj (Identity.reflexivity _)).
  - ipso ((Identity.reflexivity _) \disj _).
  - ipso ((Identity.reflexivity _) \disj _).
Qed.

(* A finite value times its inverse is [Finite zero], the one of [mul]. *)
(* Tropical.Semi.Ring.Law.multiplication.inversion *)
Theorem inversion
  : \forall {A : \Universe} {plus : A -> A -> A} {zero : A} {negate : A -> A}
      {G : Group plus zero negate} (x : Ring A),
      \neg (x = Infinity) -> mul plus x (inverse negate x) = Finite zero.
Proof.
  intros A plus zero negate G x n.
  match &x with | a | end; simpl.
  - match (Group.inverse (op := &plus) &a) with | _ r end.
    leibniz &r in |- *.
    quod idem est.
  - ex (&n (Identity.reflexivity _)) quodlibet.
Qed.

Module distributivity. (* Tropical.Semi.Ring.Law.multiplication.distributivity *)

Module over. (* Tropical.Semi.Ring.Law.multiplication.distributivity.over *)

(* [plus] distributing over [min] on [A] is the one law that ties them, and
 * [Infinity] distributes by computing.
 *)
(* Tropical.Semi.Ring.Law.multiplication.distributivity.over.addition *)
Theorem addition
  : \forall {A : \Universe} {min : A -> A -> A} {plus : A -> A -> A} {D : Distributive plus min}
      (x : Ring A) (y : Ring A) (z : Ring A),
      mul plus x (add min y z) = add min (mul plus x y) (mul plus x z)
      \Conjunction mul plus (add min y z) x = add min (mul plus y x) (mul plus z x).
Proof.
  intros A min plus D x y z.
  match &x with | a | end; match &y with | b | end; match &z with | c | end;
    simpl.
  - match (Distributive.distributivity &a &b &c) with | l r end.
    leibniz
      -> &l,
      -> &r
      in |- *.
    divide et impera; quod idem est.
  - divide et impera; quod idem est.
  - divide et impera; quod idem est.
  - divide et impera; quod idem est.
  - divide et impera; quod idem est.
  - divide et impera; quod idem est.
  - divide et impera; quod idem est.
  - divide et impera; quod idem est.
Qed.

End over. (* Tropical.Semi.Ring.Law.multiplication.distributivity.over *)

End distributivity. (* Tropical.Semi.Ring.Law.multiplication.distributivity *)

End multiplication. (* Tropical.Semi.Ring.Law.multiplication *)

End Law. (* Tropical.Semi.Ring.Law *)

End Ring. (* Tropical.Semi.Ring *)

#[export]
Abbreviation Ring := Ring.T.

End Semi. (* Tropical.Semi *)

End Tropical. (* Tropical *)

(* The instances below sit outside [Module Tropical]: inside it,
 * [Semi.Ring] names [Tropical.Semi.Ring], not the class.
 *)

#[export]
Instance Tropical_Semi_Ring_add_monoid
  : \forall {A : \Universe} {min : A -> A -> A},
      Semi.Group min -> Monoid (Tropical.Semi.Ring.add min) Tropical.Semi.Ring.Infinity :=
  \fun {A : \Universe} {min : A -> A -> A} (S : Semi.Group min) .
    ({| Monoid.semi_group :=
          {| Semi.Group.associativity :=
            {| Associative.associativity := Tropical.Semi.Ring.Law.addition.associativity |} |}
      ; Monoid.identity := Tropical.Semi.Ring.Law.addition.identity |}).

#[export]
Instance Tropical_Semi_Ring_add_commutative
  : \forall {A : \Universe} {min : A -> A -> A},
      Commutative min -> Commutative (Tropical.Semi.Ring.add min) :=
  \fun {A : \Universe} {min : A -> A -> A} (C : Commutative min) .
    ({| Commutative.commutativity := Tropical.Semi.Ring.Law.addition.commutativity |}).

#[export]
Instance Tropical_Semi_Ring_add_abelian_monoid
  : \forall {A : \Universe} {min : A -> A -> A},
      Semi.Group min -> Commutative min
      -> Monoid.Abelian (Tropical.Semi.Ring.add min) Tropical.Semi.Ring.Infinity :=
  \fun {A : \Universe} {min : A -> A -> A} (S : Semi.Group min) (C : Commutative min) .
    ({| Monoid.Abelian.monoid      := Tropical_Semi_Ring_add_monoid S
      ; Monoid.Abelian.commutativity := Tropical_Semi_Ring_add_commutative C |}).

#[export]
Instance Tropical_Semi_Ring_add_idempotent
  : \forall {A : \Universe} {min : A -> A -> A},
      Idempotent min -> Idempotent (Tropical.Semi.Ring.add min) :=
  \fun {A : \Universe} {min : A -> A -> A} (D : Idempotent min) .
    ({| Idempotent.idempotence := Tropical.Semi.Ring.Law.addition.idempotence |}).

#[export]
Instance Tropical_Semi_Ring_mul_monoid
  : \forall {A : \Universe} {plus : A -> A -> A} {zero : A},
      Monoid plus zero -> Monoid (Tropical.Semi.Ring.mul plus) (Tropical.Semi.Ring.Finite zero) :=
  \fun {A : \Universe} {plus : A -> A -> A} {zero : A} (M : Monoid plus zero) .
    ({| Monoid.semi_group :=
          {| Semi.Group.associativity :=
            {| Associative.associativity := Tropical.Semi.Ring.Law.multiplication.associativity |}
              |}
      ; Monoid.identity := Tropical.Semi.Ring.Law.multiplication.identity |}).

(* [min] and [plus] make a semiring once [plus] distributes over [min]. *)
#[export]
Instance Tropical_Semi_Ring_semiring
  : \forall {A : \Universe} {min : A -> A -> A} {plus : A -> A -> A} {zero : A}
      {S : Semi.Group min} {C : Commutative min} {M : Monoid.Abelian plus zero}
      {D : Distributive plus min},
      Semi.Ring (Tropical.Semi.Ring.add min) Tropical.Semi.Ring.Infinity
        (Tropical.Semi.Ring.mul plus) (Tropical.Semi.Ring.Finite zero) :=
  \fun {A : \Universe} {min : A -> A -> A} {plus : A -> A -> A} {zero : A}
    {S : Semi.Group min} {C : Commutative min} {M : Monoid.Abelian plus zero}
    {D : Distributive plus min} .
    ({| Semi.Ring.abelian_monoid := Tropical_Semi_Ring_add_abelian_monoid S C
      ; Semi.Ring.monoid         := Tropical_Semi_Ring_mul_monoid Monoid.Abelian.monoid
      ; Semi.Ring.distributivity :=
          {| Distributive.distributivity :=
               Tropical.Semi.Ring.Law.multiplication.distributivity.over.addition |}
      ; Semi.Ring.annihilativity :=
          {| Annihilative.annihilativity := Tropical.Semi.Ring.Law.multiplication.annihilativity |}
            |}).

#[export]
Instance Tropical_Semi_Ring_idempotent_semiring
  : \forall {A : \Universe} {min : A -> A -> A} {plus : A -> A -> A} {zero : A}
      {S : Semi.Group min} {C : Commutative min} {I : Idempotent min}
      {M : Monoid.Abelian plus zero} {D : Distributive plus min},
      Semi.Ring.Idempotent (Tropical.Semi.Ring.add min) Tropical.Semi.Ring.Infinity
        (Tropical.Semi.Ring.mul plus) (Tropical.Semi.Ring.Finite zero) :=
  \fun {A : \Universe} {min : A -> A -> A} {plus : A -> A -> A} {zero : A}
    {S : Semi.Group min} {C : Commutative min} {I : Idempotent min}
    {M : Monoid.Abelian plus zero} {D : Distributive plus min} .
    ({| Semi.Ring.Idempotent.semi_ring   := Tropical_Semi_Ring_semiring
      ; Semi.Ring.Idempotent.idempotence := Tropical_Semi_Ring_add_idempotent I |}).

#[export]
Instance Tropical_Semi_Ring_conical_semiring
  : \forall {A : \Universe} {min : A -> A -> A} {plus : A -> A -> A} {zero : A}
      {S : Semi.Group min} {C : Commutative min} {M : Monoid.Abelian plus zero}
      {D : Distributive plus min},
      Semi.Ring.Conical (Tropical.Semi.Ring.add min) Tropical.Semi.Ring.Infinity
        (Tropical.Semi.Ring.mul plus) (Tropical.Semi.Ring.Finite zero) :=
  \fun {A : \Universe} {min : A -> A -> A} {plus : A -> A -> A} {zero : A}
    {S : Semi.Group min} {C : Commutative min} {M : Monoid.Abelian plus zero}
    {D : Distributive plus min} .
    ({| Semi.Ring.Conical.semi_ring   := Tropical_Semi_Ring_semiring
      ; Semi.Ring.Conical.conicality := Tropical.Semi.Ring.Law.addition.conicality |}).

#[export]
Instance Tropical_Semi_Ring_integral_semiring
  : \forall {A : \Universe} {min : A -> A -> A} {plus : A -> A -> A} {zero : A}
      {S : Semi.Group min} {C : Commutative min} {M : Monoid.Abelian plus zero}
      {D : Distributive plus min},
      Semi.Ring.Integral (Tropical.Semi.Ring.add min) Tropical.Semi.Ring.Infinity
        (Tropical.Semi.Ring.mul plus) (Tropical.Semi.Ring.Finite zero) :=
  \fun {A : \Universe} {min : A -> A -> A} {plus : A -> A -> A} {zero : A}
    {S : Semi.Group min} {C : Commutative min} {M : Monoid.Abelian plus zero}
    {D : Distributive plus min} .
    ({| Semi.Ring.Integral.semi_ring    := Tropical_Semi_Ring_semiring
      ; Semi.Ring.Integral.integrality := Tropical.Semi.Ring.Law.multiplication.integrality |}).

#[export]
Instance Tropical_Semi_Ring_mul_commutative
  : \forall {A : \Universe} {plus : A -> A -> A},
      Commutative plus -> Commutative (Tropical.Semi.Ring.mul plus) :=
  \fun {A : \Universe} {plus : A -> A -> A} (C : Commutative plus) .
    ({| Commutative.commutativity := Tropical.Semi.Ring.Law.multiplication.commutativity |}).

(* When [plus] is a group, every finite value has an inverse under [mul]. *)
#[export]
Instance Tropical_Semi_Ring_semifield
  : \forall {A : \Universe} {min : A -> A -> A} {plus : A -> A -> A} {zero : A} {negate : A -> A}
      {S : Semi.Group min} {C : Commutative min} {M : Monoid.Abelian plus zero}
      {D : Distributive plus min} {G : Group plus zero negate},
      Semi.Field (Tropical.Semi.Ring.add min) Tropical.Semi.Ring.Infinity
        (Tropical.Semi.Ring.mul plus) (Tropical.Semi.Ring.Finite zero)
        (Tropical.Semi.Ring.inverse negate) :=
  \fun {A : \Universe} {min : A -> A -> A} {plus : A -> A -> A} {zero : A} {negate : A -> A}
    {S : Semi.Group min} {C : Commutative min} {M : Monoid.Abelian plus zero}
    {D : Distributive plus min} {G : Group plus zero negate} .
    ({| Semi.Field.semi_ring      := Tropical_Semi_Ring_semiring
      ; Semi.Field.commutativity := Tropical_Semi_Ring_mul_commutative Monoid.Abelian.commutativity
      ; Semi.Field.inversion     := Tropical.Semi.Ring.Law.multiplication.inversion
      ; Semi.Field.nontriviality := Tropical.Semi.Ring.Law.nontriviality zero |}).
