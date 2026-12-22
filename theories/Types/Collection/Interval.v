(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Export Types.Collection.Interval.Endpoint.
From Principia Require Import Types.Former.Assert.
From Principia Require Import Types.Former.Extended.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Membership.
From Principia Require Import Types.Typeclass.Ordered.

#[local]
Unset Elimination Schemes.

Module Interval. (* Interval *)

(* The values between an [inferior] and a [superior] end, in the order of [A]. No end holds
 * the order: the type fixes the order that membership reads.
 *)
(* Interval.T *)
Inductive T (A : \Universe) {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} : \Universe :=
  | introduction : Interval.Endpoint A -> Interval.Endpoint A -> T A.

#[global]
Arguments introduction {A} {E} {R} {O} inferior superior.

#[export]
Abbreviation Interval := T.

(* The eliminator that [match ... by] takes, written out. *)
(* Interval.induction *)
Definition induction
  : \forall (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R)
      (P : Interval A -> \Prop),
      (\forall (inferior : Interval.Endpoint A) (superior : Interval.Endpoint A),
        P (Interval.introduction inferior superior)) ->
      \forall (i : Interval A), P i
  := \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R)
      (P : Interval A -> \Prop)
      (step :
        \forall (inferior : Interval.Endpoint A) (superior : Interval.Endpoint A),
        P (Interval.introduction inferior superior))
      (i : Interval A) .
      match i with
      | Interval.introduction inferior superior => step inferior superior
      end.

(* Interval.inferior *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> Interval A -> Interval.Endpoint A]
 *)
Definition inferior
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
    (i : Interval A) .
  match i with
  | Interval.introduction b _ => b
  end.

(* Interval.superior *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> Interval A -> Interval.Endpoint A]
 *)
Definition superior
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
    (i : Interval A) .
  match i with
  | Interval.introduction _ b => b
  end.

(* The point at which the inferior end of [i] lies, [\ninf] or [\pinf] included. *)
(* Interval.start *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> Interval A -> Extended A]
 *)
Definition start
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
    (i : Interval A) .
  match inferior i with
  | Interval.Endpoint.Closed a => Finite a
  | Interval.Endpoint.Open   e => e
  end.

(* The point at which the superior end of [i] lies, [\ninf] or [\pinf] included. *)
(* Interval.finish *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> Interval A -> Extended A]
 *)
Definition finish
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
    (i : Interval A) .
  match superior i with
  | Interval.Endpoint.Closed c => Finite c
  | Interval.Endpoint.Open   e => e
  end.

Module Proposition. (* Interval.Proposition *)

(* Both ends of [i] lie at values of [A], at neither [\ninf] nor [\pinf]. *)
(* Interval.Proposition.Bounded *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop}, Ordered R -> Interval A ->
 *   \Prop]
 *)
Definition Bounded
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
    (i : Interval A) .
  \forsome (x : A) (y : A), start i = Finite x \Conjunction finish i = Finite y.

(* [x] lies in [i]: both its inferior and its superior end admit [x]. *)
(* Interval.Proposition.BelongsTo *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
 *    A -> Interval A -> \Prop]
 *)
Definition BelongsTo :=
  \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : A) (i : Interval A) .
    Interval.Endpoint.Proposition.Inferior R (inferior i) x
                \Conjunction Interval.Endpoint.Proposition.Superior R (superior i) x.

#[global]
Arguments BelongsTo : simpl never.

End Proposition. (* Interval.Proposition *)

(* Whether [x] lies in [i]. *)
(* Interval.belongs_to *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> A -> Interval A -> \Bool]
 *)
Definition belongs_to
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : A) (i : Interval A) .
  Interval.Endpoint.test.inferior (inferior i) x
  \and Interval.Endpoint.test.superior (superior i) x.

#[export]
Instance Interval_membership
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      Membership (Interval A) A :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Membership.belongs_to := @belongs_to A E R O |}).

Module Law. (* Interval.Law *)

Module membership. (* Interval.Law.membership *)

(* Interval.Law.membership.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : A) (i : Interval A),
      Proposition.BelongsTo x i
      \Biconditional (Interval.Endpoint.Proposition.Inferior R (inferior i) x
                      \Conjunction Interval.Endpoint.Proposition.Superior R (superior i) x).
Proof.
  intros A E R O x i.
  ipso (Biconditional.Law.reflexivity _).
Qed.

(* Interval.Law.membership.reflection *)
Theorem reflection
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : A) (i : Interval A),
      Assert (x \belongs_to i) \Biconditional Proposition.BelongsTo x i.
Proof.
  intros A E R O x i.
  unfold (_ \belongs_to _) in |- *.
  simpl.
  unfold belongs_to in |- *.
  ipso
    (Biconditional.Law.transitivity
      (Assert.Law.conjunction
        (Interval.Endpoint.test.inferior (inferior i) x)
        (Interval.Endpoint.test.superior (superior i) x))
      (Conjunction.Law.congruence
        (Interval.Endpoint.Law.inferiority.reflection (inferior i) x)
        (Interval.Endpoint.Law.superiority.reflection (superior i) x))).
Qed.

End membership. (* Interval.Law.membership *)

End Law. (* Interval.Law *)

End Interval. (* Interval *)

#[export]
Abbreviation Interval := Interval.T.

#[export]
Existing Instance Interval.Interval_membership.
