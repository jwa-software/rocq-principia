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
From Principia Require Import Types.Typeclass.Container.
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

(* Both ends of [i] lie at values of [A], at neither [\ninf] nor [\pinf]. *)
(* Interval.Bounded *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop}, Ordered R -> Interval A ->
 *   \Prop]
 *)
Definition Bounded
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
    (i : Interval A) .
  \forsome (x : A) (y : A), start i = Finite x \Conjunction finish i = Finite y.

(* [x] lies in [i]: both its inferior and its superior end admit [x]. *)
#[export]
Instance Interval_container
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      Container (Interval A) A :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Container.Contains :=
          \fun (x : A) (i : Interval A) .
            Interval.Endpoint.Inferior R (inferior i) x
            \Conjunction Interval.Endpoint.Superior R (superior i) x |}).

Module test. (* Interval.test *)

(* Whether [x] lies in [i]. *)
(* Interval.test.member *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> A -> Interval A -> \Bool]
 *)
Definition member
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : A) (i : Interval A) .
  Interval.Endpoint.test.inferior (inferior i) x
  \and Interval.Endpoint.test.superior (superior i) x.

End test. (* Interval.test *)

Module Law. (* Interval.Law *)

Module membership. (* Interval.Law.membership *)

(* Interval.Law.membership.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : A) (i : Interval A),
      x \in i
      \Biconditional (Interval.Endpoint.Inferior R (inferior i) x
                      \Conjunction Interval.Endpoint.Superior R (superior i) x).
Proof.
  intros A E R O x i.
  ipso (Biconditional.Law.reflexivity _).
Qed.

(* Interval.Law.membership.reflection *)
Theorem reflection
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : A) (i : Interval A),
      Assert (test.member x i) \Biconditional x \in i.
Proof.
  intros A E R O x i.
  unfold test.member in |- *.
  ipso
    (Biconditional.Law.transitivity
      (Assert.Law.conjunction
        (Interval.Endpoint.test.inferior (inferior &i) &x)
        (Interval.Endpoint.test.superior (superior &i) &x))
      (Conjunction.Law.congruence
        (Interval.Endpoint.Law.inferiority.reflection (inferior &i) &x)
        (Interval.Endpoint.Law.superiority.reflection (superior &i) &x))).
Qed.

End membership. (* Interval.Law.membership *)

End Law. (* Interval.Law *)

End Interval. (* Interval *)

#[export]
Abbreviation Interval := Interval.T.

#[export]
Existing Instance Interval.Interval_container.
