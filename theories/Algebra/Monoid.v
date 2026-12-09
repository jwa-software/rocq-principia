(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Cancellative.
From Principia Require Import Algebra.Commutative.
From Principia Require Import Algebra.Semi.Group.
From Principia Require Import Core.All.

Module Monoid. (* Monoid *)

(* Monoid.T *)
Class T {A : Type} (op : A -> A -> A) (identity : A) : Prop :=
  { semigroup
    :: Semi.Group op
  ; identity
    : forall (x : A), op identity x = x /\ op x identity = x }.

Abbreviation Monoid := T.

Module Abelian. (* Monoid.Abelian *)

(* Monoid.Abelian.T *)
Class T {A : Type} (op : A -> A -> A) (identity : A) : Prop :=
  { monoid
    :: Monoid op identity
  ; commutative
    :: Commutative op }.

Abbreviation Abelian := T.

End Abelian. (* Monoid.Abelian *)

Abbreviation Abelian := Abelian.T.

Module Law. (* Monoid.Law *)

Module identity. (* Monoid.Law.identity *)

Module uniqueness. (* Monoid.Law.identity.uniqueness *)

(* [e'] is [op e' e], which is [e]. *)
(* Monoid.Law.identity.uniqueness.left *)
Theorem left
  : forall {A : Type} {op : A -> A -> A} {e : A} {M : Monoid op e} (e' : A),
      (forall (x : A), op e' x = x) -> e' = e.
Proof.
  intros A op e M e' h.
  match (identity &e') with | _ r end.
  leibniz <- &r in |- *.
  ipso (&h &e).
Qed.

(* Monoid.Law.identity.uniqueness.right *)
Theorem right
  : forall {A : Type} {op : A -> A -> A} {e : A} {M : Monoid op e} (e' : A),
      (forall (x : A), op x e' = x) -> e' = e.
Proof.
  intros A op e M e' h.
  match (identity &e') with | l _ end.
  leibniz <- &l in |- *.
  ipso (&h &e).
Qed.

End uniqueness. (* Monoid.Law.identity.uniqueness *)

(* Under cancellation one operand that [y] leaves unchanged is enough. *)
Module criterion. (* Monoid.Law.identity.criterion *)

(* Monoid.Law.identity.criterion.left *)
Theorem left
  : forall {A : Type} {op : A -> A -> A} {e : A} {M : Monoid op e} {C : Cancellative op}
      {x : A} {y : A},
      op y x = x -> y = e.
Proof.
  intros A op e M C x y h.
  lemma fact : &op &y &x = &op &e &x.
  {
    match (identity &x) with | l _ end.
    leibniz &l in |- *.
    ipso &h.
  }
  match (Cancellative.cancellativity &y &x &e) with | _ c end.
  ipso (&c &fact).
Qed.

(* Monoid.Law.identity.criterion.right *)
Theorem right
  : forall {A : Type} {op : A -> A -> A} {e : A} {M : Monoid op e} {C : Cancellative op}
      {x : A} {y : A},
      op x y = x -> y = e.
Proof.
  intros A op e M C x y h.
  lemma fact : &op &x &y = &op &x &e.
  {
    match (identity &x) with | _ r end.
    leibniz &r in |- *.
    ipso &h.
  }
  match (Cancellative.cancellativity &x &y &e) with | c _ end.
  ipso (&c &fact).
Qed.

(* Monoid.Law.identity.criterion.idempotence *)
Theorem idempotence
  : forall {A : Type} {op : A -> A -> A} {e : A} {M : Monoid op e} {C : Cancellative op}
      {x : A},
      op x x = x -> x = e.
Proof.
  intros A op e M C x h.
  ipso (identity.criterion.left &h).
Qed.

End criterion. (* Monoid.Law.identity.criterion *)

End identity. (* Monoid.Law.identity *)

Module inverse. (* Monoid.Law.inverse *)

(* [y] is [op y (op x z)], which is [op (op y x) z], which is [z]. *)
(* Monoid.Law.inverse.agreement *)
Theorem agreement
  : forall {A : Type} {op : A -> A -> A} {e : A} {M : Monoid op e} {x : A} {y : A} {z : A},
      op y x = e -> op x z = e -> y = z.
Proof.
  intros A op e M x y z l r.
  match (identity &y) with | _ i end.
  leibniz <- &i, <- &r, <- (Associative.associativity &y &x &z), &l in |- *.
  match (identity &z) with | k _ end.
  ipso &k.
Qed.

End inverse. (* Monoid.Law.inverse *)

End Law. (* Monoid.Law *)

End Monoid. (* Monoid *)

Abbreviation Monoid := Monoid.T.

#[export] Existing Instance Monoid.semigroup.
#[export] Existing Instance Monoid.Abelian.monoid.
#[export] Existing Instance Monoid.Abelian.commutative.
