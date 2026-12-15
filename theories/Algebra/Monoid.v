(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Cancellative.
From Principia Require Import Algebra.Commutative.
From Principia Require Import Algebra.Semi.Group.
From Principia Require Import Core.All.

Module Monoid. (* Monoid *)

(* Monoid.T *)
Class T {A : \Universe} (op : A -> A -> A) (identity : A) : \Prop :=
  { semi_group
    :: Semi.Group op
  ; identity
    : \forall (x : A), op identity x = x \Conjunction op x identity = x }.

#[global]
Hint Mode T ! - - : typeclass_instances.

#[export]
Abbreviation Monoid := T.

Module Abelian. (* Monoid.Abelian *)

(* Monoid.Abelian.T *)
Class T {A : \Universe} (op : A -> A -> A) (identity : A) : \Prop :=
  { monoid
    :: Monoid op identity
  ; commutativity
    :: Commutative op }.

#[global]
Hint Mode T ! - - : typeclass_instances.

#[export]
Abbreviation Abelian := T.

End Abelian. (* Monoid.Abelian *)

#[export]
Abbreviation Abelian := Abelian.T.

Module Law. (* Monoid.Law *)

Module identity. (* Monoid.Law.identity *)

Module uniqueness. (* Monoid.Law.identity.uniqueness *)

(* [e'] is [op e' e], which is [e]. *)
(* Monoid.Law.identity.uniqueness.left *)
Theorem left
  : \forall {A : \Universe} {op : A -> A -> A} {e : A} {M : Monoid op e} (e' : A),
      (\forall (x : A), op e' x = x) -> e' = e.
Proof.
  intros A op e M e' h.
  match (identity &e') with | _ r end.
  leibniz (symm &r) in |- *.
  ipso (&h &e).
Qed.

(* Monoid.Law.identity.uniqueness.right *)
Theorem right
  : \forall {A : \Universe} {op : A -> A -> A} {e : A} {M : Monoid op e} (e' : A),
      (\forall (x : A), op x e' = x) -> e' = e.
Proof.
  intros A op e M e' h.
  match (identity &e') with | l _ end.
  leibniz (symm &l) in |- *.
  ipso (&h &e).
Qed.

End uniqueness. (* Monoid.Law.identity.uniqueness *)

(* Under cancellation one operand that [y] leaves unchanged is enough. *)
Module criterion. (* Monoid.Law.identity.criterion *)

(* Monoid.Law.identity.criterion.left *)
Theorem left
  : \forall {A : \Universe} {op : A -> A -> A} {e : A} {M : Monoid op e} {C : Cancellative op}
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
  : \forall {A : \Universe} {op : A -> A -> A} {e : A} {M : Monoid op e} {C : Cancellative op}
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
  : \forall {A : \Universe} {op : A -> A -> A} {e : A} {M : Monoid op e} {C : Cancellative op}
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
  : \forall {A : \Universe} {op : A -> A -> A} {e : A} {M : Monoid op e} {x : A} {y : A} {z : A},
      op y x = e -> op x z = e -> y = z.
Proof.
  intros A op e M x y z l r.
  match (identity &y) with | _ i end.
  leibniz?
    &i,
    &r,
    (Associative.associativity &y &x &z),
    &l
    in |- *.
  match (identity &z) with | k _ end.
  ipso &k.
Qed.

End inverse. (* Monoid.Law.inverse *)

End Law. (* Monoid.Law *)

Module Homomorphism. (* Monoid.Homomorphism *)

(* [f] carries the operation and the identity of one side to those of the
 * other.
 *)
(* Monoid.Homomorphism.T *)
Class T {A : \Universe} {B : \Universe}
        (op : A -> A -> A) (identity : A) (op' : B -> B -> B) (identity' : B) (f : A -> B)
        : \Prop :=
  { semi_group_homomorphism
    :: Semi.Group.Homomorphism op op' f
  ; unitality
    : f identity = identity' }.

#[global]
Hint Mode T ! - - - - - - : typeclass_instances.

#[export]
Abbreviation Homomorphism := T.

Module Law. (* Monoid.Homomorphism.Law *)

(* Monoid.Homomorphism.Law.identity *)
Theorem identity
  : \forall {A : \Universe} {op : A -> A -> A} {e : A}, Homomorphism op e op e (\identity).
Proof.
  intros A op e.
  ipso {| semi_group_homomorphism :=Semi.Group.Homomorphism.Law.identity
        ; unitality := Identity.reflexivity e |}.
Qed.

(* Monoid.Homomorphism.Law.composition *)
Theorem composition
  : \forall {A : \Universe} {B : \Universe} {C : \Universe}
      {op : A -> A -> A} {e : A} {op' : B -> B -> B} {e' : B} {op'' : C -> C -> C} {e'' : C}
      {f : A -> B} {g : B -> C},
      Homomorphism op e op' e' f
      -> Homomorphism op' e' op'' e'' g
      -> Homomorphism op e op'' e'' (g \compose f).
Proof.
  intros A B C op e op' e' op'' e'' f g F G.
  match &F with | fh fu end.
  match &G with | gh gu end.
  lemma unit : &g (&f &e) = &e''.
  {
    leibniz
      -> &fu,
      -> &gu
      in |- *.
    quod idem est.
  }
  ipso {| semi_group_homomorphism :=Semi.Group.Homomorphism.Law.composition &fh &gh
        ; unitality := &unit |}.
Qed.

End Law. (* Monoid.Homomorphism.Law *)

End Homomorphism. (* Monoid.Homomorphism *)

#[export]
Abbreviation Homomorphism := Homomorphism.T.

End Monoid. (* Monoid *)

#[export]
Abbreviation Monoid := Monoid.T.

#[export]
Existing Instance Monoid.semi_group.
#[export]
Existing Instance Monoid.Abelian.monoid.
#[export]
Existing Instance Monoid.Abelian.commutativity.
#[export]
Existing Instance Monoid.Homomorphism.semi_group_homomorphism.

(* The functions from a type to itself, under composition. *)
#[export]
Instance Combinator_compose_monoid
  : \forall {A : \Universe}, Monoid (A := A -> A) (\compose) (\identity) :=
  \fun (A : \Universe) .
    ({| Monoid.semi_group :=
          {| Semi.Group.associativity :=
            {| Associative.associativity := Combinator.Law.composition.associativity |} |}
      ; Monoid.identity :=
          \fun (f : A -> A) .
            (Combinator.Law.composition.left.identity f)
              \conj (Combinator.Law.composition.right.identity f) |}).
