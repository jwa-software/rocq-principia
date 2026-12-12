(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Commutative.
From Principia Require Import Algebra.Monoid.
From Principia Require Import Algebra.Semi.Group.
From Principia Require Import Algebra.Semi.Ring.
From Principia Require Import Core.All.
From Principia Require Import Relation.Accessible.
From Principia Require Import Relation.Induction.
From Principia Require Import Relation.WF.
From Principia Require Import Tactic.EX_FALSO_QUODLIBET.
From Principia Require Import Tactic.SIMPL.
From Principia Require Import Tactic.UNFOLD.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Base.Unit.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Derived.Support.
From Principia Require Import Types.Former.Assert.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat.Fast.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Number.Nat0.Fast.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Container.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.
From Principia Require Import Types.Typeclass.Increment.
From Principia Require Import Types.Typeclass.Iterable.
From Principia Require Import Types.Typeclass.Iterator.
From Principia Require Import Types.Typeclass.Monad.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Sized.

#[local]
Unset Elimination Schemes.

Module List. (* List *)

#[local]
Open Scope principia_list_scope.
#[local]
Open Scope principia_nat0_fast_scope.

Module Fixed. (* List.Fixed *)

(* [n] is [0]. *)
(* List.Fixed.Ended *)
(* [Nat0 -> \Prop] *)
Definition Ended := \fun (n : Nat0) .
  match n with
  | Nat0.Zero       => \Verum
  | Nat0.Positive _ => \Falsum
  end.

(* [n] is not [0]. *)
(* List.Fixed.Continued *)
(* [Nat0 -> \Prop] *)
Definition Continued := \fun (n : Nat0) .
  match n with
  | Nat0.Zero       => \Falsum
  | Nat0.Positive _ => \Verum
  end.

(* A list of exactly [n] elements, all of type [A]: empty where [n] is [0],
 * else an element in front of a list of one fewer. [n] is the same in every
 * constructor's result, so that a list of a given length is taken apart
 * without solving for its length.
 *)
(* List.Fixed.T *)
Inductive T | (n : Nat0) (A : \Universe) : \Universe :=
  | Nil  : Ended n -> T n A
  | Cons : Continued n -> A -> T (Nat0.decrement.saturating n) A -> T n A.

#[global]
Arguments Nil {n} {A} & e.
#[global]
Arguments Cons {n} {A} & c a x.

#[export]
Abbreviation Fixed := T.

(* [List.Fixed n A] with its length and its element type in brackets. *)
#[global]
Notation "\List.Fixed[ n , A ]" := (T n A) (only parsing, n at level 200, A at level 200)
  : principia_type_scope.

(* The eliminator that [match ... per] takes, written out. *)
(* List.Fixed.induction *)
Definition induction
  : \forall (P : \forall (n : Nat0) (A : \Universe), \List.Fixed[n, A] -> \Prop),
      (\forall (n : Nat0) (A : \Universe) (e : Ended n), P n A (Nil e)) ->
      (\forall (n : Nat0) (A : \Universe) (c : Continued n) (a : A)
         (x : \List.Fixed[Nat0.decrement.saturating n, A]),
         P (Nat0.decrement.saturating n) A x -> P n A (Cons c a x)) ->
      \forall (n : Nat0) (A : \Universe) (x : \List.Fixed[n, A]), P n A x
  := \fun (P : \forall (n : Nat0) (A : \Universe), \List.Fixed[n, A] -> \Prop)
      (base : \forall (n : Nat0) (A : \Universe) (e : Ended n), P n A (Nil e))
      (step : \forall (n : Nat0) (A : \Universe) (c : Continued n) (a : A)
                (x : \List.Fixed[Nat0.decrement.saturating n, A]),
                P (Nat0.decrement.saturating n) A x -> P n A (Cons c a x)) .
      fix go (n : Nat0) (A : \Universe) (x : \List.Fixed[n, A]) {struct x} : P n A x :=
        match x with
        | Nil e       => base n A e
        | Cons c a x' => step n A c a x' (go (Nat0.decrement.saturating n) A x')
        end.

(* List.Fixed.map *)
(* [\forall {n : Nat0} {A : \Universe} {B : \Universe}, (A -> B) -> \List.Fixed[n, A] -> \List.Fixed[n, B]] *)
Fixpoint map {n : Nat0} {A : \Universe} {B : \Universe} (f : A -> B) (x : \List.Fixed[n, A])
  {struct x} : \List.Fixed[n, B] :=
  match x with
  | Nil e       => Nil e
  | Cons c a x' => Cons c (f a) (map f x')
  end.

Module convert. (* List.Fixed.convert *)

Module into. (* List.Fixed.convert.into *)

(* List.Fixed.convert.into.list *)
(* [\forall {n : Nat0} {A : \Universe}, \List.Fixed[n, A] -> \List[A]] *)
Fixpoint list {n : Nat0} {A : \Universe} (x : \List.Fixed[n, A]) {struct x} : \List[A] :=
  match x with
  | Nil _       => []
  | Cons _ a x' => a :: list x'
  end.

End into. (* List.Fixed.convert.into *)

Module from. (* List.Fixed.convert.from *)

(* The length is given, since a list of any other length has no answer. *)
(* List.Fixed.convert.from.list *)
(* [\forall (n : Nat0) {A : \Universe}, \List[A] -> Option \List.Fixed[n, A]] *)
Fixpoint list (n : Nat0) {A : \Universe} (l : \List[A]) {struct l} : Option \List.Fixed[n, A] :=
  match n return Option \List.Fixed[n, A] with
  | Nat0.Zero       =>
      match l with
      | [] => Some (Nil (n := Nat0.Zero) I)
      | _  => None
      end
  | Nat0.Positive k =>
      match l with
      | []      => None
      | a :: l' =>
          (Cons (n := Nat0.Positive k) I a) \map (list (Nat0.decrement.saturating (Nat0.Positive k)) l')
      end
  end.

End from. (* List.Fixed.convert.from *)

End convert. (* List.Fixed.convert *)

(* List.Fixed.get *)
(* [\forall {n : Nat0} {A : \Universe}, \List.Fixed[n, A] -> Nat0.Fast -> Option A] *)
Definition get := \fun {n : Nat0} {A : \Universe} (x : \List.Fixed[n, A]) (i : Nat0.Fast) .
  List.nth (convert.into.list x) i.

(* List.Fixed.equal_to *)
(* [\forall {n : Nat0} {A : \Universe}, (A -> A -> Bool) -> \List.Fixed[n, A] -> \List.Fixed[n, A] -> Bool] *)
Definition equal_to := \fun {n : Nat0} {A : \Universe} (tester : A -> A -> Bool) (x : \List.Fixed[n, A])
                        (y : \List.Fixed[n, A]) .
  List.equal_to tester (convert.into.list x) (convert.into.list y).

Module hash. (* List.Fixed.hash *)

(* [x] read into a hasher as the list of its elements. *)
(* List.Fixed.hash.absorb *)
(* [\forall {n : Nat0} {A : \Universe} {S : \Universe} {Code : \Universe},
 *    Hasher S Code -> (A -> S -> S) -> \List.Fixed[n, A] -> S -> S]
 *)
Definition absorb := \fun {n : Nat0} {A : \Universe} {S : \Universe} {Code : \Universe} {H : Hasher S Code}
                    (absorber : A -> S -> S) (x : \List.Fixed[n, A]) (s : S) .
  List.hash.absorb absorber (convert.into.list x) s.

End hash. (* List.Fixed.hash *)

(* [a] is an element of [x], read on the list of its elements. *)
(* List.Fixed.Contains *)
(* [\forall {n : Nat0} {A : \Universe}, A -> \List.Fixed[n, A] -> \Prop] *)
Definition Contains := \fun {n : Nat0} {A : \Universe} (a : A) (x : \List.Fixed[n, A]) .
  List.Contains a (convert.into.list x).

Module test. (* List.Fixed.test *)

(* Whether [a] is an element of [x], read on the list of its elements. *)
(* List.Fixed.test.member *)
(* [\forall {n : Nat0} {A : \Universe} {C : Comparable A}, A -> \List.Fixed[n, A] -> Bool] *)
Definition member := \fun {n : Nat0} {A : \Universe} {C : Comparable A} (a : A) (x : \List.Fixed[n, A]) .
  List.test.member a (convert.into.list x).

End test. (* List.Fixed.test *)

(* A list of a fixed length walks as the list it converts into. *)
#[export]
Instance List_Fixed_iterable
  : \forall {n : Nat0} {A : \Universe}, Iterable \List.Fixed[n, A] A :=
  \fun (n : Nat0) (A : \Universe) .
    ({| Iterable.State := \List[A]
      ; Iterable.seed := \fun (x : \List.Fixed[n, A]) . convert.into.list x
      ; Iterable.iterator :=
          {| Iterator.next := \fun (l : \List[A]) . List.pop l ; Iterator.wf := List.wf |} |}).


Module Law. (* List.Fixed.Law *)

Module conversion. (* List.Fixed.Law.conversion *)

Module list. (* List.Fixed.Law.conversion.list *)

(* List.Fixed.Law.conversion.list.retraction *)
Theorem retraction
  : \forall {n : Nat0} {A : \Universe} (x : \List.Fixed[n, A]),
      convert.from.list n (convert.into.list x) = Some x.
Proof.
  intros n A x.
  match &x with | m B e | m B c a (x' by IH) end per List.Fixed.induction.
  - match &m with | | k end.
    + match &e with | end.
      quod idem est.
    + match &e with end.
  - match &m with | | k end.
    + match &c with end.
    + match &c with | end.
      ipso (congru ((\map) (Cons (n := Nat0.Positive &k) I &a)), &IH).
Qed.

(* List.Fixed.Law.conversion.list.length *)
Theorem length
  : \forall {n : Nat0} {A : \Universe} (x : \List.Fixed[n, A]),
      \cardinality (convert.into.list x) = Nat0.Fast.convert.from.nat0 n.
Proof.
  intros n A x.
  unfold (\cardinality _), List.List_sized in |- *.
  match &x with | m B e | m B c a (x' by IH) end per List.Fixed.induction.
  - match &m with | | k end.
    + quod idem est.
    + match &e with end.
  - match &m with | | k end.
    + match &c with end.
    + match &k with | | k' end.
      * ipso (congru (\increment), &IH).
      * ipso (congru (\increment), &IH).
Qed.

(* List.Fixed.Law.conversion.list.injectivity *)
Theorem injectivity
  : \forall {n : Nat0} {A : \Universe} (x : \List.Fixed[n, A]) (y : \List.Fixed[n, A]),
      convert.into.list x = convert.into.list y -> x = y.
Proof.
  intros n A x y e.
  let proof hx := conversion.list.retraction &x.
  let proof hy := conversion.list.retraction &y.
  leibniz &e in &hx.
  leibniz &hy in &hx.
  ipso (Option.Law.some.injectivity &hx).
Qed.


(* List.Fixed.Law.conversion.list.naturality *)
Theorem naturality
  : \forall {n : Nat0} {A : \Universe} {B : \Universe} (f : A -> B) (x : \List.Fixed[n, A]),
      convert.into.list (map f x) = f \map (convert.into.list x).
Proof.
  intros n A B f x.
  match &x with | m E e | m E c a (x' by IH) end per List.Fixed.induction.
  - quod idem est.
  - simpl.
    leibniz (&IH &f) in |- *.
    quod idem est.
Qed.

End list. (* List.Fixed.Law.conversion.list *)

End conversion. (* List.Fixed.Law.conversion *)

Module membership. (* List.Fixed.Law.membership *)

(* List.Fixed.Law.membership.reflection *)
Theorem reflection
  : \forall {n : Nat0} {A : \Universe} {C : Comparable A} (a : A) (x : \List.Fixed[n, A]),
      Assert (test.member a x) \Biconditional Contains a x.
Proof.
  intros n A C a x.
  unfold test.member, Contains in |- *.
  ipso (List.Law.membership.reflection &a (convert.into.list &x)).
Qed.

End membership. (* List.Fixed.Law.membership *)

Module mapping. (* List.Fixed.Law.mapping *)

(* List.Fixed.Law.mapping.identity *)
Theorem identity
  : \forall {n : Nat0} {A : \Universe} (x : \List.Fixed[n, A]), map (\fun (a : A) . a) x = x.
Proof.
  intros n A x.
  let proof h := conversion.list.naturality (\fun (a : A) . a) &x.
  leibniz (Functor.identity _ (convert.into.list &x)) in &h.
  ipso (conversion.list.injectivity _ _ &h).
Qed.

(* List.Fixed.Law.mapping.composition *)
Theorem composition
  : \forall {n : Nat0} {A : \Universe} {B : \Universe} {C : \Universe} (f : A -> B) (g : B -> C)
      (x : \List.Fixed[n, A]),
      map g (map f x) = map (\fun (a : A) . g (f a)) x.
Proof.
  intros n A B C f g x.
  let proof h := conversion.list.naturality &g (map &f &x).
  leibniz (conversion.list.naturality &f &x) in &h.
  leibniz (Functor.composition _ _ _ &f &g (convert.into.list &x)) in &h.
  leibniz (symm (conversion.list.naturality (\fun (a : A) . &g (&f a)) &x)) in &h.
  ipso (conversion.list.injectivity _ _ &h).
Qed.

(* List.Fixed.Law.mapping.extensionality *)
Theorem extensionality
  : \forall {n : Nat0} {A : \Universe} {B : \Universe} (f : A -> B) (g : A -> B) (x : \List.Fixed[n, A]),
      (\forall (a : A), f a = g a) -> map f x = map g x.
Proof.
  intros n A B f g x e.
  let proof h := conversion.list.naturality &f &x.
  leibniz (Functor.extensionality _ _ &f &g (convert.into.list &x) &e) in &h.
  leibniz (symm (conversion.list.naturality &g &x)) in &h.
  ipso (conversion.list.injectivity _ _ &h).
Qed.

End mapping. (* List.Fixed.Law.mapping *)

Module equality. (* List.Fixed.Law.equality *)

(* List.Fixed.Law.equality.reflection *)
Theorem reflection
  : \forall {n : Nat0} {A : \Universe} {C : Comparable A} (x : \List.Fixed[n, A]) (y : \List.Fixed[n, A]),
      equal_to (==) x y = true \Biconditional x = y.
Proof.
  intros n A C x y.
  unfold equal_to in |- *.
  let proof h := List.Law.equality.reflection (convert.into.list &x) (convert.into.list &y).
  divide et impera.
  - intro t.
    ipso (conversion.list.injectivity &x &y (modus aequans &h, &t)).
  - intro e.
    leibniz &e in &h |- *.
    ipso (modus aequans &h, (Identity.reflexivity (convert.into.list &y))).
Qed.

End equality. (* List.Fixed.Law.equality *)

Module iteration. (* List.Fixed.Law.iteration *)

(* List.Fixed.Law.iteration.specification *)
Theorem specification
  : \forall {n : Nat0} {A : \Universe} (x : \List.Fixed[n, A]),
      List.convert.from.iterator (Iterable.seed x) = convert.into.list x.
Proof.
  intros n A x.
  ipso (List.Law.conversion.iterator.identity (convert.into.list &x)).
Qed.

End iteration. (* List.Fixed.Law.iteration *)

End Law. (* List.Fixed.Law *)

(* A list of a fixed length tells its values apart when its elements do. *)
#[export]
Instance List_Fixed_comparable
  : \forall {n : Nat0} {A : \Universe} {C : Comparable A}, Comparable \List.Fixed[n, A] :=
  \fun (n : Nat0) (A : \Universe) (C : Comparable A) .
    ({| Setoid.Decidable.equal_to := equal_to (==)
      ; Setoid.Decidable.reflection := List.Fixed.Law.equality.reflection |}).

#[export]
Instance List_Fixed_hash
  : \forall {n : Nat0} {A : \Universe} {X : Hash A}, Hash \List.Fixed[n, A] :=
  \fun (n : Nat0) (A : \Universe) (X : Hash A) .
    ({| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb Hash.absorb |}).

End Fixed. (* List.Fixed *)

#[export]
Abbreviation Fixed := Fixed.T.

End List. (* List *)

Export (notations) List.Fixed.

#[export]
Existing Instance List.Fixed.List_Fixed_comparable.

#[export]
Existing Instance List.Fixed.List_Fixed_hash.

#[export]
Existing Instance List.Fixed.List_Fixed_iterable.


#[export]
Instance List_Fixed_functor
  : \forall {n : Nat0}, Functor (List.Fixed n) :=
  \fun (n : Nat0) .
    ({| Functor.map            := \fun (A : \Universe) (B : \Universe) . @List.Fixed.map n A B
      ; Functor.identity       := @List.Fixed.Law.mapping.identity n
      ; Functor.composition    := @List.Fixed.Law.mapping.composition n
      ; Functor.extensionality := @List.Fixed.Law.mapping.extensionality n |}).

(* The count is the length the type fixes, in binary. *)
#[export]
Instance List_Fixed_sized
  : \forall {n : Nat0} {A : \Universe}, Sized (List.Fixed n A) :=
  \fun (n : Nat0) (A : \Universe) .
    ({| Sized.cardinality := \fun (_ : List.Fixed n A) . Nat0.Fast.convert.from.nat0 n |}).

#[export]
Instance List_Fixed_container
  : \forall {n : Nat0} {A : \Universe}, Container (List.Fixed n A) A :=
  \fun (n : Nat0) (A : \Universe) .
    ({| Container.Contains := @List.Fixed.Contains n A |}).
