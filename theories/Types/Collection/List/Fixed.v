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
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Container.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.
From Principia Require Import Types.Typeclass.Iterable.
From Principia Require Import Types.Typeclass.Iterator.
From Principia Require Import Types.Typeclass.Monad.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Sized.

Module List. (* List *)

#[local]
Open Scope principia_list_scope.
#[local]
Open Scope principia_nat0_fast_scope.

Module Fixed. (* List.Fixed *)

Module Plus. (* List.Fixed.Plus *)

(* A list of exactly [k] elements of [A], [k] a [Nat] and so at least one:
 * [k] nested [Product]s of [A] ending in [Unit], the values a heterogeneous
 * list of [k] places of type [A] has. It is computed from [k] itself rather
 * than from a [List \Universe], which would put [A] a universe below [List]'s own
 * operations and leave no room for the instances of [Fixed]. The name is
 * that of [List.Plus]: one element or more.
 *)
(* List.Fixed.Plus.T *)
(* [Nat -> \Universe -> \Universe] *)
Fixpoint T (k : Nat) (A : \Universe) : \Universe :=
  match k with
  | Nat.One          => Product A Unit
  | Nat.Successor k' => Product A (T k' A)
  end.

#[export]
Abbreviation Plus := T.

(* List.Fixed.Plus.map *)
(* [\forall {A : \Universe} {B : \Universe}, (A -> B) -> \forall {k : Nat}, Plus k A -> Plus k B] *)
Fixpoint map {A : \Universe} {B : \Universe} (f : A -> B) {k : Nat} : Plus k A -> Plus k B :=
  match k return Plus k A -> Plus k B with
  | Nat.One          =>
      \fun (x : Product A Unit) .
        match x with
        | a \product u => ((f a) \product u)
        end
  | Nat.Successor k' =>
      \fun (x : Product A (Plus k' A)) .
        match x with
        | a \product x' => ((f a) \product (map f (k := k') x'))
        end
  end.

Module convert. (* List.Fixed.Plus.convert *)

Module into. (* List.Fixed.Plus.convert.into *)

(* List.Fixed.Plus.convert.into.list *)
(* [\forall {A : \Universe} {k : Nat}, Plus k A -> \List[A]] *)
Fixpoint list {A : \Universe} {k : Nat} : Plus k A -> \List[A] :=
  match k return Plus k A -> \List[A] with
  | Nat.One          =>
      \fun (x : Product A Unit) .
        match x with
        | a \product _ => a :: []
        end
  | Nat.Successor k' =>
      \fun (x : Product A (Plus k' A)) .
        match x with
        | a \product x' => a :: list (k := k') x'
        end
  end.

End into. (* List.Fixed.Plus.convert.into *)

Module from. (* List.Fixed.Plus.convert.from *)

(* The length is given, since a list of any other length has no answer. *)
(* List.Fixed.Plus.convert.from.list *)
(* [\forall {A : \Universe} (k : Nat), \List[A] -> Option (Plus k A)] *)
Fixpoint list {A : \Universe} (k : Nat) (l : \List[A]) : Option (Plus k A) :=
  match k return Option (Plus k A) with
  | Nat.One          =>
      match l with
      | a :: [] => Some (a \product Unit.introduction)
      | _       => None
      end
  | Nat.Successor k' =>
      match l with
      | []      => None
      | a :: l' => (Product.introduction a) \map (list k' l')
      end
  end.

End from. (* List.Fixed.Plus.convert.from *)

End convert. (* List.Fixed.Plus.convert *)

(* A list of a fixed length walks as the list it converts into. *)
#[export]
Instance List_Fixed_Plus_iterable
  : \forall {k : Nat} {A : \Universe}, Iterable (Plus k A) A :=
  \fun (k : Nat) (A : \Universe) .
    ({| Iterable.State := \List[A]
      ; Iterable.seed := \fun (x : Plus k A) . convert.into.list x
      ; Iterable.iterator :=
          {| Iterator.next := \fun (l : \List[A]) . List.pop l ; Iterator.wf := List.wf |} |}).

Module Law. (* List.Fixed.Plus.Law *)

Module conversion. (* List.Fixed.Plus.Law.conversion *)

Module list. (* List.Fixed.Plus.Law.conversion.list *)

(* List.Fixed.Plus.Law.conversion.list.retraction *)
Theorem retraction
  : \forall {A : \Universe} {k : Nat} (x : Plus k A), convert.from.list k (convert.into.list x) = Some x.
Proof.
  intros A k.
  match k with | | k' by IH end per Nat.induction.
  - intro x.
    match &x with | a u end.
    match &u with | end.
    quod idem est.
  - intro x.
    match &x with | a x' end.
    simpl.
    leibniz (&IH &x') in |- *.
    unfold (_ \map _) in |- *.
    simpl.
    (* The two pairs differ only in how their second type is written,
     * [Plus k' A] against its unfolding.
     *)
    quod idem est.
Qed.

(* List.Fixed.Plus.Law.conversion.list.length *)
Theorem length
  : \forall {A : \Universe} {k : Nat} (x : Plus k A),
      \cardinality (convert.into.list x) = Nat.Fast.convert.from.nat k.
Proof.
  intros A k.
  unfold (\cardinality _), List.List_sized in |- *.
  match k with | | k' by IH end per Nat.induction.
  - intro x.
    match &x with | a u end.
    quod idem est.
  - intro x.
    match &x with | a x' end.
    simpl.
    leibniz (&IH &x') in |- *.
    quod idem est.
Qed.

(* List.Fixed.Plus.Law.conversion.list.naturality *)
Theorem naturality
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) {k : Nat} (x : Plus k A),
      convert.into.list (map f x) = f \map (convert.into.list x).
Proof.
  intros A B f k.
  match k with | | k' by IH end per Nat.induction.
  - intro x.
    match &x with | a u end.
    quod idem est.
  - intro x.
    match &x with | a x' end.
    simpl.
    leibniz (&IH &x') in |- *.
    quod idem est.
Qed.

End list. (* List.Fixed.Plus.Law.conversion.list *)

End conversion. (* List.Fixed.Plus.Law.conversion *)

Module iteration. (* List.Fixed.Plus.Law.iteration *)

(* List.Fixed.Plus.Law.iteration.specification *)
Theorem specification
  : \forall {k : Nat} {A : \Universe} (x : Plus k A),
      List.convert.from.iterator (Iterable.seed x) = convert.into.list x.
Proof.
  intros k A x.
  ipso (List.Law.conversion.iterator.identity (convert.into.list &x)).
Qed.

End iteration. (* List.Fixed.Plus.Law.iteration *)

End Law. (* List.Fixed.Plus.Law *)

End Plus. (* List.Fixed.Plus *)

#[export]
Abbreviation Plus := Plus.T.

(* A list of exactly [n] elements, all of type [A]: [Unit] for none, else a
 * [Plus].
 *)
(* List.Fixed.T *)
(* [Nat0 -> \Universe -> \Universe] *)
Definition T := \fun (n : Nat0) (A : \Universe) .
  match n with
  | Nat0.Zero       => Unit
  | Nat0.Positive k => Plus k A
  end.

#[export]
Abbreviation Fixed := T.

(* [List.Fixed n A] with its length and its element type in brackets. *)
#[global]
Notation "\List.Fixed[ n , A ]" := (T n A) (only parsing, n at level 200, A at level 200)
  : principia_type_scope.

(* List.Fixed.map *)
(* [\forall {n : Nat0} {A : \Universe} {B : \Universe}, (A -> B) -> \List.Fixed[n, A] -> \List.Fixed[n, B]] *)
Definition map
  : \forall {n : Nat0} {A : \Universe} {B : \Universe}, (A -> B) -> \List.Fixed[n, A] -> \List.Fixed[n, B]
  := \fun {n : Nat0} {A : \Universe} {B : \Universe} (f : A -> B) .
      match n return \List.Fixed[n, A] -> \List.Fixed[n, B] with
      | Nat0.Zero       => \fun (x : Unit) . x
      | Nat0.Positive k => Plus.map f (k := k)
      end.

Module convert. (* List.Fixed.convert *)

Module into. (* List.Fixed.convert.into *)

(* List.Fixed.convert.into.list *)
(* [\forall {n : Nat0} {A : \Universe}, \List.Fixed[n, A] -> \List[A]] *)
Definition list
  : \forall {n : Nat0} {A : \Universe}, \List.Fixed[n, A] -> \List[A]
  := \fun {n : Nat0} {A : \Universe} .
      match n return \List.Fixed[n, A] -> \List[A] with
      | Nat0.Zero       => \fun (_ : Unit) . []
      | Nat0.Positive k => Plus.convert.into.list (k := k)
      end.

End into. (* List.Fixed.convert.into *)

Module from. (* List.Fixed.convert.from *)

(* The length is given, since a list of any other length has no answer. *)
(* List.Fixed.convert.from.list *)
(* [\forall (n : Nat0) {A : \Universe}, \List[A] -> Option \List.Fixed[n, A]] *)
Definition list
  : \forall (n : Nat0) {A : \Universe}, \List[A] -> Option \List.Fixed[n, A]
  := \fun (n : Nat0) {A : \Universe} (l : \List[A]) .
      match n return Option \List.Fixed[n, A] with
      | Nat0.Zero       =>
          match l with
          | [] => Some Unit.introduction
          | _  => None
          end
      | Nat0.Positive k => Plus.convert.from.list k l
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
  match &n with | | k end.
  - match &x with | end.
    simpl.
    (* The two sides differ only in how the type under [Some] is written,
     * [Fixed Nat0.Zero A] against [Unit].
     *)
    quod idem est.
  - simpl.
    ipso (List.Fixed.Plus.Law.conversion.list.retraction &x).
Qed.

(* List.Fixed.Law.conversion.list.length *)
Theorem length
  : \forall {n : Nat0} {A : \Universe} (x : \List.Fixed[n, A]),
      \cardinality (convert.into.list x) = Nat0.Fast.convert.from.nat0 n.
Proof.
  intros n A x.
  match &n with | | k end; try? [quod idem est].
  simpl.
  ipso (List.Fixed.Plus.Law.conversion.list.length &x).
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
  match &n with | | k end; try? [quod idem est].
  simpl.
  ipso (List.Fixed.Plus.Law.conversion.list.naturality &f &x).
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
Existing Instance List.Fixed.Plus.List_Fixed_Plus_iterable.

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
