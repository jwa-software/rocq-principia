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
From Principia Require Import Types.Typeclass.Applicative.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Container.
From Principia Require Import Types.Typeclass.Emptiable.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.
From Principia Require Import Types.Typeclass.Increment.
From Principia Require Import Types.Typeclass.Into.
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
(* [\Nat0 -> \Prop] *)
Definition Ended := \fun (n : \Nat0) .
  match n with
  | Nat0.Zero       => \Verum
  | Nat0.Positive _ => \Falsum
  end.

(* [n] is not [0]. *)
(* List.Fixed.Continued *)
(* [\Nat0 -> \Prop] *)
Definition Continued := \fun (n : \Nat0) .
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
Inductive T | (n : \Nat0) (A : \Universe) : \Universe :=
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

(* A value written as a tuple, one element only with a comma after it. *)
#[global]
Notation "( x , y , .. , z )" := (Cons \verum x (Cons \verum y .. (Cons \verum z (Nil \verum)) ..))
  (only parsing)
  : principia_list_fixed_scope.

#[global]
Notation "( x , )" := (Cons \verum x (Nil \verum))
  (only parsing)
  : principia_list_fixed_scope.

#[global]
Notation "( )" := (Nil \verum)
  (only parsing)
  : principia_list_fixed_scope.

#[export]
Instance List_Fixed_emptiable
  : \forall {A : \Universe}, Emptiable \List.Fixed[0, A] :=
  \fun (A : \Universe) . ({| Emptiable.empty := List.Fixed.Nil (n := Nat0.Zero) \verum |}).

(* The eliminator that [match ... by] takes, written out. *)
(* List.Fixed.induction *)
Definition induction
  : \forall (P : \forall (n : \Nat0) (A : \Universe), \List.Fixed[n, A] -> \Prop),
      (\forall (n : \Nat0) (A : \Universe) (e : Ended n), P n A (Nil e)) ->
      (\forall (n : \Nat0) (A : \Universe) (c : Continued n) (a : A)
         (x : \List.Fixed[Nat0.decrement.saturating n, A]),
         P (Nat0.decrement.saturating n) A x -> P n A (Cons c a x)) ->
      \forall (n : \Nat0) (A : \Universe) (x : \List.Fixed[n, A]), P n A x
  := \fun (P : \forall (n : \Nat0) (A : \Universe), \List.Fixed[n, A] -> \Prop)
      (base : \forall (n : \Nat0) (A : \Universe) (e : Ended n), P n A (Nil e))
      (step : \forall (n : \Nat0) (A : \Universe) (c : Continued n) (a : A)
                (x : \List.Fixed[Nat0.decrement.saturating n, A]),
                P (Nat0.decrement.saturating n) A x -> P n A (Cons c a x)) .
      fix go (n : \Nat0) (A : \Universe) (x : \List.Fixed[n, A]) {struct x} : P n A x :=
        match x with
        | Nil e       => base n A e
        | Cons c a x' => step n A c a x' (go (Nat0.decrement.saturating n) A x')
        end.

(* List.Fixed.map *)
(* [\forall {n : \Nat0} {A : \Universe} {B : \Universe}, (A -> B) -> \List.Fixed[n, A] ->
 *   \List.Fixed[n, B]]
 *)
Definition map := \fun {n : \Nat0} {A : \Universe} {B : \Universe} (f : A -> B) (x : \List.Fixed[n, A]) .
  (fix go {m : \Nat0} (x : \List.Fixed[m, A]) (k : \List.Fixed[m, B] -> \List.Fixed[n, B])
    {struct x} : \List.Fixed[n, B] :=
    match x with
    | Nil e       => k (Nil e)
    | Cons c a x' =>
        go x' (\fun (y : \List.Fixed[Nat0.decrement.saturating m, B]) . k (Cons c (f a) y))
    end)
    n x (\fun (y : \List.Fixed[n, B]) . y).

#[global]
Arguments map : simpl never.

Module replicate. (* List.Fixed.replicate *)

(* List.Fixed.replicate.nat *)
(* [\forall {A : \Universe} (k : \Nat), A -> \List.Fixed[k \into \Nat0, A]] *)
Definition nat := \fun {A : \Universe} (k : \Nat) (a : A) .
  (fix go (j : \Nat)
    : (\List.Fixed[j \into \Nat0, A] -> \List.Fixed[k \into \Nat0, A])
      -> \List.Fixed[k \into \Nat0, A] :=
    match j
      return
        (\List.Fixed[j \into \Nat0, A] -> \List.Fixed[k \into \Nat0, A])
        -> \List.Fixed[k \into \Nat0, A]
    with
    | Nat.One          =>
        \fun (c : \List.Fixed[Nat.One \into \Nat0, A] -> \List.Fixed[k \into \Nat0, A]) .
          c (Cons \verum a (Nil \verum))
    | Nat.Successor j' =>
        \fun (c
            : \List.Fixed[(Nat.Successor j') \into \Nat0, A]
              -> \List.Fixed[k \into \Nat0, A]) .
          go j' (\fun (y : \List.Fixed[j' \into \Nat0, A]) . c (Cons \verum a y))
    end)
    k (\fun (y : \List.Fixed[k \into \Nat0, A]) . y).

#[global]
Arguments nat : simpl never.

End replicate. (* List.Fixed.replicate *)

(* [n] copies of [a]. *)
(* List.Fixed.replicate *)
(* [\forall (n : \Nat0) {A : \Universe}, A -> \List.Fixed[n, A]] *)
Definition replicate
  : \forall (n : \Nat0) {A : \Universe}, A -> \List.Fixed[n, A]
  := \fun (n : \Nat0) {A : \Universe} (a : A) .
      match n return \List.Fixed[n, A] with
      | Nat0.Zero       => Nil \verum
      | Nat0.Positive k => replicate.nat k a
      end.

(* The function at each place of [fs] applied to the element at the same place of [x]. *)
(* List.Fixed.ap *)
(* [\forall {n : \Nat0} {A : \Universe} {B : \Universe},
 *    \List.Fixed[n, A -> B] -> \List.Fixed[n, A] -> \List.Fixed[n, B]]
 *)
Definition ap := \fun {n : \Nat0} {A : \Universe} {B : \Universe} (fs : \List.Fixed[n, A -> B])
    (x : \List.Fixed[n, A]) .
  (fix go {m : \Nat0} (fs : \List.Fixed[m, A -> B]) (x : \List.Fixed[m, A])
    (k : \List.Fixed[m, B] -> \List.Fixed[n, B]) {struct x} : \List.Fixed[n, B] :=
    match x with
    | Nil e       => k (Nil e)
    | Cons c a x' =>
        match fs with
        | Nil e        => k (Nil e)
        | Cons _ f fs' =>
            go fs' x'
              (\fun (y : \List.Fixed[Nat0.decrement.saturating m, B]) . k (Cons c (f a) y))
        end
    end)
    n fs x (\fun (y : \List.Fixed[n, B]) . y).

#[global]
Arguments ap : simpl never.

(* A list of a fixed length as the list of its elements. *)
#[export]
Instance List_Fixed_into_list
  : \forall {n : \Nat0} {A : \Universe}, \List.Fixed[n, A] \Into \List[A] :=
  \fun (n : \Nat0) (A : \Universe) .
    ({| Into.into :=
        \fun (x : \List.Fixed[n, A]) .
          (fix go {m : \Nat0} (x : \List.Fixed[m, A]) (k : \List[A] -> \List[A])
            {struct x} : \List[A] :=
            match x with
            | Nil _       => k []
            | Cons _ a x' => go x' (\fun (l : \List[A]) . k (a :: l))
            end)
            n x (\fun (l : \List[A]) . l) |}).

(* The length is the one the target type gives, since a list of any other length has no answer. *)
#[export]
Instance List_into_option_list_fixed
  : \forall {n : \Nat0} {A : \Universe}, \List[A] \Into Option \List.Fixed[n, A] :=
  \fun (n : \Nat0) (A : \Universe) .
    ({| Into.into :=
        \fun (l : \List[A]) .
          (fix go (m : \Nat0) (l : \List[A])
            (k : Option \List.Fixed[m, A] -> Option \List.Fixed[n, A])
            {struct l} : Option \List.Fixed[n, A] :=
            match m
              return
                (Option \List.Fixed[m, A] -> Option \List.Fixed[n, A])
                -> Option \List.Fixed[n, A]
            with
            | Nat0.Zero       =>
                \fun (c : Option \List.Fixed[Nat0.Zero, A] -> Option \List.Fixed[n, A]) .
                  match l with
                  | [] => c (Some (Nil (n := Nat0.Zero) \verum))
                  | _  => c None
                  end
            | Nat0.Positive j =>
                \fun (c : Option \List.Fixed[Nat0.Positive j, A] -> Option \List.Fixed[n, A]) .
                  match l with
                  | []      => c None
                  | a :: l' =>
                      go (Nat0.decrement.saturating (Nat0.Positive j)) l'
                        (\fun (o
                            : Option \List.Fixed[Nat0.decrement.saturating (Nat0.Positive j), A]) .
                          c ((Cons (n := Nat0.Positive j) \verum a) \map o))
                  end
            end k)
            n l (\fun (o : Option \List.Fixed[n, A]) . o) |}).

(* List.Fixed.get *)
(* [\forall {n : \Nat0} {A : \Universe}, \Nat0.Fast -> \List.Fixed[n, A] -> Option A] *)
Definition get := \fun {n : \Nat0} {A : \Universe} (i : \Nat0.Fast) (x : \List.Fixed[n, A]) .
  List.nth i (x \into \List[A]).

(* List.Fixed.equal_to *)
(* [\forall {n : \Nat0} {A : \Universe}, (A -> A -> \Bool) -> \List.Fixed[n, A] -> \List.Fixed[n, A]
 *   -> \Bool]
 *)
Definition equal_to
  := \fun {n : \Nat0} {A : \Universe} (tester : A -> A -> \Bool) (x : \List.Fixed[n, A])
                        (y : \List.Fixed[n, A]) .
  List.equal_to tester (x \into \List[A]) (y \into \List[A]).

(* [x] comes before [y] when its elements come before those of [y] lexicographically. *)
(* List.Fixed.Precedes *)
(* [\forall {n : \Nat0} {A : \Universe},
 *    (A -> A -> \Prop) -> \List.Fixed[n, A] -> \List.Fixed[n, A] -> \Prop]
 *)
Definition Precedes
  := \fun {n : \Nat0} {A : \Universe} (R : A -> A -> \Prop) (x : \List.Fixed[n, A])
      (y : \List.Fixed[n, A]) .
  List.Precedes R (x \into \List[A]) (y \into \List[A]).

(* List.Fixed.precedes *)
(* [\forall {n : \Nat0} {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> \List.Fixed[n, A] -> \List.Fixed[n, A] -> \Bool]
 *)
Definition precedes
  := \fun {n : \Nat0} {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Fixed[n, A]) (y : \List.Fixed[n, A]) .
  (x \into \List[A]) \precedes (y \into \List[A]).

Module hash. (* List.Fixed.hash *)

(* [x] read into a hasher as the list of its elements. *)
(* List.Fixed.hash.absorb *)
(* [\forall {n : \Nat0} {A : \Universe} {S : \Universe} {Code : \Universe},
 *    Hasher S Code -> (A -> S -> S) -> \List.Fixed[n, A] -> S -> S]
 *)
Definition absorb
  := \fun {n : \Nat0} {A : \Universe} {S : \Universe} {Code : \Universe} {H : Hasher S Code}
                    (absorber : A -> S -> S) (x : \List.Fixed[n, A]) (s : S) .
  List.hash.absorb absorber (x \into \List[A]) s.

End hash. (* List.Fixed.hash *)

(* [a] is an element of [x], read on the list of its elements. *)
(* List.Fixed.Contains *)
(* [\forall {n : \Nat0} {A : \Universe}, A -> \List.Fixed[n, A] -> \Prop] *)
Definition Contains := \fun {n : \Nat0} {A : \Universe} (a : A) (x : \List.Fixed[n, A]) .
  List.Contains a (x \into \List[A]).

Module test. (* List.Fixed.test *)

(* Whether [a] is an element of [x], read on the list of its elements. *)
(* List.Fixed.test.member *)
(* [\forall {n : \Nat0} {A : \Universe} {C : Comparable A}, A -> \List.Fixed[n, A] -> \Bool] *)
Definition member
  := \fun {n : \Nat0} {A : \Universe} {C : Comparable A} (a : A) (x : \List.Fixed[n, A]) .
  List.test.member a (x \into \List[A]).

End test. (* List.Fixed.test *)

(* A list of a fixed length walks as the list it converts into. *)
#[export]
Instance List_Fixed_iterable
  : \forall {n : \Nat0} {A : \Universe}, Iterable \List.Fixed[n, A] A :=
  \fun (n : \Nat0) (A : \Universe) .
    ({| Iterable.State := \List[A]
      ; Iterable.seed := \fun (x : \List.Fixed[n, A]) . x \into \List[A]
      ; Iterable.iterator :=
          {| Iterator.next := \fun (l : \List[A]) . List.pop l ; Iterator.wf := List.wf |} |}).


Module Law. (* List.Fixed.Law *)

Module mapping1. (* List.Fixed.Law.mapping *)

(* The loop of [map] hands the list [map] gives to its continuation. *)
#[local]
Lemma loop
  : \forall {m : \Nat0} {A : \Universe} {B : \Universe} (f : A -> B) (x : \List.Fixed[m, A])
      (n : \Nat0) (k : \List.Fixed[m, B] -> \List.Fixed[n, B]),
      (fix go {m : \Nat0} (x : \List.Fixed[m, A]) (k : \List.Fixed[m, B] -> \List.Fixed[n, B])
        {struct x} : \List.Fixed[n, B] :=
        match x with
        | Nil e       => k (Nil e)
        | Cons c a x' =>
            go x' (\fun (y : \List.Fixed[Nat0.decrement.saturating m, B]) . k (Cons c (f a) y))
        end)
        m x k
      = k (map f x).
Proof.
  intros m A B f x.
  match &x with | m' E e | m' E c a (x' by IH) end by List.Fixed.induction;
    intros n k; try? [quod idem est].
  ipso (trans (&IH _ _ _), (symm (congru &k, (&IH _ _ _)))).
Qed.

Module case. (* List.Fixed.Law.mapping.case *)

(* List.Fixed.Law.mapping.case.base *)
Theorem base
  : \forall {n : \Nat0} {A : \Universe} {B : \Universe} (f : A -> B) (e : Ended n),
      map f (Nil (A := A) e) = Nil e.
Proof.
  intros n A B f e.
  quod idem est.
Qed.

(* List.Fixed.Law.mapping.case.recurrence *)
Theorem recurrence
  : \forall {n : \Nat0} {A : \Universe} {B : \Universe} (f : A -> B) (c : Continued n) (a : A)
      (x : \List.Fixed[Nat0.decrement.saturating n, A]),
      map f (Cons c a x) = Cons c (f a) (map f x).
Proof.
  intros n A B f c a x.
  ipso (mapping1.loop &f &x _ _).
Qed.

End case. (* List.Fixed.Law.mapping.case *)

End mapping1. (* List.Fixed.Law.mapping *)

Module conversion. (* List.Fixed.Law.conversion *)

Module into. (* List.Fixed.Law.conversion.into *)

Module list. (* List.Fixed.Law.conversion.into.list *)

(* The loop of the conversion into a list hands the list it gives to its continuation. *)
#[local]
Lemma loop
  : \forall {m : \Nat0} {A : \Universe} (x : \List.Fixed[m, A]) (k : \List[A] -> \List[A]),
      (fix go {m : \Nat0} (x : \List.Fixed[m, A]) (k : \List[A] -> \List[A]) {struct x}
        : \List[A] :=
        match x with
        | Nil _       => k []
        | Cons _ a x' => go x' (\fun (l : \List[A]) . k (a :: l))
        end)
        m x k
      = k (x \into \List[A]).
Proof.
  intros m A x.
  match &x with | m' E e | m' E c a (x' by IH) end by List.Fixed.induction;
    intro k; try? [quod idem est].
  ipso (trans (&IH _), (symm (congru &k, (&IH _)))).
Qed.

Module case. (* List.Fixed.Law.conversion.into.list.case *)

(* List.Fixed.Law.conversion.into.list.case.base *)
Theorem base
  : \forall {n : \Nat0} {A : \Universe} (e : Ended n), Nil (A := A) e \into \List[A] = [].
Proof.
  intros n A e.
  quod idem est.
Qed.

(* List.Fixed.Law.conversion.into.list.case.recurrence *)
Theorem recurrence
  : \forall {n : \Nat0} {A : \Universe} (c : Continued n) (a : A)
      (x : \List.Fixed[Nat0.decrement.saturating n, A]),
      Cons c a x \into \List[A] = a :: (x \into \List[A]).
Proof.
  intros n A c a x.
  ipso (conversion.into.list.loop &x _).
Qed.

End case. (* List.Fixed.Law.conversion.into.list.case *)

End list. (* List.Fixed.Law.conversion.into.list *)

End into. (* List.Fixed.Law.conversion.into *)

Module from. (* List.Fixed.Law.conversion.from *)

Module list. (* List.Fixed.Law.conversion.from.list *)

(* The loop of the conversion from a list hands the answer it gives to its continuation. *)
#[local]
Lemma loop
  : \forall {A : \Universe} (l : \List[A]) (m : \Nat0) (n : \Nat0)
      (k : Option \List.Fixed[m, A] -> Option \List.Fixed[n, A]),
      (fix go (m : \Nat0) (l : \List[A]) (k : Option \List.Fixed[m, A] -> Option \List.Fixed[n, A])
        {struct l} : Option \List.Fixed[n, A] :=
        match m
          return (Option \List.Fixed[m, A] -> Option \List.Fixed[n, A]) -> Option \List.Fixed[n, A]
        with
        | Nat0.Zero       =>
            \fun (c : Option \List.Fixed[Nat0.Zero, A] -> Option \List.Fixed[n, A]) .
              match l with
              | [] => c (Some (Nil (n := Nat0.Zero) \verum))
              | _  => c None
              end
        | Nat0.Positive j =>
            \fun (c : Option \List.Fixed[Nat0.Positive j, A] -> Option \List.Fixed[n, A]) .
              match l with
              | []      => c None
              | a :: l' =>
                  go (Nat0.decrement.saturating (Nat0.Positive j)) l'
                    (\fun (o : Option \List.Fixed[Nat0.decrement.saturating (Nat0.Positive j), A]) .
                      c ((Cons (n := Nat0.Positive j) \verum a) \map o))
              end
        end k)
        m l k
      = k (l \into Option \List.Fixed[m, A]).
Proof.
  intros A l.
  match &l with | Nil | Cons a (l' by IH) end by List.induction;
    intros m n k; match &m with | | j end; try? [quod idem est].
  ipso (trans (&IH _ _ _), (symm (congru &k, (&IH _ _ _)))).
Qed.

Module case. (* List.Fixed.Law.conversion.from.list.case *)

(* List.Fixed.Law.conversion.from.list.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (j : \Nat) (a : A) (l : \List[A]),
      (a :: l) \into Option \List.Fixed[j \into \Nat0, A]
      = (Cons (n := j \into \Nat0) \verum a)
          \map (l \into Option \List.Fixed[Nat0.decrement.saturating (j \into \Nat0), A]).
Proof.
  intros A j a l.
  ipso (conversion.from.list.loop &l _ _ _).
Qed.

End case. (* List.Fixed.Law.conversion.from.list.case *)

End list. (* List.Fixed.Law.conversion.from.list *)

End from. (* List.Fixed.Law.conversion.from *)

Module list. (* List.Fixed.Law.conversion.list *)

(* List.Fixed.Law.conversion.list.retraction *)
Theorem retraction
  : \forall {n : \Nat0} {A : \Universe} (x : \List.Fixed[n, A]),
      (x \into \List[A]) \into Option \List.Fixed[n, A] = Some x.
Proof.
  intros n A x.
  match &x with | m B e | m B c a (x' by IH) end by List.Fixed.induction.
  - match &m with | | k end.
    + match &e with | end.
      quod idem est.
    + match &e with end.
  - match &m with | | k end.
    + match &c with end.
    + match &c with | end.
      euclid ((Cons (n := Nat0.Positive &k) \verum &a &x') \into \List[&B])
          \into Option \List.Fixed[Nat0.Positive &k, &B]
        = (&a :: (&x' \into \List[&B])) \into Option \List.Fixed[Nat0.Positive &k, &B]
          per conversion.into.list.case.recurrence (n := Nat0.Positive &k) \verum &a &x'
        = (Cons (n := Nat0.Positive &k) \verum &a)
            \map ((&x' \into \List[&B])
                    \into Option \List.Fixed[Nat0.decrement.saturating (Nat0.Positive &k), &B])
          per conversion.from.list.case.recurrence &k &a (&x' \into \List[&B])
        = (Cons (n := Nat0.Positive &k) \verum &a) \map (Some &x')
          per &IH
        = Some (Cons (n := Nat0.Positive &k) \verum &a &x')
          per definitionem.
Qed.

(* List.Fixed.Law.conversion.list.length *)
Theorem length
  : \forall {n : \Nat0} {A : \Universe} (x : \List.Fixed[n, A]),
      \cardinality (x \into \List[A]) = n \into \Nat0.Fast.
Proof.
  intros n A x.
  match &x with | m B e | m B c a (x' by IH) end by List.Fixed.induction.
  - match &m with | | k end.
    + quod idem est.
    + match &e with end.
  - leibniz (conversion.into.list.case.recurrence &c &a &x') in |- *.
    match &m with | | k end.
    + match &c with end.
    + match &k with | | k' end.
      * ipso (trans (List.Law.length.case.recurrence &a (&x' \into \List[&B])), (congru (\increment), &IH)).
      * ipso (trans (List.Law.length.case.recurrence &a (&x' \into \List[&B])), (congru (\increment), &IH)).
Qed.

(* List.Fixed.Law.conversion.list.injectivity *)
Theorem injectivity
  : \forall {n : \Nat0} {A : \Universe} (x : \List.Fixed[n, A]) (y : \List.Fixed[n, A]),
      x \into \List[A] = y \into \List[A] -> x = y.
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
  : \forall {n : \Nat0} {A : \Universe} {B : \Universe} (f : A -> B) (x : \List.Fixed[n, A]),
      map f x \into \List[B] = f \map (x \into \List[A]).
Proof.
  intros n A B f x.
  match &x with | m E e | m E c a (x' by IH) end by List.Fixed.induction.
  - quod idem est.
  - leibniz
      -> (mapping1.case.recurrence &f &c &a &x'),
      -> (conversion.into.list.case.recurrence &c (&f &a) (map &f &x')),
      -> (conversion.into.list.case.recurrence &c &a &x')
      in |- *.
    leibniz (&IH &f) in |- *.
    apply \delta-reduction (_ \map _), List.List_functor to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    apply \beta-reduction to |- *.
    leibniz (List.Law.mapping.case.recurrence &f &a (&x' \into \List[&E])) in |- *.
    quod idem est.
Qed.

End list. (* List.Fixed.Law.conversion.list *)

End conversion. (* List.Fixed.Law.conversion *)

Module membership. (* List.Fixed.Law.membership *)

(* List.Fixed.Law.membership.reflection *)
Theorem reflection
  : \forall {n : \Nat0} {A : \Universe} {C : Comparable A} (a : A) (x : \List.Fixed[n, A]),
      Assert (test.member a x) \Biconditional Contains a x.
Proof.
  intros n A C a x.
  unfold test.member, Contains in |- *.
  ipso (List.Law.membership.reflection &a (&x \into \List[&A])).
Qed.

End membership. (* List.Fixed.Law.membership *)

Module mapping2. (* List.Fixed.Law.mapping *)

(* List.Fixed.Law.mapping.identity *)
Theorem identity
  : \forall {n : \Nat0} {A : \Universe} (x : \List.Fixed[n, A]), map (\fun (a : A) . a) x = x.
Proof.
  intros n A x.
  let proof h := conversion.list.naturality (\fun (a : A) . a) &x.
  leibniz (Functor.identity _ (&x \into \List[&A])) in &h.
  ipso (conversion.list.injectivity _ _ &h).
Qed.

(* List.Fixed.Law.mapping.composition *)
Theorem composition
  : \forall {n : \Nat0} {A : \Universe} {B : \Universe} {C : \Universe} (f : A -> B) (g : B -> C)
      (x : \List.Fixed[n, A]),
      map g (map f x) = map (\fun (a : A) . g (f a)) x.
Proof.
  intros n A B C f g x.
  let proof h := conversion.list.naturality &g (map &f &x).
  leibniz (conversion.list.naturality &f &x) in &h.
  leibniz (Functor.composition _ _ _ &f &g (&x \into \List[&A])) in &h.
  leibniz (symm (conversion.list.naturality (\fun (a : A) . &g (&f a)) &x)) in &h.
  ipso (conversion.list.injectivity _ _ &h).
Qed.

(* List.Fixed.Law.mapping.extensionality *)
Theorem extensionality
  : \forall {n : \Nat0} {A : \Universe} {B : \Universe} (f : A -> B) (g : A -> B)
    (x : \List.Fixed[n, A]),
      (\forall (a : A), f a = g a) -> map f x = map g x.
Proof.
  intros n A B f g x e.
  let proof h := conversion.list.naturality &f &x.
  leibniz (Functor.extensionality _ _ &f &g (&x \into \List[&A]) &e) in &h.
  leibniz (symm (conversion.list.naturality &g &x)) in &h.
  ipso (conversion.list.injectivity _ _ &h).
Qed.

End mapping2. (* List.Fixed.Law.mapping *)

Module mapping := mapping1 <+ mapping2. (* List.Fixed.Law.mapping *)

Module replication. (* List.Fixed.Law.replication *)

Module nat. (* List.Fixed.Law.replication.nat *)

(* The loop of [replicate.nat] hands the list it gives to its continuation. *)
#[local]
Lemma loop
  : \forall {A : \Universe} (a : A) (j : \Nat) (k : \Nat)
      (c : \List.Fixed[j \into \Nat0, A] -> \List.Fixed[k \into \Nat0, A]),
      (fix go (j : \Nat)
        : (\List.Fixed[j \into \Nat0, A] -> \List.Fixed[k \into \Nat0, A])
          -> \List.Fixed[k \into \Nat0, A] :=
        match j
          return
            (\List.Fixed[j \into \Nat0, A] -> \List.Fixed[k \into \Nat0, A])
            -> \List.Fixed[k \into \Nat0, A]
        with
        | Nat.One          =>
            \fun (c : \List.Fixed[Nat.One \into \Nat0, A] -> \List.Fixed[k \into \Nat0, A]) .
              c (Cons \verum a (Nil \verum))
        | Nat.Successor j' =>
            \fun (c
                : \List.Fixed[(Nat.Successor j') \into \Nat0, A]
                  -> \List.Fixed[k \into \Nat0, A]) .
              go j' (\fun (y : \List.Fixed[j' \into \Nat0, A]) . c (Cons \verum a y))
        end)
        j c
      = c (replicate.nat j a).
Proof.
  intros A a j.
  match &j with | One | Successor (j' by IH) end by Nat.induction;
    intros k c; try? [quod idem est].
  ipso (trans (&IH _ _), (symm (congru &c, (&IH _ _)))).
Qed.

Module case. (* List.Fixed.Law.replication.nat.case *)

(* List.Fixed.Law.replication.nat.case.base *)
Theorem base : \forall {A : \Universe} (a : A), replicate.nat Nat.One a = Cons \verum a (Nil \verum).
Proof.
  intros A a.
  quod idem est.
Qed.

(* List.Fixed.Law.replication.nat.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (k : \Nat) (a : A),
      replicate.nat (Nat.Successor k) a = Cons \verum a (replicate.nat k a).
Proof.
  intros A k a.
  ipso (replication.nat.loop &a &k _ _).
Qed.

End case. (* List.Fixed.Law.replication.nat.case *)

(* List.Fixed.Law.replication.nat.conversion *)
Lemma conversion
  : \forall {A : \Universe} (k : \Nat) (a : A),
      replicate.nat k a \into \List[A] = List.replicate.nat k a.
Proof.
  intros A k a.
  match k with | | k' by IH end by Nat.induction.
  - quod idem est.
  - leibniz
      -> (replication.nat.case.recurrence &k' &a),
      -> (List.Law.replication.nat.case.recurrence &k' &a),
      -> (symm &IH)
      in |- *.
    ipso (conversion.into.list.case.recurrence _ _ _).
Qed.

End nat. (* List.Fixed.Law.replication.nat *)

(* [List.Law.replication.specification] turns [List.replicate] into
 * [List.replicate.nat], which [replication.nat.conversion] is stated with.
 *)
(* List.Fixed.Law.replication.conversion *)
Theorem conversion
  : \forall (n : \Nat0) {A : \Universe} (a : A),
      replicate n a \into \List[A] = List.replicate (n \into \Nat0.Fast) a.
Proof.
  intros n A a.
  match &n with | | k end.
  - quod idem est.
  - euclid (replicate (&k \into \Nat0) &a) \into \List[&A]
      = (replicate.nat &k &a) \into \List[&A]
        per definitionem
      = List.replicate.nat &k &a
        per replication.nat.conversion &k &a
      = List.replicate.nat ((&k \into \Nat.Fast) \into \Nat) &a
        per Nat.Fast.Law.conversion.retraction &k
      = List.replicate ((&k \into \Nat.Fast) \into \Nat0.Fast) &a
        per List.Law.replication.specification (&k \into \Nat.Fast) &a
      = List.replicate ((&k \into \Nat0) \into \Nat0.Fast) &a
        per definitionem.
Qed.

(* List.Fixed.Law.replication.ending *)
Lemma ending
  : \forall {n : \Nat0} {A : \Universe} (e : Ended n) (a : A), replicate n a = Nil e.
Proof.
  intros n A e a.
  match &n : Nat0 with | Zero | Positive k end.
  - match &e : Verum with | introduction end.
    quod idem est.
  - match &e with end.
Qed.

(* List.Fixed.Law.replication.continuation *)
Lemma continuation
  : \forall {n : \Nat0} {A : \Universe} (c : Continued n) (a : A),
      replicate n a = Cons c a (replicate (Nat0.decrement.saturating n) a).
Proof.
  intros n A c a.
  match &n : Nat0 with | Zero | Positive k end.
  - match &c with end.
  - match &c : Verum with | introduction end.
    match &k with | One | Successor k' end; try? [quod idem est].
    ipso (replication.nat.case.recurrence &k' &a).
Qed.

End replication. (* List.Fixed.Law.replication *)

Module application. (* List.Fixed.Law.application *)

(* The loop of [ap] hands the list it gives to its continuation. *)
#[local]
Lemma loop
  : \forall {m : \Nat0} {A : \Universe} {B : \Universe} (x : \List.Fixed[m, A])
      (fs : \List.Fixed[m, A -> B]) (n : \Nat0) (k : \List.Fixed[m, B] -> \List.Fixed[n, B]),
      (fix go {m : \Nat0} (fs : \List.Fixed[m, A -> B]) (x : \List.Fixed[m, A])
        (k : \List.Fixed[m, B] -> \List.Fixed[n, B]) {struct x} : \List.Fixed[n, B] :=
        match x with
        | Nil e       => k (Nil e)
        | Cons c a x' =>
            match fs with
            | Nil e        => k (Nil e)
            | Cons _ f fs' =>
                go fs' x'
                  (\fun (y : \List.Fixed[Nat0.decrement.saturating m, B]) . k (Cons c (f a) y))
            end
        end)
        m fs x k
      = k (ap fs x).
Proof.
  intros m A B x.
  match &x with | m' E e | m' E c a (x' by IH) end by List.Fixed.induction;
    intros fs n k; try? [quod idem est].
  match &fs with | e | c' f fs' end; try? [quod idem est].
  ipso (trans (&IH _ _ _), (symm (congru &k, (&IH _ _ _)))).
Qed.

Module case. (* List.Fixed.Law.application.case *)

(* List.Fixed.Law.application.case.base *)
Theorem base
  : \forall {n : \Nat0} {A : \Universe} {B : \Universe} (fs : \List.Fixed[n, A -> B]) (e : Ended n),
      ap fs (Nil e) = Nil e.
Proof.
  intros n A B fs e.
  quod idem est.
Qed.

(* List.Fixed.Law.application.case.recurrence *)
Theorem recurrence
  : \forall {n : \Nat0} {A : \Universe} {B : \Universe} (c' : Continued n) (f : A -> B)
      (fs : \List.Fixed[Nat0.decrement.saturating n, A -> B]) (c : Continued n) (a : A)
      (x : \List.Fixed[Nat0.decrement.saturating n, A]),
      ap (Cons c' f fs) (Cons c a x) = Cons c (f a) (ap fs x).
Proof.
  intros n A B c' f fs c a x.
  ipso (application.loop &x &fs _ _).
Qed.

End case. (* List.Fixed.Law.application.case *)

(* List.Fixed.Law.application.mapping *)
Theorem mapping
  : \forall {n : \Nat0} {A : \Universe} {B : \Universe} (f : A -> B) (x : \List.Fixed[n, A]),
      map f x = ap (replicate n f) x.
Proof.
  intros n A B f x.
  match &x with | m E e | m E c a (x' by IH) end by List.Fixed.induction.
  - quod idem est.
  - leibniz (replication.continuation &c &f) in |- *.
    leibniz
      -> (mapping.case.recurrence &f &c &a &x'),
      -> (application.case.recurrence &c &f (replicate (Nat0.decrement.saturating &m) &f) &c &a &x')
      in |- *.
    ipso (congru (Cons &c (&f &a)), (&IH &f)).
Qed.

(* List.Fixed.Law.application.identity *)
Theorem identity
  : \forall {n : \Nat0} {A : \Universe} (x : \List.Fixed[n, A]),
      ap (replicate n (\fun (a : A) . a)) x = x.
Proof.
  intros n A x.
  leibniz (symm (application.mapping (\fun (a : &A) . a) &x)) in |- *.
  ipso (mapping.identity &x).
Qed.

(* List.Fixed.Law.application.composition *)
Theorem composition
  : \forall {n : \Nat0} {A : \Universe} {B : \Universe} {C : \Universe}
      (u : \List.Fixed[n, B -> C]) (v : \List.Fixed[n, A -> B]) (w : \List.Fixed[n, A]),
      ap (ap (ap (replicate n (\fun (g : B -> C) (f : A -> B) (a : A) . g (f a))) u) v) w
      = ap u (ap v w).
Proof.
  intros n A B C u v w.
  match &w with | m E e | m E c a (w' by IH) end by List.Fixed.induction.
  - quod idem est.
  - match &m : Nat0 with | Zero | Positive k end.
    + match &c with end.
    + match &v with | Nil e | Cons c' f v' end.
      * match &e with end.
      * match &u with | Nil e | Cons c'' g u' end.
        -- match &e with end.
        --
          let proof continued
            := replication.continuation &c
                (\fun (g' : &B -> &C) (f' : &E -> &B) (x : &E) . g' (f' x)).
          leibniz &continued in |- *.
          leibniz
            -> (application.case.recurrence &c (\fun (g' : &B -> &C) (f' : &E -> &B) (x : &E) . g' (f' x)) (replicate (Nat0.decrement.saturating (Nat0.Positive &k)) (\fun (g' : &B -> &C) (f' : &E -> &B) (x : &E) . g' (f' x))) &c'' &g &u'),
            -> (application.case.recurrence &c'' ((\fun (g' : &B -> &C) (f' : &E -> &B) (x : &E) . g' (f' x)) &g) (ap (replicate (Nat0.decrement.saturating (Nat0.Positive &k)) (\fun (g' : &B -> &C) (f' : &E -> &B) (x : &E) . g' (f' x))) &u') &c' &f &v'),
            -> (application.case.recurrence &c' ((\fun (g' : &B -> &C) (f' : &E -> &B) (x : &E) . g' (f' x)) &g &f) (ap (ap (replicate (Nat0.decrement.saturating (Nat0.Positive &k)) (\fun (g' : &B -> &C) (f' : &E -> &B) (x : &E) . g' (f' x))) &u') &v') &c &a &w'),
            -> (application.case.recurrence &c' &f &v' &c &a &w'),
            -> (application.case.recurrence &c'' &g &u' &c (&f &a) (ap &v' &w'))
            in |- *.
          ipso (congru (Cons &c (&g (&f &a))), (&IH &u' &v')).
Qed.

(* List.Fixed.Law.application.homomorphism *)
Theorem homomorphism
  : \forall {n : \Nat0} {A : \Universe} {B : \Universe} (f : A -> B) (a : A),
      ap (replicate n f) (replicate n a) = replicate n (f a).
Proof.
  intros n A B f a.
  match &n : Nat0 with | Zero | Positive k end.
  - quod idem est.
  - simpl.
    match &k with | One | Successor (k' by IH) end by Nat.induction.
    + quod idem est.
    + leibniz
        -> (replication.nat.case.recurrence &k' &f),
        -> (replication.nat.case.recurrence &k' &a),
        -> (replication.nat.case.recurrence &k' (&f &a)),
        -> (symm &IH)
        in |- *.
      ipso (application.case.recurrence _ _ _ _ _ _).
Qed.

(* List.Fixed.Law.application.interchange *)
Theorem interchange
  : \forall {n : \Nat0} {A : \Universe} {B : \Universe} (u : \List.Fixed[n, A -> B]) (a : A),
      ap u (replicate n a) = ap (replicate n (\fun (f : A -> B) . f a)) u.
Proof.
  intros n A B u a.
  lemma mapped
    : \forall (m : \Nat0) (D : \Universe) (y : \List.Fixed[m, D]) (h : D -> &A -> &B),
        ap (map h y) (replicate m &a) = map (\fun (d : D) . h d &a) y.
  {
    intros m D y.
    match &y with | k F e | k F c b (y' by IH) end by List.Fixed.induction.
    - intro h.
      leibniz (replication.ending &e &a) in |- *.
      quod idem est.
    - intro h.
      leibniz (replication.continuation &c &a) in |- *.
      leibniz
        -> (mapping.case.recurrence &h &c &b &y'),
        -> (application.case.recurrence &c (&h &b) (map &h &y') &c &a
              (replicate (Nat0.decrement.saturating &k) &a)),
        -> (mapping.case.recurrence (\fun (d : F) . &h d &a) &c &b &y')
        in |- *.
      ipso (congru (Cons &c (&h &b &a)), (&IH &h)).
  }
  leibniz (symm (application.mapping (\fun (f : &A -> &B) . f &a) &u)) in |- *.
  let proof h := mapped &n (&A -> &B) &u (\fun (f : &A -> &B) . f).
  leibniz (mapping.identity &u) in &h.
  ipso &h.
Qed.

End application. (* List.Fixed.Law.application *)

Module equality. (* List.Fixed.Law.equality *)

(* List.Fixed.Law.equality.reflection *)
Theorem reflection
  : \forall {n : \Nat0} {A : \Universe} {C : Comparable A} (x : \List.Fixed[n, A])
    (y : \List.Fixed[n, A]),
      equal_to (==) x y = true \Biconditional x = y.
Proof.
  intros n A C x y.
  unfold equal_to in |- *.
  let proof h := List.Law.equality.reflection (&x \into \List[&A]) (&y \into \List[&A]).
  divide et impera.
  - intro t.
    ipso (conversion.list.injectivity &x &y (modus aequans &h, &t)).
  - intro e.
    leibniz &e in &h |- *.
    ipso (modus aequans &h, (Identity.reflexivity (&y \into \List[&A]))).
Qed.

End equality. (* List.Fixed.Law.equality *)

Module order. (* List.Fixed.Law.order *)

Module strict. (* List.Fixed.Law.order.strict *)

(* List.Fixed.Law.order.strict.reflection *)
Theorem reflection
  : \forall {n : \Nat0} {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Fixed[n, A]) (y : \List.Fixed[n, A]),
      precedes x y = true \Biconditional Precedes R x y.
Proof.
  intros n A E R O x y.
  ipso (List.Law.order.strict.reflection (&x \into \List[&A]) (&y \into \List[&A])).
Qed.

(* List.Fixed.Law.order.strict.irreflexivity *)
Theorem irreflexivity
  : \forall {n : \Nat0} {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Fixed[n, A]),
      \neg (Precedes R x x).
Proof.
  intros n A E R O x.
  ipso (List.Law.order.strict.irreflexivity (&x \into \List[&A])).
Qed.

(* List.Fixed.Law.order.strict.transitivity *)
Theorem transitivity
  : \forall {n : \Nat0} {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Fixed[n, A]) (y : \List.Fixed[n, A]) (z : \List.Fixed[n, A]),
      Precedes R x y -> Precedes R y z -> Precedes R x z.
Proof.
  intros n A E R O x y z.
  ipso
    (List.Law.order.strict.transitivity (&x \into \List[&A]) (&y \into \List[&A])
      (&z \into \List[&A])).
Qed.

(* List.Fixed.Law.order.strict.trichotomy *)
Theorem trichotomy
  : \forall {n : \Nat0} {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Fixed[n, A]) (y : \List.Fixed[n, A]),
      Precedes R x y \Disjunction x = y \Disjunction Precedes R y x.
Proof.
  intros n A E R O x y.
  let proof cases := List.Law.order.strict.trichotomy (&x \into \List[&A]) (&y \into \List[&A]).
  match &cases : Disjunction with | introduction_left xy | introduction_right rest end.
  - disj &xy, _.
  - match &rest : Disjunction with | introduction_left e | introduction_right yx end.
    + disj _, ((conversion.list.injectivity &x &y &e) \disj _).
    + disj _, (_ \disj &yx).
Qed.

End strict. (* List.Fixed.Law.order.strict *)

End order. (* List.Fixed.Law.order *)

Module iteration. (* List.Fixed.Law.iteration *)

(* List.Fixed.Law.iteration.specification *)
Theorem specification
  : \forall {n : \Nat0} {A : \Universe} (x : \List.Fixed[n, A]),
      List.collect (Iterable.seed x) = x \into \List[A].
Proof.
  intros n A x.
  ipso (List.Law.collection.identity (&x \into \List[&A])).
Qed.

End iteration. (* List.Fixed.Law.iteration *)

End Law. (* List.Fixed.Law *)

(* A list of a fixed length tells its values apart when its elements do. *)
#[export]
Instance List_Fixed_comparable
  : \forall {n : \Nat0} {A : \Universe} {C : Comparable A}, Comparable \List.Fixed[n, A] :=
  \fun (n : \Nat0) (A : \Universe) (C : Comparable A) .
    ({| Setoid.Decidable.equal_to := equal_to (==)
      ; Setoid.Decidable.reflection := List.Fixed.Law.equality.reflection |}).

#[export]
Instance List_Fixed_hash
  : \forall {n : \Nat0} {A : \Universe} {X : Hash A}, Hash \List.Fixed[n, A] :=
  \fun (n : \Nat0) (A : \Universe) (X : Hash A) .
    ({| Hash.absorb
      := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb Hash.absorb |}).

(* A list of a fixed length is ordered lexicographically when its elements are ordered. *)
#[export]
Instance List_Fixed_ordered
  : \forall {n : \Nat0} {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      Ordered (Precedes (n := n) R) :=
  \fun (n : \Nat0) (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Ordered.precedes      := precedes
      ; Ordered.reflection    := List.Fixed.Law.order.strict.reflection
      ; Ordered.irreflexivity := List.Fixed.Law.order.strict.irreflexivity
      ; Ordered.transitivity  := List.Fixed.Law.order.strict.transitivity
      ; Ordered.trichotomy    := List.Fixed.Law.order.strict.trichotomy |}).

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
Existing Instance List.Fixed.List_Fixed_into_list.

#[export]
Existing Instance List.Fixed.List_into_option_list_fixed.

#[export]
Existing Instance List.Fixed.List_Fixed_iterable.

#[export]
Existing Instance List.Fixed.List_Fixed_ordered.

#[export]
Existing Instance List.Fixed.List_Fixed_emptiable.


#[export]
Instance List_Fixed_functor
  : \forall {n : \Nat0}, Functor (List.Fixed n) :=
  \fun (n : \Nat0) .
    ({| Functor.map            := \fun (A : \Universe) (B : \Universe) . @List.Fixed.map n A B
      ; Functor.identity       := @List.Fixed.Law.mapping.identity n
      ; Functor.composition    := @List.Fixed.Law.mapping.composition n
      ; Functor.extensionality := @List.Fixed.Law.mapping.extensionality n |}).

(* [\pure a] holds [a] at every place, and [fs \ap x] applies each function to the element at
 * its place.
 *)
#[export]
Instance List_Fixed_applicative
  : \forall {n : \Nat0}, Applicative (List.Fixed n) :=
  \fun (n : \Nat0) .
    ({| Applicative.functor      := List_Fixed_functor
      ; Applicative.pure         := \fun (A : \Universe) (a : A) . List.Fixed.replicate n a
      ; Applicative.ap           := \fun (A : \Universe) (B : \Universe) . @List.Fixed.ap n A B
      ; Applicative.identity     := @List.Fixed.Law.application.identity n
      ; Applicative.composition  := @List.Fixed.Law.application.composition n
      ; Applicative.homomorphism := @List.Fixed.Law.application.homomorphism n
      ; Applicative.interchange  := @List.Fixed.Law.application.interchange n
      ; Applicative.mapping      := @List.Fixed.Law.application.mapping n |}).

(* The count is the length the type fixes, in binary. *)
#[export]
Instance List_Fixed_sized
  : \forall {n : \Nat0} {A : \Universe}, Sized (List.Fixed n A) :=
  \fun (n : \Nat0) (A : \Universe) .
    ({| Sized.cardinality := \fun (_ : List.Fixed n A) . n \into \Nat0.Fast |}).

#[export]
Instance List_Fixed_container
  : \forall {n : \Nat0} {A : \Universe}, Container (List.Fixed n A) A :=
  \fun (n : \Nat0) (A : \Universe) .
    ({| Container.Contains := @List.Fixed.Contains n A |}).
