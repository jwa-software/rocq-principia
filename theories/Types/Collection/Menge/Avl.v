(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Projection.
From Principia Require Import Core.All.
From Principia Require Import Relation.Lattice.
From Principia Require Import Relation.Reflexive.
From Principia Require Import Relation.Symmetric.
From Principia Require Import Relation.Transitive.
From Principia Require Import Tactic.EX_FALSO_QUODLIBET.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Unit.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Collection.Map.Avl.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Container.
From Principia Require Import Types.Typeclass.Emptiable.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.
From Principia Require Import Types.Typeclass.Inclusion.
From Principia Require Import Types.Typeclass.Into.
From Principia Require Import Types.Typeclass.Iterable.
From Principia Require Import Types.Typeclass.Not.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Setoid.
From Principia Require Import Types.Typeclass.Sized.

#[local]
Unset Elimination Schemes.

Module Menge. (* Menge *)

(* Sets of ordered elements, where two sets with the same elements may still differ as values. *)
Module Avl. (* Menge.Avl *)

(* Menge.Avl.T *)
Inductive T (A : \Universe) {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} : \Universe :=
  | introduction : Map.Avl A \Unit -> T A.

#[global]
Arguments introduction {A} {E} {R} {O} m.

#[export]
Abbreviation Avl := T.

(* A goal shows [Menge.Avl A], which it would otherwise print as [Menge.Avl.T A]. *)
#[global]
Notation "'Menge.Avl' A" := (T A) (only printing, at level 10, A at level 9).

#[global]
Bind Scope principia_menge_avl_scope with Menge.Avl.T.

#[local]
Open Scope principia_list_scope.

(* The set with no element. *)
(* Menge.Avl.empty *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *   Ordered R -> Menge.Avl A]
 *)
Definition empty := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} .
  @Menge.Avl.introduction A E R O \empty.

(* The empty set. *)
#[global]
Notation "{}" := (@Emptiable.empty (T _) _)
  : principia_menge_avl_scope.

#[export]
Instance Menge_Avl_emptiable
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop}
      {O : Ordered R}, Emptiable (Avl A) :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Emptiable.empty := @Menge.Avl.empty A E R O |}).

(* [s] with [a] added. *)
(* Menge.Avl.insert *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *   Ordered R -> A -> Menge.Avl A -> Menge.Avl A]
 *)
Definition insert
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (a : A)
      (s : Avl A) .
  match s with
  | Menge.Avl.introduction m =>
      Menge.Avl.introduction (Map.Avl.insert (a \product Unit.introduction) m)
  end.

(* [s] without [a]. *)
(* Menge.Avl.remove *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *   Ordered R -> A -> Menge.Avl A -> Menge.Avl A]
 *)
Definition remove
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (a : A)
      (s : Avl A) .
  match s with
  | Menge.Avl.introduction m => Menge.Avl.introduction (Map.Avl.remove a m)
  end.

(* The elements of [s] that pass [p]. *)
(* Menge.Avl.filter *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *   Ordered R -> (A -> \Bool) -> Menge.Avl A -> Menge.Avl A]
 *)
Definition filter
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (p : A -> \Bool) (s : Avl A) .
  match s with
  | Menge.Avl.introduction m =>
      Menge.Avl.introduction (Map.Avl.filter (\fun (a : A) (_ : \Unit) . p a) m)
  end.

(* The elements in increasing order. *)
#[export]
Instance Menge_Avl_into_list
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      Avl A \Into \List[A] :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Into.into :=
        \fun (s : Avl A) .
          match s with
          | Menge.Avl.introduction m => Map.Avl.keys.list m
          end |}).

(* The set of the elements of [l], which may hold them in any order and with repeats. *)
#[export]
Instance List_into_menge_avl
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      \List[A] \Into Avl A :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Into.into :=
        \fun (l : \List[A]) .
          List.fold.left (\swap insert) \empty l |}).

(* The set of the elements written, in any order and with repeats: [{ 3, 1, 3 }] holds [1] and
 * [3].
 *)
#[global]
Notation "{ x , .. , y }" :=
  ((List.Cons x .. (List.Cons y List.Nil) ..) \into Avl _)
  : principia_menge_avl_scope.

(* The number of elements. *)
(* Menge.Avl.size *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *   Ordered R -> Menge.Avl A -> \Nat0.Fast]
 *)
Definition size
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (s : Avl A) .
  match s with
  | Menge.Avl.introduction m => \cardinality m
  end.

#[export]
Instance Menge_Avl_sized
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop}
      {O : Ordered R}, Sized (Avl A) :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Sized.cardinality := @size A E R O |}).

(* [f] folded over the elements of [s] in increasing order from [z], the accumulator first. *)
(* Menge.Avl.fold *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *   Ordered R -> \forall {B : \Universe}, (B -> A -> B) -> B -> Menge.Avl A -> B]
 *)
Definition fold
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} {B : \Universe}
      (f : B -> A -> B) (z : B) (s : Avl A) .
  match s with
  | Menge.Avl.introduction m => Map.Avl.fold (\fun (b : B) (a : A) (_ : \Unit) . f b a) z m
  end.

Module test. (* Menge.Avl.test *)

(* Whether [a] is an element of [s]. *)
(* Menge.Avl.test.member *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *   Ordered R -> A -> Menge.Avl A -> \Bool]
 *)
Definition member
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (a : A)
      (s : Avl A) .
  match s with
  | Menge.Avl.introduction m => Map.Avl.test.member a m
  end.

(* Whether every element of [s] is in [t]. *)
(* Menge.Avl.test.included *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *   Ordered R -> Menge.Avl A -> Menge.Avl A -> \Bool]
 *)
Definition included
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (s : Avl A)
      (t : Avl A) .
  match s, t with
  | Menge.Avl.introduction m1, Menge.Avl.introduction m2 => Map.Avl.test.included m1 m2
  end.

End test. (* Menge.Avl.test *)

(* [a] is an element of [s], which [test.member] decides. *)
(* Menge.Avl.Contains *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *   Ordered R -> A -> Menge.Avl A -> \Prop]
 *)
Definition Contains
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (a : A)
      (s : Avl A) .
  test.member a s = true.

#[export]
Instance Menge_Avl_container
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop}
      {O : Ordered R}, Container (Avl A) A :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Container.Contains := @Contains A E R O |}).

(* Every element of [s] is in [t]. *)
#[export]
Instance Menge_Avl_inclusion
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      Inclusion (Avl A) :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Inclusion.IncludedIn :=
          \fun (s : Avl A) (t : Avl A) .
            \forall (a : A), a \in s -> a \in t |}).

(* The elements of [s] or of [t]. *)
(* Menge.Avl.union *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *   Ordered R -> Menge.Avl A -> Menge.Avl A -> Menge.Avl A]
 *)
Definition union
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (s : Avl A)
      (t : Avl A) .
  match s, t with
  | Menge.Avl.introduction m1, Menge.Avl.introduction m2 =>
      Menge.Avl.introduction (Map.Avl.union (\left) m1 m2)
  end.

#[global]
Notation "s ++ t" := (Menge.Avl.union s t)
  : principia_menge_avl_scope.

(* The same union under a word, read but never printed. *)
#[global]
Notation "s \union t" := (Menge.Avl.union s t)
  (at level 60, right associativity, only parsing)
  : principia_menge_avl_scope.
#[global]
Notation "( ++ )" := Menge.Avl.union (only parsing)
  : principia_menge_avl_scope.
#[global]
Notation "( \union )" := Menge.Avl.union (only parsing)
  : principia_menge_avl_scope.

(* The elements of both [s] and [t]. *)
(* Menge.Avl.intersection *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *   Ordered R -> Menge.Avl A -> Menge.Avl A -> Menge.Avl A]
 *)
Definition intersection
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (s : Avl A)
      (t : Avl A) .
  match s, t with
  | Menge.Avl.introduction m1, Menge.Avl.introduction m2 =>
      Menge.Avl.introduction (Map.Avl.intersection (\left) m1 m2)
  end.

#[global]
Notation "s ** t" := (Menge.Avl.intersection s t)
  (at level 40, left associativity)
  : principia_menge_avl_scope.

(* The same intersection under a word, read but never printed. *)
#[global]
Notation "s \intersection t" := (Menge.Avl.intersection s t)
  (at level 40, left associativity, only parsing)
  : principia_menge_avl_scope.
#[global]
Notation "( ** )" := Menge.Avl.intersection (only parsing)
  : principia_menge_avl_scope.
#[global]
Notation "( \intersection )" := Menge.Avl.intersection (only parsing)
  : principia_menge_avl_scope.

(* The elements of [s] that are not in [t]. *)
(* Menge.Avl.difference *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *   Ordered R -> Menge.Avl A -> Menge.Avl A -> Menge.Avl A]
 *)
Definition difference
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (s : Avl A)
      (t : Avl A) .
  filter (\fun (a : A) . \not (test.member a t)) s.

#[global]
Notation "s -- t" := (Menge.Avl.difference s t)
  (at level 50, left associativity)
  : principia_menge_avl_scope.

(* The same difference under a word, read but never printed. *)
#[global]
Notation "s \difference t" := (Menge.Avl.difference s t)
  (at level 50, left associativity, only parsing)
  : principia_menge_avl_scope.
#[global]
Notation "( -- )" := Menge.Avl.difference (only parsing)
  : principia_menge_avl_scope.
#[global]
Notation "( \difference )" := Menge.Avl.difference (only parsing)
  : principia_menge_avl_scope.

(* The smallest element; [None] on the empty set. *)
(* Menge.Avl.minimum *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *   Ordered R -> Menge.Avl A -> Option A]
 *)
Definition minimum
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (s : Avl A) .
  match s with
  | Menge.Avl.introduction m => \pi_1 \map (Map.Avl.minimum m)
  end.

(* The greatest element; [None] on the empty set. *)
(* Menge.Avl.maximum *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *   Ordered R -> Menge.Avl A -> Option A]
 *)
Definition maximum
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (s : Avl A) .
  match s with
  | Menge.Avl.introduction m => \pi_1 \map (Map.Avl.maximum m)
  end.

(* The greatest element at or below [a]; [None] where every element is above [a]. *)
(* Menge.Avl.floor *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *   Ordered R -> A -> Menge.Avl A -> Option A]
 *)
Definition floor
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (a : A)
      (s : Avl A) .
  match s with
  | Menge.Avl.introduction m => \pi_1 \map (Map.Avl.floor a m)
  end.

(* The least element at or above [a]; [None] where every element is below [a]. *)
(* Menge.Avl.ceiling *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *   Ordered R -> A -> Menge.Avl A -> Option A]
 *)
Definition ceiling
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (a : A)
      (s : Avl A) .
  match s with
  | Menge.Avl.introduction m => \pi_1 \map (Map.Avl.ceiling a m)
  end.

(* [s] and [t] hold the same elements. *)
(* Menge.Avl.EquivalentTo *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *   Ordered R -> Menge.Avl A -> Menge.Avl A -> \Prop]
 *)
Definition EquivalentTo
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (s : Avl A)
      (t : Avl A) .
  \forall (a : A), a \in s \Biconditional a \in t.

(* Whether [s] and [t] hold the same elements. *)
(* Menge.Avl.equal_to *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *   Ordered R -> Menge.Avl A -> Menge.Avl A -> \Bool]
 *)
Definition equal_to
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (s : Avl A)
      (t : Avl A) .
  match s, t with
  | Menge.Avl.introduction m1, Menge.Avl.introduction m2 => Map.Avl.equal_to m1 m2
  end.

Module hash. (* Menge.Avl.hash *)

(* A set is read as its elements in increasing order, so two sets with the same elements give
 * the same bits.
 *)
(* Menge.Avl.hash.absorb *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *   Ordered R -> \forall {S : \Universe} {Code : \Universe},
 *   Hasher S Code -> Hash A -> Menge.Avl A -> S -> S]
 *)
Definition absorb
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      {S : \Universe} {Code : \Universe} {H : Hasher S Code} {X : Hash A} (s : Avl A) .
  Hash.absorb (H := H) (s \into \List[A]).

End hash. (* Menge.Avl.hash *)

(* Walking a set visits its elements in increasing order. *)
#[export]
Instance Menge_Avl_iterable
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop}
      {O : Ordered R}, Iterable (Avl A) A :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Iterable.State := \List[A]
      ; Iterable.seed := \fun (s : Avl A) . s \into \List[A]
      ; Iterable.iterator :=
          {| Iterator.next := \fun (l : \List[A]) . List.pop l ; Iterator.wf := List.wf |} |}).

Module Law. (* Menge.Avl.Law *)

(* [a] is a key of [m] exactly when [m] holds the one value of [\Unit] at [a]. *)
(* Menge.Avl.Law.membership_retrieval *)
#[local]
Lemma membership_retrieval
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (m : Map.Avl A \Unit),
      a \in m \Biconditional Map.Avl.find a m = Some Unit.introduction.
Proof.
  intros A E R O a m.
  let proof r := Map.Avl.Law.membership.specification &a &m.
  divide et impera.
  - intro c.
    modus aequans &r, &c |- x.
    match &x : Exists with | introduction u f end.
    match &u : Unit with | introduction end.
    ipso &f.
  - intro f.
    lemma x : \forsome (u : \Unit), Map.Avl.find &a &m = Some u.
    {
      exists Unit.introduction.
      ipso &f.
    }
    ipso (modus aequans &r, &x).
Qed.

Module empty. (* Menge.Avl.Law.empty *)

(* Menge.Avl.Law.empty.membership *)
Theorem membership
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (a : A),
      a \notin (\empty : T _).
Proof.
  intros A E R O a.
  intro c.
  let proof f := modus aequans (membership_retrieval &a \empty), &c.
  leibniz (Map.Avl.Law.empty.search \Unit &a) in &f.
  ex &f quodlibet.
Qed.

End empty. (* Menge.Avl.Law.empty *)

Module membership. (* Menge.Avl.Law.membership *)

(* Menge.Avl.Law.membership.reflection *)
Theorem reflection
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (s : Avl A),
      test.member a s = true \Biconditional a \in s.
Proof.
  intros A E R O a s.
  divide et impera; ut supra.
Qed.

End membership. (* Menge.Avl.Law.membership *)

Module insertion. (* Menge.Avl.Law.insertion *)

(* Menge.Avl.Law.insertion.membership *)
Theorem membership
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (b : A) (s : Avl A),
      b \in insert a s \Biconditional b = a \Disjunction b \in s.
Proof.
  intros A E R O a b s.
  match &s : Avl with | introduction m end.
  ipso (Map.Avl.Law.insertion.membership &b &a Unit.introduction &m).
Qed.

(* Menge.Avl.Law.insertion.congruence *)
Theorem congruence
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (s : Avl A) (s' : Avl A),
      EquivalentTo s s' -> EquivalentTo (insert a s) (insert a s').
Proof.
  intros A E R O a s s' h.
  unfold EquivalentTo in &h |- *.
  intro b.
  let proof l := insertion.membership &a &b &s.
  let proof r := insertion.membership &a &b &s'.
  divide et impera.
  - intro c.
    modus aequans &l, &c |- d.
    match &d with | e | cs end.
    + ipso (modus aequans &r, (&e \disj _)).
    + ipso (modus aequans &r, (_ \disj (modus aequans (&h &b), &cs))).
  - intro c.
    modus aequans &r, &c |- d.
    match &d with | e | cs end.
    + ipso (modus aequans &l, (&e \disj _)).
    + ipso (modus aequans &l, (_ \disj (modus aequans (&h &b), &cs))).
Qed.

Module iteration. (* Menge.Avl.Law.insertion.iteration *)

(* Inserting the elements of [k] into [s0] one by one gives a set that holds [a] exactly
 * when [s0] does or [a] is in [k].
 *)
(* Menge.Avl.Law.insertion.iteration.membership *)
Theorem membership
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (s0 : Avl A) (k : \List[A]),
      a \in List.fold.left (\swap insert) s0 k
      \Biconditional a \in s0 \Disjunction a \in k.
Proof.
  intros A E R O a s0 k.
  let ins : Avl &A -> &A -> Avl &A := (\swap insert).
  let &ins in |- *.
  extro &s0.
  match &k with | | b k' by IH end by List.induction.
  - intro s0.
    simpl.
    divide et impera.
    + intro c.
      disj &c, _.
    + intro d.
      match &d with | c | f end.
      * ipso &c.
      * ex &f quodlibet.
  - intro s0.
    lemma step
      : List.fold.left &ins &s0 (&b :: &k') = List.fold.left &ins (&ins &s0 &b) &k'.
    {
      quod idem est.
    }
    leibniz &step in |- *.
    let proof i := &IH (&ins &s0 &b).
    let proof m := insertion.membership &b &a &s0.
    divide et impera.
    + intro c.
      modus aequans &i, &c |- d.
      match &d with | c1 | c2 end.
      * modus aequans &m, &c1 |- e.
        match &e with | e1 | e2 end.
        -- ipso (_ \disj (&e1 \disj _)).
        -- disj &e2, _.
      * ipso (_ \disj (_ \disj &c2)).
    + intro d.
      match &d with | c0 | d' end.
      * modus aequans &m, (_ \disj &c0) |- c1.
        ipso (modus aequans &i, (&c1 \disj _)).
      * leibniz (List.Law.membership.case.recurrence &a &b &k') in &d'.
        match &d' with | e | ck end.
        --
          modus aequans &m, (&e \disj _) |- c1.
          ipso (modus aequans &i, (&c1 \disj _)).
        -- ipso (modus aequans &i, (_ \disj &ck)).
Qed.

End iteration. (* Menge.Avl.Law.insertion.iteration *)

End insertion. (* Menge.Avl.Law.insertion *)

Module filtering. (* Menge.Avl.Law.filtering *)

(* Menge.Avl.Law.filtering.membership *)
Theorem membership
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (p : A -> \Bool) (b : A) (s : Avl A),
      b \in filter p s \Biconditional b \in s \Conjunction p b = true.
Proof.
  intros A E R O p b s.
  match &s : Avl with | introduction m end.
  let q := \fun (a : &A) (_ : \Unit) . &p a.
  let proof kept := Map.Avl.Law.filtering.retrieval &q &b Unit.introduction &m.
  let proof after := membership_retrieval &b (Map.Avl.filter &q &m).
  let proof before := membership_retrieval &b &m.
  divide et impera.
  - intro c.
    modus aequans &after, &c |- f.
    modus aequans &kept, &f |- both.
    match &both with | g t end.
    ipso ((modus aequans &before, &g) \conj &t).
  - intro h.
    match &h with | c t end.
    modus aequans &before, &c |- g.
    modus aequans &kept, (&g \conj &t) |- f.
    ipso (modus aequans &after, &f).
Qed.

(* Menge.Avl.Law.filtering.congruence *)
Theorem congruence
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (p : A -> \Bool) (s : Avl A) (s' : Avl A),
      EquivalentTo s s' -> EquivalentTo (filter p s) (filter p s').
Proof.
  intros A E R O p s s' h.
  unfold EquivalentTo in &h |- *.
  intro b.
  let proof l := filtering.membership &p &b &s.
  let proof r := filtering.membership &p &b &s'.
  divide et impera.
  - intro c.
    modus aequans &l, &c |- d.
    match &d with | cs t end.
    ipso (modus aequans &r, ((modus aequans (&h &b), &cs) \conj &t)).
  - intro c.
    modus aequans &r, &c |- d.
    match &d with | cs t end.
    ipso (modus aequans &l, ((modus aequans (&h &b), &cs) \conj &t)).
Qed.

End filtering. (* Menge.Avl.Law.filtering *)

Module removal. (* Menge.Avl.Law.removal *)

(* Menge.Avl.Law.removal.membership *)
Theorem membership
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (b : A) (s : Avl A),
      b \in remove a s \Biconditional b \in s \Conjunction (\neg (b = a)).
Proof.
  intros A E R O a b s.
  match &s : Avl with | introduction m end.
  ipso (Map.Avl.Law.removal.membership &b &a &m).
Qed.

(* Menge.Avl.Law.removal.congruence *)
Theorem congruence
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (s : Avl A) (s' : Avl A),
      EquivalentTo s s' -> EquivalentTo (remove a s) (remove a s').
Proof.
  intros A E R O a s s' h.
  unfold EquivalentTo in &h |- *.
  intro b.
  let proof l := removal.membership &a &b &s.
  let proof r := removal.membership &a &b &s'.
  divide et impera.
  - intro c.
    modus aequans &l, &c |- d.
    match &d with | cs n end.
    ipso (modus aequans &r, ((modus aequans (&h &b), &cs) \conj &n)).
  - intro c.
    modus aequans &r, &c |- d.
    match &d with | cs n end.
    ipso (modus aequans &l, ((modus aequans (&h &b), &cs) \conj &n)).
Qed.

End removal. (* Menge.Avl.Law.removal *)

Module union. (* Menge.Avl.Law.union *)

(* Menge.Avl.Law.union.membership *)
Theorem membership
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (b : A) (s : Avl A) (t : Avl A),
      b \in union s t \Biconditional b \in s \Disjunction b \in t.
Proof.
  intros A E R O b s t.
  match &s : Avl with | introduction m1 end.
  match &t : Avl with | introduction m2 end.
  ipso (Map.Avl.Law.union.membership (\left) &b &m1 &m2).
Qed.

(* Menge.Avl.Law.union.supremum *)
Theorem supremum
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (s : Avl A) (t : Avl A) (u : Avl A),
      union s t \included_in u \Biconditional (s \included_in u \Conjunction t \included_in u).
Proof.
  intros A E R O s t u.
  divide et impera.
  - intro h.
    divide et impera.
    + intros a c.
      ipso (&h &a (modus aequans (union.membership &a &s &t), (&c \disj _))).
    + intros a c.
      ipso (&h &a (modus aequans (union.membership &a &s &t), (_ \disj &c))).
  - intro h.
    match &h with | su tu end.
    intros a c.
    modus aequans (union.membership &a &s &t), &c |- d.
    match &d with | cs | ct end.
    + ipso (&su &a &cs).
    + ipso (&tu &a &ct).
Qed.

(* Menge.Avl.Law.union.congruence *)
Theorem congruence
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (s : Avl A) (s' : Avl A) (t : Avl A) (t' : Avl A),
      EquivalentTo s s' -> EquivalentTo t t' -> EquivalentTo (union s t) (union s' t').
Proof.
  intros A E R O s s' t t' es et.
  unfold EquivalentTo in &es, &et |- *.
  intro b.
  let proof l := union.membership &b &s &t.
  let proof r := union.membership &b &s' &t'.
  divide et impera.
  - intro c.
    modus aequans &l, &c |- d.
    match &d with | cs | ct end.
    + ipso (modus aequans &r, ((modus aequans (&es &b), &cs) \disj _)).
    + ipso (modus aequans &r, (_ \disj (modus aequans (&et &b), &ct))).
  - intro c.
    modus aequans &r, &c |- d.
    match &d with | cs | ct end.
    + ipso (modus aequans &l, ((modus aequans (&es &b), &cs) \disj _)).
    + ipso (modus aequans &l, (_ \disj (modus aequans (&et &b), &ct))).
Qed.

End union. (* Menge.Avl.Law.union *)

Module intersection. (* Menge.Avl.Law.intersection *)

(* Menge.Avl.Law.intersection.membership *)
Theorem membership
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (b : A) (s : Avl A) (t : Avl A),
      b \in intersection s t \Biconditional b \in s \Conjunction b \in t.
Proof.
  intros A E R O b s t.
  match &s : Avl with | introduction m1 end.
  match &t : Avl with | introduction m2 end.
  ipso (Map.Avl.Law.intersection.membership (\left) &b &m1 &m2).
Qed.

(* Menge.Avl.Law.intersection.infimum *)
Theorem infimum
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (s : Avl A) (t : Avl A) (u : Avl A),
      u \included_in intersection s t
      \Biconditional (u \included_in s \Conjunction u \included_in t).
Proof.
  intros A E R O s t u.
  divide et impera.
  - intro h.
    divide et impera.
    + intros a c.
      modus aequans (intersection.membership &a &s &t), (&h &a &c) |- both.
      match &both with | cs _ end.
      ipso &cs.
    + intros a c.
      modus aequans (intersection.membership &a &s &t), (&h &a &c) |- both.
      match &both with | _ ct end.
      ipso &ct.
  - intro h.
    match &h with | us ut end.
    intros a c.
    ipso (modus aequans (intersection.membership &a &s &t), ((&us &a &c) \conj (&ut &a &c))).
Qed.

(* Menge.Avl.Law.intersection.congruence *)
Theorem congruence
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (s : Avl A) (s' : Avl A) (t : Avl A) (t' : Avl A),
      EquivalentTo s s' -> EquivalentTo t t'
      -> EquivalentTo (intersection s t) (intersection s' t').
Proof.
  intros A E R O s s' t t' es et.
  unfold EquivalentTo in &es, &et |- *.
  intro b.
  let proof l := intersection.membership &b &s &t.
  let proof r := intersection.membership &b &s' &t'.
  divide et impera.
  - intro c.
    modus aequans &l, &c |- d.
    match &d with | cs ct end.
    ipso (modus aequans &r, ((modus aequans (&es &b), &cs) \conj (modus aequans (&et &b), &ct))).
  - intro c.
    modus aequans &r, &c |- d.
    match &d with | cs ct end.
    ipso (modus aequans &l, ((modus aequans (&es &b), &cs) \conj (modus aequans (&et &b), &ct))).
Qed.

Module left. (* Menge.Avl.Law.intersection.left *)

Module distributivity. (* Menge.Avl.Law.intersection.left.distributivity *)

Module over. (* Menge.Avl.Law.intersection.left.distributivity.over *)

(* Each side holds an element exactly when [s] holds it and [t] or [u] does. *)
(* Menge.Avl.Law.intersection.left.distributivity.over.union *)
Theorem union
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (s : Avl A) (t : Avl A) (u : Avl A),
      intersection s (union t u) \included_in union (intersection s t) (intersection s u)
      \Conjunction union (intersection s t) (intersection s u)
                    \included_in intersection s (union t u).
Proof.
  intros A E R O s t u.
  divide et impera.
  - intros a h.
    modus aequans (intersection.membership &a &s (union &t &u)), &h |- both.
    match &both with | cs ctu end.
    modus aequans (union.membership &a &t &u), &ctu |- either.
    match &either with | ct | cu end.
    + ipso
        (modus aequans (union.membership &a (intersection &s &t) (intersection &s &u)),
          ((modus aequans (intersection.membership &a &s &t), (&cs \conj &ct)) \disj _)).
    + ipso
        (modus aequans (union.membership &a (intersection &s &t) (intersection &s &u)),
          (_ \disj (modus aequans (intersection.membership &a &s &u), (&cs \conj &cu)))).
  - intros a h.
    modus aequans (union.membership &a (intersection &s &t) (intersection &s &u)), &h |- either.
    match &either with | cst | csu end.
    + modus aequans (intersection.membership &a &s &t), &cst |- both.
      match &both with | cs ct end.
      ipso
        (modus aequans (intersection.membership &a &s (union &t &u)),
          (&cs \conj (modus aequans (union.membership &a &t &u), (&ct \disj _)))).
    + modus aequans (intersection.membership &a &s &u), &csu |- both.
      match &both with | cs cu end.
      ipso
        (modus aequans (intersection.membership &a &s (union &t &u)),
          (&cs \conj (modus aequans (union.membership &a &t &u), (_ \disj &cu)))).
Qed.

End over. (* Menge.Avl.Law.intersection.left.distributivity.over *)

End distributivity. (* Menge.Avl.Law.intersection.left.distributivity *)

End left. (* Menge.Avl.Law.intersection.left *)

End intersection. (* Menge.Avl.Law.intersection *)

Module difference. (* Menge.Avl.Law.difference *)

(* Menge.Avl.Law.difference.membership *)
Theorem membership
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (b : A) (s : Avl A) (t : Avl A),
      b \in difference s t \Biconditional b \in s \Conjunction b \notin t.
Proof.
  intros A E R O b s t.
  let proof f := filtering.membership (\fun (a : &A) . \not (test.member a &t)) &b &s.
  let proof n := Bool.Law.not.truth.specification (test.member &b &t).
  divide et impera.
  - intro h.
    modus aequans &f, &h |- both.
    match &both with | c nb end.
    modus aequans &n, &nb |- fb.
    lemma absent : &b \notin &t.
    {
      intro ct.
      let proof tb
        : test.member &b &t = true
        := &ct.
      leibniz &fb in &tb.
      ex &tb quodlibet.
    }
    conj &c, &absent.
  - intro h.
    match &h with | c absent end.
    lemma fb : test.member &b &t = false.
    {
      match (Bool.Law.dichotomy (test.member &b &t)) with | tb | fb end.
      - let proof falso := &absent &tb.
        ex &falso quodlibet.
      - ipso &fb.
    }
    ipso (modus aequans &f, (&c \conj (modus aequans &n, &fb))).
Qed.

(* Menge.Avl.Law.difference.congruence *)
Theorem congruence
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (s : Avl A) (s' : Avl A) (t : Avl A) (t' : Avl A),
      EquivalentTo s s' -> EquivalentTo t t' -> EquivalentTo (difference s t) (difference s' t').
Proof.
  intros A E R O s s' t t' es et.
  unfold EquivalentTo in &es, &et |- *.
  intro b.
  let proof l := difference.membership &b &s &t.
  let proof r := difference.membership &b &s' &t'.
  divide et impera.
  - intro c.
    modus aequans &l, &c |- d.
    match &d with | cs nt end.
    lemma nt' : &b \notin &t'.
    {
      intro ct.
      let proof falso := &nt (modus aequans (&et &b), &ct).
      ex &falso quodlibet.
    }
    ipso (modus aequans &r, ((modus aequans (&es &b), &cs) \conj &nt')).
  - intro c.
    modus aequans &r, &c |- d.
    match &d with | cs nt end.
    lemma nt' : &b \notin &t.
    {
      intro ct.
      let proof falso := &nt (modus aequans (&et &b), &ct).
      ex &falso quodlibet.
    }
    ipso (modus aequans &l, ((modus aequans (&es &b), &cs) \conj &nt')).
Qed.

End difference. (* Menge.Avl.Law.difference *)

Module conversion. (* Menge.Avl.Law.conversion *)

Module into. (* Menge.Avl.Law.conversion.into *)

Module list. (* Menge.Avl.Law.conversion.into.list *)

(* Menge.Avl.Law.conversion.into.list.computation *)
Theorem computation
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (m : Map.Avl A \Unit),
      (Menge.Avl.introduction m) \into \List[A] = Map.Avl.keys.list m.
Proof.
  intros A E R O m.
  quod idem est.
Qed.

End list. (* Menge.Avl.Law.conversion.into.list *)

End into. (* Menge.Avl.Law.conversion.into *)

(* Menge.Avl.Law.conversion.membership *)
Theorem membership
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (s : Avl A),
      a \in s \Biconditional a \in (s \into \List[A]).
Proof.
  intros A E R O a s.
  match &s : Avl with | introduction m end.
  ipso (Map.Avl.Law.keys.list.membership &a &m).
Qed.

(* Menge.Avl.Law.conversion.sortedness *)
Theorem sortedness
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (s : Avl A),
      List.Sorted (\precedes) (s \into \List[A]).
Proof.
  intros A E R O s.
  match &s : Avl with | introduction m end.
  ipso (Map.Avl.Law.keys.list.order &m).
Qed.

(* Menge.Avl.Law.conversion.size *)
Theorem size
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (s : Avl A),
      \cardinality (s \into \List[A]) = \cardinality s.
Proof.
  intros A E R O s.
  match &s : Avl with | introduction m end.
  ipso (Map.Avl.Law.keys.list.length &m).
Qed.

(* Two sets with the same elements list them alike. *)
(* Menge.Avl.Law.conversion.congruence *)
Theorem congruence
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (s : Avl A) (t : Avl A),
      EquivalentTo s t -> (s \into \List[A]) = (t \into \List[A]).
Proof.
  intros A E R O s t h.
  lemma same
    : \forall (a : &A), a \in (&s \into \List[&A]) \Biconditional a \in (&t \into \List[&A]).
  {
    intro a.
    ipso
      (Biconditional.Law.transitivity
        (Biconditional.Law.symmetry (conversion.membership &a &s))
        (Biconditional.Law.transitivity (&h &a) (conversion.membership &a &t))).
  }
  ipso
    (List.Law.sortedness.uniqueness (\precedes)
      Ordered.Law.order.strict.irreflexivity Ordered.Law.order.strict.transitivity
      (&s \into \List[&A]) (&t \into \List[&A])
      (conversion.sortedness &s) (conversion.sortedness &t) &same).
Qed.

Module list. (* Menge.Avl.Law.conversion.list *)

(* Menge.Avl.Law.conversion.list.membership *)
Theorem membership
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (l : \List[A]),
      a \in (l \into Avl A) \Biconditional a \in l.
Proof.
  intros A E R O a l.
  let proof i := insertion.iteration.membership &a \empty &l.
  divide et impera.
  - intro c.
    modus aequans &i, &c |- d.
    match &d with | ce | cl end.
    + let proof falso := empty.membership &a &ce.
      ex &falso quodlibet.
    + ipso &cl.
  - intro c.
    ipso (modus aequans &i, (_ \disj &c)).
Qed.

End list. (* Menge.Avl.Law.conversion.list *)

End conversion. (* Menge.Avl.Law.conversion *)

Module size. (* Menge.Avl.Law.size *)

(* Menge.Avl.Law.size.congruence *)
Theorem congruence
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (s : Avl A) (t : Avl A),
      EquivalentTo s t -> \cardinality s = \cardinality t.
Proof.
  intros A E R O s t h.
  leibniz
    <- (conversion.size &s),
    <- (conversion.size &t)
    in |- *.
  leibniz (conversion.congruence &s &t &h) in |- *.
  quod idem est.
Qed.

End size. (* Menge.Avl.Law.size *)

Module inclusion. (* Menge.Avl.Law.inclusion *)

(* Menge.Avl.Law.inclusion.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (s : Avl A) (t : Avl A),
      s \included_in t
      \Biconditional (\forall (a : A), a \in s -> a \in t).
Proof.
  intros A E R O s t.
  ipso (Biconditional.Law.reflexivity _).
Qed.

(* Menge.Avl.Law.inclusion.reflection *)
Theorem reflection
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (s : Avl A) (t : Avl A),
      test.included s t = true \Biconditional s \included_in t.
Proof.
  intros A E R O s t.
  match &s : Avl with | introduction m1 end.
  match &t : Avl with | introduction m2 end.
  let proof r := Map.Avl.Law.inclusion.reflection &m1 &m2.
  divide et impera.
  - intro h.
    modus aequans &r, &h |- i.
    intros a c.
    let proof f := modus aequans (membership_retrieval &a &m1), &c.
    ipso (modus aequans (membership_retrieval &a &m2), (&i &a Unit.introduction &f)).
  - intro h.
    lemma i : &m1 \included_in &m2.
    {
      intros a u f.
      match &u : Unit with | introduction end.
      let proof c := modus aequans (membership_retrieval &a &m1), &f.
      ipso (modus aequans (membership_retrieval &a &m2), (&h &a &c)).
    }
    ipso (modus aequans &r, &i).
Qed.

(* Menge.Avl.Law.inclusion.reflexivity *)
Theorem reflexivity
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (s : Avl A),
      s \included_in s.
Proof.
  intros A E R O s.
  intros a c.
  ipso &c.
Qed.

(* Menge.Avl.Law.inclusion.transitivity *)
Theorem transitivity
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (s : Avl A) (t : Avl A) (u : Avl A),
      s \included_in t -> t \included_in u -> s \included_in u.
Proof.
  intros A E R O s t u st tu.
  intros a c.
  ipso (&tu &a (&st &a &c)).
Qed.

(* Menge.Avl.Law.inclusion.bottom *)
Theorem bottom
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (s : Avl A),
      \empty \included_in s.
Proof.
  intros A E R O s.
  intros a c.
  let proof falso := empty.membership &a &c.
  ex &falso quodlibet.
Qed.

End inclusion. (* Menge.Avl.Law.inclusion *)

Module equivalence. (* Menge.Avl.Law.equivalence *)

(* Menge.Avl.Law.equivalence.reflexivity *)
Theorem reflexivity
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (s : Avl A),
      EquivalentTo s s.
Proof.
  intros A E R O s.
  unfold EquivalentTo in |- *.
  intro a.
  ipso (Biconditional.Law.reflexivity (&a \in &s)).
Qed.

(* Menge.Avl.Law.equivalence.symmetry *)
Theorem symmetry
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (s : Avl A) (t : Avl A),
      EquivalentTo s t -> EquivalentTo t s.
Proof.
  intros A E R O s t h.
  unfold EquivalentTo in &h |- *.
  intro a.
  ipso (Biconditional.Law.symmetry (&h &a)).
Qed.

(* Menge.Avl.Law.equivalence.transitivity *)
Theorem transitivity
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (s : Avl A) (t : Avl A) (u : Avl A),
      EquivalentTo s t -> EquivalentTo t u -> EquivalentTo s u.
Proof.
  intros A E R O s t u st tu.
  unfold EquivalentTo in &st, &tu |- *.
  intro a.
  ipso (Biconditional.Law.transitivity (&st &a) (&tu &a)).
Qed.

End equivalence. (* Menge.Avl.Law.equivalence *)

Module equality. (* Menge.Avl.Law.equality *)

(* Menge.Avl.Law.equality.reflection *)
Theorem reflection
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (s : Avl A) (t : Avl A),
      equal_to s t = true \Biconditional EquivalentTo s t.
Proof.
  intros A E R O s t.
  match &s : Avl with | introduction m1 end.
  match &t : Avl with | introduction m2 end.
  let proof r := Map.Avl.Law.equality.reflection &m1 &m2.
  divide et impera.
  - intro h.
    modus aequans &r, &h |- k.
    unfold Map.Avl.EquivalentTo in &k.
    unfold EquivalentTo in |- *.
    intro a.
    let proof e1 := membership_retrieval &a &m1.
    let proof e2 := membership_retrieval &a &m2.
    leibniz (&k &a) in &e1.
    ipso (Biconditional.Law.transitivity &e1 (Biconditional.Law.symmetry &e2)).
  - intro h.
    unfold EquivalentTo in &h.
    lemma k : Map.Avl.EquivalentTo &m1 &m2.
    {
      unfold Map.Avl.EquivalentTo in |- *.
      intro a.
      let proof e := &h &a.
      match (Map.Avl.find &a &m1) with | | u end |- f1.
      - match (Map.Avl.find &a &m2) with | | w end |- f2.
        + quod idem est.
        + match &w : Unit with | introduction end.
          let proof c2 := modus aequans (membership_retrieval &a &m2), &f2.
          let proof c1 := modus aequans &e, &c2.
          let proof g := modus aequans (membership_retrieval &a &m1), &c1.
          leibniz &f1 in &g.
          ex &g quodlibet.
      - match &u : Unit with | introduction end.
        let proof c1 := modus aequans (membership_retrieval &a &m1), &f1.
        let proof c2 := modus aequans &e, &c1.
        let proof g := modus aequans (membership_retrieval &a &m2), &c2.
        ipso &g.
    }
    ipso (modus aequans &r, &k).
Qed.

End equality. (* Menge.Avl.Law.equality *)

Module iteration. (* Menge.Avl.Law.iteration *)

(* Menge.Avl.Law.iteration.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (s : Avl A),
      List.collect (Iterable.seed s) = s \into \List[A].
Proof.
  intros A E R O s.
  ipso (List.Law.collection.identity (&s \into \List[&A])).
Qed.

End iteration. (* Menge.Avl.Law.iteration *)

End Law. (* Menge.Avl.Law *)

End Avl. (* Menge.Avl *)

#[export]
Abbreviation Avl := Avl.T.

End Menge. (* Menge *)

Export (notations) Menge.Avl.

#[export]
Existing Instance Menge.Avl.Menge_Avl_into_list.

#[export]
Existing Instance Menge.Avl.List_into_menge_avl.

#[export]
Existing Instance Menge.Avl.Menge_Avl_iterable.

#[export]
Existing Instance Menge.Avl.Menge_Avl_sized.

#[export]
Existing Instance Menge.Avl.Menge_Avl_inclusion.

#[export]
Existing Instance Menge.Avl.Menge_Avl_container.

#[export]
Existing Instance Menge.Avl.Menge_Avl_emptiable.

#[export]
Instance Menge_Avl_EquivalentTo_setoid
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      Setoid (@Menge.Avl.EquivalentTo A E R O) :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Setoid.reflexivity :=
          {| Reflexive.reflexivity := Menge.Avl.Law.equivalence.reflexivity |}
      ; Setoid.symmetry :=
          {| Symmetric.symmetry := Menge.Avl.Law.equivalence.symmetry |}
      ; Setoid.transitivity :=
          {| Transitive.transitivity := Menge.Avl.Law.equivalence.transitivity |} |}).

(* Two sets are equivalent when they hold the same elements, which [==] decides. *)
#[export]
Instance Menge_Avl_EquivalentTo_setoid_decidable
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      \Setoid.Decidable (@Menge.Avl.EquivalentTo A E R O) :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Setoid.Decidable.equal_to := @Menge.Avl.equal_to A E R O
      ; Setoid.Decidable.reflection := @Menge.Avl.Law.equality.reflection A E R O |}).

#[export]
Instance Menge_Avl_hash
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} {X : Hash A},
      Hash (Menge.Avl A) :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) (X : Hash A) .
    ({| Hash.absorb :=
          \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . Menge.Avl.hash.absorb |}).

(* Under inclusion, [intersection] is the greatest lower bound and [union] the least upper
 * bound.
 *)
#[export]
Instance Menge_Avl_intersection_union_lattice
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      Lattice ((\included_in) : Menge.Avl A -> Menge.Avl A -> \Prop)
        (@Menge.Avl.intersection A E R O) (@Menge.Avl.union A E R O) :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Lattice.pre_order :=
          {| Order.Pre.reflexivity :=
              {| Reflexive.reflexivity := Menge.Avl.Law.inclusion.reflexivity |}
          ; Order.Pre.transitivity :=
              {| Transitive.transitivity := Menge.Avl.Law.inclusion.transitivity |} |}
      ; Lattice.infimum := Menge.Avl.Law.intersection.infimum
      ; Lattice.supremum := Menge.Avl.Law.union.supremum |}).

(* The empty set is included in every set. *)
#[export]
Instance Menge_Avl_intersection_union_bounded_below_lattice
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      Lattice.Bounded.Below ((\included_in) : Menge.Avl A -> Menge.Avl A -> \Prop)
        (@Menge.Avl.intersection A E R O) (@Menge.Avl.union A E R O)
        \empty :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Lattice.Bounded.Below.lattice := Menge_Avl_intersection_union_lattice
      ; Lattice.Bounded.Below.bottom := Menge.Avl.Law.inclusion.bottom |}).

#[export]
Instance Menge_Avl_intersection_union_distributive_lattice
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      Lattice.Distributive ((\included_in) : Menge.Avl A -> Menge.Avl A -> \Prop)
        (@Menge.Avl.intersection A E R O) (@Menge.Avl.union A E R O) :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Lattice.Distributive.lattice := Menge_Avl_intersection_union_lattice
      ; Lattice.Distributive.distributivity :=
          @Menge.Avl.Law.intersection.left.distributivity.over.union A E R O |}).
