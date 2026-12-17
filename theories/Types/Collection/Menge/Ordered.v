(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Relation.Lattice.
From Principia Require Import Tactic.EX_FALSO_QUODLIBET.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Collection.Tree.
From Principia Require Import Types.Collection.Tree.Bst.
From Principia Require Import Types.Collection.Tree.Canonical.
From Principia Require Import Types.Former.Assert.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Number.Nat0.Fast.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Container.
From Principia Require Import Types.Typeclass.Emptiable.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.
From Principia Require Import Types.Typeclass.Inclusion.
From Principia Require Import Types.Typeclass.Increment.
From Principia Require Import Types.Typeclass.Into.
From Principia Require Import Types.Typeclass.Iterable.
From Principia Require Import Types.Typeclass.Iterator.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Sized.

#[local]
Unset Elimination Schemes.

Module Menge. (* Menge *)

(* Sets of ordered elements, where two sets with the same elements are the same value. *)
Module Ordered. (* Menge.Ordered *)

(* Menge.Ordered.T *)
Inductive T (A : \Universe) {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} : \Universe :=
  | introduction : Tree.Canonical A -> T A.

#[global]
Arguments introduction {A} {E} {R} {O} t.

(* A goal shows [Menge.Ordered A], which it would otherwise print as [Menge.Ordered.T A]. *)
#[global]
Notation "'Menge.Ordered' A" := (T A) (only printing, at level 10, A at level 9).

#[global]
Bind Scope principia_menge_ordered_scope with Menge.Ordered.T.

#[local]
Open Scope principia_nat0_fast_scope.
#[local]
Open Scope principia_list_scope.

(* The set with no element. *)
(* Menge.Ordered.empty *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop}, Ordered R -> Menge.Ordered A]
 *)
Definition empty := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} .
  @Menge.Ordered.introduction A E R O (Tree.Canonical.introduction Tree.Binary.Leaf \verum).

(* The empty set. *)
#[global]
Notation "{}" := (@Emptiable.empty (T _) _)
  : principia_menge_ordered_scope.

#[export]
Instance Menge_Ordered_emptiable
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop}
      {O : Ordered R}, Emptiable (T A) :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Emptiable.empty := @Menge.Ordered.empty A E R O |}).

(* The canonical tree that holds the elements of [s]. *)
#[export]
Instance Menge_Ordered_into_tree_canonical
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      T A \Into Tree.Canonical A :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Into.into :=
        \fun (s : T A) .
          match s with
          | Menge.Ordered.introduction t => t
          end |}).

(* The elements in order. *)
#[export]
Instance Menge_Ordered_into_list
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      T A \Into \List[A] :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Into.into :=
        \fun (s : T A) .
          s \into Tree.Canonical A \into \List[A] |}).

(* The set of the elements of [l], which may hold them in any order and with repeats. *)
#[export]
Instance List_into_menge_ordered
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      \List[A] \Into T A :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Into.into :=
        \fun (l : \List[A]) .
          Menge.Ordered.introduction
            (Tree.Canonical.introduction
              (Tree.Canonical.build (List.sorted.deduplicate (List.sort.merge l)))
              (Biconditional.Law.backward.elimination
                (Assert.Law.specification _)
                (Tree.Canonical.Law.building.canonicity _
                  (List.Law.sorted.deduplication.sortedness _
                    (List.Law.sorting.merge.sortedness l))))) |}).

(* The set of the elements written, in any order and with repeats: [{ 3, 1, 3 }] is
 * [{ 1, 3 }].
 *)
#[global]
Notation "{ x , .. , y }" :=
  ((List.Cons x .. (List.Cons y List.Nil) ..) \into T _)
  : principia_menge_ordered_scope.

(* [s] with [a] added; a set that holds [a] is left as it is. *)
(* Menge.Ordered.insert *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> A -> Menge.Ordered A -> Menge.Ordered A]
 *)
Definition insert
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (a : A)
      (s : T A) .
  Menge.Ordered.introduction
    (Tree.Canonical.introduction
      (Tree.Canonical.build (List.sorted.insert a (s \into Tree.Canonical A \into \List[A])))
      (Biconditional.Law.backward.elimination
        (Assert.Law.specification _)
        (Tree.Canonical.Law.building.canonicity _
          (List.Law.sorted.insertion.sortedness a _
            (Tree.Canonical.Law.conversion.sortedness (s \into Tree.Canonical A)))))).

(* [s] without [a]. *)
(* Menge.Ordered.remove *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> A -> Menge.Ordered A -> Menge.Ordered A]
 *)
Definition remove
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (a : A)
      (s : T A) .
  Menge.Ordered.introduction
    (Tree.Canonical.introduction
      (Tree.Canonical.build (List.sorted.remove a (s \into Tree.Canonical A \into \List[A])))
      (Biconditional.Law.backward.elimination
        (Assert.Law.specification _)
        (Tree.Canonical.Law.building.canonicity _
          (List.Law.sorted.removal.sortedness a _
            (Tree.Canonical.Law.conversion.sortedness (s \into Tree.Canonical A)))))).

(* The number of elements. *)
(* Menge.Ordered.size *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> Menge.Ordered A -> \Nat0.Fast]
 *)
Definition size
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (s : T A) .
  \cardinality (s \into Tree.Canonical A).

#[export]
Instance Menge_Ordered_sized
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop}
      {O : Ordered R}, Sized (T A) :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Sized.cardinality := @size A E R O |}).

(* [f] folded over the elements of [s] in increasing order from [z], the accumulator first. *)
(* Menge.Ordered.fold *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> \forall {B : \Universe}, (B -> A -> B) -> B -> Menge.Ordered A -> B]
 *)
Definition fold
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} {B : \Universe}
      (f : B -> A -> B) (z : B) (s : T A) .
  List.fold.left f z (s \into \List[A]).

Module test. (* Menge.Ordered.test *)

(* Whether [a] is an element of [s]. *)
(* Menge.Ordered.test.member *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> A -> Menge.Ordered A -> \Bool]
 *)
Definition member
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (a : A)
      (s : T A) .
  Tree.Canonical.test.member a (s \into Tree.Canonical A).

(* Whether every element of [s] is in [t]. *)
(* Menge.Ordered.test.included *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> Menge.Ordered A -> Menge.Ordered A -> \Bool]
 *)
Definition included
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (s : T A)
      (t : T A) .
  fold (\fun (b : \Bool) (a : A) . b \and (test.member a t)) true s.

End test. (* Menge.Ordered.test *)

(* [a] is an element of [s], which [test.member] decides. *)
#[export]
Instance Menge_Ordered_container
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      Container (T A) A :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Container.Contains :=
          \fun (a : A) (s : T A) .
            test.member a s = true |}).

(* The smallest element; [None] on the empty set. *)
(* Menge.Ordered.minimum *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> Menge.Ordered A -> Option A]
 *)
Definition minimum
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (s : T A) .
  Tree.Bst.minimum (s \into Tree.Canonical A \into Tree.Binary A).

(* The greatest element; [None] on the empty set. *)
(* Menge.Ordered.maximum *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> Menge.Ordered A -> Option A]
 *)
Definition maximum
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (s : T A) .
  Tree.Bst.maximum (s \into Tree.Canonical A \into Tree.Binary A).

(* The greatest element at or below [a]; [None] where every element is above [a]. *)
(* Menge.Ordered.floor *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> A -> Menge.Ordered A -> Option A]
 *)
Definition floor
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (a : A)
      (s : T A) .
  Tree.Bst.floor a (s \into Tree.Canonical A \into Tree.Binary A).

(* The least element at or above [a]; [None] where every element is below [a]. *)
(* Menge.Ordered.ceiling *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> A -> Menge.Ordered A -> Option A]
 *)
Definition ceiling
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (a : A)
      (s : T A) .
  Tree.Bst.ceiling a (s \into Tree.Canonical A \into Tree.Binary A).

(* The elements of [s] that pass [p]. *)
(* Menge.Ordered.filter *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> (A -> \Bool) -> Menge.Ordered A -> Menge.Ordered A]
 *)
Definition filter
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (p : A -> \Bool)
      (s : T A) .
  Menge.Ordered.introduction
    (Tree.Canonical.introduction
      (Tree.Canonical.build (List.filter p (s \into Tree.Canonical A \into \List[A])))
      (Biconditional.Law.backward.elimination
        (Assert.Law.specification _)
        (Tree.Canonical.Law.building.canonicity _
          (List.Law.sortedness.filtering (\precedes) p _
            (Tree.Canonical.Law.conversion.sortedness (s \into Tree.Canonical A)))))).

(* The elements of [s] or of [t]. *)
(* Menge.Ordered.union *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> Menge.Ordered A -> Menge.Ordered A -> Menge.Ordered A]
 *)
Definition union
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (s : T A)
      (t : T A) .
  Menge.Ordered.introduction
    (Tree.Canonical.introduction
      (Tree.Canonical.build (List.sorted.union (s \into Tree.Canonical A \into \List[A])
        (t \into Tree.Canonical A \into \List[A])))
      (Biconditional.Law.backward.elimination
        (Assert.Law.specification _)
        (Tree.Canonical.Law.building.canonicity _
          (List.Law.sorted.union.sortedness _ _
            (Tree.Canonical.Law.conversion.sortedness (s \into Tree.Canonical A))
            (Tree.Canonical.Law.conversion.sortedness (t \into Tree.Canonical A)))))).

#[global]
Notation "s ++ t" := (Menge.Ordered.union s t)
  : principia_menge_ordered_scope.

(* The same union under a word, read but never printed. *)
#[global]
Notation "s \union t" := (Menge.Ordered.union s t)
  (at level 60, right associativity, only parsing)
  : principia_menge_ordered_scope.
#[global]
Notation "( ++ )" := Menge.Ordered.union (only parsing)
  : principia_menge_ordered_scope.
#[global]
Notation "( \union )" := Menge.Ordered.union (only parsing)
  : principia_menge_ordered_scope.

(* The elements of both [s] and [t]. *)
(* Menge.Ordered.intersection *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> Menge.Ordered A -> Menge.Ordered A -> Menge.Ordered A]
 *)
Definition intersection
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (s : T A)
      (t : T A) .
  Menge.Ordered.introduction
    (Tree.Canonical.introduction
      (Tree.Canonical.build (List.sorted.intersection (s \into Tree.Canonical A \into \List[A])
        (t \into Tree.Canonical A \into \List[A])))
      (Biconditional.Law.backward.elimination
        (Assert.Law.specification _)
        (Tree.Canonical.Law.building.canonicity _
          (List.Law.sorted.intersection.sortedness _ _
            (Tree.Canonical.Law.conversion.sortedness (s \into Tree.Canonical A))
            (Tree.Canonical.Law.conversion.sortedness (t \into Tree.Canonical A)))))).

#[global]
Notation "s ** t" := (Menge.Ordered.intersection s t)
  (at level 40, left associativity)
  : principia_menge_ordered_scope.

(* The same intersection under a word, read but never printed. *)
#[global]
Notation "s \intersection t" := (Menge.Ordered.intersection s t)
  (at level 40, left associativity, only parsing)
  : principia_menge_ordered_scope.
#[global]
Notation "( ** )" := Menge.Ordered.intersection (only parsing)
  : principia_menge_ordered_scope.
#[global]
Notation "( \intersection )" := Menge.Ordered.intersection (only parsing)
  : principia_menge_ordered_scope.

(* The elements of [s] that are not in [t]. *)
(* Menge.Ordered.difference *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> Menge.Ordered A -> Menge.Ordered A -> Menge.Ordered A]
 *)
Definition difference
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (s : T A)
      (t : T A) .
  Menge.Ordered.introduction
    (Tree.Canonical.introduction
      (Tree.Canonical.build (List.sorted.difference (s \into Tree.Canonical A \into \List[A])
        (t \into Tree.Canonical A \into \List[A])))
      (Biconditional.Law.backward.elimination
        (Assert.Law.specification _)
        (Tree.Canonical.Law.building.canonicity _
          (List.Law.sorted.difference.sortedness _ _
            (Tree.Canonical.Law.conversion.sortedness (s \into Tree.Canonical A))
            (Tree.Canonical.Law.conversion.sortedness (t \into Tree.Canonical A)))))).

#[global]
Notation "s -- t" := (Menge.Ordered.difference s t)
  (at level 50, left associativity)
  : principia_menge_ordered_scope.

(* The same difference under a word, read but never printed. *)
#[global]
Notation "s \difference t" := (Menge.Ordered.difference s t)
  (at level 50, left associativity, only parsing)
  : principia_menge_ordered_scope.
#[global]
Notation "( -- )" := Menge.Ordered.difference (only parsing)
  : principia_menge_ordered_scope.
#[global]
Notation "( \difference )" := Menge.Ordered.difference (only parsing)
  : principia_menge_ordered_scope.

(* Every element of [s] is in [t]. *)
#[export]
Instance Menge_Ordered_inclusion
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      Inclusion (T A) :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Inclusion.IncludedIn :=
          \fun (s : T A) (t : T A) .
            \forall (a : A), test.member a s = true -> test.member a t = true |}).

(* Whether [s] and [t] hold the same elements. *)
(* Menge.Ordered.equal_to *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> Menge.Ordered A -> Menge.Ordered A -> \Bool]
 *)
Definition equal_to
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (s : T A)
      (t : T A) .
  (s \into Tree.Canonical A) == (t \into Tree.Canonical A).

(* [s] comes before [t] when its elements in increasing order come before those of [t]
 * lexicographically.
 *)
(* Menge.Ordered.Precedes *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> Menge.Ordered A -> Menge.Ordered A -> \Prop]
 *)
Definition Precedes
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (s : T A)
      (t : T A) .
  List.Precedes R (s \into \List[A]) (t \into \List[A]).

(* Menge.Ordered.precedes *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> Menge.Ordered A -> Menge.Ordered A -> \Bool]
 *)
Definition precedes
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (s : T A)
      (t : T A) .
  (s \into \List[A]) \precedes (t \into \List[A]).

Module hash. (* Menge.Ordered.hash *)

(* A set is hashed as the canonical tree that holds its elements. *)
(* Menge.Ordered.hash.absorb *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> \forall {S : \Universe} {Code : \Universe},
 *    Hasher S Code -> Hash A -> Menge.Ordered A -> S -> S]
 *)
Definition absorb
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      {S : \Universe} {Code : \Universe} {H : Hasher S Code} {X : Hash A} (s : T A) .
  Hash.absorb (H := H) (s \into Tree.Canonical A).

End hash. (* Menge.Ordered.hash *)

(* Walking a set visits its elements in increasing order. *)
#[export]
Instance Menge_Ordered_iterable
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop}
      {O : Ordered R}, Iterable (T A) A :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Iterable.State := \List[A]
      ; Iterable.seed := \fun (s : T A) . s \into \List[A]
      ; Iterable.iterator :=
          {| Iterator.next := \fun (l : \List[A]) . List.pop l ; Iterator.wf := List.wf |} |}).

Module Law. (* Menge.Ordered.Law *)

(* Listing the set built from [l] gives [l]. *)
(* Menge.Ordered.Law.construction_listing *)
#[local]
Lemma construction_listing
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (l : \List[A])
      (p : Assert (Tree.Canonical.test.canonical (Tree.Canonical.build l))),
      (Menge.Ordered.introduction (Tree.Canonical.introduction (Tree.Canonical.build l) p))
        \into \List[A]
      = l.
Proof.
  intros A E R O l p.
  ipso (Tree.Canonical.Law.building.flattening &l).
Qed.

(* Menge.Ordered.Law.extensionality *)
Theorem extensionality
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (s : T A) (t : T A),
      s \into \List[A] = t \into \List[A] -> s = t.
Proof.
  intros A E R O s t.
  match &s : T with | introduction u end.
  match &t : T with | introduction v end.
  intro e.
  ipso (congru Menge.Ordered.introduction, (Tree.Canonical.Law.extensionality &u &v &e)).
Qed.

(* Two sets that hold the same elements are the same set. *)
(* Menge.Ordered.Law.membership_extensionality *)
#[local]
Lemma membership_extensionality
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (s : T A) (t : T A),
      (\forall (a : A), test.member a s = true \Biconditional test.member a t = true) -> s = t.
Proof.
  intros A E R O s t same.
  lemma listed : \forall (a : &A),
    a \in (&s \into \List[&A]) \Biconditional a \in (&t \into \List[&A]).
  {
    intro a.
    let proof ms
      := Biconditional.Law.transitivity
          (Tree.Canonical.Law.membership.reflection &a (&s \into Tree.Canonical &A))
          (Tree.Canonical.Law.membership.specification &a (&s \into Tree.Canonical &A)).
    let proof mt
      := Biconditional.Law.transitivity
          (Tree.Canonical.Law.membership.reflection &a (&t \into Tree.Canonical &A))
          (Tree.Canonical.Law.membership.specification &a (&t \into Tree.Canonical &A)).
    ipso
      (Biconditional.Law.transitivity
        (Biconditional.Law.symmetry &ms) (Biconditional.Law.transitivity (&same &a) &mt)).
  }
  let proof equal
    := List.Law.sortedness.uniqueness (\precedes)
        Ordered.Law.order.strict.irreflexivity Ordered.Law.order.strict.transitivity
        (&s \into \List[&A]) (&t \into \List[&A])
        (Tree.Canonical.Law.conversion.sortedness (&s \into Tree.Canonical &A))
        (Tree.Canonical.Law.conversion.sortedness (&t \into Tree.Canonical &A))
        &listed.
  ipso (extensionality &s &t &equal).
Qed.

Module empty. (* Menge.Ordered.Law.empty *)

(* Menge.Ordered.Law.empty.membership *)
Theorem membership
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (a : A),
      test.member a \empty = false.
Proof.
  intros A E R O a.
  quod idem est.
Qed.

End empty. (* Menge.Ordered.Law.empty *)

Module membership. (* Menge.Ordered.Law.membership *)

(* Menge.Ordered.Law.membership.reflection *)
Theorem reflection
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (s : T A),
      test.member a s = true \Biconditional a \in s.
Proof.
  intros A E R O a s.
  divide et impera; ut supra.
Qed.

(* Two sets on which [test.member] agrees at every element are the same set. *)
(* Menge.Ordered.Law.membership.extensionality *)
Theorem extensionality
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (s : T A) (t : T A),
      (\forall (a : A), test.member a s = test.member a t) -> s = t.
Proof.
  intros A E R O s t h.
  lemma same : \forall (a : &A), test.member a &s = true \Biconditional test.member a &t = true.
  {
    intro a.
    leibniz (&h &a) in |- *.
    divide et impera; ut supra.
  }
  ipso (membership_extensionality &s &t &same).
Qed.

End membership. (* Menge.Ordered.Law.membership *)

Module conversion. (* Menge.Ordered.Law.conversion *)

Module into. (* Menge.Ordered.Law.conversion.into *)

Module list. (* Menge.Ordered.Law.conversion.into.list *)

(* Menge.Ordered.Law.conversion.into.list.factorization *)
Theorem factorization
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (s : T A),
      s \into \List[A] = s \into Tree.Canonical A \into \List[A].
Proof.
  intros A E R O s.
  quod idem est.
Qed.

End list. (* Menge.Ordered.Law.conversion.into.list *)

End into. (* Menge.Ordered.Law.conversion.into *)

(* Menge.Ordered.Law.conversion.injectivity *)
Theorem injectivity
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (s : T A) (t : T A),
      s \into Tree.Canonical A = t \into Tree.Canonical A -> s = t.
Proof.
  intros A E R O s t.
  match &s : T with | introduction u end.
  match &t : T with | introduction v end.
  intro e.
  ipso (congru Menge.Ordered.introduction, &e).
Qed.

(* Menge.Ordered.Law.conversion.size *)
Theorem size
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (s : T A),
      \cardinality (s \into \List[A]) = \cardinality s.
Proof.
  intros A E R O s.
  ipso (Tree.Binary.Law.conversion.size (&s \into Tree.Canonical &A \into Tree.Binary &A)).
Qed.

(* Menge.Ordered.Law.conversion.membership *)
Theorem membership
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (s : T A),
      test.member a s = true \Biconditional a \in (s \into \List[A]).
Proof.
  intros A E R O a s.
  ipso
    (Biconditional.Law.transitivity
      (Tree.Canonical.Law.membership.reflection &a (&s \into Tree.Canonical &A))
      (Tree.Canonical.Law.membership.specification &a (&s \into Tree.Canonical &A))).
Qed.

(* Menge.Ordered.Law.conversion.sortedness *)
Theorem sortedness
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (s : T A),
      List.Sorted (\precedes) (s \into \List[A]).
Proof.
  intros A E R O s.
  ipso (Tree.Canonical.Law.conversion.sortedness (&s \into Tree.Canonical &A)).
Qed.

Module list. (* Menge.Ordered.Law.conversion.list *)

Module case. (* Menge.Ordered.Law.conversion.list.case *)

(* Menge.Ordered.Law.conversion.list.case.base *)
Theorem base
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      ([] \into T A) = \empty.
Proof.
  intros A E R O.
  ipso (extensionality ([] \into T &A) \empty (refl ([] : \List[&A]))).
Qed.

End case. (* Menge.Ordered.Law.conversion.list.case *)

(* Menge.Ordered.Law.conversion.list.membership *)
Theorem membership
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (l : \List[A]),
      test.member a (l \into T A) = true \Biconditional a \in l.
Proof.
  intros A E R O a l.
  let proof listed
    : (&l \into T &A \into \List[&A])
      = List.sorted.deduplicate (List.sort.merge &l)
    := construction_listing _ _.
  let proof m := conversion.membership &a (&l \into T &A).
  leibniz &listed in &m.
  let proof d
    := List.Law.sorted.deduplication.membership &a (List.sort.merge &l).
  let proof s := List.Law.sorting.merge.preservation.membership &a &l.
  ipso (Biconditional.Law.transitivity &m (Biconditional.Law.transitivity &d &s)).
Qed.

(* A strictly increasing list is the list of the set built from it. *)
(* Menge.Ordered.Law.conversion.list.retraction *)
Theorem retraction
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (l : \List[A]),
      List.Sorted (\precedes) l -> l \into T A \into \List[A] = l.
Proof.
  intros A E R O l s.
  lemma same : \forall (a : &A),
    a \in (&l \into T &A \into \List[&A]) \Biconditional a \in &l.
  {
    intro a.
    ipso
      (Biconditional.Law.transitivity
        (Biconditional.Law.symmetry (conversion.membership &a (&l \into T &A)))
        (conversion.list.membership &a &l)).
  }
  ipso
    (List.Law.sortedness.uniqueness (\precedes)
      Ordered.Law.order.strict.irreflexivity Ordered.Law.order.strict.transitivity
      (&l \into T &A \into \List[&A]) &l
      (conversion.sortedness (&l \into T &A)) &s &same).
Qed.

(* Menge.Ordered.Law.conversion.list.section *)
Theorem section
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (s : T A),
      s \into \List[A] \into T A = s.
Proof.
  intros A E R O s.
  let proof facto
    := conversion.list.retraction (&s \into \List[&A]) (conversion.sortedness &s).
  ipso (extensionality (&s \into \List[&A] \into T &A) &s facto).
Qed.

(* The set of [l] with [a] appended is the set of [l] with [a] inserted. *)
(* Menge.Ordered.Law.conversion.list.appending *)
Theorem appending
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (l : \List[A]) (a : A),
      (List.append a l) \into T A = insert a (l \into T A).
Proof.
  intros A E R O l a.
  let proof listed
    : (insert &a (&l \into T &A)) \into \List[&A]
      = List.sorted.insert &a (&l \into T &A \into Tree.Canonical &A \into \List[&A])
    := construction_listing _ _.
  leibniz (symm (conversion.into.list.factorization (&l \into T &A))) in &listed.
  lemma same
    : \forall (b : &A),
        test.member b ((List.append &a &l) \into T &A) = true
        \Biconditional test.member b (insert &a (&l \into T &A)) = true.
  {
    intro b.
    let proof left := conversion.list.membership &b (List.append &a &l).
    let proof appended := List.Law.appending.membership &a &l &b.
    let proof right := conversion.membership &b (insert &a (&l \into T &A)).
    leibniz &listed in &right.
    let proof inserted
      := List.Law.sorted.insertion.membership &a &b (&l \into T &A \into \List[&A]).
    let proof before := conversion.membership &b (&l \into T &A).
    let proof listed' := conversion.list.membership &b &l.
    divide et impera.
    - intro h.
      modus aequans &left, &h |- h1.
      modus aequans &appended, &h1 |- d.
      lemma d' : &b = &a \Disjunction &b \in (&l \into T &A \into \List[&A]).
      {
        match &d with | ba | bl end.
        - disj &ba, _.
        - ipso (_ \disj (modus aequans &before, (modus aequans &listed', &bl))).
      }
      ipso (modus aequans &right, (modus aequans &inserted, &d')).
    - intro h.
      modus aequans &right, &h |- h1.
      modus aequans &inserted, &h1 |- d.
      match &d with | ba | bl end.
      + ipso (modus aequans &left, (modus aequans &appended, (&ba \disj _))).
      + let proof found := modus aequans &before, &bl.
        let proof inside := modus aequans &listed', &found.
        ipso (modus aequans &left, (modus aequans &appended, (_ \disj &inside))).
  }
  ipso (membership_extensionality _ _ &same).
Qed.

End list. (* Menge.Ordered.Law.conversion.list *)

End conversion. (* Menge.Ordered.Law.conversion *)

Module insertion. (* Menge.Ordered.Law.insertion *)

(* Menge.Ordered.Law.insertion.membership *)
Theorem membership
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (b : A) (s : T A),
      test.member b (insert a s) = true \Biconditional b = a \Disjunction test.member b s = true.
Proof.
  intros A E R O a b s.
  let proof listed
    : (insert &a &s) \into \List[&A]
      = List.sorted.insert &a (&s \into Tree.Canonical &A \into \List[&A])
    := construction_listing _ _.
  leibniz (symm (conversion.into.list.factorization &s)) in &listed.
  let proof after := conversion.membership &b (insert &a &s).
  leibniz &listed in &after.
  let proof added := List.Law.sorted.insertion.membership &a &b (&s \into \List[&A]).
  let proof before := conversion.membership &b &s.
  divide et impera.
  - intro h.
    modus aequans &after, &h |- h1.
    modus aequans &added, &h1 |- h2.
    match &h2 with | e | inside end.
    + disj &e, _.
    + ipso (_ \disj (modus aequans &before, &inside)).
  - intro h.
    match &h with | e | found end.
    + ipso (modus aequans &after, (modus aequans &added, (&e \disj _))).
    + let proof inside := modus aequans &before, &found.
      ipso (modus aequans &after, (modus aequans &added, (_ \disj &inside))).
Qed.

(* Two insertions give the same set in either order. *)
(* Menge.Ordered.Law.insertion.commutation *)
Theorem commutation
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (b : A) (s : T A),
      insert a (insert b s) = insert b (insert a s).
Proof.
  intros A E R O a b s.
  lemma same
    : \forall (c : &A),
        test.member c (insert &a (insert &b &s)) = true
        \Biconditional test.member c (insert &b (insert &a &s)) = true.
  {
    intro c.
    let proof l1 := insertion.membership &a &c (insert &b &s).
    let proof l2 := insertion.membership &b &c &s.
    let proof r1 := insertion.membership &b &c (insert &a &s).
    let proof r2 := insertion.membership &a &c &s.
    divide et impera.
    - intro h.
      modus aequans &l1, &h |- d.
      match &d with | ca | inner end.
      + ipso (modus aequans &r1, (_ \disj (modus aequans &r2, (&ca \disj _)))).
      + modus aequans &l2, &inner |- d'.
        match &d' with | cb | cs end.
        * ipso (modus aequans &r1, (&cb \disj _)).
        * ipso (modus aequans &r1, (_ \disj (modus aequans &r2, (_ \disj &cs)))).
    - intro h.
      modus aequans &r1, &h |- d.
      match &d with | cb | inner end.
      + ipso (modus aequans &l1, (_ \disj (modus aequans &l2, (&cb \disj _)))).
      + modus aequans &r2, &inner |- d'.
        match &d' with | ca | cs end.
        * ipso (modus aequans &l1, (&ca \disj _)).
        * ipso (modus aequans &l1, (_ \disj (modus aequans &l2, (_ \disj &cs)))).
  }
  ipso (membership_extensionality _ _ &same).
Qed.

Module iteration. (* Menge.Ordered.Law.insertion.iteration *)

(* Inserting the elements of [k] into [s0] one by one gives a set that holds [a] exactly
 * when [s0] does or [a] is in [k].
 *)
(* Menge.Ordered.Law.insertion.iteration.membership *)
Theorem membership
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (s0 : T A) (k : \List[A]),
      test.member a (List.fold.left (\swap insert) s0 k) = true
      \Biconditional test.member a s0 = true \Disjunction a \in k.
Proof.
  intros A E R O a s0 k.
  let ins : T &A -> &A -> T &A := (\swap insert).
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
      : List.fold.left &ins &s0 (&b :: &k')%list = List.fold.left &ins (&ins &s0 &b) &k'.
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

End iteration. (* Menge.Ordered.Law.insertion.iteration *)

Module size. (* Menge.Ordered.Law.insertion.size *)

(* Menge.Ordered.Law.insertion.size.growth *)
Theorem growth
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (s : T A),
      test.member a s = false -> \cardinality (insert a s) = (\increment (\cardinality s)).
Proof.
  intros A E R O a s f.
  lemma absent : \neg (&a \in (&s \into \List[&A])).
  {
    intro h.
    let proof t := modus aequans (conversion.membership &a &s), &h.
    leibniz &f in &t.
    ex &t quodlibet.
  }
  let proof listed
    : (insert &a &s) \into \List[&A]
      = List.sorted.insert &a (&s \into Tree.Canonical &A \into \List[&A])
    := construction_listing _ _.
  leibniz (symm (conversion.into.list.factorization &s)) in &listed.
  leibniz?
    (conversion.size (insert &a &s)),
    (conversion.size &s),
    &listed
    in |- *.
  ipso (List.Law.sorted.insertion.length.growth &a (&s \into \List[&A]) &absent).
Qed.

(* Menge.Ordered.Law.insertion.size.invariance *)
Theorem invariance
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (s : T A),
      test.member a s = true -> \cardinality (insert a s) = \cardinality s.
Proof.
  intros A E R O a s h.
  modus aequans (conversion.membership &a &s), &h |- present.
  let proof listed
    : (insert &a &s) \into \List[&A]
      = List.sorted.insert &a (&s \into Tree.Canonical &A \into \List[&A])
    := construction_listing _ _.
  leibniz (symm (conversion.into.list.factorization &s)) in &listed.
  leibniz?
    (conversion.size (insert &a &s)),
    (conversion.size &s),
    &listed
    in |- *.
  ipso
    (List.Law.sorted.insertion.length.invariance
      &a (&s \into \List[&A]) (conversion.sortedness &s) &present).
Qed.

End size. (* Menge.Ordered.Law.insertion.size *)

End insertion. (* Menge.Ordered.Law.insertion *)

Module removal. (* Menge.Ordered.Law.removal *)

(* Menge.Ordered.Law.removal.membership *)
Theorem membership
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (b : A) (s : T A),
      test.member b (remove a s) = true
        \Biconditional test.member b s = true \Conjunction (\neg (b = a)).
Proof.
  intros A E R O a b s.
  let proof listed
    : (remove &a &s) \into \List[&A]
      = List.sorted.remove &a (&s \into Tree.Canonical &A \into \List[&A])
    := construction_listing _ _.
  leibniz (symm (conversion.into.list.factorization &s)) in &listed.
  let proof after := conversion.membership &b (remove &a &s).
  leibniz &listed in &after.
  let proof removed
    := List.Law.sorted.removal.membership &a &b (&s \into \List[&A]) (conversion.sortedness &s).
  let proof before := conversion.membership &b &s.
  divide et impera.
  - intro h.
    modus aequans &after, &h |- h1.
    modus aequans &removed, &h1 |- h2.
    match &h2 with | inside differs end.
    ipso ((modus aequans &before, &inside) \conj &differs).
  - intro h.
    match &h with | found differs end.
    modus aequans &before, &found |- inside.
    modus aequans &removed, (&inside \conj &differs) |- h1.
    ipso (modus aequans &after, &h1).
Qed.

Module size. (* Menge.Ordered.Law.removal.size *)

(* Menge.Ordered.Law.removal.size.shrinkage *)
Theorem shrinkage
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (s : T A),
      test.member a s = true -> (\increment (\cardinality (remove a s))) = \cardinality s.
Proof.
  intros A E R O a s h.
  modus aequans (conversion.membership &a &s), &h |- present.
  let proof listed
    : (remove &a &s) \into \List[&A]
      = List.sorted.remove &a (&s \into Tree.Canonical &A \into \List[&A])
    := construction_listing _ _.
  leibniz (symm (conversion.into.list.factorization &s)) in &listed.
  leibniz?
    (conversion.size (remove &a &s)),
    (conversion.size &s),
    &listed
    in |- *.
  ipso
    (List.Law.sorted.removal.length.shrinkage
      &a (&s \into \List[&A]) (conversion.sortedness &s) &present).
Qed.

(* Menge.Ordered.Law.removal.size.invariance *)
Theorem invariance
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (s : T A),
      test.member a s = false -> \cardinality (remove a s) = \cardinality s.
Proof.
  intros A E R O a s f.
  lemma absent : \neg (&a \in (&s \into \List[&A])).
  {
    intro h.
    let proof t := modus aequans (conversion.membership &a &s), &h.
    leibniz &f in &t.
    ex &t quodlibet.
  }
  let proof listed
    : (remove &a &s) \into \List[&A]
      = List.sorted.remove &a (&s \into Tree.Canonical &A \into \List[&A])
    := construction_listing _ _.
  leibniz (symm (conversion.into.list.factorization &s)) in &listed.
  leibniz?
    (conversion.size (remove &a &s)),
    (conversion.size &s),
    &listed
    in |- *.
  ipso (List.Law.sorted.removal.length.invariance &a (&s \into \List[&A]) &absent).
Qed.

End size. (* Menge.Ordered.Law.removal.size *)

End removal. (* Menge.Ordered.Law.removal *)

Module minimum. (* Menge.Ordered.Law.minimum *)

Module absence. (* Menge.Ordered.Law.minimum.absence *)

(* Menge.Ordered.Law.minimum.absence.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (s : T A),
      minimum s = None \Biconditional (\forall (a : A), test.member a s = false).
Proof.
  intros A E R O s.
  let proof o := Tree.Canonical.Law.conversion.order (&s \into Tree.Canonical &A).
  let proof lookup
    := Tree.Bst.Law.minimum.absence.specification
        (&s \into Tree.Canonical &A \into Tree.Binary &A).
  divide et impera.
  - intro e.
    modus aequans &lookup, &e |- empty.
    lemma facto : \forall (a : &A), test.member a &s = false.
    {
      intro a.
      match (test.member &a &s) with | true | false end |- found.
      - let proof c := modus aequans (Tree.Bst.Law.search.specification &a _ &o), &found.
        ex (&empty &a &c) quodlibet.
      - quod idem est.
    }
    ipso facto.
  - intro none.
    lemma empty
      : \forall (a : &A),
          a \notin (&s \into Tree.Canonical &A \into Tree.Binary &A).
    {
      intro a.
      intro c.
      let proof found
        : test.member &a &s = true
        := modus aequans (Tree.Bst.Law.search.specification &a _ &o), &c.
      leibniz (&none &a) in &found.
      ex &found quodlibet.
    }
    ipso (modus aequans &lookup, &empty).
Qed.

End absence. (* Menge.Ordered.Law.minimum.absence *)

(* Menge.Ordered.Law.minimum.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (s : T A),
      minimum s = Some a
      \Biconditional test.member a s = true
          \Conjunction (\forall (b : A), test.member b s = true -> Closure.Reflexive R a b).
Proof.
  intros A E R O a s.
  let proof o := Tree.Canonical.Law.conversion.order (&s \into Tree.Canonical &A).
  let proof lookup := Tree.Bst.Law.minimum.specification &a _ &o.
  divide et impera.
  - intro e.
    modus aequans &lookup, &e |- d.
    match &d with | c least end.
    let proof found
      : test.member &a &s = true
      := modus aequans (Tree.Bst.Law.search.specification &a _ &o), &c.
    lemma least' : \forall (b : &A), test.member b &s = true -> Closure.Reflexive &R &a b.
    {
      intros b fb.
      let proof cb := modus aequans (Tree.Bst.Law.search.specification &b _ &o), &fb.
      ipso (&least &b &cb).
    }
    conj &found, &least'.
  - intro d.
    match &d with | found least end.
    let proof c := modus aequans (Tree.Bst.Law.search.specification &a _ &o), &found.
    lemma least'
      : \forall (b : &A),
          b \in (&s \into Tree.Canonical &A \into Tree.Binary &A)
          -> Closure.Reflexive &R &a b.
    {
      intros b cb.
      let proof fb
        : test.member &b &s = true
        := modus aequans (Tree.Bst.Law.search.specification &b _ &o), &cb.
      ipso (&least &b &fb).
    }
    ipso (modus aequans &lookup, (&c \conj &least')).
Qed.

End minimum. (* Menge.Ordered.Law.minimum *)

Module maximum. (* Menge.Ordered.Law.maximum *)

Module absence. (* Menge.Ordered.Law.maximum.absence *)

(* Menge.Ordered.Law.maximum.absence.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (s : T A),
      maximum s = None \Biconditional (\forall (a : A), test.member a s = false).
Proof.
  intros A E R O s.
  let proof o := Tree.Canonical.Law.conversion.order (&s \into Tree.Canonical &A).
  let proof lookup
    := Tree.Bst.Law.maximum.absence.specification
        (&s \into Tree.Canonical &A \into Tree.Binary &A).
  divide et impera.
  - intro e.
    modus aequans &lookup, &e |- empty.
    lemma facto : \forall (a : &A), test.member a &s = false.
    {
      intro a.
      match (test.member &a &s) with | true | false end |- found.
      - let proof c := modus aequans (Tree.Bst.Law.search.specification &a _ &o), &found.
        ex (&empty &a &c) quodlibet.
      - quod idem est.
    }
    ipso facto.
  - intro none.
    lemma empty
      : \forall (a : &A),
          a \notin (&s \into Tree.Canonical &A \into Tree.Binary &A).
    {
      intro a.
      intro c.
      let proof found
        : test.member &a &s = true
        := modus aequans (Tree.Bst.Law.search.specification &a _ &o), &c.
      leibniz (&none &a) in &found.
      ex &found quodlibet.
    }
    ipso (modus aequans &lookup, &empty).
Qed.

End absence. (* Menge.Ordered.Law.maximum.absence *)

(* Menge.Ordered.Law.maximum.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (s : T A),
      maximum s = Some a
      \Biconditional test.member a s = true
          \Conjunction (\forall (b : A), test.member b s = true -> Closure.Reflexive R b a).
Proof.
  intros A E R O a s.
  let proof o := Tree.Canonical.Law.conversion.order (&s \into Tree.Canonical &A).
  let proof lookup := Tree.Bst.Law.maximum.specification &a _ &o.
  divide et impera.
  - intro e.
    modus aequans &lookup, &e |- d.
    match &d with | c greatest end.
    let proof found
      : test.member &a &s = true
      := modus aequans (Tree.Bst.Law.search.specification &a _ &o), &c.
    lemma greatest' : \forall (b : &A), test.member b &s = true -> Closure.Reflexive &R b &a.
    {
      intros b fb.
      let proof cb := modus aequans (Tree.Bst.Law.search.specification &b _ &o), &fb.
      ipso (&greatest &b &cb).
    }
    conj &found, &greatest'.
  - intro d.
    match &d with | found greatest end.
    let proof c := modus aequans (Tree.Bst.Law.search.specification &a _ &o), &found.
    lemma greatest'
      : \forall (b : &A),
          b \in (&s \into Tree.Canonical &A \into Tree.Binary &A)
          -> Closure.Reflexive &R b &a.
    {
      intros b cb.
      let proof fb
        : test.member &b &s = true
        := modus aequans (Tree.Bst.Law.search.specification &b _ &o), &cb.
      ipso (&greatest &b &fb).
    }
    ipso (modus aequans &lookup, (&c \conj &greatest')).
Qed.

End maximum. (* Menge.Ordered.Law.maximum *)

Module floor. (* Menge.Ordered.Law.floor *)

Module absence. (* Menge.Ordered.Law.floor.absence *)

(* Menge.Ordered.Law.floor.absence.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (s : T A),
      floor a s = None \Biconditional (\forall (b : A), test.member b s = true -> R a b).
Proof.
  intros A E R O a s.
  let proof o := Tree.Canonical.Law.conversion.order (&s \into Tree.Canonical &A).
  let proof lookup := Tree.Bst.Law.floor.absence.specification &a _ &o.
  divide et impera.
  - intros e b fb.
    modus aequans &lookup, &e |- above.
    let proof cb := modus aequans (Tree.Bst.Law.search.specification &b _ &o), &fb.
    ipso (&above &b &cb).
  - intro above.
    lemma above'
      : \forall (b : &A),
          b \in (&s \into Tree.Canonical &A \into Tree.Binary &A)
          -> &R &a b.
    {
      intros b cb.
      let proof fb
        : test.member &b &s = true
        := modus aequans (Tree.Bst.Law.search.specification &b _ &o), &cb.
      ipso (&above &b &fb).
    }
    ipso (modus aequans &lookup, &above').
Qed.

End absence. (* Menge.Ordered.Law.floor.absence *)

(* Menge.Ordered.Law.floor.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (b : A) (s : T A),
      floor a s = Some b
      \Biconditional test.member b s = true
          \Conjunction Closure.Reflexive R b a
          \Conjunction (\forall (c : A), R b c -> Closure.Reflexive R c a
                        -> test.member c s = false).
Proof.
  intros A E R O a b s.
  let proof o := Tree.Canonical.Law.conversion.order (&s \into Tree.Canonical &A).
  let proof lookup := Tree.Bst.Law.floor.specification &a &b _ &o.
  divide et impera.
  - intro e.
    modus aequans &lookup, &e |- d.
    match &d with | cb rest end.
    match &rest with | below between end.
    let proof found
      : test.member &b &s = true
      := modus aequans (Tree.Bst.Law.search.specification &b _ &o), &cb.
    lemma absent
      : \forall (c : &A), &R &b c -> Closure.Reflexive &R c &a -> test.member c &s = false.
    {
      intros c g r.
      match (test.member &c &s) with | true | false end |- fc.
      - let proof cc := modus aequans (Tree.Bst.Law.search.specification &c _ &o), &fc.
        ex (&between &c &cc &g &r) quodlibet.
      - quod idem est.
    }
    ipso (&found \conj (&below \conj &absent)).
  - intro d.
    match &d with | found rest end.
    match &rest with | below absent end.
    let proof cb := modus aequans (Tree.Bst.Law.search.specification &b _ &o), &found.
    lemma between
      : \forall (c : &A),
          c \in (&s \into Tree.Canonical &A \into Tree.Binary &A)
          -> &R &b c -> \neg Closure.Reflexive &R c &a.
    {
      intros c cc g.
      intro r.
      let proof fc
        : test.member &c &s = true
        := modus aequans (Tree.Bst.Law.search.specification &c _ &o), &cc.
      leibniz (&absent &c &g &r) in &fc.
      ex &fc quodlibet.
    }
    ipso (modus aequans &lookup, (&cb \conj (&below \conj &between))).
Qed.

End floor. (* Menge.Ordered.Law.floor *)

Module ceiling. (* Menge.Ordered.Law.ceiling *)

Module absence. (* Menge.Ordered.Law.ceiling.absence *)

(* Menge.Ordered.Law.ceiling.absence.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (s : T A),
      ceiling a s = None \Biconditional (\forall (b : A), test.member b s = true -> R b a).
Proof.
  intros A E R O a s.
  let proof o := Tree.Canonical.Law.conversion.order (&s \into Tree.Canonical &A).
  let proof lookup := Tree.Bst.Law.ceiling.absence.specification &a _ &o.
  divide et impera.
  - intros e b fb.
    modus aequans &lookup, &e |- below.
    let proof cb := modus aequans (Tree.Bst.Law.search.specification &b _ &o), &fb.
    ipso (&below &b &cb).
  - intro below.
    lemma below'
      : \forall (b : &A),
          b \in (&s \into Tree.Canonical &A \into Tree.Binary &A)
          -> &R b &a.
    {
      intros b cb.
      let proof fb
        : test.member &b &s = true
        := modus aequans (Tree.Bst.Law.search.specification &b _ &o), &cb.
      ipso (&below &b &fb).
    }
    ipso (modus aequans &lookup, &below').
Qed.

End absence. (* Menge.Ordered.Law.ceiling.absence *)

(* Menge.Ordered.Law.ceiling.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (b : A) (s : T A),
      ceiling a s = Some b
      \Biconditional test.member b s = true
          \Conjunction Closure.Reflexive R a b
          \Conjunction (\forall (c : A), R c b -> Closure.Reflexive R a c
                        -> test.member c s = false).
Proof.
  intros A E R O a b s.
  let proof o := Tree.Canonical.Law.conversion.order (&s \into Tree.Canonical &A).
  let proof lookup := Tree.Bst.Law.ceiling.specification &a &b _ &o.
  divide et impera.
  - intro e.
    modus aequans &lookup, &e |- d.
    match &d with | cb rest end.
    match &rest with | above between end.
    let proof found
      : test.member &b &s = true
      := modus aequans (Tree.Bst.Law.search.specification &b _ &o), &cb.
    lemma absent
      : \forall (c : &A), &R c &b -> Closure.Reflexive &R &a c -> test.member c &s = false.
    {
      intros c g r.
      match (test.member &c &s) with | true | false end |- fc.
      - let proof cc := modus aequans (Tree.Bst.Law.search.specification &c _ &o), &fc.
        ex (&between &c &cc &g &r) quodlibet.
      - quod idem est.
    }
    ipso (&found \conj (&above \conj &absent)).
  - intro d.
    match &d with | found rest end.
    match &rest with | above absent end.
    let proof cb := modus aequans (Tree.Bst.Law.search.specification &b _ &o), &found.
    lemma between
      : \forall (c : &A),
          c \in (&s \into Tree.Canonical &A \into Tree.Binary &A)
          -> &R c &b -> \neg Closure.Reflexive &R &a c.
    {
      intros c cc g.
      intro r.
      let proof fc
        : test.member &c &s = true
        := modus aequans (Tree.Bst.Law.search.specification &c _ &o), &cc.
      leibniz (&absent &c &g &r) in &fc.
      ex &fc quodlibet.
    }
    ipso (modus aequans &lookup, (&cb \conj (&above \conj &between))).
Qed.

End ceiling. (* Menge.Ordered.Law.ceiling *)

Module filtering. (* Menge.Ordered.Law.filtering *)

(* Menge.Ordered.Law.filtering.membership *)
Theorem membership
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (p : A -> \Bool) (b : A) (s : T A),
      test.member b (filter p s) = true
        \Biconditional test.member b s = true \Conjunction p b = true.
Proof.
  intros A E R O p b s.
  let proof listed
    : (filter &p &s) \into \List[&A]
      = List.filter &p (&s \into Tree.Canonical &A \into \List[&A])
    := construction_listing _ _.
  leibniz (symm (conversion.into.list.factorization &s)) in &listed.
  let proof built := conversion.membership &b (filter &p &s).
  leibniz &listed in &built.
  let proof kept := List.Law.filtering.specification &p &b (&s \into \List[&A]).
  let proof held := conversion.membership &b &s.
  divide et impera.
  - intro c.
    modus aequans &built, &c |- m.
    modus aequans &kept, &m |- both.
    match &both with | ms pb end.
    ipso ((modus aequans &held, &ms) \conj &pb).
  - intro h.
    match &h with | cs pb end.
    modus aequans &held, &cs |- ms.
    modus aequans &kept, (&ms \conj &pb) |- m.
    ipso (modus aequans &built, &m).
Qed.

Module size. (* Menge.Ordered.Law.filtering.size *)

(* Menge.Ordered.Law.filtering.size.bound *)
Theorem bound
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (p : A -> \Bool) (s : T A),
      \cardinality (filter p s) <= \cardinality s.
Proof.
  intros A E R O p s.
  let proof listed
    : (filter &p &s) \into \List[&A]
      = List.filter &p (&s \into Tree.Canonical &A \into \List[&A])
    := construction_listing _ _.
  leibniz (symm (conversion.into.list.factorization &s)) in &listed.
  leibniz?
    (conversion.size (filter &p &s)),
    (conversion.size &s),
    &listed
    in |- *.
  lemma within
    : \forall (a : &A), a \in List.filter &p (&s \into \List[&A]) -> a \in (&s \into \List[&A]).
  {
    intros a h.
    modus aequans (List.Law.filtering.specification &p &a (&s \into \List[&A])), &h |- both.
    match &both with | inside _ end.
    ipso &inside.
  }
  ipso
    (List.Law.sortedness.length.monotonicity (\precedes)
      Ordered.Law.order.strict.irreflexivity Ordered.Law.order.strict.transitivity
      (List.filter &p (&s \into \List[&A])) (&s \into \List[&A])
      (List.Law.sortedness.filtering (\precedes) &p _ (conversion.sortedness &s))
      (conversion.sortedness &s) &within).
Qed.

End size. (* Menge.Ordered.Law.filtering.size *)

End filtering. (* Menge.Ordered.Law.filtering *)

Module union. (* Menge.Ordered.Law.union *)

(* Menge.Ordered.Law.union.membership *)
Theorem membership
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (b : A) (s : T A) (t : T A),
      test.member b (union s t) = true
        \Biconditional test.member b s = true \Disjunction test.member b t = true.
Proof.
  intros A E R O b s t.
  let proof listed
    : (union &s &t) \into \List[&A]
      = List.sorted.union (&s \into Tree.Canonical &A \into \List[&A])
          (&t \into Tree.Canonical &A \into \List[&A])
    := construction_listing _ _.
  leibniz
    -> (symm (conversion.into.list.factorization &s)),
    -> (symm (conversion.into.list.factorization &t))
    in &listed.
  let proof m := conversion.membership &b (union &s &t).
  leibniz &listed in &m.
  let proof joined
    := List.Law.sorted.union.membership (&s \into \List[&A]) (&t \into \List[&A]) &b.
  let proof ms := conversion.membership &b &s.
  let proof mt := conversion.membership &b &t.
  divide et impera.
  - intro h.
    modus aequans &m, &h |- h1.
    modus aequans &joined, &h1 |- d.
    match &d with | bs | bt end.
    + ipso ((modus aequans &ms, &bs) \disj _).
    + ipso (_ \disj (modus aequans &mt, &bt)).
  - intro d.
    match &d with | bs | bt end.
    + ipso (modus aequans &m, (modus aequans &joined, ((modus aequans &ms, &bs) \disj _))).
    + ipso (modus aequans &m, (modus aequans &joined, (_ \disj (modus aequans &mt, &bt)))).
Qed.

(* Menge.Ordered.Law.union.supremum *)
Theorem supremum
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (s : T A) (t : T A) (u : T A),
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

Module size. (* Menge.Ordered.Law.union.size *)

(* Menge.Ordered.Law.union.size.extensivity *)
Theorem extensivity
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (s : T A) (t : T A),
      \cardinality s <= \cardinality (union s t).
Proof.
  intros A E R O s t.
  let proof listed
    : (union &s &t) \into \List[&A]
      = List.sorted.union (&s \into Tree.Canonical &A \into \List[&A])
          (&t \into Tree.Canonical &A \into \List[&A])
    := construction_listing _ _.
  leibniz
    -> (symm (conversion.into.list.factorization &s)),
    -> (symm (conversion.into.list.factorization &t))
    in &listed.
  leibniz?
    (conversion.size &s),
    (conversion.size (union &s &t)),
    &listed
    in |- *.
  lemma within
    : \forall (a : &A),
        a \in (&s \into \List[&A])
        -> a \in List.sorted.union (&s \into \List[&A]) (&t \into \List[&A]).
  {
    intros a h.
    ipso
      (modus aequans
        (List.Law.sorted.union.membership (&s \into \List[&A]) (&t \into \List[&A]) &a),
        (&h \disj _)).
  }
  ipso
    (List.Law.sortedness.length.monotonicity (\precedes)
      Ordered.Law.order.strict.irreflexivity Ordered.Law.order.strict.transitivity
      (&s \into \List[&A]) (List.sorted.union (&s \into \List[&A]) (&t \into \List[&A]))
      (conversion.sortedness &s)
      (List.Law.sorted.union.sortedness _ _ (conversion.sortedness &s) (conversion.sortedness &t))
      &within).
Qed.

End size. (* Menge.Ordered.Law.union.size *)

End union. (* Menge.Ordered.Law.union *)

Module intersection. (* Menge.Ordered.Law.intersection *)

(* Menge.Ordered.Law.intersection.membership *)
Theorem membership
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (b : A) (s : T A) (t : T A),
      test.member b (intersection s t) = true
        \Biconditional test.member b s = true \Conjunction test.member b t = true.
Proof.
  intros A E R O b s t.
  let proof listed
    : (intersection &s &t) \into \List[&A]
      = List.sorted.intersection (&s \into Tree.Canonical &A \into \List[&A])
          (&t \into Tree.Canonical &A \into \List[&A])
    := construction_listing _ _.
  leibniz
    -> (symm (conversion.into.list.factorization &s)),
    -> (symm (conversion.into.list.factorization &t))
    in &listed.
  let proof m := conversion.membership &b (intersection &s &t).
  leibniz &listed in &m.
  let proof met
    := List.Law.sorted.intersection.membership (&s \into \List[&A]) (&t \into \List[&A]) &b
        (conversion.sortedness &s) (conversion.sortedness &t).
  let proof ms := conversion.membership &b &s.
  let proof mt := conversion.membership &b &t.
  divide et impera.
  - intro h.
    modus aequans &m, &h |- h1.
    modus aequans &met, &h1 |- both.
    match &both with | bs bt end.
    ipso ((modus aequans &ms, &bs) \conj (modus aequans &mt, &bt)).
  - intro h.
    match &h with | bs bt end.
    ipso
      (modus aequans &m,
        (modus aequans &met, ((modus aequans &ms, &bs) \conj (modus aequans &mt, &bt)))).
Qed.

(* Menge.Ordered.Law.intersection.infimum *)
Theorem infimum
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (s : T A) (t : T A) (u : T A),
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

Module left. (* Menge.Ordered.Law.intersection.left *)

Module distributivity. (* Menge.Ordered.Law.intersection.left.distributivity *)

Module over. (* Menge.Ordered.Law.intersection.left.distributivity.over *)

(* Menge.Ordered.Law.intersection.left.distributivity.over.union *)
Theorem union
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (s : T A) (t : T A) (u : T A),
      intersection s (union t u) = union (intersection s t) (intersection s u).
Proof.
  intros A E R O s t u.
  lemma same
    : \forall (a : &A),
        test.member a (intersection &s (union &t &u)) = true
        \Biconditional test.member a (union (intersection &s &t) (intersection &s &u)) = true.
  {
    intro a.
    divide et impera.
    - intro h.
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
    - intro h.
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
  }
  ipso (membership_extensionality _ _ &same).
Qed.

End over. (* Menge.Ordered.Law.intersection.left.distributivity.over *)

End distributivity. (* Menge.Ordered.Law.intersection.left.distributivity *)

End left. (* Menge.Ordered.Law.intersection.left *)

Module size. (* Menge.Ordered.Law.intersection.size *)

(* Menge.Ordered.Law.intersection.size.bound *)
Theorem bound
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (s : T A) (t : T A),
      \cardinality (intersection s t) <= \cardinality s.
Proof.
  intros A E R O s t.
  let proof listed
    : (intersection &s &t) \into \List[&A]
      = List.sorted.intersection (&s \into Tree.Canonical &A \into \List[&A])
          (&t \into Tree.Canonical &A \into \List[&A])
    := construction_listing _ _.
  leibniz
    -> (symm (conversion.into.list.factorization &s)),
    -> (symm (conversion.into.list.factorization &t))
    in &listed.
  leibniz?
    (conversion.size (intersection &s &t)),
    (conversion.size &s),
    &listed
    in |- *.
  lemma within
    : \forall (a : &A),
        a \in List.sorted.intersection (&s \into \List[&A]) (&t \into \List[&A])
        -> a \in (&s \into \List[&A]).
  {
    intros a h.
    modus aequans
      (List.Law.sorted.intersection.membership (&s \into \List[&A]) (&t \into \List[&A]) &a
        (conversion.sortedness &s) (conversion.sortedness &t)),
      &h
      |- both.
    match &both with | inside _ end.
    ipso &inside.
  }
  ipso
    (List.Law.sortedness.length.monotonicity (\precedes)
      Ordered.Law.order.strict.irreflexivity Ordered.Law.order.strict.transitivity
      (List.sorted.intersection (&s \into \List[&A]) (&t \into \List[&A]))
      (&s \into \List[&A])
      (List.Law.sorted.intersection.sortedness _ _
        (conversion.sortedness &s) (conversion.sortedness &t))
      (conversion.sortedness &s) &within).
Qed.

End size. (* Menge.Ordered.Law.intersection.size *)

End intersection. (* Menge.Ordered.Law.intersection *)

Module difference. (* Menge.Ordered.Law.difference *)

(* Menge.Ordered.Law.difference.membership *)
Theorem membership
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (b : A) (s : T A) (t : T A),
      test.member b (difference s t) = true
        \Biconditional test.member b s = true \Conjunction test.member b t = false.
Proof.
  intros A E R O b s t.
  let proof listed
    : (difference &s &t) \into \List[&A]
      = List.sorted.difference (&s \into Tree.Canonical &A \into \List[&A])
          (&t \into Tree.Canonical &A \into \List[&A])
    := construction_listing _ _.
  leibniz
    -> (symm (conversion.into.list.factorization &s)),
    -> (symm (conversion.into.list.factorization &t))
    in &listed.
  let proof m := conversion.membership &b (difference &s &t).
  leibniz &listed in &m.
  let proof left
    := List.Law.sorted.difference.membership (&s \into \List[&A]) (&t \into \List[&A]) &b
        (conversion.sortedness &s) (conversion.sortedness &t).
  let proof ms := conversion.membership &b &s.
  let proof mt := conversion.membership &b &t.
  divide et impera.
  - intro h.
    modus aequans &m, &h |- h1.
    modus aequans &left, &h1 |- both.
    match &both with | bs n end.
    lemma absent : test.member &b &t = false.
    {
      match (test.member &b &t) with | true | false end |- bt.
      - ex (&n (modus aequans (conversion.membership &b &t), &bt)) quodlibet.
      - quod idem est.
    }
    ipso ((modus aequans &ms, &bs) \conj &absent).
  - intro h.
    match &h with | bs bt end.
    lemma n : \neg (&b \in (&t \into \List[&A])).
    {
      intro inside.
      let proof found := modus aequans &mt, &inside.
      leibniz &bt in &found.
      ex &found quodlibet.
    }
    ipso (modus aequans &m, (modus aequans &left, ((modus aequans &ms, &bs) \conj &n))).
Qed.

End difference. (* Menge.Ordered.Law.difference *)

Module inclusion. (* Menge.Ordered.Law.inclusion *)

(* Menge.Ordered.Law.inclusion.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (s : T A) (t : T A),
      s \included_in t
      \Biconditional (\forall (a : A), test.member a s = true -> test.member a t = true).
Proof.
  intros A E R O s t.
  ipso (Biconditional.Law.reflexivity _).
Qed.

(* Menge.Ordered.Law.inclusion.reflection *)
Theorem reflection
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (s : T A) (t : T A),
      test.included s t = true
      \Biconditional (\forall (x : A), test.member x s = true -> test.member x t = true).
Proof.
  intros A E R O s t.
  let all := \fun (b : \Bool) (a : &A) . b \and (test.member a &t).
  lemma general
    : \forall (k : \List[&A]) (b0 : \Bool),
        List.fold.left &all b0 k = true
        \Biconditional b0 = true
          \Conjunction (\forall (x : &A), x \in k -> test.member x &t = true).
  {
    intro k.
    match &k with | Nil | Cons a (k' by IH) end by List.induction.
    - intro b0.
      simpl.
      divide et impera.
      + intro e.
        lemma none : \forall (x : &A), \Falsum -> test.member x &t = true.
        {
          quod est absurdum.
        }
        conj &e, &none.
      + intro h.
        match &h with | e _ end.
        ipso &e.
    - intro b0.
      lemma step
        : List.fold.left &all &b0 (&a :: &k') = List.fold.left &all (&all &b0 &a) &k'.
      {
        quod idem est.
      }
      leibniz &step in |- *.
      let proof i := &IH (&all &b0 &a).
      let proof both := Bool.Law.and.truth.specification &b0 (test.member &a &t).
      divide et impera.
      + intro h.
        modus aequans &i, &h |- h'.
        match &h' with | head rest end.
        modus aequans &both, &head |- parts.
        match &parts with | e ta end.
        lemma every : \forall (x : &A), x \in (&a :: &k') -> test.member x &t = true.
        {
          intros x m.
          leibniz (List.Law.membership.case.recurrence &x &a &k') in &m.
          match &m with | xa | mk end.
          - leibniz &xa in |- *.
            ipso &ta.
          - ipso (&rest &x &mk).
        }
        conj &e, &every.
      + intro h.
        match &h with | e every end.
        let proof ta := &every &a ((refl &a) \disj _).
        modus aequans &both, (&e \conj &ta) |- head.
        lemma rest : \forall (x : &A), x \in &k' -> test.member x &t = true.
        {
          intros x m.
          ipso (&every &x (_ \disj &m)).
        }
        ipso (modus aequans &i, (&head \conj &rest)).
  }
  unfold test.included, fold in |- *.
  let &all in |- *.
  let proof g := &general (&s \into \List[&A]) true.
  divide et impera.
  - intro h.
    modus aequans &g, &h |- h'.
    match &h' with | _ every end.
    intros x c.
    ipso (&every &x (modus aequans (conversion.membership &x &s), &c)).
  - intro h.
    lemma every
      : \forall (x : &A), x \in (&s \into \List[&A]) -> test.member x &t = true.
    {
      intros x m.
      ipso (&h &x (modus aequans (conversion.membership &x &s), &m)).
    }
    ipso (modus aequans &g, ((refl true) \conj &every)).
Qed.

(* Menge.Ordered.Law.inclusion.reflexivity *)
Theorem reflexivity
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (s : T A),
      s \included_in s.
Proof.
  intros A E R O s.
  ut supra.
Qed.

(* Menge.Ordered.Law.inclusion.transitivity *)
Theorem transitivity
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (s : T A) (t : T A) (u : T A),
      s \included_in t -> t \included_in u -> s \included_in u.
Proof.
  intros A E R O s t u st tu.
  intros a c.
  ipso (&tu &a (&st &a &c)).
Qed.

(* Two sets included in each other are the same set. *)
(* Menge.Ordered.Law.inclusion.antisymmetry *)
Theorem antisymmetry
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (s : T A) (t : T A),
      s \included_in t -> t \included_in s -> s = t.
Proof.
  intros A E R O s t st ts.
  lemma same : \forall (a : &A), test.member a &s = true \Biconditional test.member a &t = true.
  {
    intro a.
    ipso ((&st &a) \iff (&ts &a)).
  }
  ipso (membership_extensionality &s &t &same).
Qed.

(* Menge.Ordered.Law.inclusion.bottom *)
Theorem bottom
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (s : T A),
      \empty \included_in s.
Proof.
  intros A E R O s.
  intros a c.
  leibniz (empty.membership &a) in &c.
  ex &c quodlibet.
Qed.

End inclusion. (* Menge.Ordered.Law.inclusion *)

Module equality. (* Menge.Ordered.Law.equality *)

(* Menge.Ordered.Law.equality.reflection *)
Theorem reflection
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (s : T A) (t : T A),
      equal_to s t = true \Biconditional s = t.
Proof.
  intros A E R O s t.
  lemma forward : equal_to &s &t = true -> &s = &t.
  {
    intro e.
    unfold equal_to in &e.
    modus aequans (Comparable.Law.equality.reflection _ _), &e |- same.
    let proof listed := congru (\into \List[&A]), &same.
    leibniz
      -> (symm (conversion.into.list.factorization &s)),
      -> (symm (conversion.into.list.factorization &t))
      in &listed.
    ipso (extensionality &s &t &listed).
  }
  lemma backward : &s = &t -> equal_to &s &t = true.
  {
    intro e.
    match &e with end.
    unfold equal_to in |- *.
    ipso (modus aequans (Comparable.Law.equality.reflection _ _), (refl (&s \into Tree.Canonical &A))).
  }
  ipso (&forward \iff &backward).
Qed.

End equality. (* Menge.Ordered.Law.equality *)

Module order. (* Menge.Ordered.Law.order *)

Module strict. (* Menge.Ordered.Law.order.strict *)

(* Menge.Ordered.Law.order.strict.reflection *)
Theorem reflection
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (s : T A) (t : T A),
      precedes s t = true \Biconditional Precedes s t.
Proof.
  intros A E R O s t.
  ipso (List.Law.order.strict.reflection (&s \into \List[&A]) (&t \into \List[&A])).
Qed.

(* Menge.Ordered.Law.order.strict.irreflexivity *)
Theorem irreflexivity
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (s : T A),
      \neg (Precedes s s).
Proof.
  intros A E R O s.
  ipso (List.Law.order.strict.irreflexivity (&s \into \List[&A])).
Qed.

(* Menge.Ordered.Law.order.strict.transitivity *)
Theorem transitivity
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (s : T A) (t : T A) (u : T A),
      Precedes s t -> Precedes t u -> Precedes s u.
Proof.
  intros A E R O s t u.
  ipso (List.Law.order.strict.transitivity _ _ _).
Qed.

(* Menge.Ordered.Law.order.strict.trichotomy *)
Theorem trichotomy
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (s : T A) (t : T A),
      Precedes s t \Disjunction s = t \Disjunction Precedes t s.
Proof.
  intros A E R O s t.
  let proof cases := List.Law.order.strict.trichotomy (&s \into \List[&A]) (&t \into \List[&A]).
  match &cases with | st | rest end.
  - ipso (&st \disj _).
  - match &rest with | e | ts end.
    + ipso (_ \disj ((extensionality &s &t &e) \disj _)).
    + ipso (_ \disj (_ \disj &ts)).
Qed.

End strict. (* Menge.Ordered.Law.order.strict *)

End order. (* Menge.Ordered.Law.order *)

Module iteration. (* Menge.Ordered.Law.iteration *)

(* Menge.Ordered.Law.iteration.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (s : T A),
      List.collect (Iterable.seed s) = s \into \List[A].
Proof.
  intros A E R O s.
  ipso (List.Law.collection.identity (&s \into \List[&A])).
Qed.

End iteration. (* Menge.Ordered.Law.iteration *)

End Law. (* Menge.Ordered.Law *)

End Ordered. (* Menge.Ordered *)

#[export]
Abbreviation Ordered := Ordered.T.

End Menge. (* Menge *)

Export (notations) Menge.Ordered.

#[export]
Existing Instance Menge.Ordered.Menge_Ordered_into_tree_canonical.

#[export]
Existing Instance Menge.Ordered.Menge_Ordered_into_list.

#[export]
Existing Instance Menge.Ordered.List_into_menge_ordered.

#[export]
Existing Instance Menge.Ordered.Menge_Ordered_iterable.

#[export]
Existing Instance Menge.Ordered.Menge_Ordered_sized.

#[export]
Existing Instance Menge.Ordered.Menge_Ordered_inclusion.

#[export]
Existing Instance Menge.Ordered.Menge_Ordered_emptiable.

(* Two sets are equal when they hold the same elements, which [==] decides. *)
#[export]
Instance Menge_Ordered_comparable
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      Comparable (Menge.Ordered A) :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Setoid.Decidable.equal_to := @Menge.Ordered.equal_to A E R O
      ; Setoid.Decidable.reflection := @Menge.Ordered.Law.equality.reflection A E R O |}).

#[export]
Instance Menge_Ordered_hash
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} {X : Hash A},
      Hash (Menge.Ordered A) :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) (X : Hash A) .
    ({| Hash.absorb :=
          \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) .
            Menge.Ordered.hash.absorb |}).

(* Sets are ordered lexicographically by their elements in increasing order. *)
#[export]
Instance Menge_Ordered_ordered
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      Ordered (@Menge.Ordered.Precedes A E R O) :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Ordered.precedes      := @Menge.Ordered.precedes A E R O
      ; Ordered.reflection    := Menge.Ordered.Law.order.strict.reflection
      ; Ordered.irreflexivity := Menge.Ordered.Law.order.strict.irreflexivity
      ; Ordered.transitivity  := Menge.Ordered.Law.order.strict.transitivity
      ; Ordered.trichotomy    := Menge.Ordered.Law.order.strict.trichotomy |}).

#[export]
Existing Instance Menge.Ordered.Menge_Ordered_container.

#[export]
Instance Menge_Ordered_included_partial_order
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      Order.Partial ((\included_in) : Menge.Ordered A -> Menge.Ordered A -> \Prop) :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Order.Partial.pre_order :=
          {| Order.Pre.reflexivity :=
              {| Reflexive.reflexivity := Menge.Ordered.Law.inclusion.reflexivity |}
          ; Order.Pre.transitivity :=
              {| Transitive.transitivity := Menge.Ordered.Law.inclusion.transitivity |} |}
      ; Order.Partial.antisymmetry :=
          {| Antisymmetric.antisymmetry := Menge.Ordered.Law.inclusion.antisymmetry |} |}).

(* Under inclusion, [intersection] is the greatest lower bound and [union] the least upper
 * bound.
 *)
#[export]
Instance Menge_Ordered_intersection_union_lattice
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      Lattice ((\included_in) : Menge.Ordered A -> Menge.Ordered A -> \Prop)
        (@Menge.Ordered.intersection A E R O) (@Menge.Ordered.union A E R O) :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Lattice.pre_order :=
          {| Order.Pre.reflexivity :=
              {| Reflexive.reflexivity := Menge.Ordered.Law.inclusion.reflexivity |}
          ; Order.Pre.transitivity :=
              {| Transitive.transitivity := Menge.Ordered.Law.inclusion.transitivity |} |}
      ; Lattice.infimum := Menge.Ordered.Law.intersection.infimum
      ; Lattice.supremum := Menge.Ordered.Law.union.supremum |}).

(* The empty set is included in every set. *)
#[export]
Instance Menge_Ordered_intersection_union_bounded_below_lattice
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      Lattice.Bounded.Below ((\included_in) : Menge.Ordered A -> Menge.Ordered A -> \Prop)
        (@Menge.Ordered.intersection A E R O) (@Menge.Ordered.union A E R O)
        \empty :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Lattice.Bounded.Below.lattice := Menge_Ordered_intersection_union_lattice
      ; Lattice.Bounded.Below.bottom := Menge.Ordered.Law.inclusion.bottom |}).

#[export]
Instance Menge_Ordered_intersection_union_distributive_lattice
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      Lattice.Distributive ((\included_in) : Menge.Ordered A -> Menge.Ordered A -> \Prop)
        (@Menge.Ordered.intersection A E R O) (@Menge.Ordered.union A E R O) :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Lattice.Distributive.lattice := Menge_Ordered_intersection_union_lattice
      ; Lattice.Distributive.distributivity :=
          \fun (s : Menge.Ordered A) (t : Menge.Ordered A) (u : Menge.Ordered A) .
            Identity.Leibniz
              (Lattice.EquivalentTo (Menge.Ordered.intersection s (Menge.Ordered.union t u)))
              (Menge.Ordered.Law.intersection.left.distributivity.over.union s t u)
              (Lattice.Law.equivalence.reflexivity _) |}).
