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
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Collection.Map.Avl.
From Principia Require Import Types.Collection.Map.Avl.Annotated.
From Principia Require Import Types.Derived.Support.
From Principia Require Import Types.Former.Assert.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat.Fast.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Number.Nat0.Fast.
From Principia Require Import Types.Typeclass.Add.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Container.
From Principia Require Import Types.Typeclass.Emptiable.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Inclusion.
From Principia Require Import Types.Typeclass.Increment.
From Principia Require Import Types.Typeclass.Into.
From Principia Require Import Types.Typeclass.Iterable.
From Principia Require Import Types.Typeclass.Monad.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Setoid.
From Principia Require Import Types.Typeclass.Sized.

#[local]
Unset Elimination Schemes.

Module Multiset. (* Multiset *)

(* Multisets of ordered elements, where two multisets with the same counts may still differ as
 * values.
 *)
Module Avl. (* Multiset.Avl *)

(* How many times an element occurs, never zero; [T]'s ctor holds it, so it stands first. *)
#[local]
Abbreviation Multiplicity := \Nat.Fast (only parsing).

(* Multiset.Avl.T *)
Inductive T (A : \Universe) {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} : \Universe :=
  | introduction : Map.Avl A Multiplicity -> T A.

#[global]
Arguments introduction {A} {E} {R} {O} m.

#[export]
Abbreviation Avl := T.

(* A goal shows [Multiset.Avl A], which it would otherwise print as [Multiset.Avl.T A]. *)
#[global]
Notation "'Multiset.Avl' A" := (T A) (only printing, at level 10, A at level 9).

#[global]
Bind Scope principia_multiset_avl_scope with Multiset.Avl.T.

#[local]
Open Scope principia_nat0_fast_scope.
#[local]
Open Scope principia_list_scope.

(* The multiset with no element. *)
(* Multiset.Avl.empty *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *   Ordered R -> Multiset.Avl A]
 *)
Definition empty := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} .
  @Multiset.Avl.introduction A E R O \empty.

(* The empty multiset. *)
#[global]
Notation "{}" := (@Emptiable.empty (T _) _)
  : principia_multiset_avl_scope.

#[export]
Instance Multiset_Avl_emptiable
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop}
      {O : Ordered R}, Emptiable (Avl A) :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Emptiable.empty := @Multiset.Avl.empty A E R O |}).

(* How many times [a] occurs in [x]. *)
(* Multiset.Avl.count *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *   Ordered R -> A -> Multiset.Avl A -> \Nat0.Fast]
 *)
Definition count
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (a : A)
      (x : Avl A) .
  match x with
  | Multiset.Avl.introduction m =>
      match Map.Avl.find a m with
      | None   => 0
      | Some n => (n \into \Nat0.Fast)
      end
  end.

(* The multiset that holds [a] once. *)
(* Multiset.Avl.singleton *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *   Ordered R -> A -> Multiset.Avl A]
 *)
Definition singleton
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (a : A) .
  Multiset.Avl.introduction (Map.Avl.insert (a \product Nat.Fast.Unity) \empty).

(* One occurrence more of [a]. *)
(* Multiset.Avl.insert *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *   Ordered R -> A -> Multiset.Avl A -> Multiset.Avl A]
 *)
Definition insert
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (a : A)
      (x : Avl A) .
  match x with
  | Multiset.Avl.introduction m =>
      Multiset.Avl.introduction (Map.Avl.insert (a \product (Nat0.Fast.successor (count a x))) m)
  end.

(* One occurrence fewer of [a], and none still where [a] has none. *)
(* Multiset.Avl.remove *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *   Ordered R -> A -> Multiset.Avl A -> Multiset.Avl A]
 *)
Definition remove
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (a : A)
      (x : Avl A) .
  match x with
  | Multiset.Avl.introduction m =>
      match Nat0.Fast.decrement.saturating (count a x) with
      | Nat0.Fast.Zero       => Multiset.Avl.introduction (Map.Avl.remove a m)
      | Nat0.Fast.Positive n => Multiset.Avl.introduction (Map.Avl.insert (a \product n) m)
      end
  end.

(* The number of elements, each counted as often as it occurs. *)
(* Multiset.Avl.size *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *   Ordered R -> Multiset.Avl A -> \Nat0.Fast]
 *)
Definition size
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (x : Avl A) .
  match x with
  | Multiset.Avl.introduction m =>
      Map.Avl.Annotated.sum (\add) 0 (Map.Avl.map (\into \Nat0.Fast) m)
  end.

#[export]
Instance Multiset_Avl_sized
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop}
      {O : Ordered R}, Sized (Avl A) :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Sized.cardinality := @size A E R O |}).

(* Each element as often as in [x] and [y] together. *)
(* Multiset.Avl.union *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *   Ordered R -> Multiset.Avl A -> Multiset.Avl A -> Multiset.Avl A]
 *)
Definition union
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (x : Avl A)
      (y : Avl A) .
  match x, y with
  | Multiset.Avl.introduction m1, Multiset.Avl.introduction m2 =>
      Multiset.Avl.introduction (Map.Avl.union (\add) m1 m2)
  end.

(* Each element as often as in [x] or in [y], whichever is less. *)
(* Multiset.Avl.intersection *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *   Ordered R -> Multiset.Avl A -> Multiset.Avl A -> Multiset.Avl A]
 *)
Definition intersection
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (x : Avl A)
      (y : Avl A) .
  match x, y with
  | Multiset.Avl.introduction m1, Multiset.Avl.introduction m2 =>
      Multiset.Avl.introduction (Map.Avl.intersection (\min) m1 m2)
  end.

(* Each element as often as in [x] or in [y], whichever is more. *)
(* Multiset.Avl.supremum *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *   Ordered R -> Multiset.Avl A -> Multiset.Avl A -> Multiset.Avl A]
 *)
Definition supremum
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (x : Avl A)
      (y : Avl A) .
  match x, y with
  | Multiset.Avl.introduction m1, Multiset.Avl.introduction m2 =>
      Multiset.Avl.introduction (Map.Avl.union (\max) m1 m2)
  end.

(* Each count of [x] less the count in [y], down to zero at most. *)
(* Multiset.Avl.difference *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *   Ordered R -> Multiset.Avl A -> Multiset.Avl A -> Multiset.Avl A]
 *)
Definition difference
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (x : Avl A)
      (y : Avl A) .
  match x with
  | Multiset.Avl.introduction m =>
      Multiset.Avl.introduction
        (Map.Avl.fold
          (\fun (acc : Map.Avl A Multiplicity) (k : A) (n : Multiplicity) .
            match Nat0.Fast.sub.saturating (n \into \Nat0.Fast) (count k y) with
            | Nat0.Fast.Zero       => acc
            | Nat0.Fast.Positive d => Map.Avl.insert (k \product d) acc
            end)
          \empty m)
  end.

(* Every element occurs in [x] at most as often as in [y]. *)
#[export]
Instance Multiset_Avl_inclusion
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      Inclusion (Avl A) :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Inclusion.IncludedIn :=
          \fun (x : Avl A) (y : Avl A) .
            \forall (a : A), count a x <= count a y |}).

(* [a] occurs in [x] at least once. *)
(* Multiset.Avl.Contains *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *   Ordered R -> A -> Multiset.Avl A -> \Prop]
 *)
Definition Contains
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (a : A)
      (x : Avl A) .
  \neg (count a x = 0).

(* Every element occurs in [x] as often as in [y]. *)
(* Multiset.Avl.EquivalentTo *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *   Ordered R -> Multiset.Avl A -> Multiset.Avl A -> \Prop]
 *)
Definition EquivalentTo
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (x : Avl A)
      (y : Avl A) .
  \forall (a : A), count a x = count a y.

(* Whether every element occurs in [x] as often as in [y]. *)
(* Multiset.Avl.equal_to *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *   Ordered R -> Multiset.Avl A -> Multiset.Avl A -> \Bool]
 *)
Definition equal_to
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (x : Avl A)
      (y : Avl A) .
  match x, y with
  | Multiset.Avl.introduction m1, Multiset.Avl.introduction m2 => Map.Avl.equal_to m1 m2
  end.

Module test. (* Multiset.Avl.test *)

(* Whether [a] occurs in [x] at least once. *)
(* Multiset.Avl.test.member *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *   Ordered R -> A -> Multiset.Avl A -> \Bool]
 *)
Definition member
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (a : A)
      (x : Avl A) .
  Support.test 0 (count a x).

(* [x] is a submultiset of [y] when nothing of [x] is left after [y] is taken away. *)
(* Multiset.Avl.test.included *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *   Ordered R -> Multiset.Avl A -> Multiset.Avl A -> \Bool]
 *)
Definition included
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (x : Avl A)
      (y : Avl A) .
  equal_to (difference x y) \empty.

End test. (* Multiset.Avl.test *)

(* Each element of [x] once. *)
(* Multiset.Avl.distinct *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *   Ordered R -> Multiset.Avl A -> Multiset.Avl A]
 *)
Definition distinct
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (x : Avl A) .
  match x with
  | Multiset.Avl.introduction m =>
      Multiset.Avl.introduction (Map.Avl.map ((\left) Nat.Fast.Unity) m)
  end.

(* The occurrences of the elements [p] accepts. *)
(* Multiset.Avl.filter *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *   Ordered R -> (A -> \Bool) -> Multiset.Avl A -> Multiset.Avl A]
 *)
Definition filter
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (p : A -> \Bool) (x : Avl A) .
  match x with
  | Multiset.Avl.introduction m =>
      Multiset.Avl.introduction (Map.Avl.filter (\fun (k : A) (_ : Multiplicity) . p k) m)
  end.

(* Each element as many times as it occurs, the elements in their order. *)
#[export]
Instance Multiset_Avl_into_list
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      Avl A \Into \List[A] :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Into.into :=
        \fun (x : Avl A) .
          match x with
          | Multiset.Avl.introduction m =>
              (m \into \List[A \Product Multiplicity])
                \bind (\fun (p : A \Product Multiplicity) .
                        List.replicate ((\pi_2 p) \into \Nat0.Fast) (\pi_1 p))
          end |}).

(* Each element of [l] inserted in turn. *)
#[export]
Instance List_into_multiset_avl
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      \List[A] \Into Avl A :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Into.into :=
        \fun (l : \List[A]) .
          List.fold.left (\swap insert) \empty l |}).

(* The multiset of the elements written, each as often as it is written: [{ 1, 1, 2 }] holds
 * [1] twice.
 *)
#[global]
Notation "{ x , .. , y }" :=
  ((List.Cons x .. (List.Cons y List.Nil) ..) \into Avl _)
  : principia_multiset_avl_scope.

(* A multiset walks as the list of its elements, each as many times as it occurs. *)
#[export]
Instance Multiset_Avl_iterable
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop}
      {O : Ordered R}, Iterable (Avl A) A :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Iterable.State := \List[A]
      ; Iterable.seed := \fun (x : Avl A) . x \into \List[A]
      ; Iterable.iterator :=
          {| Iterator.next := \fun (l : \List[A]) . List.pop l ; Iterator.wf := List.wf |} |}).

Module Law. (* Multiset.Avl.Law *)

(* Multiset.Avl.Law.count_annotation *)
#[local]
Lemma count_annotation
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (m : Map.Avl A Multiplicity) (u : A),
      count u (Multiset.Avl.introduction m)
      = Map.Avl.Annotated.annotation 0 u (Map.Avl.map (\into \Nat0.Fast) m).
Proof.
  intros A E R O m u.
  unfold count, Map.Avl.Annotated.annotation in |- *.
  leibniz (Map.Avl.Law.mapping.search (\into \Nat0.Fast) &u &m) in |- *.
  match (Map.Avl.find &u &m) with | | n end; quod idem est.
Qed.

(* Multiset.Avl.Law.count_insertion *)
#[local]
Lemma count_insertion
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (n : Multiplicity) (m : Map.Avl A Multiplicity) (u : A),
      count u (Multiset.Avl.introduction (Map.Avl.insert (a \product n) m))
      = Support.iverson (count u (Multiset.Avl.introduction m)) (n \into \Nat0.Fast) (a == u).
Proof.
  intros A E R O a n m u.
  unfold count in |- *.
  match (&a == &u) with | true | false end |- c.
  - let proof e := modus aequans (Setoid.Decidable.reflection &a &u), &c.
    leibniz &e in |- *.
    leibniz (Map.Avl.Law.insertion.retrieval &u &n &m) in |- *.
    quod idem est.
  - let proof d := modus aequans (Setoid.Decidable.Law.equality.refutation &a &u), &c.
    leibniz
      (Map.Avl.Law.insertion.independence &u &a &n &m
        (&d \compose Identity.symmetry))
      in |- *.
    quod idem est.
Qed.

(* Multiset.Avl.Law.count_removal *)
#[local]
Lemma count_removal
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (m : Map.Avl A Multiplicity) (u : A),
      count u (Multiset.Avl.introduction (Map.Avl.remove a m))
      = Support.iverson (count u (Multiset.Avl.introduction m)) 0 (a == u).
Proof.
  intros A E R O a m u.
  unfold count in |- *.
  match (&a == &u) with | true | false end |- c.
  - let proof e := modus aequans (Setoid.Decidable.reflection &a &u), &c.
    leibniz &e in |- *.
    leibniz (Map.Avl.Law.removal.absence &u &m) in |- *.
    quod idem est.
  - let proof d := modus aequans (Setoid.Decidable.Law.equality.refutation &a &u), &c.
    leibniz
      (Map.Avl.Law.removal.independence &u &a &m
        (&d \compose Identity.symmetry))
      in |- *.
    quod idem est.
Qed.

(* Multiset.Avl.Law.count_retrieval *)
#[local]
Lemma count_retrieval
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (m1 : Map.Avl A Multiplicity) (m2 : Map.Avl A Multiplicity) (u : A),
      Map.Avl.find u m1 = Map.Avl.find u m2 ->
      count u (Multiset.Avl.introduction m1) = count u (Multiset.Avl.introduction m2).
Proof.
  intros A E R O m1 m2 u h.
  unfold count in |- *.
  leibniz &h in |- *.
  quod idem est.
Qed.

(* A fold whose step leaves the value at [u] alone at every other key keeps that value when no
 * pair of [l] has the key [u].
 *)
(* Multiset.Avl.Law.fold_absence *)
#[local]
Lemma fold_absence
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      {V : \Universe} {W : \Universe} (f : Map.Avl A W -> A -> V -> Map.Avl A W) (u : A)
      (l : \List[A \Product V]) (acc : Map.Avl A W),
      (\forall (b : Map.Avl A W) (k : A) (v : V),
        \neg (k = u) -> Map.Avl.find u (f b k v) = Map.Avl.find u b) ->
      (\forall (p : A \Product V), p \in l -> \neg (\pi_1 p = u)) ->
      Map.Avl.find u
        (List.fold.left (\fun (b : Map.Avl A W) (p : A \Product V) . f b (\pi_1 p) (\pi_2 p)) acc l)
      = Map.Avl.find u acc.
Proof.
  intros A E R O V W f u l.
  match &l with | | q l' by IH end by List.induction.
  - intros acc elsewhere absent.
    quod idem est.
  - intros acc elsewhere absent.
    lemma k : \neg (\pi_1 &q = &u).
    {
      ipso (&absent &q (Identity.reflexivity &q \disj _)).
    }
    lemma rest : \forall (p : &A \Product &V), p \in &l' -> \neg (\pi_1 p = &u).
    {
      intros p c.
      ipso (&absent p (_ \disj &c)).
    }
    ipso
      (Identity.transitivity
        (&IH (&f &acc (\pi_1 &q) (\pi_2 &q)) &elsewhere &rest)
        (&elsewhere &acc (\pi_1 &q) (\pi_2 &q) &k)).
Qed.

(* A fold over pairs in increasing order of their keys leaves at [u] what the step at the pair
 * of [u] leaves, when the step reads nothing at [u] but the value there and leaves the value at
 * [u] alone at every other key.
 *)
(* Multiset.Avl.Law.fold_presence *)
#[local]
Lemma fold_presence
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      {V : \Universe} {W : \Universe} (f : Map.Avl A W -> A -> V -> Map.Avl A W) (u : A) (v : V)
      (l : \List[A \Product V]) (acc : Map.Avl A W),
      (\forall (b : Map.Avl A W) (k : A) (w : V),
        \neg (k = u) -> Map.Avl.find u (f b k w) = Map.Avl.find u b) ->
      (\forall (b : Map.Avl A W) (b' : Map.Avl A W) (w : V),
        Map.Avl.find u b = Map.Avl.find u b' ->
        Map.Avl.find u (f b u w) = Map.Avl.find u (f b' u w)) ->
      List.Sorted
        (\fun (p : A \Product V) (q : A \Product V) . ((\pi_1 p) \precedes (\pi_1 q))) l ->
      (u \product v) \in l ->
      Map.Avl.find u
        (List.fold.left (\fun (b : Map.Avl A W) (p : A \Product V) . f b (\pi_1 p) (\pi_2 p)) acc l)
      = Map.Avl.find u (f acc u v).
Proof.
  intros A E R O V W f u v l.
  match &l with | | q l' by IH end by List.induction.
  - quod est absurdum.
  - intros acc elsewhere here s c.
    simpl &s.
    match &s with | head sorted end.
    leibniz (List.Law.membership.case.recurrence (&u \product &v) &q &l') in &c.
    match &c with | e | c' end.
    + leibniz (symm &e) in &head |- *.
      lemma rest : \forall (p : &A \Product &V), p \in &l' -> \neg (\pi_1 p = &u).
      {
        intros p cp d.
        let proof up := List.Law.quantification.all.forward.specification &head p &cp.
        let proof lp := modus aequans (Ordered.reflection &u (\pi_1 p)), &up.
        leibniz &d in &lp.
        ex (Ordered.irreflexivity &u &lp) quodlibet.
      }
      ipso (fold_absence &f &u &l' (&f &acc &u &v) &elsewhere &rest).
    + let proof hq
        := List.Law.quantification.all.forward.specification &head (&u \product &v) &c'.
      lemma k : \neg (\pi_1 &q = &u).
      {
        intro d.
        let proof lq := modus aequans (Ordered.reflection (\pi_1 &q) &u), &hq.
        leibniz &d in &lq.
        ex (Ordered.irreflexivity &u &lq) quodlibet.
      }
      ipso
        (Identity.transitivity
          (&IH (&f &acc (\pi_1 &q) (\pi_2 &q)) &elsewhere &here &sorted &c')
          (&here (&f &acc (\pi_1 &q) (\pi_2 &q)) &acc &v
            (&elsewhere &acc (\pi_1 &q) (\pi_2 &q) &k))).
Qed.

Module empty. (* Multiset.Avl.Law.empty *)

(* Multiset.Avl.Law.empty.counting *)
Theorem counting
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (u : A), count u \empty = 0.
Proof.
  intros A E R O u.
  quod idem est.
Qed.

(* Multiset.Avl.Law.empty.size *)
Theorem size
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop}
      {O : Ordered R}, \cardinality ((\empty : T A)) = 0.
Proof.
  intros A E R O.
  quod idem est.
Qed.

End empty. (* Multiset.Avl.Law.empty *)

Module singleton. (* Multiset.Avl.Law.singleton *)

(* Multiset.Avl.Law.singleton.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (u : A),
      count u (singleton a) = Support.iverson 0 1 (a == u).
Proof.
  intros A E R O a u.
  unfold singleton in |- *.
  leibniz (count_insertion &a Nat.Fast.Unity \empty &u) in |- *.
  quod idem est.
Qed.

End singleton. (* Multiset.Avl.Law.singleton *)

Module insertion. (* Multiset.Avl.Law.insertion *)

(* Multiset.Avl.Law.insertion.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (x : Avl A) (u : A),
      count u (insert a x) = count u x \add Support.iverson 0 1 (a == u).
Proof.
  intros A E R O a x u.
  match &x with | introduction m end.
  let proof i
    : insert &a (Multiset.Avl.introduction &m)
      = Multiset.Avl.introduction
          (Map.Avl.insert
            (&a \product (Nat0.Fast.successor (count &a (Multiset.Avl.introduction &m)))) &m)
    := Identity.reflexivity _.
  leibniz &i in |- *.
  leibniz
    (count_insertion &a (Nat0.Fast.successor (count &a (Multiset.Avl.introduction &m))) &m &u)
    in |- *.
  match (&a == &u) with | true | false end |- c.
  - modus aequans (Setoid.Decidable.reflection &a &u), &c |- d.
    leibniz &d in |- *.
    unfold Support.iverson in |- *.
    lemma succession
      : \forall (k : \Nat0.Fast), (Nat0.Fast.successor k) \into \Nat0.Fast = k \add 1.
    {
      intro k.
      lemma s : (Nat0.Fast.successor &k) \into \Nat0.Fast = (\increment &k).
      {
        match &k with | | p end; quod idem est.
      }
      leibniz &s in |- *.
      mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
      let n := (&k \into \Nat0) in |- *.
      leibniz
        -> (Nat0.Law.incrementation.specification &n),
        -> (Nat0.Law.addition.commutativity 1%n0 &n)
        in |- *.
      quod idem est.
    }
    ipso (&succession (count &u (Multiset.Avl.introduction &m))).
  - unfold Support.iverson in |- *.
    match (Nat0.Fast.Law.addition.identity (count &u (Multiset.Avl.introduction &m))) with
    | _ r
    end.
    ipso &r.
Qed.

(* Multiset.Avl.Law.insertion.congruence *)
Theorem congruence
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (x : Avl A) (x' : Avl A),
      EquivalentTo x x' -> EquivalentTo (insert a x) (insert a x').
Proof.
  intros A E R O a x x' h.
  unfold EquivalentTo in &h |- *.
  intro u.
  leibniz
    -> (insertion.specification &a &x &u),
    -> (insertion.specification &a &x' &u),
    -> (&h &u)
    in |- *.
  quod idem est.
Qed.

End insertion. (* Multiset.Avl.Law.insertion *)

Module removal. (* Multiset.Avl.Law.removal *)

(* Multiset.Avl.Law.removal.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (x : Avl A) (u : A),
      count u (remove a x) = Nat0.Fast.sub.saturating (count u x) (Support.iverson 0 1 (a == u)).
Proof.
  intros A E R O a x u.
  match &x with | introduction m end.
  unfold remove in |- *.
  match (Nat0.Fast.decrement.saturating (count &a (Multiset.Avl.introduction &m))) with
  | | n
  end |- e.
  - leibniz (count_removal &a &m &u) in |- *.
    match (&a == &u) with | true | false end |- c.
    + modus aequans (Setoid.Decidable.reflection &a &u), &c |- d.
      leibniz &d in &e.
      unfold Nat0.Fast.decrement.saturating in &e.
      ipso &e.
    + unfold Support.iverson in |- *.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
      ipso
        (Nat0.Law.subtraction.saturating.right.identity
          ((count &u (Multiset.Avl.introduction &m)) \into \Nat0)).
  - leibniz (count_insertion &a &n &m &u) in |- *.
    match (&a == &u) with | true | false end |- c.
    + modus aequans (Setoid.Decidable.reflection &a &u), &c |- d.
      leibniz &d in &e.
      unfold Nat0.Fast.decrement.saturating in &e.
      ipso &e.
    + unfold Support.iverson in |- *.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
      ipso
        (Nat0.Law.subtraction.saturating.right.identity
          ((count &u (Multiset.Avl.introduction &m)) \into \Nat0)).
Qed.

(* Multiset.Avl.Law.removal.congruence *)
Theorem congruence
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (x : Avl A) (x' : Avl A),
      EquivalentTo x x' -> EquivalentTo (remove a x) (remove a x').
Proof.
  intros A E R O a x x' h.
  unfold EquivalentTo in &h |- *.
  intro u.
  leibniz
    -> (removal.specification &a &x &u),
    -> (removal.specification &a &x' &u),
    -> (&h &u)
    in |- *.
  quod idem est.
Qed.

End removal. (* Multiset.Avl.Law.removal *)

Module union. (* Multiset.Avl.Law.union *)

(* Multiset.Avl.Law.union.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : Avl A) (y : Avl A) (u : A),
      count u (union x y) = count u x \add count u y.
Proof.
  intros A E R O x y u.
  match &x with | introduction m1 end.
  match &y with | introduction m2 end.
  unfold union, count in |- *.
  leibniz (Map.Avl.Law.union.retrieval (\add) &u &m1 &m2) in |- *.
  match (Map.Avl.find &u &m1) with | | a end;
    match (Map.Avl.find &u &m2) with | | b end;
    quod idem est.
Qed.

(* Multiset.Avl.Law.union.congruence *)
Theorem congruence
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : Avl A) (x' : Avl A) (y : Avl A) (y' : Avl A),
      EquivalentTo x x' -> EquivalentTo y y' -> EquivalentTo (union x y) (union x' y').
Proof.
  intros A E R O x x' y y' hx hy.
  unfold EquivalentTo in &hx, &hy |- *.
  intro u.
  leibniz
    -> (union.specification &x &y &u),
    -> (union.specification &x' &y' &u),
    -> (&hx &u),
    -> (&hy &u)
    in |- *.
  quod idem est.
Qed.

End union. (* Multiset.Avl.Law.union *)

Module intersection. (* Multiset.Avl.Law.intersection *)

(* Multiset.Avl.Law.intersection.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : Avl A) (y : Avl A) (u : A),
      count u (intersection x y) = \min (count u x) (count u y).
Proof.
  intros A E R O x y u.
  match &x with | introduction m1 end.
  match &y with | introduction m2 end.
  unfold intersection, count in |- *.
  leibniz (Map.Avl.Law.intersection.retrieval (\min) &u &m1 &m2) in |- *.
  match (Map.Avl.find &u &m1) with | | a end;
    match (Map.Avl.find &u &m2) with | | b end;
    try? [quod idem est].
  lemma k
    : (\min &a &b) \into \Nat0.Fast = \min (&a \into \Nat0.Fast) (&b \into \Nat0.Fast).
  {
    let proof p
      : ((&b \into \Nat0.Fast) \precedes (&a \into \Nat0.Fast)) = (&b \precedes &a)
      := Identity.reflexivity _.
    unfold (\min) in |- *.
    leibniz &p in |- *.
    match (&b \precedes &a) with | true | false end; quod idem est.
  }
  ipso &k.
Qed.

(* Multiset.Avl.Law.intersection.congruence *)
Theorem congruence
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : Avl A) (x' : Avl A) (y : Avl A) (y' : Avl A),
      EquivalentTo x x' -> EquivalentTo y y'
      -> EquivalentTo (intersection x y) (intersection x' y').
Proof.
  intros A E R O x x' y y' hx hy.
  unfold EquivalentTo in &hx, &hy |- *.
  intro u.
  leibniz
    -> (intersection.specification &x &y &u),
    -> (intersection.specification &x' &y' &u),
    -> (&hx &u),
    -> (&hy &u)
    in |- *.
  quod idem est.
Qed.

(* Multiset.Avl.Law.intersection.infimum *)
Theorem infimum
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : Avl A) (y : Avl A) (z : Avl A),
      z \included_in intersection x y
      \Biconditional (z \included_in x \Conjunction z \included_in y).
Proof.
  intros A E R O x y z.
  divide et impera.
  - intro h.
    divide et impera.
    + intro u.
      let proof b := &h &u.
      leibniz (intersection.specification &x &y &u) in &b.
      ipso
        (Closure.Reflexive.Law.transitivity _ _ _ &b
          (Ordered.Law.minimum.left.projection (count &u &x) (count &u &y))).
    + intro u.
      let proof b := &h &u.
      leibniz (intersection.specification &x &y &u) in &b.
      ipso
        (Closure.Reflexive.Law.transitivity _ _ _ &b
          (Ordered.Law.minimum.right.projection (count &u &x) (count &u &y))).
  - intro h.
    match &h with | zx zy end.
    intro u.
    leibniz (intersection.specification &x &y &u) in |- *.
    ipso
      (Ordered.Law.minimum.universality (count &u &z) (count &u &x) (count &u &y) (&zx &u)
        (&zy &u)).
Qed.

End intersection. (* Multiset.Avl.Law.intersection *)

Module supremum. (* Multiset.Avl.Law.supremum *)

(* Multiset.Avl.Law.supremum.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : Avl A) (y : Avl A) (u : A),
      count u (supremum x y) = \max (count u x) (count u y).
Proof.
  intros A E R O x y u.
  match &x with | introduction m1 end.
  match &y with | introduction m2 end.
  unfold supremum, count in |- *.
  leibniz (Map.Avl.Law.union.retrieval (\max) &u &m1 &m2) in |- *.
  match (Map.Avl.find &u &m1) with | | a end;
    match (Map.Avl.find &u &m2) with | | b end;
    try? [quod idem est].
  lemma k
    : (\max &a &b) \into \Nat0.Fast = \max (&a \into \Nat0.Fast) (&b \into \Nat0.Fast).
  {
    let proof p
      : ((&a \into \Nat0.Fast) \precedes (&b \into \Nat0.Fast)) = (&a \precedes &b)
      := Identity.reflexivity _.
    unfold (\max) in |- *.
    leibniz &p in |- *.
    match (&a \precedes &b) with | true | false end; quod idem est.
  }
  ipso &k.
Qed.

(* Multiset.Avl.Law.supremum.congruence *)
Theorem congruence
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : Avl A) (x' : Avl A) (y : Avl A) (y' : Avl A),
      EquivalentTo x x' -> EquivalentTo y y' -> EquivalentTo (supremum x y) (supremum x' y').
Proof.
  intros A E R O x x' y y' hx hy.
  unfold EquivalentTo in &hx, &hy |- *.
  intro u.
  leibniz
    -> (supremum.specification &x &y &u),
    -> (supremum.specification &x' &y' &u),
    -> (&hx &u),
    -> (&hy &u)
    in |- *.
  quod idem est.
Qed.

(* Multiset.Avl.Law.supremum.characterization *)
Theorem characterization
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : Avl A) (y : Avl A) (z : Avl A),
      supremum x y \included_in z \Biconditional (x \included_in z \Conjunction y \included_in z).
Proof.
  intros A E R O x y z.
  divide et impera.
  - intro h.
    divide et impera.
    + intro u.
      let proof b := &h &u.
      leibniz (supremum.specification &x &y &u) in &b.
      ipso
        (Closure.Reflexive.Law.transitivity _ _ _
          (Ordered.Law.maximum.left.injection (count &u &x) (count &u &y)) &b).
    + intro u.
      let proof b := &h &u.
      leibniz (supremum.specification &x &y &u) in &b.
      ipso
        (Closure.Reflexive.Law.transitivity _ _ _
          (Ordered.Law.maximum.right.injection (count &u &x) (count &u &y)) &b).
  - intro h.
    match &h with | xz yz end.
    intro u.
    leibniz (supremum.specification &x &y &u) in |- *.
    ipso
      (Ordered.Law.maximum.universality (count &u &z) (count &u &x) (count &u &y) (&xz &u)
        (&yz &u)).
Qed.

Module left. (* Multiset.Avl.Law.supremum.left *)

Module distributivity. (* Multiset.Avl.Law.supremum.left.distributivity *)

(* Count by count, this is [min] distributing over [max] in [Nat0.Fast]. *)
(* Multiset.Avl.Law.supremum.left.distributivity.intersection *)
Theorem intersection
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : Avl A) (y : Avl A) (z : Avl A),
      intersection x (supremum y z) \included_in supremum (intersection x y) (intersection x z)
      \Conjunction supremum (intersection x y) (intersection x z)
                    \included_in intersection x (supremum y z).
Proof.
  intros A E R O x y z.
  divide et impera.
  - intro u.
    leibniz
      -> (intersection.specification &x (supremum &y &z) &u),
      -> (supremum.specification &y &z &u),
      -> (supremum.specification (intersection &x &y) (intersection &x &z) &u),
      -> (intersection.specification &x &y &u),
      -> (intersection.specification &x &z &u)
      in |- *.
    let proof d
      := Lattice.Distributive.Law.meeting.left.distributivity.over.joining
        (count &u &x) (count &u &y) (count &u &z).
    unfold Lattice.EquivalentTo in &d.
    match &d with | forth _ end.
    ipso &forth.
  - intro u.
    leibniz
      -> (intersection.specification &x (supremum &y &z) &u),
      -> (supremum.specification &y &z &u),
      -> (supremum.specification (intersection &x &y) (intersection &x &z) &u),
      -> (intersection.specification &x &y &u),
      -> (intersection.specification &x &z &u)
      in |- *.
    let proof d
      := Lattice.Distributive.Law.meeting.left.distributivity.over.joining
        (count &u &x) (count &u &y) (count &u &z).
    unfold Lattice.EquivalentTo in &d.
    match &d with | _ back end.
    ipso &back.
Qed.

End distributivity. (* Multiset.Avl.Law.supremum.left.distributivity *)

End left. (* Multiset.Avl.Law.supremum.left *)

End supremum. (* Multiset.Avl.Law.supremum *)

Module difference. (* Multiset.Avl.Law.difference *)

(* Multiset.Avl.Law.difference.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : Avl A) (y : Avl A) (u : A),
      count u (difference x y) = Nat0.Fast.sub.saturating (count u x) (count u y).
Proof.
  intros A E R O x y u.
  match &x with | introduction m end.
  lemma floor : \forall (c : \Nat0.Fast), Nat0.Fast.sub.saturating 0 c = 0.
  {
    intros c.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    ipso (Nat0.Law.subtraction.saturating.truncation (Nat0.Law.order.bottom _)).
  }
  unfold difference in |- *.
  let step
    := \fun (acc : Map.Avl &A Multiplicity) (k : &A) (n : Multiplicity) .
        match Nat0.Fast.sub.saturating (n \into \Nat0.Fast) (count k &y) with
        | Nat0.Fast.Zero       => acc
        | Nat0.Fast.Positive d => Map.Avl.insert (k \product d) acc
        end
    in |- *.
  lemma elsewhere
    : \forall (acc : Map.Avl &A Multiplicity) (k : &A) (n : Multiplicity),
        \neg (k = &u) -> Map.Avl.find &u (&step acc k n) = Map.Avl.find &u acc.
  {
    intros acc k n d.
    unfold &step in |- *.
    match (Nat0.Fast.sub.saturating (&n \into \Nat0.Fast) (count &k &y)) with
    | | c
    end; try? [quod idem est].
    ipso
      (Map.Avl.Law.insertion.independence &u &k &c &acc
        (&d \compose Identity.symmetry)).
  }
  lemma here
    : \forall (acc : Map.Avl &A Multiplicity) (acc' : Map.Avl &A Multiplicity) (n : Multiplicity),
        Map.Avl.find &u acc = Map.Avl.find &u acc' ->
        Map.Avl.find &u (&step acc &u n) = Map.Avl.find &u (&step acc' &u n).
  {
    intros acc acc' n h.
    unfold &step in |- *.
    match (Nat0.Fast.sub.saturating (&n \into \Nat0.Fast) (count &u &y)) with | | c end.
    - ipso &h.
    - leibniz
        -> (Map.Avl.Law.insertion.retrieval &u &c &acc),
        -> (Map.Avl.Law.insertion.retrieval &u &c &acc')
        in |- *.
      quod idem est.
  }
  lemma c
    : count &u (Multiset.Avl.introduction &m)
      = match Map.Avl.find &u &m with
        | None   => 0
        | Some n => (n \into \Nat0.Fast)
        end.
  {
    quod idem est.
  }
  leibniz &c in |- *.
  match (Map.Avl.find &u &m) with | | v end |- g.
  - lemma absent
      : \forall (p : &A \Product Multiplicity),
          p \in (&m \into \List[&A \Product Multiplicity]) ->
          \neg (\pi_1 p = &u).
    {
      intros p cp d.
      match &p with | introduction k n end.
      let proof w := modus aequans (Map.Avl.Law.conversion.retrieval &k &n &m), &cp.
      simpl &d.
      leibniz
        -> &d,
        -> &g
        in &w.
      ex &w quodlibet.
    }
    let proof z
      := Identity.transitivity
          (count_retrieval _ _ &u
            (fold_absence &step &u (&m \into \List[&A \Product Multiplicity]) \empty &elsewhere
              &absent))
          (empty.counting &u).
    ipso (Identity.transitivity &z (Identity.symmetry (&floor (count &u &y)))).
  - let proof cv := modus aequans (Map.Avl.Law.conversion.retrieval &u &v &m), &g.
    lemma facto
      : count &u (Multiset.Avl.introduction (&step \empty &u &v))
        = Nat0.Fast.sub.saturating (&v \into \Nat0.Fast) (count &u &y).
    {
      unfold &step in |- *.
      match (Nat0.Fast.sub.saturating (&v \into \Nat0.Fast) (count &u &y)) with | | d end.
      - quod idem est.
      - unfold count in |- *.
        leibniz (Map.Avl.Law.insertion.retrieval &u &d \empty) in |- *.
        quod idem est.
    }
    ipso
      (Identity.transitivity
        (count_retrieval _ _ &u
          (fold_presence &step &u &v (&m \into \List[&A \Product Multiplicity]) \empty &elsewhere
            &here (Map.Avl.Law.conversion.order &m) &cv))
        facto).
Qed.

(* Multiset.Avl.Law.difference.congruence *)
Theorem congruence
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : Avl A) (x' : Avl A) (y : Avl A) (y' : Avl A),
      EquivalentTo x x' -> EquivalentTo y y' -> EquivalentTo (difference x y) (difference x' y').
Proof.
  intros A E R O x x' y y' hx hy.
  unfold EquivalentTo in &hx, &hy |- *.
  intro u.
  leibniz
    -> (difference.specification &x &y &u),
    -> (difference.specification &x' &y' &u),
    -> (&hx &u),
    -> (&hy &u)
    in |- *.
  quod idem est.
Qed.

End difference. (* Multiset.Avl.Law.difference *)

Module equivalence. (* Multiset.Avl.Law.equivalence *)

(* Multiset.Avl.Law.equivalence.reflexivity *)
Theorem reflexivity
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : Avl A), EquivalentTo x x.
Proof.
  intros A E R O x.
  unfold EquivalentTo in |- *.
  intro a.
  quod idem est.
Qed.

(* Multiset.Avl.Law.equivalence.symmetry *)
Theorem symmetry
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : Avl A) (y : Avl A),
      EquivalentTo x y -> EquivalentTo y x.
Proof.
  intros A E R O x y h.
  unfold EquivalentTo in &h |- *.
  intro a.
  ipso (Identity.symmetry (&h &a)).
Qed.

(* Multiset.Avl.Law.equivalence.transitivity *)
Theorem transitivity
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : Avl A) (y : Avl A) (z : Avl A),
      EquivalentTo x y -> EquivalentTo y z -> EquivalentTo x z.
Proof.
  intros A E R O x y z xy yz.
  unfold EquivalentTo in &xy, &yz |- *.
  intro a.
  ipso (Identity.transitivity (&xy &a) (&yz &a)).
Qed.

End equivalence. (* Multiset.Avl.Law.equivalence *)

Module equality. (* Multiset.Avl.Law.equality *)

(* Multiset.Avl.Law.equality.reflection *)
Theorem reflection
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : Avl A) (y : Avl A),
      equal_to x y = true \Biconditional EquivalentTo x y.
Proof.
  intros A E R O x y.
  match &x with | introduction m1 end.
  match &y with | introduction m2 end.
  let proof r := Map.Avl.Law.equality.reflection &m1 &m2.
  divide et impera.
  - intro h.
    let proof k := modus aequans &r, &h.
    unfold Map.Avl.EquivalentTo in &k.
    unfold EquivalentTo in |- *.
    intro a.
    unfold count in |- *.
    leibniz (&k &a) in |- *.
    quod idem est.
  - intro h.
    lemma k : Map.Avl.EquivalentTo &m1 &m2.
    {
      unfold Map.Avl.EquivalentTo in |- *.
      intro a.
      let proof e := &h &a.
      unfold count in &e.
      extro &e.
      match (Map.Avl.find &a &m1) with | | p end;
        match (Map.Avl.find &a &m2) with | | q end;
        intro e.
      - quod idem est.
      - ex &e quodlibet.
      - ex &e quodlibet.
      - exue &e |- g.
        leibniz &g in |- *.
        quod idem est.
    }
    ipso (modus aequans &r, &k).
Qed.

End equality. (* Multiset.Avl.Law.equality *)

Module inclusion. (* Multiset.Avl.Law.inclusion *)

(* Multiset.Avl.Law.inclusion.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : Avl A) (y : Avl A),
      x \included_in y
      \Biconditional (\forall (a : A), count a x <= count a y).
Proof.
  intros A E R O x y.
  ipso (Biconditional.Law.reflexivity _).
Qed.

(* Multiset.Avl.Law.inclusion.reflection *)
Theorem reflection
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : Avl A) (y : Avl A),
      test.included x y = true \Biconditional (\forall (a : A), count a x <= count a y).
Proof.
  intros A E R O x y.
  let proof r
    : test.included &x &y = true \Biconditional EquivalentTo (difference &x &y) \empty
    := equality.reflection (difference &x &y) \empty.
  divide et impera.
  - intros i a.
    modus aequans &r, &i |- k.
    unfold EquivalentTo in &k.
    let proof e
      : count &a (difference &x &y) = count &a \empty
      := &k &a.
    leibniz
      -> (difference.specification &x &y &a),
      -> (empty.counting &a)
      in &e.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in &e |- *.
    ipso (modus aequans (Nat0.Law.subtraction.saturating.zero.specification _ _), &e).
  - intro l.
    lemma k : EquivalentTo (difference &x &y) \empty.
    {
      unfold EquivalentTo in |- *.
      intro a.
      leibniz
        -> (difference.specification &x &y &a),
        -> (empty.counting &a)
        in |- *.
      let proof h := &l &a.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in &h |- *.
      ipso (Nat0.Law.subtraction.saturating.truncation &h).
    }
    ipso (modus aequans &r, &k).
Qed.

(* Multiset.Avl.Law.inclusion.reflexivity *)
Theorem reflexivity
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : Avl A), x \included_in x.
Proof.
  intros A E R O x.
  intro a.
  ipso (Closure.Reflexive.Law.reflexivity (count &a &x)).
Qed.

(* Multiset.Avl.Law.inclusion.transitivity *)
Theorem transitivity
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : Avl A) (y : Avl A) (z : Avl A),
      x \included_in y -> y \included_in z -> x \included_in z.
Proof.
  intros A E R O x y z xy yz.
  intro a.
  ipso (Closure.Reflexive.Law.transitivity _ _ _ (&xy &a) (&yz &a)).
Qed.

(* Multiset.Avl.Law.inclusion.bottom *)
Theorem bottom
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : Avl A), \empty \included_in x.
Proof.
  intros A E R O x.
  intro a.
  leibniz (empty.counting &a) in |- *.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
  ipso (Nat0.Law.order.bottom ((count &a &x) \into \Nat0)).
Qed.

End inclusion. (* Multiset.Avl.Law.inclusion *)

Module membership. (* Multiset.Avl.Law.membership *)

(* Multiset.Avl.Law.membership.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (x : Avl A),
      test.member a x = true \Biconditional \neg (count a x = 0).
Proof.
  intros A E R O a x.
  ipso (Support.Law.testing.reflection 0 (count &a &x)).
Qed.

(* Multiset.Avl.Law.membership.reflection *)
Theorem reflection
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (x : Avl A),
      Assert (test.member a x) \Biconditional Contains a x.
Proof.
  intros A E R O a x.
  ipso
    (Biconditional.Law.transitivity
      (Assert.Law.specification (test.member &a &x)) (membership.specification &a &x)).
Qed.

End membership. (* Multiset.Avl.Law.membership *)

Module distinct. (* Multiset.Avl.Law.distinct *)

(* Multiset.Avl.Law.distinct.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : Avl A) (u : A),
      count u (distinct x) = Support.iverson 0 1 (test.member u x).
Proof.
  intros A E R O x u.
  match &x with | introduction m end.
  unfold distinct, test.member, count in |- *.
  leibniz (Map.Avl.Law.mapping.search ((\left) Nat.Fast.Unity) &u &m) in |- *.
  match (Map.Avl.find &u &m) with | | n end; quod idem est.
Qed.

(* Multiset.Avl.Law.distinct.congruence *)
Theorem congruence
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : Avl A) (x' : Avl A),
      EquivalentTo x x' -> EquivalentTo (distinct x) (distinct x').
Proof.
  intros A E R O x x' h.
  unfold EquivalentTo in &h |- *.
  intro u.
  leibniz
    -> (distinct.specification &x &u),
    -> (distinct.specification &x' &u)
    in |- *.
  unfold test.member in |- *.
  leibniz (&h &u) in |- *.
  quod idem est.
Qed.

End distinct. (* Multiset.Avl.Law.distinct *)

Module filtering. (* Multiset.Avl.Law.filtering *)

(* Multiset.Avl.Law.filtering.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (p : A -> \Bool) (x : Avl A) (u : A),
      count u (filter p x) = Support.iverson 0 (count u x) (p u).
Proof.
  intros A E R O p x u.
  match &x with | introduction m end.
  unfold filter, count in |- *.
  let proof r := Map.Avl.Law.filtering.retrieval (\fun (k : &A) (_ : Multiplicity) . &p k) &u.
  match (Map.Avl.find &u (Map.Avl.filter (\fun (k : &A) (_ : Multiplicity) . &p k) &m)) with
  | | v
  end |- f.
  - match (Map.Avl.find &u &m) with | | n end |- g.
    + match (&p &u) with | true | false end; quod idem est.
    + match (&p &u) with | true | false end |- t.
      * let proof w := modus aequans (&r &n &m), (&g \conj &t).
        leibniz &f in &w.
        ex &w quodlibet.
      * quod idem est.
  - let proof w := modus aequans (&r &v &m), &f.
    match &w with | g t end.
    leibniz &g in |- *.
    leibniz &t in |- *.
    quod idem est.
Qed.

(* Multiset.Avl.Law.filtering.congruence *)
Theorem congruence
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (p : A -> \Bool) (x : Avl A) (x' : Avl A),
      EquivalentTo x x' -> EquivalentTo (filter p x) (filter p x').
Proof.
  intros A E R O p x x' h.
  unfold EquivalentTo in &h |- *.
  intro u.
  leibniz
    -> (filtering.specification &p &x &u),
    -> (filtering.specification &p &x' &u),
    -> (&h &u)
    in |- *.
  quod idem est.
Qed.

End filtering. (* Multiset.Avl.Law.filtering *)

Module size. (* Multiset.Avl.Law.size *)

(* Multiset.Avl.Law.size.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (x : Avl A),
      \cardinality x = size x.
Proof.
  intros A E R O x.
  quod idem est.
Qed.

(* Multiset.Avl.Law.size.congruence *)
Theorem congruence
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : Avl A) (x' : Avl A),
      EquivalentTo x x' -> \cardinality x = \cardinality x'.
Proof.
  intros A E R O x x' h.
  leibniz
    -> (size.specification &x),
    -> (size.specification &x')
    in |- *.
  match &x with | introduction m1 end.
  match &x' with | introduction m2 end.
  unfold size in |- *.
  lemma k
    : Map.Avl.Annotated.Coincident 0
        (Map.Avl.map (\into \Nat0.Fast) &m1) (Map.Avl.map (\into \Nat0.Fast) &m2).
  {
    unfold Map.Avl.Annotated.Coincident in |- *.
    intro u.
    leibniz
      <- (count_annotation &m1 &u),
      <- (count_annotation &m2 &u)
      in |- *.
    ipso (&h &u).
  }
  ipso (@Map.Avl.Annotated.Law.sum.congruence &A &E &R &O \Nat0.Fast (\add) 0 _ _ _ &k).
Qed.

(* Multiset.Avl.Law.size.additivity *)
Theorem additivity
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : Avl A) (y : Avl A),
      \cardinality (union x y) = \cardinality x \add \cardinality y.
Proof.
  intros A E R O x y.
  leibniz
    -> (size.specification (union &x &y)),
    -> (size.specification &x),
    -> (size.specification &y)
    in |- *.
  match &x with | introduction m1 end.
  match &y with | introduction m2 end.
  unfold size, union in |- *.
  lemma k
    : Map.Avl.Annotated.Coincident 0
        (Map.Avl.map (\into \Nat0.Fast) (Map.Avl.union (\add) &m1 &m2))
        (Map.Avl.Annotated.add (\add) 0
          (Map.Avl.map (\into \Nat0.Fast) &m1) (Map.Avl.map (\into \Nat0.Fast) &m2)).
  {
    unfold Map.Avl.Annotated.Coincident in |- *.
    intro u.
    leibniz
      (@Map.Avl.Annotated.Law.addition.specification &A &E &R &O \Nat0.Fast (\add) 0 _
        (Map.Avl.map (\into \Nat0.Fast) &m1) (Map.Avl.map (\into \Nat0.Fast) &m2) &u)
      in |- *.
    leibniz
      <- (count_annotation (Map.Avl.union (\add) &m1 &m2) &u),
      <- (count_annotation &m1 &u),
      <- (count_annotation &m2 &u)
      in |- *.
    ipso
      (union.specification (Multiset.Avl.introduction &m1) (Multiset.Avl.introduction &m2) &u).
  }
  leibniz (@Map.Avl.Annotated.Law.sum.congruence &A &E &R &O \Nat0.Fast (\add) 0 _ _ _ &k)
    in |- *.
  ipso
    (@Map.Avl.Annotated.Law.sum.additivity &A &E &R &O \Nat0.Fast (\add) 0 _
      (Map.Avl.map (\into \Nat0.Fast) &m1) (Map.Avl.map (\into \Nat0.Fast) &m2)).
Qed.

(* Multiset.Avl.Law.size.insertion *)
Theorem insertion
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (x : Avl A),
      \cardinality (insert a x) = (\increment \cardinality x).
Proof.
  intros A E R O a x.
  lemma k : EquivalentTo (insert &a &x) (union (singleton &a) &x).
  {
    unfold EquivalentTo in |- *.
    intro u.
    leibniz
      -> (insertion.specification &a &x &u),
      -> (union.specification (singleton &a) &x &u),
      -> (singleton.specification &a &u)
      in |- *.
    ipso (Nat0.Fast.Law.addition.commutativity _ _).
  }
  leibniz
    -> (size.congruence (insert &a &x) (union (singleton &a) &x) &k),
    -> (size.additivity (singleton &a) &x)
    in |- *.
  let proof o
    : \cardinality (singleton &a) = 1
    := Identity.reflexivity _.
  leibniz &o in |- *.
  mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
  ipso (symm (Nat0.Law.incrementation.specification ((\cardinality &x) \into \Nat0))).
Qed.

End size. (* Multiset.Avl.Law.size *)

Module conversion. (* Multiset.Avl.Law.conversion *)

Module from. (* Multiset.Avl.Law.conversion.from *)

Module accumulator. (* Multiset.Avl.Law.conversion.from.accumulator *)

(* Inserting the elements of [l] into [x] adds their count to the count in [x]. *)
(* Multiset.Avl.Law.conversion.from.accumulator.generality *)
Lemma generality
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (u : A) (l : \List[A]) (x : Avl A),
      count u (List.fold.left (\swap insert) x l)
      = count u x \add List.count (\fun (b : A) . (b == u)) l.
Proof.
  intros A E R O u l.
  match &l with | | a l' by IH end by List.induction.
  - intro x.
    unfold List.fold.left, List.count in |- *.
    match (Nat0.Fast.Law.addition.identity (count &u &x)) with | _ r end.
    ipso &r.
  - intro x.
    let proof f
      : List.fold.left (\swap insert) &x (&a :: &l')
        = List.fold.left (\swap insert) (insert &a &x) &l'
      := Identity.reflexivity _.
    let proof e
      : List.count (\fun (b : &A) . (b == &u)) (&a :: &l')
        = List.count (\fun (b : &A) . (b == &u)) (&a :: [])
          \add List.count (\fun (b : &A) . (b == &u)) &l'
      := List.Law.counting.additivity.over.concatenation _ (&a :: []) &l'.
    let proof s
      : List.count (\fun (b : &A) . (b == &u)) (&a :: [])
        = Support.iverson 0 1 (&a == &u)
      := List.Law.counting.replication _ 1 &a.
    leibniz
      -> &f,
      -> (&IH (insert &a &x)),
      -> (insertion.specification &a &x &u),
      -> &e,
      -> &s
      in |- *.
    ipso
      (Nat0.Fast.Law.addition.associativity
        (count &u &x) (Support.iverson 0 1 (&a == &u))
        (List.count (\fun (b : &A) . (b == &u)) &l')).
Qed.

End accumulator. (* Multiset.Avl.Law.conversion.from.accumulator *)

(* Multiset.Avl.Law.conversion.from.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (l : \List[A]) (u : A),
      count u (l \into Avl A) = List.count (\fun (b : A) . (b == u)) l.
Proof.
  intros A E R O l u.
  match (Nat0.Fast.Law.addition.identity (List.count (\fun (b : &A) . (b == &u)) &l)) with
  | z _
  end.
  euclid count &u (&l \into Avl &A)
    = (count &u \empty) \add (List.count (\fun (b : &A) . (b == &u)) &l)
        per conversion.from.accumulator.generality &u &l \empty
    = Nat0.Fast.Zero \add (List.count (\fun (b : &A) . (b == &u)) &l)
        per empty.counting &u
    = List.count (\fun (b : &A) . (b == &u)) &l
        per &z.
Qed.

End from. (* Multiset.Avl.Law.conversion.from *)

Module into. (* Multiset.Avl.Law.conversion.into *)

Module list. (* Multiset.Avl.Law.conversion.into.list *)

(* Multiset.Avl.Law.conversion.into.list.computation *)
Theorem computation
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (m : Map.Avl A Multiplicity),
      (Multiset.Avl.introduction m) \into \List[A]
      = (m \into \List[A \Product Multiplicity])
        \bind (\fun (p : A \Product Multiplicity) .
                List.replicate ((\pi_2 p) \into \Nat0.Fast) (\pi_1 p)).
Proof.
  intros A E R O m.
  quod idem est.
Qed.

End list. (* Multiset.Avl.Law.conversion.into.list *)

(* Multiset.Avl.Law.conversion.into.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : Avl A) (u : A),
      List.count (\fun (b : A) . (b == u)) (x \into \List[A]) = count u x.
Proof.
  intros A E R O x u.
  match &x with | introduction m end.
  leibniz (count_annotation &m &u) in |- *.
  let proof e
    := @Map.Avl.Annotated.Law.annotation.expansion &A &E &R &O \Nat0.Fast (\add) 0 _ &u
        (Map.Avl.map (\into \Nat0.Fast) &m).
  let proof s
    := List.Law.folding.map.mapping (\add) 0
        (\fun (p : &A \Product \Nat0.Fast) . Support.iverson 0 (\pi_2 p) ((\pi_1 p) == &u))
        (Product.map.second (\into \Nat0.Fast))
        (&m \into \List[&A \Product Multiplicity]).
  leibniz
    -> &e,
    -> (Map.Avl.Law.mapping.conversion (\into \Nat0.Fast) &m),
    -> &s,
    -> (list.computation &m)
    in |- *.
  let ps := &m \into \List[&A \Product Multiplicity] in |- *.
  let proof ps := &ps.
  extro &ps.
  intro ps.
  match &ps with | | q ps' by IH end by List.induction.
  - quod idem est.
  - match &q with | introduction k n end.
    let proof b
      : ((&k \product &n) :: &ps')
          \bind (\fun (p : &A \Product Multiplicity) .
                  List.replicate ((\pi_2 p) \into \Nat0.Fast) (\pi_1 p))
        = List.replicate (&n \into \Nat0.Fast) &k
          ++ (&ps'
              \bind (\fun (p : &A \Product Multiplicity) .
                      List.replicate ((\pi_2 p) \into \Nat0.Fast) (\pi_1 p)))
      := List.Law.binding.case.recurrence (&k \product &n) &ps'
          (\fun (p : &A \Product Multiplicity) .
            List.replicate ((\pi_2 p) \into \Nat0.Fast) (\pi_1 p)).
    leibniz &b in |- *.
    leibniz
      (List.Law.counting.additivity.over.concatenation
        (\fun (b : &A) . (b == &u))
        (List.replicate (&n \into \Nat0.Fast) &k)
        (&ps'
          \bind (\fun (p : &A \Product Multiplicity) .
                  List.replicate ((\pi_2 p) \into \Nat0.Fast) (\pi_1 p))))
      in |- *.
    leibniz &IH in |- *.
    leibniz
      (List.Law.counting.replication (\fun (b : &A) . (b == &u)) (&n \into \Nat0.Fast) &k)
      in |- *.
    ipso (List.Law.folding.map.case.recurrence _ _ _ _ _).
Qed.

End into. (* Multiset.Avl.Law.conversion.into *)

End conversion. (* Multiset.Avl.Law.conversion *)

Module iteration. (* Multiset.Avl.Law.iteration *)

(* Multiset.Avl.Law.iteration.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : Avl A),
      List.collect (Iterable.seed x) = x \into \List[A].
Proof.
  intros A E R O x.
  ipso (List.Law.collection.identity (&x \into \List[&A])).
Qed.

End iteration. (* Multiset.Avl.Law.iteration *)

End Law. (* Multiset.Avl.Law *)

End Avl. (* Multiset.Avl *)

#[export]
Abbreviation Avl := Avl.T.

End Multiset. (* Multiset *)

Export (notations) Multiset.Avl.

#[export]
Existing Instance Multiset.Avl.Multiset_Avl_into_list.

#[export]
Existing Instance Multiset.Avl.List_into_multiset_avl.

#[export]
Existing Instance Multiset.Avl.Multiset_Avl_iterable.

#[export]
Existing Instance Multiset.Avl.Multiset_Avl_sized.

#[export]
Existing Instance Multiset.Avl.Multiset_Avl_inclusion.

#[export]
Existing Instance Multiset.Avl.Multiset_Avl_emptiable.

(* A multiset contains the elements that occur in it at least once. *)
#[export]
Instance Multiset_Avl_container
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop}
      {O : Ordered R}, Container (Multiset.Avl A) A :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Container.Contains := @Multiset.Avl.Contains A E R O |}).

#[export]
Instance Multiset_Avl_EquivalentTo_setoid
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      Setoid (@Multiset.Avl.EquivalentTo A E R O) :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Setoid.reflexivity :=
          {| Reflexive.reflexivity := Multiset.Avl.Law.equivalence.reflexivity |}
      ; Setoid.symmetry :=
          {| Symmetric.symmetry := Multiset.Avl.Law.equivalence.symmetry |}
      ; Setoid.transitivity :=
          {| Transitive.transitivity := Multiset.Avl.Law.equivalence.transitivity |} |}).

(* Two multisets are equivalent when every element occurs in both as often, which [==]
 * decides.
 *)
#[export]
Instance Multiset_Avl_EquivalentTo_setoid_decidable
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      \Setoid.Decidable (@Multiset.Avl.EquivalentTo A E R O) :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Setoid.Decidable.equal_to := @Multiset.Avl.equal_to A E R O
      ; Setoid.Decidable.reflection := @Multiset.Avl.Law.equality.reflection A E R O |}).

(* Under inclusion, [intersection] is the greatest lower bound and [supremum] the least upper
 * bound.
 *)
#[export]
Instance Multiset_Avl_intersection_supremum_lattice
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      Lattice ((\included_in) : Multiset.Avl A -> Multiset.Avl A -> \Prop)
        (@Multiset.Avl.intersection A E R O) (@Multiset.Avl.supremum A E R O) :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Lattice.pre_order :=
          {| Order.Pre.reflexivity :=
              {| Reflexive.reflexivity := Multiset.Avl.Law.inclusion.reflexivity |}
          ; Order.Pre.transitivity :=
              {| Transitive.transitivity := Multiset.Avl.Law.inclusion.transitivity |} |}
      ; Lattice.infimum := @Multiset.Avl.Law.intersection.infimum A E R O
      ; Lattice.supremum := Multiset.Avl.Law.supremum.characterization |}).

(* The empty multiset is included in every multiset. *)
#[export]
Instance Multiset_Avl_intersection_supremum_bounded_below_lattice
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      Lattice.Bounded.Below ((\included_in) : Multiset.Avl A -> Multiset.Avl A -> \Prop)
        (@Multiset.Avl.intersection A E R O) (@Multiset.Avl.supremum A E R O)
        \empty :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Lattice.Bounded.Below.lattice := Multiset_Avl_intersection_supremum_lattice
      ; Lattice.Bounded.Below.bottom := Multiset.Avl.Law.inclusion.bottom |}).

#[export]
Instance Multiset_Avl_intersection_supremum_distributive_lattice
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      Lattice.Distributive ((\included_in) : Multiset.Avl A -> Multiset.Avl A -> \Prop)
        (@Multiset.Avl.intersection A E R O) (@Multiset.Avl.supremum A E R O) :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Lattice.Distributive.lattice := Multiset_Avl_intersection_supremum_lattice
      ; Lattice.Distributive.distributivity :=
          @Multiset.Avl.Law.supremum.left.distributivity.intersection A E R O |}).
