(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Projection.
From Principia Require Import Core.All.
From Principia Require Import Relation.Lattice.
From Principia Require Import Relation.Order.
From Principia Require Import Tactic.EX_FALSO_QUODLIBET.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Collection.Map.Ordered.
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
From Principia Require Import Types.Typeclass.Decrement.
From Principia Require Import Types.Typeclass.Emptiable.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.
From Principia Require Import Types.Typeclass.Inclusion.
From Principia Require Import Types.Typeclass.Increment.
From Principia Require Import Types.Typeclass.Into.
From Principia Require Import Types.Typeclass.Iterable.
From Principia Require Import Types.Typeclass.Iterator.
From Principia Require Import Types.Typeclass.Monad.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Sized.
From Principia Require Import Types.Typeclass.Sub.

#[local]
Unset Elimination Schemes.

Module Multiset. (* Multiset *)

(* Multisets of ordered elements, where two multisets with the same counts are the same value. *)
Module Ordered. (* Multiset.Ordered *)

(* How many times an element occurs, never zero; [T]'s ctor holds it, so it stands first. *)
#[local]
Abbreviation Multiplicity := \Nat.Fast (only parsing).

(* Multiset.Ordered.T *)
Inductive T (A : \Universe) {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} : \Universe :=
  | introduction : Map.Ordered A Multiplicity -> T A.

#[global]
Arguments introduction {A} {E} {R} {O} m.

(* A goal shows [Multiset.Ordered A], which it would otherwise print as [Multiset.Ordered.T A]. *)
#[global]
Notation "'Multiset.Ordered' A" := (T A) (only printing, at level 10, A at level 9).

#[global]
Bind Scope principia_multiset_ordered_scope with Multiset.Ordered.T.

#[local]
Open Scope principia_nat0_fast_scope.
#[local]
Open Scope principia_list_scope.

(* The multiset with no element. *)
(* Multiset.Ordered.empty *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> Multiset.Ordered A]
 *)
Definition empty := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} .
  @Multiset.Ordered.introduction A E R O \empty.

(* The empty multiset. *)
#[global]
Notation "{}" := (@Emptiable.empty (T _) _)
  : principia_multiset_ordered_scope.

#[export]
Instance Multiset_Ordered_emptiable
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop}
      {O : Ordered R}, Emptiable (T A) :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Emptiable.empty := @Multiset.Ordered.empty A E R O |}).

(* How many times [a] occurs in [x]. *)
(* Multiset.Ordered.count *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> A -> Multiset.Ordered A -> \Nat0.Fast]
 *)
Definition count
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (a : A)
      (x : T A) .
  match x with
  | Multiset.Ordered.introduction m =>
      match Map.Ordered.find a m with
      | None   => Nat0.Fast.Zero
      | Some n => (n \into \Nat0.Fast)
      end
  end.

(* The multiset that holds [a] once. *)
(* Multiset.Ordered.singleton *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> A -> Multiset.Ordered A]
 *)
Definition singleton
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (a : A) .
  Multiset.Ordered.introduction (Map.Ordered.insert (a \product Nat.Fast.Unity) \empty).

(* One occurrence more of [a]. *)
(* Multiset.Ordered.insert *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> A -> Multiset.Ordered A -> Multiset.Ordered A]
 *)
Definition insert
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (a : A)
      (x : T A) .
  match x with
  | Multiset.Ordered.introduction m =>
      Multiset.Ordered.introduction
        (Map.Ordered.insert
          (a \product
            match Map.Ordered.find a m with
            | None   => Nat.Fast.Unity
            | Some n => \increment n
            end)
          m)
  end.

(* One occurrence fewer of [a], and none still where [a] has none. *)
(* Multiset.Ordered.remove *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> A -> Multiset.Ordered A -> Multiset.Ordered A]
 *)
Definition remove
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (a : A)
      (x : T A) .
  match x with
  | Multiset.Ordered.introduction m =>
      Multiset.Ordered.introduction
        match Map.Ordered.find a m with
        | None   => m
        | Some n =>
            match \decrement n with
            | None    => Map.Ordered.remove a m
            | Some n' => Map.Ordered.insert (a \product n') m
            end
        end
  end.

(* The number of elements, each counted as often as it occurs. *)
(* Multiset.Ordered.size *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> Multiset.Ordered A -> \Nat0.Fast]
 *)
Definition size
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (x : T A) .
  match x with
  | Multiset.Ordered.introduction m =>
      List.fold.map (\add) Nat0.Fast.Zero
        (\fun (p : A \Product Multiplicity) . ((\pi_2 p) \into \Nat0.Fast))
        (m \into \List[A \Product Multiplicity])
  end.

#[export]
Instance Multiset_Ordered_sized
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop}
      {O : Ordered R}, Sized (T A) :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Sized.cardinality := @size A E R O |}).

(* Each element as often as in [x] and [y] together. *)
(* Multiset.Ordered.union *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> Multiset.Ordered A -> Multiset.Ordered A -> Multiset.Ordered A]
 *)
Definition union
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (x : T A)
      (y : T A) .
  match x, y with
  | Multiset.Ordered.introduction m1, Multiset.Ordered.introduction m2 =>
      Multiset.Ordered.introduction (Map.Ordered.union (\add) m1 m2)
  end.

(* Each element as often as in [x] or in [y], whichever is fewer. *)
(* Multiset.Ordered.intersection *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> Multiset.Ordered A -> Multiset.Ordered A -> Multiset.Ordered A]
 *)
Definition intersection
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (x : T A)
      (y : T A) .
  match x, y with
  | Multiset.Ordered.introduction m1, Multiset.Ordered.introduction m2 =>
      Multiset.Ordered.introduction (Map.Ordered.intersection (\min) m1 m2)
  end.

(* Each element as often as in [x] or in [y], whichever is more. *)
(* Multiset.Ordered.supremum *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> Multiset.Ordered A -> Multiset.Ordered A -> Multiset.Ordered A]
 *)
Definition supremum
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (x : T A)
      (y : T A) .
  match x, y with
  | Multiset.Ordered.introduction m1, Multiset.Ordered.introduction m2 =>
      Multiset.Ordered.introduction (Map.Ordered.union (\max) m1 m2)
  end.

(* Each count of [x] less the count in [y], and zero where [y] has as many or more. *)
(* Multiset.Ordered.difference *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> Multiset.Ordered A -> Multiset.Ordered A -> Multiset.Ordered A]
 *)
Definition difference
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (x : T A)
      (y : T A) .
  match x, y with
  | Multiset.Ordered.introduction m1, Multiset.Ordered.introduction m2 =>
      Multiset.Ordered.introduction
        (Map.Ordered.filter
          (\fun (a : A) (_ : Multiplicity) .
            Support.test Nat0.Fast.Zero (Nat0.Fast.sub.saturating (count a x) (count a y)))
          (Map.Ordered.union Nat.Fast.sub.saturating m1 m2))
  end.

(* Every element occurs in [x] at most as often as in [y]. *)
#[export]
Instance Multiset_Ordered_inclusion
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      Inclusion (T A) :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Inclusion.IncludedIn :=
          \fun (x : T A) (y : T A) .
            \forall (a : A), count a x <= count a y |}).

(* [a] occurs in [x] at least once. *)
(* Multiset.Ordered.Contains *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> A -> Multiset.Ordered A -> \Prop]
 *)
Definition Contains
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (a : A)
      (x : T A) .
  \neg (count a x = Nat0.Fast.Zero).

(* Whether [x] and [y] hold every element equally often. *)
(* Multiset.Ordered.equal_to *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> Multiset.Ordered A -> Multiset.Ordered A -> \Bool]
 *)
Definition equal_to
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (x : T A)
      (y : T A) .
  match x, y with
  | Multiset.Ordered.introduction m1, Multiset.Ordered.introduction m2 => m1 == m2
  end.

Module test. (* Multiset.Ordered.test *)

(* Whether [a] occurs in [x] at least once. *)
(* Multiset.Ordered.test.member *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> A -> Multiset.Ordered A -> \Bool]
 *)
Definition member
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (a : A)
      (x : T A) .
  match x with
  | Multiset.Ordered.introduction m => Map.Ordered.test.member a m
  end.

(* [x] is a submultiset of [y] when nothing of [x] is left after [y] is taken away. *)
(* Multiset.Ordered.test.included *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> Multiset.Ordered A -> Multiset.Ordered A -> \Bool]
 *)
Definition included
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (x : T A)
      (y : T A) .
  equal_to (difference x y) \empty.

End test. (* Multiset.Ordered.test *)

(* Each element of [x] once. *)
(* Multiset.Ordered.distinct *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> Multiset.Ordered A -> Multiset.Ordered A]
 *)
Definition distinct
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (x : T A) .
  match x with
  | Multiset.Ordered.introduction m =>
      Multiset.Ordered.introduction (Map.Ordered.map ((\left) Nat.Fast.Unity) m)
  end.

(* The occurrences of the elements [p] accepts. *)
(* Multiset.Ordered.filter *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> (A -> \Bool) -> Multiset.Ordered A -> Multiset.Ordered A]
 *)
Definition filter
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (p : A -> \Bool)
      (x : T A) .
  match x with
  | Multiset.Ordered.introduction m =>
      Multiset.Ordered.introduction (Map.Ordered.filter (\fun (a : A) (_ : Multiplicity) . p a) m)
  end.

(* Each element as many times as it occurs, the elements in their order. *)
#[export]
Instance Multiset_Ordered_into_list
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      T A \Into \List[A] :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Into.into :=
        \fun (x : T A) .
          match x with
          | Multiset.Ordered.introduction m =>
              (m \into \List[A \Product Multiplicity])
                \bind (\fun (p : A \Product Multiplicity) .
                        List.replicate ((\pi_2 p) \into \Nat0.Fast) (\pi_1 p))
          end |}).

(* Each element of [l] inserted in turn. *)
#[export]
Instance List_into_multiset_ordered
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      \List[A] \Into T A :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Into.into :=
        \fun (l : \List[A]) .
          List.fold.left (\swap insert) \empty l |}).

(* The multiset of the elements written, each as often as it is written: [{ 1, 1, 2 }] holds
 * [1] twice.
 *)
#[global]
Notation "{ x , .. , y }" :=
  ((List.Cons x .. (List.Cons y List.Nil) ..) \into T _)
  : principia_multiset_ordered_scope.

(* A multiset walks as the list of its elements, each as many times as it occurs. *)
#[export]
Instance Multiset_Ordered_iterable
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop}
      {O : Ordered R}, Iterable (T A) A :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Iterable.State := \List[A]
      ; Iterable.seed := \fun (x : T A) . x \into \List[A]
      ; Iterable.iterator :=
          {| Iterator.next := \fun (l : \List[A]) . List.pop l ; Iterator.wf := List.wf |} |}).

(* [x] comes before [y] when its elements and their counts, in increasing order of the elements,
 * come before those of [y] lexicographically.
 *)
(* Multiset.Ordered.Precedes *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> Multiset.Ordered A -> Multiset.Ordered A -> \Prop]
 *)
Definition Precedes
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (x : T A)
      (y : T A) .
  match x, y with
  | Multiset.Ordered.introduction m1, Multiset.Ordered.introduction m2 => Map.Ordered.Precedes m1 m2
  end.

(* Multiset.Ordered.precedes *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> Multiset.Ordered A -> Multiset.Ordered A -> \Bool]
 *)
Definition precedes
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (x : T A)
      (y : T A) .
  match x, y with
  | Multiset.Ordered.introduction m1, Multiset.Ordered.introduction m2 => m1 \precedes m2
  end.

Module hash. (* Multiset.Ordered.hash *)

(* A multiset is hashed as its elements with their counts. *)
(* Multiset.Ordered.hash.absorb *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> \forall {S : \Universe} {Code : \Universe},
 *    Hasher S Code -> Hash A -> Multiset.Ordered A -> S -> S]
 *)
Definition absorb
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      {S : \Universe} {Code : \Universe} {H : Hasher S Code} {X : Hash A} (x : T A) .
  match x with
  | Multiset.Ordered.introduction m => Hash.absorb (H := H) m
  end.

End hash. (* Multiset.Ordered.hash *)

Module Law. (* Multiset.Ordered.Law *)

(* The two middle terms of a sum of four trade places. *)
(* Multiset.Ordered.Law.interchange *)
#[local]
Lemma interchange
  : \forall (a : \Nat0.Fast) (b : \Nat0.Fast) (c : \Nat0.Fast) (d : \Nat0.Fast),
      (a \add b) \add (c \add d) = (a \add c) \add (b \add d).
Proof.
  intros a b c d.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
  ipso (Nat0.Law.addition.interchange _ _ _ _).
Qed.

(* The first term of a sum of three trades places with the second. *)
(* Multiset.Ordered.Law.left_commutativity *)
#[local]
Lemma left_commutativity
  : \forall (a : \Nat0.Fast) (b : \Nat0.Fast) (c : \Nat0.Fast),
        a \add (b \add c) = b \add (a \add c).
Proof.
  intros a b c.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
  ipso (Nat0.Law.addition.left.commutativity _ _ _).
Qed.

(* One more than a count is the count with one added. *)
(* Multiset.Ordered.Law.increment_addition *)
#[local]
Lemma increment_addition
  : \forall (n : \Nat.Fast),
      ((\increment n) \into \Nat0.Fast) = (n \into \Nat0.Fast) \add 1%nat0_fast.
Proof.
  intro n.
  mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
  ipso
    (trans
      (Nat0.Fast.Law.conversion.incrementation (&n \into \Nat0.Fast)),
      (trans
        (Nat0.Law.incrementation.specification (&n \into \Nat0.Fast \into \Nat0)),
        (Nat0.Law.addition.commutativity 1%n0 (&n \into \Nat0.Fast \into \Nat0)))).
Qed.

(* A count less one is zero where its decrement has nothing. *)
(* Multiset.Ordered.Law.saturating_decrement *)
#[local]
Lemma saturating_decrement
  : \forall (n : \Nat.Fast),
      Nat0.Fast.sub.saturating (n \into \Nat0.Fast) 1%nat0_fast
      = match \decrement n with
        | None    => Nat0.Fast.Zero
        | Some n' => (n' \into \Nat0.Fast)
        end.
Proof.
  intro n.
  unfold (\decrement _) in |- *.
  simpl.
  unfold Nat.Fast.decrement, Nat0.Fast.sub.saturating in |- *.
  unfold (_ \sub _) in |- *.
  simpl.
  unfold Nat.Fast.sub in |- *.
  match (Nat.Fast.difference &n Nat.Fast.Unity) : Nat.Fast.Difference with
  | Less
  | Equal
  | Greater d
  end; quod idem est.
Qed.

(* A positive surplus of one count over another is what the subtraction of [Nat.Fast] leaves. *)
(* Multiset.Ordered.Law.surplus *)
#[local]
Lemma surplus
  : \forall (c : \Nat.Fast) (b : \Nat.Fast) (d : \Nat.Fast),
      Nat0.Fast.sub.saturating (c \into \Nat0.Fast) (b \into \Nat0.Fast) = (d \into \Nat0.Fast)
      -> Nat.Fast.sub.saturating c b = d.
Proof.
  intros c b d e.
  unfold Nat0.Fast.sub.saturating in &e.
  unfold (_ \sub _) in &e.
  simpl &e.
  unfold Nat.Fast.sub.saturating in |- *.
  unfold (_ \sub _) in |- *.
  simpl.
  unfold Nat.Fast.sub in |- *.
  extro &e.
  match (Nat.Fast.difference &c &b) : Nat.Fast.Difference with
  | Less
  | Equal
  | Greater p
  end; intro e.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - exue &e |- pd.
    ipso &pd.
Qed.

(* The value at [u] of the pairs that pass [p] is the value at [u] where it passes [p]. *)
(* Multiset.Ordered.Law.filtered *)
#[local]
Lemma filtered
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (p : A -> Multiplicity -> \Bool) (u : A) (m : Map.Ordered A Multiplicity),
      Map.Ordered.find u (Map.Ordered.filter p m)
      = match Map.Ordered.find u m with
        | None   => None
        | Some n =>
            match p u n with
            | true  => Some n
            | false => None
            end
        end.
Proof.
  intros A E R O p u m.
  match (Map.Ordered.find &u (Map.Ordered.filter &p &m)) with | None | Some v end |- f.
  - match (Map.Ordered.find &u &m) with | None | Some n end |- g.
    + quod idem est.
    + match (&p &u &n) with | true | false end |- t.
      * let proof h
          := modus aequans (Map.Ordered.Law.filtering.retrieval &p &u &n &m), (&g \conj &t).
        leibniz &f in &h.
        ex &h quodlibet.
      * quod idem est.
  - modus aequans (Map.Ordered.Law.filtering.retrieval &p &u &v &m), &f |- both.
    match &both : Conjunction with | introduction g t end.
    leibniz &g in |- *.
    simpl.
    leibniz &t in |- *.
    quod idem est.
Qed.

(* In pairs whose keys increase, the count at [u] is the sum of the counts of the pairs at [u]. *)
(* Multiset.Ordered.Law.expansion *)
#[local]
Lemma expansion
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (u : A) (l : \List[A \Product Multiplicity]),
      List.Sorted
        (\fun (a : A \Product Multiplicity) (b : A \Product Multiplicity) .
          (\pi_1 a) \precedes (\pi_1 b))
        l ->
      match Map.Ordered.list.find u l with
      | None   => Nat0.Fast.Zero
      | Some n => (n \into \Nat0.Fast)
      end
      = List.fold.map (\add) Nat0.Fast.Zero
          (\fun (q : A \Product Multiplicity) .
            Support.iverson Nat0.Fast.Zero ((\pi_2 q) \into \Nat0.Fast) ((\pi_1 q) == u))
          l.
Proof.
  intros A E R O u l.
  match &l with | Nil | Cons q (l' by IH) end by List.induction.
  - intro s.
    quod idem est.
  - intro s.
    let proof s0 := simpl &s.
    match &s0 : Conjunction with | introduction above s' end.
    let proof r := &IH &s'.
    simpl.
    leibniz
      (List.Law.folding.map.case.recurrence (\add) Nat0.Fast.Zero
        (\fun (p : &A \Product Multiplicity) .
          Support.iverson Nat0.Fast.Zero ((\pi_2 p) \into \Nat0.Fast) ((\pi_1 p) == &u))
        &q &l')
      in |- *.
    apply \beta-reduction to |- *.
    match (&u <=> (\pi_1 &q)) with | Less | Equal | Greater end |- c.
    + modus aequans (Ordered.Law.comparison.strict.specification &u (\pi_1 &q)), &c |- uq.
      modus aequans (Ordered.reflection &u (\pi_1 &q)), &uq |- uq'.
      let proof ul
        := List.Law.quantification.all.monotonicity
            (\fun (x : &A \Product Multiplicity) (h : ((\pi_1 &q) \precedes (\pi_1 x)) = true) .
              Ordered.Law.order.strict.transitivity &u (\pi_1 &q) (\pi_1 x) &uq' h)
            &above.
      leibniz (Map.Ordered.Law.list.search.lower &u &l' &ul) in &r.
      lemma qu : ((\pi_1 &q) == &u) = false.
      {
        lemma n : \neg ((\pi_1 &q) = &u).
        {
          intro e.
          leibniz &e in &uq.
          ex (Ordered.irreflexivity &u &uq) quodlibet.
        }
        ipso (modus aequans (Setoid.Decidable.Law.equality.refutation (\pi_1 &q) &u), &n).
      }
      leibniz &qu in |- *.
      leibniz (symm &r) in |- *.
      quod idem est.
    + modus aequans (Ordered.Law.comparison.equality.specification &u (\pi_1 &q)), &c |- uq.
      leibniz (symm &uq) in &above.
      leibniz (Map.Ordered.Law.list.search.lower &u &l' &above) in &r.
      lemma qu : ((\pi_1 &q) == &u) = true.
      {
        ipso (modus aequans (Setoid.Decidable.reflection (\pi_1 &q) &u), (symm &uq)).
      }
      leibniz &qu in |- *.
      leibniz (symm &r) in |- *.
      match (Nat0.Fast.Law.addition.identity ((\pi_2 &q) \into \Nat0.Fast)) : Conjunction with
      | introduction _ z
      end.
      ipso (symm &z).
    + modus aequans
        (Ordered.Law.comparison.strict.transposition.specification &u (\pi_1 &q)), &c |- qu.
      lemma qu' : ((\pi_1 &q) == &u) = false.
      {
        lemma n : \neg ((\pi_1 &q) = &u).
        {
          intro e.
          leibniz &e in &qu.
          ex (Ordered.irreflexivity &u &qu) quodlibet.
        }
        ipso (modus aequans (Setoid.Decidable.Law.equality.refutation (\pi_1 &q) &u), &n).
      }
      leibniz &qu' in |- *.
      leibniz &r in |- *.
      match
        (Nat0.Fast.Law.addition.identity
          (List.fold.map (\add) Nat0.Fast.Zero
            (\fun (q : &A \Product Multiplicity) .
              Support.iverson Nat0.Fast.Zero ((\pi_2 q) \into \Nat0.Fast) ((\pi_1 q) == &u))
            &l')) : Conjunction with
      | introduction z _
      end.
      ipso (symm &z).
Qed.

(* Merging two lists of pairs, the counts at a shared key added, keeps the sum of all counts. *)
(* Multiset.Ordered.Law.merging *)
#[local]
Lemma merging
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (l1 : \List[A \Product Multiplicity]) (l2 : \List[A \Product Multiplicity]),
      List.fold.map (\add) Nat0.Fast.Zero
        (\fun (q : A \Product Multiplicity) . ((\pi_2 q) \into \Nat0.Fast))
        (Map.Ordered.list.merge (\add) l1 l2)
      = (List.fold.map (\add) Nat0.Fast.Zero
          (\fun (q : A \Product Multiplicity) . ((\pi_2 q) \into \Nat0.Fast)) l1)
        \add (List.fold.map (\add) Nat0.Fast.Zero
          (\fun (q : A \Product Multiplicity) . ((\pi_2 q) \into \Nat0.Fast)) l2).
Proof.
  intros A E R O l1.
  match &l1 with | Nil | Cons p (l1' by IH1) end by List.induction.
  - intro l2.
    match
      (Nat0.Fast.Law.addition.identity
        (List.fold.map (\add) Nat0.Fast.Zero
          (\fun (q : &A \Product Multiplicity) . ((\pi_2 q) \into \Nat0.Fast)) &l2))
      : Conjunction with
    | introduction z _
    end.
    ipso (symm &z).
  - intro l2.
    match &l2 with | Nil | Cons q (l2' by IH2) end by List.induction.
    + match
        (Nat0.Fast.Law.addition.identity
          (List.fold.map (\add) Nat0.Fast.Zero
            (\fun (q : &A \Product Multiplicity) . ((\pi_2 q) \into \Nat0.Fast)) (&p :: &l1')))
        : Conjunction with
      | introduction _ z
      end.
      ipso (symm &z).
    + leibniz (Map.Ordered.Law.list.merging.case.recurrence (\add) &p &q &l1' &l2') in |- *.
      match ((\pi_1 &p) <=> (\pi_1 &q)) with | Less | Equal | Greater end.
      * leibniz (List.Law.folding.map.case.recurrence (\add) Nat0.Fast.Zero (\fun (q : &A \Product Multiplicity) . ((\pi_2 q) \into \Nat0.Fast)) &p &l1') in |- *.
        ipso
          (trans (List.Law.folding.map.case.recurrence _ _ _ _ _),
          (trans
            (congru ((\add) ((\pi_2 &p) \into \Nat0.Fast)), (&IH1 (&q :: &l2'))),
            (symm (Nat0.Fast.Law.addition.associativity _ _ _)))).
      * leibniz
          -> (List.Law.folding.map.case.recurrence (\add) Nat0.Fast.Zero (\fun (q : &A \Product Multiplicity) . ((\pi_2 q) \into \Nat0.Fast)) &p &l1'),
          -> (List.Law.folding.map.case.recurrence (\add) Nat0.Fast.Zero (\fun (q : &A \Product Multiplicity) . ((\pi_2 q) \into \Nat0.Fast)) &q &l2')
          in |- *.
        ipso
          (trans (List.Law.folding.map.case.recurrence (\add) Nat0.Fast.Zero
                  (\fun (q : &A \Product Multiplicity) . ((\pi_2 q) \into \Nat0.Fast))
                  ((\pi_1 &p) \product ((\pi_2 &p) \add (\pi_2 &q)))
                  (Map.Ordered.list.merge (\add) &l1' &l2')),
          (trans
            (congru
              ((\add) (((\pi_2 &p) \into \Nat0.Fast) \add ((\pi_2 &q) \into \Nat0.Fast))),
              (&IH1 &l2')),
            (interchange _ _ _ _))).
      * leibniz (List.Law.folding.map.case.recurrence (\add) Nat0.Fast.Zero (\fun (q : &A \Product Multiplicity) . ((\pi_2 q) \into \Nat0.Fast)) &q &l2') in |- *.
        ipso
          (trans (List.Law.folding.map.case.recurrence _ _ _ _ _),
          (trans
            (congru ((\add) ((\pi_2 &q) \into \Nat0.Fast)), &IH2),
            (left_commutativity _ _ _))).
Qed.

Module equality. (* Multiset.Ordered.Law.equality *)

(* Two multisets with the same count of every element are the same multiset. *)
(* Multiset.Ordered.Law.equality.extensionality *)
Theorem extensionality
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : T A) (y : T A),
      (\forall (u : A), count u x = count u y) -> x = y.
Proof.
  intros A E R O x y.
  match &x : T with | introduction m1 end.
  match &y : T with | introduction m2 end.
  intro h.
  lemma same : \forall (k : &A), Map.Ordered.find k &m1 = Map.Ordered.find k &m2.
  {
    intro k.
    let proof c := &h &k.
    unfold count in &c.
    extro &c.
    match (Map.Ordered.find &k &m1) with | None | Some a end;
      match (Map.Ordered.find &k &m2) with | None | Some b end; intro c.
    - quod idem est.
    - ex &c quodlibet.
    - ex &c quodlibet.
    - exue &c |- ab.
      leibniz &ab in |- *.
      quod idem est.
  }
  ipso (congru Multiset.Ordered.introduction, (Map.Ordered.Law.extensionality &m1 &m2 &same)).
Qed.

(* Multiset.Ordered.Law.equality.reflection *)
Theorem reflection
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : T A) (y : T A),
      equal_to x y = true \Biconditional x = y.
Proof.
  intros A E R O x y.
  match &x : T with | introduction m1 end.
  match &y : T with | introduction m2 end.
  unfold equal_to in |- *.
  let proof r := Comparable.Law.equality.reflection &m1 &m2.
  divide et impera.
  - intro e.
    modus aequans &r, &e |- same.
    ipso (congru Multiset.Ordered.introduction, &same).
  - intro e.
    exue &e |- same.
    ipso (modus aequans &r, &same).
Qed.

End equality. (* Multiset.Ordered.Law.equality *)

Module empty. (* Multiset.Ordered.Law.empty *)

(* Multiset.Ordered.Law.empty.counting *)
Theorem counting
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (u : A), count u \empty = Nat0.Fast.Zero.
Proof.
  intros A E R O u.
  quod idem est.
Qed.

(* Multiset.Ordered.Law.empty.size *)
Theorem size
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop}
      {O : Ordered R}, \cardinality ((\empty : T A)) = Nat0.Fast.Zero.
Proof.
  intros A E R O.
  quod idem est.
Qed.

End empty. (* Multiset.Ordered.Law.empty *)

Module singleton. (* Multiset.Ordered.Law.singleton *)

(* Multiset.Ordered.Law.singleton.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (u : A),
      count u (singleton a)
      = Support.iverson Nat0.Fast.Zero 1%nat0_fast (a == u).
Proof.
  intros A E R O a u.
  unfold count, singleton in |- *.
  match (&a == &u) with | true | false end |- c.
  - modus aequans (Setoid.Decidable.reflection &a &u), &c |- d.
    leibniz &d in |- *.
    leibniz (Map.Ordered.Law.insertion.retrieval &u Nat.Fast.Unity \empty) in |- *.
    quod idem est.
  - modus aequans (Setoid.Decidable.Law.equality.refutation &a &u), &c |- d.
    lemma n : \neg (&u = &a).
    {
      ipso &d.
    }
    leibniz
      (Map.Ordered.Law.insertion.independence &u &a Nat.Fast.Unity \empty &n)
      in |- *.
    quod idem est.
Qed.

End singleton. (* Multiset.Ordered.Law.singleton *)

Module insertion. (* Multiset.Ordered.Law.insertion *)

(* Multiset.Ordered.Law.insertion.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (x : T A) (u : A),
      count u (insert a x)
      = count u x \add Support.iverson Nat0.Fast.Zero 1%nat0_fast (a == u).
Proof.
  intros A E R O a x u.
  match &x : T with | introduction m end.
  unfold insert, count in |- *.
  match (&a == &u) with | true | false end |- c.
  - modus aequans (Setoid.Decidable.reflection &a &u), &c |- d.
    leibniz &d in |- *.
    unfold Support.iverson in |- *.
    match (Map.Ordered.find &u &m) with | None | Some n end.
    + leibniz (Map.Ordered.Law.insertion.retrieval &u Nat.Fast.Unity &m) in |- *.
      quod idem est.
    + leibniz (Map.Ordered.Law.insertion.retrieval &u (\increment &n) &m) in |- *.
      ipso (increment_addition &n).
  - modus aequans (Setoid.Decidable.Law.equality.refutation &a &u), &c |- d.
    lemma n : \neg (&u = &a).
    {
      ipso &d.
    }
    unfold Support.iverson in |- *.
    match (Map.Ordered.find &a &m) with | None | Some k end.
    + leibniz (Map.Ordered.Law.insertion.independence &u &a Nat.Fast.Unity &m &n) in |- *.
      match (Map.Ordered.find &u &m) with | None | Some v end; quod idem est.
    + leibniz (Map.Ordered.Law.insertion.independence &u &a (\increment &k) &m &n) in |- *.
      match (Map.Ordered.find &u &m) with | None | Some v end; quod idem est.
Qed.

End insertion. (* Multiset.Ordered.Law.insertion *)

Module removal. (* Multiset.Ordered.Law.removal *)

(* Multiset.Ordered.Law.removal.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (x : T A) (u : A),
      count u (remove a x)
      = Nat0.Fast.sub.saturating (count u x)
          (Support.iverson Nat0.Fast.Zero 1%nat0_fast (a == u)).
Proof.
  intros A E R O a x u.
  match &x : T with | introduction m end.
  unfold remove, count in |- *.
  match (&a == &u) with | true | false end |- c.
  - modus aequans (Setoid.Decidable.reflection &a &u), &c |- d.
    leibniz &d in |- *.
    unfold Support.iverson in |- *.
    match (Map.Ordered.find &u &m) with | None | Some n end |- f.
    + leibniz &f in |- *.
      quod idem est.
    + leibniz (saturating_decrement &n) in |- *.
      match (\decrement &n) with | None | Some n' end.
      * leibniz (Map.Ordered.Law.removal.absence &u &m) in |- *.
        quod idem est.
      * leibniz (Map.Ordered.Law.insertion.retrieval &u &n' &m) in |- *.
        quod idem est.
  - modus aequans (Setoid.Decidable.Law.equality.refutation &a &u), &c |- d.
    lemma n : \neg (&u = &a).
    {
      ipso &d.
    }
    unfold Support.iverson in |- *.
    match (Map.Ordered.find &a &m) with | None | Some k end.
    + match (Map.Ordered.find &u &m) with | None | Some v end; quod idem est.
    + match (\decrement &k) with | None | Some k' end.
      * leibniz (Map.Ordered.Law.removal.independence &u &a &m &n) in |- *.
        match (Map.Ordered.find &u &m) with | None | Some v end; quod idem est.
      * leibniz (Map.Ordered.Law.insertion.independence &u &a &k' &m &n) in |- *.
        match (Map.Ordered.find &u &m) with | None | Some v end; quod idem est.
Qed.

End removal. (* Multiset.Ordered.Law.removal *)

Module union. (* Multiset.Ordered.Law.union *)

(* Multiset.Ordered.Law.union.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : T A) (y : T A) (u : A),
      count u (union x y) = count u x \add count u y.
Proof.
  intros A E R O x y u.
  match &x : T with | introduction m1 end.
  match &y : T with | introduction m2 end.
  unfold union, count in |- *.
  leibniz (Map.Ordered.Law.union.retrieval (\add) &u &m1 &m2) in |- *.
  match (Map.Ordered.find &u &m1) with | None | Some a end;
    match (Map.Ordered.find &u &m2) with | None | Some b end; quod idem est.
Qed.

End union. (* Multiset.Ordered.Law.union *)

Module intersection. (* Multiset.Ordered.Law.intersection *)

(* Multiset.Ordered.Law.intersection.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : T A) (y : T A) (u : A),
      count u (intersection x y) = \min (count u x) (count u y).
Proof.
  intros A E R O x y u.
  match &x : T with | introduction m1 end.
  match &y : T with | introduction m2 end.
  unfold intersection, count in |- *.
  leibniz (Map.Ordered.Law.intersection.retrieval (\min) &u &m1 &m2) in |- *.
  match (Map.Ordered.find &u &m1) with | None | Some a end;
    match (Map.Ordered.find &u &m2) with | None | Some b end; try? [quod idem est].
  lemma facto
    : ((\min &a &b) \into \Nat0.Fast) = \min (&a \into \Nat0.Fast) (&b \into \Nat0.Fast).
  {
    unfold (\min) in |- *.
    let proof e
      : ((&b \into \Nat0.Fast) \precedes (&a \into \Nat0.Fast)) = (&b \precedes &a)
      := Identity.reflexivity _.
    leibniz &e in |- *.
    match (&b \precedes &a) with | true | false end; quod idem est.
  }
  ipso facto.
Qed.

(* Multiset.Ordered.Law.intersection.infimum *)
Theorem infimum
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : T A) (y : T A) (z : T A),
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
    match &h : Conjunction with | introduction zx zy end.
    intro u.
    leibniz (intersection.specification &x &y &u) in |- *.
    ipso
      (Ordered.Law.minimum.universality
        (count &u &z) (count &u &x) (count &u &y) (&zx &u) (&zy &u)).
Qed.

End intersection. (* Multiset.Ordered.Law.intersection *)

Module supremum. (* Multiset.Ordered.Law.supremum *)

(* Multiset.Ordered.Law.supremum.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : T A) (y : T A) (u : A),
      count u (supremum x y) = \max (count u x) (count u y).
Proof.
  intros A E R O x y u.
  match &x : T with | introduction m1 end.
  match &y : T with | introduction m2 end.
  unfold supremum, count in |- *.
  leibniz (Map.Ordered.Law.union.retrieval (\max) &u &m1 &m2) in |- *.
  match (Map.Ordered.find &u &m1) with | None | Some a end;
    match (Map.Ordered.find &u &m2) with | None | Some b end; try? [quod idem est].
  lemma facto
    : ((\max &a &b) \into \Nat0.Fast) = \max (&a \into \Nat0.Fast) (&b \into \Nat0.Fast).
  {
    unfold (\max) in |- *.
    let proof e
      : ((&a \into \Nat0.Fast) \precedes (&b \into \Nat0.Fast)) = (&a \precedes &b)
      := Identity.reflexivity _.
    leibniz &e in |- *.
    match (&a \precedes &b) with | true | false end; quod idem est.
  }
  ipso facto.
Qed.

(* Multiset.Ordered.Law.supremum.characterization *)
Theorem characterization
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : T A) (y : T A) (z : T A),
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
    match &h : Conjunction with | introduction xz yz end.
    intro u.
    leibniz (supremum.specification &x &y &u) in |- *.
    ipso
      (Ordered.Law.maximum.universality
        (count &u &z) (count &u &x) (count &u &y) (&xz &u) (&yz &u)).
Qed.

Module left. (* Multiset.Ordered.Law.supremum.left *)

Module distributivity. (* Multiset.Ordered.Law.supremum.left.distributivity *)

(* Multiset.Ordered.Law.supremum.left.distributivity.intersection *)
Theorem intersection
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : T A) (y : T A) (z : T A),
      intersection x (supremum y z) = supremum (intersection x y) (intersection x z).
Proof.
  intros A E R O x y z.
  lemma same
    : \forall (u : &A),
        count u (intersection &x (supremum &y &z))
        = count u (supremum (intersection &x &y) (intersection &x &z)).
  {
    intro u.
    leibniz
      -> (intersection.specification &x (supremum &y &z) &u),
      -> (supremum.specification &y &z &u),
      -> (supremum.specification (intersection &x &y) (intersection &x &z) &u),
      -> (intersection.specification &x &y &u),
      -> (intersection.specification &x &z &u)
      in |- *.
    ipso
      (Lattice.Law.equivalence.antisymmetry _ _
        (Lattice.Distributive.Law.meeting.left.distributivity.over.joining
          (count &u &x) (count &u &y) (count &u &z))).
  }
  ipso (equality.extensionality _ _ &same).
Qed.

End distributivity. (* Multiset.Ordered.Law.supremum.left.distributivity *)

End left. (* Multiset.Ordered.Law.supremum.left *)

End supremum. (* Multiset.Ordered.Law.supremum *)

Module difference. (* Multiset.Ordered.Law.difference *)

(* Multiset.Ordered.Law.difference.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : T A) (y : T A) (u : A),
      count u (difference x y) = Nat0.Fast.sub.saturating (count u x) (count u y).
Proof.
  intros A E R O x y u.
  match &x : T with | introduction m1 end.
  match &y : T with | introduction m2 end.
  unfold difference in |- *.
  let proof r
    := filtered
        (\fun (a : &A) (_ : Multiplicity) .
          Support.test Nat0.Fast.Zero
            (Nat0.Fast.sub.saturating
              (count a (Multiset.Ordered.introduction &m1))
              (count a (Multiset.Ordered.introduction &m2))))
        &u (Map.Ordered.union Nat.Fast.sub.saturating &m1 &m2).
  unfold count at 1 in |- *.
  leibniz &r in |- *.
  leibniz (Map.Ordered.Law.union.retrieval Nat.Fast.sub.saturating &u &m1 &m2) in |- *.
  simpl.
  match (Map.Ordered.find &u &m1) with | None | Some c end;
    match (Map.Ordered.find &u &m2) with | None | Some b end; try? [quod idem est].
  match (Nat0.Fast.sub.saturating (&c \into \Nat0.Fast) (&b \into \Nat0.Fast)) : Nat0.Fast with
  | Zero
  | Positive d
  end |- e.
  - quod idem est.
  - ipso (congru (\into \Nat0.Fast), (surplus &c &b &d &e)).
Qed.

End difference. (* Multiset.Ordered.Law.difference *)

Module inclusion. (* Multiset.Ordered.Law.inclusion *)

(* Multiset.Ordered.Law.inclusion.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : T A) (y : T A),
      x \included_in y
      \Biconditional (\forall (a : A), count a x <= count a y).
Proof.
  intros A E R O x y.
  ipso (Biconditional.Law.reflexivity _).
Qed.

(* Multiset.Ordered.Law.inclusion.reflection *)
Theorem reflection
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : T A) (y : T A),
      test.included x y = true \Biconditional (\forall (a : A), count a x <= count a y).
Proof.
  intros A E R O x y.
  let proof r
    : test.included &x &y = true \Biconditional difference &x &y = \empty
    := equality.reflection (difference &x &y) \empty.
  divide et impera.
  - intros i a.
    modus aequans &r, &i |- k.
    let proof e
      : count &a (difference &x &y) = count &a \empty
      := congru (count &a), &k.
    leibniz
      -> (difference.specification &x &y &a),
      -> (empty.counting &a)
      in &e.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in &e |- *.
    ipso (modus aequans (Nat0.Law.subtraction.saturating.zero.specification _ _), &e).
  - intro l.
    lemma same : \forall (a : &A), count a (difference &x &y) = count a \empty.
    {
      intro a.
      leibniz
        -> (difference.specification &x &y &a),
        -> (empty.counting &a)
        in |- *.
      let proof h := &l &a.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in &h |- *.
      ipso (Nat0.Law.subtraction.saturating.truncation &h).
    }
    ipso (modus aequans &r, (equality.extensionality _ _ &same)).
Qed.

(* Multiset.Ordered.Law.inclusion.reflexivity *)
Theorem reflexivity
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : T A), x \included_in x.
Proof.
  intros A E R O x.
  intro a.
  ipso (Closure.Reflexive.Law.reflexivity (count &a &x)).
Qed.

(* Multiset.Ordered.Law.inclusion.transitivity *)
Theorem transitivity
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : T A) (y : T A) (z : T A),
      x \included_in y -> y \included_in z -> x \included_in z.
Proof.
  intros A E R O x y z xy yz.
  intro a.
  ipso (Closure.Reflexive.Law.transitivity _ _ _ (&xy &a) (&yz &a)).
Qed.

(* Two multisets included in each other are the same multiset. *)
(* Multiset.Ordered.Law.inclusion.antisymmetry *)
Theorem antisymmetry
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : T A) (y : T A),
      x \included_in y -> y \included_in x -> x = y.
Proof.
  intros A E R O x y xy yx.
  lemma same : \forall (a : &A), count a &x = count a &y.
  {
    intro a.
    ipso (Antisymmetric.antisymmetry (count &a &x) (count &a &y) (&xy &a) (&yx &a)).
  }
  ipso (equality.extensionality &x &y &same).
Qed.

(* Multiset.Ordered.Law.inclusion.bottom *)
Theorem bottom
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : T A), \empty \included_in x.
Proof.
  intros A E R O x.
  intro a.
  leibniz (empty.counting &a) in |- *.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
  ipso (Nat0.Law.order.bottom (count &a &x \into \Nat0)).
Qed.

End inclusion. (* Multiset.Ordered.Law.inclusion *)

Module membership. (* Multiset.Ordered.Law.membership *)

(* Multiset.Ordered.Law.membership.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (x : T A),
      test.member a x = true \Biconditional \neg (count a x = Nat0.Fast.Zero).
Proof.
  intros A E R O a x.
  match &x : T with | introduction m end.
  unfold test.member, Map.Ordered.test.member, count in |- *.
  match (Map.Ordered.find &a &m) with | None | Some n end.
  - divide et impera.
    + quod est absurdum.
    + intro h.
      ex (&h (refl Nat0.Fast.Zero)) quodlibet.
  - divide et impera.
    + quod est absurdum.
    + intro h.
      quod idem est.
Qed.

(* Multiset.Ordered.Law.membership.reflection *)
Theorem reflection
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (x : T A),
      Assert (test.member a x) \Biconditional Contains a x.
Proof.
  intros A E R O a x.
  ipso
    (Biconditional.Law.transitivity
      (Assert.Law.specification (test.member &a &x)) (membership.specification &a &x)).
Qed.

End membership. (* Multiset.Ordered.Law.membership *)

Module distinct. (* Multiset.Ordered.Law.distinct *)

(* Multiset.Ordered.Law.distinct.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : T A) (u : A),
      count u (distinct x)
      = Support.iverson Nat0.Fast.Zero 1%nat0_fast (test.member u x).
Proof.
  intros A E R O x u.
  match &x : T with | introduction m end.
  unfold distinct, count, test.member, Map.Ordered.test.member in |- *.
  leibniz (Map.Ordered.Law.mapping.search ((\left) Nat.Fast.Unity) &u &m) in |- *.
  match (Map.Ordered.find &u &m) with | None | Some n end; quod idem est.
Qed.

End distinct. (* Multiset.Ordered.Law.distinct *)

Module filtering. (* Multiset.Ordered.Law.filtering *)

(* Multiset.Ordered.Law.filtering.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (p : A -> \Bool) (x : T A) (u : A),
      count u (filter p x) = Support.iverson Nat0.Fast.Zero (count u x) (p u).
Proof.
  intros A E R O p x u.
  match &x : T with | introduction m end.
  unfold filter, count in |- *.
  leibniz (filtered (\fun (a : &A) (_ : Multiplicity) . &p a) &u &m) in |- *.
  match (Map.Ordered.find &u &m) with | None | Some n end;
    match (&p &u) with | true | false end; quod idem est.
Qed.

End filtering. (* Multiset.Ordered.Law.filtering *)

Module size. (* Multiset.Ordered.Law.size *)

(* Multiset.Ordered.Law.size.additivity *)
Theorem additivity
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : T A) (y : T A),
      \cardinality (union x y) = \cardinality x \add \cardinality y.
Proof.
  intros A E R O x y.
  match &x : T with | introduction m1 end.
  match &y : T with | introduction m2 end.
  let proof s
    := merging
        (&m1 \into \List[&A \Product Multiplicity]) (&m2 \into \List[&A \Product Multiplicity]).
  leibniz (symm (Map.Ordered.Law.union.conversion (\add) &m1 &m2)) in &s.
  ipso &s.
Qed.

(* Multiset.Ordered.Law.size.insertion *)
Theorem insertion
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (x : T A),
      \cardinality (insert a x) = (\increment \cardinality x).
Proof.
  intros A E R O a x.
  lemma k : insert &a &x = union (singleton &a) &x.
  {
    lemma same : \forall (u : &A), count u (insert &a &x) = count u (union (singleton &a) &x).
    {
      intro u.
      leibniz
        -> (insertion.specification &a &x &u),
        -> (union.specification (singleton &a) &x &u),
        -> (singleton.specification &a &u)
        in |- *.
      ipso (Nat0.Fast.Law.addition.commutativity _ _).
    }
    ipso (equality.extensionality _ _ &same).
  }
  leibniz
    -> &k,
    -> (size.additivity (singleton &a) &x)
    in |- *.
  let proof o
    : \cardinality (singleton &a) = 1%nat0_fast
    := Identity.reflexivity _.
  leibniz &o in |- *.
  mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
  ipso (symm (Nat0.Law.incrementation.specification ((\cardinality &x) \into \Nat0))).
Qed.

End size. (* Multiset.Ordered.Law.size *)

Module conversion. (* Multiset.Ordered.Law.conversion *)

Module from. (* Multiset.Ordered.Law.conversion.from *)

Module accumulator. (* Multiset.Ordered.Law.conversion.from.accumulator *)

(* Inserting the elements of [l] into [x] adds their count to the count in [x]. *)
(* Multiset.Ordered.Law.conversion.from.accumulator.generality *)
Lemma generality
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (u : A) (l : \List[A]) (x : T A),
      count u (List.fold.left (\swap insert) x l)
      = count u x \add List.count (\fun (b : A) . (b == u)) l.
Proof.
  intros A E R O u l.
  match &l with | Nil | Cons a (l' by IH) end by List.induction.
  - intro x.
    unfold List.fold.left, List.count in |- *.
    match (Nat0.Fast.Law.addition.identity (count &u &x)) : Conjunction with
    | introduction _ r
    end.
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
        = Support.iverson Nat0.Fast.Zero 1%nat0_fast (&a == &u)
      := List.Law.counting.replication _ 1%nat0_fast &a.
    leibniz
      -> &f,
      -> (&IH (insert &a &x)),
      -> (insertion.specification &a &x &u),
      -> &e,
      -> &s
      in |- *.
    ipso
      (Nat0.Fast.Law.addition.associativity
        (count &u &x)
        (Support.iverson Nat0.Fast.Zero 1%nat0_fast (&a == &u))
        (List.count (\fun (b : &A) . (b == &u)) &l')).
Qed.

End accumulator. (* Multiset.Ordered.Law.conversion.from.accumulator *)

(* Multiset.Ordered.Law.conversion.from.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (l : \List[A]) (u : A),
      count u (l \into T A) = List.count (\fun (b : A) . (b == u)) l.
Proof.
  intros A E R O l u.
  match
    (Nat0.Fast.Law.addition.identity (List.count (\fun (b : &A) . (b == &u)) &l)) : Conjunction with
  | introduction z _
  end.
  euclid count &u (&l \into T &A)
    = (count &u \empty) \add (List.count (\fun (b : &A) . (b == &u)) &l)
        per conversion.from.accumulator.generality &u &l \empty
    = Nat0.Fast.Zero \add (List.count (\fun (b : &A) . (b == &u)) &l)
        per empty.counting &u
    = List.count (\fun (b : &A) . (b == &u)) &l
        per &z.
Qed.

End from. (* Multiset.Ordered.Law.conversion.from *)

Module into. (* Multiset.Ordered.Law.conversion.into *)

Module list. (* Multiset.Ordered.Law.conversion.into.list *)

(* Multiset.Ordered.Law.conversion.into.list.computation *)
Theorem computation
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (m : Map.Ordered A Multiplicity),
      (Multiset.Ordered.introduction m) \into \List[A]
      = (m \into \List[A \Product Multiplicity])
        \bind (\fun (p : A \Product Multiplicity) .
                List.replicate ((\pi_2 p) \into \Nat0.Fast) (\pi_1 p)).
Proof.
  intros A E R O m.
  quod idem est.
Qed.

End list. (* Multiset.Ordered.Law.conversion.into.list *)

(* Multiset.Ordered.Law.conversion.into.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : T A) (u : A),
      List.count (\fun (b : A) . (b == u)) (x \into \List[A]) = count u x.
Proof.
  intros A E R O x u.
  match &x : T with | introduction m end.
  apply \delta-reduction count to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  leibniz (Map.Ordered.Law.conversion.search &u &m) in |- *.
  leibniz
    (expansion &u (&m \into \List[&A \Product Multiplicity]) (Map.Ordered.Law.conversion.order &m))
    in |- *.
  leibniz (list.computation &m) in |- *.
  let ps := &m \into \List[&A \Product Multiplicity] in |- *.
  let proof ps := &ps.
  extro &ps.
  intro ps.
  match &ps with | Nil | Cons q (ps' by IH) end by List.induction.
  - quod idem est.
  - let proof b
      : (&q :: &ps')
          \bind (\fun (p : &A \Product Multiplicity) .
                  List.replicate ((\pi_2 p) \into \Nat0.Fast) (\pi_1 p))
        = List.replicate ((\pi_2 &q) \into \Nat0.Fast) (\pi_1 &q)
          ++ (&ps'
              \bind (\fun (p : &A \Product Multiplicity) .
                      List.replicate ((\pi_2 p) \into \Nat0.Fast) (\pi_1 p)))
      := List.Law.binding.case.recurrence &q &ps'
          (\fun (p : &A \Product Multiplicity) . List.replicate ((\pi_2 p) \into \Nat0.Fast) (\pi_1 p)).
    leibniz &b in |- *.
    leibniz
      (List.Law.counting.additivity.over.concatenation
        (\fun (b : &A) . (b == &u))
        (List.replicate ((\pi_2 &q) \into \Nat0.Fast) (\pi_1 &q))
        (&ps'
          \bind (\fun (p : &A \Product Multiplicity) .
                  List.replicate ((\pi_2 p) \into \Nat0.Fast) (\pi_1 p))))
      in |- *.
    leibniz &IH in |- *.
    let proof r
      : List.count (\fun (b : &A) . (b == &u))
          (List.replicate ((\pi_2 &q) \into \Nat0.Fast) (\pi_1 &q))
        = Support.iverson Nat0.Fast.Zero ((\pi_2 &q) \into \Nat0.Fast) ((\pi_1 &q) == &u)
      := List.Law.counting.replication _ ((\pi_2 &q) \into \Nat0.Fast) (\pi_1 &q).
    leibniz &r in |- *.
    ipso (List.Law.folding.map.case.recurrence _ _ _ _ _).
Qed.

End into. (* Multiset.Ordered.Law.conversion.into *)

End conversion. (* Multiset.Ordered.Law.conversion *)

Module iteration. (* Multiset.Ordered.Law.iteration *)

(* Multiset.Ordered.Law.iteration.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (x : T A),
      List.collect (Iterable.seed x) = x \into \List[A].
Proof.
  intros A E R O x.
  ipso (List.Law.collection.identity (&x \into \List[&A])).
Qed.

End iteration. (* Multiset.Ordered.Law.iteration *)

Module order. (* Multiset.Ordered.Law.order *)

Module strict. (* Multiset.Ordered.Law.order.strict *)

(* Multiset.Ordered.Law.order.strict.reflection *)
Theorem reflection
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : T A) (y : T A),
      precedes x y = true \Biconditional Precedes x y.
Proof.
  intros A E R O x y.
  match &x : T with | introduction m1 end.
  match &y : T with | introduction m2 end.
  ipso (Ordered.reflection &m1 &m2).
Qed.

(* Multiset.Ordered.Law.order.strict.irreflexivity *)
Theorem irreflexivity
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (x : T A),
      \neg (Precedes x x).
Proof.
  intros A E R O x.
  match &x : T with | introduction m end.
  ipso (Ordered.irreflexivity &m).
Qed.

(* Multiset.Ordered.Law.order.strict.transitivity *)
Theorem transitivity
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : T A) (y : T A) (z : T A),
      Precedes x y -> Precedes y z -> Precedes x z.
Proof.
  intros A E R O x y z.
  match &x : T with | introduction m1 end.
  match &y : T with | introduction m2 end.
  match &z : T with | introduction m3 end.
  ipso (Ordered.transitivity &m1 &m2 &m3).
Qed.

(* Multiset.Ordered.Law.order.strict.trichotomy *)
Theorem trichotomy
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : T A) (y : T A),
      Precedes x y \Disjunction x = y \Disjunction Precedes y x.
Proof.
  intros A E R O x y.
  match &x : T with | introduction m1 end.
  match &y : T with | introduction m2 end.
  match (Ordered.trichotomy &m1 &m2) : Disjunction with
  | introduction_left before
  | introduction_right rest
  end.
  - ipso (&before \disj _).
  - match &rest : Disjunction with | introduction_left e | introduction_right after end.
    + ipso (_ \disj ((congru Multiset.Ordered.introduction, &e) \disj _)).
    + ipso (_ \disj (_ \disj &after)).
Qed.

End strict. (* Multiset.Ordered.Law.order.strict *)

End order. (* Multiset.Ordered.Law.order *)

End Law. (* Multiset.Ordered.Law *)

End Ordered. (* Multiset.Ordered *)

#[export]
Abbreviation Ordered := Ordered.T.

End Multiset. (* Multiset *)

Export (notations) Multiset.Ordered.

#[export]
Existing Instance Multiset.Ordered.Multiset_Ordered_into_list.

#[export]
Existing Instance Multiset.Ordered.List_into_multiset_ordered.

#[export]
Existing Instance Multiset.Ordered.Multiset_Ordered_iterable.

#[export]
Existing Instance Multiset.Ordered.Multiset_Ordered_sized.

#[export]
Existing Instance Multiset.Ordered.Multiset_Ordered_inclusion.

#[export]
Existing Instance Multiset.Ordered.Multiset_Ordered_emptiable.

(* Two multisets are equal when they hold every element equally often, which [==] decides. *)
#[export]
Instance Multiset_Ordered_comparable
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      Comparable (Multiset.Ordered A) :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Setoid.Decidable.equal_to := @Multiset.Ordered.equal_to A E R O
      ; Setoid.Decidable.reflection := @Multiset.Ordered.Law.equality.reflection A E R O |}).

#[export]
Instance Multiset_Ordered_hash
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} {X : Hash A},
      Hash (Multiset.Ordered A) :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) (X : Hash A) .
    ({| Hash.absorb :=
          \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) .
            Multiset.Ordered.hash.absorb |}).

(* Multisets are ordered lexicographically by their elements and counts, the elements in
 * increasing order.
 *)
#[export]
Instance Multiset_Ordered_ordered
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      Ordered (@Multiset.Ordered.Precedes A E R O) :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Ordered.precedes      := @Multiset.Ordered.precedes A E R O
      ; Ordered.reflection    := Multiset.Ordered.Law.order.strict.reflection
      ; Ordered.irreflexivity := Multiset.Ordered.Law.order.strict.irreflexivity
      ; Ordered.transitivity  := Multiset.Ordered.Law.order.strict.transitivity
      ; Ordered.trichotomy    := Multiset.Ordered.Law.order.strict.trichotomy |}).

(* A multiset contains the elements that occur in it at least once. *)
#[export]
Instance Multiset_Ordered_container
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop}
      {O : Ordered R}, Container (Multiset.Ordered A) A :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Container.Contains := @Multiset.Ordered.Contains A E R O |}).

#[export]
Instance Multiset_Ordered_included_partial_order
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      Order.Partial ((\included_in) : Multiset.Ordered A -> Multiset.Ordered A -> \Prop) :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Order.Partial.pre_order :=
          {| Order.Pre.reflexivity :=
              {| Reflexive.reflexivity := Multiset.Ordered.Law.inclusion.reflexivity |}
          ; Order.Pre.transitivity :=
              {| Transitive.transitivity := Multiset.Ordered.Law.inclusion.transitivity |} |}
      ; Order.Partial.antisymmetry :=
          {| Antisymmetric.antisymmetry := Multiset.Ordered.Law.inclusion.antisymmetry |} |}).

(* Under inclusion, [intersection] is the greatest lower bound and [supremum] the least upper
 * bound.
 *)
#[export]
Instance Multiset_Ordered_intersection_supremum_lattice
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      Lattice ((\included_in) : Multiset.Ordered A -> Multiset.Ordered A -> \Prop)
        (@Multiset.Ordered.intersection A E R O) (@Multiset.Ordered.supremum A E R O) :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Lattice.pre_order :=
          {| Order.Pre.reflexivity :=
              {| Reflexive.reflexivity := Multiset.Ordered.Law.inclusion.reflexivity |}
          ; Order.Pre.transitivity :=
              {| Transitive.transitivity := Multiset.Ordered.Law.inclusion.transitivity |} |}
      ; Lattice.infimum := Multiset.Ordered.Law.intersection.infimum
      ; Lattice.supremum := Multiset.Ordered.Law.supremum.characterization |}).

(* The empty multiset is included in every multiset. *)
#[export]
Instance Multiset_Ordered_intersection_supremum_bounded_below_lattice
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      Lattice.Bounded.Below ((\included_in) : Multiset.Ordered A -> Multiset.Ordered A -> \Prop)
        (@Multiset.Ordered.intersection A E R O) (@Multiset.Ordered.supremum A E R O)
        \empty :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Lattice.Bounded.Below.lattice := Multiset_Ordered_intersection_supremum_lattice
      ; Lattice.Bounded.Below.bottom := Multiset.Ordered.Law.inclusion.bottom |}).

#[export]
Instance Multiset_Ordered_intersection_supremum_distributive_lattice
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      Lattice.Distributive ((\included_in) : Multiset.Ordered A -> Multiset.Ordered A -> \Prop)
        (@Multiset.Ordered.intersection A E R O) (@Multiset.Ordered.supremum A E R O) :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Lattice.Distributive.lattice := Multiset_Ordered_intersection_supremum_lattice
      ; Lattice.Distributive.distributivity :=
          \fun (x : Multiset.Ordered A) (y : Multiset.Ordered A) (z : Multiset.Ordered A) .
            Identity.Leibniz
              (Lattice.EquivalentTo
                (Multiset.Ordered.intersection x (Multiset.Ordered.supremum y z)))
              (Multiset.Ordered.Law.supremum.left.distributivity.intersection x y z)
              (Lattice.Law.equivalence.reflexivity _) |}).
