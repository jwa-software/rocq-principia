(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Relation.Lattice.
From Principia Require Import Relation.Symmetric.
From Principia Require Import Tactic.EX_FALSO_QUODLIBET.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Collection.Map.
From Principia Require Import Types.Collection.Map.Avl.
From Principia Require Import Types.Collection.Map.Avl.Annotated.
From Principia Require Import Types.Derived.Support.
From Principia Require Import Types.Former.Assert.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat.Fast.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Number.Nat0.Fast.
From Principia Require Import Types.Typeclass.Add.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Container.
From Principia Require Import Types.Typeclass.Emptiable.
From Principia Require Import Types.Typeclass.Inclusion.
From Principia Require Import Types.Typeclass.Increment.
From Principia Require Import Types.Typeclass.Into.
From Principia Require Import Types.Typeclass.Iterable.
From Principia Require Import Types.Typeclass.Monad.
From Principia Require Import Types.Typeclass.Mul.
From Principia Require Import Types.Typeclass.Not.
From Principia Require Import Types.Typeclass.Or.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Setoid.
From Principia Require Import Types.Typeclass.Sized.

#[local]
Unset Elimination Schemes.

(* A multiset holds each element some number of times. *)
Module Multiset. (* Multiset *)

(* How many times an element occurs, never zero; [T]'s ctor holds it, so it stands first. *)
#[local]
Abbreviation Multiplicity := \Nat.Fast (only parsing).

(* A multiset of elements compared by the equivalence that [==] decides. *)
(* Multiset.T *)
Inductive T (A : \Universe) {R : A -> A -> \Prop} {D : \Setoid.Decidable R} : \Universe :=
  | introduction
      : \forall (l : \List[A \Product Multiplicity]),
          Assert (@List.test.distinct _ _ (@Map.keyed A R D Multiplicity) l) -> T A.

#[global]
Arguments introduction {A} {R} {D} l p.

#[export]
Abbreviation Multiset := T.

#[global]
Bind Scope principia_multiset_scope with Multiset.T.

#[local]
Open Scope principia_nat0_fast_scope.
#[local]
Open Scope principia_list_scope.

(* The multiset with no element. *)
(* Multiset.empty *)
(* [\forall {A : \Universe} {R : A -> A -> \Prop}, \Setoid.Decidable R -> Multiset A] *)
Definition empty := \fun {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} .
  @Multiset.introduction A R D [] \verum.

(* The empty multiset. *)
#[global]
Notation "{}" := (@Emptiable.empty (T _) _)
  : principia_multiset_scope.

#[export]
Instance Multiset_emptiable
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R}, Emptiable (T A) :=
  \fun (A : \Universe) (R : A -> A -> \Prop) (D : \Setoid.Decidable R) .
    ({| Emptiable.empty := @Multiset.empty A R D |}).

(* How many times [a] occurs in [x]. *)
(* Multiset.count *)
(* [\forall {A : \Universe} {R : A -> A -> \Prop},
 *    \Setoid.Decidable R -> A -> Multiset A -> \Nat0.Fast]
 *)
Definition count
  := \fun {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (a : A) (x : T A) .
  match x with
  | Multiset.introduction l _ =>
      List.fold.map (\add) Nat0.Fast.Zero
        (\fun (p : A \Product Multiplicity) .
          Support.iverson Nat0.Fast.Zero ((\pi_2 p) \into \Nat0.Fast) ((\pi_1 p) == a))
        l
  end.

(* [x] with [a] held [n] times, however often it was held before. *)
(* Multiset.assign *)
(* [\forall {A : \Universe} {R : A -> A -> \Prop},
 *    \Setoid.Decidable R -> A -> \Nat0.Fast -> Multiset A -> Multiset A]
 *)
Definition assign
  := \fun {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (a : A) (n : \Nat0.Fast)
      (x : T A) .
  match x with
  | Multiset.introduction l d =>
      match n with
      | Nat0.Fast.Zero =>
          Multiset.introduction (Map.list.remove a l)
            (Biconditional.Law.backward.elimination
              (Assert.Law.specification _)
              (Map.Law.list.removal.distinctness a l
                (Biconditional.Law.forward.elimination (Assert.Law.specification _) d)))
      | Nat0.Fast.Positive m =>
          Multiset.introduction ((a \product m) :: Map.list.remove a l)
            (Biconditional.Law.backward.elimination
              (Assert.Law.specification _)
              (Map.Law.list.removal.insertion (a \product m) l
                (Biconditional.Law.forward.elimination (Assert.Law.specification _) d)))
      end
  end.

(* Multiset.singleton *)
(* [\forall {A : \Universe} {R : A -> A -> \Prop}, \Setoid.Decidable R -> A -> Multiset A] *)
Definition singleton
  := \fun {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (a : A) .
  @Multiset.introduction A R D ((a \product Nat.Fast.Unity) :: []) \verum.

(* One occurrence more of [a]. *)
(* Multiset.insert *)
(* [\forall {A : \Universe} {R : A -> A -> \Prop},
 *    \Setoid.Decidable R -> A -> Multiset A -> Multiset A]
 *)
Definition insert
  := \fun {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (a : A) (x : T A) .
  assign a (\increment count a x) x.

(* One occurrence fewer of [a], and none still where [a] has none. *)
(* Multiset.remove *)
(* [\forall {A : \Universe} {R : A -> A -> \Prop},
 *    \Setoid.Decidable R -> A -> Multiset A -> Multiset A]
 *)
Definition remove
  := \fun {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (a : A) (x : T A) .
  assign a (Nat0.Fast.sub.saturating (count a x) 1) x.

(* The number of elements, each counted as often as it occurs. *)
(* Multiset.size *)
(* [\forall {A : \Universe} {R : A -> A -> \Prop}, \Setoid.Decidable R -> Multiset A ->
 *   \Nat0.Fast]
 *)
Definition size
  := \fun {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (x : T A) .
  match x with
  | Multiset.introduction l _ =>
      List.fold.map (\add) Nat0.Fast.Zero
        (\fun (p : A \Product Multiplicity) . ((\pi_2 p) \into \Nat0.Fast)) l
  end.

#[export]
Instance Multiset_sized
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R}, Sized (T A) :=
  \fun (A : \Universe) (R : A -> A -> \Prop) (D : \Setoid.Decidable R) .
    ({| Sized.cardinality := @size A R D |}).

(* Each element as often as in [x] and [y] together. *)
(* Multiset.union *)
(* [\forall {A : \Universe} {R : A -> A -> \Prop},
 *    \Setoid.Decidable R -> Multiset A -> Multiset A -> Multiset A]
 *)
Definition union
  := \fun {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (x : T A) (y : T A) .
  match y with
  | Multiset.introduction l _ =>
      List.fold.left
        (\fun (z : T A) (p : A \Product Multiplicity) .
          assign (\pi_1 p) (count (\pi_1 p) z \add ((\pi_2 p) \into \Nat0.Fast)) z)
        x l
  end.

(* [y] with each element of [x] held as often as [g] gives for it. *)
(* Multiset.tabulate *)
(* [\forall {A : \Universe} {R : A -> A -> \Prop},
 *    \Setoid.Decidable R -> (A -> \Nat0.Fast) -> Multiset A -> Multiset A -> Multiset A]
 *)
Definition tabulate
  := \fun {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (g : A -> \Nat0.Fast)
      (y : T A) (x : T A) .
  match x with
  | Multiset.introduction l _ =>
      List.fold.left
        (\fun (z : T A) (p : A \Product Multiplicity) . assign (\pi_1 p) (g (\pi_1 p)) z) y l
  end.

(* Each element as often as in [x] or in [y], whichever is less. *)
(* Multiset.intersection *)
(* [\forall {A : \Universe} {R : A -> A -> \Prop},
 *    \Setoid.Decidable R -> Multiset A -> Multiset A -> Multiset A]
 *)
Definition intersection
  := \fun {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (x : T A) (y : T A) .
  tabulate (\fun (k : A) . \min (count k x) (count k y)) \empty x.

(* Each element as often as in [x] or in [y], whichever is more. *)
(* Multiset.supremum *)
(* [\forall {A : \Universe} {R : A -> A -> \Prop},
 *    \Setoid.Decidable R -> Multiset A -> Multiset A -> Multiset A]
 *)
Definition supremum
  := \fun {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (x : T A) (y : T A) .
  tabulate (\fun (k : A) . \max (count k x) (count k y)) x y.

(* Each count of [x] less the count in [y], down to zero at most. *)
(* Multiset.difference *)
(* [\forall {A : \Universe} {R : A -> A -> \Prop},
 *    \Setoid.Decidable R -> Multiset A -> Multiset A -> Multiset A]
 *)
Definition difference
  := \fun {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (x : T A) (y : T A) .
  tabulate (\fun (k : A) . Nat0.Fast.sub.saturating (count k x) (count k y)) \empty x.

(* Every element occurs in [x] at most as often as in [y]. *)
#[export]
Instance Multiset_inclusion
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R}, Inclusion (T A) :=
  \fun (A : \Universe) (R : A -> A -> \Prop) (D : \Setoid.Decidable R) .
    ({| Inclusion.IncludedIn :=
          \fun (x : T A) (y : T A) .
            \forall (a : A), count a x <= count a y |}).

(* [a] occurs in [x] at least once. *)
(* Multiset.Contains *)
(* [\forall {A : \Universe} {R : A -> A -> \Prop},
 *    \Setoid.Decidable R -> A -> Multiset A -> \Prop]
 *)
Definition Contains
  := \fun {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (a : A) (x : T A) .
  \neg (count a x = Nat0.Fast.Zero).

(* Every element occurs in [x] as often as in [y]. *)
(* Multiset.EquivalentTo *)
(* [\forall {A : \Universe} {R : A -> A -> \Prop},
 *    \Setoid.Decidable R -> Multiset A -> Multiset A -> \Prop]
 *)
Definition EquivalentTo
  := \fun {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (x : T A) (y : T A) .
  \forall (a : A), count a x = count a y.

Module test. (* Multiset.test *)

(* Whether [a] occurs in [x] at least once. *)
(* Multiset.test.member *)
(* [\forall {A : \Universe} {R : A -> A -> \Prop}, \Setoid.Decidable R -> A -> Multiset A ->
 *   \Bool]
 *)
Definition member
  := \fun {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (a : A) (x : T A) .
  Support.test Nat0.Fast.Zero (count a x).

(* [x] is a submultiset of [y] when nothing of [x] is left after [y] is taken away. *)
(* Multiset.test.included *)
(* [\forall {A : \Universe} {R : A -> A -> \Prop},
 *    \Setoid.Decidable R -> Multiset A -> Multiset A -> \Bool]
 *)
Definition included
  := \fun {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (x : T A) (y : T A) .
  match difference x y with
  | Multiset.introduction List.Nil _        => true
  | Multiset.introduction (List.Cons _ _) _ => false
  end.

End test. (* Multiset.test *)

(* Whether every element occurs in [x] as often as in [y]. *)
(* Multiset.equal_to *)
(* [\forall {A : \Universe} {R : A -> A -> \Prop},
 *    \Setoid.Decidable R -> Multiset A -> Multiset A -> \Bool]
 *)
Definition equal_to
  := \fun {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (x : T A) (y : T A) .
  test.included x y \and test.included y x.

(* Each element of [x] once. *)
(* Multiset.distinct *)
(* [\forall {A : \Universe} {R : A -> A -> \Prop},
 *    \Setoid.Decidable R -> Multiset A -> Multiset A]
 *)
Definition distinct
  := \fun {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (x : T A) .
  tabulate
    (\fun (k : A) .
      Support.iverson Nat0.Fast.Zero 1 (test.member k x))
    \empty x.

(* The occurrences of the elements [p] accepts. *)
(* Multiset.filter *)
(* [\forall {A : \Universe} {R : A -> A -> \Prop},
 *    \Setoid.Decidable R -> (A -> \Bool) -> Multiset A -> Multiset A]
 *)
Definition filter
  := \fun {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (p : A -> \Bool)
    (x : T A) .
  tabulate (\fun (k : A) . Support.iverson Nat0.Fast.Zero (count k x) (p k)) \empty x.

(* Each element as many times as it occurs. *)
#[export]
Instance Multiset_into_list
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R}, T A \Into \List[A] :=
  \fun (A : \Universe) (R : A -> A -> \Prop) (D : \Setoid.Decidable R) .
    ({| Into.into :=
        \fun (x : T A) .
          match x with
          | Multiset.introduction l _ =>
              l \bind (\fun (p : A \Product Multiplicity) . List.replicate ((\pi_2 p) \into \Nat0.Fast) (\pi_1 p))
          end |}).

(* Each element of [l] inserted in turn. *)
#[export]
Instance List_into_multiset
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R}, \List[A] \Into T A :=
  \fun (A : \Universe) (R : A -> A -> \Prop) (D : \Setoid.Decidable R) .
    ({| Into.into :=
        \fun (l : \List[A]) .
          List.fold.left (\swap insert) \empty l |}).

(* The multiset of the elements written, each as often as it is written: [{ 1, 1, 2 }] holds
 * [1] twice.
 *)
#[global]
Notation "{ x , .. , y }" :=
  ((List.Cons x .. (List.Cons y List.Nil) ..) \into T _)
  : principia_multiset_scope.

(* Walking a multiset visits each element as many times as it occurs. *)
#[export]
Instance Multiset_iterable
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R}, Iterable (T A) A :=
  \fun (A : \Universe) (R : A -> A -> \Prop) (D : \Setoid.Decidable R) .
    ({| Iterable.State := \List[A]
      ; Iterable.seed := \fun (x : T A) . x \into \List[A]
      ; Iterable.iterator :=
          {| Iterator.next := \fun (l : \List[A]) . List.pop l ; Iterator.wf := List.wf |} |}).

Module Law. (* Multiset.Law *)

Module counting. (* Multiset.Law.counting *)

(* Related elements occur equally often. *)
(* Multiset.Law.counting.respect *)
Lemma respect
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (a : A) (b : A)
      (x : T A),
      R a b -> count a x = count b x.
Proof.
  intros A R D a b x r.
  match &x : Multiset with | introduction l d end.
  lemma same
    : \forall (p : &A \Product Multiplicity), p \in &l ->
        Support.iverson Nat0.Fast.Zero ((\pi_2 p) \into \Nat0.Fast) ((\pi_1 p) == &a)
        = Support.iverson Nat0.Fast.Zero ((\pi_2 p) \into \Nat0.Fast) ((\pi_1 p) == &b).
  {
    intros p c.
    leibniz
      -> (Setoid.Decidable.Law.equality.symmetry (\pi_1 &p) &a),
      -> (Setoid.Decidable.Law.equality.symmetry (\pi_1 &p) &b),
      -> (Setoid.Decidable.Law.equality.respect &a &b (\pi_1 &p) &r)
      in |- *.
    quod idem est.
  }
  ipso (List.Law.folding.map.extensionality (\add) Nat0.Fast.Zero _ _ &l &same).
Qed.

(* Taking away the occurrences of [k] leaves none of an element related to [k] and the count
 * of every other element as it was.
 *)
(* Multiset.Law.counting.removal *)
#[local]
Lemma removal
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (k : A) (u : A)
      (l : \List[A \Product Multiplicity]),
      List.fold.map (\add) Nat0.Fast.Zero
        (\fun (p : A \Product Multiplicity) .
          Support.iverson Nat0.Fast.Zero ((\pi_2 p) \into \Nat0.Fast) ((\pi_1 p) == u))
        (Map.list.remove k l)
      = Support.iverson
          (List.fold.map (\add) Nat0.Fast.Zero
            (\fun (p : A \Product Multiplicity) .
              Support.iverson Nat0.Fast.Zero ((\pi_2 p) \into \Nat0.Fast) ((\pi_1 p) == u))
            l)
          Nat0.Fast.Zero (k == u).
Proof.
  intros A R D k u l.
  apply \delta-reduction Map.list.remove to |- *.
  apply \beta-reduction to |- *.
  match &l with | | q l' by IH end by List.induction.
  - match (&k == &u) with | | end; quod idem est.
  - leibniz
      (List.Law.filtering.case.recurrence ((=/=) &k \compose \pi_1) &q &l')
      in |- *.
    unfold (_ \compose _) at 1 in |- *.
    lemma n : (&k =/= (\pi_1 &q)) = \not (&k == (\pi_1 &q)).
    {
      quod idem est.
    }
    leibniz &n in |- *.
    match (&k == (\pi_1 &q)) with | | end |- e.
    + apply \delta-reduction (\not _) to |- *.
      apply \beta-reduction to |- *.
      simpl.
      leibniz
        (List.Law.folding.map.case.recurrence (\add) Nat0.Fast.Zero
          (\fun (p : &A \Product Multiplicity) .
            Support.iverson Nat0.Fast.Zero ((\pi_2 p) \into \Nat0.Fast) ((\pi_1 p) == &u))
          &q &l')
        in |- *.
      apply \beta-reduction to |- *.
      let proof r := modus aequans (Setoid.Decidable.reflection &k (\pi_1 &q)), &e.
      leibniz (symm (Setoid.Decidable.Law.equality.respect &k (\pi_1 &q) &u &r)) in |- *.
      leibniz &IH in |- *.
      match (&k == &u) with | | end; quod idem est.
    + apply \delta-reduction (\not _) to |- *.
      apply \beta-reduction to |- *.
      simpl.
      leibniz
        -> (List.Law.folding.map.case.recurrence (\add) Nat0.Fast.Zero
              (\fun (p : &A \Product Multiplicity) . Support.iverson Nat0.Fast.Zero ((\pi_2 p) \into \Nat0.Fast) ((\pi_1 p) == &u))
              &q (List.filter ((=/=) &k \compose \pi_1) &l')),
        -> (List.Law.folding.map.case.recurrence (\add) Nat0.Fast.Zero
              (\fun (p : &A \Product Multiplicity) . Support.iverson Nat0.Fast.Zero ((\pi_2 p) \into \Nat0.Fast) ((\pi_1 p) == &u))
              &q &l')
        in |- *.
      apply \beta-reduction to |- *.
      leibniz &IH in |- *.
      match (&k == &u) with | | end |- c; try? [quod idem est].
      match ((\pi_1 &q) == &u) with | | end |- f; try? [quod idem est].
      let proof uq
        : (&u == (\pi_1 &q)) = true
        := trans (Setoid.Decidable.Law.equality.symmetry &u (\pi_1 &q)), &f.
      let proof kq := Setoid.Decidable.Law.equality.transitivity &k &u (\pi_1 &q) &c &uq.
      leibniz &kq in &e.
      ex &e quodlibet.
Qed.

(* Multiset.Law.counting.assignment *)
Lemma assignment
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (k : A)
      (n : \Nat0.Fast) (x : T A) (u : A),
      count u (assign k n x) = Support.iverson (count u x) n (k == u).
Proof.
  intros A R D k n x u.
  match &x : Multiset with | introduction l d end.
  let proof e := counting.removal &k &u &l.
  match &n : Nat0.Fast with | Zero | Positive m end.
  - ipso &e.
  - lemma facto
      : count &u (assign &k (Nat0.Fast.Positive &m) (Multiset.introduction &l &d))
        = Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive &m) (&k == &u)
          \add List.fold.map (\add) Nat0.Fast.Zero
                (\fun (p : &A \Product Multiplicity) .
                  Support.iverson Nat0.Fast.Zero ((\pi_2 p) \into \Nat0.Fast) ((\pi_1 p) == &u))
                (Map.list.remove &k &l).
    {
      ipso (List.Law.folding.map.case.recurrence _ _ _ _ _).
    }
    leibniz
      -> &facto,
      -> &e
      in |- *.
    match (&k == &u) with | | end; quod idem est.
Qed.

(* Assigning to each element of [l] in turn what [g] gives for it leaves [y] where no element
 * of [l] is related to [u].
 *)
(* Multiset.Law.counting.folding *)
#[local]
Lemma folding
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (g : A -> \Nat0.Fast)
      (l : \List[A \Product Multiplicity]) (y : T A) (u : A),
      (\forall (a : A) (b : A), R a b -> g a = g b) ->
      count u
        (List.fold.left
          (\fun (z : T A) (p : A \Product Multiplicity) . assign (\pi_1 p) (g (\pi_1 p)) z) y l)
      = Support.iverson (count u y) (g u)
          (List.test.any (\fun (p : A \Product Multiplicity) . (\pi_1 p) == u) l).
Proof.
  intros A R D g l y u h.
  extro &y.
  match &l with | | q l' by IH end by List.induction.
  - intro y.
    quod idem est.
  - intro y.
    simpl.
    leibniz
      -> (&IH (assign (\pi_1 &q) (&g (\pi_1 &q)) &y)),
      -> (counting.assignment (\pi_1 &q) (&g (\pi_1 &q)) &y &u)
      in |- *.
    match ((\pi_1 &q) == &u) with | | end |- e.
    + let proof r := modus aequans (Setoid.Decidable.reflection (\pi_1 &q) &u), &e.
      leibniz (&h (\pi_1 &q) &u &r) in |- *.
      match (List.test.any (\fun (p : &A \Product Multiplicity) . (\pi_1 p) == &u) &l') with
      | |
      end;
        quod idem est.
    + quod idem est.
Qed.

(* An element occurs in a multiset exactly when one of its elements is related to it. *)
(* Multiset.Law.counting.occurrence *)
Lemma occurrence
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (u : A)
      (l : \List[A \Product Multiplicity]),
      Support.test Nat0.Fast.Zero
        (List.fold.map (\add) Nat0.Fast.Zero
          (\fun (p : A \Product Multiplicity) .
            Support.iverson Nat0.Fast.Zero ((\pi_2 p) \into \Nat0.Fast) ((\pi_1 p) == u))
          l)
      = List.test.any (\fun (p : A \Product Multiplicity) . (\pi_1 p) == u) l.
Proof.
  intros A R D u l.
  lemma positivity
    : \forall (m : \Nat.Fast) (s : \Nat0.Fast),
        Support.test Nat0.Fast.Zero (Nat0.Fast.Positive m \add s) = true.
  {
    intros m s.
    match &s : Nat0.Fast with | Zero | Positive t end; quod idem est.
  }
  match &l with | | q l' by IH end by List.induction.
  - quod idem est.
  - leibniz
      (List.Law.folding.map.case.recurrence (\add) Nat0.Fast.Zero
        (\fun (p : &A \Product Multiplicity) . Support.iverson Nat0.Fast.Zero ((\pi_2 p) \into \Nat0.Fast) ((\pi_1 p) == &u))
        &q &l')
      in |- *.
    apply \beta-reduction to |- *.
    simpl.
    match ((\pi_1 &q) == &u) with | | end.
    + ipso (&positivity (\pi_2 &q) _).
    + ipso &IH.
Qed.

(* Multiset.Law.counting.tabulation *)
Lemma tabulation
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (g : A -> \Nat0.Fast)
      (y : T A) (x : T A) (u : A),
      (\forall (a : A) (b : A), R a b -> g a = g b) ->
      count u (tabulate g y x) = Support.iverson (count u y) (g u) (test.member u x).
Proof.
  intros A R D g y x u h.
  match &x : Multiset with | introduction l d end.
  let proof m
    : test.member &u (Multiset.introduction &l &d)
      = List.test.any (\fun (p : &A \Product Multiplicity) . (\pi_1 p) == &u) &l
    := counting.occurrence &u &l.
  leibniz &m in |- *.
  ipso (counting.folding &g &l &y &u &h).
Qed.

(* The match of [test.included] answers [true] exactly on a multiset where every element
 * occurs zero times.
 *)
(* Multiset.Law.counting.vacuity *)
Lemma vacuity
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (z : T A),
      match z with
      | Multiset.introduction List.Nil _        => true
      | Multiset.introduction (List.Cons _ _) _ => false
      end = true
      \Biconditional (\forall (u : A), count u z = Nat0.Fast.Zero).
Proof.
  intros A R D z.
  match &z : Multiset with | introduction l d end.
  match &l : List with | Nil | Cons q l' end.
  - divide et impera.
    + intros t u.
      quod idem est.
    + intro h.
      quod idem est.
  - divide et impera.
    + quod est absurdum.
    + intro h.
      lemma a
        : List.test.any (\fun (p : &A \Product Multiplicity) . (\pi_1 p) == (\pi_1 &q)) (&q :: &l')
          = true.
      {
        simpl.
        leibniz (Setoid.Decidable.Law.equality.reflexivity (\pi_1 &q)) in |- *.
        quod idem est.
      }
      let proof t := trans (counting.occurrence (\pi_1 &q) (&q :: &l')), &a.
      modus aequans (Support.Law.testing.reflection Nat0.Fast.Zero _), &t |- n.
      ex (&n (&h (\pi_1 &q))) quodlibet.
Qed.

End counting. (* Multiset.Law.counting *)

Module empty. (* Multiset.Law.empty *)

(* Multiset.Law.empty.counting *)
Theorem counting
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (u : A),
      count u \empty = Nat0.Fast.Zero.
Proof.
  intros A R D u.
  quod idem est.
Qed.

(* Multiset.Law.empty.size *)
Theorem size
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R},
      \cardinality ((\empty : T A)) = Nat0.Fast.Zero.
Proof.
  intros A R D.
  quod idem est.
Qed.

End empty. (* Multiset.Law.empty *)

Module singleton. (* Multiset.Law.singleton *)

(* Multiset.Law.singleton.specification *)
Theorem specification
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (a : A) (u : A),
      count u (singleton a)
      = Support.iverson Nat0.Fast.Zero 1 (a == u).
Proof.
  intros A R D a u.
  match
    (Nat0.Fast.Law.addition.identity
      (Support.iverson Nat0.Fast.Zero 1 (&a == &u)))
    with | left _ end.
  ipso &left.
Qed.

End singleton. (* Multiset.Law.singleton *)

Module insertion. (* Multiset.Law.insertion *)

(* Multiset.Law.insertion.specification *)
Theorem specification
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (a : A) (x : T A)
      (u : A),
      count u (insert a x)
      = count u x \add Support.iverson Nat0.Fast.Zero 1 (a == u).
Proof.
  intros A R D a x u.
  let proof e
    : count &u (insert &a &x)
      = Support.iverson (count &u &x) (\increment count &a &x) (&a == &u)
    := counting.assignment &a (\increment count &a &x) &x &u.
  leibniz &e in |- *.
  match (&a == &u) with | true | false end |- c.
  - let proof d := modus aequans (Setoid.Decidable.reflection &a &u), &c.
    leibniz (counting.respect &a &u &x &d) in |- *.
    unfold Support.iverson in |- *.
    mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
    let n := (count &u &x) \into \Nat0 in |- *.
    leibniz
      -> (Nat0.Law.incrementation.specification &n),
      -> (Nat0.Law.addition.commutativity 1%n0 &n)
      in |- *.
    quod idem est.
  - unfold Support.iverson in |- *.
    match (Nat0.Fast.Law.addition.identity (count &u &x)) with | _ r end.
    ipso &r.
Qed.

(* Multiset.Law.insertion.congruence *)
Theorem congruence
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (a : A) (x : T A)
      (x' : T A),
      EquivalentTo x x' -> EquivalentTo (insert a x) (insert a x').
Proof.
  intros A R D a x x' h.
  unfold EquivalentTo in &h |- *.
  intro u.
  leibniz
    -> (insertion.specification &a &x &u),
    -> (insertion.specification &a &x' &u),
    -> (&h &u)
    in |- *.
  quod idem est.
Qed.

End insertion. (* Multiset.Law.insertion *)

Module removal. (* Multiset.Law.removal *)

(* Multiset.Law.removal.specification *)
Theorem specification
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (a : A) (x : T A)
      (u : A),
      count u (remove a x)
      = Nat0.Fast.sub.saturating (count u x)
          (Support.iverson Nat0.Fast.Zero 1 (a == u)).
Proof.
  intros A R D a x u.
  let proof e
    : count &u (remove &a &x)
      = Support.iverson (count &u &x)
          (Nat0.Fast.sub.saturating (count &a &x) 1)
          (&a == &u)
    := counting.assignment &a
        (Nat0.Fast.sub.saturating (count &a &x) 1) &x &u.
  leibniz &e in |- *.
  match (&a == &u) with | true | false end |- c.
  - let proof d := modus aequans (Setoid.Decidable.reflection &a &u), &c.
    leibniz (counting.respect &a &u &x &d) in |- *.
    quod idem est.
  - unfold Support.iverson in |- *.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    ipso
      (Nat0.Law.subtraction.saturating.right.identity
        ((count &u &x) \into \Nat0)).
Qed.

(* Multiset.Law.removal.congruence *)
Theorem congruence
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (a : A) (x : T A)
      (x' : T A),
      EquivalentTo x x' -> EquivalentTo (remove a x) (remove a x').
Proof.
  intros A R D a x x' h.
  unfold EquivalentTo in &h |- *.
  intro u.
  leibniz
    -> (removal.specification &a &x &u),
    -> (removal.specification &a &x' &u),
    -> (&h &u)
    in |- *.
  quod idem est.
Qed.

End removal. (* Multiset.Law.removal *)

Module union. (* Multiset.Law.union *)

Module accumulator. (* Multiset.Law.union.accumulator *)

(* Adding to [z] the occurrences of each element of [l] in turn adds, for each element, the
 * occurrences of the elements of [l] related to it.
 *)
(* Multiset.Law.union.accumulator.generality *)
Lemma generality
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (u : A)
      (l : \List[A \Product Multiplicity]) (z : T A),
      count u
        (List.fold.left
          (\fun (w : T A) (p : A \Product Multiplicity) .
            assign (\pi_1 p) (count (\pi_1 p) w \add ((\pi_2 p) \into \Nat0.Fast)) w)
          z l)
      = count u z
        \add List.fold.map (\add) Nat0.Fast.Zero
              (\fun (p : A \Product Multiplicity) .
                Support.iverson Nat0.Fast.Zero ((\pi_2 p) \into \Nat0.Fast) ((\pi_1 p) == u))
              l.
Proof.
  intros A R D u l.
  match &l with | | q l' by IH end by List.induction.
  - intro z.
    match (Nat0.Fast.Law.addition.identity (count &u &z)) with | _ r end.
    ipso &r.
  - intro z.
    simpl.
    leibniz
      -> (List.Law.folding.map.case.recurrence (\add) Nat0.Fast.Zero
            (\fun (p : &A \Product Multiplicity) . Support.iverson Nat0.Fast.Zero ((\pi_2 p) \into \Nat0.Fast) ((\pi_1 p) == &u))
            &q &l'),
      -> (&IH (assign (\pi_1 &q) (count (\pi_1 &q) &z \add ((\pi_2 &q) \into \Nat0.Fast)) &z)),
      -> (counting.assignment (\pi_1 &q) (count (\pi_1 &q) &z \add ((\pi_2 &q) \into \Nat0.Fast)) &z &u)
      in |- *.
    apply \beta-reduction to |- *.
    match ((\pi_1 &q) == &u) with | | end |- e.
    + let proof r := modus aequans (Setoid.Decidable.reflection (\pi_1 &q) &u), &e.
      leibniz (counting.respect (\pi_1 &q) &u &z &r) in |- *.
      ipso (Nat0.Fast.Law.addition.associativity (count &u &z) ((\pi_2 &q) \into \Nat0.Fast) _).
    + quod idem est.
Qed.

End accumulator. (* Multiset.Law.union.accumulator *)

(* Multiset.Law.union.specification *)
Theorem specification
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (x : T A) (y : T A)
      (u : A),
      count u (union x y) = count u x \add count u y.
Proof.
  intros A R D x y u.
  match &y : Multiset with | introduction l d end.
  ipso (union.accumulator.generality &u &l &x).
Qed.

(* Multiset.Law.union.congruence *)
Theorem congruence
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (x : T A) (x' : T A)
      (y : T A) (y' : T A),
      EquivalentTo x x' -> EquivalentTo y y' -> EquivalentTo (union x y) (union x' y').
Proof.
  intros A R D x x' y y' hx hy.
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

End union. (* Multiset.Law.union *)

Module intersection. (* Multiset.Law.intersection *)

(* Multiset.Law.intersection.specification *)
Theorem specification
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (x : T A) (y : T A)
      (u : A),
      count u (intersection x y) = \min (count u x) (count u y).
Proof.
  intros A R D x y u.
  lemma respect
    : \forall (a : &A) (b : &A), &R a b ->
        \min (count a &x) (count a &y) = \min (count b &x) (count b &y).
  {
    intros a b r.
    leibniz
      -> (counting.respect &a &b &x &r),
      -> (counting.respect &a &b &y &r)
      in |- *.
    quod idem est.
  }
  unfold intersection in |- *.
  leibniz
    (counting.tabulation (\fun (k : &A) . \min (count k &x) (count k &y)) \empty &x &u &respect)
    in |- *.
  match (test.member &u &x) with | | end |- m.
  - quod idem est.
  - leibniz (modus aequans (Support.Law.testing.refutation Nat0.Fast.Zero (count &u &x)), &m)
      in |- *.
    lemma annihilation : \forall (c : \Nat0.Fast), \min 0 c = 0.
    {
      intro c.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
      ipso (Nat0.Law.minimum.left.annihilation _).
    }
    ipso (&annihilation (count &u &y)).
Qed.

(* Multiset.Law.intersection.congruence *)
Theorem congruence
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (x : T A) (x' : T A)
      (y : T A) (y' : T A),
      EquivalentTo x x' -> EquivalentTo y y'
      -> EquivalentTo (intersection x y) (intersection x' y').
Proof.
  intros A R D x x' y y' hx hy.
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

(* Multiset.Law.intersection.infimum *)
Theorem infimum
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (x : T A) (y : T A)
      (z : T A),
      z \included_in intersection x y
      \Biconditional (z \included_in x \Conjunction z \included_in y).
Proof.
  intros A R D x y z.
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
      (Ordered.Law.minimum.universality
        (count &u &z) (count &u &x) (count &u &y) (&zx &u) (&zy &u)).
Qed.

End intersection. (* Multiset.Law.intersection *)

Module supremum. (* Multiset.Law.supremum *)

(* Multiset.Law.supremum.specification *)
Theorem specification
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (x : T A) (y : T A)
      (u : A),
      count u (supremum x y) = \max (count u x) (count u y).
Proof.
  intros A R D x y u.
  lemma respect
    : \forall (a : &A) (b : &A), &R a b ->
        \max (count a &x) (count a &y) = \max (count b &x) (count b &y).
  {
    intros a b r.
    leibniz
      -> (counting.respect &a &b &x &r),
      -> (counting.respect &a &b &y &r)
      in |- *.
    quod idem est.
  }
  unfold supremum in |- *.
  leibniz
    (counting.tabulation (\fun (k : &A) . \max (count k &x) (count k &y)) &x &y &u &respect)
    in |- *.
  match (test.member &u &y) with | | end |- m.
  - quod idem est.
  - leibniz (modus aequans (Support.Law.testing.refutation Nat0.Fast.Zero (count &u &y)), &m)
      in |- *.
    lemma identity : \forall (c : \Nat0.Fast), \max c 0 = c.
    {
      intro c.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
      ipso (Nat0.Law.maximum.right.identity _).
    }
    ipso (&identity (count &u &x)).
Qed.

(* Multiset.Law.supremum.congruence *)
Theorem congruence
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (x : T A) (x' : T A)
      (y : T A) (y' : T A),
      EquivalentTo x x' -> EquivalentTo y y' -> EquivalentTo (supremum x y) (supremum x' y').
Proof.
  intros A R D x x' y y' hx hy.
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

(* Multiset.Law.supremum.characterization *)
Theorem characterization
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (x : T A) (y : T A)
      (z : T A),
      supremum x y \included_in z \Biconditional (x \included_in z \Conjunction y \included_in z).
Proof.
  intros A R D x y z.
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
      (Ordered.Law.maximum.universality
        (count &u &z) (count &u &x) (count &u &y) (&xz &u) (&yz &u)).
Qed.

Module left. (* Multiset.Law.supremum.left *)

Module distributivity. (* Multiset.Law.supremum.left.distributivity *)

(* Count by count, this is [min] distributing over [max] in [Nat0.Fast]. *)
(* Multiset.Law.supremum.left.distributivity.intersection *)
Theorem intersection
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (x : T A) (y : T A)
      (z : T A),
      intersection x (supremum y z) \included_in supremum (intersection x y) (intersection x z)
      \Conjunction supremum (intersection x y) (intersection x z)
                    \included_in intersection x (supremum y z).
Proof.
  intros A R D x y z.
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

End distributivity. (* Multiset.Law.supremum.left.distributivity *)

End left. (* Multiset.Law.supremum.left *)

End supremum. (* Multiset.Law.supremum *)

Module difference. (* Multiset.Law.difference *)

(* Multiset.Law.difference.specification *)
Theorem specification
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (x : T A) (y : T A)
      (u : A),
      count u (difference x y) = Nat0.Fast.sub.saturating (count u x) (count u y).
Proof.
  intros A R D x y u.
  lemma respect
    : \forall (a : &A) (b : &A), &R a b ->
        Nat0.Fast.sub.saturating (count a &x) (count a &y)
        = Nat0.Fast.sub.saturating (count b &x) (count b &y).
  {
    intros a b r.
    leibniz
      -> (counting.respect &a &b &x &r),
      -> (counting.respect &a &b &y &r)
      in |- *.
    quod idem est.
  }
  unfold difference in |- *.
  leibniz
    (counting.tabulation
      (\fun (k : &A) . Nat0.Fast.sub.saturating (count k &x) (count k &y)) \empty &x &u &respect)
    in |- *.
  match (test.member &u &x) with | | end |- m.
  - quod idem est.
  - leibniz (modus aequans (Support.Law.testing.refutation Nat0.Fast.Zero (count &u &x)), &m)
      in |- *.
    lemma floor : \forall (c : \Nat0.Fast), Nat0.Fast.sub.saturating 0 c = 0.
    {
      intro c.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
      ipso (Nat0.Law.subtraction.saturating.truncation (Nat0.Law.order.bottom _)).
    }
    ipso (&floor (count &u &y)).
Qed.

(* Multiset.Law.difference.congruence *)
Theorem congruence
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (x : T A) (x' : T A)
      (y : T A) (y' : T A),
      EquivalentTo x x' -> EquivalentTo y y' -> EquivalentTo (difference x y) (difference x' y').
Proof.
  intros A R D x x' y y' hx hy.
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

End difference. (* Multiset.Law.difference *)

Module inclusion. (* Multiset.Law.inclusion *)

(* Multiset.Law.inclusion.specification *)
Theorem specification
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R}
      (x : T A) (y : T A),
      x \included_in y
      \Biconditional (\forall (a : A), count a x <= count a y).
Proof.
  intros A R D x y.
  ipso (Biconditional.Law.reflexivity _).
Qed.

(* Multiset.Law.inclusion.reflection *)
Theorem reflection
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (x : T A) (y : T A),
      test.included x y = true \Biconditional (\forall (a : A), count a x <= count a y).
Proof.
  intros A R D x y.
  let proof v
    : test.included &x &y = true
      \Biconditional (\forall (u : &A), count u (difference &x &y) = Nat0.Fast.Zero)
    := counting.vacuity (difference &x &y).
  divide et impera.
  - intros i a.
    let proof w := modus aequans &v, &i.
    let proof e := &w &a.
    leibniz (difference.specification &x &y &a) in &e.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in &e |- *.
    ipso (modus aequans (Nat0.Law.subtraction.saturating.zero.specification _ _), &e).
  - intro l.
    lemma k : \forall (u : &A), count u (difference &x &y) = Nat0.Fast.Zero.
    {
      intro u.
      leibniz (difference.specification &x &y &u) in |- *.
      let proof h := &l &u.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in &h |- *.
      ipso (Nat0.Law.subtraction.saturating.truncation &h).
    }
    ipso (modus aequans &v, &k).
Qed.

(* Multiset.Law.inclusion.reflexivity *)
Theorem reflexivity
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (x : T A),
      x \included_in x.
Proof.
  intros A R D x.
  intro a.
  ipso (Closure.Reflexive.Law.reflexivity (count &a &x)).
Qed.

(* Multiset.Law.inclusion.transitivity *)
Theorem transitivity
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (x : T A) (y : T A)
      (z : T A),
      x \included_in y -> y \included_in z -> x \included_in z.
Proof.
  intros A R D x y z xy yz.
  intro a.
  ipso (Closure.Reflexive.Law.transitivity _ _ _ (&xy &a) (&yz &a)).
Qed.

(* Multiset.Law.inclusion.bottom *)
Theorem bottom
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (x : T A),
      \empty \included_in x.
Proof.
  intros A R D x.
  intro a.
  leibniz (empty.counting &a) in |- *.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
  ipso (Nat0.Law.order.bottom ((count &a &x) \into \Nat0)).
Qed.

End inclusion. (* Multiset.Law.inclusion *)

Module equivalence. (* Multiset.Law.equivalence *)

(* Multiset.Law.equivalence.reflexivity *)
Theorem reflexivity
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (x : T A),
      EquivalentTo x x.
Proof.
  intros A R D x.
  unfold EquivalentTo in |- *.
  intro a.
  quod idem est.
Qed.

(* Multiset.Law.equivalence.symmetry *)
Theorem symmetry
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (x : T A) (y : T A),
      EquivalentTo x y -> EquivalentTo y x.
Proof.
  intros A R D x y e.
  unfold EquivalentTo in &e |- *.
  intro a.
  ipso (symm (&e &a)).
Qed.

(* Multiset.Law.equivalence.transitivity *)
Theorem transitivity
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (x : T A) (y : T A)
      (z : T A),
      EquivalentTo x y -> EquivalentTo y z -> EquivalentTo x z.
Proof.
  intros A R D x y z xy yz.
  unfold EquivalentTo in &xy, &yz |- *.
  intro a.
  ipso (trans (&xy &a), (&yz &a)).
Qed.

End equivalence. (* Multiset.Law.equivalence *)

Module equality. (* Multiset.Law.equality *)

(* Multiset.Law.equality.reflection *)
Theorem reflection
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (x : T A) (y : T A),
      equal_to x y = true \Biconditional EquivalentTo x y.
Proof.
  intros A R D x y.
  let proof both := Bool.Law.and.truth.specification (test.included &x &y) (test.included &y &x).
  let proof xy := inclusion.reflection &x &y.
  let proof yx := inclusion.reflection &y &x.
  divide et impera.
  - intro h.
    modus aequans &both, &h |- parts.
    match &parts with | i j end.
    let proof xyi := modus aequans &xy, &i.
    let proof yxi := modus aequans &yx, &j.
    unfold EquivalentTo in |- *.
    intro a.
    ipso (Closure.Reflexive.Law.antisymmetry _ _ (&xyi &a) (&yxi &a)).
  - intro e.
    unfold EquivalentTo in &e.
    lemma xyi : \forall (a : &A), count a &x <= count a &y.
    {
      intro a.
      leibniz (&e &a) in |- *.
      ipso (Closure.Reflexive.Law.reflexivity (count &a &y)).
    }
    lemma yxi : \forall (a : &A), count a &y <= count a &x.
    {
      intro a.
      leibniz (&e &a) in |- *.
      ipso (Closure.Reflexive.Law.reflexivity (count &a &y)).
    }
    ipso (modus aequans &both, ((modus aequans &xy, &xyi) \conj (modus aequans &yx, &yxi))).
Qed.

End equality. (* Multiset.Law.equality *)

Module membership. (* Multiset.Law.membership *)

(* Multiset.Law.membership.specification *)
Theorem specification
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (a : A) (x : T A),
      test.member a x = true \Biconditional \neg (count a x = Nat0.Fast.Zero).
Proof.
  intros A R D a x.
  ipso (Support.Law.testing.reflection Nat0.Fast.Zero (count &a &x)).
Qed.

(* Multiset.Law.membership.reflection *)
Theorem reflection
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (a : A) (x : T A),
      Assert (test.member a x) \Biconditional Contains a x.
Proof.
  intros A R D a x.
  ipso
    (Biconditional.Law.transitivity
      (Assert.Law.specification (test.member &a &x)) (membership.specification &a &x)).
Qed.

End membership. (* Multiset.Law.membership *)

Module distinct. (* Multiset.Law.distinct *)

(* Multiset.Law.distinct.specification *)
Theorem specification
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (x : T A) (u : A),
      count u (distinct x)
      = Support.iverson Nat0.Fast.Zero 1 (test.member u x).
Proof.
  intros A R D x u.
  lemma respect
    : \forall (a : &A) (b : &A), &R a b ->
        Support.iverson Nat0.Fast.Zero 1 (test.member a &x)
        = Support.iverson Nat0.Fast.Zero 1 (test.member b &x).
  {
    intros a b r.
    unfold test.member in |- *.
    leibniz (counting.respect &a &b &x &r) in |- *.
    quod idem est.
  }
  lemma idempotence
    : \forall (c : \Bool),
        Support.iverson Nat0.Fast.Zero
          (Support.iverson Nat0.Fast.Zero 1 c) c
        = Support.iverson Nat0.Fast.Zero 1 c.
  {
    intro c.
    match &c with | | end; quod idem est.
  }
  unfold distinct in |- *.
  leibniz
    (counting.tabulation
      (\fun (k : &A) .
        Support.iverson Nat0.Fast.Zero 1 (test.member k &x))
      \empty &x &u &respect)
    in |- *.
  ipso (&idempotence (test.member &u &x)).
Qed.

(* Multiset.Law.distinct.congruence *)
Theorem congruence
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (x : T A) (x' : T A),
      EquivalentTo x x' -> EquivalentTo (distinct x) (distinct x').
Proof.
  intros A R D x x' h.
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

End distinct. (* Multiset.Law.distinct *)

Module filtering. (* Multiset.Law.filtering *)

(* Filtering by a test that gives related elements the same answer keeps the occurrences of
 * the elements that pass it.
 *)
(* Multiset.Law.filtering.specification *)
Theorem specification
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (p : A -> \Bool)
      (x : T A) (u : A),
      (\forall (a : A) (b : A), R a b -> p a = p b) ->
      count u (filter p x) = Support.iverson Nat0.Fast.Zero (count u x) (p u).
Proof.
  intros A R D p x u h.
  lemma respect
    : \forall (a : &A) (b : &A), &R a b ->
        Support.iverson Nat0.Fast.Zero (count a &x) (&p a)
        = Support.iverson Nat0.Fast.Zero (count b &x) (&p b).
  {
    intros a b r.
    leibniz
      -> (counting.respect &a &b &x &r),
      -> (&h &a &b &r)
      in |- *.
    quod idem est.
  }
  unfold filter in |- *.
  leibniz
    (counting.tabulation
      (\fun (k : &A) . Support.iverson Nat0.Fast.Zero (count k &x) (&p k)) \empty &x &u &respect)
    in |- *.
  match (test.member &u &x) with | | end |- m.
  - quod idem est.
  - leibniz (modus aequans (Support.Law.testing.refutation Nat0.Fast.Zero (count &u &x)), &m)
      in |- *.
    match (&p &u) with | | end; quod idem est.
Qed.

(* Multiset.Law.filtering.congruence *)
Theorem congruence
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (p : A -> \Bool)
      (x : T A) (x' : T A),
      (\forall (a : A) (b : A), R a b -> p a = p b) ->
      EquivalentTo x x' -> EquivalentTo (filter p x) (filter p x').
Proof.
  intros A R D p x x' r h.
  unfold EquivalentTo in &h |- *.
  intro u.
  leibniz
    -> (filtering.specification &p &x &u &r),
    -> (filtering.specification &p &x' &u &r),
    -> (&h &u)
    in |- *.
  quod idem est.
Qed.

End filtering. (* Multiset.Law.filtering *)

Module size. (* Multiset.Law.size *)

(* Taking away the occurrences of [k] and counting those of [k] sum to the size. *)
(* Multiset.Law.size.partition *)
#[local]
Lemma partition
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (k : A)
      (l : \List[A \Product Multiplicity]),
      List.fold.map (\add) Nat0.Fast.Zero
        (\fun (p : A \Product Multiplicity) . ((\pi_2 p) \into \Nat0.Fast)) (Map.list.remove k l)
      \add List.fold.map (\add) Nat0.Fast.Zero
            (\fun (p : A \Product Multiplicity) .
              Support.iverson Nat0.Fast.Zero ((\pi_2 p) \into \Nat0.Fast) ((\pi_1 p) == k))
            l
      = List.fold.map (\add) Nat0.Fast.Zero
          (\fun (p : A \Product Multiplicity) . ((\pi_2 p) \into \Nat0.Fast)) l.
Proof.
  intros A R D k l.
  lemma exchange
    : \forall (a : \Nat0.Fast) (b : \Nat0.Fast) (c : \Nat0.Fast) (s : \Nat0.Fast),
        a \add c = s -> a \add (b \add c) = b \add s.
  {
    intros a b c s e.
    leibniz (symm &e) in |- *.
    euclid &a \add (&b \add &c)
      = (&a \add &b) \add &c   per Nat0.Fast.Law.addition.associativity &a &b &c
      = (&b \add &a) \add &c   per Nat0.Fast.Law.addition.commutativity &a &b
      = &b \add (&a \add &c)   per Nat0.Fast.Law.addition.associativity &b &a &c.
  }
  apply \delta-reduction Map.list.remove to |- *.
  apply \beta-reduction to |- *.
  match &l with | | q l' by IH end by List.induction.
  - quod idem est.
  - leibniz
      (List.Law.filtering.case.recurrence ((=/=) &k \compose \pi_1) &q &l')
      in |- *.
    unfold (_ \compose _) at 1 in |- *.
    leibniz
      -> (List.Law.folding.map.case.recurrence (\add) Nat0.Fast.Zero (\fun (p : &A \Product Multiplicity) . Support.iverson Nat0.Fast.Zero ((\pi_2 p) \into \Nat0.Fast) ((\pi_1 p) == &k)) &q &l'),
      -> (List.Law.folding.map.case.recurrence (\add) Nat0.Fast.Zero (\fun (p : &A \Product Multiplicity) . ((\pi_2 p) \into \Nat0.Fast)) &q &l')
      in |- *.
    apply \beta-reduction to |- *.
    lemma n : (&k =/= (\pi_1 &q)) = \not (&k == (\pi_1 &q)).
    {
      quod idem est.
    }
    leibniz
      -> &n,
      -> (Setoid.Decidable.Law.equality.symmetry (\pi_1 &q) &k)
      in |- *.
    match (&k == (\pi_1 &q)) with | | end.
    + apply \delta-reduction (\not _) to |- *.
      apply \beta-reduction to |- *.
      simpl.
      ipso (&exchange _ _ _ _ &IH).
    + apply \delta-reduction (\not _) to |- *.
      apply \beta-reduction to |- *.
      simpl.
      leibniz
        (List.Law.folding.map.case.recurrence (\add) Nat0.Fast.Zero (\fun (p : &A \Product Multiplicity) . ((\pi_2 p) \into \Nat0.Fast)) &q
          (List.filter ((=/=) &k \compose \pi_1) &l'))
        in |- *.
      apply \beta-reduction to |- *.
      leibniz (symm &IH) in |- *.
      ipso (Nat0.Fast.Law.addition.associativity _ _ _).
Qed.

(* Of [s' \add c = s \add (c \add n)], [c] cancels. *)
(* Multiset.Law.size.cancellation *)
#[local]
Lemma cancellation
  : \forall (s' : \Nat0.Fast) (c : \Nat0.Fast) (s : \Nat0.Fast) (n : \Nat0.Fast) (m : \Nat0.Fast),
      m = c \add n -> s' \add c = s \add m -> s' = s \add n.
Proof.
  intros s' c s n m e h.
  leibniz &e in &h.
  let proof f
    : &s \add (&c \add &n) = (&s \add &n) \add &c
    := euclid &s \add (&c \add &n)
        = &s \add (&n \add &c)   per Nat0.Fast.Law.addition.commutativity &c &n
        = (&s \add &n) \add &c   per Nat0.Fast.Law.addition.associativity &s &n &c.
  leibniz &f in &h.
  match (Nat0.Fast.Law.addition.cancellativity &s' &c (&s \add &n)) with | _ r end.
  ipso (&r &h).
Qed.

(* Multiset.Law.size.assignment *)
#[local]
Lemma assignment
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (k : A)
      (n : \Nat0.Fast) (x : T A),
      size (assign k n x) \add count k x = size x \add n.
Proof.
  intros A R D k n x.
  match &x : Multiset with | introduction l d end.
  let proof e := size.partition &k &l.
  match &n : Nat0.Fast with | Zero | Positive m end.
  - match (Nat0.Fast.Law.addition.identity (size (Multiset.introduction &l &d))) with | _ r end.
    leibniz &r in |- *.
    ipso &e.
  - lemma rearrangement
      : \forall (a : \Nat0.Fast) (b : \Nat0.Fast) (c : \Nat0.Fast) (s : \Nat0.Fast),
          b \add c = s -> (a \add b) \add c = s \add a.
    {
      intros a b c s h.
      leibniz
        -> (Nat0.Fast.Law.addition.associativity &a &b &c),
        -> &h
        in |- *.
      ipso (Nat0.Fast.Law.addition.commutativity &a &s).
    }
    lemma first
      : size (assign &k (Nat0.Fast.Positive &m) (Multiset.introduction &l &d))
        = Nat0.Fast.Positive &m
          \add List.fold.map (\add) Nat0.Fast.Zero
                (\fun (p : &A \Product Multiplicity) . ((\pi_2 p) \into \Nat0.Fast)) (Map.list.remove &k &l).
    { ipso (List.Law.folding.map.case.recurrence _ _ _ _ _). }
    leibniz &first in |- *.
    ipso (&rearrangement (Nat0.Fast.Positive &m) _ _ _ &e).
Qed.

(* Multiset.Law.size.congruence *)
Theorem congruence
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (x : T A) (x' : T A),
      EquivalentTo x x' -> \cardinality x = \cardinality x'.
Proof.
  intros A R D x x'.
  match &x : Multiset with | introduction l d end.
  extro &x'.
  extro &d.
  match &l with | | q l' by IH end by List.induction.
  - intros d x' e.
    apply \delta-reduction EquivalentTo to &e.
    apply \beta-reduction to &e.
    lemma z : \forall (u : &A), count u &x' = Nat0.Fast.Zero.
    {
      intro u.
      ipso (symm (&e &u)).
    }
    modus aequans (counting.vacuity &x'), &z |- t.
    match &x' : Multiset with | introduction l2 d2 end.
    match &l2 : List with | Nil | Cons q2 l2' end.
    + quod idem est.
    + ex &t quodlibet.
  - intros d x' e.
    apply \delta-reduction EquivalentTo to &e.
    apply \beta-reduction to &e.
    let proof b := modus aequans (Assert.Law.specification _), &d.
    simpl &b.
    modus aequans (Bool.Law.and.truth.specification _ _), &b |- parts.
    match &parts with | n b' end.
    let proof d' := modus aequans (Assert.Law.specification _), &b'.
    modus aequans (Bool.Law.not.truth.specification _), &n |- f.
    let proof f'
      : List.test.any ((==) (\pi_1 &q) \compose \pi_1) &l' = false
      := &f.
    lemma flip
      : \forall (m : \List[&A \Product Multiplicity]),
          List.test.any (\fun (p : &A \Product Multiplicity) . (\pi_1 p) == (\pi_1 &q)) m
          = List.test.any ((==) (\pi_1 &q) \compose \pi_1) m.
    {
      intro m.
      match &m with | | r m' by IHm end by List.induction.
      + quod idem est.
      + simpl.
        leibniz
          -> (Setoid.Decidable.Law.equality.symmetry (\pi_1 &r) (\pi_1 &q)),
          -> &IHm
          in |- *.
        quod idem est.
    }
    lemma absent : count (\pi_1 &q) (Multiset.introduction &l' &d') = Nat0.Fast.Zero.
    {
      let proof o := counting.occurrence (\pi_1 &q) &l'.
      leibniz
        -> (&flip &l'),
        -> &f'
        in &o.
      ipso (modus aequans (Support.Law.testing.refutation Nat0.Fast.Zero _), &o).
    }
    lemma equivalent
      : EquivalentTo (Multiset.introduction &l' &d') (assign (\pi_1 &q) Nat0.Fast.Zero &x').
    {
      apply \delta-reduction EquivalentTo to |- *.
      apply \beta-reduction to |- *.
      intro u.
      lemma split
        : count &u (Multiset.introduction (&q :: &l') &d)
          = Support.iverson Nat0.Fast.Zero ((\pi_2 &q) \into \Nat0.Fast) ((\pi_1 &q) == &u)
            \add count &u (Multiset.introduction &l' &d').
      {
        ipso (List.Law.folding.map.case.recurrence _ _ _ _ _).
      }
      leibniz?
        (counting.assignment (\pi_1 &q) Nat0.Fast.Zero &x' &u),
        (&e &u)
        in |- *.
      leibniz &split in |- *.
      match ((\pi_1 &q) == &u) with | | end |- c.
      + let proof r := modus aequans (Setoid.Decidable.reflection (\pi_1 &q) &u), &c.
        leibniz
          (symm (counting.respect (\pi_1 &q) &u (Multiset.introduction &l' &d') &r))
          in |- *.
        ipso &absent.
      + quod idem est.
    }
    lemma occurrence : count (\pi_1 &q) &x' = (\pi_2 &q) \into \Nat0.Fast.
    {
      lemma split
        : count (\pi_1 &q) (Multiset.introduction (&q :: &l') &d)
          = Support.iverson Nat0.Fast.Zero ((\pi_2 &q) \into \Nat0.Fast)
              ((\pi_1 &q) == (\pi_1 &q))
            \add count (\pi_1 &q) (Multiset.introduction &l' &d').
      {
        ipso (List.Law.folding.map.case.recurrence _ _ _ _ _).
      }
      leibniz (symm (&e (\pi_1 &q))) in |- *.
      leibniz
        -> &split,
        -> (Setoid.Decidable.Law.equality.reflexivity (\pi_1 &q)),
        -> &absent
        in |- *.
      quod idem est.
    }
    let proof s := size.assignment (\pi_1 &q) Nat0.Fast.Zero &x'.
    match (Nat0.Fast.Law.addition.identity (size &x')) with | _ r end.
    leibniz
      -> &occurrence,
      -> &r
      in &s.
    let proof g
      : size (Multiset.introduction &l' &d') = size (assign (\pi_1 &q) Nat0.Fast.Zero &x')
      := &IH &d' (assign (\pi_1 &q) Nat0.Fast.Zero &x') &equivalent.
    lemma facto : size (Multiset.introduction (&q :: &l') &d) = size &x'.
    {
      lemma first
        : size (Multiset.introduction (&q :: &l') &d)
          = ((\pi_2 &q) \into \Nat0.Fast) \add size (Multiset.introduction &l' &d').
      { ipso (List.Law.folding.map.case.recurrence _ _ _ _ _). }
      leibniz
        <- &s,
        <- &g
        in |- *.
      leibniz &first in |- *.
      ipso
        (Nat0.Fast.Law.addition.commutativity
          ((\pi_2 &q) \into \Nat0.Fast) (size (Multiset.introduction &l' &d'))).
    }
    ipso facto.
Qed.

Module accumulator. (* Multiset.Law.size.accumulator *)

(* Adding to [z] the occurrences of each element of [l] in turn adds their number to the
 * size.
 *)
(* Multiset.Law.size.accumulator.generality *)
#[local]
Lemma generality
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R}
      (l : \List[A \Product Multiplicity]) (z : T A),
      size
        (List.fold.left
          (\fun (w : T A) (p : A \Product Multiplicity) .
            assign (\pi_1 p) (count (\pi_1 p) w \add ((\pi_2 p) \into \Nat0.Fast)) w)
          z l)
      = size z
        \add List.fold.map (\add) Nat0.Fast.Zero
              (\fun (p : A \Product Multiplicity) . ((\pi_2 p) \into \Nat0.Fast)) l.
Proof.
  intros A R D l.
  match &l with | | q l' by IH end by List.induction.
  - intro z.
    match (Nat0.Fast.Law.addition.identity (size &z)) with | _ r end.
    ipso &r.
  - intro z.
    simpl.
    leibniz (&IH (assign (\pi_1 &q) (count (\pi_1 &q) &z \add ((\pi_2 &q) \into \Nat0.Fast)) &z)) in |- *.
    let proof g
      := size.cancellation _ _ _ _ _ (Identity.reflexivity _)
          (size.assignment (\pi_1 &q) (count (\pi_1 &q) &z \add ((\pi_2 &q) \into \Nat0.Fast)) &z).
    leibniz &g in |- *.
    leibniz
      (List.Law.folding.map.case.recurrence (\add) Nat0.Fast.Zero
        (\fun (p : &A \Product Multiplicity) . ((\pi_2 p) \into \Nat0.Fast)) &q &l')
      in |- *.
    ipso (Nat0.Fast.Law.addition.associativity _ _ _).
Qed.

End accumulator. (* Multiset.Law.size.accumulator *)

(* Multiset.Law.size.additivity *)
Theorem additivity
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (x : T A) (y : T A),
      \cardinality (union x y) = \cardinality x \add \cardinality y.
Proof.
  intros A R D x y.
  match &y : Multiset with | introduction l d end.
  ipso (size.accumulator.generality &l &x).
Qed.

(* Multiset.Law.size.insertion *)
Theorem insertion
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (a : A) (x : T A),
      \cardinality (insert a x) = (\increment \cardinality x).
Proof.
  intros A R D a x.
  lemma incrementation
    : \forall (c : \Nat0.Fast), \increment c = c \add 1.
  {
    intro c.
    mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
    let n := &c \into \Nat0 in |- *.
    leibniz
      -> (Nat0.Law.incrementation.specification &n),
      -> (Nat0.Law.addition.commutativity 1%n0 &n)
      in |- *.
    quod idem est.
  }
  let proof g
    : size (insert &a &x) = size &x \add 1
    := size.cancellation _ _ _ _ _ (&incrementation (count &a &x))
        (size.assignment &a (\increment count &a &x) &x).
  lemma facto : size (insert &a &x) = \increment size &x.
  {
    leibniz &g in |- *.
    ipso (&incrementation (size &x)).
  }
  ipso facto.
Qed.

End size. (* Multiset.Law.size *)

Module conversion. (* Multiset.Law.conversion *)

Module from. (* Multiset.Law.conversion.from *)

Module accumulator. (* Multiset.Law.conversion.from.accumulator *)

(* Inserting the elements of [l] into [x] adds their count to the count in [x]. *)
(* Multiset.Law.conversion.from.accumulator.generality *)
Lemma generality
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (u : A)
      (l : \List[A]) (x : T A),
      count u (List.fold.left (\swap insert) x l)
      = count u x \add List.count (\fun (b : A) . (b == u)) l.
Proof.
  intros A R D u l.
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
        = Support.iverson Nat0.Fast.Zero 1 (&a == &u)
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
        (count &u &x)
        (Support.iverson Nat0.Fast.Zero 1 (&a == &u))
        (List.count (\fun (b : &A) . (b == &u)) &l')).
Qed.

End accumulator. (* Multiset.Law.conversion.from.accumulator *)

(* Multiset.Law.conversion.from.specification *)
Theorem specification
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (l : \List[A]) (u : A),
      count u (l \into T A) = List.count (\fun (b : A) . (b == u)) l.
Proof.
  intros A R D l u.
  let proof s
    : count &u (&l \into T &A)
      = count &u (List.fold.left (\swap insert) \empty &l)
    := euclid count &u (&l \into T &A)
        = count &u (List.fold.left (\swap insert) \empty &l)
          per definitionem.
  leibniz
    -> &s,
    -> (conversion.from.accumulator.generality &u &l \empty),
    -> (empty.counting &u)
    in |- *.
  match (Nat0.Fast.Law.addition.identity (List.count (\fun (b : &A) . (b == &u)) &l))
    with | z _ end.
  ipso &z.
Qed.

End from. (* Multiset.Law.conversion.from *)

Module into. (* Multiset.Law.conversion.into *)

Module list. (* Multiset.Law.conversion.into.list *)

(* Multiset.Law.conversion.into.list.computation *)
Theorem computation
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R}
      (l : \List[A \Product Multiplicity])
      (d : Assert (@List.test.distinct _ _ (@Map.keyed A R D Multiplicity) l)),
      (Multiset.introduction l d) \into \List[A]
      = l \bind (\fun (p : A \Product Multiplicity) . List.replicate ((\pi_2 p) \into \Nat0.Fast) (\pi_1 p)).
Proof.
  intros A R D l d.
  quod idem est.
Qed.

End list. (* Multiset.Law.conversion.into.list *)

(* Multiset.Law.conversion.into.specification *)
Theorem specification
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (x : T A) (u : A),
      List.count (\fun (b : A) . (b == u)) (x \into \List[A]) = count u x.
Proof.
  intros A R D x u.
  match &x : Multiset with | introduction l d end.
  lemma facto
    : \forall (k : \List[&A \Product Multiplicity]),
        List.count (\fun (b : &A) . (b == &u))
          (k \bind (\fun (p : &A \Product Multiplicity) . List.replicate ((\pi_2 p) \into \Nat0.Fast) (\pi_1 p)))
        = List.fold.map (\add) Nat0.Fast.Zero
            (\fun (p : &A \Product Multiplicity) .
              Support.iverson Nat0.Fast.Zero ((\pi_2 p) \into \Nat0.Fast) ((\pi_1 p) == &u))
            k.
  {
    intro k.
    match &k with | | q k' by IH end by List.induction.
    - quod idem est.
    - let proof b
        : (&q :: &k')
            \bind (\fun (p : &A \Product Multiplicity) . List.replicate ((\pi_2 p) \into \Nat0.Fast) (\pi_1 p))
          = List.replicate ((\pi_2 &q) \into \Nat0.Fast) (\pi_1 &q)
            ++ (&k'
                \bind (\fun (p : &A \Product Multiplicity) . List.replicate ((\pi_2 p) \into \Nat0.Fast) (\pi_1 p)))
        := List.Law.binding.case.recurrence &q &k'
            (\fun (p : &A \Product Multiplicity) . List.replicate ((\pi_2 p) \into \Nat0.Fast) (\pi_1 p)).
      leibniz &b in |- *.
      leibniz
        (List.Law.counting.additivity.over.concatenation
          (\fun (b : &A) . (b == &u))
          (List.replicate ((\pi_2 &q) \into \Nat0.Fast) (\pi_1 &q))
          (&k'
            \bind (\fun (p : &A \Product Multiplicity) . List.replicate ((\pi_2 p) \into \Nat0.Fast) (\pi_1 p))))
        in |- *.
      leibniz &IH in |- *.
      let proof r
        : List.count (\fun (b : &A) . (b == &u)) (List.replicate ((\pi_2 &q) \into \Nat0.Fast) (\pi_1 &q))
          = Support.iverson Nat0.Fast.Zero ((\pi_2 &q) \into \Nat0.Fast) ((\pi_1 &q) == &u)
        := List.Law.counting.replication _ ((\pi_2 &q) \into \Nat0.Fast) (\pi_1 &q).
      leibniz &r in |- *.
      ipso (List.Law.folding.map.case.recurrence _ _ _ _ _).
  }
  ipso (&facto &l).
Qed.

End into. (* Multiset.Law.conversion.into *)

End conversion. (* Multiset.Law.conversion *)

Module iteration. (* Multiset.Law.iteration *)

(* Multiset.Law.iteration.specification *)
Theorem specification
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (x : T A),
      List.collect (Iterable.seed x) = x \into \List[A].
Proof.
  intros A R D x.
  ipso (List.Law.collection.identity (&x \into \List[A])).
Qed.

End iteration. (* Multiset.Law.iteration *)

End Law. (* Multiset.Law *)

End Multiset. (* Multiset *)

#[export]
Abbreviation Multiset := Multiset.T.

Export (notations) Multiset.

#[export]
Existing Instance Multiset.Multiset_iterable.

#[export]
Existing Instance Multiset.Multiset_into_list.

#[export]
Existing Instance Multiset.List_into_multiset.

#[export]
Existing Instance Multiset.Multiset_sized.

#[export]
Existing Instance Multiset.Multiset_inclusion.

#[export]
Existing Instance Multiset.Multiset_emptiable.

#[export]
Instance Multiset_EquivalentTo_setoid
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R},
      Setoid (@Multiset.EquivalentTo A R D) :=
  \fun (A : \Universe) (R : A -> A -> \Prop) (D : \Setoid.Decidable R) .
    ({| Setoid.reflexivity :=
          {| Reflexive.reflexivity := Multiset.Law.equivalence.reflexivity |}
      ; Setoid.symmetry :=
          {| Symmetric.symmetry := Multiset.Law.equivalence.symmetry |}
      ; Setoid.transitivity :=
          {| Transitive.transitivity := Multiset.Law.equivalence.transitivity |} |}).

(* Two multisets are equivalent when every element occurs in both equally often, which [==]
 * decides.
 *)
#[export]
Instance Multiset_EquivalentTo_setoid_decidable
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R},
      \Setoid.Decidable (@Multiset.EquivalentTo A R D) :=
  \fun (A : \Universe) (R : A -> A -> \Prop) (D : \Setoid.Decidable R) .
    ({| Setoid.Decidable.equal_to := @Multiset.equal_to A R D
      ; Setoid.Decidable.reflection := @Multiset.Law.equality.reflection A R D |}).

#[export]
Instance Multiset_container
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R},
      Container (Multiset A) A :=
  \fun (A : \Universe) (R : A -> A -> \Prop) (D : \Setoid.Decidable R) .
    ({| Container.Contains := @Multiset.Contains A R D |}).

(* Under inclusion, [intersection] is the greatest lower bound and [supremum] the least upper
 * bound.
 *)
#[export]
Instance Multiset_intersection_supremum_lattice
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R},
      Lattice ((\included_in) : Multiset A -> Multiset A -> \Prop)
        (@Multiset.intersection A R D) (@Multiset.supremum A R D) :=
  \fun (A : \Universe) (R : A -> A -> \Prop) (D : \Setoid.Decidable R) .
    ({| Lattice.pre_order :=
          {| Order.Pre.reflexivity :=
              {| Reflexive.reflexivity := Multiset.Law.inclusion.reflexivity |}
          ; Order.Pre.transitivity :=
              {| Transitive.transitivity := Multiset.Law.inclusion.transitivity |} |}
      ; Lattice.infimum := Multiset.Law.intersection.infimum
      ; Lattice.supremum := Multiset.Law.supremum.characterization |}).

(* The empty multiset is included in every multiset. *)
#[export]
Instance Multiset_intersection_supremum_bounded_below_lattice
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R},
      Lattice.Bounded.Below ((\included_in) : Multiset A -> Multiset A -> \Prop)
        (@Multiset.intersection A R D) (@Multiset.supremum A R D) \empty :=
  \fun (A : \Universe) (R : A -> A -> \Prop) (D : \Setoid.Decidable R) .
    ({| Lattice.Bounded.Below.lattice := Multiset_intersection_supremum_lattice
      ; Lattice.Bounded.Below.bottom := Multiset.Law.inclusion.bottom |}).

#[export]
Instance Multiset_intersection_supremum_distributive_lattice
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R},
      Lattice.Distributive ((\included_in) : Multiset A -> Multiset A -> \Prop)
        (@Multiset.intersection A R D) (@Multiset.supremum A R D) :=
  \fun (A : \Universe) (R : A -> A -> \Prop) (D : \Setoid.Decidable R) .
    ({| Lattice.Distributive.lattice := Multiset_intersection_supremum_lattice
      ; Lattice.Distributive.distributivity :=
          @Multiset.Law.supremum.left.distributivity.intersection A R D |}).
