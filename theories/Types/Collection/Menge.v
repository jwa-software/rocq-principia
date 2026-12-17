(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Relation.Lattice.
From Principia Require Import Relation.Symmetric.
From Principia Require Import Tactic.EX_FALSO_QUODLIBET.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Unit.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Former.Assert.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Container.
From Principia Require Import Types.Typeclass.Emptiable.
From Principia Require Import Types.Typeclass.Implies.
From Principia Require Import Types.Typeclass.Inclusion.
From Principia Require Import Types.Typeclass.Into.
From Principia Require Import Types.Typeclass.Iterable.
From Principia Require Import Types.Typeclass.Iterator.
From Principia Require Import Types.Typeclass.Nimplies.
From Principia Require Import Types.Typeclass.Not.
From Principia Require Import Types.Typeclass.Or.
From Principia Require Import Types.Typeclass.Setoid.
From Principia Require Import Types.Typeclass.Sized.

#[local]
Unset Elimination Schemes.

(* Sets of elements; [Set] is a keyword of Rocq, so the module takes the German word. *)
Module Menge. (* Menge *)

(* A set of elements, no two of them related by the equivalence that [==] decides. *)
(* Menge.T *)
Inductive T (A : \Universe) {R : A -> A -> \Prop} {D : \Setoid.Decidable R} : \Universe :=
  | introduction : \forall (l : \List[A]), Assert (List.test.distinct l) -> T A.

#[global]
Arguments introduction {A} {R} {D} l p.

#[export]
Abbreviation Menge := T.

#[global]
Bind Scope principia_menge_scope with Menge.T.

#[local]
Open Scope principia_list_scope.

(* The set with no element. *)
(* Menge.empty *)
(* [\forall {A : \Universe} {R : A -> A -> \Prop}, \Setoid.Decidable R -> Menge A] *)
Definition empty := \fun {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} .
  @Menge.introduction A R D [] \verum.

(* The empty set. *)
#[global]
Notation "{}" := (@Emptiable.empty (T _) _)
  : principia_menge_scope.

#[export]
Instance Menge_emptiable
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R}, Emptiable (T A) :=
  \fun (A : \Universe) (R : A -> A -> \Prop) (D : \Setoid.Decidable R) .
    ({| Emptiable.empty := @Menge.empty A R D |}).

(* [s] with [a] added; a set that holds an element related to [a] is left as it is. *)
(* Menge.insert *)
(* [\forall {A : \Universe} {R : A -> A -> \Prop}, \Setoid.Decidable R -> A -> Menge A -> Menge
 *   A]
 *)
Definition insert
  := \fun {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (a : A) (s : T A) .
  match s with
  | Menge.introduction l p =>
      Menge.introduction (List.distinct.insert a l)
        (Biconditional.Law.backward.elimination
          (Assert.Law.specification _)
          (List.Law.distinct.insertion.distinctness a l
            (Biconditional.Law.forward.elimination (Assert.Law.specification _) p)))
  end.

(* The elements of [s] that pass [p]. *)
(* Menge.filter *)
(* [\forall {A : \Universe} {R : A -> A -> \Prop},
 *    \Setoid.Decidable R -> (A -> \Bool) -> Menge A -> Menge A]
 *)
Definition filter
  := \fun {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (p : A -> \Bool)
    (s : T A) .
  match s with
  | Menge.introduction l q =>
      Menge.introduction (List.filter p l)
        (Biconditional.Law.backward.elimination
          (Assert.Law.specification _)
          (List.Law.distinct.filtering.distinctness p l
            (Biconditional.Law.forward.elimination (Assert.Law.specification _) q)))
  end.

(* [s] without the elements related to [a]. *)
(* Menge.remove *)
(* [\forall {A : \Universe} {R : A -> A -> \Prop}, \Setoid.Decidable R -> A -> Menge A -> Menge
 *   A]
 *)
Definition remove
  := \fun {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (a : A) (s : T A) .
  filter (\fun (b : A) . a =/= b) s.

(* The elements of [s], as a list. *)
#[export]
Instance Menge_into_list
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R}, T A \Into \List[A] :=
  \fun (A : \Universe) (R : A -> A -> \Prop) (D : \Setoid.Decidable R) .
    ({| Into.into :=
        \fun (s : T A) .
          match s with
          | Menge.introduction l _ => l
          end |}).

(* [true] for the set of the one value of [Unit], [false] for the empty set. *)
#[export]
Instance Menge_into_bool
  : T \Unit \Into \Bool :=
  {| Into.into :=
      \fun (s : T \Unit) .
        match s with
        | Menge.introduction List.Nil _        => false
        | Menge.introduction (List.Cons _ _) _ => true
        end |}.

(* The set of the elements of [l], which may hold related elements. *)
#[export]
Instance List_into_menge
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R}, \List[A] \Into T A :=
  \fun (A : \Universe) (R : A -> A -> \Prop) (D : \Setoid.Decidable R) .
    ({| Into.into :=
        \fun (l : \List[A]) .
          List.fold.left (\swap insert) \empty l |}).

(* The set of the one value of [Unit] for [true], the empty set for [false]. *)
#[export]
Instance Bool_into_menge
  : \Bool \Into T \Unit :=
  {| Into.into :=
      \fun (b : \Bool) .
        match b return T \Unit with
        | true  => insert Unit.introduction \empty
        | false => \empty
        end |}.

(* The set of the elements written, in any order and with repeats: [{ 3, 1, 3 }] is
 * [{ 3, 1 }].
 *)
#[global]
Notation "{ x , .. , y }" :=
  ((List.Cons x .. (List.Cons y List.Nil) ..) \into T _)
  : principia_menge_scope.

(* The number of elements. *)
(* Menge.size *)
(* [\forall {A : \Universe} {R : A -> A -> \Prop}, \Setoid.Decidable R -> Menge A -> \Nat0.Fast] *)
Definition size
  := \fun {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (s : T A) .
  \cardinality (s \into \List[A]).

#[export]
Instance Menge_sized
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R}, Sized (T A) :=
  \fun (A : \Universe) (R : A -> A -> \Prop) (D : \Setoid.Decidable R) .
    ({| Sized.cardinality := @size A R D |}).

(* [f] folded over the elements of [s] from [z], the accumulator first. *)
(* Menge.fold *)
(* [\forall {A : \Universe} {R : A -> A -> \Prop},
 *    \Setoid.Decidable R -> \forall {B : \Universe}, (B -> A -> B) -> B -> Menge A -> B]
 *)
Definition fold
  := \fun {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} {B : \Universe}
      (f : B -> A -> B) (z : B) (s : T A) .
  List.fold.left f z (s \into \List[A]).

Module test. (* Menge.test *)

(* Whether [s] holds an element related to [a]. *)
(* Menge.test.member *)
(* [\forall {A : \Universe} {R : A -> A -> \Prop}, \Setoid.Decidable R -> A -> Menge A -> \Bool] *)
Definition member
  := \fun {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (a : A) (s : T A) .
  List.test.any (\fun (b : A) . a == b) (s \into \List[A]).

(* Whether every element of [s] is in [t]. *)
(* Menge.test.included *)
(* [\forall {A : \Universe} {R : A -> A -> \Prop},
 *    \Setoid.Decidable R -> Menge A -> Menge A -> \Bool]
 *)
Definition included
  := \fun {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (s : T A) (t : T A) .
  List.test.all (\fun (a : A) . test.member a t) (s \into \List[A]).

End test. (* Menge.test *)

(* [s] holds an element related to [a], which [test.member] decides. *)
#[export]
Instance Menge_container
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R}, Container (T A) A :=
  \fun (A : \Universe) (R : A -> A -> \Prop) (D : \Setoid.Decidable R) .
    ({| Container.Contains :=
          \fun (a : A) (s : T A) .
            test.member a s = true |}).

(* The elements of [s] or of [t]. *)
(* Menge.union *)
(* [\forall {A : \Universe} {R : A -> A -> \Prop},
 *    \Setoid.Decidable R -> Menge A -> Menge A -> Menge A]
 *)
Definition union
  := \fun {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (s : T A) (t : T A) .
  fold (\swap insert) s t.

#[global]
Notation "s ++ t" := (Menge.union s t)
  : principia_menge_scope.

(* The same union under a word, read but never printed. *)
#[global]
Notation "s \union t" := (Menge.union s t)
  (at level 60, right associativity, only parsing)
  : principia_menge_scope.
#[global]
Notation "( ++ )" := Menge.union (only parsing)
  : principia_menge_scope.
#[global]
Notation "( \union )" := Menge.union (only parsing)
  : principia_menge_scope.

(* The elements of [s] that are in [t]. *)
(* Menge.intersection *)
(* [\forall {A : \Universe} {R : A -> A -> \Prop},
 *    \Setoid.Decidable R -> Menge A -> Menge A -> Menge A]
 *)
Definition intersection
  := \fun {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (s : T A) (t : T A) .
  filter (\fun (a : A) . test.member a t) s.

#[global]
Notation "s ** t" := (Menge.intersection s t)
  (at level 40, left associativity)
  : principia_menge_scope.

(* The same intersection under a word, read but never printed. *)
#[global]
Notation "s \intersection t" := (Menge.intersection s t)
  (at level 40, left associativity, only parsing)
  : principia_menge_scope.
#[global]
Notation "( ** )" := Menge.intersection (only parsing)
  : principia_menge_scope.
#[global]
Notation "( \intersection )" := Menge.intersection (only parsing)
  : principia_menge_scope.

(* The elements of [s] that are not in [t]. *)
(* Menge.difference *)
(* [\forall {A : \Universe} {R : A -> A -> \Prop},
 *    \Setoid.Decidable R -> Menge A -> Menge A -> Menge A]
 *)
Definition difference :=
  \fun {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (s : T A) (t : T A) .
  filter (\fun (a : A) . \not (test.member a t)) s.

#[global]
Notation "s -- t" := (Menge.difference s t)
  (at level 50, left associativity)
  : principia_menge_scope.

(* The same difference under a word, read but never printed. *)
#[global]
Notation "s \difference t" := (Menge.difference s t)
  (at level 50, left associativity, only parsing)
  : principia_menge_scope.
#[global]
Notation "( -- )" := Menge.difference (only parsing)
  : principia_menge_scope.
#[global]
Notation "( \difference )" := Menge.difference (only parsing)
  : principia_menge_scope.

(* Every element of [s] is in [t]. *)
#[export]
Instance Menge_inclusion
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R}, Inclusion (T A) :=
  \fun (A : \Universe) (R : A -> A -> \Prop) (D : \Setoid.Decidable R) .
    ({| Inclusion.IncludedIn :=
          \fun (s : T A) (t : T A) .
            \forall (a : A), test.member a s = true -> test.member a t = true |}).

(* [s] and [t] hold the same elements. *)
(* Menge.EquivalentTo *)
(* [\forall {A : \Universe} {R : A -> A -> \Prop},
 *    \Setoid.Decidable R -> Menge A -> Menge A -> \Prop]
 *)
Definition EquivalentTo :=
  \fun {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (s : T A) (t : T A) .
  \forall (a : A), test.member a s = test.member a t.

(* Whether [s] and [t] hold the same elements. *)
(* Menge.equal_to *)
(* [\forall {A : \Universe} {R : A -> A -> \Prop},
 *    \Setoid.Decidable R -> Menge A -> Menge A -> \Bool]
 *)
Definition equal_to :=
  \fun {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (s : T A) (t : T A) .
  test.included s t \and test.included t s.

(* Walking a set visits each of its elements once. *)
#[export]
Instance Menge_iterable
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R}, Iterable (T A) A :=
  \fun (A : \Universe) (R : A -> A -> \Prop) (D : \Setoid.Decidable R) .
    ({| Iterable.State := \List[A]
      ; Iterable.seed := \fun (s : T A) . s \into \List[A]
      ; Iterable.iterator :=
          {| Iterator.next := \fun (l : \List[A]) . List.pop l ; Iterator.wf := List.wf |} |}).

Module Law. (* Menge.Law *)

Module empty. (* Menge.Law.empty *)

(* Menge.Law.empty.membership *)
Theorem membership
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (a : A),
      test.member a \empty = false.
Proof.
  intros A R D a.
  quod idem est.
Qed.

Module conversion. (* Menge.Law.empty.conversion *)

(* Menge.Law.empty.conversion.bool *)
Theorem bool : (empty : T \Unit) \into \Bool = false.
Proof.
  quod idem est.
Qed.

End conversion. (* Menge.Law.empty.conversion *)

End empty. (* Menge.Law.empty *)

Module membership. (* Menge.Law.membership *)

(* Menge.Law.membership.specification *)
Theorem specification
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (a : A) (s : T A),
      a \in s \Biconditional List.test.any (\fun (b : A) . a == b) (s \into \List[A]) = true.
Proof.
  intros A R D a s.
  ipso (Biconditional.Law.reflexivity _).
Qed.

(* Menge.Law.membership.reflection *)
Theorem reflection
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (a : A) (s : T A),
      test.member a s = true \Biconditional a \in s.
Proof.
  intros A R D a s.
  divide et impera; ut supra.
Qed.

(* Related values are in the same sets. *)
(* Menge.Law.membership.respect *)
Theorem respect
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (a : A) (b : A)
    (s : T A),
      R a b -> test.member a s = test.member b s.
Proof.
  intros A R D a b s r.
  ipso (List.Law.distinct.membership.respect &a &b (&s \into \List[A]) &r).
Qed.

End membership. (* Menge.Law.membership *)

Module insertion. (* Menge.Law.insertion *)

(* Menge.Law.insertion.membership *)
Theorem membership
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (a : A) (b : A)
    (s : T A),
      test.member b (insert a s) = true \Biconditional R b a \Disjunction test.member b s = true.
Proof.
  intros A R D a b s.
  match &s : T with | introduction l p end.
  ipso (List.Law.distinct.insertion.membership &a &b &l).
Qed.

Module iteration. (* Menge.Law.insertion.iteration *)

(* Inserting the elements of [k] into [s0] one by one gives a set that holds [a] exactly
 * when [s0] does or [a] is related to an element of [k].
 *)
(* Menge.Law.insertion.iteration.membership *)
Theorem membership
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (a : A) (s0 : T A)
      (k : \List[A]),
      test.member a (List.fold.left (\swap insert) s0 k) = true
      \Biconditional test.member a s0 = true
        \Disjunction List.test.any (\fun (x : A) . a == x) k = true.
Proof.
  intros A R D a s0 k.
  let ins : T &A -> &A -> T &A := (\swap insert).
  let &ins in |- *.
  extro &s0.
  match &k with
  | Nil
  | Cons b (k' by IH)
  end by List.induction.
  - intro s0.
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
    let proof o
      := Bool.Law.or.truth.specification
          (&a == &b)
          (List.test.any (\fun (x : &A) . &a == x) &k').
    let proof r := Setoid.Decidable.reflection &a &b.
    divide et impera.
    + intro c.
      modus aequans &i, &c |- d.
      match &d with | c1 | c2 end.
      * modus aequans &m, &c1 |- e.
        match &e with | e1 | e2 end.
        -- ipso (_ \disj (modus aequans &o, ((modus aequans &r, &e1) \disj _))).
        -- disj &e2, _.
      * ipso (_ \disj (modus aequans &o, (_ \disj &c2))).
    + intro d.
      match &d with | c0 | d' end.
      * modus aequans &m, (_ \disj &c0) |- c1.
        ipso (modus aequans &i, (&c1 \disj _)).
      * modus aequans &o, &d' |- e.
        match &e with | eb | ck end.
        --
          modus aequans &m, ((modus aequans &r, &eb) \disj _) |- c1.
          ipso (modus aequans &i, (&c1 \disj _)).
        --
          ipso (modus aequans &i, (_ \disj &ck)).
Qed.

End iteration. (* Menge.Law.insertion.iteration *)

End insertion. (* Menge.Law.insertion *)

Module filtering. (* Menge.Law.filtering *)

(* Filtering by a test that gives related values the same answer keeps what passes it. *)
(* Menge.Law.filtering.membership *)
Theorem membership
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (p : A -> \Bool) (b : A)
      (s : T A),
      (\forall (x : A) (y : A), R x y -> p x = p y) ->
      test.member b (filter p s) = true
      \Biconditional test.member b s = true \Conjunction p b = true.
Proof.
  intros A R D p b s respectful.
  match &s : T with | introduction l q end.
  ipso (List.Law.distinct.filtering.membership &p &b &l &respectful).
Qed.

End filtering. (* Menge.Law.filtering *)

Module removal. (* Menge.Law.removal *)

(* Menge.Law.removal.membership *)
Theorem membership
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (a : A) (b : A)
    (s : T A),
      test.member b (remove a s) = true
      \Biconditional test.member b s = true \Conjunction (\neg (R b a)).
Proof.
  intros A R D a b s.
  lemma respectful : \forall (x : &A) (y : &A), &R x y -> (&a =/= x) = (&a =/= y).
  {
    intros x y r.
    unfold (_ =/= _) in |- *.
    leibniz
      -> (Setoid.Decidable.Law.equality.symmetry &a &x),
      -> (Setoid.Decidable.Law.equality.symmetry &a &y)
      in |- *.
    leibniz (Setoid.Decidable.Law.equality.respect &x &y &a &r) in |- *.
    quod idem est.
  }
  let proof f := filtering.membership (\fun (x : &A) . &a =/= x) &b &s &respectful.
  let proof n := Setoid.Decidable.Law.inequality.reflection &a &b.
  divide et impera.
  - intro h.
    modus aequans &f, &h |- both.
    match &both with | c nab end.
    let proof nr := modus aequans &n, &nab.
    lemma nba : \neg (&R &b &a).
    {
      intro rba.
      let proof falso := &nr (Symmetric.symmetry &b &a &rba).
      ex &falso quodlibet.
    }
    conj &c, &nba.
  - intro h.
    match &h with | c nba end.
    lemma nab : \neg (&R &a &b).
    {
      intro rab.
      let proof falso := &nba (Symmetric.symmetry &a &b &rab).
      ex &falso quodlibet.
    }
    ipso (modus aequans &f, (&c \conj (modus aequans &n, &nab))).
Qed.

End removal. (* Menge.Law.removal *)

Module union. (* Menge.Law.union *)

(* Menge.Law.union.membership *)
Theorem membership
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (b : A) (s : T A)
    (t : T A),
      test.member b (union s t) = true
      \Biconditional test.member b s = true \Disjunction test.member b t = true.
Proof.
  intros A R D b s t.
  ipso (insertion.iteration.membership &b &s (&t \into \List[A])).
Qed.

(* Menge.Law.union.supremum *)
Theorem supremum
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (s : T A) (t : T A)
      (u : T A),
      union s t \included_in u \Biconditional (s \included_in u \Conjunction t \included_in u).
Proof.
  intros A R D s t u.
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

End union. (* Menge.Law.union *)

Module intersection. (* Menge.Law.intersection *)

(* Menge.Law.intersection.membership *)
Theorem membership
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (b : A) (s : T A)
    (t : T A),
      test.member b (intersection s t) = true
      \Biconditional test.member b s = true \Conjunction test.member b t = true.
Proof.
  intros A R D b s t.
  let proof respectful
    := \fun (x : &A) (y : &A) (r : &R x y) . membership.respect x y &t r.
  ipso (filtering.membership (\fun (a : &A) . test.member a &t) &b &s &respectful).
Qed.

(* Menge.Law.intersection.infimum *)
Theorem infimum
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (s : T A) (t : T A)
      (u : T A),
      u \included_in intersection s t
      \Biconditional (u \included_in s \Conjunction u \included_in t).
Proof.
  intros A R D s t u.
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

Module left. (* Menge.Law.intersection.left *)

Module distributivity. (* Menge.Law.intersection.left.distributivity *)

Module over. (* Menge.Law.intersection.left.distributivity.over *)

(* Each side holds an element exactly when [s] holds it and [t] or [u] does. *)
(* Menge.Law.intersection.left.distributivity.over.union *)
#[local]
Lemma union
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (s : T A) (t : T A)
      (u : T A),
      intersection s (union t u) \included_in union (intersection s t) (intersection s u)
      \Conjunction union (intersection s t) (intersection s u)
                    \included_in intersection s (union t u).
Proof.
  intros A R D s t u.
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

End over. (* Menge.Law.intersection.left.distributivity.over *)

End distributivity. (* Menge.Law.intersection.left.distributivity *)

End left. (* Menge.Law.intersection.left *)

End intersection. (* Menge.Law.intersection *)

Module difference. (* Menge.Law.difference *)

(* Menge.Law.difference.membership *)
Theorem membership
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (b : A) (s : T A)
    (t : T A),
      test.member b (difference s t) = true
      \Biconditional test.member b s = true \Conjunction test.member b t = false.
Proof.
  intros A R D b s t.
  let proof respectful
    := \fun (x : &A) (y : &A) (r : &R x y) . congru (\not), (membership.respect x y &t r).
  let proof f := filtering.membership (\fun (a : &A) . \not (test.member a &t)) &b &s &respectful.
  let proof n := Bool.Law.not.truth.specification (test.member &b &t).
  divide et impera.
  - intro h.
    modus aequans &f, &h |- both.
    match &both with | c nb end.
    ipso (&c \conj (modus aequans &n, &nb)).
  - intro h.
    match &h with | c nb end.
    ipso (modus aequans &f, (&c \conj (modus aequans &n, &nb))).
Qed.

End difference. (* Menge.Law.difference *)

Module inclusion. (* Menge.Law.inclusion *)

(* Menge.Law.inclusion.specification *)
Theorem specification
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R}
      (s : T A) (t : T A),
      s \included_in t
      \Biconditional (\forall (a : A), test.member a s = true -> test.member a t = true).
Proof.
  intros A R D s t.
  ipso (Biconditional.Law.reflexivity _).
Qed.

(* Every element of [l] is in [t] exactly when every value related to one of them is. *)
(* Menge.Law.inclusion.listing *)
#[local]
Lemma listing
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (l : \List[A])
    (t : T A),
      List.test.all (\fun (a : A) . test.member a t) l = true
      \Biconditional (\forall (a : A), List.test.any (\fun (x : A) . a == x) l = true
        -> test.member a t = true).
Proof.
  intros A R D l t.
  match &l with | Nil | Cons x (l' by IH) end by List.induction.
  - divide et impera.
    + intros h a c.
      ex &c quodlibet.
    + intro h.
      quod idem est.
  - let proof both
      := Bool.Law.and.truth.specification (test.member &x &t)
          (List.test.all (\fun (a : &A) . test.member a &t) &l').
    divide et impera.
    + intro h.
      modus aequans &both, &h |- parts.
      match &parts with | mx rest end.
      let proof all := modus aequans &IH, &rest.
      intros a c.
      let proof o
        := Bool.Law.or.truth.specification (&a == &x) (List.test.any (\fun (y : &A) . &a == y) &l').
      modus aequans &o, &c |- d.
      match &d with | ax | al end.
      * let proof r := modus aequans (Setoid.Decidable.reflection &a &x), &ax.
        leibniz (membership.respect &a &x &t &r) in |- *.
        ipso &mx.
      * ipso (&all &a &al).
    + intro h.
      lemma mx : test.member &x &t = true.
      {
        let proof o
          := Bool.Law.or.truth.specification (&x == &x)
              (List.test.any (\fun (y : &A) . &x == y) &l').
        let proof c := modus aequans &o, ((Setoid.Decidable.Law.equality.reflexivity &x) \disj _).
        ipso (&h &x &c).
      }
      lemma rest : List.test.all (\fun (a : &A) . test.member a &t) &l' = true.
      {
        lemma below
          : \forall (a : &A),
              List.test.any (\fun (y : &A) . a == y) &l' = true -> test.member a &t = true.
        {
          intros a al.
          let proof o
            := Bool.Law.or.truth.specification (&a == &x)
                (List.test.any (\fun (y : &A) . &a == y) &l').
          let proof c := modus aequans &o, (_ \disj &al).
          ipso (&h &a &c).
        }
        ipso (modus aequans &IH, &below).
      }
      ipso (modus aequans &both, (&mx \conj &rest)).
Qed.

(* Menge.Law.inclusion.reflection *)
Theorem reflection
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (s : T A) (t : T A),
      test.included s t = true \Biconditional s \included_in t.
Proof.
  intros A R D s t.
  ipso (inclusion.listing (&s \into \List[A]) &t).
Qed.

(* Menge.Law.inclusion.reflexivity *)
Theorem reflexivity
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (s : T A),
      s \included_in s.
Proof.
  intros A R D s.
  ut supra.
Qed.

(* Menge.Law.inclusion.transitivity *)
Theorem transitivity
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (s : T A) (t : T A)
      (u : T A),
      s \included_in t -> t \included_in u -> s \included_in u.
Proof.
  intros A R D s t u st tu.
  intros a c.
  ipso (&tu &a (&st &a &c)).
Qed.

(* Menge.Law.inclusion.bottom *)
Theorem bottom
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (s : T A),
      \empty \included_in s.
Proof.
  intros A R D s.
  intros a c.
  leibniz (empty.membership &a) in &c.
  ex &c quodlibet.
Qed.

End inclusion. (* Menge.Law.inclusion *)

Module equivalence. (* Menge.Law.equivalence *)

(* Menge.Law.equivalence.reflexivity *)
Theorem reflexivity
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (s : T A),
      EquivalentTo s s.
Proof.
  intros A R D s.
  unfold EquivalentTo in |- *.
  intro a.
  quod idem est.
Qed.

(* Menge.Law.equivalence.symmetry *)
Theorem symmetry
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (s : T A) (t : T A),
      EquivalentTo s t -> EquivalentTo t s.
Proof.
  intros A R D s t e.
  unfold EquivalentTo in &e |- *.
  intro a.
  ipso (symm (&e &a)).
Qed.

(* Menge.Law.equivalence.transitivity *)
Theorem transitivity
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (s : T A) (t : T A)
      (u : T A),
      EquivalentTo s t -> EquivalentTo t u -> EquivalentTo s u.
Proof.
  intros A R D s t u st tu.
  unfold EquivalentTo in &st, &tu |- *.
  intro a.
  ipso (trans (&st &a), (&tu &a)).
Qed.

End equivalence. (* Menge.Law.equivalence *)

Module equality. (* Menge.Law.equality *)

(* Menge.Law.equality.reflection *)
Theorem reflection
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (s : T A) (t : T A),
      equal_to s t = true \Biconditional EquivalentTo s t.
Proof.
  intros A R D s t.
  let proof both := Bool.Law.and.truth.specification (test.included &s &t) (test.included &t &s).
  let proof st := inclusion.reflection &s &t.
  let proof ts := inclusion.reflection &t &s.
  divide et impera.
  - intro h.
    modus aequans &both, &h |- parts.
    match &parts with | i j end.
    let proof sti := modus aequans &st, &i.
    let proof tsi := modus aequans &ts, &j.
    unfold EquivalentTo in |- *.
    intro a.
    ipso (Bool.Law.truth.extensionality _ _ ((&sti &a) \iff (&tsi &a))).
  - intro e.
    unfold EquivalentTo in &e.
    lemma sti : &s \included_in &t.
    {
      intros a c.
      leibniz (&e &a) in &c.
      ipso &c.
    }
    lemma tsi : &t \included_in &s.
    {
      intros a c.
      leibniz (symm (&e &a)) in &c.
      ipso &c.
    }
    ipso (modus aequans &both, ((modus aequans &st, &sti) \conj (modus aequans &ts, &tsi))).
Qed.

End equality. (* Menge.Law.equality *)

Module iteration. (* Menge.Law.iteration *)

(* Menge.Law.iteration.specification *)
Theorem specification
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (s : T A),
      List.collect (Iterable.seed s) = s \into \List[A].
Proof.
  intros A R D s.
  ipso (List.Law.collection.identity (&s \into \List[A])).
Qed.

End iteration. (* Menge.Law.iteration *)

Module conversion. (* Menge.Law.conversion *)

Module bool. (* Menge.Law.conversion.bool *)

(* A set of [Unit] is the empty set or the set of its one value. *)
(* Menge.Law.conversion.bool.exhaustion *)
#[local]
Lemma exhaustion
  : \forall (s : T \Unit), s = \empty \Disjunction s = true \into T \Unit.
Proof.
  intro s.
  lemma same
    : \forall (l : \List[\Unit]) (p : Assert (List.test.distinct l))
        (q : Assert (List.test.distinct l)),
        Menge.introduction l p = Menge.introduction l q.
  {
    intros l p q.
    leibniz (Assert.Law.uniqueness _ &p &q) in |- *.
    quod idem est.
  }
  match &s : Menge with | introduction l p end.
  match &l : List with | Nil | Cons u l' end.
  - ipso ((same _ &p _) \disj _).
  - match &u : Unit with | introduction end.
    match &l' : List with | Nil | Cons u' l'' end.
    + ipso (_ \disj (same _ &p _)).
    + simpl &p.
      ex &p quodlibet.
Qed.

(* Menge.Law.conversion.bool.retraction *)
Theorem retraction : \forall (b : \Bool), b \into T \Unit \into \Bool = b.
Proof.
  intro b.
  match &b with | true | false end; quod idem est.
Qed.

(* Menge.Law.conversion.bool.section *)
Theorem section : \forall (s : T \Unit), s \into \Bool \into T \Unit = s.
Proof.
  intro s.
  match (exhaustion &s) with | e | e end; leibniz &e in |- *; quod idem est.
Qed.

(* Menge.Law.conversion.bool.union *)
Theorem union
  : \forall (s : T \Unit) (t : T \Unit),
      (Menge.union s t) \into \Bool = (s \into \Bool) \or (t \into \Bool).
Proof.
  intros s t.
  match (exhaustion &s) with | e | e end; match (exhaustion &t) with | f | f end;
    leibniz &e in |- *; leibniz &f in |- *; quod idem est.
Qed.

(* Menge.Law.conversion.bool.intersection *)
Theorem intersection
  : \forall (s : T \Unit) (t : T \Unit),
      (Menge.intersection s t) \into \Bool = (s \into \Bool) \and (t \into \Bool).
Proof.
  intros s t.
  match (exhaustion &s) with | e | e end; match (exhaustion &t) with | f | f end;
    leibniz &e in |- *; leibniz &f in |- *; quod idem est.
Qed.

(* Menge.Law.conversion.bool.difference *)
Theorem difference
  : \forall (s : T \Unit) (t : T \Unit),
      (Menge.difference s t) \into \Bool = (s \into \Bool) \nimplies (t \into \Bool).
Proof.
  intros s t.
  match (exhaustion &s) with | e | e end; match (exhaustion &t) with | f | f end;
    leibniz &e in |- *; leibniz &f in |- *; quod idem est.
Qed.

(* Menge.Law.conversion.bool.inclusion *)
Theorem inclusion
  : \forall (s : T \Unit) (t : T \Unit),
      s \included_in t \Biconditional ((s \into \Bool) \implies (t \into \Bool)) = true.
Proof.
  intros s t.
  lemma computation
    : test.included &s &t = (&s \into \Bool) \implies (&t \into \Bool).
  {
    match (exhaustion &s) with | e | e end; match (exhaustion &t) with | f | f end;
      leibniz &e in |- *; leibniz &f in |- *; quod idem est.
  }
  leibniz (symm &computation) in |- *.
  ipso (Biconditional.Law.symmetry (Menge.Law.inclusion.reflection &s &t)).
Qed.

End bool. (* Menge.Law.conversion.bool *)

End conversion. (* Menge.Law.conversion *)

End Law. (* Menge.Law *)

End Menge. (* Menge *)

#[export]
Abbreviation Menge := Menge.T.

Export (notations) Menge.

#[export]
Existing Instance Menge.Menge_iterable.

#[export]
Existing Instance Menge.Menge_into_list.

#[export]
Existing Instance Menge.Menge_into_bool.

#[export]
Existing Instance Menge.List_into_menge.

#[export]
Existing Instance Menge.Bool_into_menge.

#[export]
Existing Instance Menge.Menge_sized.

#[export]
Existing Instance Menge.Menge_inclusion.

#[export]
Existing Instance Menge.Menge_emptiable.

#[export]
Instance Menge_EquivalentTo_setoid
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R},
      Setoid (@Menge.EquivalentTo A R D) :=
  \fun (A : \Universe) (R : A -> A -> \Prop) (D : \Setoid.Decidable R) .
    ({| Setoid.reflexivity :=
          {| Reflexive.reflexivity := Menge.Law.equivalence.reflexivity |}
      ; Setoid.symmetry :=
          {| Symmetric.symmetry := Menge.Law.equivalence.symmetry |}
      ; Setoid.transitivity :=
          {| Transitive.transitivity := Menge.Law.equivalence.transitivity |} |}).

(* Two sets are equivalent when they hold the same elements, which [==] decides. *)
#[export]
Instance Menge_EquivalentTo_setoid_decidable
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R},
      \Setoid.Decidable (@Menge.EquivalentTo A R D) :=
  \fun (A : \Universe) (R : A -> A -> \Prop) (D : \Setoid.Decidable R) .
    ({| Setoid.Decidable.equal_to := @Menge.equal_to A R D
      ; Setoid.Decidable.reflection := @Menge.Law.equality.reflection A R D |}).

#[export]
Existing Instance Menge.Menge_container.

(* Under inclusion, [intersection] is the greatest lower bound and [union] the least upper
 * bound.
 *)
#[export]
Instance Menge_intersection_union_lattice
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R},
      Lattice ((\included_in) : Menge A -> Menge A -> \Prop)
        (@Menge.intersection A R D) (@Menge.union A R D) :=
  \fun (A : \Universe) (R : A -> A -> \Prop) (D : \Setoid.Decidable R) .
    ({| Lattice.pre_order :=
          {| Order.Pre.reflexivity :=
              {| Reflexive.reflexivity := Menge.Law.inclusion.reflexivity |}
          ; Order.Pre.transitivity :=
              {| Transitive.transitivity := Menge.Law.inclusion.transitivity |} |}
      ; Lattice.infimum := Menge.Law.intersection.infimum
      ; Lattice.supremum := Menge.Law.union.supremum |}).

(* The empty set is included in every set. *)
#[export]
Instance Menge_intersection_union_bounded_below_lattice
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R},
      Lattice.Bounded.Below ((\included_in) : Menge A -> Menge A -> \Prop)
        (@Menge.intersection A R D) (@Menge.union A R D) \empty :=
  \fun (A : \Universe) (R : A -> A -> \Prop) (D : \Setoid.Decidable R) .
    ({| Lattice.Bounded.Below.lattice := Menge_intersection_union_lattice
      ; Lattice.Bounded.Below.bottom := Menge.Law.inclusion.bottom |}).

#[export]
Instance Menge_intersection_union_distributive_lattice
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R},
      Lattice.Distributive ((\included_in) : Menge A -> Menge A -> \Prop)
        (@Menge.intersection A R D) (@Menge.union A R D) :=
  \fun (A : \Universe) (R : A -> A -> \Prop) (D : \Setoid.Decidable R) .
    ({| Lattice.Distributive.lattice := Menge_intersection_union_lattice
      ; Lattice.Distributive.distributivity :=
          Menge.Law.intersection.left.distributivity.over.union |}).
