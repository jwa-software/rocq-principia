(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Relation.Equivalence.
From Principia Require Import Relation.Lattice.
From Principia Require Import Relation.Symmetric.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Collection.Tree.
From Principia Require Import Types.Collection.Tree.Avl.
From Principia Require Import Types.Collection.Tree.Bst.
From Principia Require Import Types.Former.Assert.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Number.Nat0.Fast.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Container.
From Principia Require Import Types.Typeclass.Iterable.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Sized.

Local Unset Elimination Schemes.

Local Open Scope principia_container_scope.

(* [Menge] is the word Georg Cantor used for a set; [Set] is a keyword of
 * Rocq and names no module.
 *)
Module Menge. (* Menge *)

(* A set of elements kept in the order [compare] decides: an AVL tree together
 * with the proof that it passes [Tree.Avl.test.valid], so that every value of the
 * type is measured, balanced and ordered, and no law needs those premises.
 *)
Module Sorted. (* Menge.Sorted *)

(* The proof is a [Bool] check under [Assert], whose proofs are all equal,
 * so two sets with the same tree are the same set.
 *)
(* Menge.Sorted.T *)
Inductive T {A : Type} (compare : A -> A -> Comparison) : Type :=
  | introduction : forall (t : Tree.Avl A), Assert (Tree.Avl.test.valid compare t) -> T compare.

Arguments introduction {A} {compare} t p.

Abbreviation Sorted := T.

Bind Scope principia_menge_scope with Menge.Sorted.T.

(* The set with no element. The check computes to [true] on a leaf, so
 * [Verum]'s proof [I] is its proof.
 *)
(* Menge.Sorted.empty *)
(* [forall {A : Type}, (A -> A -> Comparison) -> Sorted compare] *)
Definition empty := fun {A : Type} (compare : A -> A -> Comparison) .
  @Menge.Sorted.introduction A compare Tree.Avl.Leaf I.

(* The empty set, its order read off the expected type. *)
Notation "{}" := (Menge.Sorted.empty _)
  : principia_menge_scope.

(* [Tree.Avl.insert], with the proof rebuilt from the three [preservation] laws
 * of [Tree.Avl.insertion]. Keeping the order needs [compare] to decide a strict
 * order, so [insert] takes that fact as an instance.
 *)
(* Menge.Sorted.insert *)
(* [forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
 *   Ordered compare lt -> A -> Sorted compare -> Sorted compare]
 *)
Definition insert
  := fun {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt} (a : A) (s : Sorted compare) .
  match s with
  | Menge.Sorted.introduction t p =>
      Menge.Sorted.introduction
        (Tree.Avl.insert compare a t)
        (Biconditional.Law.backward.elimination
          (Tree.Avl.Law.validity.reflection C (Tree.Avl.insert compare a t))
          (match Biconditional.Law.forward.elimination (Tree.Avl.Law.validity.reflection C t) p with
           | Conjunction.introduction m (Conjunction.introduction b o) =>
            conjoin (Tree.Avl.Law.insertion.preservation.measurement compare a t m),
              (conjoin (Tree.Avl.Law.insertion.preservation.balance compare a t m b),
                (Tree.Avl.Law.insertion.preservation.order C a t o))
           end))
  end.

(* [Tree.Avl.remove], with the proof rebuilt from the three [preservation] laws
 * of [Tree.Avl.removal]; it takes the fact that [compare] decides a strict order as
 * [insert] does.
 *)
(* Menge.Sorted.remove *)
(* [forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
 *   Ordered compare lt -> A -> Sorted compare -> Sorted compare]
 *)
Definition remove
  := fun {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt} (a : A) (s : Sorted compare) .
  match s with
  | Menge.Sorted.introduction t p =>
      Menge.Sorted.introduction
        (Tree.Avl.remove compare a t)
        (Biconditional.Law.backward.elimination
          (Tree.Avl.Law.validity.reflection C (Tree.Avl.remove compare a t))
          (match Biconditional.Law.forward.elimination (Tree.Avl.Law.validity.reflection C t) p with
           | Conjunction.introduction m (Conjunction.introduction b o) =>
            conjoin (Tree.Avl.Law.removal.preservation.measurement compare a t m),
              (conjoin (Tree.Avl.Law.removal.preservation.balance compare a t m b),
                (Tree.Avl.Law.removal.preservation.order C a t o))
           end))
  end.

Module convert. (* Menge.Sorted.convert *)

Module into. (* Menge.Sorted.convert.into *)

(* The tree inside. *)
(* Menge.Sorted.convert.into.avl *)
(* [forall {A : Type} {compare : A -> A -> Comparison}, Sorted compare -> Tree.Avl A] *)
Definition avl := fun {A : Type} {compare : A -> A -> Comparison} (s : Sorted compare) .
  match s with
  | Menge.Sorted.introduction t _ => t
  end.

(* The elements in order. *)
(* Menge.Sorted.convert.into.list *)
(* [forall {A : Type} {compare : A -> A -> Comparison}, Sorted compare -> List A] *)
Definition list := fun {A : Type} {compare : A -> A -> Comparison} (s : Sorted compare) .
  Tree.Binary.convert.into.list (Tree.Avl.convert.into.tree (convert.into.avl s)).

End into. (* Menge.Sorted.convert.into *)

Module from. (* Menge.Sorted.convert.from *)

(* The elements of [l] inserted from the left; an element that occurs twice
 * is held once.
 *)
(* Menge.Sorted.convert.from.list *)
(* [forall {A : Type} (compare : A -> A -> Comparison) {lt : A -> A -> Prop},
 *   Ordered compare lt -> List A -> Sorted compare]
 *)
Definition list
  := fun {A : Type} (compare : A -> A -> Comparison) {lt : A -> A -> Prop}
      {C : Ordered compare lt} (l : List A) .
  List.fold.left (fun (s : Sorted compare) (a : A) . insert a s) (empty compare) l.

End from. (* Menge.Sorted.convert.from *)

End convert. (* Menge.Sorted.convert *)

(* The set of the elements written, in any order and with repeats: [{ 3, 1, 3 }] is
 * [{ 1, 3 }]. Its order is read off the expected type.
 *)
Notation "{ x , .. , y }" :=
  (Menge.Sorted.convert.from.list _ (List.Cons x .. (List.Cons y List.Nil) ..))
  : principia_menge_scope.

(* The number of elements. *)
(* Menge.Sorted.size *)
(* [forall {A : Type} {compare : A -> A -> Comparison}, Sorted compare -> Nat0.Fast] *)
Definition size := fun {A : Type} {compare : A -> A -> Comparison} (s : Sorted compare) .
  Tree.Binary.size (Tree.Avl.convert.into.tree (convert.into.avl s)).

(* [f] applied to the elements in order, the accumulator first, as
 * [List.fold.left] takes it.
 *)
(* Menge.Sorted.fold *)
(* [forall {A : Type} {compare : A -> A -> Comparison} {B : Type},
 *   (B -> A -> B) -> B -> Sorted compare -> B]
 *)
Definition fold := fun {A : Type} {compare : A -> A -> Comparison} {B : Type} (f : B -> A -> B)
                    (z : B) (s : Sorted compare) .
  List.fold.left f z (convert.into.list s).

Module test. (* Menge.Sorted.test *)

(* The search of [Tree.Avl.test.member] on the tree inside; it needs no proof. *)
(* Menge.Sorted.test.member *)
(* [forall {A : Type} {compare : A -> A -> Comparison}, A -> Sorted compare -> Bool] *)
Definition member := fun {A : Type} {compare : A -> A -> Comparison} (a : A) (s : Sorted compare) .
  Tree.Avl.test.member compare a (convert.into.avl s).

(* Whether every element of [s] is in [t], asked of the elements in order;
 * [test.included s t] reads as [test.member a s] does, the container last.
 *)
(* Menge.Sorted.test.included *)
(* [forall {A : Type} {compare : A -> A -> Comparison}, Sorted compare -> Sorted compare -> Bool] *)
Definition included := fun {A : Type} {compare : A -> A -> Comparison} (s : Sorted compare)
                        (t : Sorted compare) .
  fold (fun (b : Bool) (a : A) . Bool.and b (test.member a t)) true s.

(* Whether two sets hold the same elements: each is included in the other. *)
(* Menge.Sorted.test.equivalent *)
(* [forall {A : Type} {compare : A -> A -> Comparison}, Sorted compare -> Sorted compare -> Bool] *)
Definition equivalent := fun {A : Type} {compare : A -> A -> Comparison} (s : Sorted compare)
                          (t : Sorted compare) .
  Bool.and (test.included s t) (test.included t s).

End test. (* Menge.Sorted.test *)

(* [a] is an element of [s], which [test.member] decides. *)
(* Menge.Sorted.Contains *)
(* [forall {A : Type} {compare : A -> A -> Comparison}, A -> Sorted compare -> Prop] *)
Definition Contains := fun {A : Type} {compare : A -> A -> Comparison} (a : A) (s : Sorted compare) .
  test.member a s = true.

(* The smallest element; [None] on the empty set. *)
(* Menge.Sorted.minimum *)
(* [forall {A : Type} {compare : A -> A -> Comparison}, Sorted compare -> Option A] *)
Definition minimum := fun {A : Type} {compare : A -> A -> Comparison} (s : Sorted compare) .
  Tree.Avl.minimum (convert.into.avl s).

(* The greatest element; [None] on the empty set. *)
(* Menge.Sorted.maximum *)
(* [forall {A : Type} {compare : A -> A -> Comparison}, Sorted compare -> Option A] *)
Definition maximum := fun {A : Type} {compare : A -> A -> Comparison} (s : Sorted compare) .
  Tree.Avl.maximum (convert.into.avl s).

(* The greatest element at or below [a]; [None] where every element is above
 * [a].
 *)
(* Menge.Sorted.floor *)
(* [forall {A : Type} {compare : A -> A -> Comparison}, A -> Sorted compare -> Option A] *)
Definition floor := fun {A : Type} {compare : A -> A -> Comparison} (a : A) (s : Sorted compare) .
  Tree.Avl.floor compare (fun (b : A) . b) a (convert.into.avl s).

(* The least element at or above [a]; [None] where every element is below
 * [a].
 *)
(* Menge.Sorted.ceiling *)
(* [forall {A : Type} {compare : A -> A -> Comparison}, A -> Sorted compare -> Option A] *)
Definition ceiling := fun {A : Type} {compare : A -> A -> Comparison} (a : A) (s : Sorted compare) .
  Tree.Avl.ceiling compare (fun (b : A) . b) a (convert.into.avl s).

(* The elements that pass [p], gathered into a set of their own. *)
(* Menge.Sorted.filter *)
(* [forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
 *   Ordered compare lt -> (A -> Bool) -> Sorted compare -> Sorted compare]
 *)
Definition filter
  := fun {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt} (p : A -> Bool) (s : Sorted compare) .
  convert.from.list compare (List.filter p (convert.into.list s)).

(* The elements of [t] inserted into [s] one by one. *)
(* Menge.Sorted.union *)
(* [forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
 *   Ordered compare lt -> Sorted compare -> Sorted compare -> Sorted compare]
 *)
Definition union
  := fun {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt} (s : Sorted compare) (t : Sorted compare) .
  fold (fun (u : Sorted compare) (a : A) . insert a u) s t.

Notation "s ++ t" := (Menge.Sorted.union s t)
  : principia_menge_scope.

(* The same union under a word, read but never printed. *)
Notation "s \union t" := (Menge.Sorted.union s t)
  (at level 60, right associativity, only parsing)
  : principia_menge_scope.

(* Menge.Sorted.intersection *)
(* [forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
 *   Ordered compare lt -> Sorted compare -> Sorted compare -> Sorted compare]
 *)
Definition intersection
  := fun {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt} (s : Sorted compare) (t : Sorted compare) .
  filter (fun (a : A) . test.member a t) s.

Notation "s ** t" := (Menge.Sorted.intersection s t)
  (at level 40, left associativity)
  : principia_menge_scope.

(* The same intersection under a word, read but never printed. *)
Notation "s \intersection t" := (Menge.Sorted.intersection s t)
  (at level 40, left associativity, only parsing)
  : principia_menge_scope.

(* Menge.Sorted.difference *)
(* [forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
 *   Ordered compare lt -> Sorted compare -> Sorted compare -> Sorted compare]
 *)
Definition difference
  := fun {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt} (s : Sorted compare) (t : Sorted compare) .
  filter (fun (a : A) . Bool.negate (test.member a t)) s.

Notation "s -- t" := (Menge.Sorted.difference s t)
  (at level 50, left associativity)
  : principia_menge_scope.

(* The same difference under a word, read but never printed. *)
Notation "s \difference t" := (Menge.Sorted.difference s t)
  (at level 50, left associativity, only parsing)
  : principia_menge_scope.

(* Every element of [s] is in [t]. *)
(* Menge.Sorted.Included *)
(* [forall {A : Type} {compare : A -> A -> Comparison}, Sorted compare -> Sorted compare -> Prop] *)
Definition Included := fun {A : Type} {compare : A -> A -> Comparison} (s : Sorted compare)
                        (t : Sorted compare) .
  forall (a : A), test.member a s = true -> test.member a t = true.

(* The same tree inside: two sets of the same elements in trees of two
 * shapes are two values.
 *)
(* Menge.Sorted.equal_to *)
(* [forall {A : Type} {compare : A -> A -> Comparison},
 *    (A -> A -> Bool) -> Sorted compare -> Sorted compare -> Bool]
 *)
Definition equal_to := fun {A : Type} {compare : A -> A -> Comparison} (tester : A -> A -> Bool)
                    (s1 : Sorted compare) (s2 : Sorted compare) .
  Tree.Avl.equal_to tester (convert.into.avl s1) (convert.into.avl s2).

(* The same answer of [test.member] at every element: the sets hold the same
 * elements, whatever the shapes of their trees.
 *)
(* Menge.Sorted.Equivalent *)
(* [forall {A : Type} {compare : A -> A -> Comparison}, Sorted compare -> Sorted compare -> Prop] *)
Definition Equivalent := fun {A : Type} {compare : A -> A -> Comparison} (s : Sorted compare)
                          (t : Sorted compare) .
  forall (a : A), test.member a s = test.member a t.

(* A set walks as the list of its elements in order. *)
Instance Menge_Sorted_iterable
  : forall {A : Type} {compare : A -> A -> Comparison}, Iterable (Sorted compare) A :=
  fun (A : Type) (compare : A -> A -> Comparison) .
    ({| Iterable.State := List A
      ; Iterable.seed := fun (s : Sorted compare) . convert.into.list s
      ; Iterable.iterator :=
          {| Iterator.next := fun (l : List A) . List.pop l ; Iterator.wf := List.wf |} |}).

Module Law. (* Menge.Sorted.Law *)

(* Menge.Sorted.Law.emptiness *)
Theorem emptiness
  : forall {A : Type} (compare : A -> A -> Comparison) (a : A), test.member a (empty compare) = false.
Proof.
  intros A compare a.
  quod idem est.
Qed.

Module insertion. (* Menge.Sorted.Law.insertion *)

(* The search on the tree after [Tree.Avl.insert] answers the tree's membership,
 * since the tree is still ordered; the membership law of [Tree.Avl.insert] then
 * carries it back to a search on the tree before.
 *)
(* Menge.Sorted.Law.insertion.membership *)
Theorem membership
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt} (a : A) (b : A) (s : Sorted compare),
      test.member b (insert a s) = true <-> b = a \/ test.member b s = true.
Proof.
  intros A compare lt C a b s.
  match &s with | introduction t p end.
  let proof parts := Biconditional.Law.forward.elimination (Tree.Avl.Law.validity.reflection &C &t) &p.
  match &parts with | m rest end.
  match &rest with | bt o end.
  let proof o' := Tree.Avl.Law.insertion.preservation.order &C &a &t &o.
  let proof after := Tree.Avl.Law.search.specification &C &b (Tree.Avl.insert &compare &a &t) &o'.
  let proof added := Tree.Avl.Law.insertion.membership &C &a &b &t.
  let proof before := Tree.Avl.Law.search.specification &C &b &t &o.
  lemma shown
    : Tree.Avl.test.member &compare &b (Tree.Avl.insert &compare &a &t) = true
      <-> &b = &a \/ Tree.Avl.test.member &compare &b &t = true.
  {
    divide et impera.
    - intro h.
      modus aequans &after, &h |- h1.
      modus aequans &added, &h1 |- h2.
      match &h2 with | e | inside end.
      + disj &e, _.
      + ipso (disjoin _, (modus aequans &before, &inside)).
    - intro h.
      match &h with | e | found end.
      + modus aequans &added, (disjoin &e, _) |- h1.
        ipso (modus aequans &after, &h1).
      + modus aequans &before, &found |- inside.
        modus aequans &added, (disjoin _, &inside) |- h1.
        ipso (modus aequans &after, &h1).
  }
  ipso &shown.
Qed.

(* Menge.Sorted.Law.insertion.congruence *)
Theorem congruence
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt} (a : A) (s : Sorted compare) (s' : Sorted compare),
      Equivalent s s' -> Equivalent (insert a s) (insert a s').
Proof.
  intros A compare lt C a s s' h.
  simpl Equivalent in &h |- *.
  intro b.
  match (test.member &b (insert &a &s)) with | | end |- x.
  - let proof l := insertion.membership &a &b &s.
    leibniz (&h &b) in &l.
    let proof r := insertion.membership &a &b &s'.
    ipso (modus aequans &r, (modus aequans &l, &x)).
  - match (test.member &b (insert &a &s')) with | | end |- y.
    + let proof l := insertion.membership &a &b &s.
      leibniz (&h &b) in &l.
      let proof r := insertion.membership &a &b &s'.
      let proof t := modus aequans &l, (modus aequans &r, &y).
      ex (trans (symm &x), &t) quodlibet.
    + quod idem est.
Qed.

(* Two insertions hold the same elements in either order. *)
(* Menge.Sorted.Law.insertion.commutation *)
Theorem commutation
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt} (a : A) (b : A) (s : Sorted compare),
      Equivalent (insert a (insert b s)) (insert b (insert a s)).
Proof.
  intros A compare lt C a b s.
  lemma one
    : forall (x : &A) (y : &A) (c : &A),
        test.member c (insert x (insert y &s)) = true -> test.member c (insert y (insert x &s)) = true.
  {
    intros x y c m.
    modus aequans (insertion.membership &x &c (insert &y &s)), &m |- z.
    match &z with | e | n end.
    - lemma inner : test.member &c (insert &x &s) = true.
      {
        ipso (modus aequans (insertion.membership &x &c &s), (disjoin &e, _)).
      }
      ipso (modus aequans (insertion.membership &y &c (insert &x &s)), (disjoin _, &inner)).
    - modus aequans (insertion.membership &y &c &s), &n |- w.
      match &w with | e | o end.
      + ipso (modus aequans (insertion.membership &y &c (insert &x &s)), (disjoin &e, _)).
      + lemma inner : test.member &c (insert &x &s) = true.
        {
          ipso (modus aequans (insertion.membership &x &c &s), (disjoin _, &o)).
        }
        ipso (modus aequans (insertion.membership &y &c (insert &x &s)), (disjoin _, &inner)).
  }
  simpl Equivalent in |- *.
  intro c.
  match (test.member &c (insert &a (insert &b &s))) with | | end |- x.
  - ipso (&one &a &b &c &x).
  - match (test.member &c (insert &b (insert &a &s))) with | | end |- y.
    + let proof t := &one &b &a &c &y.
      ex (trans (symm &x), &t) quodlibet.
    + quod idem est.
Qed.

Module iteration. (* Menge.Sorted.Law.insertion.iteration *)

(* The elements of [k] inserted into [s0] from the left: an element is in
 * the end exactly when it was in [s0] or is in [k].
 *)
(* Menge.Sorted.Law.insertion.iteration.membership *)
Theorem membership
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt} (a : A) (s0 : Sorted compare) (k : List A),
      test.member a (List.fold.left (fun (u : Sorted compare) (b : A) . insert b u) s0 k) = true
      <-> test.member a s0 = true \/ (k contains_member a)%list.
Proof.
  intros A compare lt C a s0 k.
  let ins := fun (u : Sorted &compare) (b : &A) . insert b u.
  let &ins in |- *.
  extro &s0.
  match &k with | | b k' by IH end per List.induction.
  - intro s0.
    simpl in |- *.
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
        -- ipso (disjoin _, (disjoin &e1, _)).
        -- disj &e2, _.
      * ipso (disjoin _, (disjoin _, &c2)).
    + intro d.
      match &d with | c0 | d' end.
      * modus aequans &m, (disjoin _, &c0) |- c1.
        ipso (modus aequans &i, (disjoin &c1, _)).
      * match &d' with | e | ck end.
        --
          modus aequans &m, (disjoin &e, _) |- c1.
          ipso (modus aequans &i, (disjoin &c1, _)).
        -- ipso (modus aequans &i, (disjoin _, &ck)).
Qed.

End iteration. (* Menge.Sorted.Law.insertion.iteration *)

Module size. (* Menge.Sorted.Law.insertion.size *)

(* Menge.Sorted.Law.insertion.size.growth *)
Theorem growth
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt} (a : A) (s : Sorted compare),
      test.member a s = false -> size (insert a s) = (++ (size s))%nat0_fast.
Proof.
  intros A compare lt C a s.
  match &s with | introduction t p end.
  simpl test.member, size, insert, convert.into.avl in |- *.
  ipso (Tree.Avl.Law.insertion.size.growth &compare &a &t).
Qed.

(* Menge.Sorted.Law.insertion.size.invariance *)
Theorem invariance
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt} (a : A) (s : Sorted compare),
      test.member a s = true -> size (insert a s) = size s.
Proof.
  intros A compare lt C a s.
  match &s with | introduction t p end.
  simpl test.member, size, insert, convert.into.avl in |- *.
  ipso (Tree.Avl.Law.insertion.size.invariance &compare &a &t).
Qed.

End size. (* Menge.Sorted.Law.insertion.size *)

End insertion. (* Menge.Sorted.Law.insertion *)

Module removal. (* Menge.Sorted.Law.removal *)

(* The search on the tree after [Tree.Avl.remove] answers the tree's membership,
 * since the tree is still ordered; the membership law of [Tree.Avl.remove] then
 * carries it back to a search on the tree before.
 *)
(* Menge.Sorted.Law.removal.membership *)
Theorem membership
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt} (a : A) (b : A) (s : Sorted compare),
      test.member b (remove a s) = true <-> test.member b s = true /\ ~ (b = a).
Proof.
  intros A compare lt C a b s.
  match &s with | introduction t p end.
  let proof parts := Biconditional.Law.forward.elimination (Tree.Avl.Law.validity.reflection &C &t) &p.
  match &parts with | m rest end.
  match &rest with | bt o end.
  let proof o' := Tree.Avl.Law.removal.preservation.order &C &a &t &o.
  let proof after := Tree.Avl.Law.search.specification &C &b (Tree.Avl.remove &compare &a &t) &o'.
  let proof removed := Tree.Avl.Law.removal.membership &C &a &b &t &o.
  let proof before := Tree.Avl.Law.search.specification &C &b &t &o.
  lemma shown
    : Tree.Avl.test.member &compare &b (Tree.Avl.remove &compare &a &t) = true
      <-> Tree.Avl.test.member &compare &b &t = true /\ ~ (&b = &a).
  {
    divide et impera.
    - intro h.
      modus aequans &after, &h |- h1.
      modus aequans &removed, &h1 |- h2.
      match &h2 with | inside differs end.
      ipso (conjoin (modus aequans &before, &inside), &differs).
    - intro h.
      match &h with | found differs end.
      modus aequans &before, &found |- inside.
      modus aequans &removed, (conjoin &inside, &differs) |- h1.
      ipso (modus aequans &after, &h1).
  }
  ipso &shown.
Qed.

(* Menge.Sorted.Law.removal.congruence *)
Theorem congruence
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt} (a : A) (s : Sorted compare) (s' : Sorted compare),
      Equivalent s s' -> Equivalent (remove a s) (remove a s').
Proof.
  intros A compare lt C a s s' h.
  simpl Equivalent in &h |- *.
  intro b.
  match (test.member &b (remove &a &s)) with | | end |- x.
  - let proof l := removal.membership &a &b &s.
    leibniz (&h &b) in &l.
    let proof r := removal.membership &a &b &s'.
    ipso (modus aequans &r, (modus aequans &l, &x)).
  - match (test.member &b (remove &a &s')) with | | end |- y.
    + let proof l := removal.membership &a &b &s.
      leibniz (&h &b) in &l.
      let proof r := removal.membership &a &b &s'.
      let proof t := modus aequans &l, (modus aequans &r, &y).
      ex (trans (symm &x), &t) quodlibet.
    + quod idem est.
Qed.

Module size. (* Menge.Sorted.Law.removal.size *)

(* Menge.Sorted.Law.removal.size.shrinkage *)
Theorem shrinkage
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt} (a : A) (s : Sorted compare),
      test.member a s = true -> (++ (size (remove a s)))%nat0_fast = size s.
Proof.
  intros A compare lt C a s.
  match &s with | introduction t p end.
  simpl test.member, size, remove, convert.into.avl in |- *.
  ipso (Tree.Avl.Law.removal.size.shrinkage &compare &a &t).
Qed.

(* Menge.Sorted.Law.removal.size.invariance *)
Theorem invariance
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt} (a : A) (s : Sorted compare),
      test.member a s = false -> size (remove a s) = size s.
Proof.
  intros A compare lt C a s.
  match &s with | introduction t p end.
  simpl test.member, size, remove, convert.into.avl in |- *.
  ipso (Tree.Avl.Law.removal.size.invariance &compare &a &t).
Qed.

End size. (* Menge.Sorted.Law.removal.size *)

End removal. (* Menge.Sorted.Law.removal *)

Module conversion. (* Menge.Sorted.Law.conversion *)

(* Menge.Sorted.Law.conversion.injectivity *)
Theorem injectivity
  : forall {A : Type} {compare : A -> A -> Comparison} (s1 : Sorted compare) (s2 : Sorted compare),
      convert.into.avl s1 = convert.into.avl s2 -> s1 = s2.
Proof.
  intros A compare s1 s2.
  match &s1 with | introduction t1 p1 end.
  match &s2 with | introduction t2 p2 end.
  simpl convert.into.avl in |- *.
  intro e.
  extro &p2.
  match &e with end.
  intro p2.
  ipso (congru (Menge.Sorted.introduction &t1), (Assert.Law.uniqueness _ &p1 &p2)).
Qed.

(* Menge.Sorted.Law.conversion.size *)
Theorem size
  : forall {A : Type} {compare : A -> A -> Comparison} (s : Sorted compare),
      List.length (convert.into.list s) = size s.
Proof.
  intros A compare s.
  match &s with | introduction t p end.
  ipso (Tree.Binary.Law.conversion.size (Tree.Avl.convert.into.tree &t)).
Qed.

(* The search answers the membership of the tree, since the tree is ordered,
 * and the tree's members are those of its list.
 *)
(* Menge.Sorted.Law.conversion.membership *)
Theorem membership
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt} (a : A) (s : Sorted compare),
      test.member a s = true <-> (convert.into.list s contains_member a)%list.
Proof.
  intros A compare lt C a s.
  match &s with | introduction t p end.
  let proof parts := Biconditional.Law.forward.elimination (Tree.Avl.Law.validity.reflection &C &t) &p.
  match &parts with | m rest end.
  match &rest with | bt o end.
  let proof found := Tree.Avl.Law.search.specification &C &a &t &o.
  let proof listed := Tree.Binary.Law.conversion.membership &a (Tree.Avl.convert.into.tree &t).
  ipso (Biconditional.Law.transitivity &found &listed).
Qed.

Module list. (* Menge.Sorted.Law.conversion.list *)

(* Menge.Sorted.Law.conversion.list.emptiness *)
Theorem emptiness
  : forall {A : Type} (compare : A -> A -> Comparison) {lt : A -> A -> Prop}
      {C : Ordered compare lt},
      @convert.from.list A compare lt C []%list = empty compare.
Proof.
  intros A compare lt C.
  quod idem est.
Qed.

(* The last element of the list is inserted last. *)
(* Menge.Sorted.Law.conversion.list.appending *)
Theorem appending
  : forall {A : Type} (compare : A -> A -> Comparison) {lt : A -> A -> Prop}
      {C : Ordered compare lt} (l : List A) (a : A),
      convert.from.list compare (List.append l a) = insert a (convert.from.list compare l).
Proof.
  intros A compare lt C l a.
  simpl convert.from.list in |- *.
  leibniz
    (List.Law.appending.specification &l &a),
    (List.Law.folding.left.composition.over.concatenation
      (fun (s : Sorted &compare) (b : &A) . insert b s) (empty &compare) &l (&a :: [])%list)
    in |- *.
  quod idem est.
Qed.

(* [insertion.iteration.membership] from the empty set, which holds nothing. *)
(* Menge.Sorted.Law.conversion.list.membership *)
Theorem membership
  : forall {A : Type} (compare : A -> A -> Comparison) {lt : A -> A -> Prop}
      {C : Ordered compare lt} (a : A) (l : List A),
      test.member a (convert.from.list compare l) = true <-> (l contains_member a)%list.
Proof.
  intros A compare lt C a l.
  let proof g := insertion.iteration.membership &a (empty &compare) &l.
  let proof ce := Menge.Sorted.Law.emptiness &compare &a.
  divide et impera.
  - intro c.
    modus aequans &g, &c |- d.
    match &d with | c0 | cl end.
    + leibniz &ce in &c0.
      ex &c0 quodlibet.
    + ipso &cl.
  - intro cl.
    ipso (modus aequans &g, (disjoin _, &cl)).
Qed.

End list. (* Menge.Sorted.Law.conversion.list *)

End conversion. (* Menge.Sorted.Law.conversion *)

Module minimum. (* Menge.Sorted.Law.minimum *)

Module absence. (* Menge.Sorted.Law.minimum.absence *)

(* Menge.Sorted.Law.minimum.absence.specification *)
Theorem specification
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt} (s : Sorted compare),
      minimum s = None <-> (forall (a : A), test.member a s = false).
Proof.
  intros A compare lt C s.
  match &s with | introduction t p end.
  let proof parts := Biconditional.Law.forward.elimination (Tree.Avl.Law.validity.reflection &C &t) &p.
  match &parts with | m rest end.
  match &rest with | bt o end.
  let proof lookup := Tree.Avl.Law.minimum.absence.specification &t.
  divide et impera.
  - intro e.
    modus aequans &lookup, &e |- empty.
    lemma facto : forall (a : &A), Tree.Avl.test.member &compare a &t = false.
    {
      intro a.
      match (Tree.Avl.test.member &compare &a &t) with | | end |- found.
      - let proof c := modus aequans (Tree.Avl.Law.search.specification &C &a &t &o), &found.
        ex (&empty &a &c) quodlibet.
      - quod idem est.
    }
    ipso facto.
  - intro none.
    lemma empty : forall (a : &A), ~ Tree.Binary.Contains a (Tree.Avl.convert.into.tree &t).
    {
      intro a.
      simpl (~ _) in |- *.
      intro c.
      let proof found : Tree.Avl.test.member &compare &a &t = true
        := modus aequans (Tree.Avl.Law.search.specification &C &a &t &o), &c.
      let proof absent : Tree.Avl.test.member &compare &a &t = false := &none &a.
      leibniz &absent in &found.
      ex &found quodlibet.
    }
    ipso (modus aequans &lookup, &empty).
Qed.

End absence. (* Menge.Sorted.Law.minimum.absence *)

(* Menge.Sorted.Law.minimum.specification *)
Theorem specification
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt} (a : A) (s : Sorted compare),
      minimum s = Some a
      <-> test.member a s = true
          /\ (forall (b : A), test.member b s = true -> Closure.Reflexive lt a b).
Proof.
  intros A compare lt C a s.
  match &s with | introduction t p end.
  let proof parts := Biconditional.Law.forward.elimination (Tree.Avl.Law.validity.reflection &C &t) &p.
  match &parts with | m rest end.
  match &rest with | bt o end.
  lemma o' : Tree.Avl.Ordered &lt (Tree.Avl.map (fun (x : &A) . x) &t).
  {
    leibniz (Tree.Avl.Law.mapping.identity &t) in |- *.
    ipso &o.
  }
  let proof lookup := Tree.Avl.Law.minimum.specification &C (fun (x : &A) . x) &a &t &o'.
  divide et impera.
  - intro e.
    modus aequans &lookup, &e |- d.
    match &d with | c least end.
    let proof found := modus aequans (Tree.Avl.Law.search.specification &C &a &t &o), &c.
    lemma least'
      : forall (b : &A), Tree.Avl.test.member &compare b &t = true -> Closure.Reflexive &lt &a b.
    {
      intros b fb.
      let proof cb := modus aequans (Tree.Avl.Law.search.specification &C &b &t &o), &fb.
      ipso (&least &b &cb).
    }
    conj &found, &least'.
  - intro d.
    match &d with | found least end.
    let proof c := modus aequans (Tree.Avl.Law.search.specification &C &a &t &o), &found.
    lemma least'
      : forall (b : &A),
          Tree.Binary.Contains b (Tree.Avl.convert.into.tree &t) -> Closure.Reflexive &lt &a b.
    {
      intros b cb.
      let proof fb := modus aequans (Tree.Avl.Law.search.specification &C &b &t &o), &cb.
      ipso (&least &b &fb).
    }
    ipso (modus aequans &lookup, (conjoin &c, &least')).
Qed.

End minimum. (* Menge.Sorted.Law.minimum *)

Module maximum. (* Menge.Sorted.Law.maximum *)

Module absence. (* Menge.Sorted.Law.maximum.absence *)

(* Menge.Sorted.Law.maximum.absence.specification *)
Theorem specification
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt} (s : Sorted compare),
      maximum s = None <-> (forall (a : A), test.member a s = false).
Proof.
  intros A compare lt C s.
  match &s with | introduction t p end.
  let proof parts := Biconditional.Law.forward.elimination (Tree.Avl.Law.validity.reflection &C &t) &p.
  match &parts with | m rest end.
  match &rest with | bt o end.
  let proof lookup := Tree.Avl.Law.maximum.absence.specification &t.
  divide et impera.
  - intro e.
    modus aequans &lookup, &e |- empty.
    lemma facto : forall (a : &A), Tree.Avl.test.member &compare a &t = false.
    {
      intro a.
      match (Tree.Avl.test.member &compare &a &t) with | | end |- found.
      - let proof c := modus aequans (Tree.Avl.Law.search.specification &C &a &t &o), &found.
        ex (&empty &a &c) quodlibet.
      - quod idem est.
    }
    ipso facto.
  - intro none.
    lemma empty : forall (a : &A), ~ Tree.Binary.Contains a (Tree.Avl.convert.into.tree &t).
    {
      intro a.
      simpl (~ _) in |- *.
      intro c.
      let proof found : Tree.Avl.test.member &compare &a &t = true
        := modus aequans (Tree.Avl.Law.search.specification &C &a &t &o), &c.
      let proof absent : Tree.Avl.test.member &compare &a &t = false := &none &a.
      leibniz &absent in &found.
      ex &found quodlibet.
    }
    ipso (modus aequans &lookup, &empty).
Qed.

End absence. (* Menge.Sorted.Law.maximum.absence *)

(* Menge.Sorted.Law.maximum.specification *)
Theorem specification
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt} (a : A) (s : Sorted compare),
      maximum s = Some a
      <-> test.member a s = true
          /\ (forall (b : A), test.member b s = true -> Closure.Reflexive lt b a).
Proof.
  intros A compare lt C a s.
  match &s with | introduction t p end.
  let proof parts := Biconditional.Law.forward.elimination (Tree.Avl.Law.validity.reflection &C &t) &p.
  match &parts with | m rest end.
  match &rest with | bt o end.
  lemma o' : Tree.Avl.Ordered &lt (Tree.Avl.map (fun (x : &A) . x) &t).
  {
    leibniz (Tree.Avl.Law.mapping.identity &t) in |- *.
    ipso &o.
  }
  let proof lookup := Tree.Avl.Law.maximum.specification &C (fun (x : &A) . x) &a &t &o'.
  divide et impera.
  - intro e.
    modus aequans &lookup, &e |- d.
    match &d with | c greatest end.
    let proof found := modus aequans (Tree.Avl.Law.search.specification &C &a &t &o), &c.
    lemma greatest'
      : forall (b : &A), Tree.Avl.test.member &compare b &t = true -> Closure.Reflexive &lt b &a.
    {
      intros b fb.
      let proof cb := modus aequans (Tree.Avl.Law.search.specification &C &b &t &o), &fb.
      ipso (&greatest &b &cb).
    }
    conj &found, &greatest'.
  - intro d.
    match &d with | found greatest end.
    let proof c := modus aequans (Tree.Avl.Law.search.specification &C &a &t &o), &found.
    lemma greatest'
      : forall (b : &A),
          Tree.Binary.Contains b (Tree.Avl.convert.into.tree &t) -> Closure.Reflexive &lt b &a.
    {
      intros b cb.
      let proof fb := modus aequans (Tree.Avl.Law.search.specification &C &b &t &o), &cb.
      ipso (&greatest &b &fb).
    }
    ipso (modus aequans &lookup, (conjoin &c, &greatest')).
Qed.

End maximum. (* Menge.Sorted.Law.maximum *)

Module floor. (* Menge.Sorted.Law.floor *)

Module absence. (* Menge.Sorted.Law.floor.absence *)

(* Menge.Sorted.Law.floor.absence.specification *)
Theorem specification
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt} (a : A) (s : Sorted compare),
      floor a s = None <-> (forall (b : A), test.member b s = true -> lt a b).
Proof.
  intros A compare lt C a s.
  match &s with | introduction t p end.
  let proof parts := Biconditional.Law.forward.elimination (Tree.Avl.Law.validity.reflection &C &t) &p.
  match &parts with | m rest end.
  match &rest with | bt o end.
  lemma o' : Tree.Avl.Ordered &lt (Tree.Avl.map (fun (x : &A) . x) &t).
  {
    leibniz (Tree.Avl.Law.mapping.identity &t) in |- *.
    ipso &o.
  }
  let proof lookup := Tree.Avl.Law.floor.absence.specification &C (fun (x : &A) . x) &a &t &o'.
  divide et impera.
  - intros e b fb.
    modus aequans &lookup, &e |- above.
    let proof cb := modus aequans (Tree.Avl.Law.search.specification &C &b &t &o), &fb.
    ipso (&above &b &cb).
  - intro above.
    lemma above'
      : forall (b : &A), Tree.Binary.Contains b (Tree.Avl.convert.into.tree &t) -> &lt &a b.
    {
      intros b cb.
      let proof fb := modus aequans (Tree.Avl.Law.search.specification &C &b &t &o), &cb.
      ipso (&above &b &fb).
    }
    ipso (modus aequans &lookup, &above').
Qed.

End absence. (* Menge.Sorted.Law.floor.absence *)

(* Menge.Sorted.Law.floor.specification *)
Theorem specification
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt} (a : A) (b : A) (s : Sorted compare),
      floor a s = Some b
      <-> test.member b s = true
          /\ Closure.Reflexive lt b a
          /\ (forall (c : A), lt b c -> Closure.Reflexive lt c a -> test.member c s = false).
Proof.
  intros A compare lt C a b s.
  match &s with | introduction t p end.
  let proof parts := Biconditional.Law.forward.elimination (Tree.Avl.Law.validity.reflection &C &t) &p.
  match &parts with | m rest end.
  match &rest with | bt o end.
  lemma o' : Tree.Avl.Ordered &lt (Tree.Avl.map (fun (x : &A) . x) &t).
  {
    leibniz (Tree.Avl.Law.mapping.identity &t) in |- *.
    ipso &o.
  }
  let proof lookup := Tree.Avl.Law.floor.specification &C (fun (x : &A) . x) &a &b &t &o'.
  divide et impera.
  - intro e.
    modus aequans &lookup, &e |- d.
    match &d with | cb rest2 end.
    match &rest2 with | below between end.
    let proof found := modus aequans (Tree.Avl.Law.search.specification &C &b &t &o), &cb.
    lemma absent
      : forall (c : &A),
          &lt &b c -> Closure.Reflexive &lt c &a -> Tree.Avl.test.member &compare c &t = false.
    {
      intros c g r.
      match (Tree.Avl.test.member &compare &c &t) with | | end |- fc.
      - let proof cc := modus aequans (Tree.Avl.Law.search.specification &C &c &t &o), &fc.
        ex (&between &c &cc &g &r) quodlibet.
      - quod idem est.
    }
    ipso (conjoin &found, (conjoin &below, &absent)).
  - intro d.
    match &d with | found rest2 end.
    match &rest2 with | below absent end.
    let proof cb := modus aequans (Tree.Avl.Law.search.specification &C &b &t &o), &found.
    lemma between
      : forall (c : &A),
          Tree.Binary.Contains c (Tree.Avl.convert.into.tree &t)
          -> &lt &b c -> ~ Closure.Reflexive &lt c &a.
    {
      intros c cc g.
      simpl (~ _) in |- *.
      intro r.
      let proof fc : Tree.Avl.test.member &compare &c &t = true
        := modus aequans (Tree.Avl.Law.search.specification &C &c &t &o), &cc.
      let proof none : Tree.Avl.test.member &compare &c &t = false := &absent &c &g &r.
      leibniz &none in &fc.
      ex &fc quodlibet.
    }
    ipso (modus aequans &lookup, (conjoin &cb, (conjoin &below, &between))).
Qed.

End floor. (* Menge.Sorted.Law.floor *)

Module ceiling. (* Menge.Sorted.Law.ceiling *)

Module absence. (* Menge.Sorted.Law.ceiling.absence *)

(* Menge.Sorted.Law.ceiling.absence.specification *)
Theorem specification
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt} (a : A) (s : Sorted compare),
      ceiling a s = None <-> (forall (b : A), test.member b s = true -> lt b a).
Proof.
  intros A compare lt C a s.
  match &s with | introduction t p end.
  let proof parts := Biconditional.Law.forward.elimination (Tree.Avl.Law.validity.reflection &C &t) &p.
  match &parts with | m rest end.
  match &rest with | bt o end.
  lemma o' : Tree.Avl.Ordered &lt (Tree.Avl.map (fun (x : &A) . x) &t).
  {
    leibniz (Tree.Avl.Law.mapping.identity &t) in |- *.
    ipso &o.
  }
  let proof lookup := Tree.Avl.Law.ceiling.absence.specification &C (fun (x : &A) . x) &a &t &o'.
  divide et impera.
  - intros e b fb.
    modus aequans &lookup, &e |- below.
    let proof cb := modus aequans (Tree.Avl.Law.search.specification &C &b &t &o), &fb.
    ipso (&below &b &cb).
  - intro below.
    lemma below'
      : forall (b : &A), Tree.Binary.Contains b (Tree.Avl.convert.into.tree &t) -> &lt b &a.
    {
      intros b cb.
      let proof fb := modus aequans (Tree.Avl.Law.search.specification &C &b &t &o), &cb.
      ipso (&below &b &fb).
    }
    ipso (modus aequans &lookup, &below').
Qed.

End absence. (* Menge.Sorted.Law.ceiling.absence *)

(* Menge.Sorted.Law.ceiling.specification *)
Theorem specification
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt} (a : A) (b : A) (s : Sorted compare),
      ceiling a s = Some b
      <-> test.member b s = true
          /\ Closure.Reflexive lt a b
          /\ (forall (c : A), lt c b -> Closure.Reflexive lt a c -> test.member c s = false).
Proof.
  intros A compare lt C a b s.
  match &s with | introduction t p end.
  let proof parts := Biconditional.Law.forward.elimination (Tree.Avl.Law.validity.reflection &C &t) &p.
  match &parts with | m rest end.
  match &rest with | bt o end.
  lemma o' : Tree.Avl.Ordered &lt (Tree.Avl.map (fun (x : &A) . x) &t).
  {
    leibniz (Tree.Avl.Law.mapping.identity &t) in |- *.
    ipso &o.
  }
  let proof lookup := Tree.Avl.Law.ceiling.specification &C (fun (x : &A) . x) &a &b &t &o'.
  divide et impera.
  - intro e.
    modus aequans &lookup, &e |- d.
    match &d with | cb rest2 end.
    match &rest2 with | above between end.
    let proof found := modus aequans (Tree.Avl.Law.search.specification &C &b &t &o), &cb.
    lemma absent
      : forall (c : &A),
          &lt c &b -> Closure.Reflexive &lt &a c -> Tree.Avl.test.member &compare c &t = false.
    {
      intros c g r.
      match (Tree.Avl.test.member &compare &c &t) with | | end |- fc.
      - let proof cc := modus aequans (Tree.Avl.Law.search.specification &C &c &t &o), &fc.
        ex (&between &c &cc &g &r) quodlibet.
      - quod idem est.
    }
    ipso (conjoin &found, (conjoin &above, &absent)).
  - intro d.
    match &d with | found rest2 end.
    match &rest2 with | above absent end.
    let proof cb := modus aequans (Tree.Avl.Law.search.specification &C &b &t &o), &found.
    lemma between
      : forall (c : &A),
          Tree.Binary.Contains c (Tree.Avl.convert.into.tree &t)
          -> &lt c &b -> ~ Closure.Reflexive &lt &a c.
    {
      intros c cc g.
      simpl (~ _) in |- *.
      intro r.
      let proof fc : Tree.Avl.test.member &compare &c &t = true
        := modus aequans (Tree.Avl.Law.search.specification &C &c &t &o), &cc.
      let proof none : Tree.Avl.test.member &compare &c &t = false := &absent &c &g &r.
      leibniz &none in &fc.
      ex &fc quodlibet.
    }
    ipso (modus aequans &lookup, (conjoin &cb, (conjoin &above, &between))).
Qed.

End ceiling. (* Menge.Sorted.Law.ceiling *)

(* A law of [Nat0] stated for [Nat0.Fast], which the proofs below share. *)
(* Menge.Sorted.Law.incrementation_order_extensivity *)
Local Lemma incrementation_order_extensivity : forall (n : Nat0.Fast), (n < ++ n)%nat0_fast.
Proof.
  intros n.
  mutatis mutandis in |- *.
  ipso (Nat0.Law.incrementation.order.extensivity _).
Qed.

Module filtering. (* Menge.Sorted.Law.filtering *)

(* Menge.Sorted.Law.filtering.membership *)
Theorem membership
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt} (p : A -> Bool) (b : A) (s : Sorted compare),
      test.member b (filter p s) = true <-> test.member b s = true /\ p b = true.
Proof.
  intros A compare lt C p b s.
  let proof built := conversion.list.membership &compare &b (List.filter &p (convert.into.list &s)).
  let proof kept := List.Law.filtering.specification &p &b (convert.into.list &s).
  let proof held := conversion.membership &b &s.
  divide et impera.
  - intro c.
    modus aequans &built, &c |- m.
    modus aequans &kept, &m |- both.
    match &both with | ms pb end.
    ipso (conjoin (modus aequans &held, &ms), &pb).
  - intro h.
    match &h with | cs pb end.
    modus aequans &held, &cs |- ms.
    modus aequans &kept, (conjoin &ms, &pb) |- m.
    ipso (modus aequans &built, &m).
Qed.

(* Menge.Sorted.Law.filtering.congruence *)
Theorem congruence
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt} (p : A -> Bool) (s : Sorted compare) (s' : Sorted compare),
      Equivalent s s' -> Equivalent (filter p s) (filter p s').
Proof.
  intros A compare lt C p s s' h.
  simpl Equivalent in &h |- *.
  intro b.
  match (test.member &b (filter &p &s)) with | | end |- x.
  - let proof l := filtering.membership &p &b &s.
    leibniz (&h &b) in &l.
    let proof r := filtering.membership &p &b &s'.
    ipso (modus aequans &r, (modus aequans &l, &x)).
  - match (test.member &b (filter &p &s')) with | | end |- y.
    + let proof l := filtering.membership &p &b &s.
      leibniz (&h &b) in &l.
      let proof r := filtering.membership &p &b &s'.
      let proof t := modus aequans &l, (modus aequans &r, &y).
      ex (trans (symm &x), &t) quodlibet.
    + quod idem est.
Qed.

Module size. (* Menge.Sorted.Law.filtering.size *)

(* Each insert adds at most one element, so the set built from the filtered
 * list has no more elements than that list, and the filtered list no more
 * than the list of [s].
 *)
(* Menge.Sorted.Law.filtering.size.bound *)
Theorem bound
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt} (p : A -> Bool) (s : Sorted compare),
      (size (filter p s) <= size s)%nat0_fast.
Proof.
  intros A compare lt C p s.
  lemma monotonicity
    : forall (k : Nat0.Fast) (m : Nat0.Fast) (n : Nat0.Fast),
        (m <= n -> k + m <= k + n)%nat0_fast.
  {
    intros k m n h.
    mutatis mutandis in &h |- *.
    ipso (Nat0.Law.addition.order.monotonicity _ _ _ &h).
  }
  lemma lift : forall (m : Nat0.Fast) (n : Nat0.Fast), (m <= n -> ++ m <= ++ n)%nat0_fast.
  {
    intros m n h.
    mutatis mutandis in &h |- *.
    leibniz (Nat0.Law.incrementation.specification (Nat0.Fast.convert.into.nat0 &m)),
            (Nat0.Law.incrementation.specification (Nat0.Fast.convert.into.nat0 &n)) in |- *.
    ipso (Nat0.Law.addition.order.monotonicity 1%n0 _ _ &h).
  }
  lemma carry : forall (m : Nat0.Fast) (n : Nat0.Fast), (m + ++ n = ++ m + n)%nat0_fast.
  {
    intros m n.
    mutatis mutandis in |- *.
    let x := Nat0.Fast.convert.into.nat0 &m in |- *.
    let y := Nat0.Fast.convert.into.nat0 &n in |- *.
    euclid (&x + ++ &y)%n0
      = (&x + (1 + &y))%n0   per Nat0.Law.incrementation.specification &y
      = (&x + 1 + &y)%n0     per Nat0.Law.addition.associativity &x 1%n0 &y
      = (1 + &x + &y)%n0     per Nat0.Law.addition.commutativity &x 1%n0
      = (++ &x + &y)%n0      per Nat0.Law.incrementation.specification &x.
  }
  lemma built
    : forall (k : List &A) (s0 : Sorted &compare),
        (size (List.fold.left (fun (u : Sorted &compare) (c : &A) . insert c u) s0 k)
          <= List.length k + size s0)%nat0_fast.
  {
    intro k.
    match &k with | | b k' by IH end per List.induction.
    - intro s0.
      simpl in |- *.
      ipso (Closure.Reflexive.Law.reflexivity (size &s0)).
    - intro s0.
      lemma step
        : List.fold.left (fun (u : Sorted &compare) (c : &A) . insert c u) &s0 (&b :: &k')%list
          = List.fold.left (fun (u : Sorted &compare) (c : &A) . insert c u) (insert &b &s0) &k'.
      {
        quod idem est.
      }
      leibniz &step in |- *.
      lemma grow : (size (insert &b &s0) <= ++ (size &s0))%nat0_fast.
      {
        match (test.member &b &s0) with | | end |- c.
        - leibniz (insertion.size.invariance &b &s0 &c) in |- *.
          ipso (Closure.Reflexive.Law.inclusion _ _ (incrementation_order_extensivity (size &s0))).
        - leibniz (insertion.size.growth &b &s0 &c) in |- *.
          ipso (Closure.Reflexive.Law.reflexivity _).
      }
      let proof i := &IH (insert &b &s0).
      let proof shift := &monotonicity (List.length &k') _ _ &grow.
      let proof chain := Closure.Reflexive.Law.transitivity _ _ _ &i &shift.
      leibniz (&carry (List.length &k') (size &s0)) in &chain.
      ipso &chain.
  }
  lemma kept
    : forall (l : List &A), (List.length (List.filter &p l) <= List.length l)%nat0_fast.
  {
    intro l.
    match &l with | | a l' by IH end per List.induction.
    - simpl in |- *.
      ipso (Closure.Reflexive.Law.reflexivity _).
    - simpl in |- *.
      match (&p &a) with | | end |- c.
      + simpl in |- *.
        ipso (&lift _ _ &IH).
      + ipso
          (Closure.Reflexive.Law.transitivity _ _ _ &IH
            (Closure.Reflexive.Law.inclusion _ _ (incrementation_order_extensivity (List.length &l')))).
  }
  let proof l1 := &built (List.filter &p (convert.into.list &s)) (empty &compare).
  lemma z : size (empty &compare) = 0%nat0_fast.
  {
    quod idem est.
  }
  leibniz &z in &l1.
  match (Nat0.Fast.Law.addition.identity (List.length (List.filter &p (convert.into.list &s))))
    with | _ r end.
  leibniz &r in &l1.
  let proof l2 := &kept (convert.into.list &s).
  leibniz (conversion.size &s) in &l2.
  ipso (Closure.Reflexive.Law.transitivity _ _ _ &l1 &l2).
Qed.

End size. (* Menge.Sorted.Law.filtering.size *)

End filtering. (* Menge.Sorted.Law.filtering *)

Module union. (* Menge.Sorted.Law.union *)

(* Menge.Sorted.Law.union.membership *)
Theorem membership
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt} (b : A) (s : Sorted compare) (t : Sorted compare),
      test.member b (union s t) = true <-> test.member b s = true \/ test.member b t = true.
Proof.
  intros A compare lt C b s t.
  let proof g := insertion.iteration.membership &b &s (convert.into.list &t).
  let proof held := conversion.membership &b &t.
  divide et impera.
  - intro c.
    modus aequans &g, &c |- d.
    match &d with | cs | m end.
    + disj &cs, _.
    + ipso (disjoin _, (modus aequans &held, &m)).
  - intro d.
    match &d with | cs | ct end.
    + ipso (modus aequans &g, (disjoin &cs, _)).
    + ipso (modus aequans &g, (disjoin _, (modus aequans &held, &ct))).
Qed.

(* Menge.Sorted.Law.union.supremum *)
Theorem supremum
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt} (s : Sorted compare) (t : Sorted compare) (u : Sorted compare),
      Included (union s t) u <-> (Included s u /\ Included t u).
Proof.
  intros A compare lt C s t u.
  simpl Included in |- *.
  divide et impera.
  - intro h.
    divide et impera.
    + intros a c.
      ipso (&h &a (modus aequans (union.membership &a &s &t), (disjoin &c, _))).
    + intros a c.
      ipso (&h &a (modus aequans (union.membership &a &s &t), (disjoin _, &c))).
  - intro h.
    match &h with | su tu end.
    intros a c.
    modus aequans (union.membership &a &s &t), &c |- d.
    match &d with | cs | ct end.
    + ipso (&su &a &cs).
    + ipso (&tu &a &ct).
Qed.

(* Menge.Sorted.Law.union.congruence *)
Theorem congruence
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt} (s : Sorted compare) (s' : Sorted compare) (t : Sorted compare)
      (t' : Sorted compare),
      Equivalent s s' -> Equivalent t t' -> Equivalent (union s t) (union s' t').
Proof.
  intros A compare lt C s s' t t' h1 h2.
  simpl Equivalent in &h1, &h2 |- *.
  intro b.
  match (test.member &b (union &s &t)) with | | end |- x.
  - let proof l := union.membership &b &s &t.
    leibniz (&h1 &b), (&h2 &b) in &l.
    let proof r := union.membership &b &s' &t'.
    ipso (modus aequans &r, (modus aequans &l, &x)).
  - match (test.member &b (union &s' &t')) with | | end |- y.
    + let proof l := union.membership &b &s &t.
      leibniz (&h1 &b), (&h2 &b) in &l.
      let proof r := union.membership &b &s' &t'.
      let proof u := modus aequans &l, (modus aequans &r, &y).
      ex (trans (symm &x), &u) quodlibet.
    + quod idem est.
Qed.

Module size. (* Menge.Sorted.Law.union.size *)

(* No insert loses an element, so the union holds at least what [s] holds. *)
(* Menge.Sorted.Law.union.size.extensivity *)
Theorem extensivity
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt} (s : Sorted compare) (t : Sorted compare),
      (size s <= size (union s t))%nat0_fast.
Proof.
  intros A compare lt C s t.
  lemma general
    : forall (k : List &A) (s0 : Sorted &compare),
        (size s0 <= size (List.fold.left (fun (u : Sorted &compare) (c : &A) . insert c u) s0 k))%nat0_fast.
  {
    intro k.
    match &k with | | b k' by IH end per List.induction.
    - intro s0.
      simpl in |- *.
      ipso (Closure.Reflexive.Law.reflexivity (size &s0)).
    - intro s0.
      lemma step
        : List.fold.left (fun (u : Sorted &compare) (c : &A) . insert c u) &s0 (&b :: &k')%list
          = List.fold.left (fun (u : Sorted &compare) (c : &A) . insert c u) (insert &b &s0) &k'.
      {
        quod idem est.
      }
      leibniz &step in |- *.
      lemma grow : (size &s0 <= size (insert &b &s0))%nat0_fast.
      {
        match (test.member &b &s0) with | | end |- c.
        - leibniz (insertion.size.invariance &b &s0 &c) in |- *.
          ipso (Closure.Reflexive.Law.reflexivity _).
        - leibniz (insertion.size.growth &b &s0 &c) in |- *.
          ipso (Closure.Reflexive.Law.inclusion _ _ (incrementation_order_extensivity (size &s0))).
      }
      ipso (Closure.Reflexive.Law.transitivity _ _ _ &grow (&IH (insert &b &s0))).
  }
  ipso (&general (convert.into.list &t) &s).
Qed.

End size. (* Menge.Sorted.Law.union.size *)

End union. (* Menge.Sorted.Law.union *)

Module intersection. (* Menge.Sorted.Law.intersection *)

(* Menge.Sorted.Law.intersection.membership *)
Theorem membership
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt} (b : A) (s : Sorted compare) (t : Sorted compare),
      test.member b (intersection s t) = true <-> test.member b s = true /\ test.member b t = true.
Proof.
  intros A compare lt C b s t.
  ipso (filtering.membership (fun (a : &A) . test.member a &t) &b &s).
Qed.

(* Menge.Sorted.Law.intersection.infimum *)
Theorem infimum
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt} (s : Sorted compare) (t : Sorted compare) (u : Sorted compare),
      Included u (intersection s t) <-> (Included u s /\ Included u t).
Proof.
  intros A compare lt C s t u.
  simpl Included in |- *.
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
    ipso (modus aequans (intersection.membership &a &s &t), (conjoin (&us &a &c), (&ut &a &c))).
Qed.

(* Menge.Sorted.Law.intersection.congruence *)
Theorem congruence
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt} (s : Sorted compare) (s' : Sorted compare) (t : Sorted compare)
      (t' : Sorted compare),
      Equivalent s s' -> Equivalent t t' -> Equivalent (intersection s t) (intersection s' t').
Proof.
  intros A compare lt C s s' t t' h1 h2.
  simpl Equivalent in &h1, &h2 |- *.
  intro b.
  match (test.member &b (intersection &s &t)) with | | end |- x.
  - let proof l := intersection.membership &b &s &t.
    leibniz (&h1 &b), (&h2 &b) in &l.
    let proof r := intersection.membership &b &s' &t'.
    ipso (modus aequans &r, (modus aequans &l, &x)).
  - match (test.member &b (intersection &s' &t')) with | | end |- y.
    + let proof l := intersection.membership &b &s &t.
      leibniz (&h1 &b), (&h2 &b) in &l.
      let proof r := intersection.membership &b &s' &t'.
      let proof u := modus aequans &l, (modus aequans &r, &y).
      ex (trans (symm &x), &u) quodlibet.
    + quod idem est.
Qed.

Module left. (* Menge.Sorted.Law.intersection.left *)

Module distributivity. (* Menge.Sorted.Law.intersection.left.distributivity *)

Module over. (* Menge.Sorted.Law.intersection.left.distributivity.over *)

(* Each side holds an element exactly when [s] holds it and [t] or [u] does. *)
(* Menge.Sorted.Law.intersection.left.distributivity.over.union *)
Local Lemma union
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt} (s : Sorted compare) (t : Sorted compare) (u : Sorted compare),
      Included (intersection s (union t u)) (union (intersection s t) (intersection s u))
      /\ Included (union (intersection s t) (intersection s u)) (intersection s (union t u)).
Proof.
  intros A compare lt C s t u.
  simpl Included in |- *.
  divide et impera.
  - intros a h.
    modus aequans (intersection.membership &a &s (union &t &u)), &h |- both.
    match &both with | cs ctu end.
    modus aequans (union.membership &a &t &u), &ctu |- either.
    match &either with | ct | cu end.
    + ipso
        (modus aequans (union.membership &a (intersection &s &t) (intersection &s &u)),
          (disjoin (modus aequans (intersection.membership &a &s &t), (conjoin &cs, &ct)), _)).
    + ipso
        (modus aequans (union.membership &a (intersection &s &t) (intersection &s &u)),
          (disjoin _, (modus aequans (intersection.membership &a &s &u), (conjoin &cs, &cu)))).
  - intros a h.
    modus aequans (union.membership &a (intersection &s &t) (intersection &s &u)), &h |- either.
    match &either with | cst | csu end.
    + modus aequans (intersection.membership &a &s &t), &cst |- both.
      match &both with | cs ct end.
      ipso
        (modus aequans (intersection.membership &a &s (union &t &u)),
          (conjoin &cs, (modus aequans (union.membership &a &t &u), (disjoin &ct, _)))).
    + modus aequans (intersection.membership &a &s &u), &csu |- both.
      match &both with | cs cu end.
      ipso
        (modus aequans (intersection.membership &a &s (union &t &u)),
          (conjoin &cs, (modus aequans (union.membership &a &t &u), (disjoin _, &cu)))).
Qed.

End over. (* Menge.Sorted.Law.intersection.left.distributivity.over *)

End distributivity. (* Menge.Sorted.Law.intersection.left.distributivity *)

End left. (* Menge.Sorted.Law.intersection.left *)

Module size. (* Menge.Sorted.Law.intersection.size *)

(* Menge.Sorted.Law.intersection.size.bound *)
Theorem bound
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt} (s : Sorted compare) (t : Sorted compare),
      (size (intersection s t) <= size s)%nat0_fast.
Proof.
  intros A compare lt C s t.
  ipso (filtering.size.bound (fun (a : &A) . test.member a &t) &s).
Qed.

End size. (* Menge.Sorted.Law.intersection.size *)

End intersection. (* Menge.Sorted.Law.intersection *)

Module difference. (* Menge.Sorted.Law.difference *)

(* Menge.Sorted.Law.difference.membership *)
Theorem membership
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt} (b : A) (s : Sorted compare) (t : Sorted compare),
      test.member b (difference s t) = true <-> test.member b s = true /\ test.member b t = false.
Proof.
  intros A compare lt C b s t.
  let proof f := filtering.membership (fun (a : &A) . Bool.negate (test.member a &t)) &b &s.
  match (test.member &b &t) with | | end |- c.
  - divide et impera.
    + intro h.
      modus aequans &f, &h |- both.
      match &both with | cs n end.
      leibniz &c in &n.
      ex &n quodlibet.
    + intro h.
      match &h with | cs f' end.
      ex &f' quodlibet.
  - divide et impera.
    + intro h.
      modus aequans &f, &h |- both.
      match &both with | cs n end.
      ipso (conjoin &cs, (refl Bool.false)).
    + intro h.
      match &h with | cs e end.
      lemma n : Bool.negate (test.member &b &t) = true.
      {
        leibniz &c in |- *.
        quod idem est.
      }
      ipso (modus aequans &f, (conjoin &cs, &n)).
Qed.

(* Menge.Sorted.Law.difference.congruence *)
Theorem congruence
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt} (s : Sorted compare) (s' : Sorted compare) (t : Sorted compare)
      (t' : Sorted compare),
      Equivalent s s' -> Equivalent t t' -> Equivalent (difference s t) (difference s' t').
Proof.
  intros A compare lt C s s' t t' h1 h2.
  simpl Equivalent in &h1, &h2 |- *.
  intro b.
  match (test.member &b (difference &s &t)) with | | end |- x.
  - let proof l := difference.membership &b &s &t.
    leibniz (&h1 &b), (&h2 &b) in &l.
    let proof r := difference.membership &b &s' &t'.
    ipso (modus aequans &r, (modus aequans &l, &x)).
  - match (test.member &b (difference &s' &t')) with | | end |- y.
    + let proof l := difference.membership &b &s &t.
      leibniz (&h1 &b), (&h2 &b) in &l.
      let proof r := difference.membership &b &s' &t'.
      let proof u := modus aequans &l, (modus aequans &r, &y).
      ex (trans (symm &x), &u) quodlibet.
    + quod idem est.
Qed.

End difference. (* Menge.Sorted.Law.difference *)

Module inclusion. (* Menge.Sorted.Law.inclusion *)

(* The test runs over a [Bool] [b0] that stands for the elements already
 * asked: it answers [true] in the end exactly when [b0] was [true] and every
 * element of the rest of the list is in [t].
 *)
(* Menge.Sorted.Law.inclusion.reflection *)
Theorem reflection
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt} (s : Sorted compare) (t : Sorted compare),
      test.included s t = true <-> (forall (x : A), test.member x s = true -> test.member x t = true).
Proof.
  intros A compare lt C s t.
  let all := fun (b : Bool) (a : &A) . Bool.and b (test.member a &t).
  lemma general
    : forall (k : List &A) (b0 : Bool),
        List.fold.left &all b0 k = true
        <-> b0 = true /\ (forall (x : &A), (k contains_member x)%list -> test.member x &t = true).
  {
    intro k.
    match &k with | | a k' by IH end per List.induction.
    - intro b0.
      simpl in |- *.
      divide et impera.
      + intro e.
        lemma none : forall (x : &A), Falsum -> test.member x &t = true.
        {
          intros x f.
          ex &f quodlibet.
        }
        conj &e, &none.
      + intro h.
        match &h with | e _ end.
        ipso &e.
    - intro b0.
      lemma step
        : List.fold.left &all &b0 (&a :: &k')%list = List.fold.left &all (&all &b0 &a) &k'.
      {
        quod idem est.
      }
      leibniz &step in |- *.
      let proof i := &IH (&all &b0 &a).
      let proof both := Bool.Law.conjunction.truth.specification &b0 (test.member &a &t).
      divide et impera.
      + intro h.
        modus aequans &i, &h |- h'.
        match &h' with | head rest end.
        modus aequans &both, &head |- parts.
        match &parts with | e ta end.
        lemma every
          : forall (x : &A), ((&a :: &k') contains_member x)%list -> test.member x &t = true.
        {
          intros x m.
          match &m with | xa | mk end.
          - leibniz &xa in |- *.
            ipso &ta.
          - ipso (&rest &x &mk).
        }
        conj &e, &every.
      + intro h.
        match &h with | e every end.
        let proof ta := &every &a (disjoin (refl &a), _).
        modus aequans &both, (conjoin &e, &ta) |- head.
        lemma rest
          : forall (x : &A), (&k' contains_member x)%list -> test.member x &t = true.
        {
          intros x m.
          ipso (&every &x (disjoin _, &m)).
        }
        ipso (modus aequans &i, (conjoin &head, &rest)).
  }
  simpl test.included, fold in |- *.
  let &all in |- *.
  let proof g := &general (convert.into.list &s) Bool.true.
  divide et impera.
  - intro h.
    modus aequans &g, &h |- h'.
    match &h' with | _ every end.
    intros x c.
    ipso (&every &x (modus aequans (conversion.membership &x &s), &c)).
  - intro h.
    lemma every
      : forall (x : &A), (convert.into.list &s contains_member x)%list -> test.member x &t = true.
    {
      intros x m.
      ipso (&h &x (modus aequans (conversion.membership &x &s), &m)).
    }
    ipso (modus aequans &g, (conjoin (refl Bool.true), &every)).
Qed.

(* Menge.Sorted.Law.inclusion.reflexivity *)
Theorem reflexivity
  : forall {A : Type} {compare : A -> A -> Comparison} (s : Sorted compare), Included s s.
Proof.
  intros A compare s.
  simpl Included in |- *.
  intros a c.
  ipso &c.
Qed.

(* Menge.Sorted.Law.inclusion.transitivity *)
Theorem transitivity
  : forall {A : Type} {compare : A -> A -> Comparison} (s : Sorted compare) (t : Sorted compare)
      (u : Sorted compare),
      Included s t -> Included t u -> Included s u.
Proof.
  intros A compare s t u st tu.
  simpl Included in &st, &tu |- *.
  intros a c.
  ipso (&tu &a (&st &a &c)).
Qed.

(* Menge.Sorted.Law.inclusion.bottom *)
Theorem bottom
  : forall {A : Type} {compare : A -> A -> Comparison} (s : Sorted compare), Included (empty compare) s.
Proof.
  intros A compare s.
  simpl Included in |- *.
  intros a c.
  leibniz (emptiness &compare &a) in &c.
  ex &c quodlibet.
Qed.

End inclusion. (* Menge.Sorted.Law.inclusion *)

Module equality. (* Menge.Sorted.Law.equality *)

(* Menge.Sorted.Law.equality.reflection *)
Theorem reflection
  : forall {A : Type} {compare : A -> A -> Comparison} {C : Comparable A}
      (s1 : Sorted compare) (s2 : Sorted compare),
      equal_to Comparable.equal_to s1 s2 = true <-> s1 = s2.
Proof.
  intros A compare C s1 s2.
  simpl equal_to in |- *.
  let proof r := Tree.Avl.Law.equality.reflection (convert.into.avl &s1) (convert.into.avl &s2).
  divide et impera.
  - intro e.
    ipso (conversion.injectivity &s1 &s2 (modus aequans &r, &e)).
  - intro e.
    ipso (modus aequans &r, (congru convert.into.avl, &e)).
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Menge.Sorted.Law.equality.reflection) :: known ().

End equality. (* Menge.Sorted.Law.equality *)

Module equivalence. (* Menge.Sorted.Law.equivalence *)

(* Menge.Sorted.Law.equivalence.reflexivity *)
Theorem reflexivity
  : forall {A : Type} {compare : A -> A -> Comparison} (s : Sorted compare),
      Equivalent s s.
Proof.
  intros A compare s.
  simpl Equivalent in |- *.
  intro a.
  quod idem est.
Qed.

(* Menge.Sorted.Law.equivalence.symmetry *)
Theorem symmetry
  : forall {A : Type} {compare : A -> A -> Comparison} (s : Sorted compare) (t : Sorted compare),
      Equivalent s t -> Equivalent t s.
Proof.
  intros A compare s t h.
  simpl Equivalent in &h |- *.
  intro a.
  ipso (&h &a).
Qed.

(* Menge.Sorted.Law.equivalence.transitivity *)
Theorem transitivity
  : forall {A : Type} {compare : A -> A -> Comparison}
      (s : Sorted compare) (t : Sorted compare) (u : Sorted compare),
      Equivalent s t -> Equivalent t u -> Equivalent s u.
Proof.
  intros A compare s t u h1 h2.
  simpl Equivalent in &h1, &h2 |- *.
  intro a.
  ipso (Identity.transitivity (&h1 &a) (&h2 &a)).
Qed.

(* Each inclusion the test asks is read by [inclusion.reflection]; two sets
 * included in each other answer [test.member] alike, which a case on that
 * answer shows.
 *)
(* Menge.Sorted.Law.equivalence.reflection *)
Theorem reflection
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt} (s : Sorted compare) (t : Sorted compare),
      test.equivalent s t = true <-> Equivalent s t.
Proof.
  intros A compare lt C s t.
  simpl test.equivalent in |- *.
  let proof c := Bool.Law.conjunction.truth.specification (test.included &s &t) (test.included &t &s).
  let proof st := inclusion.reflection &s &t.
  let proof ts := inclusion.reflection &t &s.
  simpl Equivalent in |- *.
  divide et impera.
  - intro e.
    modus aequans &c, &e |- both.
    match &both with | ist its end.
    let proof fst := modus aequans &st, &ist.
    let proof fts := modus aequans &ts, &its.
    intro a.
    match (test.member &a &s) with | | end |- x.
    + ipso (&fst &a &x).
    + match (test.member &a &t) with | | end |- y.
      * let proof u := &fts &a &y.
        ex (trans (symm &x), &u) quodlibet.
      * quod idem est.
  - intro h.
    lemma ist : test.included &s &t = true.
    {
      lemma f : forall (x : &A), test.member x &s = true -> test.member x &t = true.
      {
        intros x m.
        leibniz (&h &x) in &m.
        ipso &m.
      }
      ipso (modus aequans &st, &f).
    }
    lemma its : test.included &t &s = true.
    {
      lemma f : forall (x : &A), test.member x &t = true -> test.member x &s = true.
      {
        intros x m.
        leibniz <- (&h &x) in &m.
        ipso &m.
      }
      ipso (modus aequans &ts, &f).
    }
    ipso (modus aequans &c, (conjoin &ist, &its)).
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Menge.Sorted.Law.equivalence.reflection) :: known ().

(* The lattice of the sets under [Included] calls two sets equivalent when
 * each is below the other; that is the same relation. The instance is an
 * argument, since the lattice of the sets is declared after this module.
 *)
(* Menge.Sorted.Law.equivalence.lattice *)
Theorem lattice
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt}
      {L : Lattice (@Included A compare) (@intersection A compare lt C) (@union A compare lt C)}
      (s : Sorted compare) (t : Sorted compare),
      Equivalent s t <-> Lattice.Equivalent s t.
Proof.
  intros A compare lt C L s t.
  simpl Lattice.Equivalent in |- *.
  simpl Lattice.Below in |- *.
  simpl Included in |- *.
  simpl Equivalent in |- *.
  divide et impera.
  - intro h.
    lemma st : forall (x : &A), test.member x &s = true -> test.member x &t = true.
    {
      intros x m.
      leibniz (&h &x) in &m.
      ipso &m.
    }
    lemma ts : forall (x : &A), test.member x &t = true -> test.member x &s = true.
    {
      intros x m.
      leibniz <- (&h &x) in &m.
      ipso &m.
    }
    conj &st, &ts.
  - intro e.
    match &e with | st ts end.
    intro a.
    match (test.member &a &s) with | | end |- x.
    + ipso (&st &a &x).
    + match (test.member &a &t) with | | end |- y.
      * let proof u := &ts &a &y.
        ex (trans (symm &x), &u) quodlibet.
      * quod idem est.
Qed.

End equivalence. (* Menge.Sorted.Law.equivalence *)

Module iteration. (* Menge.Sorted.Law.iteration *)

(* Menge.Sorted.Law.iteration.specification *)
Theorem specification
  : forall {A : Type} {compare : A -> A -> Comparison} (s : Sorted compare),
      List.convert.from.iterator (Iterable.seed s) = convert.into.list s.
Proof.
  intros A compare s.
  ipso (List.Law.conversion.iterator.identity (convert.into.list &s)).
Qed.

End iteration. (* Menge.Sorted.Law.iteration *)

End Law. (* Menge.Sorted.Law *)

(* A set tells its values apart when its elements do. *)
Instance Sorted_comparable
  : forall {A : Type} {compare : A -> A -> Comparison} {C : Comparable A},
      Comparable (Sorted compare) :=
  fun (A : Type) (compare : A -> A -> Comparison) (C : Comparable A) .
    ({| Comparable.equal_to := equal_to Comparable.equal_to
      ; Comparable.reflection := Menge.Sorted.Law.equality.reflection |}).

End Sorted. (* Menge.Sorted *)

Abbreviation Sorted := Sorted.T.

(* A set given by the proposition its members satisfy: it may be infinite, and nothing
 * decides whether a value is a member.
 *)
Module Predicate. (* Menge.Predicate *)

(* Menge.Predicate.T *)
(* [Type -> Type] *)
Definition T := fun (A : Type) . A -> Prop.

Abbreviation Predicate := T.

(* [a] is in [s]. *)
(* Menge.Predicate.Contains *)
(* [forall {A : Type}, A -> Predicate A -> Prop] *)
Definition Contains := fun {A : Type} (a : A) (s : Predicate A) . s a.

(* Every member of [s] is in [t]. *)
(* Menge.Predicate.Included *)
(* [forall {A : Type}, Predicate A -> Predicate A -> Prop] *)
Definition Included := fun {A : Type} (s : Predicate A) (t : Predicate A) .
  forall (a : A), Contains a s -> Contains a t.

(* The elements in [s] or in [t]. *)
(* Menge.Predicate.union *)
(* [forall {A : Type}, Predicate A -> Predicate A -> Predicate A] *)
Definition union
  : forall {A : Type}, Predicate A -> Predicate A -> Predicate A
  := fun {A : Type} (s : Predicate A) (t : Predicate A) (a : A) . Contains a s \/ Contains a t.

(* The elements in both [s] and [t]. *)
(* Menge.Predicate.intersection *)
(* [forall {A : Type}, Predicate A -> Predicate A -> Predicate A] *)
Definition intersection
  : forall {A : Type}, Predicate A -> Predicate A -> Predicate A
  := fun {A : Type} (s : Predicate A) (t : Predicate A) (a : A) . Contains a s /\ Contains a t.

Module Law. (* Menge.Predicate.Law *)

Module union. (* Menge.Predicate.Law.union *)

(* Menge.Predicate.Law.union.membership *)
Theorem membership
  : forall {A : Type} (b : A) (s : Predicate A) (t : Predicate A),
      Contains b (union s t) <-> Contains b s \/ Contains b t.
Proof.
  intros A b s t.
  simpl union in |- *.
  ipso (Biconditional.Law.reflexivity (Contains &b &s \/ Contains &b &t)).
Qed.

(* Menge.Predicate.Law.union.supremum *)
Theorem supremum
  : forall {A : Type} (s : Predicate A) (t : Predicate A) (u : Predicate A),
      Included (union s t) u <-> (Included s u /\ Included t u).
Proof.
  intros A s t u.
  simpl Included in |- *.
  divide et impera.
  - intro h.
    divide et impera.
    + intros a m.
      ipso (&h &a (modus aequans (union.membership &a &s &t), (disjoin &m, _))).
    + intros a m.
      ipso (&h &a (modus aequans (union.membership &a &s &t), (disjoin _, &m))).
  - intro h.
    match &h with | su tu end.
    intros a m.
    modus aequans (union.membership &a &s &t), &m |- d.
    match &d with | ms | mt end.
    + ipso (&su &a &ms).
    + ipso (&tu &a &mt).
Qed.

End union. (* Menge.Predicate.Law.union *)

Module intersection. (* Menge.Predicate.Law.intersection *)

(* Menge.Predicate.Law.intersection.membership *)
Theorem membership
  : forall {A : Type} (b : A) (s : Predicate A) (t : Predicate A),
      Contains b (intersection s t) <-> Contains b s /\ Contains b t.
Proof.
  intros A b s t.
  simpl intersection in |- *.
  ipso (Biconditional.Law.reflexivity (Contains &b &s /\ Contains &b &t)).
Qed.

(* Menge.Predicate.Law.intersection.infimum *)
Theorem infimum
  : forall {A : Type} (s : Predicate A) (t : Predicate A) (u : Predicate A),
      Included u (intersection s t) <-> (Included u s /\ Included u t).
Proof.
  intros A s t u.
  simpl Included in |- *.
  divide et impera.
  - intro h.
    divide et impera.
    + intros a m.
      modus aequans (intersection.membership &a &s &t), (&h &a &m) |- both.
      match &both with | ms _ end.
      ipso &ms.
    + intros a m.
      modus aequans (intersection.membership &a &s &t), (&h &a &m) |- both.
      match &both with | _ mt end.
      ipso &mt.
  - intro h.
    match &h with | us ut end.
    intros a m.
    ipso (modus aequans (intersection.membership &a &s &t), (conjoin (&us &a &m), (&ut &a &m))).
Qed.

End intersection. (* Menge.Predicate.Law.intersection *)

Module inclusion. (* Menge.Predicate.Law.inclusion *)

(* Menge.Predicate.Law.inclusion.reflexivity *)
Theorem reflexivity : forall {A : Type} (s : Predicate A), Included s s.
Proof.
  intros A s.
  simpl Included in |- *.
  intros a m.
  ipso &m.
Qed.

(* Menge.Predicate.Law.inclusion.transitivity *)
Theorem transitivity
  : forall {A : Type} (s : Predicate A) (t : Predicate A) (u : Predicate A),
      Included s t -> Included t u -> Included s u.
Proof.
  intros A s t u st tu.
  simpl Included in &st, &tu |- *.
  intros a m.
  ipso (&tu &a (&st &a &m)).
Qed.

End inclusion. (* Menge.Predicate.Law.inclusion *)

End Law. (* Menge.Predicate.Law *)

End Predicate. (* Menge.Predicate *)

Abbreviation Predicate := Predicate.T.

End Menge. (* Menge *)

Export (notations) Menge.Sorted.

Existing Instance Menge.Sorted.Sorted_comparable.

Existing Instance Menge.Sorted.Menge_Sorted_iterable.

Instance Menge_Sorted_sized
  : forall {A : Type} {compare : A -> A -> Comparison}, Sized (Menge.Sorted compare) :=
  fun (A : Type) (compare : A -> A -> Comparison) .
    ({| Sized.cardinality := @Menge.Sorted.size A compare |}).

Instance Menge_Sorted_container
  : forall {A : Type} {compare : A -> A -> Comparison}, Container (Menge.Sorted compare) A :=
  fun (A : Type) (compare : A -> A -> Comparison) .
    ({| Container.Contains := @Menge.Sorted.Contains A compare |}).

Instance Menge_Sorted_Equivalent_equivalence
  : forall {A : Type} {compare : A -> A -> Comparison},
      Equivalence (@Menge.Sorted.Equivalent A compare) :=
  fun {A : Type} {compare : A -> A -> Comparison} .
    ({| Equivalence.reflexivity :=
          {| Reflexive.reflexivity := Menge.Sorted.Law.equivalence.reflexivity |}
      ; Equivalence.symmetry :=
          {| Symmetric.symmetry := Menge.Sorted.Law.equivalence.symmetry |}
      ; Equivalence.transitivity :=
          {| Transitive.transitivity := Menge.Sorted.Law.equivalence.transitivity |} |}).

Instance Menge_Predicate_container
  : forall {A : Type}, Container (Menge.Predicate A) A :=
  fun (A : Type) . ({| Container.Contains := @Menge.Predicate.Contains A |}).

(* Under [Included], [intersection] is the greatest lower bound and [union] the least upper
 * bound.
 *)
#[export] Instance Menge_Sorted_intersection_union_lattice
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop} {C : Ordered compare lt},
      Lattice (@Menge.Sorted.Included A compare) (@Menge.Sorted.intersection A compare lt C)
        (@Menge.Sorted.union A compare lt C) :=
  fun (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop) (C : Ordered compare lt) .
    ({| Lattice.pre :=
          {| Order.Pre.reflexivity :=
              {| Reflexive.reflexivity := Menge.Sorted.Law.inclusion.reflexivity |}
          ; Order.Pre.transitivity :=
              {| Transitive.transitivity := Menge.Sorted.Law.inclusion.transitivity |} |}
      ; Lattice.infimum := Menge.Sorted.Law.intersection.infimum
      ; Lattice.supremum := Menge.Sorted.Law.union.supremum |}).

(* The empty set is included in every set. *)
#[export] Instance Menge_Sorted_intersection_union_bounded_below_lattice
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop} {C : Ordered compare lt},
      Lattice.Bounded.Below (@Menge.Sorted.Included A compare) (@Menge.Sorted.intersection A compare lt C)
        (@Menge.Sorted.union A compare lt C) (Menge.Sorted.empty compare) :=
  fun (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop) (C : Ordered compare lt) .
    ({| Lattice.Bounded.Below.lattice := Menge_Sorted_intersection_union_lattice
      ; Lattice.Bounded.Below.bottom := Menge.Sorted.Law.inclusion.bottom |}).

#[export] Instance Menge_Sorted_intersection_union_distributive_lattice
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop} {C : Ordered compare lt},
      Lattice.Distributive (@Menge.Sorted.Included A compare) (@Menge.Sorted.intersection A compare lt C)
        (@Menge.Sorted.union A compare lt C) :=
  fun (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop) (C : Ordered compare lt) .
    ({| Lattice.Distributive.lattice := Menge_Sorted_intersection_union_lattice
      ; Lattice.Distributive.distributivity :=
          Menge.Sorted.Law.intersection.left.distributivity.over.union |}).

(* Under [Included], [intersection] is the greatest lower bound and [union] the least upper
 * bound. Two sets with the same members are equivalent, not equal.
 *)
#[export] Instance Menge_Predicate_intersection_union_lattice
  : forall {A : Type},
      Lattice (@Menge.Predicate.Included A) (@Menge.Predicate.intersection A)
        (@Menge.Predicate.union A) :=
  fun (A : Type) .
    ({| Lattice.pre :=
          {| Order.Pre.reflexivity :=
              {| Reflexive.reflexivity := Menge.Predicate.Law.inclusion.reflexivity |}
          ; Order.Pre.transitivity :=
              {| Transitive.transitivity := Menge.Predicate.Law.inclusion.transitivity |} |}
      ; Lattice.infimum := Menge.Predicate.Law.intersection.infimum
      ; Lattice.supremum := Menge.Predicate.Law.union.supremum |}).

(* The infimum of a set of sets holds the elements in every member, and the supremum those
 * in some member.
 *)
#[export] Instance Menge_Predicate_intersection_union_complete_lattice
  : forall {A : Type},
      Lattice.Complete (@Menge.Predicate.Included A) (@Menge.Predicate.intersection A)
        (@Menge.Predicate.union A) :=
  fun (A : Type) .
    ({| Lattice.Complete.lattice := Menge_Predicate_intersection_union_lattice
      ; Lattice.Complete.infimum :=
          fun (S : Menge.Predicate A -> Prop) .
            Exists.introduction (P := fun (m : Menge.Predicate A) . Lattice.Infimum S m)
              (fun (a : A) . forall (s : Menge.Predicate A), S s -> Menge.Predicate.Contains a s)
              (fun (c : Menge.Predicate A) .
                Biconditional.introduction
                  (fun (h : forall (a : A), Menge.Predicate.Contains a c
                          -> forall (s : Menge.Predicate A), S s -> Menge.Predicate.Contains a s)
                      (s : Menge.Predicate A) (e : S s) (a : A) (m : Menge.Predicate.Contains a c) .
                    h a m s e)
                  (fun (h : forall (s : Menge.Predicate A), S s -> Menge.Predicate.Included c s)
                      (a : A) (m : Menge.Predicate.Contains a c) (s : Menge.Predicate A) (e : S s) .
                    h s e a m))
      ; Lattice.Complete.supremum :=
          fun (S : Menge.Predicate A -> Prop) .
            Exists.introduction (P := fun (m : Menge.Predicate A) . Lattice.Supremum S m)
              (fun (a : A) . forsome (s : Menge.Predicate A), S s /\ Menge.Predicate.Contains a s)
              (fun (c : Menge.Predicate A) .
                Biconditional.introduction
                  (fun (h : forall (a : A),
                          (forsome (s : Menge.Predicate A), S s /\ Menge.Predicate.Contains a s)
                          -> Menge.Predicate.Contains a c)
                      (s : Menge.Predicate A) (e : S s) (a : A) (m : Menge.Predicate.Contains a s) .
                    h a (Exists.introduction s (conjoin e, m)))
                  (fun (h : forall (s : Menge.Predicate A), S s -> Menge.Predicate.Included s c)
                      (a : A)
                      (m : forsome (s : Menge.Predicate A), S s /\ Menge.Predicate.Contains a s) .
                    match m with
                    | Exists.introduction s (Conjunction.introduction e n) => h s e a n
                    end)) |}).
