(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Cancellative.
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
From Principia Require Import Types.Typeclass.Add.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Container.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.
From Principia Require Import Types.Typeclass.Increment.
From Principia Require Import Types.Typeclass.Into.
From Principia Require Import Types.Typeclass.Iterable.
From Principia Require Import Types.Typeclass.Iterator.
From Principia Require Import Types.Typeclass.Monad.
From Principia Require Import Types.Typeclass.Or.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Sized.

#[local]
Unset Elimination Schemes.

Module List. (* List *)

#[local]
Open Scope principia_list_scope.
#[local]
Open Scope principia_nat0_fast_scope.

Module Plus. (* List.Plus *)

(* A non-empty list: one element, or one element in front of a non-empty
 * list. It differs from [List] in one constructor: where a list ends with
 * [Nil], this ends with an element, so every value has a first element and
 * the operations that read one are total.
 *
 * The name is that of the Kleene plus. Over an alphabet [A], [A*] (the
 * Kleene star) is every word of zero letters or more, and [A+] every word
 * of one letter or more, the empty word left out. [\List[A]] is the first,
 * so the type of the second is [List.Plus A], written [List+ A].
 *)
(* List.Plus.T *)
Inductive T (A : \Universe) : \Universe :=
  | Singleton : A -> T A
  | Cons : A -> T A -> T A.

#[global]
Arguments Singleton {A} a.
#[global]
Arguments Cons {A} a x.

#[export]
Abbreviation Plus := T.

(* [List.Plus A] with its argument in brackets. *)
#[global]
Notation "\List.Plus[ A ]" := (T A) (only parsing, A at level 200)
  : principia_type_scope.

(* [List] gives the same token its own meaning in [principia_list_scope]; a scope
 * or a delimiter says which is meant.
 *)
#[global]
Notation "a :: x" := (Cons a x)
  : principia_list_plus_scope.

(* [ [a] ] is the list of that one element, so a literal ends where [List]'s
 * ends with [ [] ]: [ a :: b :: [c] ] against [ a :: b :: c :: [] ]. The
 * brackets are a closed token and take no level, as [ [] ] does not.
 *)
#[global]
Notation "[ a ]" := (Singleton a)
  : principia_list_plus_scope.

(* Both scopes are open; this type's own, opened later, wins where a token is
 * in both, so the [List] readings below carry [%list].
 *)
#[local]
Open Scope principia_list_scope.
#[local]
Open Scope principia_list_plus_scope.

(* The eliminator that [match ... by] takes, written out. *)
(* List.Plus.induction *)
Definition induction
  : \forall (A : \Universe) (P : \List.Plus[A] -> \Prop),
      (\forall (a : A), P (Singleton a)) ->
      (\forall (a : A) (x : \List.Plus[A]), P x -> P (Cons a x)) ->
      (\forall (x : \List.Plus[A]), P x)
  := \fun (A : \Universe) (P : \List.Plus[A] -> \Prop)
      (base : \forall (a : A), P (Singleton a))
      (step : \forall (a : A) (x : \List.Plus[A]), P x -> P (Cons a x)) .
      fix go (x : \List.Plus[A]) : P x :=
        match x with
        | Singleton a => base a
        | Cons a x' => step a x' (go x')
        end.

(* List.Plus.head *)
(* [\forall {A : \Universe}, \List.Plus[A] -> A] *)
Definition head := \fun {A : \Universe} (x : \List.Plus[A]) .
  match x with
  | Singleton a => a
  | Cons a _ => a
  end.

(* List.Plus.last *)
(* [\forall {A : \Universe}, \List.Plus[A] -> A] *)
Fixpoint last {A : \Universe} (x : \List.Plus[A]) : A :=
  match x with
  | Singleton a => a
  | Cons _ x' => last x'
  end.

Module fold. (* List.Plus.fold *)

(* [fold.left f z] works from the left, the accumulator first: [Cons a
 * (Singleton b)] becomes [f (f z a) b].
 *)
(* List.Plus.fold.left *)
(* [\forall {A : \Universe} {B : \Universe}, (B -> A -> B) -> B -> \List.Plus[A] -> B] *)
Fixpoint left {A : \Universe} {B : \Universe} (f : B -> A -> B) (z : B) (x : \List.Plus[A]) : B :=
  match x with
  | Singleton a => f z a
  | Cons a x' => left f (f z a) x'
  end.

End fold. (* List.Plus.fold *)

(* The count is a [Nat.Fast] rather than a [Nat0.Fast]: no value of this type
 * holds nothing, so the zero would name a case that cannot arise. The
 * elements after the first add one each, in one pass of [fold.left].
 *)
(* List.Plus.length *)
(* [\forall {A : \Universe}, \List.Plus[A] -> \Nat.Fast] *)
Definition length := \fun {A : \Universe} (x : \List.Plus[A]) .
  match x with
  | Singleton _ => Nat.Fast.Unity
  | Cons _ x' => fold.left (\fun (n : \Nat.Fast) (_ : A) . \increment n) Nat.Fast.Unity x'
  end.

(* The count is a [Nat.Fast], which [Sized] takes converted to a positive
 * [Nat0.Fast]: the class has to admit an empty container, this type
 * never is one.
 *)
#[export]
Instance List_Plus_sized
  : \forall {A : \Universe}, Sized \List.Plus[A] :=
  \fun (A : \Universe) .
    ({| Sized.cardinality :=
          \fun (x : \List.Plus[A]) .
            (length x) \into \Nat0.Fast |}).

(* The forgetful map into [List]: every operation of [List] is reachable
 * through it, and a law proved there transports along it.
 *)
(* List.Plus.List_Plus_into_list *)
#[export]
Instance List_Plus_into_list
  : \forall {A : \Universe}, \List.Plus[A] \Into \List[A] :=
  \fun (A : \Universe) .
    ({| Into.into :=
        \fun (x : \List.Plus[A]) .
          List.reverse (fold.left (\fun (r : \List[A]) (a : A) . (a :: r)%list) []%list x) |}).

(* The elements after the first are put one by one in front of the first, so
 * one pass of [fold.left] reverses the list in linear time.
 *)
(* List.Plus.reverse *)
(* [\forall {A : \Universe}, \List.Plus[A] -> \List.Plus[A]] *)
Definition reverse := \fun {A : \Universe} (x : \List.Plus[A]) .
  match x with
  | Singleton a => Singleton a
  | Cons a x' => fold.left (\fun (r : \List.Plus[A]) (b : A) . b :: r) (Singleton a) x'
  end.

(* Joining two non-empty lists needs no empty case: the elements of [x],
 * reversed, are put one by one in front of [y], in two passes of [fold.left].
 *)
(* List.Plus.concat *)
(* [\forall {A : \Universe}, \List.Plus[A] -> \List.Plus[A] -> \List.Plus[A]] *)
Definition concat := \fun {A : \Universe} (x : \List.Plus[A]) (y : \List.Plus[A]) .
  fold.left (\fun (r : \List.Plus[A]) (a : A) . a :: r) y (reverse x).

#[global]
Notation "x ++ y" := (concat x y)
  : principia_list_plus_scope.

(* Membership, defined by recursion into [\Prop]: at [Singleton b] there is one
 * element to be equal to, and at [Cons b x'] either that one or a member
 * of the rest.
 *)
(* List.Plus.Contains *)
(* [\forall {A : \Universe}, A -> \List.Plus[A] -> \Prop] *)
Fixpoint Contains {A : \Universe} (a : A) (x : \List.Plus[A]) : \Prop :=
  match x with
  | Singleton b => a = b
  | Cons b x' => a = b \Disjunction Contains a x'
  end.

(* As for [List], the laws below read membership through [Container]. *)
#[export]
Instance List_Plus_container
  : \forall {A : \Universe}, Container \List.Plus[A] A :=
  \fun (A : \Universe) . ({| Container.Contains := @Contains A |}).

(* [map] applies [f] to every element and keeps the shape: one pass of
 * [fold.left] puts the images in front of the first, reversed, and a second
 * pass reverses them back.
 *)
(* List.Plus.map *)
(* [\forall {A : \Universe} {B : \Universe}, (A -> B) -> \List.Plus[A] -> \List.Plus[B]] *)
Definition map := \fun {A : \Universe} {B : \Universe} (f : A -> B) (x : \List.Plus[A]) .
  match x with
  | Singleton a => Singleton (f a)
  | Cons a x' =>
      reverse (fold.left (\fun (r : \List.Plus[B]) (b : A) . f b :: r) (Singleton (f a)) x')
  end.

(* Each element handed to [f], and the non-empty lists [f] gives joined in
 * order: the elements are taken from the last, each list [f] gives put in
 * front of those already joined, so the joining takes linear time.
 *)
(* List.Plus.bind *)
(* [\forall {A : \Universe} {B : \Universe},
 *    \List.Plus[A] -> (A -> \List.Plus[B]) -> \List.Plus[B]]
 *)
Definition bind := \fun {A : \Universe} {B : \Universe} (x : \List.Plus[A]) (f : A -> \List.Plus[B]) .
  match reverse x with
  | Singleton a => f a
  | Cons a x' => fold.left (\fun (r : \List.Plus[B]) (b : A) . f b ++ r) (f a) x'
  end.

(* Each function of [fs] applied to every element of [x], the non-empty lists it gives
 * joined in the order of [fs].
 *)
(* List.Plus.ap *)
(* [\forall {A : \Universe} {B : \Universe},
 *    \List.Plus[A -> B] -> \List.Plus[A] -> \List.Plus[B]]
 *)
Definition ap := \fun {A : \Universe} {B : \Universe} (fs : \List.Plus[A -> B]) (x : \List.Plus[A]) .
  bind fs (\fun (f : A -> B) . map f x).

Module maximum. (* List.Plus.maximum *)

(* The greatest element under [ordering], with no [Option] around it: every value
 * of this type carries one. [ordering a b] answers whether [a] may precede [b],
 * as it does for [List.insert.via] and [List.sort.insertion.via].
 *)
(* The elements are taken from the last, each kept when [ordering] does not let
 * it precede the greatest so far, in one pass of [fold.left] over the reversed
 * list.
 *)
(* List.Plus.maximum.via *)
(* [\forall {A : \Universe}, (A -> A -> \Bool) -> \List.Plus[A] -> A] *)
Definition via := \fun {A : \Universe} (ordering : A -> A -> \Bool) (x : \List.Plus[A]) .
  match reverse x with
  | Singleton a => a
  | Cons a x' =>
      fold.left
        (\fun (m : A) (b : A) .
          match ordering b m with
          | true  => m
          | false => b
          end)
        a x'
  end.

End maximum. (* List.Plus.maximum *)

(* The greatest element of [x] by the order of the elements. *)
(* List.Plus.maximum *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> \List.Plus[A] -> A]
 *)
Definition maximum
  :=
    \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Plus[A]) .
  maximum.via (\precedes_or_equal_to) x.

Module minimum. (* List.Plus.minimum *)

(* The elements are taken from the last, each kept when [ordering] lets it
 * precede the least so far, in one pass of [fold.left] over the reversed list.
 *)
(* List.Plus.minimum.via *)
(* [\forall {A : \Universe}, (A -> A -> \Bool) -> \List.Plus[A] -> A] *)
Definition via := \fun {A : \Universe} (ordering : A -> A -> \Bool) (x : \List.Plus[A]) .
  match reverse x with
  | Singleton a => a
  | Cons a x' =>
      fold.left
        (\fun (m : A) (b : A) .
          match ordering b m with
          | true  => b
          | false => m
          end)
        a x'
  end.

End minimum. (* List.Plus.minimum *)

(* The least element of [x] by the order of the elements. *)
(* List.Plus.minimum *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> \List.Plus[A] -> A]
 *)
Definition minimum
  :=
    \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Plus[A]) .
  minimum.via (\precedes_or_equal_to) x.

(* Whether [x] precedes [y] lexicographically, read on the lists of their elements. *)
(* List.Plus.precedes *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> \List.Plus[A] -> \List.Plus[A] -> \Bool]
 *)
Definition precedes
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Plus[A]) (y : \List.Plus[A]) .
  (x \into \List[A]) \precedes (y \into \List[A]).

(* [x] precedes [y] lexicographically, read on the lists of their elements. *)
(* List.Plus.Precedes *)
(* [\forall {A : \Universe}, (A -> A -> \Prop) -> \List.Plus[A] -> \List.Plus[A] -> \Prop] *)
Definition Precedes
  := \fun {A : \Universe} (R : A -> A -> \Prop) (x : \List.Plus[A]) (y : \List.Plus[A]) .
  List.Precedes R (x \into \List[A]) (y \into \List[A]).

(* [x] and [y] are as long as each other, and [tester] passes each element of
 * [x] with the element of [y] at its place. [tester] is bound outside the
 * [fix], so the recursion carries the two lists only.
 *)
(* List.Plus.equal_to *)
(* [\forall {A : \Universe}, (A -> A -> \Bool) -> \List.Plus[A] -> \List.Plus[A] -> \Bool] *)
Definition equal_to := \fun {A : \Universe} (tester : A -> A -> \Bool) .
  fix go (x : \List.Plus[A]) (y : \List.Plus[A]) : \Bool :=
    match x, y with
    | Singleton a, Singleton b => tester a b
    | Cons a x', Cons b y' =>
        match tester a b with
        | true  => go x' y'
        | false => false
        end
    | _,         _         => false
    end.

Module hash. (* List.Plus.hash *)

(* [x] read into a hasher as [List.hash.absorb] reads its elements: each,
 * from the first, after a [1] by [absorber], then a [0].
 *)
(* List.Plus.hash.absorb *)
(* [\forall {A : \Universe} {S : \Universe} {Code : \Universe},
 *    Hasher S Code -> (A -> S -> S) -> \List.Plus[A] -> S -> S]
 *)
Definition absorb := \fun {A : \Universe} {S : \Universe} {Code : \Universe} {H : Hasher S Code}
                    (absorber : A -> S -> S) .
  fix go (x : \List.Plus[A]) (s : S) : S :=
    match x with
    | Singleton a => Hasher.absorb false (absorber a (Hasher.absorb true s))
    | Cons a x' => go x' (absorber a (Hasher.absorb true s))
    end.

End hash. (* List.Plus.hash *)

Module test. (* List.Plus.test *)

(* Whether [a] is an element of [x], each element tested by [Comparable]; the
 * walk stops at the first element equal to [a], so the call on the rest is
 * the last step.
 *)
(* List.Plus.test.member *)
(* [\forall {A : \Universe} {C : Comparable A}, A -> \List.Plus[A] -> \Bool] *)
Fixpoint member {A : \Universe} {C : Comparable A} (a : A) (x : \List.Plus[A]) : \Bool :=
  match x with
  | Singleton b => (a == b)
  | Cons b x' =>
      match a == b with
      | true  => true
      | false => member a x'
      end
  end.

End test. (* List.Plus.test *)

(* A non-empty list walks as the list it forgets into. *)
#[export]
Instance List_Plus_iterable
  : \forall {A : \Universe}, Iterable \List.Plus[A] A :=
  \fun (A : \Universe) .
    ({| Iterable.State := \List[A]
      ; Iterable.seed := \fun (x : \List.Plus[A]) . (x \into \List[A])
      ; Iterable.iterator :=
          {| Iterator.next := \fun (l : \List[A]) . List.pop l ; Iterator.wf := List.wf |} |}).

Module Law1. (* List.Plus.Law *)

Module concatenation. (* List.Plus.Law.concatenation *)

Module accumulator. (* List.Plus.Law.concatenation.accumulator *)

(* Reversing [x] onto [m] and the result onto [k] reverses [m] onto [x ++ k]. *)
(* List.Plus.Law.concatenation.accumulator.generality *)
Theorem generality
  : \forall {A : \Universe} (k : \List.Plus[A]) (m : \List.Plus[A]) (x : \List.Plus[A]),
      fold.left (\fun (r : \List.Plus[A]) (a : A) . a :: r) k
        (fold.left (\fun (r : \List.Plus[A]) (a : A) . a :: r) m x)
      = fold.left (\fun (r : \List.Plus[A]) (a : A) . a :: r) (x ++ k) m.
Proof.
  intros A k m x.
  extro &m.
  match &x with | a | a x' by IH end by Plus.induction.
  - intro m.
    quod idem est.
  - intro m.
    euclid fold.left (\fun (r : \List.Plus[&A]) (b : &A) . b :: r) &k
             (fold.left (\fun (r : \List.Plus[&A]) (b : &A) . b :: r) &m (&a :: &x'))
      = fold.left (\fun (r : \List.Plus[&A]) (b : &A) . b :: r) &k
          (fold.left (\fun (r : \List.Plus[&A]) (b : &A) . b :: r) (&a :: &m) &x')
          per definitionem
      = fold.left (\fun (r : \List.Plus[&A]) (b : &A) . b :: r) (&x' ++ &k) (&a :: &m)
          per &IH (&a :: &m)
      = fold.left (\fun (r : \List.Plus[&A]) (b : &A) . b :: r)
          (fold.left (\fun (r : \List.Plus[&A]) (b : &A) . b :: r) (&x' ++ &k) (Singleton &a)) &m
          per definitionem
      = fold.left (\fun (r : \List.Plus[&A]) (b : &A) . b :: r)
          (fold.left (\fun (r : \List.Plus[&A]) (b : &A) . b :: r) &k
            (fold.left (\fun (r : \List.Plus[&A]) (b : &A) . b :: r) (Singleton &a) &x'))
          &m
          per &IH (Singleton &a)
      = fold.left (\fun (r : \List.Plus[&A]) (b : &A) . b :: r) ((&a :: &x') ++ &k) &m
          per definitionem.
Qed.

End accumulator. (* List.Plus.Law.concatenation.accumulator *)

Module case. (* List.Plus.Law.concatenation.case *)

(* List.Plus.Law.concatenation.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (a : A) (x : \List.Plus[A]) (y : \List.Plus[A]),
      (a :: x) ++ y = a :: (x ++ y).
Proof.
  intros A a x y.
  euclid (&a :: &x) ++ &y
    = fold.left (\fun (r : \List.Plus[&A]) (b : &A) . b :: r) &y
        (fold.left (\fun (r : \List.Plus[&A]) (b : &A) . b :: r) (Singleton &a) &x)
        per definitionem
    = fold.left (\fun (r : \List.Plus[&A]) (b : &A) . b :: r) (&x ++ &y) (Singleton &a)
        per concatenation.accumulator.generality &y (Singleton &a) &x
    = &a :: (&x ++ &y)
        per definitionem.
Qed.

End case. (* List.Plus.Law.concatenation.case *)

(* List.Plus.Law.concatenation.associativity *)
Theorem associativity
  : \forall {A : \Universe} (x : \List.Plus[A]) (y : \List.Plus[A])
      (z : \List.Plus[A]),
      (x ++ y) ++ z = x ++ (y ++ z).
Proof.
  intros A x y z.
  match &x with | a | a x' by IH end by Plus.induction.
  - euclid (Singleton &a ++ &y) ++ &z
      = (&a :: &y) ++ &z      per definitionem
      = &a :: (&y ++ &z)      per concatenation.case.recurrence &a &y &z
      = Singleton &a ++ (&y ++ &z) per definitionem.
  - euclid ((&a :: &x') ++ &y) ++ &z
      = (&a :: (&x' ++ &y)) ++ &z   per concatenation.case.recurrence &a &x' &y
      = &a :: ((&x' ++ &y) ++ &z)   per concatenation.case.recurrence &a (&x' ++ &y) &z
      = &a :: (&x' ++ (&y ++ &z))   per &IH
      = (&a :: &x') ++ (&y ++ &z)   per concatenation.case.recurrence &a &x' (&y ++ &z).
Qed.

Module left. (* List.Plus.Law.concatenation.left *)

(* List.Plus.Law.concatenation.left.cancellation *)
Theorem cancellation
  : \forall {A : \Universe} (x : \List.Plus[A]) (y : \List.Plus[A]) (z : \List.Plus[A]),
      x ++ y = x ++ z -> y = z.
Proof.
  intros A x.
  match x with | a | a x' by IH end by Plus.induction.
  - intros y z e.
    exue &e |- ea er.
    ipso &er.
  - intros y z e.
    leibniz
      -> (concatenation.case.recurrence &a &x' &y),
      -> (concatenation.case.recurrence &a &x' &z)
      in &e.
    exue &e |- ea er.
    ipso (&IH &y &z &er).
Qed.

End left. (* List.Plus.Law.concatenation.left *)

Module right. (* List.Plus.Law.concatenation.right *)

(* No list is itself with one element or more in front of it. *)
#[local]
Lemma proper_extension
  : \forall {A : \Universe} (x : \List.Plus[A]) (y : \List.Plus[A]), \neg (x = y ++ x).
Proof.
  intros A x.
  match x with | b | b x' by IH end by Plus.induction.
  - intros y e.
    match &y with | a | a y' end.
    + ex &e quodlibet.
    + leibniz (concatenation.case.recurrence &a &y' (Singleton &b)) in &e.
      ex &e quodlibet.
  - intros y e.
    match &y with | a | a y' end.
    + exue &e |- eb er.
      ipso (&IH (Singleton &b) &er).
    + leibniz (concatenation.case.recurrence &a &y' (&b :: &x')) in &e.
      exue &e |- eb er.
      lemma h
        : &x' = (&y' ++ Singleton &b) ++ &x'.
      {
        leibniz (concatenation.associativity &y' (Singleton &b) &x') in |- *.
        ipso &er.
      }
      ipso (&IH (&y' ++ Singleton &b) &h).
Qed.

(* List.Plus.Law.concatenation.right.cancellation *)
Theorem cancellation
  : \forall {A : \Universe} (x : \List.Plus[A]) (y : \List.Plus[A]) (z : \List.Plus[A]),
      y ++ x = z ++ x -> y = z.
Proof.
  intros A x y.
  match y with | a | a y' by IH end by Plus.induction.
  - intros z e.
    match &z with | c | c z' end.
    + exue &e |- ea er.
      leibniz &ea in |- *.
      quod idem est.
    + leibniz (concatenation.case.recurrence &c &z' &x) in &e.
      exue &e |- ea er.
      ex (concatenation.right.proper_extension &x &z' &er) quodlibet.
  - intros z e.
    match &z with | c | c z' end.
    + leibniz (concatenation.case.recurrence &a &y' &x) in &e.
      exue &e |- ea er.
      ex (concatenation.right.proper_extension &x &y' (symm &er)) quodlibet.
    + leibniz
        -> (concatenation.case.recurrence &a &y' &x),
        -> (concatenation.case.recurrence &c &z' &x)
        in &e.
      exue &e |- ea er.
      leibniz &ea in |- *.
      leibniz (&IH &z' &er) in |- *.
      quod idem est.
Qed.

End right. (* List.Plus.Law.concatenation.right *)

(* List.Plus.Law.concatenation.cancellativity *)
Theorem cancellativity
  : \forall {A : \Universe} (x : \List.Plus[A]) (y : \List.Plus[A]) (z : \List.Plus[A]),
      (x ++ y = x ++ z -> y = z) \Conjunction (x ++ y = z ++ y -> x = z).
Proof.
  intros A x y z.
  divide et impera.
  - ipso (concatenation.left.cancellation &x &y &z).
  - ipso (concatenation.right.cancellation &y &x &z).
Qed.

End concatenation. (* List.Plus.Law.concatenation *)

Module folding. (* List.Plus.Law.folding *)

Module left. (* List.Plus.Law.folding.left *)

Module composition. (* List.Plus.Law.folding.left.composition *)

Module over. (* List.Plus.Law.folding.left.composition.over *)

(* List.Plus.Law.folding.left.composition.over.concatenation *)
Theorem concatenation
  : \forall {A : \Universe} {B : \Universe} (f : B -> A -> B) (z : B) (x : \List.Plus[A])
        (y : \List.Plus[A]),
      fold.left f z (x ++ y) = fold.left f (fold.left f z x) y.
Proof.
  intros A B f z x y.
  extro &z.
  match &x with | a | a x' by IH end by Plus.induction.
  - intro z.
    quod idem est.
  - intro z.
    leibniz (concatenation.case.recurrence &a &x' &y) in |- *.
    ipso (&IH (&f &z &a)).
Qed.

End over. (* List.Plus.Law.folding.left.composition.over *)

End composition. (* List.Plus.Law.folding.left.composition *)

End left. (* List.Plus.Law.folding.left *)

End folding. (* List.Plus.Law.folding *)

Module length. (* List.Plus.Law.length *)

Module case. (* List.Plus.Law.length.case *)

(* The length of [a :: x] is one more than that of [x]. *)
(* List.Plus.Law.length.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (a : A) (x : \List.Plus[A]), length (a :: x) = \increment (length x).
Proof.
  intros A a x.
  lemma shift
    : \forall (k : \Nat.Fast) (y : \List.Plus[&A]),
        fold.left (\fun (n : \Nat.Fast) (_ : &A) . \increment n) (\increment k) y
        = \increment (fold.left (\fun (n : \Nat.Fast) (_ : &A) . \increment n) k y).
  {
    intros k y.
    extro &k.
    match &y with | b | b y' by IH end by Plus.induction.
    - intro k.
      quod idem est.
    - intro k.
      ipso (&IH (\increment k)).
  }
  match &x with | b | b x' end.
  - quod idem est.
  - ipso (&shift Nat.Fast.Unity &x').
Qed.

End case. (* List.Plus.Law.length.case *)

Module additivity. (* List.Plus.Law.length.additivity *)

Module over. (* List.Plus.Law.length.additivity.over *)

(* List.Plus.Law.length.additivity.over.concatenation *)
Theorem concatenation
  : \forall {A : \Universe} (x : \List.Plus[A]) (y : \List.Plus[A]),
      length (x ++ y) = (length x \add length y).
Proof.
  intros A x y.
  match &x with | a | a x' by IH end by Plus.induction.
  - let proof u
      : length (Singleton &a ++ &y) = \increment (length &y)
      := length.case.recurrence &a &y.
    leibniz &u in |- *.
    mutatis mutandis (\Nat.Fast -> \Nat) in |- *.
    quod idem est.
  - leibniz
      -> (concatenation.case.recurrence &a &x' &y),
      -> (length.case.recurrence &a (&x' ++ &y)),
      -> &IH,
      -> (length.case.recurrence &a &x')
      in |- *.
    mutatis mutandis (\Nat.Fast -> \Nat) in |- *.
    quod idem est.
Qed.

End over. (* List.Plus.Law.length.additivity.over *)

End additivity. (* List.Plus.Law.length.additivity *)

End length. (* List.Plus.Law.length *)

Module membership. (* List.Plus.Law.membership *)

Module distributivity. (* List.Plus.Law.membership.distributivity *)

Module over. (* List.Plus.Law.membership.distributivity.over *)

(* List.Plus.Law.membership.distributivity.over.concatenation *)
Theorem concatenation
  : \forall {A : \Universe} (a : A) (x : \List.Plus[A]) (y : \List.Plus[A]),
      a \in (x ++ y) \Biconditional a \in x \Disjunction a \in y.
Proof.
  intros A a x y.
  match x with | b | b x' by IH end by Plus.induction.
  - let proof u
      : Singleton &b ++ &y = &b :: &y
      := Identity.reflexivity _.
    leibniz &u in |- *.
    simpl.
    divide et impera.
    + ut supra.
    + intro h.
      ipso h.
  - leibniz (concatenation.case.recurrence &b &x' &y) in |- *.
    simpl.
    divide et impera.
    + intro h.
      match h with | e | h' end.
      * ipso ((e \disj _) \disj _).
      * modus aequans IH, h' |- d.
        match d with | m | m end.
        -- ipso ((_ \disj m) \disj _).
        -- ipso (_ \disj m).
    + intro h.
      match h with | c | m end.
      * match c with | e | m end.
        -- ipso (e \disj _).
        --
          modus aequans IH, (m \disj _) |- h'.
          ipso (_ \disj h').
      * modus aequans IH, (_ \disj m) |- h'.
        ipso (_ \disj h').
Qed.

End over. (* List.Plus.Law.membership.distributivity.over *)

End distributivity. (* List.Plus.Law.membership.distributivity *)

(* List.Plus.Law.membership.reflection *)
Theorem reflection
  : \forall {A : \Universe} {C : Comparable A} (a : A) (x : \List.Plus[A]),
      Assert (test.member a x) \Biconditional a \in x.
Proof.
  intros A C a x.
  lemma head : \forall (b : &A), Assert (&a == b) \Biconditional &a = b.
  {
    intro b.
    let proof facto
      :=
        Biconditional.Law.transitivity (Assert.Law.specification _)
          (Setoid.Decidable.reflection &a b).
    ipso facto.
  }
  unfold (_ \in _), List_Plus_container in |- *.
  match &x with | b | b x' by IH end by Plus.induction.
  - unfold test.member, Plus.Contains in |- *.
    ipso (&head &b).
  - unfold test.member, Plus.Contains in |- *.
    let proof facto
      := Biconditional.Law.transitivity (Assert.Law.disjunction _ _)
          (Disjunction.Law.congruence (&head &b) &IH).
    ipso facto.
Qed.

End membership. (* List.Plus.Law.membership *)

Module reversal. (* List.Plus.Law.reversal *)

Module accumulator. (* List.Plus.Law.reversal.accumulator *)

(* Reversing onto [y] puts the reversed list in front of [y]. *)
(* List.Plus.Law.reversal.accumulator.generality *)
Theorem generality
  : \forall {A : \Universe} (y : \List.Plus[A]) (x : \List.Plus[A]),
      fold.left (\fun (r : \List.Plus[A]) (a : A) . a :: r) y x = reverse x ++ y.
Proof.
  intros A y x.
  extro &y.
  match &x with | a | a x' by IH end by Plus.induction.
  - intro y.
    quod idem est.
  - intro y.
    euclid fold.left (\fun (r : \List.Plus[&A]) (b : &A) . b :: r) &y (&a :: &x')
      = fold.left (\fun (r : \List.Plus[&A]) (b : &A) . b :: r) (&a :: &y) &x' per definitionem
      = reverse &x' ++ (&a :: &y)                                             per &IH (&a :: &y)
      = reverse &x' ++ (Singleton &a ++ &y)                                   per definitionem
      = (reverse &x' ++ Singleton &a) ++ &y
          per concatenation.associativity (reverse &x') (Singleton &a) &y
      = fold.left (\fun (r : \List.Plus[&A]) (b : &A) . b :: r) (Singleton &a) &x' ++ &y
          per &IH (Singleton &a)
      = reverse (&a :: &x') ++ &y                                             per definitionem.
Qed.

End accumulator. (* List.Plus.Law.reversal.accumulator *)

Module case. (* List.Plus.Law.reversal.case *)

(* The reversal of [a :: x] puts [a] after the reversal of [x]. *)
(* List.Plus.Law.reversal.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (a : A) (x : \List.Plus[A]), reverse (a :: x) = reverse x ++ Singleton a.
Proof.
  intros A a x.
  ipso (reversal.accumulator.generality (Singleton &a) &x).
Qed.

End case. (* List.Plus.Law.reversal.case *)

Module antidistributivity. (* List.Plus.Law.reversal.antidistributivity *)

Module over. (* List.Plus.Law.reversal.antidistributivity.over *)

(* List.Plus.Law.reversal.antidistributivity.over.concatenation *)
Theorem concatenation
  : \forall {A : \Universe} (x : \List.Plus[A]) (y : \List.Plus[A]),
      reverse (x ++ y) = reverse y ++ reverse x.
Proof.
  intros A x y.
  match &x with | a | a x' by IH end by Plus.induction.
  - euclid reverse (Singleton &a ++ &y)
      = reverse (&a :: &y)               per definitionem
      = reverse &y ++ Singleton &a       per reversal.case.recurrence &a &y
      = reverse &y ++ reverse (Singleton &a) per definitionem.
  - euclid reverse ((&a :: &x') ++ &y)
      = reverse (&a :: (&x' ++ &y))                 per concatenation.case.recurrence &a &x' &y
      = reverse (&x' ++ &y) ++ Singleton &a         per reversal.case.recurrence &a (&x' ++ &y)
      = (reverse &y ++ reverse &x') ++ Singleton &a per &IH
      = reverse &y ++ (reverse &x' ++ Singleton &a)
          per concatenation.associativity (reverse &y) (reverse &x') (Singleton &a)
      = reverse &y ++ reverse (&a :: &x')           per reversal.case.recurrence &a &x'.
Qed.

End over. (* List.Plus.Law.reversal.antidistributivity.over *)

End antidistributivity. (* List.Plus.Law.reversal.antidistributivity *)

(* List.Plus.Law.reversal.involution *)
Theorem involution
  : \forall {A : \Universe} (x : \List.Plus[A]), reverse (reverse x) = x.
Proof.
  intros A x.
  match &x with | a | a x' by IH end by Plus.induction; try? [quod idem est].
  euclid reverse (reverse (&a :: &x'))
    = reverse (reverse &x' ++ Singleton &a)            per reversal.case.recurrence &a &x'
    = reverse (Singleton &a) ++ reverse (reverse &x')
        per reversal.antidistributivity.over.concatenation (reverse &x') (Singleton &a)
    = reverse (Singleton &a) ++ &x'                     per &IH
    = &a :: &x'                                         per definitionem.
Qed.

End reversal. (* List.Plus.Law.reversal *)

Module mapping1. (* List.Plus.Law.mapping *)

Module accumulator. (* List.Plus.Law.mapping.accumulator *)

(* Mapping onto [y] puts the images, reversed, in front of [y]. *)
(* List.Plus.Law.mapping.accumulator.generality *)
Theorem generality
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (y : \List.Plus[B]) (x : \List.Plus[A]),
      fold.left (\fun (r : \List.Plus[B]) (a : A) . f a :: r) y x = reverse (map f x) ++ y.
Proof.
  intros A B f y x.
  extro &y.
  match &x with | a | a x' by IH end by Plus.induction.
  - intro y.
    quod idem est.
  - intro y.
    euclid fold.left (\fun (r : \List.Plus[&B]) (b : &A) . &f b :: r) &y (&a :: &x')
      = fold.left (\fun (r : \List.Plus[&B]) (b : &A) . &f b :: r) (&f &a :: &y) &x'
          per definitionem
      = reverse (map &f &x') ++ (&f &a :: &y)              per &IH (&f &a :: &y)
      = reverse (map &f &x') ++ (Singleton (&f &a) ++ &y)  per definitionem
      = (reverse (map &f &x') ++ Singleton (&f &a)) ++ &y
          per concatenation.associativity (reverse (map &f &x')) (Singleton (&f &a)) &y
      = fold.left (\fun (r : \List.Plus[&B]) (b : &A) . &f b :: r) (Singleton (&f &a)) &x' ++ &y
          per &IH (Singleton (&f &a))
      = reverse
          (reverse
            (fold.left (\fun (r : \List.Plus[&B]) (b : &A) . &f b :: r) (Singleton (&f &a)) &x'))
          ++ &y
          per reversal.involution
                (fold.left (\fun (r : \List.Plus[&B]) (b : &A) . &f b :: r) (Singleton (&f &a)) &x')
      = reverse (map &f (&a :: &x')) ++ &y                  per definitionem.
Qed.

End accumulator. (* List.Plus.Law.mapping.accumulator *)

Module case. (* List.Plus.Law.mapping.case *)

(* The image of [a :: x] is the image of [a] before the image of [x]. *)
(* List.Plus.Law.mapping.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (a : A) (x : \List.Plus[A]),
      map f (a :: x) = f a :: map f x.
Proof.
  intros A B f a x.
  euclid map &f (&a :: &x)
    = reverse (fold.left (\fun (r : \List.Plus[&B]) (b : &A) . &f b :: r) (Singleton (&f &a)) &x)
        per definitionem
    = reverse (reverse (map &f &x) ++ Singleton (&f &a))
        per mapping1.accumulator.generality &f (Singleton (&f &a)) &x
    = reverse (Singleton (&f &a)) ++ reverse (reverse (map &f &x))
        per reversal.antidistributivity.over.concatenation (reverse (map &f &x)) (Singleton (&f &a))
    = reverse (Singleton (&f &a)) ++ map &f &x           per reversal.involution (map &f &x)
    = &f &a :: map &f &x                                  per definitionem.
Qed.

End case. (* List.Plus.Law.mapping.case *)

(* List.Plus.Law.mapping.identity *)
Theorem identity
  : \forall (A : \Universe) (x : \List.Plus[A]), map (\fun (a : A) . a) x = x.
Proof.
  intros A x.
  match &x with | a | a x' by IH end by Plus.induction; try? [quod idem est].
  leibniz
    -> (mapping1.case.recurrence (\fun (b : &A) . b) &a &x'),
    -> &IH
    in |- *.
  quod idem est.
Qed.

(* List.Plus.Law.mapping.composition *)
Theorem composition
  : \forall (A : \Universe) (B : \Universe) (C : \Universe) (f : A -> B) (g : B -> C)
      (x : \List.Plus[A]),
      map g (map f x) = map (\fun (a : A) . g (f a)) x.
Proof.
  intros A B C f g x.
  match &x with | a | a x' by IH end by Plus.induction; try? [quod idem est].
  euclid map &g (map &f (&a :: &x'))
    = map &g (&f &a :: map &f &x')                        per mapping1.case.recurrence &f &a &x'
    = &g (&f &a) :: map &g (map &f &x')
        per mapping1.case.recurrence &g (&f &a) (map &f &x')
    = &g (&f &a) :: map (\fun (b : &A) . &g (&f b)) &x'   per &IH
    = (\fun (b : &A) . &g (&f b)) &a :: map (\fun (b : &A) . &g (&f b)) &x'
        per definitionem
    = map (\fun (b : &A) . &g (&f b)) (&a :: &x')
        per mapping1.case.recurrence (\fun (b : &A) . &g (&f b)) &a &x'.
Qed.

(* List.Plus.Law.mapping.extensionality *)
Theorem extensionality
  : \forall (A : \Universe) (B : \Universe) (f : A -> B) (g : A -> B) (x : \List.Plus[A]),
      (\forall (a : A), f a = g a) -> map f x = map g x.
Proof.
  intros A B f g x h.
  match &x with | Singleton a | Cons a (x' by IH) end by Plus.induction.
  - ipso (congru Singleton, (&h &a)).
  - euclid map &f (&a :: &x')
      = &f &a :: map &f &x' per mapping1.case.recurrence &f &a &x'
      = &g &a :: map &g &x' per &h &a, &IH
      = map &g (&a :: &x')  per mapping1.case.recurrence &g &a &x'.
Qed.

Module distributivity. (* List.Plus.Law.mapping.distributivity *)

Module over. (* List.Plus.Law.mapping.distributivity.over *)

(* List.Plus.Law.mapping.distributivity.over.concatenation *)
Theorem concatenation
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (x : \List.Plus[A]) (y : \List.Plus[A]),
      map f (x ++ y) = map f x ++ map f y.
Proof.
  intros A B f x y.
  match &x with | Singleton a | Cons a (x' by IH) end by Plus.induction.
  - euclid map &f (Singleton &a ++ &y)
      = map &f (&a :: &y)                per definitionem
      = &f &a :: map &f &y               per mapping1.case.recurrence &f &a &y
      = map &f (Singleton &a) ++ map &f &y per definitionem.
  - euclid map &f ((&a :: &x') ++ &y)
      = map &f (&a :: (&x' ++ &y))         per concatenation.case.recurrence &a &x' &y
      = &f &a :: map &f (&x' ++ &y)        per mapping1.case.recurrence &f &a (&x' ++ &y)
      = &f &a :: (map &f &x' ++ map &f &y) per &IH
      = (&f &a :: map &f &x') ++ map &f &y
          per concatenation.case.recurrence (&f &a) (map &f &x') (map &f &y)
      = map &f (&a :: &x') ++ map &f &y    per mapping1.case.recurrence &f &a &x'.
Qed.

End over. (* List.Plus.Law.mapping.distributivity.over *)

End distributivity. (* List.Plus.Law.mapping.distributivity *)

End mapping1. (* List.Plus.Law.mapping *)

End Law1. (* List.Plus.Law *)
Import Law1.

#[export]
Instance List_Plus_functor
  : Functor Plus :=
  {| Functor.map            := \fun (A : \Universe) (B : \Universe) . map
   ; Functor.identity       := @mapping1.identity
   ; Functor.composition    := @mapping1.composition
   ; Functor.extensionality := @mapping1.extensionality |}.

Module Law2. (* List.Plus.Law *)

Module mapping2. (* List.Plus.Law.mapping *)

Module preservation. (* List.Plus.Law.mapping.preservation *)

(* List.Plus.Law.mapping.preservation.membership *)
Theorem membership
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (a : A) (x : \List.Plus[A]),
      a \in x -> f a \in f \map x.
Proof.
  intros A B f a x.
  apply \delta-reduction (_ \map _), List_Plus_functor to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  apply \beta-reduction to |- *.
  match x with | b | b x' by IH end by Plus.induction.
  - simpl.
    intro e.
    leibniz e in |- *.
    quod idem est.
  - leibniz (mapping1.case.recurrence &f &b &x') in |- *.
    simpl.
    intro h.
    match h with | e | h' end.
    + lemma facto : &f &a = &f &b.
      {
        leibniz e in |- *.
        quod idem est.
      }
      disj facto, _.
    + ipso (_ \disj (IH h')).
Qed.

End preservation. (* List.Plus.Law.mapping.preservation *)

End mapping2. (* List.Plus.Law.mapping *)

Module mapping := mapping1 <+ mapping2. (* List.Plus.Law.mapping *)

Module binding. (* List.Plus.Law.binding *)

Module case. (* List.Plus.Law.binding.case *)

(* The lists [f] gives for [a :: x] are that of [a] before those of [x]. *)
(* List.Plus.Law.binding.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} {B : \Universe} (a : A) (x : \List.Plus[A]) (f : A -> \List.Plus[B]),
      bind (a :: x) f = f a ++ bind x f.
Proof.
  intros A B a x f.
  apply \delta-reduction bind to |- *.
  apply \beta-reduction to |- *.
  leibniz (reversal.case.recurrence &a &x) in |- *.
  match (reverse &x) with | c | c r end.
  - quod idem est.
  - leibniz (concatenation.case.recurrence &c &r (Singleton &a)) in |- *.
    apply \iota-reduction to |- *.
    leibniz
      (folding.left.composition.over.concatenation
        (\fun (s : \List.Plus[&B]) (b : &A) . &f b ++ s) (&f &c) &r (Singleton &a))
      in |- *.
    quod idem est.
Qed.

End case. (* List.Plus.Law.binding.case *)

Module left. (* List.Plus.Law.binding.left *)

(* List.Plus.Law.binding.left.identity *)
Theorem identity
  : \forall {A : \Universe} {B : \Universe} (a : A) (f : A -> \List.Plus[B]), bind [a] f = f a.
Proof.
  intros A B a f.
  quod idem est.
Qed.

End left. (* List.Plus.Law.binding.left *)

Module right. (* List.Plus.Law.binding.right *)

(* List.Plus.Law.binding.right.identity *)
Theorem identity
  : \forall {A : \Universe} (x : \List.Plus[A]), bind x (\fun (a : A) . [a]) = x.
Proof.
  intros A x.
  match &x with | Singleton a | Cons a (x' by IH) end by Plus.induction; try? [quod idem est].
  leibniz
    -> (binding.case.recurrence &a &x' (\fun (b : &A) . [b])),
    -> &IH
    in |- *.
  quod idem est.
Qed.

End right. (* List.Plus.Law.binding.right *)

Module distributivity. (* List.Plus.Law.binding.distributivity *)

Module over. (* List.Plus.Law.binding.distributivity.over *)

(* List.Plus.Law.binding.distributivity.over.concatenation *)
Theorem concatenation
  : \forall {A : \Universe} {B : \Universe} (x : \List.Plus[A]) (y : \List.Plus[A])
      (f : A -> \List.Plus[B]),
      bind (x ++ y) f = bind x f ++ bind y f.
Proof.
  intros A B x y f.
  match &x with | Singleton a | Cons a (x' by IH) end by Plus.induction.
  - ipso (binding.case.recurrence &a &y &f).
  - euclid bind ((&a :: &x') ++ &y) &f
      = bind (&a :: (&x' ++ &y)) &f              per concatenation.case.recurrence &a &x' &y
      = &f &a ++ bind (&x' ++ &y) &f             per binding.case.recurrence &a (&x' ++ &y) &f
      = &f &a ++ (bind &x' &f ++ bind &y &f)     per &IH
      = (&f &a ++ bind &x' &f) ++ bind &y &f
          per concatenation.associativity (&f &a) (bind &x' &f) (bind &y &f)
      = bind (&a :: &x') &f ++ bind &y &f        per binding.case.recurrence &a &x' &f.
Qed.

End over. (* List.Plus.Law.binding.distributivity.over *)

End distributivity. (* List.Plus.Law.binding.distributivity *)

(* List.Plus.Law.binding.associativity *)
Theorem associativity
  : \forall {A : \Universe} {B : \Universe} {C : \Universe} (x : \List.Plus[A])
      (f : A -> \List.Plus[B]) (g : B -> \List.Plus[C]),
      bind (bind x f) g = bind x (\fun (a : A) . bind (f a) g).
Proof.
  intros A B C x f g.
  match &x with | Singleton a | Cons a (x' by IH) end by Plus.induction; try? [quod idem est].
  euclid bind (bind (&a :: &x') &f) &g
    = bind (&f &a ++ bind &x' &f) &g               per binding.case.recurrence &a &x' &f
    = bind (&f &a) &g ++ bind (bind &x' &f) &g
        per binding.distributivity.over.concatenation (&f &a) (bind &x' &f) &g
    = bind (&f &a) &g ++ bind &x' (\fun (b : &A) . bind (&f b) &g) per &IH
    = bind (&a :: &x') (\fun (b : &A) . bind (&f b) &g)
        per binding.case.recurrence &a &x' (\fun (b : &A) . bind (&f b) &g).
Qed.

(* List.Plus.Law.binding.application *)
Theorem application
  : \forall {A : \Universe} {B : \Universe} (fs : \List.Plus[A -> B]) (x : \List.Plus[A]),
      ap fs x = bind fs (\fun (f : A -> B) . bind x (\fun (a : A) . [f a])).
Proof.
  intros A B fs x.
  lemma mapped
    : \forall (f : &A -> &B) (x' : \List.Plus[&A]), map f x' = bind x' (\fun (a : &A) . [f a]).
  {
    intros f x'.
    match &x' with | Singleton a | Cons a (x'' by IH) end by Plus.induction;
      try? [quod idem est].
    leibniz
      -> (mapping.case.recurrence &f &a &x''),
      -> (binding.case.recurrence &a &x'' (\fun (b : &A) . [&f b])),
      -> &IH
      in |- *.
    quod idem est.
  }
  match &fs with | Singleton f | Cons f (fs' by IH) end by Plus.induction.
  - ipso (&mapped &f &x).
  - let proof IH'
      : bind &fs' (\fun (g : &A -> &B) . map g &x)
        = bind &fs' (\fun (g : &A -> &B) . bind &x (\fun (a : &A) . [g a]))
      := &IH.
    apply \delta-reduction ap to |- *.
    apply \beta-reduction to |- *.
    leibniz
      -> (binding.case.recurrence &f &fs' (\fun (g : &A -> &B) . map g &x)),
      -> (binding.case.recurrence &f &fs' (\fun (g : &A -> &B) . bind &x (\fun (a : &A) . [g a]))),
      -> &IH'
      in |- *.
    apply \beta-reduction to |- *.
    leibniz (&mapped &f &x) in |- *.
    quod idem est.
Qed.

End binding. (* List.Plus.Law.binding *)

Module application. (* List.Plus.Law.application *)

Module case. (* List.Plus.Law.application.case *)

(* The lists the functions of [f :: fs] give are those of [f] before those of [fs]. *)
(* List.Plus.Law.application.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (fs : \List.Plus[A -> B]) (x : \List.Plus[A]),
      ap (f :: fs) x = map f x ++ ap fs x.
Proof.
  intros A B f fs x.
  ipso (binding.case.recurrence &f &fs (\fun (g : &A -> &B) . map g &x)).
Qed.

End case. (* List.Plus.Law.application.case *)

(* List.Plus.Law.application.mapping *)
Theorem mapping
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (x : \List.Plus[A]), map f x = ap [f] x.
Proof.
  intros A B f x.
  quod idem est.
Qed.

Module distributivity. (* List.Plus.Law.application.distributivity *)

Module over. (* List.Plus.Law.application.distributivity.over *)

(* List.Plus.Law.application.distributivity.over.concatenation *)
Theorem concatenation
  : \forall {A : \Universe} {B : \Universe} (fs : \List.Plus[A -> B]) (gs : \List.Plus[A -> B])
      (x : \List.Plus[A]),
      ap (fs ++ gs) x = ap fs x ++ ap gs x.
Proof.
  intros A B fs gs x.
  match &fs with | Singleton f | Cons f (fs' by IH) end by Plus.induction.
  - ipso (application.case.recurrence &f &gs &x).
  - leibniz
      -> (concatenation.case.recurrence &f &fs' &gs),
      -> (application.case.recurrence &f (&fs' ++ &gs) &x),
      -> (application.case.recurrence &f &fs' &x)
      in |- *.
    leibniz
      -> &IH,
      -> (concatenation.associativity (map &f &x) (ap &fs' &x) (ap &gs &x))
      in |- *.
    quod idem est.
Qed.

End over. (* List.Plus.Law.application.distributivity.over *)

End distributivity. (* List.Plus.Law.application.distributivity *)

(* List.Plus.Law.application.identity *)
Theorem identity
  : \forall {A : \Universe} (x : \List.Plus[A]), ap [\fun (a : A) . a] x = x.
Proof.
  intros A x.
  leibniz (symm (application.mapping (\fun (a : &A) . a) &x)) in |- *.
  ipso (mapping.identity &A &x).
Qed.

(* List.Plus.Law.application.composition *)
Theorem composition
  : \forall {A : \Universe} {B : \Universe} {C : \Universe} (u : \List.Plus[B -> C])
      (v : \List.Plus[A -> B]) (w : \List.Plus[A]),
      ap (ap (ap [\fun (g : B -> C) (f : A -> B) (a : A) . g (f a)] u) v) w = ap u (ap v w).
Proof.
  intros A B C u v w.
  let proof composed
    := application.mapping (\fun (g : &B -> &C) (f : &A -> &B) (a : &A) . g (f a)) &u.
  leibniz (symm &composed) in |- *.
  rm &composed.
  lemma natural
    : \forall (g : &B -> &C) (v' : \List.Plus[&A -> &B]),
        ap (map (\fun (f : &A -> &B) (a : &A) . g (f a)) v') &w = map g (ap v' &w).
  {
    intros g v'.
    match &v' with | Singleton f | Cons f (v'' by IH) end by Plus.induction.
    - ipso (mapping.composition &A &B &C &f &g &w).
    - leibniz
        -> (mapping.case.recurrence (\fun (f' : &A -> &B) (a : &A) . &g (f' a)) &f &v''),
        -> (application.case.recurrence ((\fun (f' : &A -> &B) (a : &A) . &g (f' a)) &f) (map (\fun (f' : &A -> &B) (a : &A) . &g (f' a)) &v'') &w),
        -> (application.case.recurrence &f &v'' &w)
        in |- *.
      apply \beta-reduction to |- *.
      leibniz
        -> &IH,
        -> (mapping.distributivity.over.concatenation &g (map &f &w) (ap &v'' &w)),
        -> (mapping.composition &A &B &C &f &g &w)
        in |- *.
      quod idem est.
  }
  match &u with | Singleton g | Cons g (u' by IH) end by Plus.induction.
  - ipso (&natural &g &v).
  - leibniz
      -> (mapping.case.recurrence (\fun (g' : &B -> &C) (f : &A -> &B) (a : &A) . g' (f a)) &g &u'),
      -> (application.case.recurrence ((\fun (g' : &B -> &C) (f : &A -> &B) (a : &A) . g' (f a)) &g) (map (\fun (g' : &B -> &C) (f : &A -> &B) (a : &A) . g' (f a)) &u') &v),
      -> (application.case.recurrence &g &u' (ap &v &w))
      in |- *.
    apply \beta-reduction to |- *.
    let proof joined
      := application.distributivity.over.concatenation
          (map (\fun (f : &A -> &B) (a : &A) . &g (f a)) &v)
          (ap (map (\fun (g' : &B -> &C) (f : &A -> &B) (a : &A) . g' (f a)) &u') &v) &w.
    leibniz
      -> &joined,
      -> (&natural &g &v),
      -> &IH
      in |- *.
    quod idem est.
Qed.

(* List.Plus.Law.application.homomorphism *)
Theorem homomorphism
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (a : A), ap [f] [a] = [f a].
Proof.
  intros A B f a.
  quod idem est.
Qed.

(* List.Plus.Law.application.interchange *)
Theorem interchange
  : \forall {A : \Universe} {B : \Universe} (u : \List.Plus[A -> B]) (a : A),
      ap u [a] = ap [\fun (f : A -> B) . f a] u.
Proof.
  intros A B u a.
  leibniz (symm (application.mapping (\fun (f : &A -> &B) . f &a) &u)) in |- *.
  match &u with | Singleton f | Cons f (u' by IH) end by Plus.induction; try? [quod idem est].
  leibniz
    -> (application.case.recurrence &f &u' [&a]),
    -> (mapping.case.recurrence (\fun (g : &A -> &B) . g &a) &f &u'),
    -> &IH
    in |- *.
  quod idem est.
Qed.

End application. (* List.Plus.Law.application *)

Module maximum. (* List.Plus.Law.maximum *)

Module via. (* List.Plus.Law.maximum.via *)

Module case. (* List.Plus.Law.maximum.via.case *)

(* Taking the maximum of [a :: x] compares [a] with the maximum of [x]. *)
(* List.Plus.Law.maximum.via.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (a : A) (x : \List.Plus[A]),
      maximum.via ordering (a :: x)
      = match ordering a (maximum.via ordering x) with
        | true  => maximum.via ordering x
        | false => a
        end.
Proof.
  intros A ordering a x.
  apply \delta-reduction maximum.via to |- *.
  apply \beta-reduction to |- *.
  leibniz (reversal.case.recurrence &a &x) in |- *.
  match (reverse &x) with | c | c r end.
  - quod idem est.
  - leibniz (concatenation.case.recurrence &c &r (Singleton &a)) in |- *.
    apply \iota-reduction to |- *.
    leibniz
      (folding.left.composition.over.concatenation
        (\fun (m : &A) (b : &A) . match &ordering b m with | true => m | false => b end)
        &c &r (Singleton &a))
      in |- *.
    quod idem est.
Qed.

End case. (* List.Plus.Law.maximum.via.case *)

(* Neither law below needs a premise that the list is non-empty, nor reads a
 * [Some]: what [List] states around an [Option] is stated here about the
 * element itself.
 *)
(* List.Plus.Law.maximum.via.bound *)
Theorem bound
  : \forall {A : \Universe} {ordering : A -> A -> \Bool},
      (\forall (a : A) (b : A), ordering a b = true \Disjunction ordering b a = true) ->
      (\forall (a : A) (b : A) (c : A),
        ordering a b = true -> ordering b c = true -> ordering a c = true) ->
      \forall (x : \List.Plus[A]) (a : A),
        a \in x -> ordering a (maximum.via ordering x) = true.
Proof.
  intros A ordering total transitive x.
  match x with | b | b x' by IH end by Plus.induction.
  - intros a h.
    simpl h.
    leibniz h in |- *.
    ipso (List.Law.comparison.reflexivity total b).
  - intros a h.
    simpl h.
    leibniz (maximum.via.case.recurrence ordering b x') in |- *.
    match (ordering b (maximum.via ordering x')) with end |- s.
    + match h with | e | m end.
      * leibniz e in |- *.
        ipso s.
      * ipso (IH a m).
    + let proof ha := List.Law.comparison.contraposition total s.
      match h with | e | m end.
      * leibniz e in |- *.
        ipso (List.Law.comparison.reflexivity total b).
      * ipso (transitive a (maximum.via ordering x') b (IH a m) ha).
Qed.

(* List.Plus.Law.maximum.via.membership *)
Theorem membership
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (x : \List.Plus[A]),
      maximum.via ordering x \in x.
Proof.
  intros A ordering x.
  match x with | b | b x' by IH end by Plus.induction; try? [quod idem est].
  leibniz (maximum.via.case.recurrence ordering b x') in |- *.
  simpl.
  match (ordering b (maximum.via ordering x')) with end |- s.
  - ipso (_ \disj IH).
  - ipso ((refl b) \disj _).
Qed.

End via. (* List.Plus.Law.maximum.via *)

(* List.Plus.Law.maximum.bound *)
Theorem bound
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Plus[A]) (a : A),
      a \in x -> (a \precedes_or_equal_to (maximum x)) = true.
Proof.
  intros A E R O x a.
  ipso (maximum.via.bound Ordered.Law.order.totality Ordered.Law.order.transitivity x a).
Qed.

(* List.Plus.Law.maximum.membership *)
Theorem membership
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Plus[A]),
      maximum x \in x.
Proof.
  intros A E R O x.
  ipso (maximum.via.membership (\precedes_or_equal_to) x).
Qed.

End maximum. (* List.Plus.Law.maximum *)

Module minimum. (* List.Plus.Law.minimum *)

Module via. (* List.Plus.Law.minimum.via *)

Module case. (* List.Plus.Law.minimum.via.case *)

(* Taking the minimum of [a :: x] compares [a] with the minimum of [x]. *)
(* List.Plus.Law.minimum.via.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (a : A) (x : \List.Plus[A]),
      minimum.via ordering (a :: x)
      = match ordering a (minimum.via ordering x) with
        | true  => a
        | false => minimum.via ordering x
        end.
Proof.
  intros A ordering a x.
  apply \delta-reduction minimum.via to |- *.
  apply \beta-reduction to |- *.
  leibniz (reversal.case.recurrence &a &x) in |- *.
  match (reverse &x) with | c | c r end.
  - quod idem est.
  - leibniz (concatenation.case.recurrence &c &r (Singleton &a)) in |- *.
    apply \iota-reduction to |- *.
    leibniz
      (folding.left.composition.over.concatenation
        (\fun (m : &A) (b : &A) . match &ordering b m with | true => b | false => m end)
        &c &r (Singleton &a))
      in |- *.
    quod idem est.
Qed.

End case. (* List.Plus.Law.minimum.via.case *)

(* List.Plus.Law.minimum.via.bound *)
Theorem bound
  : \forall {A : \Universe} {ordering : A -> A -> \Bool},
      (\forall (a : A) (b : A), ordering a b = true \Disjunction ordering b a = true) ->
      (\forall (a : A) (b : A) (c : A),
        ordering a b = true -> ordering b c = true -> ordering a c = true) ->
      \forall (x : \List.Plus[A]) (a : A),
        a \in x -> ordering (minimum.via ordering x) a = true.
Proof.
  intros A ordering total transitive x.
  match x with | b | b x' by IH end by Plus.induction.
  - intros a h.
    simpl h.
    leibniz h in |- *.
    ipso (List.Law.comparison.reflexivity total b).
  - intros a h.
    simpl h.
    leibniz (minimum.via.case.recurrence ordering b x') in |- *.
    match (ordering b (minimum.via ordering x')) with end |- s.
    + match h with | e | m end.
      * leibniz e in |- *.
        ipso (List.Law.comparison.reflexivity total b).
      * ipso (transitive b (minimum.via ordering x') a s (IH a m)).
    + let proof ha := List.Law.comparison.contraposition total s.
      match h with | e | m end.
      * leibniz e in |- *.
        ipso ha.
      * ipso (IH a m).
Qed.

(* List.Plus.Law.minimum.via.membership *)
Theorem membership
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (x : \List.Plus[A]),
      minimum.via ordering x \in x.
Proof.
  intros A ordering x.
  match x with | b | b x' by IH end by Plus.induction; try? [quod idem est].
  leibniz (minimum.via.case.recurrence ordering b x') in |- *.
  simpl.
  match (ordering b (minimum.via ordering x')) with end |- s.
  - ipso ((refl b) \disj _).
  - ipso (_ \disj IH).
Qed.

End via. (* List.Plus.Law.minimum.via *)

(* List.Plus.Law.minimum.bound *)
Theorem bound
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Plus[A]) (a : A),
      a \in x -> ((minimum x) \precedes_or_equal_to a) = true.
Proof.
  intros A E R O x a.
  ipso (minimum.via.bound Ordered.Law.order.totality Ordered.Law.order.transitivity x a).
Qed.

(* List.Plus.Law.minimum.membership *)
Theorem membership
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Plus[A]),
      minimum x \in x.
Proof.
  intros A E R O x.
  ipso (minimum.via.membership (\precedes_or_equal_to) x).
Qed.

End minimum. (* List.Plus.Law.minimum *)

Module conversion. (* List.Plus.Law.conversion *)

Module into. (* List.Plus.Law.conversion.into *)

Module list. (* List.Plus.Law.conversion.into.list *)

Module case. (* List.Plus.Law.conversion.into.list.case *)

(* The list of [a :: x] is [a] before the list of [x]. *)
(* List.Plus.Law.conversion.into.list.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (a : A) (x : \List.Plus[A]),
      (a :: x) \into \List[A] = (a :: (x \into \List[A]))%list.
Proof.
  intros A a x.
  lemma onto
    : \forall (y : \List.Plus[&A]) (k : \List[&A]),
        fold.left (\fun (r : \List[&A]) (b : &A) . (b :: r)%list) k y = List.concat (fold.left (\fun (r : \List[&A]) (b : &A) . (b :: r)%list) []%list y) k.
  {
    intros y k.
    extro &k.
    match &y with | b | b y' by IH end by Plus.induction.
    - intro k.
      quod idem est.
    - intro k.
      euclid fold.left (\fun (r : \List[&A]) (b : &A) . (b :: r)%list) &k (&b :: &y')
        = fold.left (\fun (r : \List[&A]) (b : &A) . (b :: r)%list) (&b :: &k)%list &y'                               per definitionem
        = List.concat (fold.left (\fun (r : \List[&A]) (b : &A) . (b :: r)%list) []%list &y') (&b :: &k)%list          per &IH (&b :: &k)%list
        = List.concat (fold.left (\fun (r : \List[&A]) (b : &A) . (b :: r)%list) []%list &y') (List.concat (&b :: [])%list &k) per definitionem
        = List.concat (List.concat (fold.left (\fun (r : \List[&A]) (b : &A) . (b :: r)%list) []%list &y') (&b :: [])%list) &k
            per List.Law.concatenation.associativity (fold.left (\fun (r : \List[&A]) (b : &A) . (b :: r)%list) []%list &y') (&b :: [])%list &k
        = List.concat (fold.left (\fun (r : \List[&A]) (b : &A) . (b :: r)%list) (&b :: [])%list &y') &k                per &IH (&b :: [])%list
        = List.concat (fold.left (\fun (r : \List[&A]) (b : &A) . (b :: r)%list) []%list (&b :: &y')) &k                per definitionem.
  }
  euclid (&a :: &x) \into \List[&A]
    = List.reverse (fold.left (\fun (r : \List[&A]) (b : &A) . (b :: r)%list) (&a :: [])%list &x)                      per definitionem
    = List.reverse (List.concat (fold.left (\fun (r : \List[&A]) (b : &A) . (b :: r)%list) []%list &x) (&a :: [])%list) per &onto &x (&a :: [])%list
    = List.concat (List.reverse (&a :: [])%list) (List.reverse (fold.left (\fun (r : \List[&A]) (b : &A) . (b :: r)%list) []%list &x))
        per List.Law.reversal.antidistributivity.over.concatenation (fold.left (\fun (r : \List[&A]) (b : &A) . (b :: r)%list) []%list &x) (&a :: [])%list
    = (&a :: (&x \into \List[&A]))%list                                    per definitionem.
Qed.

End case. (* List.Plus.Law.conversion.into.list.case *)

End list. (* List.Plus.Law.conversion.into.list *)

End into. (* List.Plus.Law.conversion.into *)

(* The three laws below say that the conversion into [List] keeps the join, the
 * count and membership, so a statement about a [List.Plus] can be moved to
 * its list and a [List] law brought back.
 *)
Module distributivity. (* List.Plus.Law.conversion.distributivity *)

Module over. (* List.Plus.Law.conversion.distributivity.over *)

(* List.Plus.Law.conversion.distributivity.over.concatenation *)
Theorem concatenation
  : \forall {A : \Universe} (x : \List.Plus[A]) (y : \List.Plus[A]),
      (x ++ y) \into \List[A] = List.concat (x \into \List[A]) (y \into \List[A]).
Proof.
  intros A x y.
  match &x with | a | a x' by IH end by Plus.induction.
  - ipso (conversion.into.list.case.recurrence &a &y).
  - euclid ((&a :: &x') ++ &y)%list_plus \into \List[&A]
    = (&a :: (&x' ++ &y))%list_plus \into \List[&A]              per concatenation.case.recurrence &a &x' &y
    = (&a :: ((&x' ++ &y)%list_plus \into \List[&A]))%list per conversion.into.list.case.recurrence &a (&x' ++ &y)%list_plus
    = (&a :: List.concat (&x' \into \List[&A]) (&y \into \List[&A]))%list per &IH
    = List.concat (&a :: (&x' \into \List[&A]))%list (&y \into \List[&A])
        per List.Law.concatenation.case.recurrence &a (&x' \into \List[&A]) (&y \into \List[&A])
    = List.concat ((&a :: &x')%list_plus \into \List[&A]) (&y \into \List[&A])
        per conversion.into.list.case.recurrence &a &x'.
Qed.

End over. (* List.Plus.Law.conversion.distributivity.over *)

End distributivity. (* List.Plus.Law.conversion.distributivity *)

(* List.Plus.Law.conversion.length *)
Theorem length
  : \forall {A : \Universe} (x : \List.Plus[A]),
      \cardinality (x \into \List[A]) = \cardinality x.
Proof.
  intros A x.
  match &x with | a | a x' by IH end by Plus.induction; try? [quod idem est].
  euclid \cardinality ((&a :: &x') \into \List[&A])
    = \cardinality ((&a :: (&x' \into \List[&A]))%list) per conversion.into.list.case.recurrence &a &x'
    = \increment (\cardinality (&x' \into \List[&A]))
        per List.Law.length.case.recurrence &a (&x' \into \List[&A])
    = \increment (\cardinality &x')                      per &IH
    = (\increment (length &x')) \into \Nat0.Fast         per definitionem
    = (length (&a :: &x')) \into \Nat0.Fast              per length.case.recurrence &a &x'
    = \cardinality (&a :: &x')                           per definitionem.
Qed.

(* List.Plus.Law.conversion.membership *)
Theorem membership
  : \forall {A : \Universe} (a : A) (x : \List.Plus[A]),
      a \in x \Biconditional List.Contains a (x \into \List[A]).
Proof.
  intros A a x.
  match x with | b | b x' by IH end by Plus.induction.
  - simpl.
    divide et impera.
    + intro e.
      ipso (e \disj _).
    + intro h.
      match h with | e | f end; try? [quod est absurdum].
      ipso e.
  - leibniz (conversion.into.list.case.recurrence &b &x') in |- *.
    simpl.
    divide et impera.
    + intro h.
      match h with | e | m end.
      * ipso (e \disj _).
      * modus aequans IH, m |- m'.
        ipso (_ \disj m').
    + intro h.
      match h with | e | m end.
      * ipso (e \disj _).
      * modus aequans IH, m |- m'.
        ipso (_ \disj m').
Qed.

(* List.Plus.Law.conversion.injectivity *)
Theorem injectivity
  : \forall {A : \Universe} (x : \List.Plus[A]) (y : \List.Plus[A]),
      x \into \List[A] = y \into \List[A] -> x = y.
Proof.
  intros A x.
  lemma nonempty : \forall (z : \List.Plus[&A]), \neg ([]%list = z \into \List[&A]).
  {
    intro z.
    match &z with | Singleton c | Cons c z' end.
    - quod est absurdum.
    - leibniz (conversion.into.list.case.recurrence &c &z') in |- *.
      quod est absurdum.
  }
  match &x with | Singleton a | Cons a (x' by IH) end by Plus.induction.
  - intros y e.
    match &y with | Singleton b | Cons b y' end.
    + exue &e |- ea er.
      leibniz &ea in |- *.
      quod idem est.
    + leibniz (conversion.into.list.case.recurrence &b &y') in &e.
      exue &e |- ea er.
      ex (&nonempty &y' &er) quodlibet.
  - intros y e.
    leibniz (conversion.into.list.case.recurrence &a &x') in &e.
    match &y with | Singleton b | Cons b y' end.
    + exue &e |- ea er.
      ex (&nonempty &x' (symm &er)) quodlibet.
    + leibniz (conversion.into.list.case.recurrence &b &y') in &e.
      exue &e |- ea er.
      leibniz
        -> &ea,
        -> (&IH &y' &er)
        in |- *.
      quod idem est.
Qed.

(* The [Option] that [List]'s extrema carry is about emptiness and nothing
 * else: on a list that came from here it is always a [Some], and what it
 * wraps is the answer this type gives outright.
 *)
Module maximum. (* List.Plus.Law.conversion.maximum *)

(* List.Plus.Law.conversion.maximum.via *)
Theorem via
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (x : \List.Plus[A]),
      List.maximum.via ordering (x \into \List[A]) = Some (List.Plus.maximum.via ordering x).
Proof.
  intros A ordering x.
  match x with | a | a x' by IH end by Plus.induction; try? [quod idem est].
  leibniz
    -> (conversion.into.list.case.recurrence &a &x'),
    -> (maximum.via.case.recurrence &ordering &a &x')
    in |- *.
  leibniz (List.Law.maximum.via.case.recurrence &ordering &a (&x' \into \List[&A])) in |- *.
  leibniz IH in |- *.
  apply \iota-reduction to |- *.
  match (ordering a (List.Plus.maximum.via ordering x')) with end |- s; quod idem est.
Qed.

End maximum. (* List.Plus.Law.conversion.maximum *)

(* List.Plus.Law.conversion.maximum *)
Theorem maximum
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Plus[A]),
      List.maximum (x \into \List[A]) = Some (maximum x).
Proof.
  intros A E R O x.
  ipso (conversion.maximum.via (\precedes_or_equal_to) x).
Qed.

Module minimum. (* List.Plus.Law.conversion.minimum *)

(* List.Plus.Law.conversion.minimum.via *)
Theorem via
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (x : \List.Plus[A]),
      List.minimum.via ordering (x \into \List[A]) = Some (List.Plus.minimum.via ordering x).
Proof.
  intros A ordering x.
  match x with | a | a x' by IH end by Plus.induction; try? [quod idem est].
  leibniz
    -> (conversion.into.list.case.recurrence &a &x'),
    -> (minimum.via.case.recurrence &ordering &a &x')
    in |- *.
  leibniz (List.Law.minimum.via.case.recurrence &ordering &a (&x' \into \List[&A])) in |- *.
  leibniz IH in |- *.
  apply \iota-reduction to |- *.
  match (ordering a (List.Plus.minimum.via ordering x')) with end |- s; quod idem est.
Qed.

End minimum. (* List.Plus.Law.conversion.minimum *)

(* List.Plus.Law.conversion.minimum *)
Theorem minimum
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Plus[A]),
      List.minimum (x \into \List[A]) = Some (minimum x).
Proof.
  intros A E R O x.
  ipso (conversion.minimum.via (\precedes_or_equal_to) x).
Qed.

End conversion. (* List.Plus.Law.conversion *)

Module order. (* List.Plus.Law.order *)

Module strict. (* List.Plus.Law.order.strict *)

(* List.Plus.Law.order.strict.reflection *)
Theorem reflection
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Plus[A]) (y : \List.Plus[A]),
      precedes x y = true \Biconditional Precedes R x y.
Proof.
  intros A E R O x y.
  unfold precedes, Precedes in |- *.
  ipso (List.Law.order.strict.reflection (&x \into \List[&A]) (&y \into \List[&A])).
Qed.

(* List.Plus.Law.order.strict.irreflexivity *)
Theorem irreflexivity
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Plus[A]),
      \neg (Precedes R x x).
Proof.
  intros A E R O x.
  unfold Precedes in |- *.
  ipso (List.Law.order.strict.irreflexivity (&x \into \List[&A])).
Qed.

(* List.Plus.Law.order.strict.transitivity *)
Theorem transitivity
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Plus[A]) (y : \List.Plus[A]) (z : \List.Plus[A]),
      Precedes R x y -> Precedes R y z -> Precedes R x z.
Proof.
  intros A E R O x y z.
  unfold Precedes in |- *.
  let proof facto
    := List.Law.order.strict.transitivity
        (&x \into \List[&A]) (&y \into \List[&A]) (&z \into \List[&A]).
  ipso facto.
Qed.

(* List.Plus.Law.order.strict.trichotomy *)
Theorem trichotomy
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Plus[A]) (y : \List.Plus[A]),
      Precedes R x y \Disjunction x = y \Disjunction Precedes R y x.
Proof.
  intros A E R O x y.
  unfold Precedes in |- *.
  let proof t := List.Law.order.strict.trichotomy (&x \into \List[&A]) (&y \into \List[&A]).
  match &t : Disjunction with | introduction_left l | introduction_right rest end.
  - disj &l, _.
  - match &rest : Disjunction with | introduction_left e | introduction_right g end.
    + ipso (_ \disj ((conversion.injectivity &x &y &e) \disj _)).
    + ipso (_ \disj (_ \disj &g)).
Qed.

End strict. (* List.Plus.Law.order.strict *)

End order. (* List.Plus.Law.order *)

Module equality. (* List.Plus.Law.equality *)

(* List.Plus.Law.equality.reflection *)
Theorem reflection
  : \forall {A : \Universe} {C : Comparable A} (x : \List.Plus[A]) (y : \List.Plus[A]),
      equal_to (==) x y = true \Biconditional x = y.
Proof.
  intros A C x y.
  divide et impera.
  - extro &y.
    match &x with | Singleton a | Cons a (x' by IH) end by Plus.induction.
    + intros y e.
      match &y with | b | b y' end; try? [quod est absurdum].
      simpl &e.
      let proof ra
        : (&a == &b) = true \Biconditional &a = &b
        := Setoid.Decidable.reflection &a &b.
      leibniz (modus aequans &ra, &e) in |- *.
      quod idem est.
    + intros y e.
      match &y with | b | b y' end; try? [quod est absurdum].
      simpl &e.
      modus aequans (Bool.Law.and.truth.specification _ _), &e |- s.
      match &s with | ea er end.
      let proof ra
        : (&a == &b) = true \Biconditional &a = &b
        := Setoid.Decidable.reflection &a &b.
      leibniz
        -> (modus aequans &ra, &ea),
        -> (&IH &y' &er)
        in |- *.
      quod idem est.
  - intro e.
    leibniz (symm &e) in |- *.
    rm &e.
    match &x with | Singleton a | Cons a (x' by IH) end by Plus.induction.
    + let proof ra
        : (&a == &a) = true \Biconditional &a = &a
        := Setoid.Decidable.reflection &a &a.
      ipso (modus aequans &ra, (Identity.reflexivity &a)).
    + let proof ra
        : (&a == &a) = true \Biconditional &a = &a
        := Setoid.Decidable.reflection &a &a.
      let proof ta := modus aequans &ra, (Identity.reflexivity &a).
      let proof parts := &ta \conj &IH.
      modus aequans
        (Bool.Law.and.truth.specification
          (&a == &a) (equal_to (==) &x' &x')),
        &parts |- whole.
      ipso &whole.
Qed.

End equality. (* List.Plus.Law.equality *)

Module iteration. (* List.Plus.Law.iteration *)

(* List.Plus.Law.iteration.specification *)
Theorem specification
  : \forall {A : \Universe} (x : \List.Plus[A]),
      List.collect (Iterable.seed x) = x \into \List[A].
Proof.
  intros A x.
  ipso (List.Law.collection.identity (&x \into \List[&A])).
Qed.

End iteration. (* List.Plus.Law.iteration *)

End Law2. (* List.Plus.Law *)
Import Law2.

Module Law := Law1 <+ Law2. (* List.Plus.Law *)

(* A list tells its values apart when its elements do. *)
#[export]
Instance List_Plus_comparable
  : \forall {A : \Universe} {C : Comparable A}, Comparable \List.Plus[A] :=
  \fun (A : \Universe) (C : Comparable A) .
    ({| Setoid.Decidable.equal_to := equal_to (==)
      ; Setoid.Decidable.reflection := List.Plus.Law.equality.reflection |}).

#[export]
Instance List_Plus_hash
  : \forall {A : \Universe} {X : Hash A}, Hash \List.Plus[A] :=
  \fun (A : \Universe) (X : Hash A) .
    ({| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) .
      hash.absorb Hash.absorb |}).

(* A non-empty list is ordered lexicographically when its elements are ordered. *)
#[export]
Instance List_Plus_ordered
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      Ordered (Precedes R) :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Ordered.precedes      := precedes
      ; Ordered.reflection    := List.Plus.Law.order.strict.reflection
      ; Ordered.irreflexivity := List.Plus.Law.order.strict.irreflexivity
      ; Ordered.transitivity  := List.Plus.Law.order.strict.transitivity
      ; Ordered.trichotomy    := List.Plus.Law.order.strict.trichotomy |}).

#[export]
Instance List_Plus_applicative
  : Applicative Plus :=
  {| Applicative.functor      := List_Plus_functor
   ; Applicative.pure         := \fun (A : \Universe) (a : A) . [a]
   ; Applicative.ap           := \fun (A : \Universe) (B : \Universe) . ap
   ; Applicative.identity     := @List.Plus.Law.application.identity
   ; Applicative.composition  := @List.Plus.Law.application.composition
   ; Applicative.homomorphism := @List.Plus.Law.application.homomorphism
   ; Applicative.interchange  := @List.Plus.Law.application.interchange
   ; Applicative.mapping      := @List.Plus.Law.application.mapping |}.

#[export]
Instance List_Plus_monad
  : Monad Plus :=
  {| Monad.applicative   := List_Plus_applicative
   ; Monad.bind          := \fun (A : \Universe) (B : \Universe) . bind
   ; Monad.identity      :=
      \fun (A : \Universe) (B : \Universe) (a : A) (f : A -> \List.Plus[B]) (x : \List.Plus[A]) .
        (List.Plus.Law.binding.left.identity a f) \conj (List.Plus.Law.binding.right.identity x)
   ; Monad.associativity := @List.Plus.Law.binding.associativity
   ; Monad.application   := @List.Plus.Law.binding.application |}.

End Plus. (* List.Plus *)

#[export]
Abbreviation Plus := Plus.T.

(* [List+ A] is [List.Plus A], written as the Kleene plus of [List]. *)
#[global]
Notation "'List+'" := Plus (only parsing).

(* A goal shows [List.Plus A], which without this line it would print as [List.Plus.T A]. *)
#[global]
Notation "'List.Plus' A" := (Plus A) (only printing, at level 10, A at level 9).


End List. (* List *)

#[export]
Existing Instance List.Plus.List_Plus_into_list.

#[export]
Existing Instance List.Plus.List_Plus_comparable.

#[export]
Existing Instance List.Plus.List_Plus_hash.

#[export]
Existing Instance List.Plus.List_Plus_ordered.

#[export]
Existing Instance List.Plus.List_Plus_container.

#[export]
Existing Instance List.Plus.List_Plus_iterable.

#[export]
Existing Instance List.Plus.List_Plus_sized.

#[export]
Existing Instance List.Plus.List_Plus_functor.

#[export]
Existing Instance List.Plus.List_Plus_applicative.

#[export]
Existing Instance List.Plus.List_Plus_monad.

Export (notations) List.
Export (notations) List.Plus.

(* Only a semigroup, where [List] is a monoid: the identity would be an empty
 * non-empty list.
 *)
#[export]
Instance List_Plus_concat_semigroup
  : \forall {A : \Universe}, Semi.Group (@List.Plus.concat A) :=
  \fun (A : \Universe) .
    ({| Semi.Group.associativity :=
      {| Associative.associativity := @List.Plus.Law.concatenation.associativity A |} |}).

(* Concatenation cancels a list on either side. *)
#[export]
Instance List_Plus_concat_cancellative
  : \forall {A : \Universe}, Cancellative (@List.Plus.concat A) :=
  \fun (A : \Universe) .
    ({| Cancellative.cancellativity := @List.Plus.Law.concatenation.cancellativity A |}).
