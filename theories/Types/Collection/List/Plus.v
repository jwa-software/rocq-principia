(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Commutative.
From Principia Require Import Algebra.Monoid.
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
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.
From Principia Require Import Types.Typeclass.Increment.
From Principia Require Import Types.Typeclass.Into.
From Principia Require Import Types.Typeclass.Iterable.
From Principia Require Import Types.Typeclass.Iterator.
From Principia Require Import Types.Typeclass.Membership.
From Principia Require Import Types.Typeclass.Monad.
From Principia Require Import Types.Typeclass.Mul.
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
Notation "( :: )" := Cons
  : principia_list_plus_scope.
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

(* [fold.right f z] works from the right, the accumulator last: [Cons a
 * (Singleton b)] becomes [f a (f b z)]. The elements are first put in a list
 * from the last, which one pass of [List.fold.left] then folds.
 *)
(* List.Plus.fold.right *)
(* [\forall {A : \Universe} {B : \Universe}, (A -> B -> B) -> B -> \List.Plus[A] -> B] *)
Definition right := \fun {A : \Universe} {B : \Universe} (f : A -> B -> B) (z : B) (x : \List.Plus[A]) .
  List.fold.left (\swap f) z (left (\swap (::)%list) []%list x).

Module left. (* List.Plus.fold.left *)

(* [g] applied to each element, the results combined by [plus] from the left, starting at [z]. *)
(* List.Plus.fold.left.map *)
(* [\forall {A : \Universe} {B : \Universe}, (B -> B -> B) -> B -> (A -> B) -> \List.Plus[A] -> B] *)
Definition map
  := \fun {A : \Universe} {B : \Universe} (plus : B -> B -> B) (z : B) (g : A -> B) (x : \List.Plus[A]) .
  fold.left (\fun (acc : B) (a : A) . plus acc (g a)) z x.

End left. (* List.Plus.fold.left *)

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
          (List.reverse \compose fold.left (\swap (::)%list) []%list) x |}).

(* The elements after the first are put one by one in front of the first, so
 * one pass of [fold.left] reverses the list in linear time.
 *)
(* List.Plus.reverse *)
(* [\forall {A : \Universe}, \List.Plus[A] -> \List.Plus[A]] *)
Definition reverse := \fun {A : \Universe} (x : \List.Plus[A]) .
  match x with
  | Singleton a => Singleton a
  | Cons a x' => fold.left (\swap (::)) (Singleton a) x'
  end.

(* Joining two non-empty lists needs no empty case: the elements of [x],
 * reversed, are put one by one in front of [y], in two passes of [fold.left].
 *)
(* List.Plus.concat *)
(* [\forall {A : \Universe}, \List.Plus[A] -> \List.Plus[A] -> \List.Plus[A]] *)
Definition concat := \fun {A : \Universe} (x : \List.Plus[A]) (y : \List.Plus[A]) .
  fold.left (\swap (::)) y (reverse x).

#[global]
Notation "x ++ y" := (concat x y)
  : principia_list_plus_scope.
#[global]
Notation "( ++ )" := concat (only parsing)
  : principia_list_plus_scope.

Module Proposition. (* List.Plus.Proposition *)

(* [a] is in [Singleton b] when it is [b], and in [Cons b x] when it is [b] or in [x]. *)
(* List.Plus.Proposition.BelongsTo *)
(* [\forall {A : \Universe}, A -> \List.Plus[A] -> \Prop] *)
Fixpoint BelongsTo {A : \Universe} (a : A) (x : \List.Plus[A]) : \Prop :=
  match x with
  | Singleton b => a = b
  | Cons b x'   => a = b \Disjunction BelongsTo a x'
  end.

#[global]
Arguments BelongsTo : simpl never.

(* [x] precedes [y] lexicographically, read on the lists of their elements. *)
(* List.Plus.Proposition.Precedes *)
(* [\forall {A : \Universe}, (A -> A -> \Prop) -> \List.Plus[A] -> \List.Plus[A] -> \Prop] *)
Definition Precedes
  := \fun {A : \Universe} (R : A -> A -> \Prop) (x : \List.Plus[A]) (y : \List.Plus[A]) .
  List.Proposition.Precedes R (x \into \List[A]) (y \into \List[A]).

(* [x] has at most [n] elements. *)
(* List.Plus.Proposition.Bounded *)
(* [\forall {A : \Universe}, \Nat0 -> \List.Plus[A] -> \Prop] *)
Definition Bounded := \fun {A : \Universe} (n : \Nat0) (x : \List.Plus[A]) .
  List.Proposition.Bounded n (x \into \List[A]).

(* Some element of [x] has the property [P]. *)
(* List.Plus.Proposition.Any *)
(* [\forall {A : \Universe}, (A -> \Prop) -> \List.Plus[A] -> \Prop] *)
Definition Any := \fun {A : \Universe} (P : A -> \Prop) (x : \List.Plus[A]) .
  List.Proposition.Any P (x \into \List[A]).

(* Every element of [x] has the property [P]. *)
(* List.Plus.Proposition.All *)
(* [\forall {A : \Universe}, (A -> \Prop) -> \List.Plus[A] -> \Prop] *)
Definition All := \fun {A : \Universe} (P : A -> \Prop) (x : \List.Plus[A]) .
  List.Proposition.All P (x \into \List[A]).

(* Every element of [x] stands in [R] to each element after it. *)
(* List.Plus.Proposition.Sorted *)
(* [\forall {A : \Universe}, (A -> A -> \Prop) -> \List.Plus[A] -> \Prop] *)
Definition Sorted := \fun {A : \Universe} (R : A -> A -> \Prop) (x : \List.Plus[A]) .
  List.Proposition.Sorted R (x \into \List[A]).

End Proposition. (* List.Plus.Proposition *)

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
      reverse (fold.left (\swap ((::) \compose f)) (Singleton (f a)) x')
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

Module get. (* List.Plus.get *)

Module maximum. (* List.Plus.get.maximum *)

(* The greatest element under [ordering], with no [Option] around it: every value
 * of this type carries one. [ordering a b] answers whether [a] may precede [b],
 * as it does for [List.sorted.insert.under] and [List.sort.insertion.under].
 *)
(* The elements are taken from the last, each kept when [ordering] does not let
 * it precede the greatest so far, in one pass of [fold.left] over the reversed
 * list.
 *)
(* List.Plus.get.maximum.under *)
(* [\forall {A : \Universe}, (A -> A -> \Bool) -> \List.Plus[A] -> A] *)
Definition under := \fun {A : \Universe} (ordering : A -> A -> \Bool) (x : \List.Plus[A]) .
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

End maximum. (* List.Plus.get.maximum *)

(* The greatest element of [x] by the order of the elements. *)
(* List.Plus.get.maximum *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> \List.Plus[A] -> A]
 *)
Definition maximum
  :=
    \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Plus[A]) .
  get.maximum.under (\precedes_or_equal_to) x.

Module minimum. (* List.Plus.get.minimum *)

(* The elements are taken from the last, each kept when [ordering] lets it
 * precede the least so far, in one pass of [fold.left] over the reversed list.
 *)
(* List.Plus.get.minimum.under *)
(* [\forall {A : \Universe}, (A -> A -> \Bool) -> \List.Plus[A] -> A] *)
Definition under := \fun {A : \Universe} (ordering : A -> A -> \Bool) (x : \List.Plus[A]) .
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

End minimum. (* List.Plus.get.minimum *)

(* The least element of [x] by the order of the elements. *)
(* List.Plus.get.minimum *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> \List.Plus[A] -> A]
 *)
Definition minimum
  :=
    \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Plus[A]) .
  get.minimum.under (\precedes_or_equal_to) x.

End get. (* List.Plus.get *)

(* Whether [x] precedes [y] lexicographically, read on the lists of their elements. *)
(* List.Plus.precedes *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> \List.Plus[A] -> \List.Plus[A] -> \Bool]
 *)
Definition precedes
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Plus[A]) (y : \List.Plus[A]) .
  (x \into \List[A]) \precedes (y \into \List[A]).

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

(* Whether [a] is an element of [x], each element tested by [Comparable]; the
 * walk stops at the first element equal to [a], so the call on the rest is
 * the last step.
 *)
(* List.Plus.belongs_to *)
(* [\forall {A : \Universe} {C : Comparable A}, A -> \List.Plus[A] -> \Bool] *)
Fixpoint belongs_to {A : \Universe} {C : Comparable A} (a : A) (x : \List.Plus[A]) : \Bool :=
  match x with
  | Singleton b => (a == b)
  | Cons b x' =>
      match a == b with
      | true  => true
      | false => belongs_to a x'
      end
  end.

#[export]
Instance List_Plus_membership
  : \forall {A : \Universe} {C : Comparable A}, Membership \List.Plus[A] A :=
  \fun (A : \Universe) (C : Comparable A) .
    ({| Membership.belongs_to := @belongs_to A C |}).

(* A non-empty list walks as the list it forgets into. *)
#[export]
Instance List_Plus_iterable
  : \forall {A : \Universe}, Iterable \List.Plus[A] A :=
  \fun (A : \Universe) .
    ({| Iterable.State := \List[A]
      ; Iterable.seed := \fun (x : \List.Plus[A]) . (x \into \List[A])
      ; Iterable.iterator :=
          {| Iterator.curr := \fun (l : \List[A]) . List.head l
           ; Iterator.next := \fun (l : \List[A]) . List.pop l
           ; Iterator.wf   := List.wf |} |}).

(* [a] in front of the list [l]: the elements of [l] are put one by one in
 * front of [a], and one pass of [reverse] turns them back.
 *)
(* List.Plus.prepend_list *)
(* [\forall {A : \Universe}, A -> \List[A] -> \List.Plus[A]] *)
#[local]
Definition prepend_list := \fun {A : \Universe} (a : A) (l : \List[A]) .
  reverse (List.fold.left (\swap (::)) (Singleton a) l).

(* [a] put into the list [l] in front of its first element that [ordering] lets
 * [a] precede, as [List.sorted.insert.under] puts it.
 *)
(* List.Plus.insert_list *)
(* [\forall {A : \Universe}, (A -> A -> \Bool) -> A -> \List[A] -> \List.Plus[A]] *)
#[local]
Definition insert_list := \fun {A : \Universe} (ordering : A -> A -> \Bool) (a : A) (l : \List[A]) .
  match l with
  | []%list        => Singleton a
  | (b :: l')%list =>
      match ordering a b with
      | true  => a :: prepend_list b l'
      | false => prepend_list b (List.sorted.insert.under ordering a l')
      end
  end.

(* [x] without its first element, a list that may be empty. *)
(* List.Plus.tail *)
(* [\forall {A : \Universe}, \List.Plus[A] -> \List[A]] *)
Definition tail := \fun {A : \Universe} (x : \List.Plus[A]) .
  match x with
  | Singleton _ => []%list
  | Cons _ x'   => x' \into \List[A]
  end.

(* [x] without its last element, a list that may be empty. *)
(* List.Plus.initial *)
(* [\forall {A : \Universe}, \List.Plus[A] -> \List[A]] *)
Definition initial := \fun {A : \Universe} (x : \List.Plus[A]) .
  List.reverse (tail (reverse x)).

(* List.Plus.prepend *)
(* [\forall {A : \Universe}, A -> \List.Plus[A] -> \List.Plus[A]] *)
Definition prepend := \fun {A : \Universe} (a : A) (x : \List.Plus[A]) . a :: x.

(* List.Plus.append *)
(* [\forall {A : \Universe}, A -> \List.Plus[A] -> \List.Plus[A]] *)
Definition append := \fun {A : \Universe} (a : A) (x : \List.Plus[A]) . x ++ Singleton a.

(* [n] copies of [a]: a [Nat.Fast] is one at least, so the list is not empty. *)
(* List.Plus.repeat *)
(* [\forall {A : \Universe}, \Nat.Fast -> A -> \List.Plus[A]] *)
Definition repeat := \fun {A : \Universe} (n : \Nat.Fast) (a : A) .
  prepend_list a (List.pop (List.repeat (n \into \Nat0.Fast) a)).

Module zip. (* List.Plus.zip *)

(* [f] applied to the elements of [x1] and [x2] place by place, up to the shorter list. *)
(* List.Plus.zip.f *)
(* [\forall {A : \Universe} {B : \Universe} {C : \Universe},
 *    (A -> B -> C) -> \List.Plus[A] -> \List.Plus[B] -> \List.Plus[C]]
 *)
Definition f
  := \fun {A : \Universe} {B : \Universe} {C : \Universe} (f : A -> B -> C) (x1 : \List.Plus[A])
      (x2 : \List.Plus[B]) .
  prepend_list (f (head x1) (head x2)) (List.zip.f f (tail x1) (tail x2)).

End zip. (* List.Plus.zip *)

(* The elements of [x1] and [x2] paired place by place, up to the shorter list. *)
(* List.Plus.zip *)
(* [\forall {A : \Universe} {B : \Universe},
 *    \List.Plus[A] -> \List.Plus[B] -> \List.Plus[A \Product B]]
 *)
Definition zip := \fun {A : \Universe} {B : \Universe} (x1 : \List.Plus[A]) (x2 : \List.Plus[B]) .
  prepend_list ((head x1) \product (head x2)) (List.zip (tail x1) (tail x2)).

(* The first components of the pairs of [x], and their second components. *)
(* List.Plus.unzip *)
(* [\forall {A : \Universe} {B : \Universe},
 *    \List.Plus[A \Product B] -> \List.Plus[A] \Product \List.Plus[B]]
 *)
Definition unzip := \fun {A : \Universe} {B : \Universe} (x : \List.Plus[A \Product B]) .
  ((map \pi_1 x) \product (map \pi_2 x)).

(* The elements of [x] that [p] answers [true] on, a list that may be empty. *)
(* List.Plus.filter *)
(* [\forall {A : \Universe}, (A -> \Bool) -> \List.Plus[A] -> \List[A]] *)
Definition filter := \fun {A : \Universe} (p : A -> \Bool) (x : \List.Plus[A]) .
  List.filter p (x \into \List[A]).

(* [x] split in two by [p], either list of which may be empty. *)
(* List.Plus.partition *)
(* [\forall {A : \Universe}, (A -> \Bool) -> \List.Plus[A] -> \List[A] \Product \List[A]] *)
Definition partition := \fun {A : \Universe} (p : A -> \Bool) (x : \List.Plus[A]) .
  List.partition p (x \into \List[A]).

(* The element [i] places from the front of [x], [None] past the end. *)
(* List.Plus.get *)
(* [\forall {A : \Universe}, \Nat0.Fast -> \List.Plus[A] -> Option A] *)
Definition get := \fun {A : \Universe} (i : \Nat0.Fast) (x : \List.Plus[A]) .
  List.get i (x \into \List[A]).

(* [x] with the element at place [i] made [b]; past the end, the elements of [x]. *)
(* List.Plus.set *)
(* [\forall {A : \Universe}, \Nat0.Fast -> A -> \List.Plus[A] -> \List.Plus[A]] *)
Definition set := \fun {A : \Universe} (i : \Nat0.Fast) (b : A) (x : \List.Plus[A]) .
  match i with
  | Nat0.Fast.Zero       => prepend_list b (tail x)
  | Nat0.Fast.Positive _ =>
      prepend_list (head x) (List.set (Nat0.Fast.sub.saturating i 1) b (tail x))
  end.

(* [x] without the element at place [i], a list that may be empty. *)
(* List.Plus.remove *)
(* [\forall {A : \Universe}, \Nat0.Fast -> \List.Plus[A] -> \List[A]] *)
Definition remove := \fun {A : \Universe} (i : \Nat0.Fast) (x : \List.Plus[A]) .
  List.remove i (x \into \List[A]).

Module take. (* List.Plus.take *)

(* The elements of [x] before its first element that [p] answers [false] on. *)
(* List.Plus.take.while *)
(* [\forall {A : \Universe}, (A -> \Bool) -> \List.Plus[A] -> \List[A]] *)
Definition while := \fun {A : \Universe} (p : A -> \Bool) (x : \List.Plus[A]) .
  List.take.while p (x \into \List[A]).

End take. (* List.Plus.take *)

(* The first [n] elements of [x], a list that is empty at [n = 0]. *)
(* List.Plus.take *)
(* [\forall {A : \Universe}, \Nat0.Fast -> \List.Plus[A] -> \List[A]] *)
Definition take := \fun {A : \Universe} (n : \Nat0.Fast) (x : \List.Plus[A]) .
  List.take n (x \into \List[A]).

Module drop. (* List.Plus.drop *)

(* [x] from its first element that [p] answers [false] on. *)
(* List.Plus.drop.while *)
(* [\forall {A : \Universe}, (A -> \Bool) -> \List.Plus[A] -> \List[A]] *)
Definition while := \fun {A : \Universe} (p : A -> \Bool) (x : \List.Plus[A]) .
  List.drop.while p (x \into \List[A]).

End drop. (* List.Plus.drop *)

(* [x] without its first [n] elements, a list that may be empty. *)
(* List.Plus.drop *)
(* [\forall {A : \Universe}, \Nat0.Fast -> \List.Plus[A] -> \List[A]] *)
Definition drop := \fun {A : \Universe} (n : \Nat0.Fast) (x : \List.Plus[A]) .
  List.drop n (x \into \List[A]).

(* [take n x] and [drop n x]. *)
(* List.Plus.split *)
(* [\forall {A : \Universe}, \Nat0.Fast -> \List.Plus[A] -> \List[A] \Product \List[A]] *)
Definition split := \fun {A : \Universe} (n : \Nat0.Fast) (x : \List.Plus[A]) .
  List.split n (x \into \List[A]).

(* How many elements of [x] [p] answers [true] on. *)
(* List.Plus.count *)
(* [\forall {A : \Universe}, (A -> \Bool) -> \List.Plus[A] -> \Nat0.Fast] *)
Definition count := \fun {A : \Universe} (p : A -> \Bool) (x : \List.Plus[A]) .
  List.count p (x \into \List[A]).

(* The sum of the elements of [x], from its first element: no identity is asked. *)
(* List.Plus.sum *)
(* [\forall {A : \Universe}, Add A A A -> \List.Plus[A] -> A] *)
Definition sum := \fun {A : \Universe} {I : Add A A A} (x : \List.Plus[A]) .
  List.fold.left (\add) (head x) (tail x).

(* The product of the elements of [x], from its first element: no identity is asked. *)
(* List.Plus.product *)
(* [\forall {A : \Universe}, Mul A A A -> \List.Plus[A] -> A] *)
Definition product := \fun {A : \Universe} {I : Mul A A A} (x : \List.Plus[A]) .
  List.fold.left (\mul) (head x) (tail x).

Module sorted. (* List.Plus.sorted *)

Module insert. (* List.Plus.sorted.insert *)

(* [a] put into the sorted [x] in front of its first element that [ordering] lets
 * [a] precede.
 *)
(* List.Plus.sorted.insert.under *)
(* [\forall {A : \Universe}, (A -> A -> \Bool) -> A -> \List.Plus[A] -> \List.Plus[A]] *)
Definition under := \fun {A : \Universe} (ordering : A -> A -> \Bool) (a : A) (x : \List.Plus[A]) .
  insert_list ordering a (x \into \List[A]).

End insert. (* List.Plus.sorted.insert *)

(* [a] put into the sorted [x] by the order of the elements. *)
(* List.Plus.sorted.insert *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> A -> \List.Plus[A] -> \List.Plus[A]]
 *)
Definition insert
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (a : A)
      (x : \List.Plus[A]) .
  sorted.insert.under (\precedes_or_equal_to) a x.

Module merge. (* List.Plus.sorted.merge *)

(* [x1] and [x2], both sorted, merged into one sorted list; of two elements that
 * [ordering] lets precede each other, the one of [x1] first.
 *)
(* List.Plus.sorted.merge.under *)
(* [\forall {A : \Universe}, (A -> A -> \Bool) -> \List.Plus[A] -> \List.Plus[A] -> \List.Plus[A]] *)
Definition under
  := \fun {A : \Universe} (ordering : A -> A -> \Bool) (x1 : \List.Plus[A]) (x2 : \List.Plus[A]) .
  match ordering (head x1) (head x2) with
  | true  =>
      prepend_list (head x1) (List.sorted.merge.under ordering (tail x1) (x2 \into \List[A]))
  | false =>
      prepend_list (head x2) (List.sorted.merge.under ordering (x1 \into \List[A]) (tail x2))
  end.

End merge. (* List.Plus.sorted.merge *)

(* [x1] and [x2], both sorted, merged by the order of the elements. *)
(* List.Plus.sorted.merge *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> \List.Plus[A] -> \List.Plus[A] -> \List.Plus[A]]
 *)
Definition merge
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x1 : \List.Plus[A]) (x2 : \List.Plus[A]) .
  sorted.merge.under (\precedes_or_equal_to) x1 x2.

(* [a] put in its place in the strictly increasing [x], and [x] itself where it holds [a]. *)
(* List.Plus.sorted.insert_if_absent *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> A -> \List.Plus[A] -> \List.Plus[A]]
 *)
Definition insert_if_absent
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (a : A)
      (x : \List.Plus[A]) .
  match (a <=> head x) with
  | Comparison.Less    => a :: x
  | Comparison.Equal   => x
  | Comparison.Greater => prepend_list (head x) (List.sorted.insert_if_absent a (tail x))
  end.

(* The strictly increasing [x] without [a], a list that may be empty. *)
(* List.Plus.sorted.remove *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> A -> \List.Plus[A] -> \List[A]]
 *)
Definition remove
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (a : A)
      (x : \List.Plus[A]) .
  List.sorted.remove a (x \into \List[A]).

(* The elements of the strictly increasing [x1] or [x2], each once. *)
(* List.Plus.sorted.union *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> \List.Plus[A] -> \List.Plus[A] -> \List.Plus[A]]
 *)
Definition union
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x1 : \List.Plus[A]) (x2 : \List.Plus[A]) .
  match (head x1 <=> head x2) with
  | Comparison.Less    =>
      prepend_list (head x1) (List.sorted.union (tail x1) (x2 \into \List[A]))
  | Comparison.Equal   => prepend_list (head x1) (List.sorted.union (tail x1) (tail x2))
  | Comparison.Greater =>
      prepend_list (head x2) (List.sorted.union (x1 \into \List[A]) (tail x2))
  end.

(* The elements of both the strictly increasing [x1] and [x2], a list that may be empty. *)
(* List.Plus.sorted.intersection *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> \List.Plus[A] -> \List.Plus[A] -> \List[A]]
 *)
Definition intersection
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x1 : \List.Plus[A]) (x2 : \List.Plus[A]) .
  List.sorted.intersection (x1 \into \List[A]) (x2 \into \List[A]).

(* The elements of the strictly increasing [x1] that are not in [x2], a list that may be empty. *)
(* List.Plus.sorted.difference *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> \List.Plus[A] -> \List.Plus[A] -> \List[A]]
 *)
Definition difference
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x1 : \List.Plus[A]) (x2 : \List.Plus[A]) .
  List.sorted.difference (x1 \into \List[A]) (x2 \into \List[A]).

(* [x] with each run of equal neighbors kept once; its first element stays the first. *)
(* List.Plus.sorted.deduplicate *)
(* [\forall {A : \Universe} {E : Comparable A}, \List.Plus[A] -> \List.Plus[A]] *)
Definition deduplicate := \fun {A : \Universe} {E : Comparable A} (x : \List.Plus[A]) .
  prepend_list (head x) (List.pop (List.sorted.deduplicate (x \into \List[A]))).

End sorted. (* List.Plus.sorted *)

Module sort. (* List.Plus.sort *)

Module insertion. (* List.Plus.sort.insertion *)

(* The elements of [x], in any order, put in order by insertion sort: the first
 * is inserted among the others, sorted.
 *)
(* List.Plus.sort.insertion.under *)
(* [\forall {A : \Universe}, (A -> A -> \Bool) -> \List.Plus[A] -> \List.Plus[A]] *)
Definition under := \fun {A : \Universe} (ordering : A -> A -> \Bool) (x : \List.Plus[A]) .
  insert_list ordering (head x) (List.sort.insertion.under ordering (tail x)).

End insertion. (* List.Plus.sort.insertion *)

(* The elements of [x] put in order by insertion sort, by the order of the elements. *)
(* List.Plus.sort.insertion *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> \List.Plus[A] -> \List.Plus[A]]
 *)
Definition insertion
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Plus[A]) .
  sort.insertion.under (\precedes_or_equal_to) x.

Module merge. (* List.Plus.sort.merge *)

(* The elements of [x], in any order, put in order by merge sort. The sort of a
 * list that holds an element holds one, so the branch of [ [] ] is there only
 * for the [match] to be total.
 *)
(* List.Plus.sort.merge.under *)
(* [\forall {A : \Universe}, (A -> A -> \Bool) -> \List.Plus[A] -> \List.Plus[A]] *)
Definition under := \fun {A : \Universe} (ordering : A -> A -> \Bool) (x : \List.Plus[A]) .
  match List.sort.merge.under ordering (x \into \List[A]) with
  | []%list       => x
  | (b :: l)%list => prepend_list b l
  end.

End merge. (* List.Plus.sort.merge *)

(* The elements of [x] put in order by merge sort, by the order of the elements. *)
(* List.Plus.sort.merge *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> \List.Plus[A] -> \List.Plus[A]]
 *)
Definition merge
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Plus[A]) .
  sort.merge.under (\precedes_or_equal_to) x.

End sort. (* List.Plus.sort *)

Module precedes. (* List.Plus.precedes *)

(* Whether [x1] precedes [x2] lexicographically under [ordering], read on the lists of their
 * elements.
 *)
(* List.Plus.precedes.under *)
(* [\forall {A : \Universe}, (A -> A -> \Bool) -> \List.Plus[A] -> \List.Plus[A] -> \Bool] *)
Definition under
  := \fun {A : \Universe} (ordering : A -> A -> \Bool) (x1 : \List.Plus[A]) (x2 : \List.Plus[A]) .
  List.precedes.under ordering (x1 \into \List[A]) (x2 \into \List[A]).

End precedes. (* List.Plus.precedes *)

Module distinct. (* List.Plus.distinct *)

(* [a :: x], or [x] itself where it holds an element related to [a]. *)
(* List.Plus.distinct.insert *)
(* [\forall {A : \Universe} {R : A -> A -> \Prop},
 *    \Setoid.Decidable R -> A -> \List.Plus[A] -> \List.Plus[A]]
 *)
Definition insert
  := \fun {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (a : A)
      (x : \List.Plus[A]) .
  match List.test.any (\fun (b : A) . a == b) (x \into \List[A]) with
  | true  => x
  | false => a :: x
  end.

End distinct. (* List.Plus.distinct *)

Module test. (* List.Plus.test *)

(* Whether some element of [x] passes [p]. *)
(* List.Plus.test.any *)
(* [\forall {A : \Universe}, (A -> \Bool) -> \List.Plus[A] -> \Bool] *)
Definition any := \fun {A : \Universe} (p : A -> \Bool) (x : \List.Plus[A]) .
  List.test.any p (x \into \List[A]).

(* Whether every element of [x] passes [p]. *)
(* List.Plus.test.all *)
(* [\forall {A : \Universe}, (A -> \Bool) -> \List.Plus[A] -> \Bool] *)
Definition all := \fun {A : \Universe} (p : A -> \Bool) (x : \List.Plus[A]) .
  List.test.all p (x \into \List[A]).

(* Whether no two elements of [x] are related by the equivalence that [==] decides. *)
(* List.Plus.test.distinct *)
(* [\forall {A : \Universe} {R : A -> A -> \Prop}, \Setoid.Decidable R -> \List.Plus[A] -> \Bool] *)
Definition distinct
  := \fun {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (x : \List.Plus[A]) .
  List.test.distinct (x \into \List[A]).

(* Whether [x] has at most [n] elements. *)
(* List.Plus.test.bounded *)
(* [\forall {A : \Universe}, \Nat0.Fast -> \List.Plus[A] -> \Bool] *)
Definition bounded := \fun {A : \Universe} (n : \Nat0.Fast) (x : \List.Plus[A]) .
  List.test.bounded n (x \into \List[A]).

Module sorted. (* List.Plus.test.sorted *)

(* Whether each element of [x] passes [ordering] with the element after it. *)
(* List.Plus.test.sorted.under *)
(* [\forall {A : \Universe}, (A -> A -> \Bool) -> \List.Plus[A] -> \Bool] *)
Definition under := \fun {A : \Universe} (ordering : A -> A -> \Bool) (x : \List.Plus[A]) .
  List.test.sorted.under ordering (x \into \List[A]).

End sorted. (* List.Plus.test.sorted *)

(* Whether no element of [x] precedes the element before it, by the order of the elements. *)
(* List.Plus.test.sorted *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> \List.Plus[A] -> \Bool]
 *)
Definition sorted
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Plus[A]) .
  List.test.sorted (x \into \List[A]).

End test. (* List.Plus.test *)

Module Law1. (* List.Plus.Law *)

Module concatenation. (* List.Plus.Law.concatenation *)

Module accumulator. (* List.Plus.Law.concatenation.accumulator *)

(* Reversing [x] onto [m] and the result onto [k] reverses [m] onto [x ++ k]. *)
(* List.Plus.Law.concatenation.accumulator.generality *)
Theorem generality
  : \forall {A : \Universe} (k : \List.Plus[A]) (m : \List.Plus[A]) (x : \List.Plus[A]),
      fold.left (\swap (::)) k
        (fold.left (\swap (::)) m x)
      = fold.left (\swap (::)) (x ++ k) m.
Proof.
  intros A k m x.
  extro m.
  match x with | a | a x' by IH end by Plus.induction.
  - intro m.
    quod idem est.
  - intro m.
    euclid fold.left (\swap (::)) k
      (fold.left (\swap (::)) m (a :: x'))
      = fold.left (\swap (::)) k
          (fold.left (\swap (::)) (a :: m) x')
          per definitionem
      = fold.left (\swap (::)) (x' ++ k) (a :: m)
          per IH (a :: m)
      = fold.left (\swap (::))
          (fold.left (\swap (::)) (x' ++ k) (Singleton a)) m
          per definitionem
      = fold.left (\swap (::))
          (fold.left (\swap (::)) k
            (fold.left (\swap (::)) (Singleton a) x'))
          m
          per IH (Singleton a)
      = fold.left (\swap (::)) ((a :: x') ++ k) m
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
  euclid (a :: x) ++ y
    = fold.left (\swap (::)) y
        (fold.left (\swap (::)) (Singleton a) x)
        per definitionem
    = fold.left (\swap (::)) (x ++ y) (Singleton a)
        per concatenation.accumulator.generality y (Singleton a) x
    = a :: (x ++ y)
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
  match x with | a | a x' by IH end by Plus.induction.
  - euclid (Singleton a ++ y) ++ z
      = (a :: y) ++ z      per definitionem
      = a :: (y ++ z)      per concatenation.case.recurrence a y z
      = Singleton a ++ (y ++ z) per definitionem.
  - euclid ((a :: x') ++ y) ++ z
      = (a :: (x' ++ y)) ++ z   per concatenation.case.recurrence a x' y
      = a :: ((x' ++ y) ++ z)   per concatenation.case.recurrence a (x' ++ y) z
      = a :: (x' ++ (y ++ z))   per IH
      = (a :: x') ++ (y ++ z)   per concatenation.case.recurrence a x' (y ++ z).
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
    exue e |- ea er.
    ipso er.
  - intros y z e.
    leibniz
      -> (concatenation.case.recurrence a x' y),
      -> (concatenation.case.recurrence a x' z)
      in e.
    exue e |- ea er.
    ipso (IH y z er).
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
    match y with | a | a y' end.
    + ex e quodlibet.
    + leibniz (concatenation.case.recurrence a y' (Singleton b)) in e.
      ex e quodlibet.
  - intros y e.
    match y with | a | a y' end.
    + exue e |- eb er.
      ipso (IH (Singleton b) er).
    + leibniz (concatenation.case.recurrence a y' (b :: x')) in e.
      exue e |- eb er.
      lemma h
        : x' = (y' ++ Singleton b) ++ x'.
      {
        leibniz (concatenation.associativity y' (Singleton b) x') in |- *.
        ipso er.
      }
      ipso (IH (y' ++ Singleton b) h).
Qed.

(* List.Plus.Law.concatenation.right.cancellation *)
Theorem cancellation
  : \forall {A : \Universe} (x : \List.Plus[A]) (y : \List.Plus[A]) (z : \List.Plus[A]),
      y ++ x = z ++ x -> y = z.
Proof.
  intros A x y.
  match y with | a | a y' by IH end by Plus.induction.
  - intros z e.
    match z with | c | c z' end.
    + exue e |- ea er.
      leibniz ea in |- *.
      quod idem est.
    + leibniz (concatenation.case.recurrence c z' x) in e.
      exue e |- ea er.
      ex (concatenation.right.proper_extension x z' er) quodlibet.
  - intros z e.
    match z with | c | c z' end.
    + leibniz (concatenation.case.recurrence a y' x) in e.
      exue e |- ea er.
      ex (concatenation.right.proper_extension x y' (symm er)) quodlibet.
    + leibniz
        -> (concatenation.case.recurrence a y' x),
        -> (concatenation.case.recurrence c z' x)
        in e.
      exue e |- ea er.
      leibniz ea in |- *.
      leibniz (IH z' er) in |- *.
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
  - ipso (concatenation.left.cancellation x y z).
  - ipso (concatenation.right.cancellation y x z).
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
  extro z.
  match x with | a | a x' by IH end by Plus.induction.
  - intro z.
    quod idem est.
  - intro z.
    leibniz (concatenation.case.recurrence a x' y) in |- *.
    ipso (IH (f z a)).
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
    : \forall (k : \Nat.Fast) (y : \List.Plus[A]),
        fold.left (\fun (n : \Nat.Fast) (_ : A) . \increment n) (\increment k) y
        = \increment (fold.left (\fun (n : \Nat.Fast) (_ : A) . \increment n) k y).
  {
    intros k y.
    extro k.
    match y with | b | b y' by IH end by Plus.induction.
    - intro k.
      quod idem est.
    - intro k.
      ipso (IH (\increment k)).
  }
  match x with | b | b x' end.
  - quod idem est.
  - ipso (shift Nat.Fast.Unity x').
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
  match x with | a | a x' by IH end by Plus.induction.
  - let proof u
      : length (Singleton a ++ y) = \increment (length y)
      := length.case.recurrence a y.
    leibniz u in |- *.
    mutatis mutandis (\Nat.Fast -> \Nat) in |- *.
    quod idem est.
  - leibniz
      -> (concatenation.case.recurrence a x' y),
      -> (length.case.recurrence a (x' ++ y)),
      -> IH,
      -> (length.case.recurrence a x')
      in |- *.
    mutatis mutandis (\Nat.Fast -> \Nat) in |- *.
    quod idem est.
Qed.

End over. (* List.Plus.Law.length.additivity.over *)

End additivity. (* List.Plus.Law.length.additivity *)

End length. (* List.Plus.Law.length *)

Module membership. (* List.Plus.Law.membership *)

Module case. (* List.Plus.Law.membership.case *)

(* List.Plus.Law.membership.case.base *)
Theorem base
  : \forall {A : \Universe} (a : A) (b : A), (Proposition.BelongsTo a (Singleton b)) = (a = b).
Proof.
  intros A a b.
  quod idem est.
Qed.

(* List.Plus.Law.membership.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (a : A) (b : A) (x : \List.Plus[A]),
      (Proposition.BelongsTo a (b :: x)) = (a = b \Disjunction Proposition.BelongsTo a x).
Proof.
  intros A a b x.
  quod idem est.
Qed.

End case. (* List.Plus.Law.membership.case *)

Module distributivity. (* List.Plus.Law.membership.distributivity *)

Module over. (* List.Plus.Law.membership.distributivity.over *)

(* List.Plus.Law.membership.distributivity.over.concatenation *)
Theorem concatenation
  : \forall {A : \Universe} (a : A) (x : \List.Plus[A]) (y : \List.Plus[A]),
      Proposition.BelongsTo a (x ++ y) \Biconditional Proposition.BelongsTo a x \Disjunction Proposition.BelongsTo a y.
Proof.
  intros A a x y.
  match x with | b | b x' by IH end by Plus.induction.
  - let proof u
      : Singleton b ++ y = b :: y
      := Identity.reflexivity _.
    leibniz u in |- *.
    divide et impera.
    + ut supra.
    + intro h.
      ipso h.
  - leibniz
      -> (concatenation.case.recurrence b x' y),
      -> (membership.case.recurrence a b (x' ++ y)),
      -> (membership.case.recurrence a b x')
      in |- *.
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
      Assert (a \belongs_to x) \Biconditional Proposition.BelongsTo a x.
Proof.
  intros A C a x.
  lemma head : \forall (b : A), Assert (a == b) \Biconditional a = b.
  {
    intro b.
    let proof facto
      :=
        Biconditional.Law.transitivity (Assert.Law.specification _)
          (Setoid.Decidable.reflection a b).
    ipso facto.
  }
  match x with | b | b x' by IH end by Plus.induction.
  - unfold (_ \belongs_to _) in |- *.
    simpl.
    ipso (&head b).
  - unfold (_ \belongs_to _) in |- *.
    simpl.
    unfold belongs_to in |- *.
    let proof facto
      := Biconditional.Law.transitivity (Assert.Law.disjunction _ _)
          (Disjunction.Law.congruence (&head b) IH).
    ipso facto.
Qed.

End membership. (* List.Plus.Law.membership *)

Module reversing. (* List.Plus.Law.reversing *)

Module accumulator. (* List.Plus.Law.reversing.accumulator *)

(* Reversing onto [y] puts the reversed list in front of [y]. *)
(* List.Plus.Law.reversing.accumulator.generality *)
Theorem generality
  : \forall {A : \Universe} (y : \List.Plus[A]) (x : \List.Plus[A]),
      fold.left (\swap (::)) y x = reverse x ++ y.
Proof.
  intros A y x.
  extro y.
  match x with | a | a x' by IH end by Plus.induction.
  - intro y.
    quod idem est.
  - intro y.
    euclid fold.left (\swap (::)) y (a :: x')
      = fold.left (\swap (::)) (a :: y) x' per definitionem
      = reverse x' ++ (a :: y)                                             per IH (a :: y)
      = reverse x' ++ (Singleton a ++ y)                                   per definitionem
      = (reverse x' ++ Singleton a) ++ y
          per concatenation.associativity (reverse x') (Singleton a) y
      = fold.left (\swap (::)) (Singleton a) x' ++ y
          per IH (Singleton a)
      = reverse (a :: x') ++ y                                             per definitionem.
Qed.

End accumulator. (* List.Plus.Law.reversing.accumulator *)

Module case. (* List.Plus.Law.reversing.case *)

(* The reversal of [a :: x] puts [a] after the reversal of [x]. *)
(* List.Plus.Law.reversing.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (a : A) (x : \List.Plus[A]), reverse (a :: x) = reverse x ++ Singleton a.
Proof.
  intros A a x.
  ipso (reversing.accumulator.generality (Singleton a) x).
Qed.

End case. (* List.Plus.Law.reversing.case *)

Module antidistributivity. (* List.Plus.Law.reversing.antidistributivity *)

Module over. (* List.Plus.Law.reversing.antidistributivity.over *)

(* List.Plus.Law.reversing.antidistributivity.over.concatenation *)
Theorem concatenation
  : \forall {A : \Universe} (x : \List.Plus[A]) (y : \List.Plus[A]),
      reverse (x ++ y) = reverse y ++ reverse x.
Proof.
  intros A x y.
  match x with | a | a x' by IH end by Plus.induction.
  - euclid reverse (Singleton a ++ y)
      = reverse (a :: y)               per definitionem
      = reverse y ++ Singleton a       per reversing.case.recurrence a y
      = reverse y ++ reverse (Singleton a) per definitionem.
  - euclid reverse ((a :: x') ++ y)
      = reverse (a :: (x' ++ y))                 per concatenation.case.recurrence a x' y
      = reverse (x' ++ y) ++ Singleton a         per reversing.case.recurrence a (x' ++ y)
      = (reverse y ++ reverse x') ++ Singleton a per IH
      = reverse y ++ (reverse x' ++ Singleton a)
          per concatenation.associativity (reverse y) (reverse x') (Singleton a)
      = reverse y ++ reverse (a :: x')           per reversing.case.recurrence a x'.
Qed.

End over. (* List.Plus.Law.reversing.antidistributivity.over *)

End antidistributivity. (* List.Plus.Law.reversing.antidistributivity *)

(* List.Plus.Law.reversing.involution *)
Theorem involution
  : \forall {A : \Universe} (x : \List.Plus[A]), reverse (reverse x) = x.
Proof.
  intros A x.
  match x with | a | a x' by IH end by Plus.induction; try? [quod idem est].
  euclid reverse (reverse (a :: x'))
    = reverse (reverse x' ++ Singleton a)            per reversing.case.recurrence a x'
    = reverse (Singleton a) ++ reverse (reverse x')
        per reversing.antidistributivity.over.concatenation (reverse x') (Singleton a)
    = reverse (Singleton a) ++ x'                     per IH
    = a :: x'                                         per definitionem.
Qed.

End reversing. (* List.Plus.Law.reversing *)

Module mapping1. (* List.Plus.Law.mapping *)

Module accumulator. (* List.Plus.Law.mapping.accumulator *)

(* Mapping onto [y] puts the images, reversed, in front of [y]. *)
(* List.Plus.Law.mapping.accumulator.generality *)
Theorem generality
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (y : \List.Plus[B]) (x : \List.Plus[A]),
      fold.left (\swap ((::) \compose f)) y x = reverse (map f x) ++ y.
Proof.
  intros A B f y x.
  extro y.
  match x with | a | a x' by IH end by Plus.induction.
  - intro y.
    quod idem est.
  - intro y.
    euclid fold.left (\swap ((::) \compose f)) y (a :: x')
      = fold.left (\swap ((::) \compose f)) (f a :: y) x'
          per definitionem
      = reverse (map f x') ++ (f a :: y)              per IH (f a :: y)
      = reverse (map f x') ++ (Singleton (f a) ++ y)  per definitionem
      = (reverse (map f x') ++ Singleton (f a)) ++ y
          per concatenation.associativity (reverse (map f x')) (Singleton (f a)) y
      = fold.left (\swap ((::) \compose f)) (Singleton (f a)) x' ++ y
          per IH (Singleton (f a))
      = reverse
          (reverse
            (fold.left (\swap ((::) \compose f)) (Singleton (f a)) x'))
          ++ y
          per reversing.involution
                (fold.left (\swap ((::) \compose f)) (Singleton (f a)) x')
      = reverse (map f (a :: x')) ++ y                  per definitionem.
Qed.

End accumulator. (* List.Plus.Law.mapping.accumulator *)

End mapping1. (* List.Plus.Law.mapping *)

End Law1. (* List.Plus.Law *)
Import Law1.

(* [List.Plus.Law.mapping.case.recurrence] is stated with [\map] once the [Functor] instance
 * stands; this lemma states it on [map], for the proofs that run on [map] before and after the
 * instance.
 *)
#[local]
Lemma mapping_case_recurrence
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (a : A) (x : \List.Plus[A]),
      map f (a :: x) = f a :: map f x.
Proof.
  intros A B f a x.
  euclid map f (a :: x)
    = reverse (fold.left (\swap ((::) \compose f)) (Singleton (f a)) x)
        per definitionem
    = reverse (reverse (map f x) ++ Singleton (f a))
        per mapping1.accumulator.generality f (Singleton (f a)) x
    = reverse (Singleton (f a)) ++ reverse (reverse (map f x))
        per reversing.antidistributivity.over.concatenation (reverse (map f x)) (Singleton (f a))
    = reverse (Singleton (f a)) ++ map f x           per reversing.involution (map f x)
    = f a :: map f x                                  per definitionem.
Qed.

Module Law2. (* List.Plus.Law *)

Module mapping2. (* List.Plus.Law.mapping *)

(* List.Plus.Law.mapping.identity *)
Theorem identity
  : \forall (A : \Universe) (x : \List.Plus[A]), map (\identity) x = x.
Proof.
  intros A x.
  match x with | a | a x' by IH end by Plus.induction; try? [quod idem est].
  leibniz
    -> (mapping_case_recurrence (\identity) a x'),
    -> IH
    in |- *.
  quod idem est.
Qed.

(* List.Plus.Law.mapping.composition *)
Theorem composition
  : \forall (A : \Universe) (B : \Universe) (C : \Universe) (f : A -> B) (g : B -> C)
      (x : \List.Plus[A]),
      map g (map f x) = map (g \compose f) x.
Proof.
  intros A B C f g x.
  match x with | a | a x' by IH end by Plus.induction; try? [quod idem est].
  euclid map g (map f (a :: x'))
    = map g (f a :: map f x')                        per mapping_case_recurrence f a x'
    = g (f a) :: map g (map f x')
        per mapping_case_recurrence g (f a) (map f x')
    = g (f a) :: map (g \compose f) x'   per IH
    = (g \compose f) a :: map (g \compose f) x'
        per definitionem
    = map (g \compose f) (a :: x')
        per mapping_case_recurrence (g \compose f) a x'.
Qed.

(* List.Plus.Law.mapping.extensionality *)
Theorem extensionality
  : \forall (A : \Universe) (B : \Universe) (f : A -> B) (g : A -> B) (x : \List.Plus[A]),
      (\forall (a : A), f a = g a) -> map f x = map g x.
Proof.
  intros A B f g x h.
  match x with | Singleton a | Cons a (x' by IH) end by Plus.induction.
  - ipso (congru Singleton, (h a)).
  - euclid map f (a :: x')
      = f a :: map f x' per mapping_case_recurrence f a x'
      = g a :: map g x' per h a, IH
      = map g (a :: x')  per mapping_case_recurrence g a x'.
Qed.

Module distributivity. (* List.Plus.Law.mapping.distributivity *)

Module over. (* List.Plus.Law.mapping.distributivity.over *)

(* List.Plus.Law.mapping.distributivity.over.concatenation *)
Theorem concatenation
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (x : \List.Plus[A]) (y : \List.Plus[A]),
      map f (x ++ y) = map f x ++ map f y.
Proof.
  intros A B f x y.
  match x with | Singleton a | Cons a (x' by IH) end by Plus.induction.
  - euclid map f (Singleton a ++ y)
      = map f (a :: y)                per definitionem
      = f a :: map f y               per mapping_case_recurrence f a y
      = map f (Singleton a) ++ map f y per definitionem.
  - euclid map f ((a :: x') ++ y)
      = map f (a :: (x' ++ y))         per concatenation.case.recurrence a x' y
      = f a :: map f (x' ++ y)        per mapping_case_recurrence f a (x' ++ y)
      = f a :: (map f x' ++ map f y) per IH
      = (f a :: map f x') ++ map f y
          per concatenation.case.recurrence (f a) (map f x') (map f y)
      = map f (a :: x') ++ map f y    per mapping_case_recurrence f a x'.
Qed.

End over. (* List.Plus.Law.mapping.distributivity.over *)

End distributivity. (* List.Plus.Law.mapping.distributivity *)

End mapping2. (* List.Plus.Law.mapping *)

End Law2. (* List.Plus.Law *)
Import Law2.

#[export]
Instance List_Plus_functor
  : Functor Plus :=
  {| Functor.map            := \fun (A : \Universe) (B : \Universe) . map
   ; Functor.identity       := @mapping2.identity
   ; Functor.composition    := @mapping2.composition
   ; Functor.extensionality := @mapping2.extensionality |}.

Module Law3. (* List.Plus.Law *)

Module mapping3. (* List.Plus.Law.mapping *)

Module case. (* List.Plus.Law.mapping.case *)

(* The image of [a :: x] is the image of [a] before the image of [x]. *)
(* List.Plus.Law.mapping.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (a : A) (x : \List.Plus[A]),
      f \map (a :: x) = f a :: (f \map x).
Proof.
  intros A B f a x.
  ipso (mapping_case_recurrence f a x).
Qed.

End case. (* List.Plus.Law.mapping.case *)

Module preservation. (* List.Plus.Law.mapping.preservation *)

(* List.Plus.Law.mapping.preservation.membership *)
Theorem membership
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (a : A) (x : \List.Plus[A]),
      Proposition.BelongsTo a x -> Proposition.BelongsTo (f a) (f \map x).
Proof.
  intros A B f a x.
  match x with | b | b x' by IH end by Plus.induction.
  - intro e.
    leibniz (membership.case.base a b) in e.
    leibniz e in |- *.
    quod idem est.
  - leibniz
      -> (mapping3.case.recurrence f b x'),
      -> (membership.case.recurrence a b x')
      in |- *.
    intro h.
    match h with | e | h' end.
    + lemma facto : f a = f b.
      {
        leibniz e in |- *.
        quod idem est.
      }
      disj facto, _.
    + ipso (_ \disj (IH h')).
Qed.

End preservation. (* List.Plus.Law.mapping.preservation *)

End mapping3. (* List.Plus.Law.mapping *)

Module mapping := mapping1 <+ mapping2 <+ mapping3. (* List.Plus.Law.mapping *)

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
  leibniz (reversing.case.recurrence a x) in |- *.
  match (reverse x) with | c | c r end.
  - quod idem est.
  - leibniz (concatenation.case.recurrence c r (Singleton a)) in |- *.
    apply \iota-reduction to |- *.
    leibniz
      (folding.left.composition.over.concatenation
        (\fun (s : \List.Plus[B]) (b : A) . f b ++ s) (f c) r (Singleton a))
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
  match x with | Singleton a | Cons a (x' by IH) end by Plus.induction; try? [quod idem est].
  leibniz
    -> (binding.case.recurrence a x' (\fun (b : A) . [b])),
    -> IH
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
  match x with | Singleton a | Cons a (x' by IH) end by Plus.induction.
  - ipso (binding.case.recurrence a y f).
  - euclid bind ((a :: x') ++ y) f
      = bind (a :: (x' ++ y)) f              per concatenation.case.recurrence a x' y
      = f a ++ bind (x' ++ y) f             per binding.case.recurrence a (x' ++ y) f
      = f a ++ (bind x' f ++ bind y f)     per IH
      = (f a ++ bind x' f) ++ bind y f
          per concatenation.associativity (f a) (bind x' f) (bind y f)
      = bind (a :: x') f ++ bind y f        per binding.case.recurrence a x' f.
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
  match x with | Singleton a | Cons a (x' by IH) end by Plus.induction; try? [quod idem est].
  euclid bind (bind (a :: x') f) g
    = bind (f a ++ bind x' f) g               per binding.case.recurrence a x' f
    = bind (f a) g ++ bind (bind x' f) g
        per binding.distributivity.over.concatenation (f a) (bind x' f) g
    = bind (f a) g ++ bind x' (\fun (b : A) . bind (f b) g) per IH
    = bind (a :: x') (\fun (b : A) . bind (f b) g)
        per binding.case.recurrence a x' (\fun (b : A) . bind (f b) g).
Qed.

(* List.Plus.Law.binding.application *)
Theorem application
  : \forall {A : \Universe} {B : \Universe} (fs : \List.Plus[A -> B]) (x : \List.Plus[A]),
      ap fs x = bind fs (\fun (f : A -> B) . bind x (\fun (a : A) . [f a])).
Proof.
  intros A B fs x.
  lemma mapped
    : \forall (f : A -> B) (x' : \List.Plus[A]), map f x' = bind x' (\fun (a : A) . [f a]).
  {
    intros f x'.
    match x' with | Singleton a | Cons a (x'' by IH) end by Plus.induction;
      try? [quod idem est].
    leibniz
      -> (mapping_case_recurrence f a x''),
      -> (binding.case.recurrence a x'' (\fun (b : A) . [f b])),
      -> IH
      in |- *.
    quod idem est.
  }
  match fs with | Singleton f | Cons f (fs' by IH) end by Plus.induction.
  - ipso (mapped f x).
  - let proof IH'
      : bind fs' (\fun (g : A -> B) . map g x)
        = bind fs' (\fun (g : A -> B) . bind x (\fun (a : A) . [g a]))
      := IH.
    apply \delta-reduction ap to |- *.
    apply \beta-reduction to |- *.
    leibniz
      -> (binding.case.recurrence f fs' (\fun (g : A -> B) . map g x)),
      -> (binding.case.recurrence f fs' (\fun (g : A -> B) . bind x (\fun (a : A) . [g a]))),
      -> IH'
      in |- *.
    apply \beta-reduction to |- *.
    leibniz (mapped f x) in |- *.
    quod idem est.
Qed.

End binding. (* List.Plus.Law.binding *)

Module application. (* List.Plus.Law.application *)

Module case. (* List.Plus.Law.application.case *)

(* The lists the functions of [f :: fs] give are those of [f] before those of [fs]. *)
(* List.Plus.Law.application.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (fs : \List.Plus[A -> B])
      (x : \List.Plus[A]),
      ap (f :: fs) x = map f x ++ ap fs x.
Proof.
  intros A B f fs x.
  ipso (binding.case.recurrence f fs (\fun (g : A -> B) . map g x)).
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
  match fs with | Singleton f | Cons f (fs' by IH) end by Plus.induction.
  - ipso (application.case.recurrence f gs x).
  - leibniz
      -> (concatenation.case.recurrence f fs' gs),
      -> (application.case.recurrence f (fs' ++ gs) x),
      -> (application.case.recurrence f fs' x)
      in |- *.
    leibniz
      -> IH,
      -> (concatenation.associativity (map f x) (ap fs' x) (ap gs x))
      in |- *.
    quod idem est.
Qed.

End over. (* List.Plus.Law.application.distributivity.over *)

End distributivity. (* List.Plus.Law.application.distributivity *)

(* List.Plus.Law.application.identity *)
Theorem identity
  : \forall {A : \Universe} (x : \List.Plus[A]), ap [(\identity)] x = x.
Proof.
  intros A x.
  leibniz (symm (application.mapping (\identity) x)) in |- *.
  ipso (mapping.identity A x).
Qed.

(* List.Plus.Law.application.composition *)
Theorem composition
  : \forall {A : \Universe} {B : \Universe} {C : \Universe} (u : \List.Plus[B -> C])
      (v : \List.Plus[A -> B]) (w : \List.Plus[A]),
      ap (ap (ap [(\compose)] u) v) w = ap u (ap v w).
Proof.
  intros A B C u v w.
  let proof composed
    := application.mapping (B := (A -> B) -> A -> C) (\compose) u.
  leibniz (symm composed) in |- *.
  rm composed.
  lemma natural
    : \forall (g : B -> C) (v' : \List.Plus[A -> B]),
        ap (map ((\compose) g) v') w = map g (ap v' w).
  {
    intros g v'.
    match v' with | Singleton f | Cons f (v'' by IH) end by Plus.induction.
    - ipso (mapping.composition A B C f g w).
    - leibniz
        -> (mapping_case_recurrence ((\compose) g) f v''),
        -> (application.case.recurrence (g \compose f) (map ((\compose) g) v'') w),
        -> (application.case.recurrence f v'' w)
        in |- *.
      leibniz
        -> IH,
        -> (mapping.distributivity.over.concatenation g (map f w) (ap v'' w)),
        -> (mapping.composition A B C f g w)
        in |- *.
      quod idem est.
  }
  match u with | Singleton g | Cons g (u' by IH) end by Plus.induction.
  - ipso (natural g v).
  - leibniz
      -> (mapping_case_recurrence (B := (A -> B) -> A -> C) (\compose) g u'),
      -> (application.case.recurrence ((\compose) g) (map (\compose) u') v),
      -> (application.case.recurrence g u' (ap v w))
      in |- *.
    let proof joined
      := application.distributivity.over.concatenation
          (map ((\compose) g) v)
          (ap (map (\compose) u') v) w.
    leibniz
      -> joined,
      -> (natural g v),
      -> IH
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
  leibniz (symm (application.mapping (\fun (f : A -> B) . f a) u)) in |- *.
  match u with | Singleton f | Cons f (u' by IH) end by Plus.induction; try? [quod idem est].
  leibniz
    -> (application.case.recurrence f u' [a]),
    -> (mapping_case_recurrence (\fun (g : A -> B) . g a) f u'),
    -> IH
    in |- *.
  quod idem est.
Qed.

End application. (* List.Plus.Law.application *)

Module getting. (* List.Plus.Law.getting *)

Module maximum. (* List.Plus.Law.getting.maximum *)

Module under. (* List.Plus.Law.getting.maximum.under *)

Module case. (* List.Plus.Law.getting.maximum.under.case *)

(* Taking the maximum of [a :: x] compares [a] with the maximum of [x]. *)
(* List.Plus.Law.getting.maximum.under.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (a : A) (x : \List.Plus[A]),
      get.maximum.under ordering (a :: x)
      = match ordering a (get.maximum.under ordering x) with
        | true  => get.maximum.under ordering x
        | false => a
        end.
Proof.
  intros A ordering a x.
  apply \delta-reduction get.maximum.under to |- *.
  apply \beta-reduction to |- *.
  leibniz (reversing.case.recurrence a x) in |- *.
  match (reverse x) with | c | c r end.
  - quod idem est.
  - leibniz (concatenation.case.recurrence c r (Singleton a)) in |- *.
    apply \iota-reduction to |- *.
    leibniz
      (folding.left.composition.over.concatenation
        (\fun (m : A) (b : A) . match ordering b m with | true => m | false => b end)
        c r (Singleton a))
      in |- *.
    quod idem est.
Qed.

End case. (* List.Plus.Law.getting.maximum.under.case *)

(* Neither law below needs a premise that the list is non-empty, nor reads a
 * [Some]: what [List] states around an [Option] is stated here about the
 * element itself.
 *)
(* List.Plus.Law.getting.maximum.under.bound *)
Theorem bound
  : \forall {A : \Universe} {ordering : A -> A -> \Bool},
      (\forall (a : A) (b : A), ordering a b = true \Disjunction ordering b a = true) ->
      (\forall (a : A) (b : A) (c : A),
        ordering a b = true -> ordering b c = true -> ordering a c = true) ->
      \forall (x : \List.Plus[A]) (a : A),
        Proposition.BelongsTo a x -> ordering a (get.maximum.under ordering x) = true.
Proof.
  intros A ordering total transitive x.
  match x with | b | b x' by IH end by Plus.induction.
  - intros a h.
    leibniz (membership.case.base a b) in h.
    leibniz h in |- *.
    ipso (List.Law.comparison.reflexivity total b).
  - intros a h.
    leibniz (membership.case.recurrence a b x') in h.
    leibniz (getting.maximum.under.case.recurrence ordering b x') in |- *.
    match (ordering b (get.maximum.under ordering x')) with end |- s.
    + match h with | e | m end.
      * leibniz e in |- *.
        ipso s.
      * ipso (IH a m).
    + let proof ha := List.Law.comparison.contraposition total s.
      match h with | e | m end.
      * leibniz e in |- *.
        ipso (List.Law.comparison.reflexivity total b).
      * ipso (transitive a (get.maximum.under ordering x') b (IH a m) ha).
Qed.

(* List.Plus.Law.getting.maximum.under.membership *)
Theorem membership
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (x : \List.Plus[A]),
      Proposition.BelongsTo (get.maximum.under ordering x) x.
Proof.
  intros A ordering x.
  match x with | b | b x' by IH end by Plus.induction; try? [quod idem est].
  leibniz (getting.maximum.under.case.recurrence ordering b x') in |- *.
  match (ordering b (get.maximum.under ordering x')) with end |- s.
  - ipso (_ \disj IH).
  - ipso ((refl b) \disj _).
Qed.

End under. (* List.Plus.Law.getting.maximum.under *)

(* List.Plus.Law.getting.maximum.bound *)
Theorem bound
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Plus[A]) (a : A),
      Proposition.BelongsTo a x -> (a \precedes_or_equal_to (get.maximum x)) = true.
Proof.
  intros A E R O x a.
  ipso (getting.maximum.under.bound Ordered.Law.order.totality Ordered.Law.order.transitivity x a).
Qed.

(* List.Plus.Law.getting.maximum.membership *)
Theorem membership
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Plus[A]),
      Proposition.BelongsTo (get.maximum x) x.
Proof.
  intros A E R O x.
  ipso (getting.maximum.under.membership (\precedes_or_equal_to) x).
Qed.

End maximum. (* List.Plus.Law.getting.maximum *)

Module minimum. (* List.Plus.Law.getting.minimum *)

Module under. (* List.Plus.Law.getting.minimum.under *)

Module case. (* List.Plus.Law.getting.minimum.under.case *)

(* Taking the minimum of [a :: x] compares [a] with the minimum of [x]. *)
(* List.Plus.Law.getting.minimum.under.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (a : A) (x : \List.Plus[A]),
      get.minimum.under ordering (a :: x)
      = match ordering a (get.minimum.under ordering x) with
        | true  => a
        | false => get.minimum.under ordering x
        end.
Proof.
  intros A ordering a x.
  apply \delta-reduction get.minimum.under to |- *.
  apply \beta-reduction to |- *.
  leibniz (reversing.case.recurrence a x) in |- *.
  match (reverse x) with | c | c r end.
  - quod idem est.
  - leibniz (concatenation.case.recurrence c r (Singleton a)) in |- *.
    apply \iota-reduction to |- *.
    leibniz
      (folding.left.composition.over.concatenation
        (\fun (m : A) (b : A) . match ordering b m with | true => b | false => m end)
        c r (Singleton a))
      in |- *.
    quod idem est.
Qed.

End case. (* List.Plus.Law.getting.minimum.under.case *)

(* List.Plus.Law.getting.minimum.under.bound *)
Theorem bound
  : \forall {A : \Universe} {ordering : A -> A -> \Bool},
      (\forall (a : A) (b : A), ordering a b = true \Disjunction ordering b a = true) ->
      (\forall (a : A) (b : A) (c : A),
        ordering a b = true -> ordering b c = true -> ordering a c = true) ->
      \forall (x : \List.Plus[A]) (a : A),
        Proposition.BelongsTo a x -> ordering (get.minimum.under ordering x) a = true.
Proof.
  intros A ordering total transitive x.
  match x with | b | b x' by IH end by Plus.induction.
  - intros a h.
    leibniz (membership.case.base a b) in h.
    leibniz h in |- *.
    ipso (List.Law.comparison.reflexivity total b).
  - intros a h.
    leibniz (membership.case.recurrence a b x') in h.
    leibniz (getting.minimum.under.case.recurrence ordering b x') in |- *.
    match (ordering b (get.minimum.under ordering x')) with end |- s.
    + match h with | e | m end.
      * leibniz e in |- *.
        ipso (List.Law.comparison.reflexivity total b).
      * ipso (transitive b (get.minimum.under ordering x') a s (IH a m)).
    + let proof ha := List.Law.comparison.contraposition total s.
      match h with | e | m end.
      * leibniz e in |- *.
        ipso ha.
      * ipso (IH a m).
Qed.

(* List.Plus.Law.getting.minimum.under.membership *)
Theorem membership
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (x : \List.Plus[A]),
      Proposition.BelongsTo (get.minimum.under ordering x) x.
Proof.
  intros A ordering x.
  match x with | b | b x' by IH end by Plus.induction; try? [quod idem est].
  leibniz (getting.minimum.under.case.recurrence ordering b x') in |- *.
  match (ordering b (get.minimum.under ordering x')) with end |- s.
  - ipso ((refl b) \disj _).
  - ipso (_ \disj IH).
Qed.

End under. (* List.Plus.Law.getting.minimum.under *)

(* List.Plus.Law.getting.minimum.bound *)
Theorem bound
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Plus[A]) (a : A),
      Proposition.BelongsTo a x -> ((get.minimum x) \precedes_or_equal_to a) = true.
Proof.
  intros A E R O x a.
  ipso (getting.minimum.under.bound Ordered.Law.order.totality Ordered.Law.order.transitivity x a).
Qed.

(* List.Plus.Law.getting.minimum.membership *)
Theorem membership
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Plus[A]),
      Proposition.BelongsTo (get.minimum x) x.
Proof.
  intros A E R O x.
  ipso (getting.minimum.under.membership (\precedes_or_equal_to) x).
Qed.

End minimum. (* List.Plus.Law.getting.minimum *)

End getting. (* List.Plus.Law.getting *)

Module conversion. (* List.Plus.Law.conversion *)

Module into. (* List.Plus.Law.conversion.into *)

Module list. (* List.Plus.Law.conversion.into.list *)

Module case. (* List.Plus.Law.conversion.into.list.case *)

(* List.Plus.Law.conversion.into.list.case.base *)
Theorem base
  : \forall {A : \Universe} (a : A), (Singleton a) \into \List[A] = (a :: [])%list.
Proof.
  intros A a.
  quod idem est.
Qed.

(* The list of [a :: x] is [a] before the list of [x]. *)
(* List.Plus.Law.conversion.into.list.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (a : A) (x : \List.Plus[A]),
      (a :: x) \into \List[A] = (a :: (x \into \List[A]))%list.
Proof.
  intros A a x.
  lemma onto
    : \forall (y : \List.Plus[A]) (k : \List[A]),
        fold.left (\swap (::)%list) k y = (fold.left (\swap (::)) [] y ++ k)%list.
  {
    intros y k.
    extro k.
    match y with | b | b y' by IH end by Plus.induction.
    - intro k.
      quod idem est.
    - intro k.
      euclid fold.left (\swap (::)%list) k (b :: y')
        = fold.left (\swap (::)%list) (b :: k)%list y'
            per definitionem
        = (fold.left (\swap (::)) [] y' ++ (b :: k))%list
            per IH (b :: k)%list
        = (fold.left (\swap (::)) [] y' ++ ((b :: []) ++ k))%list
            per definitionem
        = ((fold.left (\swap (::)) [] y' ++ (b :: [])) ++ k)%list
            per List.Law.concatenation.associativity
                  (fold.left (\swap (::)%list) []%list y') (b :: [])%list k
        = (fold.left (\swap (::)) (b :: []) y' ++ k)%list
            per IH (b :: [])%list
        = (fold.left (\swap (::)) [] (b :: y')%list_plus ++ k)%list
            per definitionem.
  }
  euclid (a :: x) \into \List[A]
    = List.reverse (fold.left (\swap (::)%list) (a :: [])%list x)
        per definitionem
    = List.reverse (fold.left (\swap (::)) [] x ++ (a :: []))%list
        per onto x (a :: [])%list
    = (List.reverse (a :: []) ++ List.reverse (fold.left (\swap (::)) [] x))%list
        per List.Law.reversing.antidistributivity.over.concatenation
              (fold.left (\swap (::)%list) []%list x) (a :: [])%list
    = (a :: (x \into \List[A]))%list
        per definitionem.
Qed.

End case. (* List.Plus.Law.conversion.into.list.case *)

(* The list of [x] is its first element before its tail. *)
(* List.Plus.Law.conversion.into.list.decomposition *)
Theorem decomposition
  : \forall {A : \Universe} (x : \List.Plus[A]),
      x \into \List[A] = (List.Plus.head x :: List.Plus.tail x)%list.
Proof.
  intros A x.
  match x with | a | a x' end.
  - quod idem est.
  - ipso (conversion.into.list.case.recurrence a x').
Qed.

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
      (x ++ y) \into \List[A] = ((x \into \List[A]) ++ (y \into \List[A]))%list.
Proof.
  intros A x y.
  match x with | a | a x' by IH end by Plus.induction.
  - ipso (conversion.into.list.case.recurrence a y).
  - euclid ((a :: x') ++ y)%list_plus \into \List[A]
    = (a :: (x' ++ y))%list_plus \into \List[A]              per concatenation.case.recurrence a x' y
    = (a :: ((x' ++ y)%list_plus \into \List[A]))%list per conversion.into.list.case.recurrence a (x' ++ y)%list_plus
    = (a :: ((x' \into \List[A]) ++ (y \into \List[A])))%list per IH
    = ((a :: (x' \into \List[A])) ++ (y \into \List[A]))%list
        per List.Law.concatenation.case.recurrence a (x' \into \List[A]) (y \into \List[A])
    = (((a :: x')%list_plus \into \List[A]) ++ (y \into \List[A]))%list
        per conversion.into.list.case.recurrence a x'.
Qed.

End over. (* List.Plus.Law.conversion.distributivity.over *)

End distributivity. (* List.Plus.Law.conversion.distributivity *)

(* List.Plus.Law.conversion.length *)
Theorem length
  : \forall {A : \Universe} (x : \List.Plus[A]),
      \cardinality (x \into \List[A]) = \cardinality x.
Proof.
  intros A x.
  match x with | a | a x' by IH end by Plus.induction; try? [quod idem est].
  euclid \cardinality ((a :: x') \into \List[A])
    = \cardinality ((a :: (x' \into \List[A]))%list) per conversion.into.list.case.recurrence a x'
    = \increment (\cardinality (x' \into \List[A]))
        per List.Law.length.case.recurrence a (x' \into \List[A])
    = \increment (\cardinality x')                      per IH
    = (\increment (length x')) \into \Nat0.Fast         per definitionem
    = (length (a :: x')) \into \Nat0.Fast              per length.case.recurrence a x'
    = \cardinality (a :: x')                           per definitionem.
Qed.

(* List.Plus.Law.conversion.membership *)
Theorem membership
  : \forall {A : \Universe} (a : A) (x : \List.Plus[A]),
      Proposition.BelongsTo a x \Biconditional List.Proposition.BelongsTo a (x \into \List[A]).
Proof.
  intros A a x.
  match x with | b | b x' by IH end by Plus.induction.
  - leibniz (conversion.into.list.case.base b) in |- *.
    divide et impera.
    + intro e.
      ipso (e \disj _).
    + intro h.
      leibniz (List.Law.membership.case.recurrence a b []%list) in h.
      match h with | e | f end; try? [quod est absurdum].
      ipso e.
  - leibniz
      -> (conversion.into.list.case.recurrence b x'),
      -> (membership.case.recurrence a b x'),
      -> (List.Law.membership.case.recurrence a b (x' \into \List[A]))
      in |- *.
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
  lemma nonempty : \forall (z : \List.Plus[A]), \neg ([]%list = z \into \List[A]).
  {
    intro z.
    match z with | Singleton c | Cons c z' end.
    - quod est absurdum.
    - leibniz (conversion.into.list.case.recurrence c z') in |- *.
      quod est absurdum.
  }
  match x with | Singleton a | Cons a (x' by IH) end by Plus.induction.
  - intros y e.
    match y with | Singleton b | Cons b y' end.
    + exue e |- ea er.
      leibniz ea in |- *.
      quod idem est.
    + leibniz (conversion.into.list.case.recurrence b y') in e.
      exue e |- ea er.
      ex (nonempty y' er) quodlibet.
  - intros y e.
    leibniz (conversion.into.list.case.recurrence a x') in e.
    match y with | Singleton b | Cons b y' end.
    + exue e |- ea er.
      ex (nonempty x' (symm er)) quodlibet.
    + leibniz (conversion.into.list.case.recurrence b y') in e.
      exue e |- ea er.
      leibniz
        -> ea,
        -> (IH y' er)
        in |- *.
      quod idem est.
Qed.

Module get. (* List.Plus.Law.conversion.get *)

(* The [Option] that [List]'s extrema carry is about emptiness and nothing
 * else: on a list that came from here it is always a [Some], and what it
 * wraps is the answer this type gives outright.
 *)
Module maximum. (* List.Plus.Law.conversion.get.maximum *)

(* List.Plus.Law.conversion.get.maximum.under *)
Theorem under
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (x : \List.Plus[A]),
      List.get.maximum.under ordering (x \into \List[A]) = Some (List.Plus.get.maximum.under ordering x).
Proof.
  intros A ordering x.
  match x with | a | a x' by IH end by Plus.induction; try? [quod idem est].
  leibniz
    -> (conversion.into.list.case.recurrence a x'),
    -> (getting.maximum.under.case.recurrence ordering a x')
    in |- *.
  leibniz (List.Law.getting.maximum.under.case.recurrence ordering a (x' \into \List[A])) in |- *.
  leibniz IH in |- *.
  apply \iota-reduction to |- *.
  match (ordering a (List.Plus.get.maximum.under ordering x')) with end |- s; quod idem est.
Qed.

End maximum. (* List.Plus.Law.conversion.get.maximum *)

(* List.Plus.Law.conversion.get.maximum *)
Theorem maximum
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Plus[A]),
      List.get.maximum (x \into \List[A]) = Some (get.maximum x).
Proof.
  intros A E R O x.
  ipso (conversion.get.maximum.under (\precedes_or_equal_to) x).
Qed.

Module minimum. (* List.Plus.Law.conversion.get.minimum *)

(* List.Plus.Law.conversion.get.minimum.under *)
Theorem under
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (x : \List.Plus[A]),
      List.get.minimum.under ordering (x \into \List[A]) = Some (List.Plus.get.minimum.under ordering x).
Proof.
  intros A ordering x.
  match x with | a | a x' by IH end by Plus.induction; try? [quod idem est].
  leibniz
    -> (conversion.into.list.case.recurrence a x'),
    -> (getting.minimum.under.case.recurrence ordering a x')
    in |- *.
  leibniz (List.Law.getting.minimum.under.case.recurrence ordering a (x' \into \List[A])) in |- *.
  leibniz IH in |- *.
  apply \iota-reduction to |- *.
  match (ordering a (List.Plus.get.minimum.under ordering x')) with end |- s; quod idem est.
Qed.

End minimum. (* List.Plus.Law.conversion.get.minimum *)

(* List.Plus.Law.conversion.get.minimum *)
Theorem minimum
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Plus[A]),
      List.get.minimum (x \into \List[A]) = Some (get.minimum x).
Proof.
  intros A E R O x.
  ipso (conversion.get.minimum.under (\precedes_or_equal_to) x).
Qed.

End get. (* List.Plus.Law.conversion.get *)

(* The list of [prepend_list a l] is [a] before [l]. *)
(* List.Plus.Law.conversion.prepend_list_conversion *)
#[local]
Lemma prepend_list_conversion
  : \forall {A : \Universe} (a : A) (l : \List[A]),
      (List.Plus.prepend_list a l) \into \List[A] = (a :: l)%list.
Proof.
  intros A a l.
  lemma onto
    : \forall (m : \List[A]) (x : \List.Plus[A]),
        (List.Plus.reverse (List.fold.left (\swap (::)) x m)) \into \List[A]
        = (((List.Plus.reverse x) \into \List[A]) ++ m)%list.
  {
    intro m.
    match m with | Nil | Cons b (m' by IH) end by List.induction.
    - intro x.
      ipso (symm (List.Law.concatenation.right.identity ((List.Plus.reverse x) \into \List[A]))).
    - intro x.
      euclid (List.Plus.reverse (List.fold.left (\swap (::)) x (b :: m')%list)) \into \List[A]
        = (List.Plus.reverse (List.fold.left (\swap (::)) (b :: x)%list_plus m')) \into \List[A]
            per definitionem
        = (((List.Plus.reverse (b :: x)%list_plus) \into \List[A]) ++ m')%list
            per IH (b :: x)%list_plus
        = (((List.Plus.reverse x ++ Singleton b)%list_plus \into \List[A]) ++ m')%list
            per reversing.case.recurrence b x
        = ((((List.Plus.reverse x) \into \List[A]) ++ ((Singleton b) \into \List[A])) ++ m')%list
            per conversion.distributivity.over.concatenation (List.Plus.reverse x) (Singleton b)
        = (((List.Plus.reverse x) \into \List[A]) ++ ((b :: []) ++ m'))%list
            per List.Law.concatenation.associativity
                  ((List.Plus.reverse x) \into \List[A]) (b :: [])%list m'
        = (((List.Plus.reverse x) \into \List[A]) ++ (b :: m'))%list
            per definitionem.
  }
  ipso (onto l (Singleton a)).
Qed.

Module fold. (* List.Plus.Law.conversion.fold *)

(* List.Plus.Law.conversion.fold.left *)
Theorem left
  : \forall {A : \Universe} {B : \Universe} (f : B -> A -> B) (z : B) (x : \List.Plus[A]),
      List.fold.left f z (x \into \List[A]) = List.Plus.fold.left f z x.
Proof.
  intros A B f z x.
  extro z.
  match x with | a | a x' by IH end by Plus.induction.
  - intro z.
    quod idem est.
  - intro z.
    euclid List.fold.left f z ((a :: x')%list_plus \into \List[A])
      = List.fold.left f z (a :: (x' \into \List[A]))%list
          per conversion.into.list.case.recurrence a x'
      = List.fold.left f (f z a) (x' \into \List[A])
          per definitionem
      = List.Plus.fold.left f (f z a) x'
          per IH (f z a)
      = List.Plus.fold.left f z (a :: x')%list_plus
          per definitionem.
Qed.

Module left. (* List.Plus.Law.conversion.fold.left *)

(* List.Plus.Law.conversion.fold.left.map *)
Theorem map
  : \forall {A : \Universe} {B : \Universe} (plus : B -> B -> B) (z : B) (g : A -> B)
      (x : \List.Plus[A]),
      List.fold.left.map plus z g (x \into \List[A]) = List.Plus.fold.left.map plus z g x.
Proof.
  intros A B plus z g x.
  ipso (conversion.fold.left (\fun (acc : B) (a : A) . plus acc (g a)) z x).
Qed.

End left. (* List.Plus.Law.conversion.fold.left *)

(* List.Plus.Law.conversion.fold.right *)
Theorem right
  : \forall {A : \Universe} {B : \Universe} (f : A -> B -> B) (z : B) (x : \List.Plus[A]),
      List.fold.right f z (x \into \List[A]) = List.Plus.fold.right f z x.
Proof.
  intros A B f z x.
  euclid List.fold.right f z (x \into \List[A])
    = List.fold.left (\swap f) z
        (List.reverse (List.reverse (List.Plus.fold.left (\swap (::)%list) []%list x)))
        per definitionem
    = List.fold.left (\swap f) z (List.Plus.fold.left (\swap (::)%list) []%list x)
        per List.Law.reversing.involution (List.Plus.fold.left (\swap (::)%list) []%list x)
    = List.Plus.fold.right f z x
        per definitionem.
Qed.

End fold. (* List.Plus.Law.conversion.fold *)

(* List.Plus.Law.conversion.map *)
Theorem map
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (x : \List.Plus[A]),
      (f \map x) \into \List[B] = f \map (x \into \List[A]).
Proof.
  intros A B f x.
  match x with | a | a x' by IH end by Plus.induction.
  - quod idem est.
  - euclid (f \map (a :: x')%list_plus) \into \List[B]
      = (f a :: (f \map x'))%list_plus \into \List[B]
          per mapping.case.recurrence f a x'
      = (f a :: ((f \map x') \into \List[B]))%list
          per conversion.into.list.case.recurrence (f a) (f \map x')
      = (f a :: (f \map (x' \into \List[A])))%list
          per IH
      = f \map (a :: (x' \into \List[A]))%list
          per List.Law.mapping.case.recurrence f a (x' \into \List[A])
      = f \map ((a :: x')%list_plus \into \List[A])
          per conversion.into.list.case.recurrence a x'.
Qed.

(* List.Plus.Law.conversion.append *)
Theorem append
  : \forall {A : \Universe} (a : A) (x : \List.Plus[A]),
      (List.Plus.append a x) \into \List[A] = List.append a (x \into \List[A]).
Proof.
  intros A a x.
  ipso (conversion.distributivity.over.concatenation x (Singleton a)).
Qed.

(* List.Plus.Law.conversion.repeat *)
Theorem repeat
  : \forall {A : \Universe} (n : \Nat.Fast) (a : A),
      (List.Plus.repeat n a) \into \List[A] = List.repeat (n \into \Nat0.Fast) a.
Proof.
  intros A n a.
  lemma front
    : \forall (k : \Nat), \forsome (u : \List[A]), List.repeat.nat k a = (a :: u)%list.
  {
    intro k.
    match k with | One | Successor k' end.
    - exists []%list.
      quod idem est.
    - exists (List.repeat.nat k' a).
      ipso (List.Law.repeating.nat.case.recurrence k' a).
  }
  match (front (n \into \Nat)) : Exists with | introduction u e end.
  let proof e' := trans (List.Law.repeating.specification n a), e.
  unfold List.Plus.repeat in |- *.
  leibniz e' in |- *.
  ipso (conversion.prepend_list_conversion a u).
Qed.

Module zip. (* List.Plus.Law.conversion.zip *)

(* List.Plus.Law.conversion.zip.f *)
Theorem f
  : \forall {A : \Universe} {B : \Universe} {C : \Universe} (g : A -> B -> C) (x1 : \List.Plus[A])
      (x2 : \List.Plus[B]),
      (List.Plus.zip.f g x1 x2) \into \List[C]
      = List.zip.f g (x1 \into \List[A]) (x2 \into \List[B]).
Proof.
  intros A B C g x1 x2.
  unfold List.Plus.zip.f in |- *.
  leibniz
    -> (conversion.into.list.decomposition x1),
    -> (conversion.into.list.decomposition x2)
    in |- *.
  leibniz (List.Law.zipping.f.case.recurrence g (List.Plus.head x1) (List.Plus.head x2) (List.Plus.tail x1) (List.Plus.tail x2)) in |- *.
  ipso (conversion.prepend_list_conversion _ _).
Qed.

End zip. (* List.Plus.Law.conversion.zip *)

(* List.Plus.Law.conversion.zip *)
Theorem zip
  : \forall {A : \Universe} {B : \Universe} (x1 : \List.Plus[A]) (x2 : \List.Plus[B]),
      (List.Plus.zip x1 x2) \into \List[A \Product B]
      = List.zip (x1 \into \List[A]) (x2 \into \List[B]).
Proof.
  intros A B x1 x2.
  unfold List.Plus.zip in |- *.
  leibniz
    -> (conversion.into.list.decomposition x1),
    -> (conversion.into.list.decomposition x2)
    in |- *.
  leibniz (List.Law.zipping.case.recurrence (List.Plus.head x1) (List.Plus.head x2) (List.Plus.tail x1) (List.Plus.tail x2)) in |- *.
  ipso (conversion.prepend_list_conversion _ _).
Qed.

(* List.Plus.Law.conversion.unzip *)
Theorem unzip
  : \forall {A : \Universe} {B : \Universe} (x : \List.Plus[A \Product B]),
      ((\pi_1 (List.Plus.unzip x)) \into \List[A]) \product ((\pi_2 (List.Plus.unzip x)) \into \List[B])
      = List.unzip (x \into \List[A \Product B]).
Proof.
  intros A B x.
  lemma first
    : (\pi_1 (List.Plus.unzip x)) \into \List[A] = \pi_1 (List.unzip (x \into \List[A \Product B])).
  {
    ipso (conversion.map \pi_1 x).
  }
  lemma second
    : (\pi_2 (List.Plus.unzip x)) \into \List[B] = \pi_2 (List.unzip (x \into \List[A \Product B])).
  {
    ipso (conversion.map \pi_2 x).
  }
  leibniz
    -> first,
    -> second
    in |- *.
  quod idem est.
Qed.

(* List.Plus.Law.conversion.set *)
Theorem set
  : \forall {A : \Universe} (i : \Nat0.Fast) (b : A) (x : \List.Plus[A]),
      (List.Plus.set i b x) \into \List[A] = List.set i b (x \into \List[A]).
Proof.
  intros A i b x.
  leibniz (conversion.into.list.decomposition x) in |- *.
  match i with | Zero | Positive p end.
  - leibniz (List.Law.setting.case.base.zero b (List.Plus.head x) (List.Plus.tail x)) in |- *.
    ipso (conversion.prepend_list_conversion b (List.Plus.tail x)).
  - leibniz (List.Law.setting.case.recurrence p b (List.Plus.head x) (List.Plus.tail x)) in |- *.
    ipso (conversion.prepend_list_conversion (List.Plus.head x) _).
Qed.

(* Over a monoid the sum of a non-empty list is the sum of its list. *)
(* List.Plus.Law.conversion.sum *)
Theorem sum
  : \forall {A : \Universe} {I : Add A A A} {zero : A} {M : Monoid (\add) zero}
      (x : \List.Plus[A]),
      List.sum (x \into \List[A]) = List.Plus.sum x.
Proof.
  intros A I zero M x.
  leibniz (conversion.into.list.decomposition x) in |- *.
  match (Monoid.identity (List.Plus.head x)) with | l _ end.
  euclid List.sum (List.Plus.head x :: List.Plus.tail x)%list
    = List.fold.left (\add) (zero \add List.Plus.head x) (List.Plus.tail x)
        per definitionem
    = List.fold.left (\add) (List.Plus.head x) (List.Plus.tail x)
        per l
    = List.Plus.sum x
        per definitionem.
Qed.

(* Over a monoid the product of a non-empty list is the product of its list. *)
(* List.Plus.Law.conversion.product *)
Theorem product
  : \forall {A : \Universe} {I : Mul A A A} {one : A} {M : Monoid (\mul) one}
      (x : \List.Plus[A]),
      List.product (x \into \List[A]) = List.Plus.product x.
Proof.
  intros A I one M x.
  leibniz (conversion.into.list.decomposition x) in |- *.
  match (Monoid.identity (List.Plus.head x)) with | l _ end.
  euclid List.product (List.Plus.head x :: List.Plus.tail x)%list
    = List.fold.left (\mul) (one \mul List.Plus.head x) (List.Plus.tail x)
        per definitionem
    = List.fold.left (\mul) (List.Plus.head x) (List.Plus.tail x)
        per l
    = List.Plus.product x
        per definitionem.
Qed.

(* The list of [insert_list ordering a l] is [List.sorted.insert.under ordering a l]. *)
(* List.Plus.Law.conversion.insert_list_conversion *)
#[local]
Lemma insert_list_conversion
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (a : A) (l : \List[A]),
      (List.Plus.insert_list ordering a l) \into \List[A] = List.sorted.insert.under ordering a l.
Proof.
  intros A ordering a l.
  match l with | Nil | Cons b l' end.
  - quod idem est.
  - leibniz (List.Law.sorted.insertion.under.case.recurrence ordering a b l') in |- *.
    unfold List.Plus.insert_list in |- *.
    match (ordering a b) with | true | false end.
    + euclid (a :: List.Plus.prepend_list b l')%list_plus \into \List[A]
        = (a :: ((List.Plus.prepend_list b l') \into \List[A]))%list
            per conversion.into.list.case.recurrence a (List.Plus.prepend_list b l')
        = (a :: b :: l')%list
            per conversion.prepend_list_conversion b l'.
    + ipso (conversion.prepend_list_conversion b (List.sorted.insert.under ordering a l')).
Qed.

Module sorted. (* List.Plus.Law.conversion.sorted *)

Module insert. (* List.Plus.Law.conversion.sorted.insert *)

(* List.Plus.Law.conversion.sorted.insert.under *)
Theorem under
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (a : A) (x : \List.Plus[A]),
      (List.Plus.sorted.insert.under ordering a x) \into \List[A]
      = List.sorted.insert.under ordering a (x \into \List[A]).
Proof.
  intros A ordering a x.
  ipso (conversion.insert_list_conversion ordering a (x \into \List[A])).
Qed.

End insert. (* List.Plus.Law.conversion.sorted.insert *)

(* List.Plus.Law.conversion.sorted.insert *)
Theorem insert
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (a : A)
      (x : \List.Plus[A]),
      (List.Plus.sorted.insert a x) \into \List[A] = List.sorted.insert a (x \into \List[A]).
Proof.
  intros A E R O a x.
  ipso (conversion.sorted.insert.under (\precedes_or_equal_to) a x).
Qed.

Module merge. (* List.Plus.Law.conversion.sorted.merge *)

(* List.Plus.Law.conversion.sorted.merge.under *)
Theorem under
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (x1 : \List.Plus[A]) (x2 : \List.Plus[A]),
      (List.Plus.sorted.merge.under ordering x1 x2) \into \List[A]
      = List.sorted.merge.under ordering (x1 \into \List[A]) (x2 \into \List[A]).
Proof.
  intros A ordering x1 x2.
  unfold List.Plus.sorted.merge.under in |- *.
  leibniz
    -> (conversion.into.list.decomposition x1),
    -> (conversion.into.list.decomposition x2)
    in |- *.
  leibniz (List.Law.sorted.merging.under.case.recurrence ordering (List.Plus.head x1) (List.Plus.head x2) (List.Plus.tail x1) (List.Plus.tail x2)) in |- *.
  match (ordering (List.Plus.head x1) (List.Plus.head x2)) with | true | false end.
  - ipso (conversion.prepend_list_conversion (List.Plus.head x1) _).
  - ipso (conversion.prepend_list_conversion (List.Plus.head x2) _).
Qed.

End merge. (* List.Plus.Law.conversion.sorted.merge *)

(* List.Plus.Law.conversion.sorted.merge *)
Theorem merge
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x1 : \List.Plus[A]) (x2 : \List.Plus[A]),
      (List.Plus.sorted.merge x1 x2) \into \List[A]
      = List.sorted.merge (x1 \into \List[A]) (x2 \into \List[A]).
Proof.
  intros A E R O x1 x2.
  ipso (conversion.sorted.merge.under (\precedes_or_equal_to) x1 x2).
Qed.

(* List.Plus.Law.conversion.sorted.insert_if_absent *)
Theorem insert_if_absent
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (a : A)
      (x : \List.Plus[A]),
      (List.Plus.sorted.insert_if_absent a x) \into \List[A]
      = List.sorted.insert_if_absent a (x \into \List[A]).
Proof.
  intros A E R O a x.
  unfold List.Plus.sorted.insert_if_absent in |- *.
  leibniz (conversion.into.list.decomposition x) in |- *.
  leibniz (List.Law.sorted.insert_if_absent.case.recurrence a (List.Plus.head x) (List.Plus.tail x)) in |- *.
  match (a <=> List.Plus.head x) with | Less | Equal | Greater end.
  - euclid (a :: x)%list_plus \into \List[A]
      = (a :: (x \into \List[A]))%list
          per conversion.into.list.case.recurrence a x
      = (a :: List.Plus.head x :: List.Plus.tail x)%list
          per conversion.into.list.decomposition x.
  - ipso (conversion.into.list.decomposition x).
  - ipso (conversion.prepend_list_conversion (List.Plus.head x) _).
Qed.

(* List.Plus.Law.conversion.sorted.union *)
Theorem union
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x1 : \List.Plus[A]) (x2 : \List.Plus[A]),
      (List.Plus.sorted.union x1 x2) \into \List[A]
      = List.sorted.union (x1 \into \List[A]) (x2 \into \List[A]).
Proof.
  intros A E R O x1 x2.
  unfold List.Plus.sorted.union in |- *.
  leibniz
    -> (conversion.into.list.decomposition x1),
    -> (conversion.into.list.decomposition x2)
    in |- *.
  leibniz (List.Law.sorted.union.case.recurrence (List.Plus.head x1) (List.Plus.head x2) (List.Plus.tail x1) (List.Plus.tail x2)) in |- *.
  match (List.Plus.head x1 <=> List.Plus.head x2) with | Less | Equal | Greater end.
  - ipso (conversion.prepend_list_conversion (List.Plus.head x1) _).
  - ipso (conversion.prepend_list_conversion (List.Plus.head x1) _).
  - ipso (conversion.prepend_list_conversion (List.Plus.head x2) _).
Qed.

(* List.Plus.Law.conversion.sorted.deduplicate *)
Theorem deduplicate
  : \forall {A : \Universe} {E : Comparable A} (x : \List.Plus[A]),
      (List.Plus.sorted.deduplicate x) \into \List[A]
      = List.sorted.deduplicate (x \into \List[A]).
Proof.
  intros A E x.
  unfold List.Plus.sorted.deduplicate in |- *.
  leibniz (conversion.into.list.decomposition x) in |- *.
  match (List.Law.sorted.deduplication.head (List.Plus.head x) (List.Plus.tail x)) : Exists with
  | introduction u e
  end.
  leibniz e in |- *.
  ipso (conversion.prepend_list_conversion (List.Plus.head x) u).
Qed.

End sorted. (* List.Plus.Law.conversion.sorted *)

Module sort. (* List.Plus.Law.conversion.sort *)

Module insertion. (* List.Plus.Law.conversion.sort.insertion *)

(* List.Plus.Law.conversion.sort.insertion.under *)
Theorem under
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (x : \List.Plus[A]),
      (List.Plus.sort.insertion.under ordering x) \into \List[A]
      = List.sort.insertion.under ordering (x \into \List[A]).
Proof.
  intros A ordering x.
  unfold List.Plus.sort.insertion.under in |- *.
  leibniz (conversion.into.list.decomposition x) in |- *.
  leibniz (List.Law.sorting.insertion.under.case.recurrence ordering (List.Plus.head x) (List.Plus.tail x)) in |- *.
  ipso
    (conversion.insert_list_conversion ordering (List.Plus.head x)
      (List.sort.insertion.under ordering (List.Plus.tail x))).
Qed.

End insertion. (* List.Plus.Law.conversion.sort.insertion *)

(* List.Plus.Law.conversion.sort.insertion *)
Theorem insertion
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Plus[A]),
      (List.Plus.sort.insertion x) \into \List[A] = List.sort.insertion (x \into \List[A]).
Proof.
  intros A E R O x.
  ipso (conversion.sort.insertion.under (\precedes_or_equal_to) x).
Qed.

Module merge. (* List.Plus.Law.conversion.sort.merge *)

(* List.Plus.Law.conversion.sort.merge.under *)
Theorem under
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (x : \List.Plus[A]),
      (List.Plus.sort.merge.under ordering x) \into \List[A]
      = List.sort.merge.under ordering (x \into \List[A]).
Proof.
  intros A ordering x.
  unfold List.Plus.sort.merge.under in |- *.
  lemma member
    : List.Proposition.BelongsTo (List.Plus.head x)
        (List.sort.merge.under ordering (x \into \List[A])).
  {
    lemma facto : List.Proposition.BelongsTo (List.Plus.head x) (x \into \List[A]).
    {
      leibniz (conversion.into.list.decomposition x) in |- *.
      leibniz (List.Law.membership.case.recurrence (List.Plus.head x) (List.Plus.head x) (List.Plus.tail x)) in |- *.
      ipso ((refl (List.Plus.head x)) \disj _).
    }
    ipso
      (List.Law.sorting.merge.under.backward.preservation.membership ordering (List.Plus.head x)
        (x \into \List[A]) facto).
  }
  match (List.sort.merge.under ordering (x \into \List[A])) with | Nil | Cons b l end.
  - ex member quodlibet.
  - ipso (conversion.prepend_list_conversion b l).
Qed.

End merge. (* List.Plus.Law.conversion.sort.merge *)

(* List.Plus.Law.conversion.sort.merge *)
Theorem merge
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Plus[A]),
      (List.Plus.sort.merge x) \into \List[A] = List.sort.merge (x \into \List[A]).
Proof.
  intros A E R O x.
  ipso (conversion.sort.merge.under (\precedes_or_equal_to) x).
Qed.

End sort. (* List.Plus.Law.conversion.sort *)

Module distinct. (* List.Plus.Law.conversion.distinct *)

(* List.Plus.Law.conversion.distinct.insert *)
Theorem insert
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (a : A)
      (x : \List.Plus[A]),
      (List.Plus.distinct.insert a x) \into \List[A] = List.distinct.insert a (x \into \List[A]).
Proof.
  intros A R D a x.
  unfold List.Plus.distinct.insert, List.distinct.insert in |- *.
  match (List.test.any (\fun (b : A) . a == b) (x \into \List[A])) with | true | false end.
  - quod idem est.
  - ipso (conversion.into.list.case.recurrence a x).
Qed.

End distinct. (* List.Plus.Law.conversion.distinct *)

End conversion. (* List.Plus.Law.conversion *)

Module bounded. (* List.Plus.Law.bounded *)

(* List.Plus.Law.bounded.reflection *)
Theorem reflection
  : \forall {A : \Universe} (n : \Nat0.Fast) (x : \List.Plus[A]),
      List.Plus.test.bounded n x = true \Biconditional Proposition.Bounded (n \into \Nat0) x.
Proof.
  intros A n x.
  ipso (List.Law.bounded.reflection n (x \into \List[A])).
Qed.

End bounded. (* List.Plus.Law.bounded *)

Module quantification. (* List.Plus.Law.quantification *)

Module all. (* List.Plus.Law.quantification.all *)

(* List.Plus.Law.quantification.all.reflection *)
Theorem reflection
  : \forall {A : \Universe} (p : A -> \Bool) (x : \List.Plus[A]),
      List.Plus.test.all p x = true
      \Biconditional Proposition.All (\fun (a : A) . p a = true) x.
Proof.
  intros A p x.
  ipso (List.Law.quantification.all.reflection p (x \into \List[A])).
Qed.

End all. (* List.Plus.Law.quantification.all *)

Module any. (* List.Plus.Law.quantification.any *)

(* List.Plus.Law.quantification.any.reflection *)
Theorem reflection
  : \forall {A : \Universe} (p : A -> \Bool) (x : \List.Plus[A]),
      List.Plus.test.any p x = true
      \Biconditional Proposition.Any (\fun (a : A) . p a = true) x.
Proof.
  intros A p x.
  ipso (List.Law.quantification.any.reflection p (x \into \List[A])).
Qed.

End any. (* List.Plus.Law.quantification.any *)

End quantification. (* List.Plus.Law.quantification *)

Module sortedness. (* List.Plus.Law.sortedness *)

Module under. (* List.Plus.Law.sortedness.under *)

(* List.Plus.Law.sortedness.under.reflection *)
Theorem reflection
  : \forall {A : \Universe} {ordering : A -> A -> \Bool},
      (\forall (a : A) (b : A) (c : A),
          ordering a b = true -> ordering b c = true -> ordering a c = true) ->
      \forall (x : \List.Plus[A]),
        List.Plus.test.sorted.under ordering x = true
        \Biconditional Proposition.Sorted (\fun (a : A) (b : A) . ordering a b = true) x.
Proof.
  intros A ordering transitive x.
  ipso (List.Law.sortedness.under.reflection transitive (x \into \List[A])).
Qed.

End under. (* List.Plus.Law.sortedness.under *)

(* List.Plus.Law.sortedness.reflection *)
Theorem reflection
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Plus[A]),
      List.Plus.test.sorted x = true \Biconditional Proposition.Sorted (Closure.Reflexive R) x.
Proof.
  intros A E R O x.
  ipso (List.Law.sortedness.reflection (x \into \List[A])).
Qed.

End sortedness. (* List.Plus.Law.sortedness *)

Module order. (* List.Plus.Law.order *)

Module strict. (* List.Plus.Law.order.strict *)

(* List.Plus.Law.order.strict.reflection *)
Theorem reflection
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Plus[A]) (y : \List.Plus[A]),
      precedes x y = true \Biconditional Proposition.Precedes R x y.
Proof.
  intros A E R O x y.
  unfold precedes, Proposition.Precedes in |- *.
  ipso (List.Law.order.strict.reflection (x \into \List[A]) (y \into \List[A])).
Qed.

(* List.Plus.Law.order.strict.irreflexivity *)
Theorem irreflexivity
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Plus[A]),
      \neg (Proposition.Precedes R x x).
Proof.
  intros A E R O x.
  unfold Proposition.Precedes in |- *.
  ipso (List.Law.order.strict.irreflexivity (x \into \List[A])).
Qed.

(* List.Plus.Law.order.strict.transitivity *)
Theorem transitivity
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Plus[A]) (y : \List.Plus[A]) (z : \List.Plus[A]),
      Proposition.Precedes R x y -> Proposition.Precedes R y z -> Proposition.Precedes R x z.
Proof.
  intros A E R O x y z.
  unfold Proposition.Precedes in |- *.
  let proof facto
    := List.Law.order.strict.transitivity
        (x \into \List[A]) (y \into \List[A]) (z \into \List[A]).
  ipso facto.
Qed.

(* List.Plus.Law.order.strict.trichotomy *)
Theorem trichotomy
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Plus[A]) (y : \List.Plus[A]),
      Proposition.Precedes R x y \Disjunction x = y \Disjunction Proposition.Precedes R y x.
Proof.
  intros A E R O x y.
  unfold Proposition.Precedes in |- *.
  let proof t := List.Law.order.strict.trichotomy (x \into \List[A]) (y \into \List[A]).
  match t : Disjunction with | introduction_left l | introduction_right rest end.
  - disj l, _.
  - match rest : Disjunction with | introduction_left e | introduction_right g end.
    + ipso (_ \disj ((conversion.injectivity x y e) \disj _)).
    + ipso (_ \disj (_ \disj g)).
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
  - extro y.
    match x with | Singleton a | Cons a (x' by IH) end by Plus.induction.
    + intros y e.
      match y with | b | b y' end; try? [quod est absurdum].
      simpl e.
      let proof ra
        : (a == b) = true \Biconditional a = b
        := Setoid.Decidable.reflection a b.
      leibniz (modus aequans ra, e) in |- *.
      quod idem est.
    + intros y e.
      match y with | b | b y' end; try? [quod est absurdum].
      simpl e.
      modus aequans (Bool.Law.and.truth.specification _ _), e |- s.
      match s with | ea er end.
      let proof ra
        : (a == b) = true \Biconditional a = b
        := Setoid.Decidable.reflection a b.
      leibniz
        -> (modus aequans ra, ea),
        -> (IH y' er)
        in |- *.
      quod idem est.
  - intro e.
    leibniz (symm e) in |- *.
    rm e.
    match x with | Singleton a | Cons a (x' by IH) end by Plus.induction.
    + let proof ra
        : (a == a) = true \Biconditional a = a
        := Setoid.Decidable.reflection a a.
      ipso (modus aequans ra, (Identity.reflexivity a)).
    + let proof ra
        : (a == a) = true \Biconditional a = a
        := Setoid.Decidable.reflection a a.
      let proof ta := modus aequans ra, (Identity.reflexivity a).
      let proof parts := ta \conj IH.
      modus aequans
        (Bool.Law.and.truth.specification
          (a == a) (equal_to (==) x' x')),
        parts |- whole.
      ipso whole.
Qed.

End equality. (* List.Plus.Law.equality *)

Module iteration. (* List.Plus.Law.iteration *)

(* List.Plus.Law.iteration.specification *)
Theorem specification
  : \forall {A : \Universe} (x : \List.Plus[A]),
      List.collect (Iterable.seed x) = x \into \List[A].
Proof.
  intros A x.
  ipso (List.Law.collecting.identity (x \into \List[A])).
Qed.

End iteration. (* List.Plus.Law.iteration *)

End Law3. (* List.Plus.Law *)
Import Law3.

Module Law := Law1 <+ Law2 <+ Law3. (* List.Plus.Law *)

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
      Ordered (Proposition.Precedes R) :=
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
Existing Instance List.Plus.List_Plus_membership.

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

