(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Commutative.
From Principia Require Import Algebra.Monoid.
From Principia Require Import Algebra.Projection.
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
From Principia Require Import Types.Typeclass.Applicative.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Emptiable.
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

(* A list of exactly [n] elements, all of type [A]: empty where [n] is [0],
 * else an element in front of a list of one fewer. [n] is the same in every
 * constructor's result, so that a list of a given length is taken apart
 * without solving for its length.
 *)
(* List.Fixed.T *)
Inductive T | (n : \Nat0) (A : \Universe) : \Universe :=
  | Nil  : Nat0.Proposition.Zero n -> T n A
  | Cons : Nat0.Proposition.Positive n -> A -> T (Nat0.decrement.saturating n) A -> T n A.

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
      (\forall (n : \Nat0) (A : \Universe) (e : Nat0.Proposition.Zero n), P n A (Nil e)) ->
      (\forall (n : \Nat0) (A : \Universe) (c : Nat0.Proposition.Positive n) (a : A)
         (x : \List.Fixed[Nat0.decrement.saturating n, A]),
         P (Nat0.decrement.saturating n) A x -> P n A (Cons c a x)) ->
      \forall (n : \Nat0) (A : \Universe) (x : \List.Fixed[n, A]), P n A x
  := \fun (P : \forall (n : \Nat0) (A : \Universe), \List.Fixed[n, A] -> \Prop)
      (base : \forall (n : \Nat0) (A : \Universe) (e : Nat0.Proposition.Zero n), P n A (Nil e))
      (step : \forall (n : \Nat0) (A : \Universe) (c : Nat0.Proposition.Positive n) (a : A)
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
        go x' (k \compose Cons c (f a))
    end)
    n x (\identity).

#[global]
Arguments map : simpl never.

Module repeat. (* List.Fixed.repeat *)

(* List.Fixed.repeat.nat *)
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
          go j' (c \compose Cons \verum a)
    end)
    k (\identity).

#[global]
Arguments nat : simpl never.

End repeat. (* List.Fixed.repeat *)

(* [n] copies of [a]. *)
(* List.Fixed.repeat *)
(* [\forall (n : \Nat0) {A : \Universe}, A -> \List.Fixed[n, A]] *)
Definition repeat
  : \forall (n : \Nat0) {A : \Universe}, A -> \List.Fixed[n, A]
  := \fun (n : \Nat0) {A : \Universe} (a : A) .
      match n return \List.Fixed[n, A] with
      | Nat0.Zero       => Nil \verum
      | Nat0.Positive k => repeat.nat k a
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
              (k \compose Cons c (f a))
        end
    end)
    n fs x (\identity).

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
            | Cons _ a x' => go x' (k \compose (::)%list a)
            end)
            n x (\identity) |}).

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
                        (c \compose (\map) (Cons (n := Nat0.Positive j) \verum a))
                  end
            end k)
            n l (\identity) |}).

(* List.Fixed.get *)
(* [\forall {n : \Nat0} {A : \Universe}, \Nat0.Fast -> \List.Fixed[n, A] -> Option A] *)
Definition get := \fun {n : \Nat0} {A : \Universe} (i : \Nat0.Fast) (x : \List.Fixed[n, A]) .
  List.get i (x \into \List[A]).

(* List.Fixed.equal_to *)
(* [\forall {n : \Nat0} {A : \Universe}, (A -> A -> \Bool) -> \List.Fixed[n, A] -> \List.Fixed[n, A]
 *   -> \Bool]
 *)
Definition equal_to
  := \fun {n : \Nat0} {A : \Universe} (tester : A -> A -> \Bool) (x : \List.Fixed[n, A])
                        (y : \List.Fixed[n, A]) .
  List.equal_to tester (x \into \List[A]) (y \into \List[A]).

Module Proposition. (* List.Fixed.Proposition *)

(* [x] comes before [y] when its elements come before those of [y] lexicographically. *)
(* List.Fixed.Proposition.Precedes *)
(* [\forall {n : \Nat0} {A : \Universe},
 *    (A -> A -> \Prop) -> \List.Fixed[n, A] -> \List.Fixed[n, A] -> \Prop]
 *)
Definition Precedes
  := \fun {n : \Nat0} {A : \Universe} (R : A -> A -> \Prop) (x : \List.Fixed[n, A])
      (y : \List.Fixed[n, A]) .
  List.Proposition.Precedes R (x \into \List[A]) (y \into \List[A]).

(* [a] is an element of [x], read on the list of its elements. *)
(* List.Fixed.Proposition.BelongsTo *)
(* [\forall {n : \Nat0} {A : \Universe}, A -> \List.Fixed[n, A] -> \Prop] *)
Definition BelongsTo :=
  \fun {n : \Nat0} {A : \Universe} (a : A) (x : \List.Fixed[n, A]) .
    List.Proposition.BelongsTo a (x \into \List[A]).

#[global]
Arguments BelongsTo : simpl never.

(* Some element of [x] has the property [P]. *)
(* List.Fixed.Proposition.Any *)
(* [\forall {n : \Nat0} {A : \Universe}, (A -> \Prop) -> \List.Fixed[n, A] -> \Prop] *)
Definition Any := \fun {n : \Nat0} {A : \Universe} (P : A -> \Prop) (x : \List.Fixed[n, A]) .
  List.Proposition.Any P (x \into \List[A]).

(* Every element of [x] has the property [P]. *)
(* List.Fixed.Proposition.All *)
(* [\forall {n : \Nat0} {A : \Universe}, (A -> \Prop) -> \List.Fixed[n, A] -> \Prop] *)
Definition All := \fun {n : \Nat0} {A : \Universe} (P : A -> \Prop) (x : \List.Fixed[n, A]) .
  List.Proposition.All P (x \into \List[A]).

(* Every element of [x] stands in [R] to each element after it. *)
(* List.Fixed.Proposition.Sorted *)
(* [\forall {n : \Nat0} {A : \Universe}, (A -> A -> \Prop) -> \List.Fixed[n, A] -> \Prop] *)
Definition Sorted := \fun {n : \Nat0} {A : \Universe} (R : A -> A -> \Prop) (x : \List.Fixed[n, A]) .
  List.Proposition.Sorted R (x \into \List[A]).

End Proposition. (* List.Fixed.Proposition *)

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
      (absorber : A -> S -> S) .
    (List.hash.absorb absorber \compose (\into \List[A]) : \List.Fixed[n, A] -> S -> S).

End hash. (* List.Fixed.hash *)

(* Whether [a] is an element of [x], read on the list of its elements. *)
(* List.Fixed.belongs_to *)
(* [\forall {n : \Nat0} {A : \Universe} {C : Comparable A}, A -> \List.Fixed[n, A] -> \Bool] *)
Definition belongs_to
  := \fun {n : \Nat0} {A : \Universe} {C : Comparable A} (a : A) (x : \List.Fixed[n, A]) .
  (a \belongs_to (x \into \List[A])).

#[export]
Instance List_Fixed_membership
  : \forall {n : \Nat0} {A : \Universe} {C : Comparable A}, Membership \List.Fixed[n, A] A :=
  \fun (n : \Nat0) (A : \Universe) (C : Comparable A) .
    ({| Membership.belongs_to := @belongs_to n A C |}).

(* A list of a fixed length walks as the list it converts into. *)
#[export]
Instance List_Fixed_iterable
  : \forall {n : \Nat0} {A : \Universe}, Iterable \List.Fixed[n, A] A :=
  \fun (n : \Nat0) (A : \Universe) .
    ({| Iterable.State := \List[A]
      ; Iterable.seed := \fun (x : \List.Fixed[n, A]) . x \into \List[A]
      ; Iterable.iterator :=
          {| Iterator.curr := \fun (l : \List[A]) . List.head l
           ; Iterator.next := \fun (l : \List[A]) . List.pop l
           ; Iterator.wf   := List.wf |} |}).

(* [x] with the element at place [i] made [b]; past the end, [x] itself. The
 * place [i] is counted down by one at each element passed.
 *)
(* List.Fixed.set *)
(* [\forall {n : \Nat0} {A : \Universe}, \Nat0.Fast -> A -> \List.Fixed[n, A] -> \List.Fixed[n, A]] *)
Definition set := \fun {n : \Nat0} {A : \Universe} (i : \Nat0.Fast) (b : A) (x : \List.Fixed[n, A]) .
  (fix go {m : \Nat0} (i : \Nat0.Fast) (x : \List.Fixed[m, A])
    (k : \List.Fixed[m, A] -> \List.Fixed[n, A]) {struct x} : \List.Fixed[n, A] :=
    match x with
    | Nil e       => k (Nil e)
    | Cons c a x' =>
        match i with
        | Nat0.Fast.Zero       => k (Cons c b x')
        | Nat0.Fast.Positive _ =>
            go (Nat0.Fast.sub.saturating i 1) x'
              (k \compose Cons c a)
        end
    end)
    n i x (\identity).

#[global]
Arguments set : simpl never.

(* [x] with its elements replaced, from the first, by those of [l], as far as
 * [l] goes: the length stays that of [x].
 *)
(* List.Fixed.refill *)
(* [\forall {n : \Nat0} {A : \Universe}, \List.Fixed[n, A] -> \List[A] -> \List.Fixed[n, A]] *)
#[local]
Definition refill := \fun {n : \Nat0} {A : \Universe} (x : \List.Fixed[n, A]) (l : \List[A]) .
  (fix go {m : \Nat0} (x : \List.Fixed[m, A]) (l : \List[A])
    (k : \List.Fixed[m, A] -> \List.Fixed[n, A]) {struct x} : \List.Fixed[n, A] :=
    match x with
    | Nil e       => k (Nil e)
    | Cons c a x' =>
        match l with
        | []      => k (Cons c a x')
        | b :: l' => go x' l' (k \compose Cons c b)
        end
    end)
    n x l (\identity).

#[global]
Arguments refill : simpl never.

(* The elements of [x] in the opposite order. *)
(* List.Fixed.reverse *)
(* [\forall {n : \Nat0} {A : \Universe}, \List.Fixed[n, A] -> \List.Fixed[n, A]] *)
Definition reverse := \fun {n : \Nat0} {A : \Universe} (x : \List.Fixed[n, A]) .
  refill x (List.reverse (x \into \List[A])).

Module zip. (* List.Fixed.zip *)

(* [f] applied to the elements of [x1] and [x2] place by place. *)
(* List.Fixed.zip.f *)
(* [\forall {n : \Nat0} {A : \Universe} {B : \Universe} {C : \Universe},
 *    (A -> B -> C) -> \List.Fixed[n, A] -> \List.Fixed[n, B] -> \List.Fixed[n, C]]
 *)
Definition f
  := \fun {n : \Nat0} {A : \Universe} {B : \Universe} {C : \Universe} (f : A -> B -> C)
      (x1 : \List.Fixed[n, A]) (x2 : \List.Fixed[n, B]) .
  ap (map f x1) x2.

End zip. (* List.Fixed.zip *)

(* The elements of [x1] and [x2] paired place by place. *)
(* List.Fixed.zip *)
(* [\forall {n : \Nat0} {A : \Universe} {B : \Universe},
 *    \List.Fixed[n, A] -> \List.Fixed[n, B] -> \List.Fixed[n, A \Product B]]
 *)
Definition zip
  := \fun {n : \Nat0} {A : \Universe} {B : \Universe} (x1 : \List.Fixed[n, A])
      (x2 : \List.Fixed[n, B]) .
  zip.f (\product) x1 x2.

(* The first components of the pairs of [x], and their second components. *)
(* List.Fixed.unzip *)
(* [\forall {n : \Nat0} {A : \Universe} {B : \Universe},
 *    \List.Fixed[n, A \Product B] -> \List.Fixed[n, A] \Product \List.Fixed[n, B]]
 *)
Definition unzip
  := \fun {n : \Nat0} {A : \Universe} {B : \Universe} (x : \List.Fixed[n, A \Product B]) .
  ((map \pi_1 x) \product (map \pi_2 x)).

Module fold. (* List.Fixed.fold *)

(* [f] applied from the left, starting at [z]. *)
(* List.Fixed.fold.left *)
(* [\forall {n : \Nat0} {A : \Universe} {B : \Universe},
 *    (B -> A -> B) -> B -> \List.Fixed[n, A] -> B]
 *)
Definition left
  := \fun {n : \Nat0} {A : \Universe} {B : \Universe} (f : B -> A -> B) (z : B)
      (x : \List.Fixed[n, A]) .
  List.fold.left f z (x \into \List[A]).

(* [f] applied from the right, ending at [z]. *)
(* List.Fixed.fold.right *)
(* [\forall {n : \Nat0} {A : \Universe} {B : \Universe},
 *    (A -> B -> B) -> B -> \List.Fixed[n, A] -> B]
 *)
Definition right
  := \fun {n : \Nat0} {A : \Universe} {B : \Universe} (f : A -> B -> B) (z : B)
      (x : \List.Fixed[n, A]) .
  List.fold.right f z (x \into \List[A]).

Module left. (* List.Fixed.fold.left *)

(* [g] applied to each element, the results combined by [plus] from the left, starting at [z]. *)
(* List.Fixed.fold.left.map *)
(* [\forall {n : \Nat0} {A : \Universe} {B : \Universe},
 *    (B -> B -> B) -> B -> (A -> B) -> \List.Fixed[n, A] -> B]
 *)
Definition map
  := \fun {n : \Nat0} {A : \Universe} {B : \Universe} (plus : B -> B -> B) (z : B) (g : A -> B)
      (x : \List.Fixed[n, A]) .
  List.fold.left.map plus z g (x \into \List[A]).

End left. (* List.Fixed.fold.left *)

End fold. (* List.Fixed.fold *)

(* How many elements of [x] [p] answers [true] on. *)
(* List.Fixed.count *)
(* [\forall {n : \Nat0} {A : \Universe}, (A -> \Bool) -> \List.Fixed[n, A] -> \Nat0.Fast] *)
Definition count := \fun {n : \Nat0} {A : \Universe} (p : A -> \Bool) (x : \List.Fixed[n, A]) .
  List.count p (x \into \List[A]).

(* The sum of the elements of [x], from the identity [zero] of [\add]. *)
(* List.Fixed.sum *)
(* [\forall {n : \Nat0} {A : \Universe} {I : Add A A A} {zero : A},
 *    Monoid (\add) zero -> \List.Fixed[n, A] -> A]
 *)
Definition sum
  := \fun {n : \Nat0} {A : \Universe} {I : Add A A A} {zero : A} {M : Monoid (\add) zero}
      (x : \List.Fixed[n, A]) .
  List.sum (x \into \List[A]).

(* The product of the elements of [x], from the identity [one] of [\mul]. *)
(* List.Fixed.product *)
(* [\forall {n : \Nat0} {A : \Universe} {I : Mul A A A} {one : A},
 *    Monoid (\mul) one -> \List.Fixed[n, A] -> A]
 *)
Definition product
  := \fun {n : \Nat0} {A : \Universe} {I : Mul A A A} {one : A} {M : Monoid (\mul) one}
      (x : \List.Fixed[n, A]) .
  List.product (x \into \List[A]).

Module get. (* List.Fixed.get *)

Module maximum. (* List.Fixed.get.maximum *)

(* The greatest element of [x] under [ordering], [None] at the length [0]. *)
(* List.Fixed.get.maximum.under *)
(* [\forall {n : \Nat0} {A : \Universe}, (A -> A -> \Bool) -> \List.Fixed[n, A] -> Option A] *)
Definition under
  := \fun {n : \Nat0} {A : \Universe} (ordering : A -> A -> \Bool) (x : \List.Fixed[n, A]) .
  List.get.maximum.under ordering (x \into \List[A]).

End maximum. (* List.Fixed.get.maximum *)

(* The greatest element of [x] by the order of the elements, [None] at the length [0]. *)
(* List.Fixed.get.maximum *)
(* [\forall {n : \Nat0} {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> \List.Fixed[n, A] -> Option A]
 *)
Definition maximum
  := \fun {n : \Nat0} {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Fixed[n, A]) .
  List.get.maximum (x \into \List[A]).

Module minimum. (* List.Fixed.get.minimum *)

(* The least element of [x] under [ordering], [None] at the length [0]. *)
(* List.Fixed.get.minimum.under *)
(* [\forall {n : \Nat0} {A : \Universe}, (A -> A -> \Bool) -> \List.Fixed[n, A] -> Option A] *)
Definition under
  := \fun {n : \Nat0} {A : \Universe} (ordering : A -> A -> \Bool) (x : \List.Fixed[n, A]) .
  List.get.minimum.under ordering (x \into \List[A]).

End minimum. (* List.Fixed.get.minimum *)

(* The least element of [x] by the order of the elements, [None] at the length [0]. *)
(* List.Fixed.get.minimum *)
(* [\forall {n : \Nat0} {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> \List.Fixed[n, A] -> Option A]
 *)
Definition minimum
  := \fun {n : \Nat0} {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Fixed[n, A]) .
  List.get.minimum (x \into \List[A]).

End get. (* List.Fixed.get *)

Module sort. (* List.Fixed.sort *)

Module insertion. (* List.Fixed.sort.insertion *)

(* The elements of [x], in any order, put in order by insertion sort under [ordering]. *)
(* List.Fixed.sort.insertion.under *)
(* [\forall {n : \Nat0} {A : \Universe}, (A -> A -> \Bool) -> \List.Fixed[n, A] -> \List.Fixed[n, A]] *)
Definition under
  := \fun {n : \Nat0} {A : \Universe} (ordering : A -> A -> \Bool) (x : \List.Fixed[n, A]) .
  refill x (List.sort.insertion.under ordering (x \into \List[A])).

End insertion. (* List.Fixed.sort.insertion *)

(* The elements of [x] put in order by insertion sort, by the order of the elements. *)
(* List.Fixed.sort.insertion *)
(* [\forall {n : \Nat0} {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> \List.Fixed[n, A] -> \List.Fixed[n, A]]
 *)
Definition insertion
  := \fun {n : \Nat0} {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Fixed[n, A]) .
  sort.insertion.under (\precedes_or_equal_to) x.

Module merge. (* List.Fixed.sort.merge *)

(* The elements of [x], in any order, put in order by merge sort under [ordering]. *)
(* List.Fixed.sort.merge.under *)
(* [\forall {n : \Nat0} {A : \Universe}, (A -> A -> \Bool) -> \List.Fixed[n, A] -> \List.Fixed[n, A]] *)
Definition under
  := \fun {n : \Nat0} {A : \Universe} (ordering : A -> A -> \Bool) (x : \List.Fixed[n, A]) .
  refill x (List.sort.merge.under ordering (x \into \List[A])).

End merge. (* List.Fixed.sort.merge *)

(* The elements of [x] put in order by merge sort, by the order of the elements. *)
(* List.Fixed.sort.merge *)
(* [\forall {n : \Nat0} {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> \List.Fixed[n, A] -> \List.Fixed[n, A]]
 *)
Definition merge
  := \fun {n : \Nat0} {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Fixed[n, A]) .
  sort.merge.under (\precedes_or_equal_to) x.

End sort. (* List.Fixed.sort *)

Module precedes. (* List.Fixed.precedes *)

(* Whether [x1] precedes [x2] lexicographically under [ordering], read on the lists of their
 * elements.
 *)
(* List.Fixed.precedes.under *)
(* [\forall {n : \Nat0} {A : \Universe},
 *    (A -> A -> \Bool) -> \List.Fixed[n, A] -> \List.Fixed[n, A] -> \Bool]
 *)
Definition under
  := \fun {n : \Nat0} {A : \Universe} (ordering : A -> A -> \Bool) (x1 : \List.Fixed[n, A])
      (x2 : \List.Fixed[n, A]) .
  List.precedes.under ordering (x1 \into \List[A]) (x2 \into \List[A]).

End precedes. (* List.Fixed.precedes *)

Module test. (* List.Fixed.test *)

(* Whether some element of [x] passes [p]. *)
(* List.Fixed.test.any *)
(* [\forall {n : \Nat0} {A : \Universe}, (A -> \Bool) -> \List.Fixed[n, A] -> \Bool] *)
Definition any := \fun {n : \Nat0} {A : \Universe} (p : A -> \Bool) (x : \List.Fixed[n, A]) .
  List.test.any p (x \into \List[A]).

(* Whether every element of [x] passes [p]. *)
(* List.Fixed.test.all *)
(* [\forall {n : \Nat0} {A : \Universe}, (A -> \Bool) -> \List.Fixed[n, A] -> \Bool] *)
Definition all := \fun {n : \Nat0} {A : \Universe} (p : A -> \Bool) (x : \List.Fixed[n, A]) .
  List.test.all p (x \into \List[A]).

(* Whether no two elements of [x] are related by the equivalence that [==] decides. *)
(* List.Fixed.test.distinct *)
(* [\forall {n : \Nat0} {A : \Universe} {R : A -> A -> \Prop},
 *    \Setoid.Decidable R -> \List.Fixed[n, A] -> \Bool]
 *)
Definition distinct
  := \fun {n : \Nat0} {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R}
      (x : \List.Fixed[n, A]) .
  List.test.distinct (x \into \List[A]).

Module sorted. (* List.Fixed.test.sorted *)

(* Whether each element of [x] passes [ordering] with the element after it. *)
(* List.Fixed.test.sorted.under *)
(* [\forall {n : \Nat0} {A : \Universe}, (A -> A -> \Bool) -> \List.Fixed[n, A] -> \Bool] *)
Definition under
  := \fun {n : \Nat0} {A : \Universe} (ordering : A -> A -> \Bool) (x : \List.Fixed[n, A]) .
  List.test.sorted.under ordering (x \into \List[A]).

End sorted. (* List.Fixed.test.sorted *)

(* Whether no element of [x] precedes the element before it, by the order of the elements. *)
(* List.Fixed.test.sorted *)
(* [\forall {n : \Nat0} {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> \List.Fixed[n, A] -> \Bool]
 *)
Definition sorted
  := \fun {n : \Nat0} {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Fixed[n, A]) .
  List.test.sorted (x \into \List[A]).

End test. (* List.Fixed.test *)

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
            go x' (k \compose Cons c (f a))
        end)
        m x k
      = k (map f x).
Proof.
  intros m A B f x.
  match x with | m' E e | m' E c a (x' by IH) end by List.Fixed.induction;
    intros n k; try? [quod idem est].
  ipso (trans (IH _ _ _), (symm (congru k, (IH _ _ _)))).
Qed.

Module case. (* List.Fixed.Law.mapping.case *)

(* List.Fixed.Law.mapping.case.base *)
Theorem base
  : \forall {n : \Nat0} {A : \Universe} {B : \Universe} (f : A -> B) (e : Nat0.Proposition.Zero n),
      map f (Nil (A := A) e) = Nil e.
Proof.
  intros n A B f e.
  quod idem est.
Qed.

(* List.Fixed.Law.mapping.case.recurrence *)
Theorem recurrence
  : \forall {n : \Nat0} {A : \Universe} {B : \Universe} (f : A -> B) (c : Nat0.Proposition.Positive n) (a : A)
      (x : \List.Fixed[Nat0.decrement.saturating n, A]),
      map f (Cons c a x) = Cons c (f a) (map f x).
Proof.
  intros n A B f c a x.
  ipso (mapping1.loop f x _ _).
Qed.

End case. (* List.Fixed.Law.mapping.case *)

End mapping1. (* List.Fixed.Law.mapping *)

Module conversion1. (* List.Fixed.Law.conversion *)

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
        | Cons _ a x' => go x' (k \compose (::)%list a)
        end)
        m x k
      = k (x \into \List[A]).
Proof.
  intros m A x.
  match x with | m' E e | m' E c a (x' by IH) end by List.Fixed.induction;
    intro k; try? [quod idem est].
  ipso (trans (IH _), (symm (congru k, (IH _)))).
Qed.

Module case. (* List.Fixed.Law.conversion.into.list.case *)

(* List.Fixed.Law.conversion.into.list.case.base *)
Theorem base
  : \forall {n : \Nat0} {A : \Universe} (e : Nat0.Proposition.Zero n), Nil (A := A) e \into \List[A] = [].
Proof.
  intros n A e.
  quod idem est.
Qed.

(* List.Fixed.Law.conversion.into.list.case.recurrence *)
Theorem recurrence
  : \forall {n : \Nat0} {A : \Universe} (c : Nat0.Proposition.Positive n) (a : A)
      (x : \List.Fixed[Nat0.decrement.saturating n, A]),
      Cons c a x \into \List[A] = a :: (x \into \List[A]).
Proof.
  intros n A c a x.
  ipso (conversion1.into.list.loop x _).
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
                    (c \compose (\map) (Cons (n := Nat0.Positive j) \verum a))
              end
        end k)
        m l k
      = k (l \into Option \List.Fixed[m, A]).
Proof.
  intros A l.
  match l with | Nil | Cons a (l' by IH) end by List.induction;
    intros m n k; match m with | | j end; try? [quod idem est].
  ipso (trans (IH _ _ _), (symm (congru k, (IH _ _ _)))).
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
  ipso (conversion1.from.list.loop l _ _ _).
Qed.

End case. (* List.Fixed.Law.conversion.from.list.case *)

End list. (* List.Fixed.Law.conversion.from.list *)

End from. (* List.Fixed.Law.conversion.from *)

Module list. (* List.Fixed.Law.conversion.list *)

(* List.Fixed.Law.conversion.list.retraction *)
Theorem retraction
  : \forall {n : \Nat0} {A : \Universe} (x : \List.Fixed[n, A]),
      x \into \List[A] \into Option \List.Fixed[n, A] = Some x.
Proof.
  intros n A x.
  match x with | m B e | m B c a (x' by IH) end by List.Fixed.induction.
  - match m with | | k end.
    + match e with | end.
      quod idem est.
    + match e with end.
  - match m with | | k end.
    + match c with end.
    + match c with | end.
      euclid ((Cons (n := Nat0.Positive k) \verum a x') \into \List[B])
          \into Option \List.Fixed[Nat0.Positive k, B]
        = (a :: (x' \into \List[B])) \into Option \List.Fixed[Nat0.Positive k, B]
          per conversion1.into.list.case.recurrence (n := Nat0.Positive k) \verum a x'
        = (Cons (n := Nat0.Positive k) \verum a)
            \map ((x' \into \List[B])
                    \into Option \List.Fixed[Nat0.decrement.saturating (Nat0.Positive k), B])
          per conversion1.from.list.case.recurrence k a (x' \into \List[B])
        = (Cons (n := Nat0.Positive k) \verum a) \map (Some x')
          per IH
        = Some (Cons (n := Nat0.Positive k) \verum a x')
          per definitionem.
Qed.

(* List.Fixed.Law.conversion.list.length *)
Theorem length
  : \forall {n : \Nat0} {A : \Universe} (x : \List.Fixed[n, A]),
      \cardinality (x \into \List[A]) = n \into \Nat0.Fast.
Proof.
  intros n A x.
  match x with | m B e | m B c a (x' by IH) end by List.Fixed.induction.
  - match m with | | k end.
    + quod idem est.
    + match e with end.
  - leibniz (conversion1.into.list.case.recurrence c a x') in |- *.
    match m with | | k end.
    + match c with end.
    + match k with | | k' end.
      * ipso (trans (List.Law.length.case.recurrence a (x' \into \List[B])), (congru (\increment), IH)).
      * ipso (trans (List.Law.length.case.recurrence a (x' \into \List[B])), (congru (\increment), IH)).
Qed.

(* List.Fixed.Law.conversion.list.injectivity *)
Theorem injectivity
  : \forall {n : \Nat0} {A : \Universe} (x : \List.Fixed[n, A]) (y : \List.Fixed[n, A]),
      x \into \List[A] = y \into \List[A] -> x = y.
Proof.
  intros n A x y e.
  let proof hx := conversion1.list.retraction x.
  let proof hy := conversion1.list.retraction y.
  leibniz e in hx.
  leibniz hy in hx.
  ipso (Option.Law.some.injectivity hx).
Qed.


(* List.Fixed.Law.conversion.list.naturality *)
Theorem naturality
  : \forall {n : \Nat0} {A : \Universe} {B : \Universe} (f : A -> B) (x : \List.Fixed[n, A]),
      map f x \into \List[B] = f \map (x \into \List[A]).
Proof.
  intros n A B f x.
  match x with | m E e | m E c a (x' by IH) end by List.Fixed.induction.
  - quod idem est.
  - leibniz
      -> (mapping1.case.recurrence f c a x'),
      -> (conversion1.into.list.case.recurrence c (f a) (map f x')),
      -> (conversion1.into.list.case.recurrence c a x')
      in |- *.
    leibniz (IH f) in |- *.
    leibniz (List.Law.mapping.case.recurrence f a (x' \into \List[E])) in |- *.
    quod idem est.
Qed.

End list. (* List.Fixed.Law.conversion.list *)

End conversion1. (* List.Fixed.Law.conversion *)

Module membership. (* List.Fixed.Law.membership *)

(* List.Fixed.Law.membership.specification *)
Theorem specification
  : \forall {n : \Nat0} {A : \Universe} (a : A) (x : \List.Fixed[n, A]),
      Proposition.BelongsTo a x \Biconditional List.Proposition.BelongsTo a (x \into \List[A]).
Proof.
  intros n A a x.
  ipso (Biconditional.Law.reflexivity _).
Qed.

(* List.Fixed.Law.membership.reflection *)
Theorem reflection
  : \forall {n : \Nat0} {A : \Universe} {C : Comparable A} (a : A) (x : \List.Fixed[n, A]),
      Assert (a \belongs_to x) \Biconditional Proposition.BelongsTo a x.
Proof.
  intros n A C a x.
  unfold (_ \belongs_to _) in |- *.
  simpl.
  unfold belongs_to in |- *.
  ipso (List.Law.membership.reflection a (x \into \List[A])).
Qed.

End membership. (* List.Fixed.Law.membership *)

Module mapping2. (* List.Fixed.Law.mapping *)

(* List.Fixed.Law.mapping.identity *)
Theorem identity
  : \forall {n : \Nat0} {A : \Universe} (x : \List.Fixed[n, A]), map (\identity) x = x.
Proof.
  intros n A x.
  let proof h := conversion1.list.naturality (\identity) x.
  leibniz (Functor.identity _ (x \into \List[A])) in h.
  ipso (conversion1.list.injectivity _ _ h).
Qed.

(* List.Fixed.Law.mapping.composition *)
Theorem composition
  : \forall {n : \Nat0} {A : \Universe} {B : \Universe} {C : \Universe} (f : A -> B) (g : B -> C)
      (x : \List.Fixed[n, A]),
      map g (map f x) = map (g \compose f) x.
Proof.
  intros n A B C f g x.
  let proof h := conversion1.list.naturality g (map f x).
  leibniz (conversion1.list.naturality f x) in h.
  leibniz (Functor.composition _ _ _ f g (x \into \List[A])) in h.
  leibniz (symm (conversion1.list.naturality (g \compose f) x)) in h.
  ipso (conversion1.list.injectivity _ _ h).
Qed.

(* List.Fixed.Law.mapping.extensionality *)
Theorem extensionality
  : \forall {n : \Nat0} {A : \Universe} {B : \Universe} (f : A -> B) (g : A -> B)
    (x : \List.Fixed[n, A]),
      (\forall (a : A), f a = g a) -> map f x = map g x.
Proof.
  intros n A B f g x e.
  let proof h := conversion1.list.naturality f x.
  leibniz (Functor.extensionality _ _ f g (x \into \List[A]) e) in h.
  leibniz (symm (conversion1.list.naturality g x)) in h.
  ipso (conversion1.list.injectivity _ _ h).
Qed.

End mapping2. (* List.Fixed.Law.mapping *)

Module mapping := mapping1 <+ mapping2. (* List.Fixed.Law.mapping *)

Module repeating. (* List.Fixed.Law.repeating *)

Module nat. (* List.Fixed.Law.repeating.nat *)

(* The loop of [repeat.nat] hands the list it gives to its continuation. *)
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
              go j' (c \compose Cons \verum a)
        end)
        j c
      = c (repeat.nat j a).
Proof.
  intros A a j.
  match j with | One | Successor (j' by IH) end by Nat.induction;
    intros k c; try? [quod idem est].
  ipso (trans (IH _ _), (symm (congru c, (IH _ _)))).
Qed.

Module case. (* List.Fixed.Law.repeating.nat.case *)

(* List.Fixed.Law.repeating.nat.case.base *)
Theorem base : \forall {A : \Universe} (a : A), repeat.nat Nat.One a = Cons \verum a (Nil \verum).
Proof.
  intros A a.
  quod idem est.
Qed.

(* List.Fixed.Law.repeating.nat.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (k : \Nat) (a : A),
      repeat.nat (Nat.Successor k) a = Cons \verum a (repeat.nat k a).
Proof.
  intros A k a.
  ipso (repeating.nat.loop a k _ _).
Qed.

End case. (* List.Fixed.Law.repeating.nat.case *)

(* List.Fixed.Law.repeating.nat.conversion *)
Lemma conversion
  : \forall {A : \Universe} (k : \Nat) (a : A),
      repeat.nat k a \into \List[A] = List.repeat.nat k a.
Proof.
  intros A k a.
  match k with | | k' by IH end by Nat.induction.
  - quod idem est.
  - leibniz
      -> (repeating.nat.case.recurrence k' a),
      -> (List.Law.repeating.nat.case.recurrence k' a),
      -> (symm IH)
      in |- *.
    ipso (conversion1.into.list.case.recurrence _ _ _).
Qed.

End nat. (* List.Fixed.Law.repeating.nat *)

(* [List.Law.repeating.specification] turns [List.repeat] into
 * [List.repeat.nat], which [repeating.nat.conversion] is stated with.
 *)
(* List.Fixed.Law.repeating.conversion *)
Theorem conversion
  : \forall (n : \Nat0) {A : \Universe} (a : A),
      repeat n a \into \List[A] = List.repeat (n \into \Nat0.Fast) a.
Proof.
  intros n A a.
  match n with | | k end.
  - quod idem est.
  - euclid (repeat (k \into \Nat0) a) \into \List[A]
      = (repeat.nat k a) \into \List[A]
        per definitionem
      = List.repeat.nat k a
        per repeating.nat.conversion k a
      = List.repeat.nat (k \into \Nat.Fast \into \Nat) a
        per Nat.Fast.Law.conversion.retraction k
      = List.repeat (k \into \Nat.Fast \into \Nat0.Fast) a
        per List.Law.repeating.specification (k \into \Nat.Fast) a
      = List.repeat (k \into \Nat0 \into \Nat0.Fast) a
        per definitionem.
Qed.

(* List.Fixed.Law.repeating.ending *)
Lemma ending
  : \forall {n : \Nat0} {A : \Universe} (e : Nat0.Proposition.Zero n) (a : A), repeat n a = Nil e.
Proof.
  intros n A e a.
  match n : Nat0 with | Zero | Positive k end.
  - match e : Verum with | introduction end.
    quod idem est.
  - match e with end.
Qed.

(* List.Fixed.Law.repeating.continuation *)
Lemma continuation
  : \forall {n : \Nat0} {A : \Universe} (c : Nat0.Proposition.Positive n) (a : A),
      repeat n a = Cons c a (repeat (Nat0.decrement.saturating n) a).
Proof.
  intros n A c a.
  match n : Nat0 with | Zero | Positive k end.
  - match c with end.
  - match c : Verum with | introduction end.
    match k with | One | Successor k' end; try? [quod idem est].
    ipso (repeating.nat.case.recurrence k' a).
Qed.

End repeating. (* List.Fixed.Law.repeating *)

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
                  (k \compose Cons c (f a))
            end
        end)
        m fs x k
      = k (ap fs x).
Proof.
  intros m A B x.
  match x with | m' E e | m' E c a (x' by IH) end by List.Fixed.induction;
    intros fs n k; try? [quod idem est].
  match fs with | e | c' f fs' end; try? [quod idem est].
  ipso (trans (IH _ _ _), (symm (congru k, (IH _ _ _)))).
Qed.

Module case. (* List.Fixed.Law.application.case *)

(* List.Fixed.Law.application.case.base *)
Theorem base
  : \forall {n : \Nat0} {A : \Universe} {B : \Universe} (fs : \List.Fixed[n, A -> B])
      (e : Nat0.Proposition.Zero n),
      ap fs (Nil e) = Nil e.
Proof.
  intros n A B fs e.
  quod idem est.
Qed.

(* List.Fixed.Law.application.case.recurrence *)
Theorem recurrence
  : \forall {n : \Nat0} {A : \Universe} {B : \Universe} (c' : Nat0.Proposition.Positive n) (f : A -> B)
      (fs : \List.Fixed[Nat0.decrement.saturating n, A -> B]) (c : Nat0.Proposition.Positive n) (a : A)
      (x : \List.Fixed[Nat0.decrement.saturating n, A]),
      ap (Cons c' f fs) (Cons c a x) = Cons c (f a) (ap fs x).
Proof.
  intros n A B c' f fs c a x.
  ipso (application.loop x fs _ _).
Qed.

End case. (* List.Fixed.Law.application.case *)

(* List.Fixed.Law.application.mapping *)
Theorem mapping
  : \forall {n : \Nat0} {A : \Universe} {B : \Universe} (f : A -> B) (x : \List.Fixed[n, A]),
      map f x = ap (repeat n f) x.
Proof.
  intros n A B f x.
  match x with | m E e | m E c a (x' by IH) end by List.Fixed.induction.
  - quod idem est.
  - leibniz (repeating.continuation c f) in |- *.
    leibniz
      -> (mapping.case.recurrence f c a x'),
      -> (application.case.recurrence c f (repeat (Nat0.decrement.saturating m) f) c a x')
      in |- *.
    ipso (congru (Cons c (f a)), (IH f)).
Qed.

(* List.Fixed.Law.application.identity *)
Theorem identity
  : \forall {n : \Nat0} {A : \Universe} (x : \List.Fixed[n, A]),
      ap (repeat n (\identity)) x = x.
Proof.
  intros n A x.
  leibniz (symm (application.mapping (\identity) x)) in |- *.
  ipso (mapping.identity x).
Qed.

(* List.Fixed.Law.application.composition *)
Theorem composition
  : \forall {n : \Nat0} {A : \Universe} {B : \Universe} {C : \Universe}
      (u : \List.Fixed[n, B -> C]) (v : \List.Fixed[n, A -> B]) (w : \List.Fixed[n, A]),
      ap (ap (ap (repeat n (\compose)) u) v) w
      = ap u (ap v w).
Proof.
  intros n A B C u v w.
  match w with | m E e | m E c a (w' by IH) end by List.Fixed.induction.
  - quod idem est.
  - match m : Nat0 with | Zero | Positive k end.
    + match c with end.
    + match v with | Nil e | Cons c' f v' end.
      * match e with end.
      * match u with | Nil e | Cons c'' g u' end.
        -- match e with end.
        --
          let proof continued
            := repeating.continuation c
                ((\compose) : (B -> C) -> (E -> B) -> E -> C).
          leibniz continued in |- *.
          leibniz
            -> (application.case.recurrence c
                  ((\compose) : (B -> C) -> (E -> B) -> E -> C)
                  (repeat (Nat0.decrement.saturating (Nat0.Positive k)) (\compose))
                  c'' g u'),
            -> (application.case.recurrence c'' ((\compose) g)
                  (ap (repeat (Nat0.decrement.saturating (Nat0.Positive k)) (\compose)) u')
                  c' f v'),
            -> (application.case.recurrence c' (g \compose f)
                  (ap
                    (ap (repeat (Nat0.decrement.saturating (Nat0.Positive k)) (\compose)) u')
                    v')
                  c a w'),
            -> (application.case.recurrence c' f v' c a w'),
            -> (application.case.recurrence c'' g u' c (f a) (ap v' w'))
            in |- *.
          ipso (congru (Cons c (g (f a))), (IH u' v')).
Qed.

(* List.Fixed.Law.application.homomorphism *)
Theorem homomorphism
  : \forall {n : \Nat0} {A : \Universe} {B : \Universe} (f : A -> B) (a : A),
      ap (repeat n f) (repeat n a) = repeat n (f a).
Proof.
  intros n A B f a.
  match n : Nat0 with | Zero | Positive k end.
  - quod idem est.
  - simpl.
    match k with | One | Successor (k' by IH) end by Nat.induction.
    + quod idem est.
    + leibniz
        -> (repeating.nat.case.recurrence k' f),
        -> (repeating.nat.case.recurrence k' a),
        -> (repeating.nat.case.recurrence k' (f a)),
        -> (symm IH)
        in |- *.
      ipso (application.case.recurrence _ _ _ _ _ _).
Qed.

(* List.Fixed.Law.application.interchange *)
Theorem interchange
  : \forall {n : \Nat0} {A : \Universe} {B : \Universe} (u : \List.Fixed[n, A -> B]) (a : A),
      ap u (repeat n a) = ap (repeat n (\fun (f : A -> B) . f a)) u.
Proof.
  intros n A B u a.
  lemma mapped
    : \forall (m : \Nat0) (D : \Universe) (y : \List.Fixed[m, D]) (h : D -> A -> B),
        ap (map h y) (repeat m a) = map (\fun (d : D) . h d a) y.
  {
    intros m D y.
    match y with | k F e | k F c b (y' by IH) end by List.Fixed.induction.
    - intro h.
      leibniz (repeating.ending e a) in |- *.
      quod idem est.
    - intro h.
      leibniz (repeating.continuation c a) in |- *.
      leibniz
        -> (mapping.case.recurrence h c b y'),
        -> (application.case.recurrence c (h b) (map h y') c a
              (repeat (Nat0.decrement.saturating k) a)),
        -> (mapping.case.recurrence (\fun (d : F) . h d a) c b y')
        in |- *.
      ipso (congru (Cons c (h b a)), (IH h)).
  }
  leibniz (symm (application.mapping (\fun (f : A -> B) . f a) u)) in |- *.
  let proof h := mapped n (A -> B) u (\identity).
  leibniz (mapping.identity u) in h.
  ipso h.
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
  let proof h := List.Law.equality.reflection (x \into \List[A]) (y \into \List[A]).
  divide et impera.
  - intro t.
    ipso (conversion1.list.injectivity x y (modus aequans h, t)).
  - intro e.
    leibniz e in h |- *.
    ipso (modus aequans h, (Identity.reflexivity (y \into \List[A]))).
Qed.

End equality. (* List.Fixed.Law.equality *)

Module order. (* List.Fixed.Law.order *)

Module strict. (* List.Fixed.Law.order.strict *)

(* List.Fixed.Law.order.strict.reflection *)
Theorem reflection
  : \forall {n : \Nat0} {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Fixed[n, A]) (y : \List.Fixed[n, A]),
      precedes x y = true \Biconditional Proposition.Precedes R x y.
Proof.
  intros n A E R O x y.
  ipso (List.Law.order.strict.reflection (x \into \List[A]) (y \into \List[A])).
Qed.

(* List.Fixed.Law.order.strict.irreflexivity *)
Theorem irreflexivity
  : \forall {n : \Nat0} {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Fixed[n, A]),
      \neg (Proposition.Precedes R x x).
Proof.
  intros n A E R O x.
  ipso (List.Law.order.strict.irreflexivity (x \into \List[A])).
Qed.

(* List.Fixed.Law.order.strict.transitivity *)
Theorem transitivity
  : \forall {n : \Nat0} {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Fixed[n, A]) (y : \List.Fixed[n, A]) (z : \List.Fixed[n, A]),
      Proposition.Precedes R x y -> Proposition.Precedes R y z -> Proposition.Precedes R x z.
Proof.
  intros n A E R O x y z.
  ipso
    (List.Law.order.strict.transitivity (x \into \List[A]) (y \into \List[A])
      (z \into \List[A])).
Qed.

(* List.Fixed.Law.order.strict.trichotomy *)
Theorem trichotomy
  : \forall {n : \Nat0} {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Fixed[n, A]) (y : \List.Fixed[n, A]),
      Proposition.Precedes R x y \Disjunction x = y \Disjunction Proposition.Precedes R y x.
Proof.
  intros n A E R O x y.
  let proof cases := List.Law.order.strict.trichotomy (x \into \List[A]) (y \into \List[A]).
  match cases : Disjunction with | introduction_left xy | introduction_right rest end.
  - disj xy, _.
  - match rest : Disjunction with | introduction_left e | introduction_right yx end.
    + disj _, ((conversion1.list.injectivity x y e) \disj _).
    + disj _, (_ \disj yx).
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
  ipso (List.Law.collecting.identity (x \into \List[A])).
Qed.

End iteration. (* List.Fixed.Law.iteration *)

Module setting. (* List.Fixed.Law.setting *)

(* The loop of [set] hands the list it gives to its continuation. *)
#[local]
Lemma loop
  : \forall {m : \Nat0} {A : \Universe} (b : A) (x : \List.Fixed[m, A]) (i : \Nat0.Fast) (n : \Nat0)
      (k : \List.Fixed[m, A] -> \List.Fixed[n, A]),
      (fix go {m : \Nat0} (i : \Nat0.Fast) (x : \List.Fixed[m, A])
        (k : \List.Fixed[m, A] -> \List.Fixed[n, A]) {struct x} : \List.Fixed[n, A] :=
        match x with
        | Nil e       => k (Nil e)
        | Cons c a x' =>
            match i with
            | Nat0.Fast.Zero       => k (Cons c b x')
            | Nat0.Fast.Positive _ =>
                go (Nat0.Fast.sub.saturating i 1) x'
                  (k \compose Cons c a)
            end
        end)
        m i x k
      = k (set i b x).
Proof.
  intros m A b x.
  match x with | m' E e | m' E c a (x' by IH) end by List.Fixed.induction;
    intros i n k; try? [quod idem est].
  match i with | | p end; try? [quod idem est].
  ipso (trans (IH _ _ _ _), (symm (congru k, (IH _ _ _ _)))).
Qed.

Module case. (* List.Fixed.Law.setting.case *)

Module base. (* List.Fixed.Law.setting.case.base *)

(* List.Fixed.Law.setting.case.base.nil *)
Theorem nil
  : \forall {n : \Nat0} {A : \Universe} (i : \Nat0.Fast) (b : A) (e : Nat0.Proposition.Zero n),
      set i b (Nil e) = Nil e.
Proof.
  intros n A i b e.
  quod idem est.
Qed.

(* List.Fixed.Law.setting.case.base.zero *)
Theorem zero
  : \forall {n : \Nat0} {A : \Universe} (b : A) (c : Nat0.Proposition.Positive n) (a : A)
      (x : \List.Fixed[Nat0.decrement.saturating n, A]),
      set Nat0.Fast.Zero b (Cons c a x) = Cons c b x.
Proof.
  intros n A b c a x.
  quod idem est.
Qed.

End base. (* List.Fixed.Law.setting.case.base *)

(* List.Fixed.Law.setting.case.recurrence *)
Theorem recurrence
  : \forall {n : \Nat0} {A : \Universe} (p : \Nat.Fast) (b : A) (c : Nat0.Proposition.Positive n) (a : A)
      (x : \List.Fixed[Nat0.decrement.saturating n, A]),
      set (Nat0.Fast.Positive p) b (Cons c a x)
      = Cons c a (set (Nat0.Fast.sub.saturating (Nat0.Fast.Positive p) 1) b x).
Proof.
  intros n A p b c a x.
  ipso (setting.loop b x _ _ _).
Qed.

End case. (* List.Fixed.Law.setting.case *)

(* List.Fixed.Law.setting.retrieval *)
Theorem retrieval
  : \forall {n : \Nat0} {A : \Universe} (i : \Nat0.Fast) (b : A) (x : \List.Fixed[n, A]),
      get i (set i b x) = ((\left) b) \map (get i x).
Proof.
  intros n A i b x.
  extro b.
  extro i.
  apply \delta-reduction get to |- *.
  apply \beta-reduction to |- *.
  match x with | m B e | m B c a (x' by IH) end by List.Fixed.induction.
  - intros i b.
    quod idem est.
  - intros i b.
    match i with | | p end.
    + leibniz
        -> (setting.case.base.zero b c a x'),
        -> (conversion1.into.list.case.recurrence c b x'),
        -> (conversion1.into.list.case.recurrence c a x')
        in |- *.
      quod idem est.
    + leibniz
        -> (setting.case.recurrence p b c a x'),
        -> (conversion1.into.list.case.recurrence c a (set (Nat0.Fast.sub.saturating (Nat0.Fast.Positive p) 1) b x')),
        -> (conversion1.into.list.case.recurrence c a x')
        in |- *.
      simpl.
      ipso (IH (Nat0.Fast.sub.saturating (Nat0.Fast.Positive p) 1) b).
Qed.

(* A positive place is one more than what is left of it after one step, so
 * two distinct places stay distinct after the step.
 *)
(* List.Fixed.Law.setting.independence *)
Theorem independence
  : \forall {n : \Nat0} {A : \Universe} (i : \Nat0.Fast) (j : \Nat0.Fast) (b : A) (x : \List.Fixed[n, A]),
      \neg (i = j) -> get j (set i b x) = get j x.
Proof.
  intros n A i j b x.
  extro b.
  extro j.
  extro i.
  apply \delta-reduction get to |- *.
  apply \beta-reduction to |- *.
  lemma step
    : \forall (q : \Nat.Fast),
        Nat0.Fast.Positive q
        = \increment (Nat0.Fast.sub.saturating (Nat0.Fast.Positive q) 1).
  {
    intros q.
    mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
    match (q \into \Nat) with | | r end; quod idem est.
  }
  match x with | m B e | m B c a (x' by IH) end by List.Fixed.induction.
  - intros i j b ne.
    quod idem est.
  - intros i j b ne.
    match i with | | p end; match j with | | q end.
    + ex (ne (Identity.reflexivity _)) quodlibet.
    + leibniz
        -> (setting.case.base.zero b c a x'),
        -> (conversion1.into.list.case.recurrence c b x'),
        -> (conversion1.into.list.case.recurrence c a x')
        in |- *.
      quod idem est.
    + leibniz
        -> (setting.case.recurrence p b c a x'),
        -> (conversion1.into.list.case.recurrence c a (set (Nat0.Fast.sub.saturating (Nat0.Fast.Positive p) 1) b x')),
        -> (conversion1.into.list.case.recurrence c a x')
        in |- *.
      quod idem est.
    + leibniz
        -> (setting.case.recurrence p b c a x'),
        -> (conversion1.into.list.case.recurrence c a (set (Nat0.Fast.sub.saturating (Nat0.Fast.Positive p) 1) b x')),
        -> (conversion1.into.list.case.recurrence c a x')
        in |- *.
      simpl.
      lemma d
        : \neg (Nat0.Fast.sub.saturating (Nat0.Fast.Positive p) 1
            = Nat0.Fast.sub.saturating (Nat0.Fast.Positive q) 1).
      {
        intro e.
        lemma same : Nat0.Fast.Positive p = Nat0.Fast.Positive q.
        {
          leibniz
            -> (step p),
            -> (step q)
            in |- *.
          ipso (congru (\increment), e).
        }
        ipso (ne same).
      }
      ipso
        (IH (Nat0.Fast.sub.saturating (Nat0.Fast.Positive p) 1)
          (Nat0.Fast.sub.saturating (Nat0.Fast.Positive q) 1) b d).
Qed.

End setting. (* List.Fixed.Law.setting *)

Module conversion2. (* List.Fixed.Law.conversion *)

(* The loop of [refill] hands the list it gives to its continuation. *)
(* List.Fixed.Law.conversion.refill_loop *)
#[local]
Lemma refill_loop
  : \forall {m : \Nat0} {A : \Universe} (x : \List.Fixed[m, A]) (l : \List[A]) (n : \Nat0)
      (k : \List.Fixed[m, A] -> \List.Fixed[n, A]),
      (fix go {m : \Nat0} (x : \List.Fixed[m, A]) (l : \List[A])
        (k : \List.Fixed[m, A] -> \List.Fixed[n, A]) {struct x} : \List.Fixed[n, A] :=
        match x with
        | Nil e       => k (Nil e)
        | Cons c a x' =>
            match l with
            | []      => k (Cons c a x')
            | b :: l' => go x' l' (k \compose Cons c b)
            end
        end)
        m x l k
      = k (List.Fixed.refill x l).
Proof.
  intros m A x.
  match x with | m' E e | m' E c a (x' by IH) end by List.Fixed.induction;
    intros l n k; try? [quod idem est].
  match l with | | b l' end; try? [quod idem est].
  ipso (trans (IH _ _ _), (symm (congru k, (IH _ _ _)))).
Qed.

(* A list of as many elements as [x] refills [x] wholly: the list of the result is that list. *)
(* List.Fixed.Law.conversion.refill_conversion *)
#[local]
Lemma refill_conversion
  : \forall {n : \Nat0} {A : \Universe} (x : \List.Fixed[n, A]) (l : \List[A]),
      \cardinality l = \cardinality (x \into \List[A]) ->
      (List.Fixed.refill x l) \into \List[A] = l.
Proof.
  intros n A x.
  match x with | m B e | m B c a (x' by IH) end by List.Fixed.induction.
  - intros l h.
    match l with | | b l' end.
    + quod idem est.
    + leibniz (List.Law.length.case.recurrence b l') in h.
      match (Nat0.Fast.Law.incrementation.positivity (\cardinality l')) : Exists with
      | introduction q s
      end.
      leibniz s in h.
      ex h quodlibet.
  - intros l h.
    leibniz
      -> (conversion1.into.list.case.recurrence c a x'),
      -> (List.Law.length.case.recurrence a (x' \into \List[B]))
      in h.
    match l with | | b l' end.
    + match (Nat0.Fast.Law.incrementation.positivity (\cardinality (x' \into \List[B]))) : Exists with
      | introduction q s
      end.
      leibniz s in h.
      ex h quodlibet.
    + leibniz (List.Law.length.case.recurrence b l') in h.
      let proof h' := Nat0.Fast.Law.incrementation.injectivity h.
      lemma step : List.Fixed.refill (Cons c a x') (b :: l')%list = Cons c b (List.Fixed.refill x' l').
      {
        ipso (conversion2.refill_loop x' l' _ _).
      }
      leibniz
        -> step,
        -> (conversion1.into.list.case.recurrence c b (List.Fixed.refill x' l')),
        -> (IH l' h')
        in |- *.
      quod idem est.
Qed.

(* List.Fixed.Law.conversion.set *)
Theorem set
  : \forall {n : \Nat0} {A : \Universe} (i : \Nat0.Fast) (b : A) (x : \List.Fixed[n, A]),
      (List.Fixed.set i b x) \into \List[A] = List.set i b (x \into \List[A]).
Proof.
  intros n A i b x.
  extro b.
  extro i.
  match x with | m B e | m B c a (x' by IH) end by List.Fixed.induction.
  - intros i b.
    quod idem est.
  - intros i b.
    match i with | | p end.
    + leibniz
        -> (setting.case.base.zero b c a x'),
        -> (conversion1.into.list.case.recurrence c b x'),
        -> (conversion1.into.list.case.recurrence c a x'),
        -> (List.Law.setting.case.base.zero b a (x' \into \List[B]))
        in |- *.
      quod idem est.
    + leibniz
        -> (setting.case.recurrence p b c a x'),
        -> (conversion1.into.list.case.recurrence c a (List.Fixed.set (Nat0.Fast.sub.saturating (Nat0.Fast.Positive p) 1) b x')),
        -> (conversion1.into.list.case.recurrence c a x'),
        -> (List.Law.setting.case.recurrence p b a (x' \into \List[B])),
        -> (IH (Nat0.Fast.sub.saturating (Nat0.Fast.Positive p) 1) b)
        in |- *.
      quod idem est.
Qed.

(* List.Fixed.Law.conversion.reverse *)
Theorem reverse
  : \forall {n : \Nat0} {A : \Universe} (x : \List.Fixed[n, A]),
      (List.Fixed.reverse x) \into \List[A] = List.reverse (x \into \List[A]).
Proof.
  intros n A x.
  ipso
    (conversion2.refill_conversion x (List.reverse (x \into \List[A]))
      (List.Law.reversing.preservation.length (x \into \List[A]))).
Qed.

Module zip. (* List.Fixed.Law.conversion.zip *)

(* List.Fixed.Law.conversion.zip.f *)
Theorem f
  : \forall {n : \Nat0} {A : \Universe} {B : \Universe} {C : \Universe} (g : A -> B -> C)
      (x1 : \List.Fixed[n, A]) (x2 : \List.Fixed[n, B]),
      (List.Fixed.zip.f g x1 x2) \into \List[C]
      = List.zip.f g (x1 \into \List[A]) (x2 \into \List[B]).
Proof.
  intros n A B C g x1 x2.
  unfold List.Fixed.zip.f in |- *.
  match x2 with | m E e | m E c a2 (x2' by IH) end by List.Fixed.induction.
  - ipso (symm (List.Law.zipping.f.case.base.right g (x1 \into \List[A]))).
  - match m : Nat0 with | Zero | Positive k end.
    + match c with end.
    + match x1 with | Nil e | Cons c' a1 x1' end.
      * match e with end.
      * leibniz
          -> (mapping.case.recurrence g c' a1 x1'),
          -> (application.case.recurrence c' (g a1) (map g x1') c a2 x2'),
          -> (conversion1.into.list.case.recurrence c (g a1 a2) (ap (map g x1') x2')),
          -> (conversion1.into.list.case.recurrence c' a1 x1'),
          -> (conversion1.into.list.case.recurrence c a2 x2'),
          -> (List.Law.zipping.f.case.recurrence g a1 a2 (x1' \into \List[A]) (x2' \into \List[E]))
          in |- *.
        ipso (congru ((::)%list (g a1 a2)), (IH g x1')).
Qed.

End zip. (* List.Fixed.Law.conversion.zip *)

(* List.Fixed.Law.conversion.zip *)
Theorem zip
  : \forall {n : \Nat0} {A : \Universe} {B : \Universe} (x1 : \List.Fixed[n, A])
      (x2 : \List.Fixed[n, B]),
      (List.Fixed.zip x1 x2) \into \List[A \Product B]
      = List.zip (x1 \into \List[A]) (x2 \into \List[B]).
Proof.
  intros n A B x1 x2.
  ipso (conversion2.zip.f (\product) x1 x2).
Qed.

(* List.Fixed.Law.conversion.unzip *)
Theorem unzip
  : \forall {n : \Nat0} {A : \Universe} {B : \Universe} (x : \List.Fixed[n, A \Product B]),
      ((\pi_1 (List.Fixed.unzip x)) \into \List[A]) \product ((\pi_2 (List.Fixed.unzip x)) \into \List[B])
      = List.unzip (x \into \List[A \Product B]).
Proof.
  intros n A B x.
  lemma first
    : (\pi_1 (List.Fixed.unzip x)) \into \List[A] = \pi_1 (List.unzip (x \into \List[A \Product B])).
  {
    ipso (conversion1.list.naturality \pi_1 x).
  }
  lemma second
    : (\pi_2 (List.Fixed.unzip x)) \into \List[B] = \pi_2 (List.unzip (x \into \List[A \Product B])).
  {
    ipso (conversion1.list.naturality \pi_2 x).
  }
  leibniz
    -> first,
    -> second
    in |- *.
  quod idem est.
Qed.

Module sort. (* List.Fixed.Law.conversion.sort *)

Module insertion. (* List.Fixed.Law.conversion.sort.insertion *)

(* List.Fixed.Law.conversion.sort.insertion.under *)
Theorem under
  : \forall {n : \Nat0} {A : \Universe} (ordering : A -> A -> \Bool) (x : \List.Fixed[n, A]),
      (List.Fixed.sort.insertion.under ordering x) \into \List[A]
      = List.sort.insertion.under ordering (x \into \List[A]).
Proof.
  intros n A ordering x.
  ipso
    (conversion2.refill_conversion x (List.sort.insertion.under ordering (x \into \List[A]))
      (List.Law.sorting.insertion.under.preservation.length ordering (x \into \List[A]))).
Qed.

End insertion. (* List.Fixed.Law.conversion.sort.insertion *)

(* List.Fixed.Law.conversion.sort.insertion *)
Theorem insertion
  : \forall {n : \Nat0} {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Fixed[n, A]),
      (List.Fixed.sort.insertion x) \into \List[A] = List.sort.insertion (x \into \List[A]).
Proof.
  intros n A E R O x.
  ipso (conversion2.sort.insertion.under (\precedes_or_equal_to) x).
Qed.

Module merge. (* List.Fixed.Law.conversion.sort.merge *)

(* List.Fixed.Law.conversion.sort.merge.under *)
Theorem under
  : \forall {n : \Nat0} {A : \Universe} (ordering : A -> A -> \Bool) (x : \List.Fixed[n, A]),
      (List.Fixed.sort.merge.under ordering x) \into \List[A]
      = List.sort.merge.under ordering (x \into \List[A]).
Proof.
  intros n A ordering x.
  ipso
    (conversion2.refill_conversion x (List.sort.merge.under ordering (x \into \List[A]))
      (List.Law.sorting.merge.under.preservation.length ordering (x \into \List[A]))).
Qed.

End merge. (* List.Fixed.Law.conversion.sort.merge *)

(* List.Fixed.Law.conversion.sort.merge *)
Theorem merge
  : \forall {n : \Nat0} {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Fixed[n, A]),
      (List.Fixed.sort.merge x) \into \List[A] = List.sort.merge (x \into \List[A]).
Proof.
  intros n A E R O x.
  ipso (conversion2.sort.merge.under (\precedes_or_equal_to) x).
Qed.

End sort. (* List.Fixed.Law.conversion.sort *)

End conversion2. (* List.Fixed.Law.conversion *)

Module conversion := conversion1 <+ conversion2. (* List.Fixed.Law.conversion *)

Module quantification. (* List.Fixed.Law.quantification *)

Module all. (* List.Fixed.Law.quantification.all *)

(* List.Fixed.Law.quantification.all.reflection *)
Theorem reflection
  : \forall {n : \Nat0} {A : \Universe} (p : A -> \Bool) (x : \List.Fixed[n, A]),
      List.Fixed.test.all p x = true
      \Biconditional Proposition.All (\fun (a : A) . p a = true) x.
Proof.
  intros n A p x.
  ipso (List.Law.quantification.all.reflection p (x \into \List[A])).
Qed.

End all. (* List.Fixed.Law.quantification.all *)

Module any. (* List.Fixed.Law.quantification.any *)

(* List.Fixed.Law.quantification.any.reflection *)
Theorem reflection
  : \forall {n : \Nat0} {A : \Universe} (p : A -> \Bool) (x : \List.Fixed[n, A]),
      List.Fixed.test.any p x = true
      \Biconditional Proposition.Any (\fun (a : A) . p a = true) x.
Proof.
  intros n A p x.
  ipso (List.Law.quantification.any.reflection p (x \into \List[A])).
Qed.

End any. (* List.Fixed.Law.quantification.any *)

End quantification. (* List.Fixed.Law.quantification *)

Module sortedness. (* List.Fixed.Law.sortedness *)

Module under. (* List.Fixed.Law.sortedness.under *)

(* List.Fixed.Law.sortedness.under.reflection *)
Theorem reflection
  : \forall {n : \Nat0} {A : \Universe} {ordering : A -> A -> \Bool},
      (\forall (a : A) (b : A) (c : A),
          ordering a b = true -> ordering b c = true -> ordering a c = true) ->
      \forall (x : \List.Fixed[n, A]),
        List.Fixed.test.sorted.under ordering x = true
        \Biconditional Proposition.Sorted (\fun (a : A) (b : A) . ordering a b = true) x.
Proof.
  intros n A ordering transitive x.
  ipso (List.Law.sortedness.under.reflection transitive (x \into \List[A])).
Qed.

End under. (* List.Fixed.Law.sortedness.under *)

(* List.Fixed.Law.sortedness.reflection *)
Theorem reflection
  : \forall {n : \Nat0} {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Fixed[n, A]),
      List.Fixed.test.sorted x = true \Biconditional Proposition.Sorted (Closure.Reflexive R) x.
Proof.
  intros n A E R O x.
  ipso (List.Law.sortedness.reflection (x \into \List[A])).
Qed.

End sortedness. (* List.Fixed.Law.sortedness *)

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
      Ordered (Proposition.Precedes (n := n) R) :=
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
      ; Applicative.pure         := \fun (A : \Universe) (a : A) . List.Fixed.repeat n a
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
    ({| Sized.cardinality := (\left) (n \into \Nat0.Fast) |}).

#[export]
Existing Instance List.Fixed.List_Fixed_membership.
