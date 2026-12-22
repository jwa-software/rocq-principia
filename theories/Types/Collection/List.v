(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Cancellative.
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
From Principia Require Import Types.Typeclass.Applicative.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Emptiable.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.
From Principia Require Import Types.Typeclass.Into.
From Principia Require Import Types.Typeclass.Increment.
From Principia Require Import Types.Typeclass.Iterable.
From Principia Require Import Types.Typeclass.Iterator.
From Principia Require Import Types.Typeclass.Membership.
From Principia Require Import Types.Typeclass.Monad.
From Principia Require Import Types.Typeclass.Mul.
From Principia Require Import Types.Typeclass.Not.
From Principia Require Import Types.Typeclass.Or.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Sized.

#[local]
Unset Elimination Schemes.

Module List. (* List *)

(* A list is empty, or one element in front of a list. [A] is a parameter:
 * every element has the one type.
 *)
(* List.T *)
Inductive T (A : \Universe) : \Universe :=
  | Nil  : T A
  | Cons : A -> T A -> T A.

#[global]
Arguments Nil  {A}.
#[global]
Arguments Cons {A} & a l.

#[export]
Abbreviation List := T.

(* [List A] with its argument in brackets. *)
#[global]
Notation "\List[ A ]" := (List A) (only parsing, A at level 200)
  : principia_type_scope.

(* The token is [ [] ] as one piece; [ [ ] ] with a space is not it. *)
#[global]
Notation "[]" := Nil
  : principia_list_scope.

(* [a :: l] puts one element in front; with [ [] ] it spells a list out:
 * [ a :: b :: [] ]. [(::)] is the constructor by itself.
 *)
#[global]
Notation "( :: )" := Cons
  : principia_list_scope.
#[global]
Notation "a :: l" := (Cons a l)
  : principia_list_scope.

#[export]
Instance List_emptiable
  : \forall {A : \Universe}, Emptiable \List[A] :=
  \fun (A : \Universe) . ({| Emptiable.empty := @List.Nil A |}).

#[local]
Open Scope principia_list_scope.

(* List.induction *)
Definition induction
  : \forall (A : \Universe) (P : \List[A] -> \Prop),
      P Nil ->
      (\forall (a : A) (l : \List[A]), P l -> P (Cons a l)) ->
      \forall (l : \List[A]), P l
  := \fun (A : \Universe) (P : \List[A] -> \Prop)
      (base : P Nil)
      (step : \forall (a : A) (l : \List[A]), P l -> P (Cons a l)) .
      fix go (l : \List[A]) : P l :=
        match l with
        | Nil       => base
        | Cons a l' => step a l' (go l')
        end.

(* [+] and [*] below are [Nat0.Fast]'s; the uses of [Nat0] and [Nat] keep their
 * prefix or delimiter.
 *)
#[local]
Open Scope principia_nat0_fast_scope.

Module fold. (* List.fold *)

(* [fold.left f z] works from the left, the accumulator first: [Cons a (Cons
 * b Nil)] becomes [f (f z a) b].
 *)
(* List.fold.left *)
(* [\forall {A : \Universe} {B : \Universe}, (B -> A -> B) -> B -> \List[A] -> B] *)
Fixpoint left {A : \Universe} {B : \Universe} (f : B -> A -> B) (z : B) (l : \List[A]) : B :=
  match l with
  | []      => z
  | a :: l' => left f (f z a) l'
  end.

(* List.fold.right *)
(* [\forall {A : \Universe} {B : \Universe}, (A -> B -> B) -> B -> \List[A] -> B] *)
Definition right := \fun {A : \Universe} {B : \Universe} (f : A -> B -> B) (z : B) (l : \List[A]) .
  (* [l'] is [l] reversed. *)
  let l' := fold.left (\swap (::)) [] l in
  fold.left (\swap f) z l'.

Module left. (* List.fold.left *)

(* List.fold.left.map *)
(* [\forall {A : \Universe} {B : \Universe}, (B -> B -> B) -> B -> (A -> B) -> \List[A] -> B] *)
Definition map
  := \fun {A : \Universe} {B : \Universe} (plus : B -> B -> B) (z : B) (g : A -> B) (l : \List[A]) .
      let f
        : B -> A -> B
        := \fun (acc : B) (a : A) . plus acc (g a) in
      fold.left f z l.

End left. (* List.fold.left *)

End fold. (* List.fold *)

(* List.length *)
(* [\forall {A : \Universe}, \List[A] -> \Nat0.Fast] *)
Definition length := \fun {A : \Universe} (l : \List[A]) .
  fold.left (\fun (n : \Nat0.Fast) (_ : A) . \increment n) Nat0.Fast.Zero l.

#[export]
Instance List_sized
  : \forall {A : \Universe}, Sized \List[A] :=
  \fun (A : \Universe) . ({| Sized.cardinality := @length A |}).

(* List.reverse *)
(* [\forall {A : \Universe}, \List[A] -> \List[A]] *)
Definition reverse := \fun {A : \Universe} (l : \List[A]) .
  fold.left (\swap (::)) [] l.

(* List.concat *)
(* [\forall {A : \Universe}, \List[A] -> \List[A] -> \List[A]] *)
Definition concat := \fun {A : \Universe} (l1 : \List[A]) (l2 : \List[A]) .
  fold.left (\swap (::)) l2 (reverse l1).

#[global]
Notation "( ++ )" := concat
  : principia_list_scope.
#[global]
Notation "l1 ++ l2" := (concat l1 l2)
  : principia_list_scope.

(* [prepend a l] puts [a] before everything in [l]: [Cons] as a function, the
 * element first.
 *)
(* List.prepend *)
(* [\forall {A : \Universe}, A -> \List[A] -> \List[A]] *)
Definition prepend := \fun {A : \Universe} (a : A) (l : \List[A]) . a :: l.

(* List.append *)
(* [\forall {A : \Universe}, A -> \List[A] -> \List[A]] *)
Definition append := \fun {A : \Universe} (a : A) (l : \List[A]) . l ++ (a :: []).

Module Proposition. (* List.Proposition *)

(* [l] has no element. *)
(* List.Proposition.Empty *)
(* [\forall {A : \Universe}, \List[A] -> \Prop] *)
Definition Empty := \fun {A : \Universe} (l : \List[A]) .
  match l with
  | []     => \Verum
  | _ :: _ => \Falsum
  end.

(* [l] has at most [n] elements. *)
(* List.Proposition.Bounded *)
(* [\forall {A : \Universe}, \Nat0 -> \List[A] -> \Prop] *)
Fixpoint Bounded {A : \Universe} (n : \Nat0) (l : \List[A]) {struct l} : \Prop :=
  match l with
  | []      => \Verum
  | _ :: l' =>
      match n with
      | Nat0.Zero       => \Falsum
      | Nat0.Positive p =>
          Bounded
            match p with
            | Nat.One          => Nat0.Zero
            | Nat.Successor n' => Nat0.Positive n'
            end
            l'
      end
  end.

(* [All P] holds when every element satisfies [P], [Any P] when some
 * element does. Both recurse into [\Prop] as membership does: [Nil] gives
 * the neutral proposition, [Cons] a conjunction or a disjunction.
 *)

(* List.Proposition.All *)
(* [\forall {A : \Universe}, (A -> \Prop) -> \List[A] -> \Prop] *)
Fixpoint All {A : \Universe} (P : A -> \Prop) (l : \List[A]) : \Prop :=
  match l with
  | []      => \Verum
  | a :: l' => P a \Conjunction All P l'
  end.

(* List.Proposition.Any *)
(* [\forall {A : \Universe}, (A -> \Prop) -> \List[A] -> \Prop] *)
Fixpoint Any {A : \Universe} (P : A -> \Prop) (l : \List[A]) : \Prop :=
  match l with
  | []      => \Falsum
  | a :: l' => P a \Disjunction Any P l'
  end.

(* Sortedness by the relation [R]: every element stands in [R] to each that follows it,
 * so the relation of an order asks for a strictly increasing list and its reflexive
 * closure for a non-decreasing one. Stated with [Proposition.All] rather than on
 * neighbors, so that a list is checked one element at a time.
 *)
(* List.Proposition.Sorted *)
(* [\forall {A : \Universe}, (A -> A -> \Prop) -> \List[A] -> \Prop] *)
Fixpoint Sorted {A : \Universe} (R : A -> A -> \Prop) (l : \List[A]) : \Prop :=
  match l with
  | []      => \Verum
  | a :: l' => Proposition.All (R a) l' \Conjunction Sorted R l'
  end.

(* The lexicographic order: [l] precedes [m] when they agree up to a place where [l] ends and
 * [m] goes on, or where the element of [l] precedes that of [m].
 *)
(* List.Proposition.Precedes *)
(* [\forall {A : \Universe}, (A -> A -> \Prop) -> \List[A] -> \List[A] -> \Prop] *)
Fixpoint Precedes {A : \Universe} (R : A -> A -> \Prop) (l : \List[A]) (m : \List[A]) : \Prop :=
  match l, m with
  | [],      []      => \Falsum
  | [],      _ :: _  => \Verum
  | _ :: _,  []      => \Falsum
  | a :: l', b :: m' => R a b \Disjunction (a = b \Conjunction Precedes R l' m')
  end.

(* [a] is in [b :: l] when it is [b] or in [l], and nothing is in [ [] ]. *)
(* List.Proposition.BelongsTo *)
(* [\forall {A : \Universe}, A -> \List[A] -> \Prop] *)
Fixpoint BelongsTo {A : \Universe} (a : A) (l : \List[A]) : \Prop :=
  match l with
  | []      => \Falsum
  | b :: l' => a = b \Disjunction BelongsTo a l'
  end.

#[global]
Arguments BelongsTo : simpl never.

End Proposition. (* List.Proposition *)

(* List.map *)
(* [\forall {A : \Universe} {B : \Universe}, (A -> B) -> \List[A] -> \List[B]] *)
Definition map := \fun {A : \Universe} {B : \Universe} (f : A -> B) (l : \List[A]) .
  reverse (fold.left (\swap ((::) \compose f)) [] l).

(* Each element handed to [f], and the lists [f] gives joined in order. *)
(* List.bind *)
(* [\forall {A : \Universe} {B : \Universe}, \List[A] -> (A -> \List[B]) -> \List[B]] *)
Definition bind := \fun {A : \Universe} {B : \Universe} (l : \List[A]) (f : A -> \List[B]) .
  fold.right (\fun (a : A) (r : \List[B]) . f a ++ r) [] l.

(* Each function of [fs] applied to every element of [l], the lists it gives joined in the
 * order of [fs].
 *)
(* List.ap *)
(* [\forall {A : \Universe} {B : \Universe}, \List[A -> B] -> \List[A] -> \List[B]] *)
Definition ap := \fun {A : \Universe} {B : \Universe} (fs : \List[A -> B]) (l : \List[A]) .
  fold.right (\fun (f : A -> B) (r : \List[B]) . map f l ++ r) [] fs.

(* [filter p] keeps the elements [p] answers [true] on, in their order: one
 * pass of [fold.left] puts them in front of an accumulator, reversed, and a
 * second pass reverses them back, without a stack that grows with the list.
 *)
(* List.filter *)
(* [\forall {A : \Universe}, (A -> \Bool) -> \List[A] -> \List[A]] *)
Definition filter := \fun {A : \Universe} (p : A -> \Bool) (l : \List[A]) .
  reverse
    (fold.left
      (\fun (r : \List[A]) (a : A) .
        match p a with
        | true  => a :: r
        | false => r
        end)
      [] l).

(* List.head *)
(* [\forall {A : \Universe}, \List[A] -> Option A] *)
Definition head := \fun {A : \Universe} (l : \List[A]) .
  match l with
  | []     => None
  | a :: _ => Some a
  end.

(* List.tail *)
(* [\forall {A : \Universe}, \List[A] -> Option \List[A]] *)
Definition tail := \fun {A : \Universe} (l : \List[A]) .
  match l with
  | []      => None
  | _ :: l' => Some l'
  end.

(* List.last *)
(* [\forall {A : \Universe}, \List[A] -> Option A] *)
Definition last := \fun {A : \Universe} (l : \List[A]) . head (reverse l).

(* List.initial *)
(* [\forall {A : \Universe}, \List[A] -> Option \List[A]] *)
Definition initial := \fun {A : \Universe} (l : \List[A]) .
  reverse \map (tail (reverse l)).

(* [l] without its first element; the empty list stays empty. *)
(* List.pop *)
(* [\forall {A : \Universe}, \List[A] -> \List[A]] *)
Definition pop := \fun {A : \Universe} (l : \List[A]) .
  match l with
  | []      => []
  | _ :: l' => l'
  end.

Module Law1. (* List.Law *)

Module concatenation1. (* List.Law.concatenation *)

Module accumulator. (* List.Law.concatenation.accumulator *)

(* Reversing [l] onto [m] and the result onto [k] reverses [m] onto [l ++ k]. *)
(* List.Law.concatenation.accumulator.generality *)
Theorem generality
  : \forall {A : \Universe} (k : \List[A]) (m : \List[A]) (l : \List[A]),
      fold.left (\swap (::)) k
        (fold.left (\swap (::)) m l)
      = fold.left (\swap (::)) (l ++ k) m.
Proof.
  intros A k m l.
  extro m.
  match l with | | a l' by IH end by List.induction.
  - intro m.
    quod idem est.
  - intro m.
    euclid fold.left (\swap (::)) k
      (fold.left (\swap (::)) m (a :: l'))
      = fold.left (\swap (::)) k
          (fold.left (\swap (::)) (a :: m) l')
          per definitionem
      = fold.left (\swap (::)) (l' ++ k) (a :: m)
          per IH (a :: m)
      = fold.left (\swap (::))
          (fold.left (\swap (::)) (l' ++ k) (a :: [])) m
          per definitionem
      = fold.left (\swap (::))
          (fold.left (\swap (::)) k
            (fold.left (\swap (::)) (a :: []) l'))
          m
          per IH (a :: [])
      = fold.left (\swap (::)) ((a :: l') ++ k) m
          per definitionem.
Qed.

End accumulator. (* List.Law.concatenation.accumulator *)

Module case. (* List.Law.concatenation.case *)

(* List.Law.concatenation.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (a : A) (l1 : \List[A]) (l2 : \List[A]),
      (a :: l1) ++ l2 = a :: (l1 ++ l2).
Proof.
  intros A a l1 l2.
  euclid (a :: l1) ++ l2
    = fold.left (\swap (::)) l2
        (fold.left (\swap (::)) (a :: []) l1)
        per definitionem
    = fold.left (\swap (::)) (l1 ++ l2) (a :: [])
        per concatenation1.accumulator.generality l2 (a :: []) l1
    = a :: (l1 ++ l2)
        per definitionem.
Qed.

End case. (* List.Law.concatenation.case *)

End concatenation1. (* List.Law.concatenation *)

Module length. (* List.Law.length *)

Module accumulator. (* List.Law.length.accumulator *)

(* Counting onto [k] adds the length of the list to [k]. *)
(* List.Law.length.accumulator.generality *)
Theorem generality
  : \forall {A : \Universe} (k : \Nat0.Fast) (l : \List[A]),
      fold.left (\fun (n : \Nat0.Fast) (_ : A) . \increment n) k l = (\cardinality l) \add k.
Proof.
  intros A k l.
  extro k.
  match l with | | a l' by IH end by List.induction.
  - intro k.
    quod idem est.
  - intro k.
    lemma shift
      : (\cardinality l') \add (\increment k)
        = ((\cardinality l') \add (\increment Nat0.Fast.Zero)) \add k.
    { mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
      let x := (\cardinality l') \into \Nat0 in |- *.
      let y := k \into \Nat0 in |- *.
      euclid x \add (\increment y)
        = x \add (1%n0 \add y)              per Nat0.Law.incrementation.specification y
        = (x \add 1%n0) \add y              per Nat0.Law.addition.associativity x 1%n0 y
        = (x \add (1%n0 \add 0%n0)) \add y  per Nat0.Law.addition.right.identity 1%n0
        = (x \add (\increment 0%n0)) \add y per Nat0.Law.incrementation.specification 0%n0. }
    euclid fold.left (\fun (n : \Nat0.Fast) (_ : A) . \increment n) k (a :: l')
      = fold.left (\fun (n : \Nat0.Fast) (_ : A) . \increment n) (\increment k) l'
          per definitionem
      = (\cardinality l') \add (\increment k)                       per IH (\increment k)
      = ((\cardinality l') \add (\increment Nat0.Fast.Zero)) \add k per shift
      = (fold.left (\fun (n : \Nat0.Fast) (_ : A) . \increment n) (\increment Nat0.Fast.Zero) l')
          \add k
          per IH (\increment Nat0.Fast.Zero)
      = (\cardinality (a :: l')) \add k                            per definitionem.
Qed.

End accumulator. (* List.Law.length.accumulator *)

Module case. (* List.Law.length.case *)

(* List.Law.length.case.base *)
Theorem base : \forall {A : \Universe}, \cardinality (@List.Nil A) = Nat0.Fast.Zero.
Proof.
  intro A.
  quod idem est.
Qed.

(* The length of [a :: l] is one more than the length of [l]. *)
(* List.Law.length.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (a : A) (l : \List[A]), \cardinality (a :: l) = \increment (\cardinality l).
Proof.
  intros A a l.
  lemma one : (\cardinality l) \add (\increment Nat0.Fast.Zero) = \increment (\cardinality l).
  { mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    let x := (\cardinality l) \into \Nat0 in |- *.
    euclid x \add (\increment 0%n0)
      = x \add (1%n0 \add 0%n0) per Nat0.Law.incrementation.specification 0%n0
      = x \add 1%n0            per Nat0.Law.addition.right.identity 1%n0
      = 1%n0 \add x            per Nat0.Law.addition.commutativity x 1%n0
      = \increment x           per Nat0.Law.incrementation.specification x. }
  euclid \cardinality (a :: l)
    = fold.left (\fun (n : \Nat0.Fast) (_ : A) . \increment n) (\increment Nat0.Fast.Zero) l
        per definitionem
    = (\cardinality l) \add (\increment Nat0.Fast.Zero)
        per length.accumulator.generality (\increment Nat0.Fast.Zero) l
    = \increment (\cardinality l) per one.
Qed.

End case. (* List.Law.length.case *)

Module additivity. (* List.Law.length.additivity *)

Module over. (* List.Law.length.additivity.over *)

(* List.Law.length.additivity.over.concatenation *)
Theorem concatenation
  : \forall {A : \Universe} (l1 : \List[A]) (l2 : \List[A]),
      \cardinality (l1 ++ l2) = \cardinality l1 \add \cardinality l2.
Proof.
  intros A l1 l2.
  match l1 with | | a l1' by IH end by List.induction; try? [quod idem est].
  lemma shift
    : \increment ((\cardinality l1') \add (\cardinality l2))
      = (\increment (\cardinality l1')) \add (\cardinality l2).
  { mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    let x := (\cardinality l1') \into \Nat0 in |- *.
    let y := (\cardinality l2) \into \Nat0 in |- *.
    euclid \increment (x \add y)
      = 1%n0 \add (x \add y)  per Nat0.Law.incrementation.specification (x \add y)
      = (1%n0 \add x) \add y  per Nat0.Law.addition.associativity 1%n0 x y
      = (\increment x) \add y per Nat0.Law.incrementation.specification x. }
  euclid \cardinality ((a :: l1') ++ l2)
    = \cardinality (a :: (l1' ++ l2))                        per concatenation1.case.recurrence a l1' l2
    = \increment (\cardinality (l1' ++ l2))                   per length.case.recurrence a (l1' ++ l2)
    = \increment ((\cardinality l1') \add (\cardinality l2)) per IH
    = (\increment (\cardinality l1')) \add (\cardinality l2) per shift
    = (\cardinality (a :: l1')) \add (\cardinality l2)       per length.case.recurrence a l1'.
Qed.

End over. (* List.Law.length.additivity.over *)

End additivity. (* List.Law.length.additivity *)

(* List.Law.length.catamorphism *)
Theorem catamorphism
  : \forall {A : \Universe} (l : \List[A]),
      \cardinality l
      = fold.right ((\left) (\increment))
                  Nat0.Fast.Zero
                  l.
Proof.
  intros A l.
  lemma shift
    : \forall (k : \Nat0.Fast) (m : \List[A]),
        fold.left (\fun (n : \Nat0.Fast) (_ : A) . \increment n) (\increment k) m
        = \increment (fold.left (\fun (n : \Nat0.Fast) (_ : A) . \increment n) k m).
  {
    intros k m.
    extro k.
    match m with | | b m' by IH end by List.induction.
    - intro k.
      quod idem est.
    - intro k.
      ipso (IH (\increment k)).
  }
  lemma swap
    : \forall (k : \Nat0.Fast) (m : \List[A]),
        fold.left (\fun (n : \Nat0.Fast) (_ : A) . \increment n) k
          (fold.left (\swap (::)) m l)
        = fold.left (\fun (n : \Nat0.Fast) (_ : A) . \increment n)
            (fold.left (\fun (n : \Nat0.Fast) (_ : A) . \increment n) k m) l.
  {
    match l with | | a l' by IH end by List.induction.
    - intros k m.
      quod idem est.
    - intros k m.
      ipso
        (trans (IH k (a :: m)),
          (congru
            (\fun (x : \Nat0.Fast) . fold.left (\fun (n : \Nat0.Fast) (_ : A) . \increment n) x l'),
            (shift k m))).
  }
  ipso (symm (swap Nat0.Fast.Zero [])).
Qed.

Module suffix. (* List.Law.length.suffix *)

(* A suffix that leaves out at least the element before it is shorter. *)
(* List.Law.length.suffix.strictness *)
Theorem strictness
  : \forall {A : \Universe} (l : \List[A]) (a : A) (r : \List[A]),
      (\forsome (q : \List[A]), l = q ++ a :: r) -> \cardinality r < \cardinality l.
Proof.
  intros A l a r h.
  match h with | introduction q e end.
  leibniz e in |- *.
  leibniz
    -> (length.additivity.over.concatenation q (a :: r)),
    -> (length.case.recurrence a r)
    in |- *.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
  let x := (\cardinality r) \into \Nat0 in |- *.
  let y := (\cardinality q) \into \Nat0 in |- *.
  let proof below := Nat0.Law.incrementation.order.extensivity x.
  let proof within := Nat0.Law.addition.right.order.extensivity y (\increment x).
  apply \delta-reduction ( _ <= _ )%n0 to within.
  match within with | same | smaller end.
  - leibniz (symm same) in |- *.
    ipso below.
  - ipso (Nat0.Law.order.strict.transitivity below smaller).
Qed.

End suffix. (* List.Law.length.suffix *)

End length. (* List.Law.length *)

End Law1. (* List.Law *)
Import Law1.

(* The well-foundedness of the walk by [head] and [pop]: each [pop] of a list with a [head]
 * leaves a shorter list, and [Nat0.Fast]'s [<] is well founded. It ends in [Defined] so that a
 * walk computes.
 *)
(* List.wf *)
Theorem wf
  : \forall {A : \Universe},
      WF
        (\fun (l' : \List[A]) (l : \List[A]) .
          \forsome (a : A), head l = Some a \Conjunction pop l = l').
Proof.
  intros A.
  lemma decrease
    : \forall (l' : \List[A]) (l : \List[A]),
        (\forsome (a : A), head l = Some a \Conjunction pop l = l')
        -> (\cardinality l' < \cardinality l)%nat0_fast.
  {
    intros l' l h.
    match h with | a e end.
    match e with | found popped end.
    match l with | | b m end; try? [quod est absurdum].
    let proof later
      : m = l'
      := popped.
    leibniz (symm later) in |- *.
    leibniz (Law1.length.case.recurrence b m) in |- *.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    ipso (Nat0.Law.incrementation.order.extensivity _).
  }
  lemma reach
    : \forall (b : \Nat0.Fast),
        Accessible (<)%nat0_fast b ->
        \forall (l : \List[A]),
          (length l < b)%nat0_fast ->
          Accessible
            (\fun (l' : \List[A]) (l : \List[A]) .
              \forsome (a : A), head l = Some a \Conjunction pop l = l')
            l.
  {
    lemma descent
      : Induction.Step (<)%nat0_fast
          (\fun (b : \Nat0.Fast) .
            \forall (l : \List[A]),
              (length l < b)%nat0_fast ->
              Accessible
                (\fun (l' : \List[A]) (l : \List[A]) .
                  \forsome (a : A), head l = Some a \Conjunction pop l = l')
                l).
    {
      intros b recurse l r.
      let proof facto := Accessible.introduction
        (\fun (y : \List[A]) (h : \forsome (a : A), head l = Some a \Conjunction pop l = y) .
          recurse (length l) r y (decrease y l h)).
      ipso facto.
    }
    intros b a.
    ipso (Accessible.recursion descent b a).
  }
  ipso {| WF.accessibility :=
            \fun (l : \List[A]) .
              Accessible.introduction
                (\fun (y : \List[A]) (h : \forsome (a : A), head l = Some a \Conjunction pop l = y) .
                  reach (length l) (WF.accessibility (length l)) y (decrease y l h)) |}.
Defined.

(* The walk by [head] and [pop] as an iterator. A [Definition], not an instance, so that a state
 * of type [List A] iterates only where an [Iterable] instance names it.
 *)
(* List.iterator *)
(* [\forall {A : \Universe}, Iterator \List[A] A] *)
Definition iterator := \fun {A : \Universe} .
  ({| Iterator.curr := @head A
    ; Iterator.next := @pop A
    ; Iterator.wf   := @wf A |} : Iterator \List[A] A).

(* List.zip *)
(* [\forall {A : \Universe} {B : \Universe}, \List[A] -> \List[B] -> \List[A \Product B]] *)
Definition zip := \fun {A : \Universe} {B : \Universe} (l1 : \List[A]) (l2 : \List[B]) .
  (fix go (m1 : \List[A]) (m2 : \List[B]) (r : \List[A \Product B]) : \List[A \Product B] :=
    match m1, m2 with
    | a :: m1', b :: m2' => go m1' m2' ((a \product b) :: r)
    | [], _              => reverse r
    | _ :: _, []         => reverse r
    end)
    l1 l2 [].

Module zip. (* List.zip *)

(* [f] applied to the elements of [l1] and [l2] in step, the first of each,
 * then the second, and so on; it stops with the shorter list, as [zip].
 *)
(* List.zip.f *)
(* [\forall {A : \Universe} {B : \Universe} {C : \Universe}, (A -> B -> C) -> \List[A] -> \List[B] -> \List[C]]
 *)
Definition f
  := \fun {A : \Universe} {B : \Universe} {C : \Universe} (f : A -> B -> C) (l1 : \List[A]) (l2 : \List[B]) .
  (fix go (m1 : \List[A]) (m2 : \List[B]) (r : \List[C]) : \List[C] :=
    match m1, m2 with
    | a :: m1', b :: m2' => go m1' m2' (f a b :: r)
    | [], _              => reverse r
    | _ :: _, []         => reverse r
    end)
    l1 l2 [].

End zip. (* List.zip *)

(* The two projections mapped over the list, so the laws of [map] carry
 * over.
 *)
(* List.unzip *)
(* [\forall {A : \Universe} {B : \Universe}, \List[A \Product B] -> \List[A] \Product \List[B]] *)
Definition unzip := \fun {A : \Universe} {B : \Universe} (l : \List[A \Product B]) .
  ((map \pi_1 l) \product (map \pi_2 l)).

(* Splits a list into the elements [p] accepts and the ones it rejects, each half in the order
 * of [l].
 *)
(* List.partition *)
(* [\forall {A : \Universe}, (A -> \Bool) -> \List[A] -> \List[A] \Product \List[A]] *)
Definition partition := \fun {A : \Universe} (p : A -> \Bool) (l : \List[A]) .
  fold.right
    (\fun (a : A) (s : \List[A] \Product \List[A]) .
      match s with
      | (yes \product no) =>
          match p a with
          | true  => ((a :: yes) \product no)
          | false => (yes \product (a :: no))
          end
      end)
    ([] \product []) l.

(* Indexing from [Nat0.Fast.Zero]: [get i l] is the element [i] places from
 * the front, [None] past the end. Recursion is on the list; each step down it
 * takes one from the index, a borrow that stops at its lowest 1 bit.
 *)
(* List.get *)
(* [\forall {A : \Universe}, \Nat0.Fast -> \List[A] -> Option A] *)
Fixpoint get {A : \Universe} (i : \Nat0.Fast) (l : \List[A]) {struct l} : Option A :=
  match l with
  | []      => None
  | a :: l' =>
      match i with
      | Nat0.Fast.Zero       => Some a
      | Nat0.Fast.Positive _ => get (Nat0.Fast.sub.saturating i 1) l'
      end
  end.

(* [l] with the element at place [i] made [b]; past the end, [l] itself. *)
(* List.set *)
(* [\forall {A : \Universe}, \Nat0.Fast -> A -> \List[A] -> \List[A]] *)
Definition set := \fun {A : \Universe} (i : \Nat0.Fast) (b : A) (l : \List[A]) .
  (fix go (k : \Nat0.Fast) (m : \List[A]) (r : \List[A]) {struct m} : \List[A] :=
    match m with
    | []      => reverse r
    | a :: m' =>
        match k with
        | Nat0.Fast.Zero       => fold.left (\swap (::)) (b :: m') r
        | Nat0.Fast.Positive _ => go (Nat0.Fast.sub.saturating k 1) m' (a :: r)
        end
    end)
    i l [].

#[global]
Arguments set : simpl never.

(* [l] without the element at place [i]; past the end, [l] itself. *)
(* List.remove *)
(* [\forall {A : \Universe}, \Nat0.Fast -> \List[A] -> \List[A]] *)
Definition remove := \fun {A : \Universe} (i : \Nat0.Fast) (l : \List[A]) .
  (fix go (k : \Nat0.Fast) (m : \List[A]) (r : \List[A]) {struct m} : \List[A] :=
    match m with
    | []      => reverse r
    | a :: m' =>
        match k with
        | Nat0.Fast.Zero       => fold.left (\swap (::)) m' r
        | Nat0.Fast.Positive _ => go (Nat0.Fast.sub.saturating k 1) m' (a :: r)
        end
    end)
    i l [].

#[global]
Arguments remove : simpl never.

(* [take n l] is the first [n] elements, all of [l] when there are fewer;
 * [drop n l] is what is left. Both recurse on the list, taking one from the
 * count at each step, as [get] does.
 *)
(* List.take *)
(* [\forall {A : \Universe}, \Nat0.Fast -> \List[A] -> \List[A]] *)
Definition take := \fun {A : \Universe} (n : \Nat0.Fast) (l : \List[A]) .
  (fix go (k : \Nat0.Fast) (m : \List[A]) (r : \List[A]) {struct m} : \List[A] :=
    match m with
    | []      => reverse r
    | a :: m' =>
        match k with
        | Nat0.Fast.Zero       => reverse r
        | Nat0.Fast.Positive _ => go (Nat0.Fast.sub.saturating k 1) m' (a :: r)
        end
    end)
    n l [].

Module take. (* List.take *)

(* The elements of [l] before its first element [p] answers [false] on. *)
(* List.take.while *)
(* [\forall {A : \Universe}, (A -> \Bool) -> \List[A] -> \List[A]] *)
Definition while := \fun {A : \Universe} (p : A -> \Bool) (l : \List[A]) .
  (fix go (m : \List[A]) (r : \List[A]) {struct m} : \List[A] :=
    match m with
    | []      => reverse r
    | a :: m' =>
        match p a with
        | true  => go m' (a :: r)
        | false => reverse r
        end
    end)
    l [].

#[global]
Arguments while : simpl never.

End take. (* List.take *)

(* List.drop *)
(* [\forall {A : \Universe}, \Nat0.Fast -> \List[A] -> \List[A]] *)
Fixpoint drop {A : \Universe} (n : \Nat0.Fast) (l : \List[A]) : \List[A] :=
  match l with
  | []      => []
  | a :: l' =>
      match n with
      | Nat0.Fast.Zero       => a :: l'
      | Nat0.Fast.Positive _ => drop (Nat0.Fast.sub.saturating n 1) l'
      end
  end.

Module drop. (* List.drop *)

(* [l] from its first element [p] answers [false] on. *)
(* List.drop.while *)
(* [\forall {A : \Universe}, (A -> \Bool) -> \List[A] -> \List[A]] *)
Fixpoint while {A : \Universe} (p : A -> \Bool) (l : \List[A]) : \List[A] :=
  match l with
  | []      => []
  | a :: l' =>
      match p a with
      | true  => while p l'
      | false => l
      end
  end.

End drop. (* List.drop *)

(* The first [n] elements of [l], and the rest of it. *)
(* List.split *)
(* [\forall {A : \Universe}, \Nat0.Fast -> \List[A] -> \List[A] \Product \List[A]] *)
Definition split := \fun {A : \Universe} (n : \Nat0.Fast) (l : \List[A]) .
  ((take n l) \product (drop n l)).

Module repeat. (* List.repeat *)

(* [repeat.nat k a] is [a] repeated [k] times, one element for each step
 * of the unary [k].
 *)
(* List.repeat.nat *)
(* [\forall {A : \Universe}, \Nat -> A -> \List[A]] *)
Definition nat := \fun {A : \Universe} (k : \Nat) (a : A) .
  (fix go (j : \Nat) (r : \List[A]) : \List[A] :=
    match j with
    | Nat.One          => a :: r
    | Nat.Successor j' => go j' (a :: r)
    end)
    k [].

End repeat. (* List.repeat *)

(* [repeat n a] is [a] repeated [n] times. [Nat0.Fast.Zero] gives [Nil]; a
 * positive count is read from its bits, the lowest first: [block] holds [a]
 * as many times as the place of the bit, doubled at each bit, and is added
 * to the result where the bit is one, so the steps are as many as the bits.
 *)
(* List.repeat *)
(* [\forall {A : \Universe}, \Nat0.Fast -> A -> \List[A]] *)
Definition repeat := \fun {A : \Universe} (n : \Nat0.Fast) (a : A) .
  match n with
  | Nat0.Fast.Zero       => []
  | Nat0.Fast.Positive p =>
      (fix go (q : \Nat.Fast) (block : \List[A]) (r : \List[A]) : \List[A] :=
        match q with
        | Nat.Fast.Unity        => block ++ r
        | Nat.Fast.AppendZero b => go b (block ++ block) r
        | Nat.Fast.AppendOne b  => go b (block ++ block) (block ++ r)
        end)
        p (a :: []) []
  end.

(* The sum of the elements of [l], from the identity [zero] of [\add]. *)
(* List.sum *)
(* [\forall {A : \Universe} {I : Add A A A} {zero : A}, Monoid (\add) zero -> \List[A] -> A] *)
Definition sum
  := \fun {A : \Universe} {I : Add A A A} {zero : A} {M : Monoid (\add) zero} (l : \List[A]) .
  fold.left (\add) zero l.

(* The product of the elements of [l], from the identity [one] of [\mul]. *)
(* List.product *)
(* [\forall {A : \Universe} {I : Mul A A A} {one : A}, Monoid (\mul) one -> \List[A] -> A] *)
Definition product
  := \fun {A : \Universe} {I : Mul A A A} {one : A} {M : Monoid (\mul) one} (l : \List[A]) .
  fold.left (\mul) one l.

(* [count p l] is how many elements [p] answers [true] on. *)
(* List.count *)
(* [\forall {A : \Universe}, (A -> \Bool) -> \List[A] -> \Nat0.Fast] *)
Definition count := \fun {A : \Universe} (p : A -> \Bool) (l : \List[A]) .
  fold.left
    (\fun (k : \Nat0.Fast) (a : A) .
      match p a with
      | true  => \increment k
      | false => k
      end)
    Nat0.Fast.Zero l.

(* Operations on sorted lists, each keeping its list sorted. [insert] and [merge] keep an
 * element that is there already; [insert_if_absent], [union] and those after them work on
 * strictly increasing lists and keep them so.
 *)
Module sorted. (* List.sorted *)

Module insert. (* List.sorted.insert *)

(* Insertion sort, relative to a comparison [ordering] that answers [true] when
 * its first argument may come first. [under] walks past every element that
 * may precede [a] and puts [a] in front of the first that may not.
 *)
(* List.sorted.insert.under *)
(* [\forall {A : \Universe}, (A -> A -> \Bool) -> A -> \List[A] -> \List[A]] *)
Definition under := \fun {A : \Universe} (ordering : A -> A -> \Bool) (a : A) (l : \List[A]) .
  (fix go (m : \List[A]) (r : \List[A]) : \List[A] :=
    match m with
    | []      => fold.left (\swap (::)) (a :: []) r
    | b :: m' =>
        match ordering a b with
        | true  => fold.left (\swap (::)) (a :: m) r
        | false => go m' (b :: r)
        end
    end)
    l [].

End insert. (* List.sorted.insert *)

(* [a] put in front of the first element of [l] above it, by the order of the elements. *)
(* List.sorted.insert *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> A -> \List[A] -> \List[A]]
 *)
Definition insert
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (a : A)
      (l : \List[A]) .
  sorted.insert.under (\precedes_or_equal_to) a l.

Module merge. (* List.sorted.merge *)

(* Of the first elements of [l1] and [l2], the one of [l1] goes first when
 * [ordering] lets it; the inner [fix] walks [l2] while [l1] stays, so each recursion
 * is on one list.
 *)
(* List.sorted.merge.under *)
(* [\forall {A : \Universe}, (A -> A -> \Bool) -> \List[A] -> \List[A] -> \List[A]] *)
Definition under
  := \fun {A : \Universe} (ordering : A -> A -> \Bool) (l1 : \List[A]) (l2 : \List[A]) .
  (fix go (m1 : \List[A]) (m2 : \List[A]) (r : \List[A]) {struct m1} : \List[A] :=
    match m1 with
    | []       => fold.left (\swap (::)) m2 r
    | a :: m1' =>
        (fix walk (k : \List[A]) (r : \List[A]) : \List[A] :=
          match k with
          | []      => fold.left (\swap (::)) m1 r
          | b :: k' =>
              match ordering a b with
              | true  => go m1' k (a :: r)
              | false => walk k' (b :: r)
              end
          end)
          m2 r
    end)
    l1 l2 [].

End merge. (* List.sorted.merge *)

(* [l1] and [l2] merged by the order of the elements, the element of [l1] first of two equal. *)
(* List.sorted.merge *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> \List[A] -> \List[A] -> \List[A]]
 *)
Definition merge
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (l1 : \List[A])
      (l2 : \List[A]) .
  sorted.merge.under (\precedes_or_equal_to) l1 l2.

(* [l] with [a] put in its place; a list that holds [a] is left as it is. *)
(* List.sorted.insert_if_absent *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> A -> \List[A] -> \List[A]]
 *)
Definition insert_if_absent
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (a : A)
      (l : \List[A]) .
  (fix go (m : \List[A]) (r : \List[A]) : \List[A] :=
    match m with
    | []      => fold.left (\swap (::)) (a :: []) r
    | b :: m' =>
        match (a <=> b) with
        | Comparison.Less    => fold.left (\swap (::)) (a :: m) r
        | Comparison.Equal   => fold.left (\swap (::)) m r
        | Comparison.Greater => go m' (b :: r)
        end
    end)
    l [].

(* [l] without [a], walked no further than the place of [a]. *)
(* List.sorted.remove *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> A -> \List[A] -> \List[A]]
 *)
Definition remove
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (a : A)
      (l : \List[A]) .
  (fix go (m : \List[A]) (r : \List[A]) : \List[A] :=
    match m with
    | []      => reverse r
    | b :: m' =>
        match (a <=> b) with
        | Comparison.Less    => fold.left (\swap (::)) m r
        | Comparison.Equal   => fold.left (\swap (::)) m' r
        | Comparison.Greater => go m' (b :: r)
        end
    end)
    l [].

(* The elements of [l] or of [m]. The two lists are walked together, the smaller of their
 * first elements taken first; the inner [fix] walks [m] while [l] stays, so each recursion is
 * on one list.
 *)
(* List.sorted.union *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> \List[A] -> \List[A] -> \List[A]]
 *)
Definition union
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (l : \List[A])
      (m : \List[A]) .
  (fix go (l : \List[A]) (m : \List[A]) (r : \List[A]) {struct l} : \List[A] :=
    match l with
    | []      => fold.left (\swap (::)) m r
    | a :: l' =>
        (fix walk (k : \List[A]) (r : \List[A]) : \List[A] :=
          match k with
          | []      => fold.left (\swap (::)) l r
          | b :: k' =>
              match (a <=> b) with
              | Comparison.Less    => go l' k (a :: r)
              | Comparison.Equal   => go l' k' (a :: r)
              | Comparison.Greater => walk k' (b :: r)
              end
          end)
          m r
    end)
    l m [].

(* The elements of both [l] and [m], the two lists walked together. *)
(* List.sorted.intersection *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> \List[A] -> \List[A] -> \List[A]]
 *)
Definition intersection
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (l : \List[A])
      (m : \List[A]) .
  (fix go (l : \List[A]) (m : \List[A]) (r : \List[A]) {struct l} : \List[A] :=
    match l with
    | []      => reverse r
    | a :: l' =>
        (fix walk (k : \List[A]) (r : \List[A]) : \List[A] :=
          match k with
          | []      => reverse r
          | b :: k' =>
              match (a <=> b) with
              | Comparison.Less    => go l' k r
              | Comparison.Equal   => go l' k' (a :: r)
              | Comparison.Greater => walk k' r
              end
          end)
          m r
    end)
    l m [].

(* The elements of [l] that are not in [m], the two lists walked together. *)
(* List.sorted.difference *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> \List[A] -> \List[A] -> \List[A]]
 *)
Definition difference
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (l : \List[A])
      (m : \List[A]) .
  (fix go (l : \List[A]) (m : \List[A]) (r : \List[A]) {struct l} : \List[A] :=
    match l with
    | []      => reverse r
    | a :: l' =>
        (fix walk (k : \List[A]) (r : \List[A]) : \List[A] :=
          match k with
          | []      => fold.left (\swap (::)) l r
          | b :: k' =>
              match (a <=> b) with
              | Comparison.Less    => go l' k (a :: r)
              | Comparison.Equal   => go l' k' r
              | Comparison.Greater => walk k' r
              end
          end)
          m r
    end)
    l m [].

(* [l] with each run of equal neighbors kept once, so a list increasing but for repeats
 * becomes strictly increasing.
 *)
(* List.sorted.deduplicate *)
(* [\forall {A : \Universe} {E : Comparable A}, \List[A] -> \List[A]] *)
Definition deduplicate := \fun {A : \Universe} {E : Comparable A} (l : \List[A]) .
  fold.right
    (\fun (a : A) (r : \List[A]) .
      match r with
      | []     => a :: []
      | b :: _ =>
          match (a == b) with
          | true  => r
          | false => a :: r
          end
      end)
    [] l.

End sorted. (* List.sorted *)

Module sort. (* List.sort *)

Module insertion. (* List.sort.insertion *)

(* List.sort.insertion.under *)
(* [\forall {A : \Universe}, (A -> A -> \Bool) -> \List[A] -> \List[A]] *)
Definition under := \fun {A : \Universe} (ordering : A -> A -> \Bool) (l : \List[A]) .
  fold.right (\fun (a : A) (r : \List[A]) . List.sorted.insert.under ordering a r) [] l.

End insertion. (* List.sort.insertion *)

(* The elements of [l], which may stand in any order, arranged by the order of
 * the elements: an insertion sort.
 *)
(* List.sort.insertion *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> \List[A] -> \List[A]]
 *)
Definition insertion
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (l : \List[A]) .
  sort.insertion.under (\precedes_or_equal_to) l.

Module merge. (* List.sort.merge *)

Module step. (* List.sort.merge.step *)

(* [l] added to a stack of sorted runs as a carry to a binary number: an
 * empty place takes it, a full one is merged with it, left empty, and the
 * merge passed on to the next place.
 *)
(* List.sort.merge.step.under *)
(* [\forall {A : \Universe}, (A -> A -> \Bool) -> \List[A] -> \List[\List[A]] -> \List[\List[A]]] *)
Definition under
  := \fun {A : \Universe} (ordering : A -> A -> \Bool) (l : \List[A]) (s : \List[\List[A]]) .
  (fix go (c : \List[A]) (t : \List[\List[A]]) (r : \List[\List[A]]) : \List[\List[A]] :=
    match t with
    | []      => fold.left (\swap (::)) (c :: []) r
    | m :: t' =>
        match m with
        | []     => fold.left (\swap (::)) (c :: t') r
        | _ :: _ => go (List.sorted.merge.under ordering c m) t' ([] :: r)
        end
    end)
    l s [].

End step. (* List.sort.merge.step *)

(* [l] added to a stack of sorted runs, by the order of the elements. *)
(* List.sort.merge.step *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> \List[A] -> \List[\List[A]] -> \List[\List[A]]]
 *)
Definition step
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (l : \List[A])
    (s : \List[\List[A]]) .
  sort.merge.step.under (\precedes_or_equal_to) l s.

(* Bottom-up merge sort: every element enters the stack as a run of one, and the
 * runs left on the stack are merged from the last. Each recursion is
 * structural, on the list or on the stack, so no fuel and no well-founded
 * order is needed.
 *)
(* List.sort.merge.under *)
(* [\forall {A : \Universe}, (A -> A -> \Bool) -> \List[A] -> \List[A]] *)
Definition under := \fun {A : \Universe} (ordering : A -> A -> \Bool) (l : \List[A]) .
  fold.right (List.sorted.merge.under ordering) []
    (fold.right (\fun (a : A) (s : \List[\List[A]]) . sort.merge.step.under ordering (a :: []) s) []
      l).

End merge. (* List.sort.merge *)

(* The elements of [l], which may stand in any order, arranged by the order of
 * the elements: a merge sort.
 *)
(* List.sort.merge *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> \List[A] -> \List[A]]
 *)
Definition merge
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (l : \List[A]) .
  sort.merge.under (\precedes_or_equal_to) l.

End sort. (* List.sort *)

Module range. (* List.range *)

(* [range.inclusive start stop] reaches [stop] itself: it is [range] run one
 * further, as [ranging.inclusive.specification] states, and is written as
 * [range] is.
 *)
(* List.range.inclusive *)
(* [\Nat0.Fast -> \Nat0.Fast -> \List[\Nat0.Fast]] *)
Definition inclusive := \fun (start : \Nat0.Fast) (stop : \Nat0.Fast) .
  reverse
    (\pi_2
      (fold.left
        (\fun (s : \Nat0.Fast \Product \List[\Nat0.Fast]) (_ : \Unit) .
          match s with
          | (k \product r) => ((\increment k) \product (k :: r))
          end)
        (start \product [])
        (repeat (Nat0.Fast.sub.saturating (\increment stop) start) Unit.introduction))).

End range. (* List.range *)

(* [range start stop] counts up from [start] and stops before [stop]: a walk
 * down a list as long as the difference of the two, each number the one
 * before it incremented. The subtraction is truncated, so a [stop] at or below
 * [start] leaves nothing to walk and the range is empty.
 *)
(* List.range *)
(* [\Nat0.Fast -> \Nat0.Fast -> \List[\Nat0.Fast]] *)
Definition range := \fun (start : \Nat0.Fast) (stop : \Nat0.Fast) .
  reverse
    (\pi_2
      (fold.left
        (\fun (s : \Nat0.Fast \Product \List[\Nat0.Fast]) (_ : \Unit) .
          match s with
          | (k \product r) => ((\increment k) \product (k :: r))
          end)
        (start \product [])
        (repeat (Nat0.Fast.sub.saturating stop start) Unit.introduction))).

Module get. (* List.get *)

Module maximum. (* List.get.maximum *)

(* [ordering a b] answers whether [a] may precede [b]; it is the comparison
 * [sorted.insert.under] and [sort.insertion.under] take. The maximum of a list is the
 * later of its head and the maximum of its tail, so the empty list has none.
 *)
(* List.get.maximum.under *)
(* [\forall {A : \Universe}, (A -> A -> \Bool) -> \List[A] -> Option A] *)
Definition under := \fun {A : \Universe} (ordering : A -> A -> \Bool) (l : \List[A]) .
  fold.right
    (\fun (a : A) (r : Option A) .
      match r with
      | None   => Some a
      | Some m =>
          match ordering a m with
          | true  => Some m
          | false => Some a
          end
      end)
    None l.

End maximum. (* List.get.maximum *)

(* The greatest element of [l] by the order of the elements, none for the empty list. *)
(* List.get.maximum *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> \List[A] -> Option A]
 *)
Definition maximum
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (l : \List[A]) .
  get.maximum.under (\precedes_or_equal_to) l.

Module minimum. (* List.get.minimum *)

(* List.get.minimum.under *)
(* [\forall {A : \Universe}, (A -> A -> \Bool) -> \List[A] -> Option A] *)
Definition under := \fun {A : \Universe} (ordering : A -> A -> \Bool) (l : \List[A]) .
  fold.right
    (\fun (a : A) (r : Option A) .
      match r with
      | None   => Some a
      | Some m =>
          match ordering a m with
          | true  => Some a
          | false => Some m
          end
      end)
    None l.

End minimum. (* List.get.minimum *)

(* The least element of [l] by the order of the elements, none for the empty list. *)
(* List.get.minimum *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> \List[A] -> Option A]
 *)
Definition minimum
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (l : \List[A]) .
  get.minimum.under (\precedes_or_equal_to) l.

End get. (* List.get *)

Module precedes. (* List.precedes *)

(* Lexicographic under [ordering]: [ [] ] before any other list, then the heads, the
 * tails only when each head may come before the other.
 *)
(* List.precedes.under *)
(* [\forall {A : \Universe}, (A -> A -> \Bool) -> \List[A] -> \List[A] -> \Bool] *)
Fixpoint under {A : \Universe} (ordering : A -> A -> \Bool) (l : \List[A]) (m : \List[A]) : \Bool :=
  match l, m with
  | [],      []      => false
  | [],      _ :: _  => true
  | _ :: _,  []      => false
  | a :: l', b :: m' =>
      match ordering a b with
      | false => false
      | true  =>
          match ordering b a with
          | false => true
          | true  => under ordering l' m'
          end
      end
  end.

End precedes. (* List.precedes *)

(* Lexicographic: [ [] ] before any other list, then the heads by their order, the
 * tails only when the heads are equal, so a proper prefix comes first.
 *)
(* List.precedes *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> \List[A] -> \List[A] -> \Bool]
 *)
Definition precedes
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
       (l : \List[A]) (m : \List[A]) .
  precedes.under (\precedes_or_equal_to) l m.

(* [l] and [m] are as long as each other, and [tester] passes each element of
 * [l] with the element of [m] at its place. [tester] is bound outside the
 * [fix], so the recursion carries the two lists only.
 *)
(* List.equal_to *)
(* [\forall {A : \Universe}, (A -> A -> \Bool) -> \List[A] -> \List[A] -> \Bool] *)
Definition equal_to := \fun {A : \Universe} (tester : A -> A -> \Bool) .
  fix go (l : \List[A]) (m : \List[A]) : \Bool :=
    match l, m with
    | [],      []      => true
    | a :: l', b :: m' =>
        match tester a b with
        | true  => go l' m'
        | false => false
        end
    | _,       _       => false
    end.

Module hash. (* List.hash *)

(* [l] read into a hasher: each element, from the first, after a [1] by
 * [absorber], then a [0], so that the bits of one list never begin those of
 * another.
 *)
(* List.hash.absorb *)
(* [\forall {A : \Universe} {S : \Universe} {Code : \Universe},
 *    Hasher S Code -> (A -> S -> S) -> \List[A] -> S -> S]
 *)
Definition absorb := \fun {A : \Universe} {S : \Universe} {Code : \Universe} {H : Hasher S Code}
                    (absorber : A -> S -> S) (l : \List[A]) (s : S) .
  Hasher.absorb false
    (fold.left (\fun (t : S) (a : A) . absorber a (Hasher.absorb true t)) s l).

End hash. (* List.hash *)

(* The value an option holds, as a list of one element, or the empty list. *)
#[export]
Instance Option_into_list
  : \forall {A : \Universe}, Option A \Into \List[A] :=
  \fun (A : \Universe) .
    ({| Into.into :=
        \fun (o : Option A) .
          match o with
          | None   => []
          | Some a => a :: []
          end |}).

(* The elements the walk from [s] reads by [Iterator.curr], in their order, gathered last first
 * and turned round once.
 *)
(* List.collect *)
(* [\forall {S : \Universe} {A : \Universe} {I : Iterator S A}, S -> \List[A]] *)
Definition collect := \fun {S : \Universe} {A : \Universe} {I : Iterator S A} (s : S) .
  reverse (Iterator.fold (\swap (::)) [] s).

Module test. (* List.test *)

(* Whether some element of [l] passes [p]. *)
(* List.test.any *)
(* [\forall {A : \Universe}, (A -> \Bool) -> \List[A] -> \Bool] *)
Fixpoint any {A : \Universe} (p : A -> \Bool) (l : \List[A]) : \Bool :=
  match l with
  | []      => false
  | a :: l' =>
      match p a with
      | true  => true
      | false => any p l'
      end
  end.

(* Whether every element of [l] passes [p]. *)
(* List.test.all *)
(* [\forall {A : \Universe}, (A -> \Bool) -> \List[A] -> \Bool] *)
Fixpoint all {A : \Universe} (p : A -> \Bool) (l : \List[A]) : \Bool :=
  match l with
  | []      => true
  | a :: l' =>
      match p a with
      | true  => all p l'
      | false => false
      end
  end.

(* Whether no two elements of [l] are related by the equivalence that [==] decides. *)
(* List.test.distinct *)
(* [\forall {A : \Universe} {R : A -> A -> \Prop}, \Setoid.Decidable R -> \List[A] -> \Bool] *)
Fixpoint distinct {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (l : \List[A])
  : \Bool :=
  match l with
  | []      => true
  | a :: l' =>
      match \not (test.any (\fun (b : A) . a == b) l') with
      | true  => distinct l'
      | false => false
      end
  end.

(* Whether [l] has at most [n] elements. *)
(* List.test.bounded *)
(* [\forall {A : \Universe}, \Nat0.Fast -> \List[A] -> \Bool] *)
Fixpoint bounded {A : \Universe} (n : \Nat0.Fast) (l : \List[A]) {struct l} : \Bool :=
  match l with
  | []      => true
  | _ :: l' =>
      match n with
      | Nat0.Fast.Zero       => false
      | Nat0.Fast.Positive _ => bounded (Nat0.Fast.sub.saturating n 1) l'
      end
  end.

Module sorted. (* List.test.sorted *)

(* Whether each element of [l] passes [ordering] with the element after it. *)
(* List.test.sorted.under *)
(* [\forall {A : \Universe}, (A -> A -> \Bool) -> \List[A] -> \Bool] *)
Fixpoint under {A : \Universe} (ordering : A -> A -> \Bool) (l : \List[A]) : \Bool :=
  match l with
  | []      => true
  | a :: l' =>
      match l' with
      | []     => true
      | b :: _ =>
          match ordering a b with
          | true  => under ordering l'
          | false => false
          end
      end
  end.

End sorted. (* List.test.sorted *)

(* Whether no element of [l] precedes the element before it. *)
(* List.test.sorted *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> \List[A] -> \Bool]
 *)
Definition sorted
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
       (l : \List[A]) .
  test.sorted.under (\precedes_or_equal_to) l.

End test. (* List.test *)

(* Whether [a] is an element of [l], each element tested by [Comparable]. *)
(* List.belongs_to *)
(* [\forall {A : \Universe} {C : Comparable A}, A -> \List[A] -> \Bool] *)
Fixpoint belongs_to {A : \Universe} {C : Comparable A} (a : A) (l : \List[A]) : \Bool :=
  match l with
  | []      => false
  | b :: l' =>
      match (a == b) with
      | true  => true
      | false => belongs_to a l'
      end
  end.

#[export]
Instance List_membership
  : \forall {A : \Universe} {C : Comparable A}, Membership \List[A] A :=
  \fun (A : \Universe) (C : Comparable A) .
    ({| Membership.belongs_to := @belongs_to A C |}).

(* Operations on lists of which no two elements are related by the equivalence that [==]
 * decides, each keeping the list so.
 *)
Module distinct. (* List.distinct *)

(* [a] put in front of [l]; a list that holds an element related to [a] is left as it is. *)
(* List.distinct.insert *)
(* [\forall {A : \Universe} {R : A -> A -> \Prop}, \Setoid.Decidable R -> A -> \List[A] -> \List[A]]
 *)
Definition insert
  := \fun {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (a : A) (l : \List[A]) .
  match test.any (\fun (b : A) . a == b) l with
  | true  => l
  | false => a :: l
  end.

End distinct. (* List.distinct *)

(* A list is its own starting state, walked by [head] and [pop]. The fields are written as
 * functions, the iterator not named [iterator], so that the OCaml extraction of the record is a
 * value that the value restriction leaves polymorphic.
 *)
#[export]
Instance List_iterable
  : \forall {A : \Universe}, Iterable \List[A] A :=
  \fun (A : \Universe) .
    ({| Iterable.State := \List[A]
      ; Iterable.seed := \fun (l : \List[A]) . l
      ; Iterable.iterator :=
          {| Iterator.curr := \fun (l : \List[A]) . head l
           ; Iterator.next := \fun (l : \List[A]) . pop l
           ; Iterator.wf   := wf |} |}).

Module Law2. (* List.Law *)

Module membership1. (* List.Law.membership *)

Module case. (* List.Law.membership.case *)

(* List.Law.membership.case.base *)
Theorem base : \forall {A : \Universe} (a : A), (Proposition.BelongsTo a ([] : \List[A])) = \Falsum.
Proof.
  intros A a.
  quod idem est.
Qed.

(* List.Law.membership.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (a : A) (b : A) (l : \List[A]),
      (Proposition.BelongsTo a (b :: l)) = (a = b \Disjunction Proposition.BelongsTo a l).
Proof.
  intros A a b l.
  quod idem est.
Qed.

End case. (* List.Law.membership.case *)

End membership1. (* List.Law.membership *)

(* A law of the type itself rather than of any operation, so it belongs to
 * no topic below.
 *)
(* List.Law.distinctness *)
Theorem distinctness
  : \forall {A : \Universe} (a : A) (l : \List[A]), \neg (a :: l = []).
Proof.
  quod est absurdum.
Qed.

Module cons. (* List.Law.cons *)

(* List.Law.cons.injectivity *)
Theorem injectivity
  : \forall {A : \Universe} {a : A} {b : A} {l : \List[A]} {m : \List[A]},
      a :: l = b :: m -> a = b \Conjunction l = m.
Proof.
  intros A a b l m e.
  exue e |- head tail.
  conj &head, &tail.
Qed.

End cons. (* List.Law.cons *)

Module concatenation2. (* List.Law.concatenation *)

(* List.Law.concatenation.associativity *)
Theorem associativity
  : \forall {A : \Universe} (l1 : \List[A]) (l2 : \List[A]) (l3 : \List[A]),
      (l1 ++ l2) ++ l3 = l1 ++ (l2 ++ l3).
Proof.
  intros A l1 l2 l3.
  match l1 with | | a l1' by IH end by List.induction; try? [quod idem est].
  euclid ((a :: l1') ++ l2) ++ l3
    = (a :: (l1' ++ l2)) ++ l3 per concatenation1.case.recurrence a l1' l2
    = a :: ((l1' ++ l2) ++ l3) per concatenation1.case.recurrence a (l1' ++ l2) l3
    = a :: (l1' ++ (l2 ++ l3)) per IH
    = (a :: l1') ++ (l2 ++ l3) per concatenation1.case.recurrence a l1' (l2 ++ l3).
Qed.

Module left. (* List.Law.concatenation.left *)

(* List.Law.concatenation.left.identity *)
Lemma identity : \forall {A : \Universe} (l : \List[A]), [] ++ l = l.
Proof.
  intros A l.
  quod idem est.
Qed.

(* List.Law.concatenation.left.cancellation *)
Theorem cancellation
  : \forall {A : \Universe} (l : \List[A]) (l1 : \List[A]) (l2 : \List[A]),
      l ++ l1 = l ++ l2 -> l1 = l2.
Proof.
  intros A l.
  match l with | | a l' by IH end by List.induction.
  - intros l1 l2 e.
    ipso e.
  - intros l1 l2 e.
    leibniz
      -> (concatenation1.case.recurrence a l' l1),
      -> (concatenation1.case.recurrence a l' l2)
      in e.
    exue e |- ea el.
    ipso (IH l1 l2 el).
Qed.

End left. (* List.Law.concatenation.left *)

Module right. (* List.Law.concatenation.right *)

(* List.Law.concatenation.right.identity *)
Lemma identity : \forall {A : \Universe} (l : \List[A]), l ++ [] = l.
Proof.
  intros A l.
  match l with | | a l' by IH end by List.induction; try? [quod idem est].
  leibniz
    -> (concatenation1.case.recurrence a l' []),
    -> IH
    in |- *.
  quod idem est.
Qed.

(* No list is itself with one element or more in front of it. *)
#[local]
Lemma proper_extension
  : \forall {A : \Universe} (l : \List[A]) (a : A) (p : \List[A]), \neg (l = a :: (p ++ l)).
Proof.
  intros A l.
  match l with | | b l' by IH end by List.induction.
  - intros a p e.
    ex e quodlibet.
  - intros a p e.
    exue e |- eb el.
    match p with | | c p' end.
    + ipso (IH b [] el).
    + leibniz (concatenation1.case.recurrence c p' (b :: l')) in el.
      lemma h
        : l' = c :: ((p' ++ (b :: [])) ++ l').
      {
        leibniz (concatenation2.associativity p' (b :: []) l') in |- *.
        ipso el.
      }
      ipso (IH c (p' ++ (b :: [])) h).
Qed.

(* List.Law.concatenation.right.cancellation *)
Theorem cancellation
  : \forall {A : \Universe} (l : \List[A]) (l1 : \List[A]) (l2 : \List[A]),
      l1 ++ l = l2 ++ l -> l1 = l2.
Proof.
  intros A l l1.
  match l1 with | | a l1' by IH end by List.induction.
  - intros l2 e.
    match l2 with | | b l2' end.
    + quod idem est.
    + leibniz (concatenation1.case.recurrence b l2' l) in e.
      ex (concatenation2.right.proper_extension l b l2' e) quodlibet.
  - intros l2 e.
    match l2 with | | b l2' end.
    + leibniz (concatenation1.case.recurrence a l1' l) in e.
      ex (concatenation2.right.proper_extension l a l1' (symm e)) quodlibet.
    + leibniz
        -> (concatenation1.case.recurrence a l1' l),
        -> (concatenation1.case.recurrence b l2' l)
        in e.
      exue e |- ea el.
      leibniz ea in |- *.
      leibniz (IH l2' el) in |- *.
      quod idem est.
Qed.

End right. (* List.Law.concatenation.right *)

(* List.Law.concatenation.identity *)
Theorem identity
  : \forall {A : \Universe} (l : \List[A]), ([] ++ l = l) \Conjunction (l ++ [] = l).
Proof.
  intros A l.
  divide et impera.
  - ipso (concatenation2.left.identity  l).
  - ipso (concatenation2.right.identity l).
Qed.

(* List.Law.concatenation.cancellativity *)
Theorem cancellativity
  : \forall {A : \Universe} (x : \List[A]) (y : \List[A]) (z : \List[A]),
      (x ++ y = x ++ z -> y = z) \Conjunction (x ++ y = z ++ y -> x = z).
Proof.
  intros A x y z.
  divide et impera.
  - ipso (concatenation2.left.cancellation x y z).
  - ipso (concatenation2.right.cancellation y x z).
Qed.

(* List.Law.concatenation.catamorphism *)
Theorem catamorphism
  : \forall {A : \Universe} (l1 : \List[A]) (l2 : \List[A]),
      l1 ++ l2 = fold.right Cons l2 l1.
Proof.
  intros A l1 l2.
  quod idem est.
Qed.

(* [r] is a suffix of [l] when [l] is [p ++ r] for some [p]. *)
Module suffix. (* List.Law.concatenation.suffix *)

(* List.Law.concatenation.suffix.transitivity *)
Theorem transitivity
  : \forall {A : \Universe} (l : \List[A]) (m : \List[A]) (r : \List[A]),
      (\forsome (p : \List[A]), l = p ++ m) -> (\forsome (q : \List[A]), m = q ++ r) ->
      \forsome (s : \List[A]), l = s ++ r.
Proof.
  intros A l m r h1 h2.
  match h1 with | introduction p e1 end.
  match h2 with | introduction q e2 end.
  exists (p ++ q).
  leibniz
    -> e1,
    -> e2
    in |- *.
  leibniz (symm (concatenation2.associativity p q r)) in |- *.
  quod idem est.
Qed.

(* A suffix of [a :: l] that has a head of its own is behind [a], so what
 * follows that head is a suffix of [l].
 *)
(* List.Law.concatenation.suffix.descent *)
Theorem descent
  : \forall {A : \Universe} (a : A) (l : \List[A]) (b : A) (r : \List[A]),
      (\forsome (q : \List[A]), a :: l = q ++ b :: r) -> \forsome (q' : \List[A]), l = q' ++ r.
Proof.
  intros A a l b r h.
  match h with | introduction q e end.
  match q with | | x q' end.
  - match (cons.injectivity e) with | _ e' end.
    exists [].
    ipso e'.
  - leibniz (concatenation1.case.recurrence x q' (b :: r)) in e.
    match (cons.injectivity e) with | _ e' end.
    exists (q' ++ b :: []).
    leibniz
      -> e',
      -> (concatenation2.associativity q' (b :: []) r)
      in |- *.
    quod idem est.
Qed.

End suffix. (* List.Law.concatenation.suffix *)

End concatenation2. (* List.Law.concatenation *)

Module concatenation := concatenation1 <+ concatenation2. (* List.Law.concatenation *)

Module reversing1. (* List.Law.reversing *)

Module accumulator. (* List.Law.reversing.accumulator *)

(* Reversing onto [k] puts the reversed list in front of [k]. *)
(* List.Law.reversing.accumulator.generality *)
Theorem generality
  : \forall {A : \Universe} (k : \List[A]) (l : \List[A]),
      fold.left (\swap (::)) k l = reverse l ++ k.
Proof.
  intros A k l.
  extro k.
  match l with | | a l' by IH end by List.induction.
  - intro k.
    quod idem est.
  - intro k.
    euclid fold.left (\swap (::)) k (a :: l')
      = fold.left (\swap (::)) (a :: k) l' per definitionem
      = reverse l' ++ (a :: k)                                          per IH (a :: k)
      = reverse l' ++ ((a :: []) ++ k)                                  per definitionem
      = (reverse l' ++ (a :: [])) ++ k
          per concatenation.associativity (reverse l') (a :: []) k
      = fold.left (\swap (::)) (a :: []) l' ++ k
          per IH (a :: [])
      = reverse (a :: l') ++ k                                          per definitionem.
Qed.

End accumulator. (* List.Law.reversing.accumulator *)

Module case. (* List.Law.reversing.case *)

(* List.Law.reversing.case.base *)
Theorem base : \forall {A : \Universe}, reverse (@List.Nil A) = [].
Proof.
  intro A.
  quod idem est.
Qed.

(* The reversal of [a :: l] puts [a] after the reversal of [l]. *)
(* List.Law.reversing.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (a : A) (l : \List[A]), reverse (a :: l) = reverse l ++ a :: [].
Proof.
  intros A a l.
  ipso (reversing1.accumulator.generality (a :: []) l).
Qed.

End case. (* List.Law.reversing.case *)

Module antidistributivity. (* List.Law.reversing.antidistributivity *)

Module over. (* List.Law.reversing.antidistributivity.over *)

(* List.Law.reversing.antidistributivity.over.concatenation *)
Theorem concatenation
  : \forall {A : \Universe} (l1 : \List[A]) (l2 : \List[A]),
      reverse (l1 ++ l2) = reverse l2 ++ reverse l1.
Proof.
  intros A l1 l2.
  match l1 with | | a l1' by IH end by List.induction.
  - leibniz
      -> (concatenation.left.identity l2),
      -> (@reversing1.case.base A),
      -> (concatenation.right.identity (reverse l2))
      in |- *.
    quod idem est.
  - leibniz
      -> (concatenation.case.recurrence a l1' l2),
      -> (reversing1.case.recurrence a (l1' ++ l2)),
      -> (reversing1.case.recurrence a l1'),
      -> IH,
      -> (concatenation.associativity (reverse l2) (reverse l1') (a :: []))
      in |- *.
    quod idem est.
Qed.

End over. (* List.Law.reversing.antidistributivity.over *)

End antidistributivity. (* List.Law.reversing.antidistributivity *)

(* List.Law.reversing.involution *)
Theorem involution
  : \forall {A : \Universe} (l : \List[A]), reverse (reverse l) = l.
Proof.
  intros A l.
  match l with | | a l' by IH end by List.induction; try? [quod idem est].
  leibniz
    -> (reversing1.case.recurrence a l'),
    -> (reversing1.antidistributivity.over.concatenation (reverse l') (a :: []))
    in |- *.
  leibniz IH in |- *.
  quod idem est.
Qed.

End reversing1. (* List.Law.reversing *)

Module folding1. (* List.Law.folding *)

Module left. (* List.Law.folding.left *)

Module composition. (* List.Law.folding.left.composition *)

Module over. (* List.Law.folding.left.composition.over *)

(* List.Law.folding.left.composition.over.concatenation *)
Theorem concatenation
  : \forall {A : \Universe} {B : \Universe} (f : B -> A -> B) (z : B) (l1 : \List[A])
        (l2 : \List[A]),
      fold.left f z (l1 ++ l2) = fold.left f (fold.left f z l1) l2.
Proof.
  intros A B f z l1 l2.
  extro z.
  match l1 with | | a l1' by IH end by List.induction.
  - intro z.
    quod idem est.
  - intro z.
    leibniz (concatenation.case.recurrence a l1' l2) in |- *.
    ipso (IH (f z a)).
Qed.

End over. (* List.Law.folding.left.composition.over *)

End composition. (* List.Law.folding.left.composition *)

(* Folding from the left is folding the reversed list from the right, with
 * the arguments of [f] swapped.
 *)
(* List.Law.folding.left.reversing *)
Theorem reversing
  : \forall {A : \Universe} {B : \Universe} (f : B -> A -> B) (z : B) (l : \List[A]),
      fold.left f z l = fold.right (\swap f) z (reverse l).
Proof.
  intros A B f z l.
  euclid fold.left f z l
    = fold.left f z (reverse (reverse l))                         per reversing1.involution l
    = fold.right (\swap f) z (reverse l)   per definitionem.
Qed.

End left. (* List.Law.folding.left *)

Module right. (* List.Law.folding.right *)

Module case. (* List.Law.folding.right.case *)

(* List.Law.folding.right.case.base *)
Theorem base
  : \forall {A : \Universe} {B : \Universe} (f : A -> B -> B) (z : B), fold.right f z [] = z.
Proof.
  intros A B f z.
  quod idem est.
Qed.

(* Folding [a :: l] from the right applies [f] to [a] and the fold of [l]. *)
(* List.Law.folding.right.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} {B : \Universe} (f : A -> B -> B) (z : B) (a : A) (l : \List[A]),
      fold.right f z (a :: l) = f a (fold.right f z l).
Proof.
  intros A B f z a l.
  euclid fold.right f z (a :: l)
    = fold.left (\swap f) z (reverse (a :: l))   per definitionem
    = fold.left (\swap f) z (reverse l ++ a :: [])
        per reversing1.case.recurrence a l
    = fold.left (\swap f)
        (fold.left (\swap f) z (reverse l)) (a :: [])
        per folding1.left.composition.over.concatenation
              (\swap f) z (reverse l) (a :: [])
    = f a (fold.right f z l)                                           per definitionem.
Qed.

End case. (* List.Law.folding.right.case *)

Module composition. (* List.Law.folding.right.composition *)

Module over. (* List.Law.folding.right.composition.over *)

(* List.Law.folding.right.composition.over.concatenation *)
Theorem concatenation
  : \forall {A : \Universe} {B : \Universe} (f : A -> B -> B) (z : B) (l1 : \List[A])
        (l2 : \List[A]),
      fold.right f z (l1 ++ l2) = fold.right f (fold.right f z l2) l1.
Proof.
  intros A B f z l1 l2.
  match l1 with | | a l1' by IH end by List.induction; try? [quod idem est].
  euclid fold.right f z ((a :: l1') ++ l2)
    = fold.right f z (a :: (l1' ++ l2))            per concatenation.case.recurrence a l1' l2
    = f a (fold.right f z (l1' ++ l2))
        per folding1.right.case.recurrence f z a (l1' ++ l2)
    = f a (fold.right f (fold.right f z l2) l1') per IH
    = fold.right f (fold.right f z l2) (a :: l1')
        per folding1.right.case.recurrence f (fold.right f z l2) a l1'.
Qed.

End over. (* List.Law.folding.right.composition.over *)

End composition. (* List.Law.folding.right.composition *)

End right. (* List.Law.folding.right *)

End folding1. (* List.Law.folding *)

Module folding2. (* List.Law.folding *)

(* Over a monoid the two directions agree: the elements [a], each read as
 * [g a], combine to the same from the left and from the right.
 *)
(* List.Law.folding.duality *)
Theorem duality
  : \forall {A : \Universe} {B : \Universe} (plus : B -> B -> B) (zero : B) {M : Monoid plus zero}
      (g : A -> B) (l : \List[A]),
      fold.left (\fun (acc : B) (a : A) . plus acc (g a)) zero l
      = fold.right (plus \compose g) zero l.
Proof.
  intros A B plus zero M g l.
  lemma general
    : \forall (k : \List[A]) (b : B),
        fold.left (\fun (acc : B) (a : A) . plus acc (g a)) b k
        = plus b (fold.right (plus \compose g) zero k).
  {
    intro k.
    match k with | | a k' by IH end by List.induction.
    - intro b.
      match (Monoid.identity b) with | _ r end.
      ipso (symm r).
    - intro b.
      let proof step
        : fold.right (plus \compose g) zero (a :: k')
          = plus (g a) (fold.right (plus \compose g) zero k')
        := folding1.right.case.recurrence (plus \compose g) zero a k'.
      euclid fold.left (\fun (acc : B) (a : A) . plus acc (g a)) b (a :: k')
        = plus (plus b (g a)) (fold.right (plus \compose g) zero k')
            per IH (plus b (g a))
        = plus b (plus (g a) (fold.right (plus \compose g) zero k'))
            per Associative.associativity b (g a) (fold.right (plus \compose g) zero k')
        = plus b (fold.right (plus \compose g) zero (a :: k')) per step.
  }
  match (Monoid.identity (fold.right (plus \compose g) zero l)) with | z _ end.
  ipso (trans (general l zero), z).
Qed.

End folding2. (* List.Law.folding *)

Module filtering1. (* List.Law.filtering *)

Module accumulator. (* List.Law.filtering.accumulator *)

(* Filtering onto [k] puts the elements kept, reversed, in front of [k]. *)
(* List.Law.filtering.accumulator.generality *)
Theorem generality
  : \forall {A : \Universe} (p : A -> \Bool) (k : \List[A]) (l : \List[A]),
      fold.left
        (\fun (r : \List[A]) (a : A) .
          match p a with
          | true  => a :: r
          | false => r
          end)
        k l
      = reverse (filter p l) ++ k.
Proof.
  intros A p k l.
  extro k.
  match l with | | a l' by IH end by List.induction.
  - intro k.
    quod idem est.
  - intro k.
    apply \delta-reduction filter to |- * at 1.
    apply \beta-reduction to |- *.
    simpl.
    match (p a) with | | end.
    + leibniz
        -> (IH (a :: k)),
        -> (IH (a :: [])),
        -> (reversing1.involution (reverse (filter p l') ++ (a :: []))),
        -> (concatenation.associativity (reverse (filter p l')) (a :: []) k)
        in |- *.
      quod idem est.
    + leibniz
        -> (IH k),
        -> (IH []),
        -> (reversing1.involution (reverse (filter p l') ++ [])),
        -> (concatenation.right.identity (reverse (filter p l')))
        in |- *.
      quod idem est.
Qed.

End accumulator. (* List.Law.filtering.accumulator *)

Module case. (* List.Law.filtering.case *)

(* List.Law.filtering.case.base *)
Theorem base : \forall {A : \Universe} (p : A -> \Bool), filter p [] = [].
Proof.
  intros A p.
  quod idem est.
Qed.

(* Filtering [a :: l] keeps [a] in front of the filtered [l] when [p] accepts
 * it, and drops it otherwise.
 *)
(* List.Law.filtering.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (p : A -> \Bool) (a : A) (l : \List[A]),
      filter p (a :: l)
      = match p a with
        | true  => a :: filter p l
        | false => filter p l
        end.
Proof.
  intros A p a l.
  apply \delta-reduction filter to |- * at 1.
  apply \beta-reduction to |- *.
  simpl.
  leibniz
    -> (filtering1.accumulator.generality p (match p a with | true => a :: [] | false => [] end) l),
    -> (reversing1.antidistributivity.over.concatenation (reverse (filter p l))
          (match p a with | true => a :: [] | false => [] end)),
    -> (reversing1.involution (filter p l))
    in |- *.
  match (p a) with | | end; quod idem est.
Qed.

End case. (* List.Law.filtering.case *)

End filtering1. (* List.Law.filtering *)

Module bounded. (* List.Law.bounded *)

(* A bound of [l] one greater bounds [a :: l]. *)
(* List.Law.bounded.ascent *)
Theorem ascent
  : \forall {A : \Universe} (n : \Nat0) (a : A) (l : \List[A]),
      Proposition.Bounded n l -> Proposition.Bounded (\increment n) (a :: l).
Proof.
  intros A n a l h.
  match n : Nat0 with | Zero | Positive p end; ipso h.
Qed.

(* A bound of [a :: l] is one more than a bound of [l]. *)
(* List.Law.bounded.inversion *)
Theorem inversion
  : \forall {A : \Universe} {n : \Nat0} {a : A} {l : \List[A]},
      Proposition.Bounded n (a :: l) -> \forsome (m : \Nat0), n = (\increment m) \Conjunction Proposition.Bounded m l.
Proof.
  intros A n a l h.
  match n : Nat0 with | Zero | Positive p end.
  - ex h quodlibet.
  - match p : Nat with | One | Successor p' end.
    + exists Nat0.Zero.
      conj (refl (Nat0.Positive Nat.One)), h.
    + exists (Nat0.Positive p').
      conj (refl (Nat0.Positive (Nat.Successor p'))), h.
Qed.

(* List.Law.bounded.descent *)
Theorem descent
  : \forall {A : \Universe} {n : \Nat0} {a : A} {l : \List[A]},
      Proposition.Bounded (\increment n) (a :: l) -> Proposition.Bounded n l.
Proof.
  intros A n a l h.
  match (bounded.inversion h) with | m r end.
  match r with | e b end.
  leibniz (Nat0.Law.incrementation.injectivity e) in |- *.
  ipso b.
Qed.

(* List.Law.bounded.absurdity *)
Theorem absurdity
  : \forall {A : \Universe} (a : A) (l : \List[A]), \neg (Proposition.Bounded Nat0.Zero (a :: l)).
Proof.
  intros A a l h.
  ex h quodlibet.
Qed.

(* List.Law.bounded.singleton *)
Theorem singleton
  : \forall {A : \Universe} (p : \Nat) (a : A), Proposition.Bounded (p \into \Nat0) (a :: []).
Proof.
  intros A p a.
  ipso \verum.
Qed.

(* List.Law.bounded.length *)
Theorem length
  : \forall {A : \Universe} (l : \List[A]),
        Proposition.Bounded ((\cardinality l) \into \Nat0) l.
Proof.
  intros A l.
  match l with | | x l' by IH end by List.induction.
  - ipso \verum.
  - lemma step
      : (\cardinality (x :: l')) \into \Nat0
        = \increment ((\cardinality l') \into \Nat0).
    {
      leibniz (length.case.recurrence x l') in |- *.
      ipso (Nat0.Fast.Law.conversion.incrementation (\cardinality l')).
    }
    leibniz step in |- *.
    ipso (bounded.ascent _ x l' IH).
Qed.

(* List.Law.bounded.extension *)
Theorem extension
  : \forall {A : \Universe} (n : \Nat0) (l : \List[A]), Proposition.Bounded n l -> Proposition.Bounded (\increment n) l.
Proof.
  intros A n l.
  extro n.
  match l with | | x l' by IH end by List.induction.
  - intros n h.
    ipso \verum.
  - intros n h.
    match (bounded.inversion h) with | m r end.
    match r with | e b end.
    leibniz e in |- *.
    ipso (bounded.ascent (\increment m) x l' (IH m b)).
Qed.

(* List.Law.bounded.filtering *)
Theorem filtering
  : \forall {A : \Universe} (p : A -> \Bool) (n : \Nat0) (l : \List[A]),
      Proposition.Bounded n l -> Proposition.Bounded n (filter p l).
Proof.
  intros A p n l.
  extro n.
  match l with | | x l' by IH end by List.induction.
  - intros n h.
    ipso \verum.
  - intros n h.
    match (bounded.inversion h) with | m r end.
    match r with | e b end.
    leibniz e in |- *.
    leibniz (filtering1.case.recurrence p x l') in |- *.
    match (p x) with | | end.
    + ipso (bounded.ascent m x (filter p l') (IH m b)).
    + ipso (bounded.extension m (filter p l') (IH m b)).
Qed.

(* List.Law.bounded.order *)
Theorem order
  : \forall {A : \Universe} (n : \Nat0) (l : \List[A]),
      Proposition.Bounded n l -> ((\cardinality l) \into \Nat0 <= n)%n0.
Proof.
  intros A n l.
  extro n.
  match l with | | x l' by IH end by List.induction.
  - intros n h.
    ipso (Nat0.Law.order.bottom n).
  - intros n h.
    match (bounded.inversion h) with | m r end.
    match r with | e b end.
    lemma step
      : (\cardinality (x :: l')) \into \Nat0
        = \increment ((\cardinality l') \into \Nat0).
    {
      leibniz (length.case.recurrence x l') in |- *.
      ipso (Nat0.Fast.Law.conversion.incrementation (\cardinality l')).
    }
    leibniz
      -> e,
      -> step,
      -> (Nat0.Law.incrementation.specification ((\cardinality l') \into \Nat0)),
      -> (Nat0.Law.incrementation.specification m)
      in |- *.
    ipso
      (Nat0.Law.addition.order.monotonicity 1%n0 ((\cardinality l') \into \Nat0) m (IH m b)).
Qed.

(* List.Law.bounded.reflection *)
Theorem reflection
  : \forall {A : \Universe} (n : \Nat0.Fast) (l : \List[A]),
      test.bounded n l = true \Biconditional Proposition.Bounded (n \into \Nat0) l.
Proof.
  intros A n l.
  extro n.
  match l with | Nil | Cons a (l' by IH) end by List.induction.
  - intro n.
    divide et impera.
    + intro t.
      ipso \verum.
    + intro h.
      quod idem est.
  - intro n.
    match n with | Zero | Positive q end.
    + lemma zero : (Nat0.Fast.Zero \into \Nat0) = Nat0.Zero.
      {
        quod idem est.
      }
      leibniz zero in |- *.
      simpl.
      divide et impera; quod est absurdum.
    + lemma step
        : Nat0.Fast.Positive q
          = \increment (Nat0.Fast.sub.saturating (Nat0.Fast.Positive q) 1).
      {
        mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
        match (q \into \Nat) with | | r end; quod idem est.
      }
      let proof e
        : (Nat0.Fast.Positive q) \into \Nat0
          = \increment ((Nat0.Fast.sub.saturating (Nat0.Fast.Positive q) 1) \into \Nat0)
        := trans (congru (\into \Nat0), step),
            (Nat0.Fast.Law.conversion.incrementation
              (Nat0.Fast.sub.saturating (Nat0.Fast.Positive q) 1)).
      leibniz e in |- *.
      divide et impera.
      * intro t.
        let proof rest
          : test.bounded (Nat0.Fast.sub.saturating (Nat0.Fast.Positive q) 1) l' = true
          := t.
        ipso
          (bounded.ascent _ a l'
            (modus aequans (IH (Nat0.Fast.sub.saturating (Nat0.Fast.Positive q) 1)), rest)).
      * intro h.
        let proof b := bounded.descent h.
        ipso (modus aequans (IH (Nat0.Fast.sub.saturating (Nat0.Fast.Positive q) 1)), b).
Qed.

End bounded. (* List.Law.bounded *)

End Law2. (* List.Law *)
Import Law2.

Module Law3. (* List.Law *)

Module mapping1. (* List.Law.mapping *)

Module accumulator. (* List.Law.mapping.accumulator *)

(* Mapping onto [k] puts the images, reversed, in front of [k]. *)
(* List.Law.mapping.accumulator.generality *)
Theorem generality
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (k : \List[B]) (l : \List[A]),
      fold.left (\swap ((::) \compose f)) k l = reverse (map f l) ++ k.
Proof.
  intros A B f k l.
  extro k.
  match l with | | a l' by IH end by List.induction.
  - intro k.
    quod idem est.
  - intro k.
    euclid fold.left (\swap ((::) \compose f)) k (a :: l')
      = fold.left (\swap ((::) \compose f)) (f a :: k) l'
          per definitionem
      = reverse (map f l') ++ (f a :: k)               per IH (f a :: k)
      = reverse (map f l') ++ ((f a :: []) ++ k)       per definitionem
      = (reverse (map f l') ++ (f a :: [])) ++ k
          per concatenation.associativity (reverse (map f l')) (f a :: []) k
      = fold.left (\swap ((::) \compose f)) (f a :: []) l' ++ k
          per IH (f a :: [])
      = reverse (reverse (fold.left (\swap ((::) \compose f)) (f a :: []) l'))
          ++ k
          per reversing1.involution
                (fold.left (\swap ((::) \compose f)) (f a :: []) l')
      = reverse (map f (a :: l')) ++ k                  per definitionem.
Qed.

End accumulator. (* List.Law.mapping.accumulator *)

End mapping1. (* List.Law.mapping *)

End Law3. (* List.Law *)
Import Law3.

(* The laws of [List.Law.mapping.case] and [List.Law.mapping.distributivity] are stated with [\map]
 * once the [Functor] instance stands; these lemmas state them on [map], for the proofs that run
 * on [map] before and after the instance.
 *)
#[local]
Lemma mapping_case_recurrence
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (a : A) (l : \List[A]),
      map f (a :: l) = f a :: map f l.
Proof.
  intros A B f a l.
  euclid map f (a :: l)
    = reverse (fold.left (\swap ((::) \compose f)) (f a :: []) l)
        per definitionem
    = reverse (reverse (map f l) ++ (f a :: []))
        per mapping1.accumulator.generality f (f a :: []) l
    = reverse (f a :: []) ++ reverse (reverse (map f l))
        per reversing1.antidistributivity.over.concatenation (reverse (map f l)) (f a :: [])
    = reverse (f a :: []) ++ map f l                  per reversing1.involution (map f l)
    = f a :: map f l                                  per definitionem.
Qed.

#[local]
Lemma mapping_distributivity
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (l1 : \List[A]) (l2 : \List[A]),
      map f (l1 ++ l2) = map f l1 ++ map f l2.
Proof.
  intros A B f l1 l2.
  match l1 with | | a l1' by IH end by List.induction; try? [quod idem est].
  euclid map f ((a :: l1') ++ l2)
    = map f (a :: (l1' ++ l2))         per concatenation.case.recurrence a l1' l2
    = f a :: map f (l1' ++ l2)        per mapping_case_recurrence f a (l1' ++ l2)
    = f a :: (map f l1' ++ map f l2) per IH
    = (f a :: map f l1') ++ map f l2
        per concatenation.case.recurrence (f a) (map f l1') (map f l2)
    = map f (a :: l1') ++ map f l2    per mapping_case_recurrence f a l1'.
Qed.

Module Law4. (* List.Law *)

Module mapping2. (* List.Law.mapping *)

(* List.Law.mapping.identity *)
Theorem identity
  : \forall {A : \Universe} (l : \List[A]), map (\identity) l = l.
Proof.
  intros A l.
  match l with | | a l' by IH end by List.induction; try? [quod idem est].
  leibniz
    -> (mapping_case_recurrence (\identity) a l'),
    -> IH
    in |- *.
  quod idem est.
Qed.

(* List.Law.mapping.composition *)
Theorem composition
  : \forall {A : \Universe} {B : \Universe} {C : \Universe} (f : A -> B) (g : B -> C)
      (l : \List[A]),
    map g (map f l) = map (g \compose f) l.
Proof.
  intros A B C f g l.
  match l with | | a l' by IH end by List.induction; try? [quod idem est].
  euclid map g (map f (a :: l'))
    = map g (f a :: map f l')                        per mapping_case_recurrence f a l'
    = g (f a) :: map g (map f l')
        per mapping_case_recurrence g (f a) (map f l')
    = g (f a) :: map (g \compose f) l'   per IH
    = (g \compose f) a :: map (g \compose f) l'
        per definitionem
    = map (g \compose f) (a :: l')
        per mapping_case_recurrence (g \compose f) a l'.
Qed.

(* List.Law.mapping.extensionality *)
Theorem extensionality
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (g : A -> B) (l : \List[A]),
      (\forall (a : A), f a = g a) -> map f l = map g l.
Proof.
  intros A B f g l h.
  match l with | Nil | Cons a (l' by IH) end by List.induction; try? [quod idem est].
  euclid map f (a :: l')
    = f a :: map f l' per mapping_case_recurrence f a l'
    = g a :: map g l' per h a, IH
    = map g (a :: l')  per mapping_case_recurrence g a l'.
Qed.

End mapping2. (* List.Law.mapping *)

End Law4. (* List.Law *)
Import Law4.

#[export]
Instance List_functor
  : Functor List :=
  {| Functor.map            := @map
   ; Functor.identity       := @mapping2.identity
   ; Functor.composition    := @mapping2.composition
   ; Functor.extensionality := @mapping2.extensionality |}.

Module Law5. (* List.Law *)

Module mapping3. (* List.Law.mapping *)

Module case. (* List.Law.mapping.case *)

(* List.Law.mapping.case.base *)
Theorem base
  : \forall {A : \Universe} {B : \Universe} (f : A -> B), f \map [] = [].
Proof.
  intros A B f.
  quod idem est.
Qed.

(* The image of [a :: l] is the image of [a] before the image of [l]. *)
(* List.Law.mapping.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (a : A) (l : \List[A]),
      f \map (a :: l) = f a :: (f \map l).
Proof.
  intros A B f a l.
  ipso (mapping_case_recurrence f a l).
Qed.

End case. (* List.Law.mapping.case *)

Module distributivity. (* List.Law.mapping.distributivity *)

Module over. (* List.Law.mapping.distributivity.over *)

(* List.Law.mapping.distributivity.over.concatenation *)
Theorem concatenation
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (l1 : \List[A]) (l2 : \List[A]),
      f \map (l1 ++ l2) = (f \map l1) ++ (f \map l2).
Proof.
  intros A B f l1 l2.
  ipso (mapping_distributivity f l1 l2).
Qed.

End over. (* List.Law.mapping.distributivity.over *)

End distributivity. (* List.Law.mapping.distributivity *)

(* A function that undoes itself, mapped twice, gives the list back. *)
(* List.Law.mapping.involution *)
Theorem involution
  : \forall {A : \Universe} (f : A -> A),
      (\forall (a : A), f (f a) = a) ->
      \forall (l : \List[A]), f \map (f \map l) = l.
Proof.
  intros A f h l.
  match l with | | a l' by IH end by List.induction; try? [quod idem est].
  euclid f \map (f \map (a :: l'))
    = f \map (f a :: (f \map l'))      per mapping3.case.recurrence f a l'
    = f (f a) :: (f \map (f \map l')) per mapping3.case.recurrence f (f a) (f \map l')
    = a :: l'                             per h a, IH.
Qed.

(* List.Law.mapping.catamorphism *)
Theorem catamorphism
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (l : \List[A]),
      f \map l
      = fold.right (\fun (a : A) (mapped : \List[B]) . f a :: mapped)
                  []
                  l.
Proof.
  intros A B f l.
  match l with | | a l' by IH end by List.induction; try? [quod idem est].
  leibniz
    -> (mapping3.case.recurrence f a l'),
    -> IH,
    -> (folding1.right.case.recurrence (\fun (b : A) (mapped : \List[B]) . f b :: mapped) [] a l')
    in |- *.
  quod idem est.
Qed.

Module preservation. (* List.Law.mapping.preservation *)

(* [\map] carries membership along: an element of [l] has its image in
 * [f \map l].
 *)
(* List.Law.mapping.preservation.membership *)
Theorem membership
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (a : A) (l : \List[A]),
      Proposition.BelongsTo a l -> Proposition.BelongsTo (f a) (f \map l).
Proof.
  intros A B f a l.
  match l with | | b l' by IH end by List.induction.
  - leibniz (mapping3.case.base f) in |- *.
    ut supra.
  - leibniz (mapping3.case.recurrence f b l') in |- *.
    intro h.
    leibniz (membership1.case.recurrence a b l') in h.
    match h with | e | h' end.
    + lemma side : f a = f b.
      {
        leibniz e in |- *.
        quod idem est.
      }
      disj side, _.
    + ipso (_ \disj (IH h')).
Qed.

(* List.Law.mapping.preservation.length *)
Theorem length
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (l : \List[A]),
      \cardinality (f \map l) = \cardinality l.
Proof.
  intros A B f l.
  match l with | | a l' by IH end by List.induction; try? [quod idem est].
  euclid \cardinality (f \map (a :: l'))
    = \cardinality (f a :: (f \map l'))   per mapping3.case.recurrence f a l'
    = \increment (\cardinality (f \map l')) per length.case.recurrence (f a) (f \map l')
    = \increment (\cardinality l')           per IH
    = \cardinality (a :: l')                per length.case.recurrence a l'.
Qed.

End preservation. (* List.Law.mapping.preservation *)

Module membership. (* List.Law.mapping.membership *)

(* An element of [f \map l] is the image of an element of [l]. The forward
 * half of [preservation.membership] is the other direction.
 *)
(* List.Law.mapping.membership.specification *)
Theorem specification
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (b : B) (l : \List[A]),
      Proposition.BelongsTo b (f \map l)
      \Biconditional \forsome (a : A), Proposition.BelongsTo a l \Conjunction b = f a.
Proof.
  intros A B f b l.
  divide et impera.
  - match l with | | a l' by IH end by List.induction.
    + leibniz (mapping3.case.base f) in |- *.
      quod est absurdum.
    + leibniz (mapping3.case.recurrence f a l') in |- *.
      intro h.
      leibniz (membership1.case.recurrence b (f a) (f \map l')) in h.
      match h with | e | h' end.
      * exists a.
        ipso (((refl a) \disj _) \conj e).
      * let proof w := IH h'.
        match w with | a' c end.
        match c with | m e end.
        exists a'.
        ipso ((_ \disj m) \conj e).
  - intro w.
    match w with | a c end.
    match c with | m e end.
    leibniz e in |- *.
    ipso (mapping3.preservation.membership f a l m).
Qed.

End membership. (* List.Law.mapping.membership *)

End mapping3. (* List.Law.mapping *)

Module mapping := mapping1 <+ mapping2 <+ mapping3. (* List.Law.mapping *)

Module application1. (* List.Law.application *)

Module case. (* List.Law.application.case *)

(* List.Law.application.case.base *)
Theorem base
  : \forall {A : \Universe} {B : \Universe} (l : \List[A]), ap (@List.Nil (A -> B)) l = [].
Proof.
  intros A B l.
  quod idem est.
Qed.

(* List.Law.application.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (fs : \List[A -> B]) (l : \List[A]),
      ap (f :: fs) l = map f l ++ ap fs l.
Proof.
  intros A B f fs l.
  ipso (folding1.right.case.recurrence _ _ f fs).
Qed.

End case. (* List.Law.application.case *)

End application1. (* List.Law.application *)

(* The laws of [List.Law.binding.case] are stated with [\bind] once the [Monad] instance stands;
 * these lemmas state them on [bind], for the proofs that run on [bind] before the instance.
 *)
(* List.Law.binding_case_base *)
#[local]
Lemma binding_case_base
  : \forall {A : \Universe} {B : \Universe} (f : A -> \List[B]), bind [] f = [].
Proof.
  intros A B f.
  quod idem est.
Qed.

(* List.Law.binding_case_recurrence *)
#[local]
Lemma binding_case_recurrence
  : \forall {A : \Universe} {B : \Universe} (a : A) (l : \List[A]) (f : A -> \List[B]),
      bind (a :: l) f = f a ++ bind l f.
Proof.
  intros A B a l f.
  ipso (folding1.right.case.recurrence _ _ a l).
Qed.

Module binding1. (* List.Law.binding *)

Module left. (* List.Law.binding.left *)

(* List.Law.binding.left.identity *)
Theorem identity
  : \forall {A : \Universe} {B : \Universe} (a : A) (f : A -> \List[B]), bind (a :: []) f = f a.
Proof.
  intros A B a f.
  leibniz
    -> (binding_case_recurrence a [] f),
    -> (binding_case_base f),
    -> (concatenation.right.identity (f a))
    in |- *.
  quod idem est.
Qed.

End left. (* List.Law.binding.left *)

Module right. (* List.Law.binding.right *)

(* List.Law.binding.right.identity *)
Theorem identity
  : \forall {A : \Universe} (l : \List[A]), bind l (\fun (a : A) . a :: []) = l.
Proof.
  intros A l.
  match l with | | a l' by IH end by List.induction; try? [quod idem est].
  leibniz (binding_case_recurrence a l' (\fun (a : A) . a :: [])) in |- *.
  leibniz IH in |- *.
  quod idem est.
Qed.

End right. (* List.Law.binding.right *)

Module distributivity. (* List.Law.binding.distributivity *)

Module over. (* List.Law.binding.distributivity.over *)

(* List.Law.binding.distributivity.over.concatenation *)
Theorem concatenation
  : \forall {A : \Universe} {B : \Universe} (l1 : \List[A]) (l2 : \List[A]) (f : A -> \List[B]),
      bind (l1 ++ l2) f = bind l1 f ++ bind l2 f.
Proof.
  intros A B l1 l2 f.
  match l1 with | | a l1' by IH end by List.induction; try? [quod idem est].
  euclid bind ((a :: l1') ++ l2) f
    = bind (a :: (l1' ++ l2)) f            per concatenation.case.recurrence a l1' l2
    = f a ++ bind (l1' ++ l2) f           per binding_case_recurrence a (l1' ++ l2) f
    = f a ++ (bind l1' f ++ bind l2 f)   per IH
    = (f a ++ bind l1' f) ++ bind l2 f
        per concatenation.associativity (f a) (bind l1' f) (bind l2 f)
    = bind (a :: l1') f ++ bind l2 f      per binding_case_recurrence a l1' f.
Qed.

End over. (* List.Law.binding.distributivity.over *)

End distributivity. (* List.Law.binding.distributivity *)

(* List.Law.binding.associativity *)
Theorem associativity
  : \forall {A : \Universe} {B : \Universe} {C : \Universe} (l : \List[A]) (f : A -> \List[B])
      (g : B -> \List[C]),
      bind (bind l f) g = bind l (\fun (a : A) . bind (f a) g).
Proof.
  intros A B C l f g.
  match l with | | a l' by IH end by List.induction; try? [quod idem est].
  leibniz
    -> (binding_case_recurrence a l' f),
    -> (binding_case_recurrence a l' (\fun (a : A) . bind (f a) g))
    in |- *.
  leibniz (binding1.distributivity.over.concatenation (f a) (bind l' f) g) in |- *.
  leibniz IH in |- *.
  quod idem est.
Qed.

(* List.Law.binding.application *)
Theorem application
  : \forall {A : \Universe} {B : \Universe} (fs : \List[A -> B]) (l : \List[A]),
      ap fs l = bind fs (\fun (f : A -> B) . bind l (\fun (a : A) . f a :: [])).
Proof.
  intros A B fs l.
  lemma mapped
    : \forall (f : A -> B) (l' : \List[A]), map f l' = bind l' (\fun (a : A) . f a :: []).
  {
    intros f l'.
    match l' with | Nil | Cons a (l'' by IH) end by List.induction; try? [quod idem est].
    leibniz
      -> (mapping_case_recurrence f a l''),
      -> (binding_case_recurrence a l'' (\fun (a : A) . f a :: [])),
      -> IH
      in |- *.
    quod idem est.
  }
  match fs with | Nil | Cons f (fs' by IH) end by List.induction; try? [quod idem est].
  leibniz
    -> (application1.case.recurrence f fs' l),
    -> (binding_case_recurrence f fs' (\fun (f : A -> B) . bind l (\fun (a : A) . f a :: [])))
    in |- *.
  leibniz
    -> IH,
    -> (mapped f l)
    in |- *.
  quod idem est.
Qed.

End binding1. (* List.Law.binding *)

Module application2. (* List.Law.application *)

(* List.Law.application.mapping *)
Theorem mapping
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (l : \List[A]), map f l = ap (f :: []) l.
Proof.
  intros A B f l.
  leibniz
    -> (application1.case.recurrence f [] l),
    -> (application1.case.base (B := B) l),
    -> (concatenation.right.identity (map f l))
    in |- *.
  quod idem est.
Qed.

Module distributivity. (* List.Law.application.distributivity *)

Module over. (* List.Law.application.distributivity.over *)

(* List.Law.application.distributivity.over.concatenation *)
Theorem concatenation
  : \forall {A : \Universe} {B : \Universe} (fs : \List[A -> B]) (gs : \List[A -> B])
        (l : \List[A]),
      ap (fs ++ gs) l = ap fs l ++ ap gs l.
Proof.
  intros A B fs gs l.
  match fs with | Nil | Cons f (fs' by IH) end by List.induction; try? [quod idem est].
  euclid ap ((f :: fs') ++ gs) l
    = ap (f :: (fs' ++ gs)) l                per concatenation.case.recurrence f fs' gs
    = map f l ++ ap (fs' ++ gs) l           per application1.case.recurrence f (fs' ++ gs) l
    = map f l ++ (ap fs' l ++ ap gs l)     per IH
    = (map f l ++ ap fs' l) ++ ap gs l
        per concatenation.associativity (map f l) (ap fs' l) (ap gs l)
    = ap (f :: fs') l ++ ap gs l            per application1.case.recurrence f fs' l.
Qed.

End over. (* List.Law.application.distributivity.over *)

End distributivity. (* List.Law.application.distributivity *)

(* List.Law.application.identity *)
Theorem identity
  : \forall {A : \Universe} (l : \List[A]), ap ((\identity) :: []) l = l.
Proof.
  intros A l.
  leibniz (symm (application2.mapping (\identity) l)) in |- *.
  ipso (mapping.identity l).
Qed.

(* List.Law.application.composition *)
Theorem composition
  : \forall {A : \Universe} {B : \Universe} {C : \Universe} (u : \List[B -> C])
      (v : \List[A -> B]) (w : \List[A]),
      ap (ap (ap ((\compose) :: []) u) v) w = ap u (ap v w).
Proof.
  intros A B C u v w.
  leibniz
    (symm (application2.mapping (B := (A -> B) -> A -> C) (\compose) u))
    in |- *.
  lemma natural
    : \forall (g : B -> C) (v' : \List[A -> B]),
        ap (map ((\compose) g) v') w = map g (ap v' w).
  {
    intros g v'.
    match v' with | Nil | Cons f (v'' by IH) end by List.induction; try? [quod idem est].
    leibniz (mapping_case_recurrence ((\compose) g) f v'') in |- *.
    leibniz
      -> (application1.case.recurrence
            (g \compose f)
            (map ((\compose) g) v'') w),
      -> (application1.case.recurrence f v'' w)
      in |- *.
    leibniz
      -> IH,
      -> (mapping_distributivity g (map f w) (ap v'' w)),
      -> (mapping.composition f g w)
      in |- *.
    quod idem est.
  }
  match u with | Nil | Cons g (u' by IH) end by List.induction; try? [quod idem est].
  leibniz
    (mapping_case_recurrence (B := (A -> B) -> A -> C) (\compose) g u')
    in |- *.
  leibniz
    -> (application1.case.recurrence
          ((\compose) g)
          (map (\compose) u') v),
    -> (application1.case.recurrence g u' (ap v w))
    in |- *.
  let proof joined
    := application2.distributivity.over.concatenation
        (map ((\compose) g) v)
        (ap (map (\compose) u') v) w.
  leibniz
    -> joined,
    -> (natural g v),
    -> IH
    in |- *.
  quod idem est.
Qed.

(* List.Law.application.homomorphism *)
Theorem homomorphism
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (a : A),
      ap (f :: []) (a :: []) = f a :: [].
Proof.
  intros A B f a.
  quod idem est.
Qed.

(* List.Law.application.interchange *)
Theorem interchange
  : \forall {A : \Universe} {B : \Universe} (u : \List[A -> B]) (a : A),
      ap u (a :: []) = ap ((\fun (f : A -> B) . f a) :: []) u.
Proof.
  intros A B u a.
  leibniz (symm (application2.mapping (\fun (f : A -> B) . f a) u)) in |- *.
  match u with | Nil | Cons f (u' by IH) end by List.induction; try? [quod idem est].
  leibniz (mapping_case_recurrence (\fun (f' : A -> B) . f' a) f u') in |- *.
  leibniz (application1.case.recurrence f u' (a :: [])) in |- *.
  leibniz IH in |- *.
  quod idem est.
Qed.

End application2. (* List.Law.application *)

Module application := application1 <+ application2. (* List.Law.application *)

End Law5. (* List.Law *)
Import Law5.

#[export]
Instance List_applicative
  : Applicative List :=
  {| Applicative.functor      := List_functor
   ; Applicative.pure         := \fun (A : \Universe) (a : A) . a :: []
   ; Applicative.ap           := \fun (A : \Universe) (B : \Universe) . ap
   ; Applicative.identity     := @application.identity
   ; Applicative.composition  := @application.composition
   ; Applicative.homomorphism := @application.homomorphism
   ; Applicative.interchange  := @application.interchange
   ; Applicative.mapping      := @application.mapping |}.

#[export]
Instance List_monad
  : Monad List :=
  {| Monad.applicative   := List_applicative
   ; Monad.bind          := \fun (A : \Universe) (B : \Universe) . bind
   ; Monad.identity      :=
      \fun (A : \Universe) (B : \Universe) (a : A) (f : A -> \List[B]) (l : \List[A]) .
        (binding1.left.identity a f) \conj (binding1.right.identity l)
   ; Monad.associativity := @binding1.associativity
   ; Monad.application   := @binding1.application |}.

Module Law6. (* List.Law *)

Module binding2. (* List.Law.binding *)

Module case. (* List.Law.binding.case *)

(* List.Law.binding.case.base *)
Theorem base
  : \forall {A : \Universe} {B : \Universe} (f : A -> \List[B]), [] \bind f = [].
Proof.
  intros A B f.
  quod idem est.
Qed.

(* List.Law.binding.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} {B : \Universe} (a : A) (l : \List[A]) (f : A -> \List[B]),
      (a :: l) \bind f = f a ++ (l \bind f).
Proof.
  intros A B a l f.
  ipso (folding1.right.case.recurrence _ _ a l).
Qed.

End case. (* List.Law.binding.case *)

(* List.Law.binding.membership *)
Theorem membership
  : \forall {A : \Universe} {B : \Universe} (l : \List[A]) (f : A -> \List[B]) (b : B),
      Proposition.BelongsTo b (l \bind f)
      \Biconditional \forsome (a : A), Proposition.BelongsTo a l \Conjunction Proposition.BelongsTo b (f a).
Proof.
  intros A B l f b.
  match l with | | a l' by IH end by List.induction.
  - divide et impera.
    + quod est absurdum.
    + intro w.
      match w with | a c end.
      match c with | m _ end.
      ex m quodlibet.
  - leibniz (binding2.case.recurrence a l' f) in |- *.
    lemma joined
      : \forall (l1 : \List[B]) (l2 : \List[B]),
          Proposition.BelongsTo b (l1 ++ l2) \Biconditional Proposition.BelongsTo b l1 \Disjunction Proposition.BelongsTo b l2.
    {
      intros l1 l2.
      match l1 with | | c l1' by IHc end by List.induction.
      - divide et impera.
        + intro h.
          disj _, h.
        + intro h.
          match h with | z | h' end; try? [quod est absurdum].
          ipso h'.
      - leibniz (concatenation.case.recurrence c l1' l2) in |- *.
        divide et impera.
        + intro h.
          leibniz (membership1.case.recurrence b c (l1' ++ l2)) in h.
          match h with | e | h' end.
          * ipso ((e \disj _) \disj _).
          * modus aequans IHc, h' |- d.
            match d with | x | y end.
            -- ipso ((_ \disj x) \disj _).
            -- disj _, y.
        + intro h.
          match h with | x | y end.
          * leibniz (membership1.case.recurrence b c l1') in x.
            match x with | e | x' end.
            -- disj e, _.
            -- ipso (_ \disj (modus aequans IHc, (x' \disj _))).
          * ipso (_ \disj (modus aequans IHc, (_ \disj y))).
    }
    let proof split := joined (f a) (l' \bind f).
    divide et impera.
    + intro h.
      modus aequans &split, h |- d.
      match d with | here | later end.
      * exists a.
        ipso (((refl a) \disj _) \conj here).
      * modus aequans IH, later |- w.
        match w with | a' c end.
        match c with | m n end.
        exists a'.
        ipso ((_ \disj m) \conj n).
    + intro w.
      match w with | a' c end.
      match c with | m n end.
      leibniz (membership1.case.recurrence a' a l') in m.
      match m with | e | m' end.
      * leibniz e in n.
        ipso (modus aequans &split, (n \disj _)).
      * let proof facto
          := modus aequans &split,
              (_ \disj (modus aequans IH, (Exists.introduction a' (m' \conj n)))).
        ipso facto.
Qed.

End binding2. (* List.Law.binding *)

Module binding := binding1 <+ binding2. (* List.Law.binding *)

Module membership2. (* List.Law.membership *)

(* Nothing belongs to the empty list, so its membership is vacuously false. *)
(* List.Law.membership.vacuity *)
Theorem vacuity
  : \forall {A : \Universe} (a : A), \neg (Proposition.BelongsTo a []).
Proof.
  intros A a.
  unfold (\neg _) in |- *.
  ut supra.
Qed.

Module forward. (* List.Law.membership.forward *)

Module distributivity. (* List.Law.membership.forward.distributivity *)

Module over. (* List.Law.membership.forward.distributivity.over *)

(* List.Law.membership.forward.distributivity.over.concatenation *)
Lemma concatenation
  : \forall {A : \Universe} {a : A} {l1 : \List[A]} {l2 : \List[A]},
      Proposition.BelongsTo a (l1 ++ l2) -> Proposition.BelongsTo a l1 \Disjunction Proposition.BelongsTo a l2.
Proof.
  intros A a l1 l2.
  match l1 with | | b l1' by IH end by List.induction.
  - intro h.
    ipso (_ \disj h).
  - leibniz (concatenation.case.recurrence b l1' l2) in |- *.
    intro h.
    leibniz (membership1.case.recurrence a b (l1' ++ l2)) in h.
    match h with | e | h' end.
    + ipso ((e \disj _) \disj _).
    + match (IH h') with | h1 | h2 end.
      * ipso ((_ \disj h1) \disj _).
      * ipso (_ \disj h2).
Qed.

End over. (* List.Law.membership.forward.distributivity.over *)

End distributivity. (* List.Law.membership.forward.distributivity *)

End forward. (* List.Law.membership.forward *)

Module backward. (* List.Law.membership.backward *)

Module distributivity. (* List.Law.membership.backward.distributivity *)

Module over. (* List.Law.membership.backward.distributivity.over *)

(* List.Law.membership.backward.distributivity.over.concatenation *)
Lemma concatenation
  : \forall {A : \Universe} {a : A} {l1 : \List[A]} {l2 : \List[A]},
      Proposition.BelongsTo a l1 \Disjunction Proposition.BelongsTo a l2 -> Proposition.BelongsTo a (l1 ++ l2).
Proof.
  intros A a l1 l2.
  match l1 with | | b l1' by IH end by List.induction.
  - intro h.
    match h with | f | h2 end; try? [quod est absurdum].
    ipso h2.
  - leibniz (concatenation.case.recurrence b l1' l2) in |- *.
    intro h.
    match h with | h1 | h2 end.
    + leibniz (membership1.case.recurrence a b l1') in h1.
      match h1 with | e | h1' end.
      * ipso (e \disj _).
      * ipso (_ \disj (IH (h1' \disj _))).
    + ipso (_ \disj (IH (_ \disj h2))).
Qed.

End over. (* List.Law.membership.backward.distributivity.over *)

End distributivity. (* List.Law.membership.backward.distributivity *)

End backward. (* List.Law.membership.backward *)

Module distributivity. (* List.Law.membership.distributivity *)

Module over. (* List.Law.membership.distributivity.over *)

(* List.Law.membership.distributivity.over.concatenation *)
Theorem concatenation
  : \forall {A : \Universe} (a : A) (l1 : \List[A]) (l2 : \List[A]),
      Proposition.BelongsTo a (l1 ++ l2) \Biconditional Proposition.BelongsTo a l1 \Disjunction Proposition.BelongsTo a l2.
Proof.
  intros A a l1 l2.
  divide et impera.
  - ipso (@membership2.forward.distributivity.over.concatenation  A a l1 l2).
  - ipso (@membership2.backward.distributivity.over.concatenation A a l1 l2).
Qed.

End over. (* List.Law.membership.distributivity.over *)

End distributivity. (* List.Law.membership.distributivity *)

(* List.Law.membership.catamorphism *)
Theorem catamorphism
  : \forall {A : \Universe} (a : A) (l : \List[A]),
      (Proposition.BelongsTo a l)
      = fold.right (\fun (b : A) (rest : \Prop) . a = b \Disjunction rest) \Falsum l.
Proof.
  intros A a l.
  match l with | | b l' by IH end by List.induction; try? [quod idem est].
  leibniz (folding1.right.case.recurrence (\fun (c : A) (rest : \Prop) . a = c \Disjunction rest) \Falsum b l') in |- *.
  ipso (congru (\fun (rest : \Prop) . a = b \Disjunction rest), IH).
Qed.

(* List.Law.membership.reflection *)
Theorem reflection
  : \forall {A : \Universe} {C : Comparable A} (a : A) (l : \List[A]),
      Assert (a \belongs_to l) \Biconditional Proposition.BelongsTo a l.
Proof.
  intros A C a l.
  lemma head : \forall (b : A), Assert (a == b) \Biconditional a = b.
  {
    intro b.
    let proof facto
      := Biconditional.Law.transitivity (Assert.Law.specification _)
        (Setoid.Decidable.reflection a b).
    ipso facto.
  }
  match l with | | b l' by IH end by List.induction.
  - simpl.
    divide et impera.
    + quod est absurdum.
    + intro h.
      ex h quodlibet.
  - unfold (_ \belongs_to _) in |- *.
    simpl.
    unfold belongs_to in |- *.
    let proof facto
      := Biconditional.Law.transitivity (Assert.Law.disjunction _ _)
          (Disjunction.Law.congruence (&head b) IH).
    ipso facto.
Qed.

End membership2. (* List.Law.membership *)

Module membership := membership1 <+ membership2. (* List.Law.membership *)

Module reversing2. (* List.Law.reversing *)

Module forward. (* List.Law.reversing.forward *)

Module preservation. (* List.Law.reversing.forward.preservation *)

(* List.Law.reversing.forward.preservation.membership *)
Lemma membership
  : \forall {A : \Universe} {a : A} {l : \List[A]},
      Proposition.BelongsTo a (reverse l) -> Proposition.BelongsTo a l.
Proof.
  intros A a l.
  match l with | | b l' by IH end by List.induction.
  - ut supra.
  - leibniz (reversing1.case.recurrence b l') in |- *.
    intro h.
    match (membership.forward.distributivity.over.concatenation h) with | h1 | h2 end.
    + ipso (_ \disj (IH h1)).
    + match h2 with | e | f end; try? [quod est absurdum].
      ipso (e \disj _).
Qed.

End preservation. (* List.Law.reversing.forward.preservation *)

End forward. (* List.Law.reversing.forward *)

Module backward. (* List.Law.reversing.backward *)

Module preservation. (* List.Law.reversing.backward.preservation *)

(* List.Law.reversing.backward.preservation.membership *)
Lemma membership
  : \forall {A : \Universe} {a : A} {l : \List[A]},
      Proposition.BelongsTo a l -> Proposition.BelongsTo a (reverse l).
Proof.
  intros A a l.
  match l with | | b l' by IH end by List.induction.
  - ut supra.
  - leibniz (reversing1.case.recurrence b l') in |- *.
    intro h.
    lemma facto : Proposition.BelongsTo a (reverse l') \Disjunction Proposition.BelongsTo a (b :: []).
    {
      leibniz (membership.case.recurrence a b l') in h.
      match h with | e | h' end.
      + lemma singleton : Proposition.BelongsTo a (b :: []).
        {
          ipso (e \disj _).
        }
        disj _, singleton.
      + ipso ((IH h') \disj _).
    }
    ipso (membership.backward.distributivity.over.concatenation facto).
Qed.

End preservation. (* List.Law.reversing.backward.preservation *)

End backward. (* List.Law.reversing.backward *)

Module preservation. (* List.Law.reversing.preservation *)

(* List.Law.reversing.preservation.membership *)
Theorem membership
  : \forall {A : \Universe} (a : A) (l : \List[A]),
      Proposition.BelongsTo a (reverse l) \Biconditional Proposition.BelongsTo a l.
Proof.
  intros A a l.
  divide et impera.
  - ipso (@reversing2.forward.preservation.membership  A a l).
  - ipso (@reversing2.backward.preservation.membership A a l).
Qed.

(* List.Law.reversing.preservation.length *)
Theorem length
  : \forall {A : \Universe} (l : \List[A]), \cardinality (reverse l) = \cardinality l.
Proof.
  intros A l.
  match l with | | a l' by IH end by List.induction; try? [quod idem est].
  euclid \cardinality (reverse (a :: l'))
    = \cardinality (reverse l' ++ (a :: []))                   per reversing1.case.recurrence a l'
    = (\cardinality (reverse l')) \add (\cardinality (a :: []))
        per length.additivity.over.concatenation (reverse l') (a :: [])
    = (\cardinality l') \add (\cardinality (a :: []))          per IH
    = (\cardinality l') \add (\increment Nat0.Fast.Zero)         per definitionem
    = fold.left (\fun (n : \Nat0.Fast) (_ : A) . \increment n) (\increment Nat0.Fast.Zero) l'
        per length.accumulator.generality (\increment Nat0.Fast.Zero) l'
    = \cardinality (a :: l')                                   per definitionem.
Qed.

End preservation. (* List.Law.reversing.preservation *)

End reversing2. (* List.Law.reversing *)

Module reversing := reversing1 <+ reversing2. (* List.Law.reversing *)

Module appending. (* List.Law.appending *)

(* List.Law.appending.specification *)
Theorem specification
  : \forall {A : \Universe} (a : A) (l : \List[A]), append a l = l ++ (a :: []).
Proof.
  intros A a l.
  quod idem est.
Qed.

(* List.Law.appending.length *)
Theorem length
  : \forall {A : \Universe} (a : A) (l : \List[A]),
        \cardinality (append a l) = (\increment \cardinality l).
Proof.
  intros A a l.
  euclid \cardinality (append a l)
    = \cardinality (l ++ (a :: []))                     per appending.specification a l
    = (\cardinality l) \add (\cardinality (a :: []))
        per length.additivity.over.concatenation l (a :: [])
    = (\cardinality l) \add (\increment Nat0.Fast.Zero)  per definitionem
    = fold.left (\fun (n : \Nat0.Fast) (_ : A) . \increment n) (\increment Nat0.Fast.Zero) l
        per length.accumulator.generality (\increment Nat0.Fast.Zero) l
    = \cardinality (a :: l)                            per definitionem
    = \increment (\cardinality l)                       per length.case.recurrence a l.
Qed.

(* List.Law.appending.membership *)
Theorem membership
  : \forall {A : \Universe} (a : A) (l : \List[A]) (b : A),
      Proposition.BelongsTo b (append a l) \Biconditional b = a \Disjunction Proposition.BelongsTo b l.
Proof.
  intros A a l b.
  leibniz (appending.specification a l) in |- *.
  divide et impera.
  - intro h.
    match (membership.forward.distributivity.over.concatenation h) with | h1 | h2 end.
    + ipso (_ \disj h1).
    + match h2 with | e | f end; try? [quod est absurdum].
      ipso (e \disj _).
  - intro h.
    lemma facto : Proposition.BelongsTo b l \Disjunction Proposition.BelongsTo b (a :: []).
    {
      match h with | e | h' end.
      + lemma singleton : Proposition.BelongsTo b (a :: []).
        {
          ipso (e \disj _).
        }
        disj _, singleton.
      + ipso (h' \disj _).
    }
    ipso (membership.backward.distributivity.over.concatenation facto).
Qed.

(* List.Law.appending.reversing *)
Theorem reversing
  : \forall {A : \Universe} (a : A) (l : \List[A]), reverse (append a l) = a :: reverse l.
Proof.
  intros A a l.
  leibniz (appending.specification a l) in |- *.
  leibniz (reversing.antidistributivity.over.concatenation l (a :: [])) in |- *.
  quod idem est.
Qed.

End appending. (* List.Law.appending *)

Module filtering2. (* List.Law.filtering *)

Module distributivity. (* List.Law.filtering.distributivity *)

Module over. (* List.Law.filtering.distributivity.over *)

(* List.Law.filtering.distributivity.over.concatenation *)
Theorem concatenation
  : \forall {A : \Universe} (p : A -> \Bool) (l1 : \List[A]) (l2 : \List[A]),
      filter p (l1 ++ l2) = filter p l1 ++ filter p l2.
Proof.
  intros A p l1 l2.
  match l1 with | | b l1' by IH end by List.induction; try? [quod idem est].
  leibniz
    -> (concatenation.case.recurrence b l1' l2),
    -> (filtering1.case.recurrence p b (l1' ++ l2)),
    -> (filtering1.case.recurrence p b l1')
    in |- *.
  match (p b) with | | end.
  - leibniz
      -> (concatenation.case.recurrence b (filter p l1') (filter p l2)),
      -> IH
      in |- *.
    quod idem est.
  - ipso IH.
Qed.

End over. (* List.Law.filtering.distributivity.over *)

End distributivity. (* List.Law.filtering.distributivity *)

(* List.Law.filtering.catamorphism *)
Theorem catamorphism
  : \forall {A : \Universe} (p : A -> \Bool) (l : \List[A]),
      filter p l
      = fold.right (\fun (a : A) (rest : \List[A]) .
                      match p a with
                      | true  => a :: rest
                      | false => rest
                      end)
                    []
                    l.
Proof.
  intros A p l.
  match l with | | b l' by IH end by List.induction; try? [quod idem est].
  leibniz
    -> (filtering1.case.recurrence p b l'),
    -> IH,
    -> (folding1.right.case.recurrence
          (\fun (a : A) (rest : \List[A]) . match p a with | true => a :: rest | false => rest end)
          [] b l')
    in |- *.
  quod idem est.
Qed.

Module forward. (* List.Law.filtering.forward *)

(* List.Law.filtering.forward.specification *)
Lemma specification
  : \forall {A : \Universe} {p : A -> \Bool} {a : A} {l : \List[A]},
      Proposition.BelongsTo a (filter p l) -> Proposition.BelongsTo a l \Conjunction p a = true.
Proof.
  intros A p a l.
  match l with | | b l' by IH end by List.induction.
  - leibniz (filtering1.case.base p) in |- *.
    quod est absurdum.
  - leibniz (filtering1.case.recurrence p b l') in |- *.
    match (p b) with | | end |- pb.
    + intro h.
      leibniz (membership.case.recurrence a b (filter p l')) in h.
      match h with | e | h' end.
      * divide et impera.
        -- ipso (e \disj _).
        --
          leibniz e in |- *.
          ipso pb.
      * match (IH h') with | hl pa end.
        divide et impera.
        -- ipso (_ \disj hl).
        -- ipso pa.
    + intro h'.
      match (IH h') with | hl pa end.
      divide et impera.
      * ipso (_ \disj hl).
      * ipso pa.
Qed.

End forward. (* List.Law.filtering.forward *)

Module backward. (* List.Law.filtering.backward *)

(* List.Law.filtering.backward.specification *)
Lemma specification
  : \forall {A : \Universe} {p : A -> \Bool} {a : A} {l : \List[A]},
      Proposition.BelongsTo a l \Conjunction p a = true -> Proposition.BelongsTo a (filter p l).
Proof.
  intros A p a l.
  match l with | | b l' by IH end by List.induction.
  - intro h.
    match h with | f _ end.
    ex f quodlibet.
  - leibniz (filtering1.case.recurrence p b l') in |- *.
    intro h.
    match h with | h1 pa end.
    leibniz (membership.case.recurrence a b l') in h1.
    match h1 with | e | h' end.
    + leibniz e in pa.
      leibniz pa in |- *.
      simpl.
      ipso (e \disj _).
    + match (p b) with | | end.
      * ipso (_ \disj (IH (h' \conj pa))).
      * ipso (IH (h' \conj pa)).
Qed.

End backward. (* List.Law.filtering.backward *)

(* List.Law.filtering.specification *)
Theorem specification
  : \forall {A : \Universe} (p : A -> \Bool) (a : A) (l : \List[A]),
      Proposition.BelongsTo a (filter p l) \Biconditional Proposition.BelongsTo a l \Conjunction p a = true.
Proof.
  intros A p a l.
  divide et impera.
  - ipso (@filtering2.forward.specification  A p a l).
  - ipso (@filtering2.backward.specification A p a l).
Qed.

Module any. (* List.Law.filtering.any *)

(* An element of [filter p l] that passes [q] is an element of [l] that passes [q]. *)
(* List.Law.filtering.any.monotonicity *)
Theorem monotonicity
  : \forall {A : \Universe} (p : A -> \Bool) (q : A -> \Bool) (l : \List[A]),
      test.any q (filter p l) = true -> test.any q l = true.
Proof.
  intros A p q l.
  match l with | Nil | Cons a (l' by IH) end by List.induction.
  - intro h.
    ipso h.
  - let proof o := Bool.Law.or.truth.specification (q a) (test.any q l').
    leibniz (filtering1.case.recurrence p a l') in |- *.
    match (p a) with | true | false end |- e.
    + unfold test.any in |- *.
      intro h.
      modus aequans (Bool.Law.or.truth.specification _ _), h |- d.
      match d with | x | y end.
      * ipso (modus aequans o, (x \disj _)).
      * ipso (modus aequans o, (_ \disj (IH y))).
    + intro h.
      unfold test.any in |- *.
      ipso (modus aequans o, (_ \disj (IH h))).
Qed.

End any. (* List.Law.filtering.any *)


End filtering2. (* List.Law.filtering *)

Module filtering := filtering1 <+ filtering2. (* List.Law.filtering *)

Module quantification. (* List.Law.quantification *)

Module all. (* List.Law.quantification.all *)

Module forward. (* List.Law.quantification.all.forward *)

Module distributivity. (* List.Law.quantification.all.forward.distributivity *)

Module over. (* List.Law.quantification.all.forward.distributivity.over *)

(* List.Law.quantification.all.forward.distributivity.over.concatenation *)
Lemma concatenation
  : \forall {A : \Universe} {P : A -> \Prop} {l1 : \List[A]} {l2 : \List[A]},
      Proposition.All P (l1 ++ l2) -> Proposition.All P l1 \Conjunction Proposition.All P l2.
Proof.
  intros A P l1 l2.
  match l1 with | | b l1' by IH end by List.induction.
  - simpl.
    intro h.
    divide et impera.
    + ipso \verum.
    + ipso h.
  - leibniz (concatenation.case.recurrence b l1' l2) in |- *.
    simpl.
    intro h.
    match h with | pb h' end.
    match (IH h') with | h1 h2 end.
    divide et impera.
    + divide et impera; ut supra.
    + ipso h2.
Qed.

End over. (* List.Law.quantification.all.forward.distributivity.over *)

End distributivity. (* List.Law.quantification.all.forward.distributivity *)

(* List.Law.quantification.all.forward.specification *)
Lemma specification
  : \forall {A : \Universe} {P : A -> \Prop} {l : \List[A]},
      Proposition.All P l -> \forall (a : A), Proposition.BelongsTo a l -> P a.
Proof.
  intros A P l.
  match l with | | b l' by IH end by List.induction.
  - simpl.
    quod est absurdum.
  - simpl.
    intro h.
    match h with | pb h' end.
    intros a ha.
    leibniz (membership.case.recurrence a b l') in ha.
    match ha with | e | ha' end.
    + leibniz e in |- *.
      ipso pb.
    + ipso (IH h' a ha').
Qed.

End forward. (* List.Law.quantification.all.forward *)

Module backward. (* List.Law.quantification.all.backward *)

Module distributivity. (* List.Law.quantification.all.backward.distributivity *)

Module over. (* List.Law.quantification.all.backward.distributivity.over *)

(* List.Law.quantification.all.backward.distributivity.over.concatenation *)
Lemma concatenation
  : \forall {A : \Universe} {P : A -> \Prop} {l1 : \List[A]} {l2 : \List[A]},
      Proposition.All P l1 \Conjunction Proposition.All P l2 -> Proposition.All P (l1 ++ l2).
Proof.
  intros A P l1 l2.
  match l1 with | | b l1' by IH end by List.induction.
  - simpl.
    intro h.
    match h with | _ h2 end.
    ipso h2.
  - leibniz (concatenation.case.recurrence b l1' l2) in |- *.
    simpl.
    intro h.
    match h with | h1 h2 end.
    match h1 with | pb h1' end.
    divide et impera.
    + ipso pb.
    + ipso (IH (h1' \conj h2)).
Qed.

End over. (* List.Law.quantification.all.backward.distributivity.over *)

End distributivity. (* List.Law.quantification.all.backward.distributivity *)

(* List.Law.quantification.all.backward.specification *)
Lemma specification
  : \forall {A : \Universe} {P : A -> \Prop} {l : \List[A]},
      (\forall (a : A), Proposition.BelongsTo a l -> P a) -> Proposition.All P l.
Proof.
  intros A P l.
  match l with | | b l' by IH end by List.induction.
  - simpl.
    intro h.
    ipso \verum.
  - simpl.
    intro h.
    divide et impera.
    + ipso (h b ((refl b) \disj _)).
    + lemma members : \forall (a : A), Proposition.BelongsTo a l' -> P a.
      {
        intros a ha.
        ipso (h a (_ \disj ha)).
      }
      ipso (IH members).
Qed.

End backward. (* List.Law.quantification.all.backward *)

Module distributivity. (* List.Law.quantification.all.distributivity *)

Module over. (* List.Law.quantification.all.distributivity.over *)

(* List.Law.quantification.all.distributivity.over.concatenation *)
Theorem concatenation
  : \forall {A : \Universe} (P : A -> \Prop) (l1 : \List[A]) (l2 : \List[A]),
      Proposition.All P (l1 ++ l2) \Biconditional Proposition.All P l1 \Conjunction Proposition.All P l2.
Proof.
  intros A P l1 l2.
  divide et impera.
  - let proof facto := @quantification.all.forward.distributivity.over.concatenation  A P l1 l2.
    ipso facto.
  - let proof facto := @quantification.all.backward.distributivity.over.concatenation A P l1 l2.
    ipso facto.
Qed.

End over. (* List.Law.quantification.all.distributivity.over *)

End distributivity. (* List.Law.quantification.all.distributivity *)

(* List.Law.quantification.all.specification *)
Theorem specification
  : \forall {A : \Universe} (P : A -> \Prop) (l : \List[A]),
      Proposition.All P l \Biconditional (\forall (a : A), Proposition.BelongsTo a l -> P a).
Proof.
  intros A P l.
  divide et impera.
  - ipso (@quantification.all.forward.specification  A P l).
  - ipso (@quantification.all.backward.specification A P l).
Qed.

(* [test.all p] decides that every element passes [p]. *)
(* List.Law.quantification.all.reflection *)
Theorem reflection
  : \forall {A : \Universe} (p : A -> \Bool) (l : \List[A]),
      test.all p l = true \Biconditional Proposition.All (\fun (a : A) . p a = true) l.
Proof.
  intros A p l.
  match l with | | a l' by IH end by List.induction.
  - simpl.
    divide et impera.
    + intro t.
      ipso \verum.
    + intro t.
      quod idem est.
  - simpl.
    let proof c := Bool.Law.and.truth.specification (p a) (test.all p l').
    divide et impera.
    + intro t.
      match (modus aequans c, t) with | pa rest end.
      ipso (pa \conj (modus aequans IH, rest)).
    + intro w.
      match w with | pa rest end.
      ipso (modus aequans c, (pa \conj (modus aequans IH, rest))).
Qed.

(* List.Law.quantification.all.monotonicity *)
Lemma monotonicity
  : \forall {A : \Universe} {P : A -> \Prop} {Q : A -> \Prop} {l : \List[A]},
      (\forall (a : A), P a -> Q a) -> Proposition.All P l -> Proposition.All Q l.
Proof.
  intros A P Q l h.
  match l with | | b l' by IH end by List.induction.
  - simpl.
    ut supra.
  - simpl.
    intro c.
    match c with | pb all' end.
    ipso ((h b pb) \conj (IH all')).
Qed.

(* List.Law.quantification.all.catamorphism *)
Theorem catamorphism
  : \forall {A : \Universe} (P : A -> \Prop) (l : \List[A]),
      Proposition.All P l = fold.right (\fun (a : A) (rest : \Prop) . P a \Conjunction rest) \Verum l.
Proof.
  intros A P l.
  match l with | | a l' by IH end by List.induction; try? [quod idem est].
  leibniz (folding1.right.case.recurrence (\fun (b : A) (rest : \Prop) . P b \Conjunction rest) \Verum a l') in |- *.
  simpl.
  leibniz IH in |- *.
  quod idem est.
Qed.

End all. (* List.Law.quantification.all *)

Module any. (* List.Law.quantification.any *)

Module forward. (* List.Law.quantification.any.forward *)

Module distributivity. (* List.Law.quantification.any.forward.distributivity *)

Module over. (* List.Law.quantification.any.forward.distributivity.over *)

(* [Proposition.Any] over a concatenation is [Proposition.Any] over either half. *)
(* List.Law.quantification.any.forward.distributivity.over.concatenation *)
Lemma concatenation
  : \forall {A : \Universe} {P : A -> \Prop} {l1 : \List[A]} {l2 : \List[A]},
      Proposition.Any P (l1 ++ l2) -> Proposition.Any P l1 \Disjunction Proposition.Any P l2.
Proof.
  intros A P l1 l2.
  match l1 with | | b l1' by IH end by List.induction.
  - simpl.
    intro h.
    ipso (_ \disj h).
  - leibniz (concatenation.case.recurrence b l1' l2) in |- *.
    simpl.
    intro h.
    match h with | pb | h' end.
    + ipso ((pb \disj _) \disj _).
    + match (IH h') with | h1 | h2 end.
      * ipso ((_ \disj h1) \disj _).
      * ipso (_ \disj h2).
Qed.

End over. (* List.Law.quantification.any.forward.distributivity.over *)

End distributivity. (* List.Law.quantification.any.forward.distributivity *)

(* List.Law.quantification.any.forward.specification *)
Lemma specification
  : \forall {A : \Universe} {P : A -> \Prop} {l : \List[A]},
      Proposition.Any P l -> \forsome (a : A), Proposition.BelongsTo a l \Conjunction P a.
Proof.
  intros A P l.
  match l with | | b l' by IH end by List.induction.
  - simpl.
    quod est absurdum.
  - simpl.
    intro h.
    match h with | pb | h' end.
    + exists b.
      divide et impera.
      * ipso ((refl b) \disj _).
      * ipso pb.
    + match (IH h') with | a ha end.
      match ha with | ha' pa end.
      exists a.
      divide et impera.
      * ipso (_ \disj ha').
      * ipso pa.
Qed.

End forward. (* List.Law.quantification.any.forward *)

Module backward. (* List.Law.quantification.any.backward *)

Module distributivity. (* List.Law.quantification.any.backward.distributivity *)

Module over. (* List.Law.quantification.any.backward.distributivity.over *)

(* List.Law.quantification.any.backward.distributivity.over.concatenation *)
Lemma concatenation
  : \forall {A : \Universe} {P : A -> \Prop} {l1 : \List[A]} {l2 : \List[A]},
      Proposition.Any P l1 \Disjunction Proposition.Any P l2 -> Proposition.Any P (l1 ++ l2).
Proof.
  intros A P l1 l2.
  match l1 with | | b l1' by IH end by List.induction.
  - simpl.
    intro h.
    match h with | f | h2 end; try? [quod est absurdum].
    ipso h2.
  - leibniz (concatenation.case.recurrence b l1' l2) in |- *.
    simpl.
    intro h.
    match h with | h1 | h2 end.
    + match h1 with | pb | h1' end.
      * ipso (pb \disj _).
      * ipso (_ \disj (IH (h1' \disj _))).
    + ipso (_ \disj (IH (_ \disj h2))).
Qed.

End over. (* List.Law.quantification.any.backward.distributivity.over *)

End distributivity. (* List.Law.quantification.any.backward.distributivity *)

(* List.Law.quantification.any.backward.specification *)
Lemma specification
  : \forall {A : \Universe} {P : A -> \Prop} {l : \List[A]},
      (\forsome (a : A), Proposition.BelongsTo a l \Conjunction P a) -> Proposition.Any P l.
Proof.
  intros A P l.
  match l with | | b l' by IH end by List.induction.
  - simpl.
    intro h.
    match h with | a ha end.
    match ha with | f _ end.
    ex f quodlibet.
  - simpl.
    intro h.
    match h with | a ha end.
    match ha with | ha' pa end.
    leibniz (membership.case.recurrence a b l') in ha'.
    match ha' with | e | ha'' end.
    + leibniz e in pa.
      ipso (pa \disj _).
    + lemma witness : \forsome (x : A), Proposition.BelongsTo x l' \Conjunction P x.
      {
        exists a.
        conj ha'', pa.
      }
      ipso (_ \disj (IH witness)).
Qed.

End backward. (* List.Law.quantification.any.backward *)

Module distributivity. (* List.Law.quantification.any.distributivity *)

Module over. (* List.Law.quantification.any.distributivity.over *)

(* List.Law.quantification.any.distributivity.over.concatenation *)
Theorem concatenation
  : \forall {A : \Universe} (P : A -> \Prop) (l1 : \List[A]) (l2 : \List[A]),
      Proposition.Any P (l1 ++ l2) \Biconditional Proposition.Any P l1 \Disjunction Proposition.Any P l2.
Proof.
  intros A P l1 l2.
  divide et impera.
  - let proof facto := @quantification.any.forward.distributivity.over.concatenation  A P l1 l2.
    ipso facto.
  - let proof facto := @quantification.any.backward.distributivity.over.concatenation A P l1 l2.
    ipso facto.
Qed.

End over. (* List.Law.quantification.any.distributivity.over *)

End distributivity. (* List.Law.quantification.any.distributivity *)

(* List.Law.quantification.any.specification *)
Theorem specification
  : \forall {A : \Universe} (P : A -> \Prop) (l : \List[A]),
      Proposition.Any P l \Biconditional (\forsome (a : A), Proposition.BelongsTo a l \Conjunction P a).
Proof.
  intros A P l.
  divide et impera.
  - ipso (@quantification.any.forward.specification  A P l).
  - ipso (@quantification.any.backward.specification A P l).
Qed.

(* List.Law.quantification.any.catamorphism *)
Theorem catamorphism
  : \forall {A : \Universe} (P : A -> \Prop) (l : \List[A]),
      Proposition.Any P l = fold.right (\fun (a : A) (rest : \Prop) . P a \Disjunction rest) \Falsum l.
Proof.
  intros A P l.
  match l with | | a l' by IH end by List.induction; try? [quod idem est].
  leibniz (folding1.right.case.recurrence (\fun (b : A) (rest : \Prop) . P b \Disjunction rest) \Falsum a l') in |- *.
  simpl.
  leibniz IH in |- *.
  quod idem est.
Qed.

(* List.Law.quantification.any.reflection *)
Theorem reflection
  : \forall {A : \Universe} (p : A -> \Bool) (l : \List[A]),
      test.any p l = true \Biconditional Proposition.Any (\fun (a : A) . p a = true) l.
Proof.
  intros A p l.
  match l with | | a l' by IH end by List.induction.
  - simpl.
    divide et impera.
    + intro t.
      ex t quodlibet.
    + intro f.
      ex f quodlibet.
  - simpl.
    let proof c := Bool.Law.or.truth.specification (p a) (test.any p l').
    divide et impera.
    + intro t.
      match (modus aequans c, t) with | pa | rest end.
      * disj pa, _.
      * disj _, (modus aequans IH, rest).
    + intro w.
      match w with | pa | rest end.
      * ipso (modus aequans c, (pa \disj _)).
      * ipso (modus aequans c, (_ \disj (modus aequans IH, rest))).
Qed.

End any. (* List.Law.quantification.any *)

End quantification. (* List.Law.quantification *)

Module head. (* List.Law.head *)

Module forward. (* List.Law.head.forward *)

(* List.Law.head.forward.specification *)
Lemma specification
  : \forall {A : \Universe} {a : A} {l : \List[A]},
      head l = Some a -> \forsome (l' : \List[A]), l = a :: l'.
Proof.
  intros A a l.
  match l with | | b rest end.
  - simpl.
    quod est absurdum.
  - simpl.
    intro e.
    let proof e' := Option.Law.some.injectivity e.
    exists rest.
    leibniz e' in |- *.
    quod idem est.
Qed.

End forward. (* List.Law.head.forward *)

Module backward. (* List.Law.head.backward *)

(* List.Law.head.backward.specification *)
Lemma specification
  : \forall {A : \Universe} {a : A} {l : \List[A]},
      (\forsome (l' : \List[A]), l = a :: l') -> head l = Some a.
Proof.
  intros A a l.
  intro h.
  match h with | l' e end.
  leibniz e in |- *.
  quod idem est.
Qed.

End backward. (* List.Law.head.backward *)

(* List.Law.head.specification *)
Theorem specification
  : \forall {A : \Universe} (a : A) (l : \List[A]),
      head l = Some a \Biconditional (\forsome (l' : \List[A]), l = a :: l').
Proof.
  intros A a l.
  divide et impera.
  - ipso (@head.forward.specification  A a l).
  - ipso (@head.backward.specification A a l).
Qed.

End head. (* List.Law.head *)

Module tail. (* List.Law.tail *)

Module forward. (* List.Law.tail.forward *)

(* List.Law.tail.forward.specification *)
Lemma specification
  : \forall {A : \Universe} {l : \List[A]} {l' : \List[A]},
      tail l = Some l' -> \forsome (a : A), l = a :: l'.
Proof.
  intros A l l'.
  match l with | | b rest end.
  - simpl.
    quod est absurdum.
  - simpl.
    intro e.
    let proof e' := Option.Law.some.injectivity e.
    exists b.
    leibniz e' in |- *.
    quod idem est.
Qed.

End forward. (* List.Law.tail.forward *)

Module backward. (* List.Law.tail.backward *)

(* List.Law.tail.backward.specification *)
Lemma specification
  : \forall {A : \Universe} {l : \List[A]} {l' : \List[A]},
      (\forsome (a : A), l = a :: l') -> tail l = Some l'.
Proof.
  intros A l l'.
  intro h.
  match h with | a e end.
  leibniz e in |- *.
  quod idem est.
Qed.

End backward. (* List.Law.tail.backward *)

(* List.Law.tail.specification *)
Theorem specification
  : \forall {A : \Universe} (l : \List[A]) (l' : \List[A]),
      tail l = Some l' \Biconditional (\forsome (a : A), l = a :: l').
Proof.
  intros A l l'.
  divide et impera.
  - ipso (@tail.forward.specification  A l l').
  - ipso (@tail.backward.specification A l l').
Qed.

End tail. (* List.Law.tail *)

Module last. (* List.Law.last *)

Module forward. (* List.Law.last.forward *)

(* List.Law.last.forward.specification *)
Lemma specification
  : \forall {A : \Universe} {a : A} {l : \List[A]},
      last l = Some a -> \forsome (l' : \List[A]), l = append a l'.
Proof.
  intros A a l.
  unfold last in |- *.
  intro h.
  match (head.forward.specification h) with | r e end.
  exists (reverse r).
  congru reverse, e |- e'.
  leibniz
    -> (reversing.involution l),
    -> (reversing.case.recurrence a r)
    in e'.
  ipso e'.
Qed.

End forward. (* List.Law.last.forward *)

Module backward. (* List.Law.last.backward *)

(* List.Law.last.backward.specification *)
Lemma specification
  : \forall {A : \Universe} {a : A} {l : \List[A]},
      (\forsome (l' : \List[A]), l = append a l') -> last l = Some a.
Proof.
  intros A a l.
  intro h.
  match h with | l' e end.
  unfold last in |- *.
  euclid head (reverse l)
    = head (reverse (append a l')) per e
    = head (a :: reverse l')       per appending.reversing a l'
    = Some a                        per definitionem.
Qed.

End backward. (* List.Law.last.backward *)

(* List.Law.last.specification *)
Theorem specification
  : \forall {A : \Universe} (a : A) (l : \List[A]),
      last l = Some a \Biconditional (\forsome (l' : \List[A]), l = append a l').
Proof.
  intros A a l.
  divide et impera.
  - ipso (@last.forward.specification  A a l).
  - ipso (@last.backward.specification A a l).
Qed.

(* List.Law.last.reversing *)
Theorem reversing
  : \forall {A : \Universe} (l : \List[A]), last l = head (reverse l).
Proof.
  intros A l.
  unfold last in |- *.
  quod idem est.
Qed.

(* Putting an element before a list that is not empty leaves its last element. *)
(* List.Law.last.invariance *)
Theorem invariance
  : \forall {A : \Universe} (a : A) (b : A) (l : \List[A]), last (a :: b :: l) = last (b :: l).
Proof.
  intros A a b l.
  leibniz
    -> (last.reversing (a :: b :: l)),
    -> (last.reversing (b :: l)),
    -> (reversing.case.recurrence a (b :: l)),
    -> (reversing.case.recurrence b l)
    in |- *.
  match (reverse l) with | | z t end.
  - quod idem est.
  - leibniz
      -> (concatenation.case.recurrence z t (b :: [])),
      -> (concatenation.case.recurrence z (t ++ (b :: [])) (a :: []))
      in |- *.
    quod idem est.
Qed.

End last. (* List.Law.last *)

Module initial. (* List.Law.initial *)

Module forward. (* List.Law.initial.forward *)

(* List.Law.initial.forward.specification *)
Lemma specification
  : \forall {A : \Universe} {l : \List[A]} {l' : \List[A]},
      initial l = Some l' -> \forsome (a : A), l = append a l'.
Proof.
  intros A l l'.
  unfold initial in |- *.
  unfold (_ \map _) in |- *.
  match (reverse l) with | | b r end |- er.
  - simpl.
    quod est absurdum.
  - simpl.
    intro h.
    let proof e' := Option.Law.some.injectivity h.
    exists b.
    congru reverse, er |- er'.
    leibniz
      -> (reversing.involution l),
      -> (reversing.case.recurrence b r),
      -> e'
      in er'.
    ipso er'.
Qed.

End forward. (* List.Law.initial.forward *)

Module backward. (* List.Law.initial.backward *)

(* List.Law.initial.backward.specification *)
Lemma specification
  : \forall {A : \Universe} {l : \List[A]} {l' : \List[A]},
      (\forsome (a : A), l = append a l') -> initial l = Some l'.
Proof.
  intros A l l'.
  intro h.
  match h with | a e end.
  unfold initial in |- *.
  leibniz e in |- *.
  leibniz (appending.reversing a l') in |- *.
  unfold (_ \map _) in |- *.
  simpl.
  leibniz (reversing.involution l') in |- *.
  quod idem est.
Qed.

End backward. (* List.Law.initial.backward *)

(* List.Law.initial.specification *)
Theorem specification
  : \forall {A : \Universe} (l : \List[A]) (l' : \List[A]),
      initial l = Some l' \Biconditional (\forsome (a : A), l = append a l').
Proof.
  intros A l l'.
  divide et impera.
  - ipso (@initial.forward.specification  A l l').
  - ipso (@initial.backward.specification A l l').
Qed.

End initial. (* List.Law.initial *)

Module popping. (* List.Law.popping *)

Module case. (* List.Law.popping.case *)

(* List.Law.popping.case.base *)
Theorem base : \forall {A : \Universe}, pop ([] : \List[A]) = [].
Proof.
  intros A.
  quod idem est.
Qed.

(* List.Law.popping.case.recurrence *)
Theorem recurrence : \forall {A : \Universe} (a : A) (l : \List[A]), pop (a :: l) = l.
Proof.
  intros A a l.
  quod idem est.
Qed.

End case. (* List.Law.popping.case *)

End popping. (* List.Law.popping *)

Module zipping. (* List.Law.zipping *)

(* The loop of [zip] puts its accumulator, reversed, in front of what [zip] gives. *)
#[local]
Lemma loop
  : \forall {A : \Universe} {B : \Universe} (m1 : \List[A]) (m2 : \List[B])
      (r : \List[A \Product B]),
      (fix go (m1 : \List[A]) (m2 : \List[B]) (r : \List[A \Product B]) : \List[A \Product B] :=
        match m1, m2 with
        | a :: m1', b :: m2' => go m1' m2' ((a \product b) :: r)
        | [], _              => reverse r
        | _ :: _, []         => reverse r
        end)
        m1 m2 r
      = fold.left (\swap (::)) (zip m1 m2) r.
Proof.
  intros A B m1.
  match m1 with | Nil | Cons a (m1' by IH) end by List.induction.
  - intros m2 r.
    quod idem est.
  - intros m2 r.
    match m2 with | Nil | Cons b m2' end; try? [quod idem est].
    apply \delta-reduction zip to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    leibniz
      -> (IH m2' ((a \product b) :: r)),
      -> (IH m2' ((a \product b) :: []))
      in |- *.
    quod idem est.
Qed.

Module case. (* List.Law.zipping.case *)

Module base. (* List.Law.zipping.case.base *)

(* List.Law.zipping.case.base.left *)
Theorem left
  : \forall {A : \Universe} {B : \Universe} (l2 : \List[B]), zip (@List.Nil A) l2 = [].
Proof.
  intros A B l2.
  quod idem est.
Qed.

(* List.Law.zipping.case.base.right *)
Theorem right
  : \forall {A : \Universe} {B : \Universe} (l1 : \List[A]), zip l1 (@List.Nil B) = [].
Proof.
  intros A B l1.
  match l1 with | Nil | Cons a l1' end; quod idem est.
Qed.

End base. (* List.Law.zipping.case.base *)

(* List.Law.zipping.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} {B : \Universe} (a : A) (b : B) (l1 : \List[A]) (l2 : \List[B]),
      zip (a :: l1) (b :: l2) = (a \product b) :: zip l1 l2.
Proof.
  intros A B a b l1 l2.
  ipso (zipping.loop l1 l2 ((a \product b) :: [])).
Qed.

End case. (* List.Law.zipping.case *)

Module inversion. (* List.Law.zipping.inversion *)

(* Zipping the two halves of an [unzip] rebuilds the list. The other order,
 * [unzip (zip l1 l2)], needs the two lists to be of one length.
 *)
(* List.Law.zipping.inversion.unzipping *)
Theorem unzipping
  : \forall {A : \Universe} {B : \Universe} (l : \List[A \Product B]),
      zip (\pi_1 (unzip l)) (\pi_2 (unzip l)) = l.
Proof.
  intros A B l.
  match l with | | p l' by IH end by List.induction; try? [quod idem est].
  euclid zip (\pi_1 (unzip (p :: l'))) (\pi_2 (unzip (p :: l')))
    = zip (map \pi_1 (p :: l')) (map \pi_2 (p :: l'))           per definitionem
    = zip (\pi_1 p :: map \pi_1 l') (\pi_2 p :: map \pi_2 l')
        per mapping_case_recurrence \pi_1 p l', mapping_case_recurrence \pi_2 p l'
    = ((\pi_1 p) \product (\pi_2 p)) :: zip (map \pi_1 l') (map \pi_2 l')
        per zipping.case.recurrence (\pi_1 p) (\pi_2 p) (map \pi_1 l') (map \pi_2 l')
    = ((\pi_1 p) \product (\pi_2 p)) :: zip (\pi_1 (unzip l')) (\pi_2 (unzip l'))
        per definitionem
    = p :: zip (\pi_1 (unzip l')) (\pi_2 (unzip l'))
        per Product.Law.surjectivity p
    = p :: l'                                                      per IH.
Qed.

End inversion. (* List.Law.zipping.inversion *)

(* [zip] stops with the shorter list, so its length is the smaller of the
 * two; each step adds one to both, and addition distributes over [min].
 *)
(* List.Law.zipping.length *)
Theorem length
  : \forall {A : \Universe} {B : \Universe} (l1 : \List[A]) (l2 : \List[B]),
      \cardinality (zip l1 l2) = \min (\cardinality l1) (\cardinality l2).
Proof.
  intros A B l1.
  match l1 with | | a l1' by IH end by List.induction.
  - intros l2.
    match l2 with | | b l2' end; try? [quod idem est].
    leibniz
      -> (length.case.base (A := A)),
      -> (length.case.recurrence b l2')
      in |- *.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    leibniz (Nat0.Law.minimum.left.annihilation
              (\increment ((\cardinality l2') \into \Nat0))) in |- *.
    quod idem est.
  - intros l2.
    match l2 with | | b l2' end.
    + leibniz
        -> (length.case.recurrence a l1'),
        -> (length.case.base (A := B))
        in |- *.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
      leibniz (Nat0.Law.minimum.right.annihilation
                (\increment ((\cardinality l1') \into \Nat0))) in |- *.
      quod idem est.
    + lemma zipped
        : \cardinality (zip (a :: l1') (b :: l2')) = \increment (\cardinality (zip l1' l2')).
      {
        leibniz (zipping.case.recurrence a b l1' l2') in |- *.
        ipso (length.case.recurrence (a \product b) (zip l1' l2')).
      }
      leibniz
        -> zipped,
        -> (IH l2'),
        -> (length.case.recurrence a l1'),
        -> (length.case.recurrence b l2')
        in |- *.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
      let x := (\cardinality l1') \into \Nat0 in |- *.
      let y := (\cardinality l2') \into \Nat0 in |- *.
      euclid \increment (\min x y)
        = 1%n0 \add (\min x y)
          per Nat0.Law.incrementation.specification (\min x y)
        = \min (1%n0 \add x) (1%n0 \add y)
          per Nat0.Law.minimum.left.distributivity.addition 1%n0 x y
        = \min (1%n0 \add x) (\increment y)
          per Nat0.Law.incrementation.specification y
        = \min (\increment x) (\increment y)
          per Nat0.Law.incrementation.specification x.
Qed.

(* The laws of [zip.f]: each lifts a law of [f] to lists, element by
 * element. Where the lists differ in length, both sides stop with the
 * shortest, so no law asks for lists of one length.
 *)
Module f. (* List.Law.zipping.f *)

(* The loop of [zip.f] puts its accumulator, reversed, in front of what [zip.f] gives. *)
#[local]
Lemma loop
  : \forall {A : \Universe} {B : \Universe} {C : \Universe} (f : A -> B -> C) (m1 : \List[A])
      (m2 : \List[B]) (r : \List[C]),
      (fix go (m1 : \List[A]) (m2 : \List[B]) (r : \List[C]) : \List[C] :=
        match m1, m2 with
        | a :: m1', b :: m2' => go m1' m2' (f a b :: r)
        | [], _              => reverse r
        | _ :: _, []         => reverse r
        end)
        m1 m2 r
      = fold.left (\swap (::)) (zip.f f m1 m2) r.
Proof.
  intros A B C f m1.
  match m1 with | Nil | Cons a (m1' by IH) end by List.induction.
  - intros m2 r.
    quod idem est.
  - intros m2 r.
    match m2 with | Nil | Cons b m2' end; try? [quod idem est].
    apply \delta-reduction zip.f to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    leibniz
      -> (IH m2' (f a b :: r)),
      -> (IH m2' (f a b :: []))
      in |- *.
    quod idem est.
Qed.

Module case. (* List.Law.zipping.f.case *)

Module base. (* List.Law.zipping.f.case.base *)

(* List.Law.zipping.f.case.base.left *)
Theorem left
  : \forall {A : \Universe} {B : \Universe} {C : \Universe} (f : A -> B -> C) (l2 : \List[B]),
      zip.f f [] l2 = [].
Proof.
  intros A B C f l2.
  quod idem est.
Qed.

(* List.Law.zipping.f.case.base.right *)
Theorem right
  : \forall {A : \Universe} {B : \Universe} {C : \Universe} (f : A -> B -> C) (l1 : \List[A]),
      zip.f f l1 [] = [].
Proof.
  intros A B C f l1.
  match l1 with | Nil | Cons a l1' end; quod idem est.
Qed.

End base. (* List.Law.zipping.f.case.base *)

(* List.Law.zipping.f.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} {B : \Universe} {C : \Universe} (f : A -> B -> C) (a : A) (b : B)
      (l1 : \List[A]) (l2 : \List[B]),
      zip.f f (a :: l1) (b :: l2) = f a b :: zip.f f l1 l2.
Proof.
  intros A B C f a b l1 l2.
  ipso (zipping.f.loop f l1 l2 (f a b :: [])).
Qed.

End case. (* List.Law.zipping.f.case *)

(* List.Law.zipping.f.associativity *)
Theorem associativity
  : \forall {A : \Universe} (f : A -> A -> A),
      (\forall (a : A) (b : A) (c : A), f (f a b) c = f a (f b c)) ->
      \forall (l : \List[A]) (m : \List[A]) (n : \List[A]),
        zip.f f (zip.f f l m) n = zip.f f l (zip.f f m n).
Proof.
  intros A f h l.
  match l with | | a l' by IH end by List.induction.
  - intros m n.
    quod idem est.
  - intros m n.
    match m with | | b m' end; try? [quod idem est].
    match n with | | c n' end.
    + ipso (zipping.f.case.base.right f (zip.f f (a :: l') (b :: m'))).
    + leibniz
        -> (zipping.f.case.recurrence f a b l' m'),
        -> (zipping.f.case.recurrence f b c m' n'),
        -> (zipping.f.case.recurrence f (f a b) c (zip.f f l' m') n'),
        -> (zipping.f.case.recurrence f a (f b c) l' (zip.f f m' n')),
        -> (h a b c),
        -> (IH m' n')
        in |- *.
      quod idem est.
Qed.

(* List.Law.zipping.f.commutativity *)
Theorem commutativity
  : \forall {A : \Universe} {B : \Universe} (f : A -> A -> B),
      (\forall (a : A) (b : A), f a b = f b a) ->
      \forall (l : \List[A]) (m : \List[A]), zip.f f l m = zip.f f m l.
Proof.
  intros A B f h l.
  match l with | | a l' by IH end by List.induction.
  - intros m.
    match m with | | b m' end; quod idem est.
  - intros m.
    match m with | | b m' end; try? [quod idem est].
    leibniz
      -> (zipping.f.case.recurrence f a b l' m'),
      -> (zipping.f.case.recurrence f b a m' l'),
      -> (h a b),
      -> (IH m')
      in |- *.
    quod idem est.
Qed.

(* [f] applied to each element and to that element under [g]. *)
(* List.Law.zipping.f.diagonal *)
Theorem diagonal
  : \forall {A : \Universe} {B : \Universe} (f : A -> A -> B) (g : A -> B),
      (\forall (a : A), f a a = g a) ->
      \forall (l : \List[A]), zip.f f l l = g \map l.
Proof.
  intros A B f g h l.
  match l with | | a l' by IH end by List.induction; try? [quod idem est].
  euclid zip.f f (a :: l') (a :: l')
    = f a a :: zip.f f l' l' per zipping.f.case.recurrence f a a l' l'
    = g a :: (g \map l')          per h a, IH
    = g \map (a :: l')             per mapping.case.recurrence g a l'.
Qed.

Module left. (* List.Law.zipping.f.left *)

(* With [g a] an identity of [f] on the left of [a], the list under [g]
 * zipped on the left changes nothing.
 *)
(* List.Law.zipping.f.left.identity *)
Theorem identity
  : \forall {A : \Universe} (f : A -> A -> A) (g : A -> A),
      (\forall (a : A), f (g a) a = a) ->
      \forall (l : \List[A]), zip.f f (g \map l) l = l.
Proof.
  intros A f g h l.
  match l with | | a l' by IH end by List.induction; try? [quod idem est].
  euclid zip.f f (g \map (a :: l')) (a :: l')
    = zip.f f (g a :: (g \map l')) (a :: l') per mapping.case.recurrence g a l'
    = f (g a) a :: zip.f f (g \map l') l'
        per zipping.f.case.recurrence f (g a) a (g \map l') l'
    = a :: l'                                       per h a, IH.
Qed.

(* List.Law.zipping.f.left.distributivity *)
Theorem distributivity
  : \forall {A : \Universe} (f : A -> A -> A) (g : A -> A -> A),
      (\forall (a : A) (b : A) (c : A), f a (g b c) = g (f a b) (f a c)) ->
      \forall (l : \List[A]) (m : \List[A]) (n : \List[A]),
        zip.f f l (zip.f g m n) = zip.f g (zip.f f l m) (zip.f f l n).
Proof.
  intros A f g h l.
  match l with | | a l' by IH end by List.induction.
  - intros m n.
    quod idem est.
  - intros m n.
    match m with | | b m' end; try? [quod idem est].
    match n with | | c n' end.
    + ipso (zipping.f.case.base.right g (zip.f f (a :: l') (b :: m'))).
    + leibniz
        -> (zipping.f.case.recurrence g b c m' n'),
        -> (zipping.f.case.recurrence f a (g b c) l' (zip.f g m' n')),
        -> (zipping.f.case.recurrence f a b l' m'),
        -> (zipping.f.case.recurrence f a c l' n'),
        -> (zipping.f.case.recurrence g (f a b) (f a c) (zip.f f l' m')
              (zip.f f l' n')),
        -> (h a b c),
        -> (IH m' n')
        in |- *.
      quod idem est.
Qed.

End left. (* List.Law.zipping.f.left *)

Module right. (* List.Law.zipping.f.right *)

(* List.Law.zipping.f.right.identity *)
Theorem identity
  : \forall {A : \Universe} (f : A -> A -> A) (g : A -> A),
      (\forall (a : A), f a (g a) = a) ->
      \forall (l : \List[A]), zip.f f l (g \map l) = l.
Proof.
  intros A f g h l.
  match l with | | a l' by IH end by List.induction; try? [quod idem est].
  euclid zip.f f (a :: l') (g \map (a :: l'))
    = zip.f f (a :: l') (g a :: (g \map l')) per mapping.case.recurrence g a l'
    = f a (g a) :: zip.f f l' (g \map l')
        per zipping.f.case.recurrence f a (g a) l' (g \map l')
    = a :: l'                                       per h a, IH.
Qed.

(* List.Law.zipping.f.right.distributivity *)
Theorem distributivity
  : \forall {A : \Universe} (f : A -> A -> A) (g : A -> A -> A),
      (\forall (a : A) (b : A) (c : A), f (g b c) a = g (f b a) (f c a)) ->
      \forall (m : \List[A]) (n : \List[A]) (l : \List[A]),
        zip.f f (zip.f g m n) l = zip.f g (zip.f f m l) (zip.f f n l).
Proof.
  intros A f g h m.
  match m with | | b m' by IH end by List.induction.
  - intros n l.
    quod idem est.
  - intros n l.
    match n with | | c n' end.
    + ipso (zipping.f.case.base.right g (zip.f f (b :: m') l)).
    + match l with | | a l' end.
      * ipso (zipping.f.case.base.right f (zip.f g (b :: m') (c :: n'))).
      * leibniz
          -> (zipping.f.case.recurrence g b c m' n'),
          -> (zipping.f.case.recurrence f (g b c) a (zip.f g m' n') l'),
          -> (zipping.f.case.recurrence f b a m' l'),
          -> (zipping.f.case.recurrence f c a n' l'),
          -> (zipping.f.case.recurrence g (f b a) (f c a) (zip.f f m' l')
                (zip.f f n' l')),
          -> (h a b c),
          -> (IH n' l')
          in |- *.
        quod idem est.
Qed.

End right. (* List.Law.zipping.f.right *)

End f. (* List.Law.zipping.f *)

End zipping. (* List.Law.zipping *)

Module unzipping. (* List.Law.unzipping *)

Module inversion. (* List.Law.unzipping.inversion *)

(* Unzipping a [zip] gives the two lists back when they are of one length;
 * [zip] stops with the shorter list, so a longer one is not recovered.
 * Induction on [l1] with [l2] kept in the motive, since [zip] and
 * [length] step on both lists at once.
 *)
(* List.Law.unzipping.inversion.zipping *)
Theorem zipping
  : \forall {A : \Universe} {B : \Universe} {l1 : \List[A]} {l2 : \List[B]},
      \cardinality l1 = \cardinality l2 -> unzip (zip l1 l2) = (l1 \product l2).
Proof.
  intros A B l1.
  match l1 with | | a l1' by IH end by List.induction.
  - intros l2 e.
    match l2 with | | b l2' end; try? [quod idem est].
    leibniz
      -> (length.case.base (A := A)),
      -> (length.case.recurrence b l2')
      in e.
    let proof e' := symm e.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in e'.
    let y := (\cardinality l2') \into \Nat0 in e'.
    leibniz (Nat0.Law.incrementation.specification y) in e'.
    leibniz (Nat0.Law.addition.commutativity 1%n0 y) in e'.
    let proof h := Nat0.Law.addition.right.identity.absence y Nat.One.
    apply \delta-reduction (\neg _) to h.
    apply \beta-reduction to h.
    modus ponens h, e' |- f.
    ex f quodlibet.
  - intros l2 e.
    match l2 with | | b l2' end.
    + leibniz
        -> (length.case.recurrence a l1'),
        -> (length.case.base (A := B))
        in e.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in e.
      let x := (\cardinality l1') \into \Nat0 in e.
      leibniz (Nat0.Law.incrementation.specification x) in e.
      leibniz (Nat0.Law.addition.commutativity 1%n0 x) in e.
      let proof h := Nat0.Law.addition.right.identity.absence x Nat.One.
      apply \delta-reduction (\neg _) to h.
      apply \beta-reduction to h.
      modus ponens h, e |- f.
      ex f quodlibet.
    + leibniz
        -> (length.case.recurrence a l1'),
        -> (length.case.recurrence b l2')
        in e.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in e.
      leibniz
        -> (Nat0.Law.incrementation.specification ((\cardinality l1') \into \Nat0)),
        -> (Nat0.Law.incrementation.specification ((\cardinality l2') \into \Nat0))
        in e.
      let proof e' := Nat0.Law.addition.left.cancellation e.
      let proof e' := Nat0.Fast.Law.conversion.injectivity e'.
      let proof IH' := IH l2' e'.
      apply \delta-reduction unzip to IH'.
      apply \beta-reduction to IH'.
      let proof e'' := Product.Law.injectivity IH'.
      match e'' with | e1 e2 end.
      apply \delta-reduction unzip to |- *.
      apply \beta-reduction to |- *.
      leibniz
        -> (zipping.case.recurrence a b l1' l2'),
        -> (mapping_case_recurrence \pi_1 (a \product b) (zip l1' l2')),
        -> (mapping_case_recurrence \pi_2(a \product b) (zip l1' l2')),
        -> e1,
        -> e2
        in |- *.
      quod idem est.
Qed.

End inversion. (* List.Law.unzipping.inversion *)

End unzipping. (* List.Law.unzipping *)

Module partition. (* List.Law.partition *)

Module case. (* List.Law.partition.case *)

(* List.Law.partition.case.base *)
Theorem base : \forall {A : \Universe} (p : A -> \Bool), partition p [] = ([] \product []).
Proof.
  intros A p.
  quod idem est.
Qed.

(* List.Law.partition.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (p : A -> \Bool) (a : A) (l : \List[A]),
      partition p (a :: l)
      = match partition p l with
        | (yes \product no) =>
            match p a with
            | true  => ((a :: yes) \product no)
            | false => (yes \product (a :: no))
            end
        end.
Proof.
  intros A p a l.
  ipso (folding1.right.case.recurrence _ _ a l).
Qed.

End case. (* List.Law.partition.case *)

(* List.Law.partition.specification *)
Theorem specification
  : \forall {A : \Universe} (p : A -> \Bool) (l : \List[A]),
      partition p l
      = ((filter p l) \product (filter (\fun (a : A) . \not p a) l)).
Proof.
  intros A p l.
  match l with | | a l' by IH end by List.induction; try? [quod idem est].
  leibniz (partition.case.recurrence p a l') in |- *.
  leibniz
    -> IH,
    -> (filtering.case.recurrence p a l'),
    -> (filtering.case.recurrence (\fun (b : A) . \not p b) a l')
    in |- *.
  apply \beta-reduction to |- *.
  match (p a) with | | end |- pa; quod idem est.
Qed.

End partition. (* List.Law.partition *)

Module getting1. (* List.Law.getting *)

(* A fact of [Nat0.Fast] that the proofs below share. *)
(* List.Law.getting.positive_predecessor *)
#[local]
Lemma positive_predecessor
  : \forall (q : \Nat.Fast),
      (q \into \Nat0.Fast) = (\increment Nat0.Fast.sub.saturating (q \into \Nat0.Fast) 1).
Proof.
  intro q.
  leibniz (Nat0.Fast.Law.conversion.from.nat.fast.computation q) in |- *.
  mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
  match (q \into \Nat) with | | r end; quod idem est.
Qed.

(* [get] answers exactly for the indices below the length. Each step of the
 * list takes one from the index, so a positive index is written as one more
 * than what is left of it, and the halves lift [IH] through the increment on
 * both sides of the order.
 *)

Module forward. (* List.Law.getting.forward *)

(* List.Law.getting.forward.specification *)
Lemma specification
  : \forall {A : \Universe} {i : \Nat0.Fast} {l : \List[A]},
      (\forsome (a : A), get i l = Some a) -> i < \cardinality l.
Proof.
  intros A i l.
  extro i.
  match l with | | b l' by IH end by List.induction.
  - intros i h.
    match h with | a e end.
    ex e quodlibet.
  - intros i h.
    match i with | | p end.
    + leibniz (length.case.recurrence b l') in |- *.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
      let proof facto
        := Nat0.Law.incrementation.order.positivity ((\cardinality l') \into \Nat0).
      ipso facto.
    + lemma lift : \forall (m : \Nat0.Fast) (n : \Nat0.Fast),
      m < n -> (\increment m) < (\increment n).
      {
        intros m n lt.
        mutatis mutandis (\Nat0.Fast -> \Nat0) in lt |- *.
        leibniz
          -> (Nat0.Law.incrementation.specification (m \into \Nat0)),
          -> (Nat0.Law.incrementation.specification (n \into \Nat0))
          in |- *.
        ipso (Nat0.Law.addition.order.strict.monotonicity 1%n0 _ _ lt).
      }
      simpl h.
      let proof lt := IH _ h.
      leibniz (symm (Nat0.Fast.Law.conversion.from.nat.fast.computation p)) in |- *.
      leibniz (positive_predecessor p) in |- *.
      leibniz (length.case.recurrence b l') in |- *.
      ipso (lift _ _ lt).
Qed.

End forward. (* List.Law.getting.forward *)

Module backward. (* List.Law.getting.backward *)

(* List.Law.getting.backward.specification *)
Lemma specification
  : \forall {A : \Universe} {i : \Nat0.Fast} {l : \List[A]},
      i < \cardinality l -> \forsome (a : A), get i l = Some a.
Proof.
  intros A i l.
  extro i.
  match l with | | b l' by IH end by List.induction.
  - intros i h.
    leibniz (length.case.base (A := A)) in h.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in h.
    apply \delta-reduction ( _ < _ )%n0 to h.
    apply \beta-reduction to h.
    match h with | k e end.
    let proof r := Nat0.Law.addition.right.identity.absence (i \into \Nat0) k.
    apply \delta-reduction (\neg _) to r.
    apply \beta-reduction to r.
    modus ponens r, e |- f.
    ex f quodlibet.
  - intros i h.
    match i with | | p end.
    + simpl.
      exists b.
      quod idem est.
    + leibniz (symm (Nat0.Fast.Law.conversion.from.nat.fast.computation p)) in h.
      leibniz (positive_predecessor p) in h.
      leibniz (length.case.recurrence b l') in h.
      let proof lt := Nat0.Fast.Law.incrementation.order.strict.cancellation _ _ h.
      simpl.
      ipso (IH _ lt).
Qed.

End backward. (* List.Law.getting.backward *)

(* List.Law.getting.specification *)
Theorem specification
  : \forall {A : \Universe} (i : \Nat0.Fast) (l : \List[A]),
      (\forsome (a : A), get i l = Some a) \Biconditional i < \cardinality l.
Proof.
  intros A i l.
  divide et impera.
  - ipso (@getting1.forward.specification  A i l).
  - ipso (@getting1.backward.specification A i l).
Qed.

(* One step past the head is one step of the index. *)
(* List.Law.getting.increment *)
Lemma increment
  : \forall {A : \Universe} (a : A) (i : \Nat0.Fast) (l : \List[A]),
        get (\increment i) (a :: l) = get i l.
Proof.
  intros A a i l.
  lemma back : Nat0.Fast.sub.saturating (\increment i) 1 = i.
  {
    mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
    leibniz
      -> (Nat0.Law.incrementation.specification (i \into \Nat0)),
      -> (Nat0.Law.addition.commutativity 1%n0 (i \into \Nat0))
      in |- *.
    let proof facto
      := Nat0.Law.subtraction.saturating.inversion.addition (i \into \Nat0)
        1%n0.
    ipso facto.
  }
  let proof positive := Nat0.Fast.Law.incrementation.positivity i.
  match positive with | introduction q e end.
  leibniz e in back |- *.
  simpl.
  leibniz back in |- *.
  quod idem est.
Qed.

Module left. (* List.Law.getting.left *)

(* An index below the length of [l1] reads [l1], whatever follows it. *)
(* List.Law.getting.left.invariance *)
Theorem invariance
  : \forall {A : \Universe} (i : \Nat0.Fast) (l1 : \List[A]) (l2 : \List[A]),
      i < \cardinality l1 -> get i (l1 ++ l2) = get i l1.
Proof.
  intros A i l1 l2.
  extro i.
  match l1 with | | b l' by IH end by List.induction.
  - intros i h.
    leibniz (length.case.base (A := A)) in h.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in h.
    apply \delta-reduction ( _ < _ )%n0 to h.
    apply \beta-reduction to h.
    match h with | k e end.
    let proof r := Nat0.Law.addition.right.identity.absence (i \into \Nat0) k.
    apply \delta-reduction (\neg _) to r.
    apply \beta-reduction to r.
    modus ponens r, e |- f.
    ex f quodlibet.
  - intros i h.
    leibniz (concatenation.case.recurrence b l' l2) in |- *.
    match i with | | p end; try? [quod idem est].
    leibniz (symm (Nat0.Fast.Law.conversion.from.nat.fast.computation p)) in h.
    leibniz (positive_predecessor p) in h.
    leibniz (length.case.recurrence b l') in h.
    let proof lt := Nat0.Fast.Law.incrementation.order.strict.cancellation _ _ h.
    simpl.
    ipso (IH _ lt).
Qed.

End left. (* List.Law.getting.left *)

Module right. (* List.Law.getting.right *)

(* An index past [l1] reads [l2], moved down by the length of [l1]. *)
(* List.Law.getting.right.translation *)
Theorem translation
  : \forall {A : \Universe} (i : \Nat0.Fast) (l1 : \List[A]) (l2 : \List[A]),
      get (\cardinality l1 \add i) (l1 ++ l2) = get i l2.
Proof.
  intros A i l1 l2.
  match l1 with | | a l' by IH end by List.induction; try? [quod idem est].
  lemma shift : (\increment (\cardinality l')) \add i = (\increment ((\cardinality l') \add i)).
  {
    mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    let x := (\cardinality l') \into \Nat0 in |- *.
    let y := i \into \Nat0 in |- *.
    euclid ((\increment x) \add y)
      = (1%n0 \add x \add y)     per Nat0.Law.incrementation.specification x
      = (1%n0 \add (x \add y)) per Nat0.Law.addition.associativity
        1%n0 x y
      = (\increment (x \add y))          per Nat0.Law.incrementation.specification (x \add y).
  }
  leibniz
    -> (concatenation.case.recurrence a l' l2),
    -> (length.case.recurrence a l'),
    -> shift,
    -> (getting1.increment a ((\cardinality l') \add i) (l' ++ l2))
    in |- *.
  ipso IH.
Qed.

End right. (* List.Law.getting.right *)

End getting1. (* List.Law.getting *)

Module setting. (* List.Law.setting *)

(* The loop of [set] puts its accumulator, reversed, in front of what [set] gives. *)
#[local]
Lemma loop
  : \forall {A : \Universe} (b : A) (m : \List[A]) (k : \Nat0.Fast) (r : \List[A]),
      (fix go (k : \Nat0.Fast) (m : \List[A]) (r : \List[A]) {struct m} : \List[A] :=
        match m with
        | []      => reverse r
        | a :: m' =>
            match k with
            | Nat0.Fast.Zero       => fold.left (\swap (::)) (b :: m') r
            | Nat0.Fast.Positive _ => go (Nat0.Fast.sub.saturating k 1) m' (a :: r)
            end
        end)
        k m r
      = fold.left (\swap (::)) (set k b m) r.
Proof.
  intros A b m.
  match m with | Nil | Cons a (m' by IH) end by List.induction.
  - intros k r.
    quod idem est.
  - intros k r.
    match k with | Zero | Positive p end; try? [quod idem est].
    apply \delta-reduction set to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    leibniz
      -> (IH (Nat0.Fast.sub.saturating (Nat0.Fast.Positive p) 1) (a :: r)),
      -> (IH (Nat0.Fast.sub.saturating (Nat0.Fast.Positive p) 1) (a :: []))
      in |- *.
    quod idem est.
Qed.

Module case. (* List.Law.setting.case *)

Module base. (* List.Law.setting.case.base *)

(* List.Law.setting.case.base.nil *)
Theorem nil
  : \forall {A : \Universe} (i : \Nat0.Fast) (b : A), set i b (@List.Nil A) = [].
Proof.
  intros A i b.
  quod idem est.
Qed.

(* List.Law.setting.case.base.zero *)
Theorem zero
  : \forall {A : \Universe} (b : A) (a : A) (l : \List[A]),
      set Nat0.Fast.Zero b (a :: l) = b :: l.
Proof.
  intros A b a l.
  quod idem est.
Qed.

End base. (* List.Law.setting.case.base *)

(* List.Law.setting.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (p : \Nat.Fast) (b : A) (a : A) (l : \List[A]),
      set (Nat0.Fast.Positive p) b (a :: l)
      = a :: set (Nat0.Fast.sub.saturating (Nat0.Fast.Positive p) 1) b l.
Proof.
  intros A p b a l.
  ipso (setting.loop b l (Nat0.Fast.sub.saturating (Nat0.Fast.Positive p) 1) (a :: [])).
Qed.

End case. (* List.Law.setting.case *)

(* The place set holds the new element, where the list has that place. *)
(* List.Law.setting.retrieval *)
Theorem retrieval
  : \forall {A : \Universe} (i : \Nat0.Fast) (b : A) (l : \List[A]),
      get i (set i b l) = ((\left) b) \map (get i l).
Proof.
  intros A i b l.
  extro i.
  match l with | Nil | Cons a (l' by IH) end by List.induction.
  - intro i.
    quod idem est.
  - intro i.
    match i with | Zero | Positive p end.
    + leibniz (setting.case.base.zero b a l') in |- *.
      quod idem est.
    + leibniz (setting.case.recurrence p b a l') in |- *.
      ipso (IH (Nat0.Fast.sub.saturating (Nat0.Fast.Positive p) 1)).
Qed.

(* A positive place is one more than what is left of it after one step, so
 * two distinct places stay distinct after the step.
 *)
(* List.Law.setting.independence *)
Theorem independence
  : \forall {A : \Universe} (i : \Nat0.Fast) (j : \Nat0.Fast) (b : A) (l : \List[A]),
      \neg (i = j) -> get j (set i b l) = get j l.
Proof.
  intros A i j b l.
  extro j.
  extro i.
  lemma step
    : \forall (q : \Nat.Fast),
        Nat0.Fast.Positive q
        = \increment (Nat0.Fast.sub.saturating (Nat0.Fast.Positive q) 1).
  {
    intros q.
    mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
    match (q \into \Nat) with | | r end; quod idem est.
  }
  match l with | Nil | Cons a (l' by IH) end by List.induction.
  - intros i j ne.
    quod idem est.
  - intros i j ne.
    match i with | Zero | Positive p end; match j with | Zero | Positive q end.
    + ex (ne (Identity.reflexivity _)) quodlibet.
    + leibniz (setting.case.base.zero b a l') in |- *.
      quod idem est.
    + leibniz (setting.case.recurrence p b a l') in |- *.
      quod idem est.
    + leibniz (setting.case.recurrence p b a l') in |- *.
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
          (Nat0.Fast.sub.saturating (Nat0.Fast.Positive q) 1) d).
Qed.

End setting. (* List.Law.setting *)

Module removing. (* List.Law.removing *)

(* The loop of [remove] puts its accumulator, reversed, in front of what [remove] gives. *)
#[local]
Lemma loop
  : \forall {A : \Universe} (m : \List[A]) (k : \Nat0.Fast) (r : \List[A]),
      (fix go (k : \Nat0.Fast) (m : \List[A]) (r : \List[A]) {struct m} : \List[A] :=
        match m with
        | []      => reverse r
        | a :: m' =>
            match k with
            | Nat0.Fast.Zero       => fold.left (\swap (::)) m' r
            | Nat0.Fast.Positive _ => go (Nat0.Fast.sub.saturating k 1) m' (a :: r)
            end
        end)
        k m r
      = fold.left (\swap (::)) (remove k m) r.
Proof.
  intros A m.
  match m with | Nil | Cons a (m' by IH) end by List.induction.
  - intros k r.
    quod idem est.
  - intros k r.
    match k with | Zero | Positive p end; try? [quod idem est].
    apply \delta-reduction remove to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    leibniz
      -> (IH (Nat0.Fast.sub.saturating (Nat0.Fast.Positive p) 1) (a :: r)),
      -> (IH (Nat0.Fast.sub.saturating (Nat0.Fast.Positive p) 1) (a :: []))
      in |- *.
    quod idem est.
Qed.

Module case. (* List.Law.removing.case *)

Module base. (* List.Law.removing.case.base *)

(* List.Law.removing.case.base.nil *)
Theorem nil
  : \forall {A : \Universe} (i : \Nat0.Fast), remove i (@List.Nil A) = [].
Proof.
  intros A i.
  quod idem est.
Qed.

(* List.Law.removing.case.base.zero *)
Theorem zero
  : \forall {A : \Universe} (a : A) (l : \List[A]),
      remove Nat0.Fast.Zero (a :: l) = l.
Proof.
  intros A a l.
  quod idem est.
Qed.

End base. (* List.Law.removing.case.base *)

(* List.Law.removing.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (p : \Nat.Fast) (a : A) (l : \List[A]),
      remove (Nat0.Fast.Positive p) (a :: l)
      = a :: remove (Nat0.Fast.sub.saturating (Nat0.Fast.Positive p) 1) l.
Proof.
  intros A p a l.
  ipso (removing.loop l (Nat0.Fast.sub.saturating (Nat0.Fast.Positive p) 1) (a :: [])).
Qed.

End case. (* List.Law.removing.case *)

(* Where [l] has no place [i], nothing is removed. *)
(* List.Law.removing.absence *)
Theorem absence
  : \forall {A : \Universe} (i : \Nat0.Fast) (l : \List[A]),
      get i l = None -> remove i l = l.
Proof.
  intros A i l.
  extro i.
  match l with | Nil | Cons a (l' by IH) end by List.induction.
  - intros i e.
    quod idem est.
  - intros i e.
    match i with | Zero | Positive p end.
    + ex e quodlibet.
    + leibniz (removing.case.recurrence p a l') in |- *.
      ipso (congru ((::) a), (IH (Nat0.Fast.sub.saturating (Nat0.Fast.Positive p) 1) e)).
Qed.

(* Where [l] has the place [i], removing it leaves one element fewer. *)
(* List.Law.removing.length *)
Theorem length
  : \forall {A : \Universe} (i : \Nat0.Fast) (b : A) (l : \List[A]),
      get i l = Some b -> \increment (\cardinality (remove i l)) = \cardinality l.
Proof.
  intros A i b l.
  extro i.
  match l with | Nil | Cons a (l' by IH) end by List.induction.
  - intros i e.
    ex e quodlibet.
  - intros i e.
    match i with | Zero | Positive p end.
    + leibniz (removing.case.base.zero a l') in |- *.
      ipso (symm (length.case.recurrence a l')).
    + leibniz (removing.case.recurrence p a l') in |- *.
      leibniz
        -> (length.case.recurrence a (remove (Nat0.Fast.sub.saturating (Nat0.Fast.Positive p) 1) l')),
        -> (length.case.recurrence a l')
        in |- *.
      ipso (congru (\increment), (IH (Nat0.Fast.sub.saturating (Nat0.Fast.Positive p) 1) e)).
Qed.

End removing. (* List.Law.removing *)

Module taking. (* List.Law.taking *)

(* The loop of [take] puts its accumulator, reversed, in front of what [take] gives. *)
#[local]
Lemma loop
  : \forall {A : \Universe} (m : \List[A]) (k : \Nat0.Fast) (r : \List[A]),
      (fix go (k : \Nat0.Fast) (m : \List[A]) (r : \List[A]) {struct m} : \List[A] :=
        match m with
        | []      => reverse r
        | a :: m' =>
            match k with
            | Nat0.Fast.Zero       => reverse r
            | Nat0.Fast.Positive _ => go (Nat0.Fast.sub.saturating k 1) m' (a :: r)
            end
        end)
        k m r
      = fold.left (\swap (::)) (take k m) r.
Proof.
  intros A m.
  match m with | Nil | Cons a (m' by IH) end by List.induction.
  - intros k r.
    quod idem est.
  - intros k r.
    match k with | Zero | Positive p end; try? [quod idem est].
    apply \delta-reduction take to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    leibniz
      -> (IH (Nat0.Fast.sub.saturating (Nat0.Fast.Positive p) 1) (a :: r)),
      -> (IH (Nat0.Fast.sub.saturating (Nat0.Fast.Positive p) 1) (a :: []))
      in |- *.
    quod idem est.
Qed.

Module case. (* List.Law.taking.case *)

Module base. (* List.Law.taking.case.base *)

(* List.Law.taking.case.base.left *)
Theorem left : \forall {A : \Universe} (l : \List[A]), take Nat0.Fast.Zero l = [].
Proof.
  intros A l.
  match l with | Nil | Cons a l' end; quod idem est.
Qed.

(* List.Law.taking.case.base.right *)
Theorem right : \forall {A : \Universe} (n : \Nat0.Fast), take n (@List.Nil A) = [].
Proof.
  intros A n.
  quod idem est.
Qed.

End base. (* List.Law.taking.case.base *)

(* List.Law.taking.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (p : \Nat.Fast) (a : A) (l : \List[A]),
      take (Nat0.Fast.Positive p) (a :: l)
      = a :: take (Nat0.Fast.sub.saturating (Nat0.Fast.Positive p) 1) l.
Proof.
  intros A p a l.
  ipso (taking.loop l (Nat0.Fast.sub.saturating (Nat0.Fast.Positive p) 1) (a :: [])).
Qed.

End case. (* List.Law.taking.case *)

(* One more to take past the head is one more element kept. *)
(* List.Law.taking.increment *)
Lemma increment
  : \forall {A : \Universe} (a : A) (l : \List[A]) (n : \Nat0.Fast),
        take (\increment n) (a :: l) = a :: take n l.
Proof.
  intros A a l n.
  lemma back : Nat0.Fast.sub.saturating (\increment n) 1 = n.
  {
    mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
    leibniz
      -> (Nat0.Law.incrementation.specification (n \into \Nat0)),
      -> (Nat0.Law.addition.commutativity 1%n0 (n \into \Nat0))
      in |- *.
    let proof facto
      := Nat0.Law.subtraction.saturating.inversion.addition (n \into \Nat0)
        1%n0.
    ipso facto.
  }
  let proof positive := Nat0.Fast.Law.incrementation.positivity n.
  match positive with | introduction q e end.
  leibniz e in back |- *.
  leibniz
    -> (taking.case.recurrence q a l),
    -> back
    in |- *.
  quod idem est.
Qed.

(* List.Law.taking.length *)
Theorem length
  : \forall {A : \Universe} (l : \List[A]) (n : \Nat0.Fast),
      \cardinality (take n l) = \min n (\cardinality l).
Proof.
  intros A l.
  match l with | | a l' by IH end by List.induction.
  - intros n.
    leibniz (length.case.base (A := A)) in |- *.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    leibniz (Nat0.Law.minimum.right.annihilation (n \into \Nat0)) in |- *.
    quod idem est.
  - intros n.
    match (Nat0.Fast.Law.incrementation.exhaustion n) with | zero | positive end.
    + leibniz
        -> zero,
        -> (length.case.recurrence a l')
        in |- *.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
      leibniz (Nat0.Law.minimum.left.annihilation
                (\increment ((\cardinality l') \into \Nat0))) in |- *.
      quod idem est.
    + match positive with | introduction j e end.
      leibniz e in |- *.
      leibniz
        -> (taking.increment a l' j),
        -> (length.case.recurrence a (take j l')),
        -> (length.case.recurrence a l'),
        -> (IH j)
        in |- *.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
      let x := j \into \Nat0 in |- *.
      let y := (\cardinality l') \into \Nat0 in |- *.
      euclid (\increment (\min) x y)
        = (1%n0 \add (\min) x y)
            per Nat0.Law.incrementation.specification (\min x y)
        = (\min (1%n0 \add x) (1%n0 \add y))
            per Nat0.Law.minimum.left.distributivity.addition 1%n0 x y
        = (\min (1%n0 \add x) (\increment y)) per
          Nat0.Law.incrementation.specification y
        = (\min (\increment x)
          (\increment y))          per Nat0.Law.incrementation.specification x.
Qed.

(* Taking as many as there are keeps them all. *)
(* List.Law.taking.identity *)
Theorem identity : \forall {A : \Universe} (l : \List[A]), take (\cardinality l) l = l.
Proof.
  intros A l.
  match l with | | a l' by IH end by List.induction; try? [quod idem est].
  euclid take (\cardinality (a :: l')) (a :: l')
    = take (\increment (\cardinality l')) (a :: l') per length.case.recurrence a l'
    = a :: take (\cardinality l') l'               per taking.increment a l' (\cardinality l')
    = a :: l'                                      per IH.
Qed.

Module while. (* List.Law.taking.while *)

(* The loop of [take.while] puts its accumulator, reversed, in front of what
 * [take.while] gives.
 *)
#[local]
Lemma loop
  : \forall {A : \Universe} (p : A -> \Bool) (m : \List[A]) (r : \List[A]),
      (fix go (m : \List[A]) (r : \List[A]) {struct m} : \List[A] :=
        match m with
        | []      => reverse r
        | a :: m' =>
            match p a with
            | true  => go m' (a :: r)
            | false => reverse r
            end
        end)
        m r
      = fold.left (\swap (::)) (take.while p m) r.
Proof.
  intros A p m.
  match m with | Nil | Cons a (m' by IH) end by List.induction.
  - intros r.
    quod idem est.
  - intros r.
    apply \delta-reduction take.while to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    match (p a) with | true | false end; try? [quod idem est].
    leibniz
      -> (IH (a :: r)),
      -> (IH (a :: []))
      in |- *.
    quod idem est.
Qed.

Module case. (* List.Law.taking.while.case *)

(* List.Law.taking.while.case.base *)
Theorem base : \forall {A : \Universe} (p : A -> \Bool), take.while p (@List.Nil A) = [].
Proof.
  intros A p.
  quod idem est.
Qed.

(* List.Law.taking.while.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (p : A -> \Bool) (a : A) (l : \List[A]),
      take.while p (a :: l)
      = match p a with
        | true  => a :: take.while p l
        | false => []
        end.
Proof.
  intros A p a l.
  apply \delta-reduction take.while to |- * at 1.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  match (p a) with | true | false end; try? [quod idem est].
  ipso (taking.while.loop p l (a :: [])).
Qed.

End case. (* List.Law.taking.while.case *)

(* What [take.while p] keeps of [l], then what [drop.while p] leaves of it, is [l]. *)
(* List.Law.taking.while.concatenation *)
Theorem concatenation
  : \forall {A : \Universe} (p : A -> \Bool) (l : \List[A]),
      take.while p l ++ drop.while p l = l.
Proof.
  intros A p l.
  match l with | Nil | Cons a (l' by IH) end by List.induction; try? [quod idem est].
  leibniz (taking.while.case.recurrence p a l') in |- *.
  simpl.
  match (p a) with | true | false end; try? [quod idem est].
  leibniz
    -> (concatenation.case.recurrence a (take.while p l') (drop.while p l')),
    -> IH
    in |- *.
  quod idem est.
Qed.

(* What [take.while p] keeps of [l] is a prefix of [l]. *)
(* List.Law.taking.while.prefix *)
Theorem prefix
  : \forall {A : \Universe} (p : A -> \Bool) (l : \List[A]),
      \forsome (q : \List[A]), l = take.while p l ++ q.
Proof.
  intros A p l.
  exists (drop.while p l).
  ipso (taking.while.concatenation p l).
Qed.

End while. (* List.Law.taking.while *)

End taking. (* List.Law.taking *)

Module dropping. (* List.Law.dropping *)

(* List.Law.dropping.length *)
Theorem length
  : \forall {A : \Universe} (l : \List[A]) (n : \Nat0.Fast),
      \cardinality (drop n l) = Nat0.Fast.sub.saturating (\cardinality l) n.
Proof.
  intros A l.
  lemma past : \forall (b : A) (m : \List[A]) (k : \Nat0.Fast),
    drop (\increment k) (b :: m) = drop k m.
  {
    intros b m k.
    lemma back : Nat0.Fast.sub.saturating (\increment k) 1 = k.
    {
      mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
      leibniz
        -> (Nat0.Law.incrementation.specification (k \into \Nat0)),
        -> (Nat0.Law.addition.commutativity 1%n0 (k \into \Nat0))
        in |- *.
      let proof facto
        := Nat0.Law.subtraction.saturating.inversion.addition (k \into \Nat0)
          1%n0.
      ipso facto.
    }
    let proof positive := Nat0.Fast.Law.incrementation.positivity k.
    match positive with | introduction q e end.
    leibniz e in back |- *.
    simpl.
    leibniz back in |- *.
    quod idem est.
  }
  match l with | | a l' by IH end by List.induction.
  - intros n.
    match n with | | p end;
      quod idem est.
  - intros n.
    match (Nat0.Fast.Law.incrementation.exhaustion n) with | zero | positive end.
    + leibniz zero in |- *.
      lemma dropped
        : \cardinality (drop Nat0.Fast.Zero (a :: l')) = \increment (\cardinality l').
      { ipso (length.case.recurrence a l'). }
      leibniz
        -> dropped,
        -> (length.case.recurrence a l')
        in |- *.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
      leibniz (Nat0.Law.subtraction.saturating.right.identity
                (\increment ((\cardinality l') \into \Nat0))) in |- *.
      quod idem est.
    + match positive with | introduction j e end.
      leibniz e in |- *.
      leibniz
        -> (past a l' j),
        -> (IH j),
        -> (length.case.recurrence a l')
        in |- *.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
      let x := j \into \Nat0 in |- *.
      let y := (\cardinality l') \into \Nat0 in |- *.
      leibniz
        -> (Nat0.Law.incrementation.specification x),
        -> (Nat0.Law.incrementation.specification y),
        -> (Nat0.Law.subtraction.saturating.cancellation 1%n0 y x)
        in |- *.
      quod idem est.
Qed.

(* Dropping none keeps them all. *)
(* List.Law.dropping.identity *)
Theorem identity : \forall {A : \Universe} (l : \List[A]), drop Nat0.Fast.Zero l = l.
Proof.
  intros A l.
  match l with | | a l' end; quod idem est.
Qed.

Module while. (* List.Law.dropping.while *)

(* What [drop.while p] leaves of [l] is a suffix of [l]. *)
(* List.Law.dropping.while.suffix *)
Theorem suffix
  : \forall {A : \Universe} (p : A -> \Bool) (l : \List[A]),
      \forsome (q : \List[A]), l = q ++ drop.while p l.
Proof.
  intros A p l.
  match l with | | a l' by IH end by List.induction.
  - exists [].
    quod idem est.
  - simpl.
    match (p a) with | | end.
    + match IH with | introduction q e end.
      exists (a :: q).
      leibniz (concatenation.case.recurrence a q (drop.while p l')) in |- *.
      leibniz (symm e) in |- *.
      quod idem est.
    + exists [].
      quod idem est.
Qed.

End while. (* List.Law.dropping.while *)

End dropping. (* List.Law.dropping *)

Module splitting. (* List.Law.splitting *)

(* List.Law.splitting.decomposition *)
Theorem decomposition
  : \forall {A : \Universe} (l : \List[A]) (n : \Nat0.Fast),
      take n l ++ drop n l = l.
Proof.
  intros A l.
  match l with | | a l' by IH end by List.induction.
  - intros n.
    quod idem est.
  - intros n.
    match n with | | p end; try? [quod idem est].
    euclid take (Nat0.Fast.Positive p) (a :: l') ++ drop (Nat0.Fast.Positive p) (a :: l')
      = (a :: take (Nat0.Fast.sub.saturating (Nat0.Fast.Positive p) 1) l')
          ++ drop (Nat0.Fast.Positive p) (a :: l')
          per taking.case.recurrence p a l'
      = (a :: take (Nat0.Fast.sub.saturating (Nat0.Fast.Positive p) 1) l')
          ++ drop (Nat0.Fast.sub.saturating (Nat0.Fast.Positive p) 1) l'
          per definitionem
      = a :: (take (Nat0.Fast.sub.saturating (Nat0.Fast.Positive p) 1) l'
              ++ drop (Nat0.Fast.sub.saturating (Nat0.Fast.Positive p) 1) l')
          per concatenation.case.recurrence a
                (take (Nat0.Fast.sub.saturating (Nat0.Fast.Positive p) 1) l')
                (drop (Nat0.Fast.sub.saturating (Nat0.Fast.Positive p) 1) l')
      = a :: l'
          per IH (Nat0.Fast.sub.saturating (Nat0.Fast.Positive p) 1).
Qed.

End splitting. (* List.Law.splitting *)

Module repeating. (* List.Law.repeating *)

Module nat. (* List.Law.repeating.nat *)

(* The loop of [repeat.nat] moves one [a] from its accumulator to the front. *)
#[local]
Lemma loop
  : \forall {A : \Universe} (a : A) (j : \Nat) (r : \List[A]),
      (fix go (j : \Nat) (r : \List[A]) : \List[A] :=
        match j with
        | Nat.One          => a :: r
        | Nat.Successor j' => go j' (a :: r)
        end)
        j (a :: r)
      = a
        :: (fix go (j : \Nat) (r : \List[A]) : \List[A] :=
             match j with
             | Nat.One          => a :: r
             | Nat.Successor j' => go j' (a :: r)
             end)
             j r.
Proof.
  intros A a j.
  match j with | One | Successor (j' by IH) end by Nat.induction.
  - intro r.
    quod idem est.
  - intro r.
    ipso (IH (a :: r)).
Qed.

Module case. (* List.Law.repeating.nat.case *)

(* List.Law.repeating.nat.case.base *)
Theorem base : \forall {A : \Universe} (a : A), repeat.nat Nat.One a = a :: [].
Proof.
  intros A a.
  quod idem est.
Qed.

(* List.Law.repeating.nat.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (k : \Nat) (a : A),
      repeat.nat (Nat.Successor k) a = a :: repeat.nat k a.
Proof.
  intros A k a.
  ipso (repeating.nat.loop a k []).
Qed.

End case. (* List.Law.repeating.nat.case *)

End nat. (* List.Law.repeating.nat *)

Module case. (* List.Law.repeating.case *)

(* List.Law.repeating.case.base *)
Theorem base : \forall {A : \Universe} (a : A), repeat Nat0.Fast.Zero a = [].
Proof.
  intros A a.
  quod idem est.
Qed.

End case. (* List.Law.repeating.case *)

(* [repeat] reads its count from the bits; [repeat.nat] walks it in unary. *)
(* List.Law.repeating.specification *)
Theorem specification
  : \forall {A : \Universe} (q : \Nat.Fast) (a : A),
      repeat (q \into \Nat0.Fast) a = repeat.nat (q \into \Nat) a.
Proof.
  intros A q a.
  lemma split
    : \forall (m : \Nat) (k : \Nat),
        repeat.nat (m \add k) a = concat (repeat.nat m a) (repeat.nat k a).
  {
    intros m k.
    match m with | One | Successor (m' by IH) end by Nat.induction.
    - ipso (repeating.nat.case.recurrence k a).
    - euclid repeat.nat ((Nat.Successor m') \add k) a
        = repeat.nat (Nat.Successor (m' \add k)) a       per definitionem
        = a :: repeat.nat (m' \add k) a
            per repeating.nat.case.recurrence (m' \add k) a
        = a :: concat (repeat.nat m' a) (repeat.nat k a) per IH
        = concat (a :: repeat.nat m' a) (repeat.nat k a)
            per concatenation.case.recurrence a (repeat.nat m' a) (repeat.nat k a)
        = concat (repeat.nat (Nat.Successor m') a) (repeat.nat k a)
            per repeating.nat.case.recurrence m' a.
  }
  lemma doubling
    : \forall (p : \Nat.Fast) (m : \Nat) (r : \List[A]),
        (fix go (q : \Nat.Fast) (block : \List[A]) (r : \List[A]) : \List[A] :=
          match q with
          | Nat.Fast.Unity        => block ++ r
          | Nat.Fast.AppendZero b => go b (block ++ block) r
          | Nat.Fast.AppendOne b  => go b (block ++ block) (block ++ r)
          end)
          p (repeat.nat m a) r
        = repeat.nat ((p \into \Nat) \mul m) a ++ r.
  {
    intro p.
    match p with | Unity | AppendZero (b by IH) | AppendOne (b by IH) end
      by Nat.Fast.induction.
    - intros m r.
      quod idem est.
    - intros m r.
      leibniz (symm (&split m m)) in |- *.
      leibniz
        -> (IH (m \add m) r),
        -> (Nat.Law.multiplication.left.distributivity.over.addition
              (b \into \Nat) m m)
        in |- *.
      leibniz (symm (Nat.Law.multiplication.right.distributivity.over.addition m
                      (b \into \Nat) (b \into \Nat))) in |- *.
      quod idem est.
    - intros m r.
      leibniz (symm (&split m m)) in |- *.
      leibniz (IH (m \add m) (repeat.nat m a ++ r)) in |- *.
      leibniz (symm (concatenation.associativity
                      (repeat.nat ((b \into \Nat) \mul (m \add m)) a)
                      (repeat.nat m a) r)) in |- *.
      leibniz (symm (&split ((b \into \Nat) \mul (m \add m)) m)) in |- *.
      leibniz (Nat.Law.multiplication.left.distributivity.over.addition
                (b \into \Nat) m m) in |- *.
      leibniz (Nat.Law.addition.commutativity
                (((b \into \Nat) \mul m) \add ((b \into \Nat) \mul m))
                m) in |- *.
      leibniz (symm (Nat.Law.multiplication.right.distributivity.over.addition m
                      (b \into \Nat) (b \into \Nat))) in |- *.
      quod idem est.
  }
  let proof d := doubling q Nat.One [].
  leibniz
    -> (Nat.Law.multiplication.right.identity (q \into \Nat)),
    -> (concatenation.right.identity (repeat.nat (q \into \Nat) a))
    in d.
  ipso d.
Qed.

(* A positive count is [repeat.nat] of it, which adds one element for each step of the
 * count.
 *)
(* List.Law.repeating.length *)
Theorem length
  : \forall {A : \Universe} (n : \Nat0.Fast) (a : A), \cardinality (repeat n a) = n.
Proof.
  intros A n a.
  match n with | Zero | Positive q end; try? [quod idem est].
  lemma counting
    : \forall (k : \Nat),
        \cardinality (repeat.nat k a) = (k \into \Nat.Fast \into \Nat0.Fast).
  {
    intro k.
    match k with | One | Successor (k' by IH) end by Nat.induction.
    - quod idem est.
    - leibniz
        -> (repeating.nat.case.recurrence k' a),
        -> (length.case.recurrence a (repeat.nat k' a)),
        -> IH
        in |- *.
      quod idem est.
  }
  leibniz (symm (Nat0.Fast.Law.conversion.from.nat.fast.computation q)) in |- *.
  leibniz
    -> (repeating.specification q a),
    -> (counting (q \into \Nat)),
    -> (Nat.Fast.Law.conversion.section q)
    in |- *.
  quod idem est.
Qed.

End repeating. (* List.Law.repeating *)

Module sum. (* List.Law.sum *)

(* List.Law.sum.catamorphism *)
Theorem catamorphism
  : \forall {A : \Universe} {I : Add A A A} {zero : A} {M : Monoid (\add) zero} (l : \List[A]),
      sum l = fold.right (\add) zero l.
Proof.
  intros A I zero M l.
  ipso (folding2.duality (\add) zero (\identity) l).
Qed.

Module additivity. (* List.Law.sum.additivity *)

Module over. (* List.Law.sum.additivity.over *)

(* List.Law.sum.additivity.over.concatenation *)
Theorem concatenation
  : \forall {A : \Universe} {I : Add A A A} {zero : A} {M : Monoid (\add) zero}
      (l1 : \List[A]) (l2 : \List[A]),
      sum (l1 ++ l2) = sum l1 \add sum l2.
Proof.
  intros A I zero M l1 l2.
  leibniz
    -> (sum.catamorphism (l1 ++ l2)),
    -> (sum.catamorphism l1),
    -> (sum.catamorphism l2)
    in |- *.
  match l1 with | | a l1' by IH end by List.induction.
  - match (Monoid.identity (fold.right (\add) zero l2)) with | left _ end.
    ipso (symm left).
  - leibniz
      -> (concatenation.case.recurrence a l1' l2),
      -> (folding1.right.case.recurrence (\add) zero a (l1' ++ l2)),
      -> (folding1.right.case.recurrence (\add) zero a l1')
      in |- *.
    leibniz IH in |- *.
    ipso (Associative.associativity a (fold.right (\add) zero l1') (fold.right (\add) zero l2)).
Qed.

End over. (* List.Law.sum.additivity.over *)

End additivity. (* List.Law.sum.additivity *)

End sum. (* List.Law.sum *)

Module product. (* List.Law.product *)

(* List.Law.product.catamorphism *)
Theorem catamorphism
  : \forall {A : \Universe} {I : Mul A A A} {one : A} {M : Monoid (\mul) one} (l : \List[A]),
      product l = fold.right (\mul) one l.
Proof.
  intros A I one M l.
  ipso (folding2.duality (\mul) one (\identity) l).
Qed.

Module multiplicativity. (* List.Law.product.multiplicativity *)

Module over. (* List.Law.product.multiplicativity.over *)

(* List.Law.product.multiplicativity.over.concatenation *)
Theorem concatenation
  : \forall {A : \Universe} {I : Mul A A A} {one : A} {M : Monoid (\mul) one}
      (l1 : \List[A]) (l2 : \List[A]),
      product (l1 ++ l2) = product l1 \mul product l2.
Proof.
  intros A I one M l1 l2.
  leibniz
    -> (product.catamorphism (l1 ++ l2)),
    -> (product.catamorphism l1),
    -> (product.catamorphism l2)
    in |- *.
  match l1 with | | a l1' by IH end by List.induction.
  - match (Monoid.identity (fold.right (\mul) one l2)) with | left _ end.
    ipso (symm left).
  - leibniz
      -> (concatenation.case.recurrence a l1' l2),
      -> (folding1.right.case.recurrence (\mul) one a (l1' ++ l2)),
      -> (folding1.right.case.recurrence (\mul) one a l1')
      in |- *.
    leibniz IH in |- *.
    ipso (Associative.associativity a (fold.right (\mul) one l1') (fold.right (\mul) one l2)).
Qed.

End over. (* List.Law.product.multiplicativity.over *)

End multiplicativity. (* List.Law.product.multiplicativity *)

End product. (* List.Law.product *)

Module counting. (* List.Law.counting *)

Module accumulator. (* List.Law.counting.accumulator *)

(* List.Law.counting.accumulator.generality *)
Theorem generality
  : \forall {A : \Universe} (p : A -> \Bool) (k : \Nat0.Fast) (l : \List[A]),
      fold.left
        (\fun (k : \Nat0.Fast) (a : A) .
          match p a with
          | true  => \increment k
          | false => k
          end)
        k l
      = (count p l) \add k.
Proof.
  intros A p k l.
  let step
    := (\fun (k : \Nat0.Fast) (a : A) .
          match p a with
          | true  => \increment k
          | false => k
          end) in |- *.
  extro k.
  match l with | | a l' by IH end by List.induction.
  - intro k.
    quod idem est.
  - intro k.
    lemma shift
      : \forall (c : \Nat0.Fast), c \add (step k a) = (c \add (step Nat0.Fast.Zero a)) \add k.
    { intro c.
      apply \delta-reduction &step to |- *.
      apply \beta-reduction to |- *.
      match (p a) with | | end.
      - mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
        let x := c \into \Nat0 in |- *.
        let y := k \into \Nat0 in |- *.
        euclid x \add (\increment y)
          = x \add (1%n0 \add y)              per Nat0.Law.incrementation.specification y
          = (x \add 1%n0) \add y              per Nat0.Law.addition.associativity x 1%n0 y
          = (x \add (1%n0 \add 0%n0)) \add y  per Nat0.Law.addition.right.identity 1%n0
          = (x \add (\increment 0%n0)) \add y per Nat0.Law.incrementation.specification 0%n0.
      - mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
        let x := c \into \Nat0 in |- *.
        let y := k \into \Nat0 in |- *.
        euclid x \add y = (x \add 0%n0) \add y per Nat0.Law.addition.right.identity x. }
    euclid fold.left step k (a :: l')
      = fold.left step (step k a) l'                         per definitionem
      = (count p l') \add (step k a)                         per IH (step k a)
      = ((count p l') \add (step Nat0.Fast.Zero a)) \add k  per shift (count p l')
      = (fold.left step (step Nat0.Fast.Zero a) l') \add k   per IH (step Nat0.Fast.Zero a)
      = (count p (a :: l')) \add k                            per definitionem.
Qed.

End accumulator. (* List.Law.counting.accumulator *)

Module case. (* List.Law.counting.case *)

(* List.Law.counting.case.base *)
Theorem base : \forall {A : \Universe} (p : A -> \Bool), count p [] = Nat0.Fast.Zero.
Proof.
  intros A p.
  quod idem est.
Qed.

(* List.Law.counting.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (p : A -> \Bool) (a : A) (l : \List[A]),
      count p (a :: l)
      = match p a with
        | true  => \increment (count p l)
        | false => count p l
        end.
Proof.
  intros A p a l.
  lemma first
    : count p (a :: l)
      = fold.left
          (\fun (k : \Nat0.Fast) (a : A) .
            match p a with
            | true  => \increment k
            | false => k
            end)
          (match p a with
          | true  => \increment Nat0.Fast.Zero
          | false => Nat0.Fast.Zero
          end)
          l.
  { quod idem est. }
  leibniz first in |- *.
  match (p a) with | | end.
  - leibniz (counting.accumulator.generality p (\increment Nat0.Fast.Zero) l) in |- *.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    let x := (count p l) \into \Nat0 in |- *.
    euclid x \add (\increment 0%n0)
      = x \add (1%n0 \add 0%n0) per Nat0.Law.incrementation.specification 0%n0
      = x \add 1%n0            per Nat0.Law.addition.right.identity 1%n0
      = 1%n0 \add x            per Nat0.Law.addition.commutativity x 1%n0
      = \increment x           per Nat0.Law.incrementation.specification x.
  - quod idem est.
Qed.

End case. (* List.Law.counting.case *)

(* List.Law.counting.specification *)
Theorem specification
  : \forall {A : \Universe} (p : A -> \Bool) (l : \List[A]), count p l = \cardinality (filter p l).
Proof.
  intros A p l.
  match l with | | a l' by IH end by List.induction; try? [quod idem est].
  leibniz
    -> (counting.case.recurrence p a l'),
    -> (filtering.case.recurrence p a l')
    in |- *.
  match (p a) with | | end.
  - leibniz
      -> (length.case.recurrence a (filter p l')),
      -> IH
      in |- *.
    quod idem est.
  - ipso IH.
Qed.

Module additivity. (* List.Law.counting.additivity *)

Module over. (* List.Law.counting.additivity.over *)

(* List.Law.counting.additivity.over.concatenation *)
Theorem concatenation
  : \forall {A : \Universe} (p : A -> \Bool) (l1 : \List[A]) (l2 : \List[A]),
      count p (l1 ++ l2) = count p l1 \add count p l2.
Proof.
  intros A p l1 l2.
  match l1 with | | a l1' by IH end by List.induction; try? [quod idem est].
  leibniz
    -> (concatenation.case.recurrence a l1' l2),
    -> (counting.case.recurrence p a (l1' ++ l2)),
    -> (counting.case.recurrence p a l1')
    in |- *.
  match (p a) with | | end.
  - leibniz IH in |- *.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    let x := (count p l1') \into \Nat0 in |- *.
    let y := (count p l2) \into \Nat0 in |- *.
    leibniz
      -> (Nat0.Law.incrementation.specification (x \add y)),
      -> (Nat0.Law.incrementation.specification x),
      -> (Nat0.Law.addition.associativity 1%n0 x y)
      in |- *.
    quod idem est.
  - ipso IH.
Qed.

End over. (* List.Law.counting.additivity.over *)

End additivity. (* List.Law.counting.additivity *)

(* A positive count is [repeat.nat] of it, each step of which adds one [a], counted or not as
 * [p a] says.
 *)
(* List.Law.counting.repeating *)
Theorem repeating
  : \forall {A : \Universe} (p : A -> \Bool) (n : \Nat0.Fast) (a : A),
      count p (repeat n a) = Support.iverson Nat0.Fast.Zero n (p a).
Proof.
  intros A p n a.
  match (p a) with | | end |- c.
  - apply \delta-reduction Support.iverson to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    match n with | Zero | Positive q end; try? [quod idem est].
    leibniz (symm (Nat0.Fast.Law.conversion.from.nat.fast.computation q)) in |- *.
    lemma counted
      : \forall (k : \Nat),
          count p (repeat.nat k a) = (k \into \Nat.Fast \into \Nat0.Fast).
    {
      intro k.
      match k with | One | Successor (k' by IH) end by Nat.induction.
      - leibniz
          -> (repeating.nat.case.base a),
          -> (counting.case.recurrence p a []),
          -> c
          in |- *.
        quod idem est.
      - leibniz
          -> (repeating.nat.case.recurrence k' a),
          -> (counting.case.recurrence p a (repeat.nat k' a)),
          -> c,
          -> IH
          in |- *.
        quod idem est.
    }
    leibniz
      -> (repeating.specification q a),
      -> (counted (q \into \Nat)),
      -> (Nat.Fast.Law.conversion.section q)
      in |- *.
    quod idem est.
  - apply \delta-reduction Support.iverson to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    match n with | Zero | Positive q end; try? [quod idem est].
    lemma uncounted : \forall (k : \Nat), count p (repeat.nat k a) = 0.
    {
      intro k.
      match k with | One | Successor (k' by IH) end by Nat.induction.
      - leibniz
          -> (repeating.nat.case.base a),
          -> (counting.case.recurrence p a []),
          -> c
          in |- *.
        quod idem est.
      - leibniz
          -> (repeating.nat.case.recurrence k' a),
          -> (counting.case.recurrence p a (repeat.nat k' a)),
          -> c,
          -> IH
          in |- *.
        quod idem est.
    }
    leibniz (symm (Nat0.Fast.Law.conversion.from.nat.fast.computation q)) in |- *.
    leibniz (repeating.specification q a) in |- *.
    ipso (uncounted (q \into \Nat)).
Qed.

Module zero. (* List.Law.counting.zero *)

(* List.Law.counting.zero.specification *)
Theorem specification
  : \forall {A : \Universe} (p : A -> \Bool) (l : \List[A]),
      count p l = Nat0.Fast.Zero \Biconditional Proposition.All (\fun (a : A) . p a = false) l.
Proof.
  intros A p l.
  match l with | | a l' by IH end by List.induction.
  - leibniz (counting.case.base p) in |- *.
    simpl.
    divide et impera.
    + intro e.
      ipso \verum.
    + intro v.
      quod idem est.
  - leibniz (counting.case.recurrence p a l') in |- *.
    simpl.
    match (p a) with | | end.
    + divide et impera.
      * intro e.
        mutatis mutandis (\Nat0.Fast -> \Nat0) in e.
        let x := (count p l') \into \Nat0 in e.
        leibniz (Nat0.Law.incrementation.specification x) in e.
        leibniz (Nat0.Law.addition.commutativity 1%n0 x) in e.
        let proof r := Nat0.Law.addition.right.identity.absence x Nat.One.
        apply \delta-reduction (\neg _) to r.
        apply \beta-reduction to r.
        modus ponens r, e |- f.
        ex f quodlibet.
      * intro c.
        match c with | e f end.
        ex e quodlibet.
    + divide et impera.
      * intro e.
        modus aequans IH, e |- all'.
        ipso ((refl false) \conj all').
      * intro c.
        match c with | e all' end.
        ipso (modus aequans IH, all').
Qed.

End zero. (* List.Law.counting.zero *)

End counting. (* List.Law.counting *)

Module sortedness. (* List.Law.sortedness *)

(* [a] between two sorted lists, all of the left one before [a] and all of
 * the right one after it: transitivity carries each element of the left
 * past [a] to every element of the right.
 *)
(* List.Law.sortedness.concatenation *)
Theorem concatenation
  : \forall {A : \Universe} (R : A -> A -> \Prop),
      (\forall (a : A) (b : A) (c : A),
        R a b -> R b c -> R a c) ->
      \forall (l : \List[A]) (a : A) (m : \List[A]),
        Proposition.Sorted R l -> Proposition.Sorted R m ->
        Proposition.All (\fun (b : A) . R b a) l -> Proposition.All (\fun (b : A) . R a b) m ->
        Proposition.Sorted R (l ++ a :: m).
Proof.
  intros A R transitive l a m.
  match l with | | b l' by IH end by List.induction.
  - intros sl sm al am.
    simpl.
    conj am, sm.
  - intros sl sm al am.
    let proof sl0 := simpl sl.
    match sl0 with | bl sl' end.
    let proof al0 := simpl al.
    match al0 with | ba al' end.
    leibniz (concatenation.case.recurrence b l' (a :: m)) in |- *.
    simpl.
    divide et impera.
    + lemma bm : Proposition.All (\fun (c : A) . R b c) m.
      {
        let proof facto
          := quantification.all.monotonicity
              (\fun (c : A) (e : R a c) . transitive b a c ba e) am.
        ipso facto.
      }
      let proof bam
        : Proposition.All (\fun (c : A) . R b c) (a :: m)
        := ba \conj bm.
      let proof facto
        := quantification.all.backward.distributivity.over.concatenation (bl \conj bam).
      ipso facto.
    + ipso (IH sl' sm al' am).
Qed.

(* A sorted list around [a] is sorted on each side, with [a] above its left
 * side and below its right side.
 *)
(* List.Law.sortedness.decomposition *)
Theorem decomposition
  : \forall {A : \Universe} (R : A -> A -> \Prop) (l : \List[A]) (a : A) (m : \List[A]),
      Proposition.Sorted R (l ++ a :: m) ->
        Proposition.Sorted R l \Conjunction Proposition.Sorted R m
        \Conjunction Proposition.All (\fun (b : A) . R b a) l
                      \Conjunction Proposition.All (\fun (b : A) . R a b) m.
Proof.
  intros A R l a m.
  match l with | | b l' by IH end by List.induction.
  - intro s.
    let proof s0 := simpl s.
    match s0 with | am sm end.
    ipso (\verum \conj sm \conj \verum \conj am).
  - intro s.
    leibniz (concatenation.case.recurrence b l' (a :: m)) in s.
    let proof s0 := simpl s.
    match s0 with | bl sl end.
    let proof parts := IH sl.
    match parts with | sl' rest end.
    match rest with | sm rest' end.
    match rest' with | al am end.
    let proof halves := quantification.all.forward.distributivity.over.concatenation bl.
    match halves with | bl' bam end.
    let proof bam0 := simpl bam.
    match bam0 with | ba _ end.
    ipso ((bl' \conj sl') \conj sm \conj (ba \conj al) \conj am).
Qed.

(* List.Law.sortedness.mapping *)
Theorem mapping
  : \forall {A : \Universe} {B : \Universe} (R : B -> B -> \Prop) (f : A -> B)
        (l : \List[A]),
      Proposition.Sorted R (f \map l)
        \Biconditional Proposition.Sorted (\fun (a : A) (b : A) . R (f a) (f b)) l.
Proof.
  intros A B R f l.
  lemma under
    : \forall (P : B -> \Prop) (k : \List[A]),
        Proposition.All P (f \map k) \Biconditional Proposition.All (P \compose f) k.
  {
    intros P k.
    match k with | | a k' by IH end by List.induction.
    - simpl.
      ipso (Biconditional.Law.reflexivity _).
    - leibniz (mapping.case.recurrence f a k') in |- *.
      simpl.
      divide et impera;
        intro w;
        match w with | pa rest end;
        ipso (pa \conj (modus aequans IH, rest)).
  }
  match l with | | a l' by IH end by List.induction.
  - simpl.
    ipso (Biconditional.Law.reflexivity _).
  - leibniz (mapping.case.recurrence f a l') in |- *.
    simpl.
    let proof q := under (R (f a)) l'.
    divide et impera;
      intro w;
      match w with | al sl end;
      ipso ((modus aequans q, al) \conj (modus aequans IH, sl)).
Qed.

(* List.Law.sortedness.filtering *)
Theorem filtering
  : \forall {A : \Universe} (R : A -> A -> \Prop) (p : A -> \Bool) (l : \List[A]),
      Proposition.Sorted R l -> Proposition.Sorted R (filter p l).
Proof.
  intros A R p l.
  match l with | | a l' by IH end by List.induction.
  - ut supra.
  - intro s.
    simpl s.
    match s with | al sl end.
    leibniz (filtering.case.recurrence p a l') in |- *.
    match (p a) with | | end.
    + simpl.
      lemma below : \forall (b : A), Proposition.BelongsTo b (filter p l') -> R a b.
      {
        intros b c.
        let proof m := modus aequans (filtering.specification p b l'), c.
        match m with | cb _ end.
        ipso (quantification.all.forward.specification al b cb).
      }
      let proof facto := (quantification.all.backward.specification below) \conj (IH sl).
      ipso facto.
    + ipso (IH sl).
Qed.

(* Under a strict order, the first element of a sorted list is the least
 * one, so two sorted lists of the same elements begin alike and, by
 * induction, agree throughout.
 *)
(* List.Law.sortedness.uniqueness *)
Theorem uniqueness
  : \forall {A : \Universe} (R : A -> A -> \Prop),
      (\forall (a : A), \neg (R a a)) ->
      (\forall (a : A) (b : A) (c : A),
        R a b -> R b c -> R a c) ->
      \forall (l1 : \List[A]) (l2 : \List[A]),
        Proposition.Sorted R l1 -> Proposition.Sorted R l2 ->
        (\forall (a : A), Proposition.BelongsTo a l1 \Biconditional Proposition.BelongsTo a l2) ->
        l1 = l2.
Proof.
  intros A R irreflexive transitive l1.
  match l1 with | | a l1' by IH end by List.induction.
  - intros l2 s1 s2 same.
    match l2 with | | b l2' end; try? [quod idem est].
    lemma held : Proposition.BelongsTo b (b :: l2').
    {
      ipso ((Identity.reflexivity b) \disj _).
    }
    let proof c := modus aequans (same b), held.
    ex c quodlibet.
  - intros l2 s1 s2 same.
    lemma held : Proposition.BelongsTo a (a :: l1').
    {
      ipso ((Identity.reflexivity a) \disj _).
    }
    match l2 with | | b l2' end.
    + let proof c := modus aequans (same a), held.
      ex c quodlibet.
    + simpl s1.
      match s1 with | a1 s1' end.
      simpl s2.
      match s2 with | b2 s2' end.
      lemma ab : a = b.
      {
        let proof ain := modus aequans (same a), held.
        leibniz (membership.case.recurrence a b l2') in ain.
        match ain with | e | ain' end.
        - ipso e.
        - let proof ba := quantification.all.forward.specification b2 a ain'.
          lemma bheld : Proposition.BelongsTo b (b :: l2').
          {
            ipso ((Identity.reflexivity b) \disj _).
          }
          let proof bin := modus aequans (same b), bheld.
          leibniz (membership.case.recurrence b a l1') in bin.
          match bin with | e | bin' end.
          + ipso e.
          + let proof ab' := quantification.all.forward.specification a1 b bin'.
            let proof aa := transitive a b a ab' ba.
            ex (irreflexive a aa) quodlibet.
      }
      lemma same' : \forall (x : A), Proposition.BelongsTo x l1' \Biconditional Proposition.BelongsTo x l2'.
      {
        intro x.
        divide et impera.
        - intro c.
          lemma c1 : Proposition.BelongsTo x (a :: l1').
          {
            disj _, c.
          }
          let proof c2 := modus aequans (same x), c1.
          leibniz (membership.case.recurrence x b l2') in c2.
          match c2 with | e | c3 end.
          + let proof ax
              : R a x
              := quantification.all.forward.specification a1 x c.
            leibniz e in ax.
            leibniz (symm ab) in ax.
            ex (irreflexive a ax) quodlibet.
          + ipso c3.
        - intro c.
          lemma c1 : Proposition.BelongsTo x (b :: l2').
          {
            disj _, c.
          }
          let proof c2 := modus aequans (same x), c1.
          leibniz (membership.case.recurrence x a l1') in c2.
          match c2 with | e | c3 end.
          + let proof bx
              : R b x
              := quantification.all.forward.specification b2 x c.
            leibniz
              -> e,
              -> ab
              in bx.
            ex (irreflexive b bx) quodlibet.
          + ipso c3.
      }
      leibniz
        -> ab,
        -> (IH l2' s1' s2' same')
        in |- *.
      quod idem est.
Qed.

(* A list sorted by [R] is sorted by every relation that holds wherever [R] does. *)
(* List.Law.sortedness.monotonicity *)
Theorem monotonicity
  : \forall {A : \Universe} {R : A -> A -> \Prop} {S : A -> A -> \Prop},
      (\forall (a : A) (b : A), R a b -> S a b) ->
      \forall (l : \List[A]), Proposition.Sorted R l -> Proposition.Sorted S l.
Proof.
  intros A R S inclusion l.
  match l with | | a l' by IH end by List.induction.
  - intro s.
    ipso \verum.
  - intro s.
    simpl s.
    match s with | al sl end.
    ipso ((quantification.all.monotonicity (inclusion a) al) \conj (IH sl)).
Qed.

Module order. (* List.Law.sortedness.order *)

Module strict. (* List.Law.sortedness.order.strict *)

(* A list is sorted by the test [(\precedes)] exactly when it is sorted by the order. *)
(* List.Law.sortedness.order.strict.reflection *)
Theorem reflection
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (l : \List[A]),
      Proposition.Sorted (\fun (x : A) (y : A) . (x \precedes y) = true) l \Biconditional Proposition.Sorted R l.
Proof.
  intros A E R O l.
  divide et impera.
  - lemma forth : \forall (a : A) (b : A), (a \precedes b) = true -> R a b.
    {
      intros a b t.
      ipso (modus aequans (Ordered.reflection a b), t).
    }
    ipso (sortedness.monotonicity forth l).
  - lemma back : \forall (a : A) (b : A), R a b -> (a \precedes b) = true.
    {
      intros a b r.
      ipso (modus aequans (Ordered.reflection a b), r).
    }
    ipso (sortedness.monotonicity back l).
Qed.

End strict. (* List.Law.sortedness.order.strict *)

(* A list is sorted by the test [(\precedes_or_equal_to)] exactly when it is sorted by the
 * order or equality.
 *)
(* List.Law.sortedness.order.reflection *)
Theorem reflection
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (l : \List[A]),
      Proposition.Sorted (\fun (x : A) (y : A) . (x \precedes_or_equal_to y) = true) l
      \Biconditional Proposition.Sorted (Closure.Reflexive R) l.
Proof.
  intros A E R O l.
  divide et impera.
  - lemma forth
      : \forall (a : A) (b : A), (a \precedes_or_equal_to b) = true -> Closure.Reflexive R a b.
    {
      intros a b t.
      ipso (modus aequans (Ordered.Law.order.reflection a b), t).
    }
    ipso (sortedness.monotonicity forth l).
  - lemma back
      : \forall (a : A) (b : A), Closure.Reflexive R a b -> (a \precedes_or_equal_to b) = true.
    {
      intros a b r.
      ipso (modus aequans (Ordered.Law.order.reflection a b), r).
    }
    ipso (sortedness.monotonicity back l).
Qed.

End order. (* List.Law.sortedness.order *)

Module under. (* List.Law.sortedness.under *)

(* Where [ordering] is transitive, [test.sorted.under ordering] decides sortedness by it. *)
(* List.Law.sortedness.under.reflection *)
Theorem reflection
  : \forall {A : \Universe} {ordering : A -> A -> \Bool},
      (\forall (a : A) (b : A) (c : A),
        ordering a b = true -> ordering b c = true -> ordering a c = true) ->
      \forall (l : \List[A]),
        test.sorted.under ordering l = true
        \Biconditional Proposition.Sorted (\fun (x : A) (y : A) . ordering x y = true) l.
Proof.
  intros A ordering transitive l.
  match l with | | a l' by IH end by List.induction.
  - divide et impera.
    + intro t.
      ipso \verum.
    + intro s.
      quod idem est.
  - match l' with | Nil | Cons b l'' end.
    + divide et impera.
      * intro t.
        ipso (\verum \conj \verum).
      * intro s.
        quod idem est.
    + lemma step
        : test.sorted.under ordering (a :: b :: l'')
          = match ordering a b with
            | true  => test.sorted.under ordering (b :: l'')
            | false => false
            end.
      {
        quod idem est.
      }
      divide et impera.
      * intro t.
        leibniz step in t.
        match (ordering a b) with | | end |- ab.
        --
          let proof s := modus aequans IH, t.
          let proof s0 := simpl s.
          match s0 with | bl rl end.
          lemma al : Proposition.All (\fun (y : A) . ordering a y = true) l''.
          {
            ipso
              (quantification.all.monotonicity
                (\fun (x : A) (bx : ordering b x = true) . transitive a b x ab bx) bl).
          }
          ipso ((ab \conj al) \conj s).
        -- ex t quodlibet.
      * intro s.
        let proof s0 := simpl s.
        match s0 with | here beyond end.
        match here with | ab al end.
        leibniz step in |- *.
        leibniz ab in |- *.
        ipso (modus aequans IH, beyond).
Qed.

End under. (* List.Law.sortedness.under *)

(* [test.sorted] decides that a list is sorted by the order or equality. *)
(* List.Law.sortedness.reflection *)
Theorem reflection
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (l : \List[A]),
      test.sorted l = true \Biconditional Proposition.Sorted (Closure.Reflexive R) l.
Proof.
  intros A E R O l.
  let proof tested := sortedness.under.reflection Ordered.Law.order.transitivity l.
  let proof bridge := sortedness.order.reflection l.
  divide et impera.
  - intro t.
    ipso (modus aequans bridge, (modus aequans tested, t)).
  - intro s.
    ipso (modus aequans tested, (modus aequans bridge, s)).
Qed.

Module length. (* List.Law.sortedness.length *)

(* Under a strict order, a sorted list whose elements all lie in another sorted list is no
 * longer than it, since neither repeats an element.
 *)
(* List.Law.sortedness.length.monotonicity *)
Theorem monotonicity
  : \forall {A : \Universe} (R : A -> A -> \Prop),
      (\forall (a : A), \neg (R a a)) ->
      (\forall (a : A) (b : A) (c : A),
        R a b -> R b c -> R a c) ->
      \forall (l : \List[A]) (m : \List[A]),
        Proposition.Sorted R l
          -> Proposition.Sorted R m
          -> (\forall (a : A), Proposition.BelongsTo a l -> Proposition.BelongsTo a m)
          -> \cardinality l <= \cardinality m.
Proof.
  intros A R irreflexive transitive l m.
  lemma bottom : \forall (x : \Nat0.Fast), 0 <= x.
  {
    intro x.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    ipso (Nat0.Law.order.bottom _).
  }
  lemma lift : \forall (x : \Nat0.Fast) (y : \Nat0.Fast),
    x <= y -> (\increment x) <= (\increment y).
  {
    intros x y h.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in h |- *.
    leibniz
      -> (Nat0.Law.incrementation.specification (x \into \Nat0)),
      -> (Nat0.Law.incrementation.specification (y \into \Nat0))
      in |- *.
    ipso (Nat0.Law.addition.order.monotonicity 1%n0 _ _ h).
  }
  lemma step : \forall (x : \Nat0.Fast) (y : \Nat0.Fast), x <= y -> x <= (\increment y).
  {
    intros x y h.
    lemma g : y < (\increment y).
    {
      mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
      ipso (Nat0.Law.incrementation.order.extensivity _).
    }
    ipso (Closure.Reflexive.Law.transitivity _ _ _ h (Closure.Reflexive.Law.inclusion _ _ g)).
  }
  extro l.
  match m with | Nil | Cons b (m' by IH) end by List.induction.
  - intros l sl sm inside.
    match l with | Nil | Cons a l' end.
    + ipso (Closure.Reflexive.Law.reflexivity _).
    + lemma held : Proposition.BelongsTo a (a :: l').
      {
        ipso ((Identity.reflexivity a) \disj _).
      }
      ex (inside a held) quodlibet.
  - intros l sl sm inside.
    match l with | Nil | Cons a l' end.
    + ipso (bottom _).
    + let proof sl0 := simpl sl.
      match sl0 with | al rl end.
      let proof sm0 := simpl sm.
      match sm0 with | bm rm end.
      lemma held : Proposition.BelongsTo a (a :: l').
      {
        ipso ((Identity.reflexivity a) \disj _).
      }
      let proof am := inside a held.
      leibniz (membership.case.recurrence a b m') in am.
      match am with | ab | am' end.
      * lemma within : \forall (x : A), Proposition.BelongsTo x l' -> Proposition.BelongsTo x m'.
        {
          intros x xl.
          lemma xl' : Proposition.BelongsTo x (a :: l').
          {
            disj _, xl.
          }
          let proof xm := inside x xl'.
          leibniz (membership.case.recurrence x b m') in xm.
          match xm with | xb | xm' end.
          - let proof ax
              : R a x
              := quantification.all.forward.specification al x xl.
            leibniz xb in ax.
            leibniz (symm ab) in ax.
            ex (irreflexive a ax) quodlibet.
          - ipso xm'.
        }
        leibniz
          -> (length.case.recurrence a l'),
          -> (length.case.recurrence b m')
          in |- *.
        ipso (lift _ _ (IH l' rl rm within)).
      * let proof ba
          : R b a
          := quantification.all.forward.specification bm a am'.
        lemma within : \forall (x : A), Proposition.BelongsTo x (a :: l') -> Proposition.BelongsTo x m'.
        {
          intros x xl.
          let proof xm := inside x xl.
          leibniz (membership.case.recurrence x b m') in xm.
          match xm with | xb | xm' end.
          - leibniz (membership.case.recurrence x a l') in xl.
            match xl with | xa | xl' end.
            + leibniz xa in xb.
              leibniz xb in ba.
              ex (irreflexive b ba) quodlibet.
            + let proof ax
                : R a x
                := quantification.all.forward.specification al x xl'.
              leibniz xb in ax.
              let proof aa := transitive a b a ax ba.
              ex (irreflexive a aa) quodlibet.
          - ipso xm'.
        }
        leibniz (length.case.recurrence b m') in |- *.
        ipso (step _ _ (IH (a :: l') sl rm within)).
Qed.

End length. (* List.Law.sortedness.length *)

End sortedness. (* List.Law.sortedness *)

Module sorted1. (* List.Law.sorted *)

Module insertion. (* List.Law.sorted.insertion *)

Module under. (* List.Law.sorted.insertion.under *)

(* The loop of [sorted.insert.under] puts its accumulator, reversed, in front of what [sorted.insert.under] gives. *)
#[local]
Lemma loop
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (a : A) (m : \List[A]) (r : \List[A]),
      (fix go (m : \List[A]) (r : \List[A]) : \List[A] :=
        match m with
        | []      => fold.left (\swap (::)) (a :: []) r
        | b :: m' =>
            match ordering a b with
            | true  => fold.left (\swap (::)) (a :: m) r
            | false => go m' (b :: r)
            end
        end)
        m r
      = fold.left (\swap (::)) (sorted.insert.under ordering a m) r.
Proof.
  intros A ordering a m.
  match m with | Nil | Cons b (m' by IH) end by List.induction.
  - intro r.
    quod idem est.
  - intro r.
    apply \delta-reduction sorted.insert.under to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    match (ordering a b) with | true | false end; try? [quod idem est].
    leibniz
      -> (IH (b :: r)),
      -> (IH (b :: []))
      in |- *.
    quod idem est.
Qed.

Module case. (* List.Law.sorted.insertion.under.case *)

(* List.Law.sorted.insertion.under.case.base *)
Theorem base
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (a : A),
      sorted.insert.under ordering a [] = a :: [].
Proof.
  intros A ordering a.
  quod idem est.
Qed.

(* List.Law.sorted.insertion.under.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (a : A) (b : A) (l : \List[A]),
      sorted.insert.under ordering a (b :: l)
      = match ordering a b with
        | true  => a :: b :: l
        | false => b :: sorted.insert.under ordering a l
        end.
Proof.
  intros A ordering a b l.
  apply \delta-reduction sorted.insert.under to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  match (ordering a b) with | true | false end; try? [quod idem est].
  ipso (sorted1.insertion.under.loop ordering a l (b :: [])).
Qed.

End case. (* List.Law.sorted.insertion.under.case *)

Module preservation. (* List.Law.sorted.insertion.under.preservation *)

(* List.Law.sorted.insertion.under.preservation.all *)
Lemma all
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (P : A -> \Prop) (a : A) (l : \List[A]),
      P a -> Proposition.All P l -> Proposition.All P (sorted.insert.under ordering a l).
Proof.
  intros A ordering P a l pa.
  match l with | | b l' by IH end by List.induction.
  - leibniz (sorted1.insertion.under.case.base ordering a) in |- *.
    apply \delta-reduction Proposition.All to |- *.
    apply \iota-reduction to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    intro v.
    conj pa, v.
  - leibniz (sorted1.insertion.under.case.recurrence ordering a b l') in |- *.
    simpl.
    intro c.
    match c with | pb all' end.
    match (ordering a b) with | | end.
    + simpl.
      ipso (pa \conj (pb \conj all')).
    + simpl.
      ipso (pb \conj (IH all')).
Qed.

End preservation. (* List.Law.sorted.insertion.under.preservation *)

(* List.Law.sorted.insertion.under.sortedness *)
Lemma sortedness
  : \forall {A : \Universe} {ordering : A -> A -> \Bool},
      (\forall (a : A) (b : A), ordering a b = true \Disjunction ordering b a = true) ->
      (\forall (a : A) (b : A) (c : A),
        ordering a b = true -> ordering b c = true -> ordering a c = true) ->
      \forall (a : A) (l : \List[A]),
        Proposition.Sorted (\fun (x : A) (y : A) . ordering x y = true) l -> Proposition.Sorted (\fun (x : A) (y : A) . ordering x y = true) (sorted.insert.under ordering a l).
Proof.
  intros A ordering total transitive a l.
  match l with | | b l' by IH end by List.induction.
  - leibniz (sorted1.insertion.under.case.base ordering a) in |- *.
    simpl.
    intro v.
    conj v, v.
  - leibniz (sorted1.insertion.under.case.recurrence ordering a b l') in |- *.
    simpl.
    intro s.
    match s with | below sorted' end.
    match (ordering a b) with | | end |- c.
    + simpl.
      let proof below_a := quantification.all.monotonicity
                    (\fun (x : A) (h : ordering b x = true) . transitive a b x c h) below.
      let proof facto := (c \conj below_a) \conj
        (below \conj sorted').
      ipso facto.
    + simpl.
      let proof t := total a b.
      match t with | ab | ba end.
      * leibniz c in ab.
        ex ab quodlibet.
      * let proof facto := (sorted1.insertion.under.preservation.all
              ordering (\fun (x : A) . ordering b x = true) a l' ba below) \conj
          (IH sorted').
        ipso facto.
Qed.

(* [sorted.insert] adds exactly its element to the members. *)

Module forward. (* List.Law.sorted.insertion.under.forward *)

(* List.Law.sorted.insertion.under.forward.membership *)
Lemma membership
  : \forall {A : \Universe} {ordering : A -> A -> \Bool} {a : A} {b : A} {l : \List[A]},
      Proposition.BelongsTo b (sorted.insert.under ordering a l) -> b = a \Disjunction Proposition.BelongsTo b l.
Proof.
  intros A ordering a b l.
  match l with | | c l' by IH end by List.induction.
  - leibniz (sorted1.insertion.under.case.base ordering a) in |- *.
    ut supra.
  - leibniz (sorted1.insertion.under.case.recurrence ordering a c l') in |- *.
    match (ordering a c) with | | end.
    + ut supra.
    + intro h.
      leibniz (membership.case.recurrence b c (sorted.insert.under ordering a l')) in h.
      match h with | e | h' end.
      * ipso (_ \disj (e \disj _)).
      * modus ponens IH, h' |- h''.
        match h'' with | e | h''' end.
        { ipso (e \disj _). }
        { ipso (_ \disj (_ \disj h''')). }
Qed.

End forward. (* List.Law.sorted.insertion.under.forward *)

Module backward. (* List.Law.sorted.insertion.under.backward *)

(* List.Law.sorted.insertion.under.backward.membership *)
Lemma membership
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (a : A) (b : A) (l : \List[A]),
      b = a \Disjunction Proposition.BelongsTo b l -> Proposition.BelongsTo b (sorted.insert.under ordering a l).
Proof.
  intros A ordering a b l.
  match l with | | c l' by IH end by List.induction.
  - leibniz (sorted1.insertion.under.case.base ordering a) in |- *.
    ut supra.
  - leibniz (sorted1.insertion.under.case.recurrence ordering a c l') in |- *.
    match (ordering a c) with | | end.
    + ut supra.
    + intro h.
      match h with | e | h' end.
      * ipso (_ \disj (IH (e \disj _))).
      * match h' with | e | h'' end.
        { ipso (e \disj _). }
        { ipso (_ \disj (IH (_ \disj h''))). }
Qed.

End backward. (* List.Law.sorted.insertion.under.backward *)

(* List.Law.sorted.insertion.under.membership *)
Theorem membership
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (a : A) (b : A) (l : \List[A]),
      Proposition.BelongsTo b (sorted.insert.under ordering a l) \Biconditional b = a \Disjunction Proposition.BelongsTo b l.
Proof.
  intros A ordering a b l.
  divide et impera.
  - ipso (@sorted1.insertion.under.forward.membership  A ordering a b l).
  - ipso (sorted1.insertion.under.backward.membership ordering a b l).
Qed.

(* List.Law.sorted.insertion.under.length *)
Lemma length
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (a : A) (l : \List[A]),
      \cardinality (sorted.insert.under ordering a l) = (\increment \cardinality l).
Proof.
  intros A ordering a l.
  match l with | | b l' by IH end by List.induction; try? [quod idem est].
  leibniz (sorted1.insertion.under.case.recurrence ordering a b l') in |- *.
  match (ordering a b) with | | end.
  - leibniz (length.case.recurrence a (b :: l')) in |- *.
    quod idem est.
  - leibniz
      -> (length.case.recurrence b (sorted.insert.under ordering a l')),
      -> IH,
      -> (length.case.recurrence b l')
      in |- *.
    quod idem est.
Qed.

(* List.Law.sorted.insertion.under.count *)
Lemma count
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (p : A -> \Bool) (a : A) (l : \List[A]),
      count p (sorted.insert.under ordering a l) = count p (a :: l).
Proof.
  intros A ordering p a l.
  match l with | | b l' by IH end by List.induction; try? [quod idem est].
  leibniz (sorted1.insertion.under.case.recurrence ordering a b l') in |- *.
  match (ordering a b) with | | end; try? [quod idem est].
  leibniz
    -> (counting.case.recurrence p b (sorted.insert.under ordering a l')),
    -> (counting.case.recurrence p a (b :: l')),
    -> (counting.case.recurrence p b l')
    in |- *.
  leibniz IH in |- *.
  leibniz (counting.case.recurrence p a l') in |- *.
  match (p a) with | | end; match (p b) with | | end; quod idem est.
Qed.

End under. (* List.Law.sorted.insertion.under *)

(* List.Law.sorted.insertion.membership *)
Theorem membership
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (b : A) (l : \List[A]),
      Proposition.BelongsTo b (sorted.insert a l) \Biconditional b = a \Disjunction Proposition.BelongsTo b l.
Proof.
  intros A E R O a b l.
  ipso (sorted1.insertion.under.membership (\precedes_or_equal_to) a b l).
Qed.

(* List.Law.sorted.insertion.length *)
Theorem length
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (l : \List[A]),
      \cardinality (sorted.insert a l) = (\increment \cardinality l).
Proof.
  intros A E R O a l.
  ipso (sorted1.insertion.under.length (\precedes_or_equal_to) a l).
Qed.

(* List.Law.sorted.insertion.count *)
Theorem count
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (p : A -> \Bool) (a : A) (l : \List[A]),
      count p (sorted.insert a l) = count p (a :: l).
Proof.
  intros A E R O p a l.
  ipso (sorted1.insertion.under.count (\precedes_or_equal_to) p a l).
Qed.

(* List.Law.sorted.insertion.sortedness *)
Theorem sortedness
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (l : \List[A]),
      Proposition.Sorted (Closure.Reflexive R) l -> Proposition.Sorted (Closure.Reflexive R) (sorted.insert a l).
Proof.
  intros A E R O a l s.
  let proof test := modus aequans (sortedness.order.reflection l), s.
  let proof done
    := sorted1.insertion.under.sortedness Ordered.Law.order.totality Ordered.Law.order.transitivity a l
        test.
  ipso (modus aequans (sortedness.order.reflection (sorted.insert a l)), done).
Qed.

End insertion. (* List.Law.sorted.insertion *)

Module merging. (* List.Law.sorted.merging *)

Module under. (* List.Law.sorted.merging.under *)

(* The loop of [sorted.merge.under] puts its accumulator, reversed, in front of what [sorted.merge.under] gives. *)
#[local]
Lemma loop
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (m1 : \List[A]) (m2 : \List[A])
      (r : \List[A]),
      (fix go (m1 : \List[A]) (m2 : \List[A]) (r : \List[A]) {struct m1} : \List[A] :=
        match m1 with
        | []       => fold.left (\swap (::)) m2 r
        | a :: m1' =>
            (fix walk (k : \List[A]) (r : \List[A]) : \List[A] :=
              match k with
              | []      => fold.left (\swap (::)) m1 r
              | b :: k' =>
                  match ordering a b with
                  | true  => go m1' k (a :: r)
                  | false => walk k' (b :: r)
                  end
              end)
              m2 r
        end)
        m1 m2 r
      = fold.left (\swap (::)) (sorted.merge.under ordering m1 m2) r.
Proof.
  intros A ordering m1.
  match m1 with | Nil | Cons a (m1' by IH) end by List.induction.
  - intros m2 r.
    quod idem est.
  - intro m2.
    apply \delta-reduction sorted.merge.under to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    match m2 with | Nil | Cons b (m2' by IH2) end by List.induction.
    + intro r.
      quod idem est.
    + intro r.
      match (ordering a b) with | true | false end.
      * leibniz
          -> (IH (b :: m2') (a :: r)),
          -> (IH (b :: m2') (a :: []))
          in |- *.
        quod idem est.
      * leibniz
          -> (IH2 (b :: r)),
          -> (IH2 (b :: []))
          in |- *.
        quod idem est.
Qed.

Module case. (* List.Law.sorted.merging.under.case *)

Module base. (* List.Law.sorted.merging.under.case.base *)

(* List.Law.sorted.merging.under.case.base.left *)
Theorem left
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (l2 : \List[A]),
      sorted.merge.under ordering [] l2 = l2.
Proof.
  intros A ordering l2.
  quod idem est.
Qed.

(* List.Law.sorted.merging.under.case.base.right *)
Theorem right
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (l1 : \List[A]),
      sorted.merge.under ordering l1 [] = l1.
Proof.
  intros A ordering l1.
  match l1 with | Nil | Cons a l1' end; quod idem est.
Qed.

End base. (* List.Law.sorted.merging.under.case.base *)

(* List.Law.sorted.merging.under.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (a : A) (b : A) (l1 : \List[A])
      (l2 : \List[A]),
      sorted.merge.under ordering (a :: l1) (b :: l2)
      = match ordering a b with
        | true  => a :: sorted.merge.under ordering l1 (b :: l2)
        | false => b :: sorted.merge.under ordering (a :: l1) l2
        end.
Proof.
  intros A ordering a b l1 l2.
  apply \delta-reduction sorted.merge.under to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  match (ordering a b) with | true | false end.
  - ipso (sorted1.merging.under.loop ordering l1 (b :: l2) (a :: [])).
  - ipso (sorted1.merging.under.loop ordering (a :: l1) l2 (b :: [])).
Qed.

End case. (* List.Law.sorted.merging.under.case *)

(* List.Law.sorted.merging.under.membership *)
Theorem membership
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (l1 : \List[A]) (l2 : \List[A]) (b : A),
      Proposition.BelongsTo b (sorted.merge.under ordering l1 l2)
      \Biconditional Proposition.BelongsTo b l1 \Disjunction Proposition.BelongsTo b l2.
Proof.
  intros A ordering l1.
  match l1 with | | a l1' by IH1 end by List.induction.
  - intros l2 b.
    divide et impera.
    + intro h.
      disj _, h.
    + intro h.
      match h with | f | h' end; try? [quod est absurdum].
      ipso h'.
  - intros l2.
    match l2 with | | c l2' by IH2 end by List.induction.
    + intros b.
      divide et impera.
      * intro h.
        disj h, _.
      * intro h.
        match h with | h' | f end; try? [quod est absurdum].
        ipso h'.
    + intros b.
      leibniz (sorted1.merging.under.case.recurrence ordering a c l1' l2') in |- *.
      match (ordering a c) with | | end.
      * let proof m := IH1 (c :: l2') b.
        divide et impera.
        --
          intro h.
          leibniz (membership.case.recurrence b a (sorted.merge.under ordering l1' (c :: l2'))) in h.
          match h with | e | h' end.
          ++ ipso ((e \disj _) \disj _).
          ++
            match (modus aequans m, h') with | k1 | k2 end.
            ** ipso ((_ \disj k1) \disj _).
            ** disj _, k2.
        --
          intro h.
          match h with | h1 | h2 end.
          ++
            leibniz (membership.case.recurrence b a l1') in h1.
            match h1 with | e | h1' end.
            ** disj e, _.
            ** ipso (_ \disj (modus aequans m, (h1' \disj _))).
          ++ ipso (_ \disj (modus aequans m, (_ \disj h2))).
      * let proof m := IH2 b.
        divide et impera.
        --
          intro h.
          leibniz (membership.case.recurrence b c (sorted.merge.under ordering (a :: l1') l2')) in h.
          match h with | e | h' end.
          ++ ipso (_ \disj (e \disj _)).
          ++
            match (modus aequans m, h') with | k1 | k2 end.
            ** disj k1, _.
            ** ipso (_ \disj (_ \disj k2)).
        --
          intro h.
          match h with | h1 | h2 end.
          ++ ipso (_ \disj (modus aequans m, (h1 \disj _))).
          ++
            leibniz (membership.case.recurrence b c l2') in h2.
            match h2 with | e | h2' end.
            ** disj e, _.
            ** ipso (_ \disj (modus aequans m, (_ \disj h2'))).
Qed.

(* List.Law.sorted.merging.under.length *)
Theorem length
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (l1 : \List[A]) (l2 : \List[A]),
      \cardinality (sorted.merge.under ordering l1 l2) = \cardinality l1 \add \cardinality l2.
Proof.
  intros A ordering l1.
  match l1 with | | a l1' by IH1 end by List.induction.
  - intros l2.
    quod idem est.
  - intros l2.
    match l2 with | | c l2' by IH2 end by List.induction.
    + leibniz (length.case.base (A := A)) in |- *.
      match (Nat0.Fast.Law.addition.identity (\cardinality (a :: l1'))) with | _ r end.
      leibniz r in |- *.
      quod idem est.
    + leibniz (sorted1.merging.under.case.recurrence ordering a c l1' l2') in |- *.
      match (ordering a c) with | | end.
      * leibniz
          -> (length.case.recurrence a (sorted.merge.under ordering l1' (c :: l2'))),
          -> (IH1 (c :: l2')),
          -> (length.case.recurrence a l1'),
          -> (length.case.recurrence c l2')
          in |- *.
        mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
        let x := (\cardinality l1') \into \Nat0 in |- *.
        let y := (\cardinality l2') \into \Nat0 in |- *.
        euclid (\increment (x \add (\increment y)))
          = (1%n0 \add (x \add (\increment y))) per
            Nat0.Law.incrementation.specification (x \add (\increment y))
          = (1%n0 \add x \add (\increment y))
              per Nat0.Law.addition.associativity 1%n0 x (\increment y)
          = ((\increment x)
            \add (\increment y))            per Nat0.Law.incrementation.specification x.
      * lemma shift
          : \increment ((\increment (\cardinality l1')) \add (\cardinality l2'))
            = (\increment (\cardinality l1')) \add (\increment (\cardinality l2')).
        {
          mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
          let x := (\cardinality l1') \into \Nat0 in |- *.
          let y := (\cardinality l2') \into \Nat0 in |- *.
          leibniz
            -> (Nat0.Law.incrementation.specification ((\increment x) \add y)),
            -> (Nat0.Law.incrementation.specification y)
            in |- *.
          let proof facto :=
            Nat0.Law.addition.left.commutativity 1%n0 (\increment x) y.
          ipso facto.
        }
        euclid \cardinality (c :: sorted.merge.under ordering (a :: l1') l2')
          = \increment (\cardinality (sorted.merge.under ordering (a :: l1') l2'))
              per length.case.recurrence c (sorted.merge.under ordering (a :: l1') l2')
          = \increment ((\cardinality (a :: l1')) \add (\cardinality l2')) per IH2
          = \increment ((\increment (\cardinality l1')) \add (\cardinality l2'))
              per length.case.recurrence a l1'
          = (\increment (\cardinality l1')) \add (\increment (\cardinality l2')) per shift
          = (\cardinality (a :: l1')) \add (\cardinality (c :: l2'))
              per length.case.recurrence a l1', length.case.recurrence c l2'.
Qed.

(* List.Law.sorted.merging.under.count *)
Theorem count
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (p : A -> \Bool) (l1 : \List[A])
        (l2 : \List[A]),
      count p (sorted.merge.under ordering l1 l2) = count p l1 \add count p l2.
Proof.
  intros A ordering p l1.
  lemma left_incrementation : \forall (x : \Nat0.Fast) (y : \Nat0.Fast),
    (\increment (x \add y)) = (\increment x) \add y.
  {
    intros x y.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    let u := x \into \Nat0 in |- *.
    let v := y \into \Nat0 in |- *.
    leibniz
      -> (Nat0.Law.incrementation.specification (u \add v)),
      -> (Nat0.Law.incrementation.specification u),
      -> (Nat0.Law.addition.associativity 1%n0 u v)
      in |- *.
    quod idem est.
  }
  lemma right_incrementation : \forall (x : \Nat0.Fast) (y : \Nat0.Fast),
    (\increment (x \add y)) = x \add (\increment y).
  {
    intros x y.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    let u := x \into \Nat0 in |- *.
    let v := y \into \Nat0 in |- *.
    leibniz
      -> (Nat0.Law.incrementation.specification (u \add v)),
      -> (Nat0.Law.incrementation.specification v)
      in |- *.
    ipso (Nat0.Law.addition.left.commutativity 1%n0 u v).
  }
  match l1 with | | a l1' by IH1 end by List.induction.
  - intros l2.
    quod idem est.
  - intros l2.
    match l2 with | | c l2' by IH2 end by List.induction.
    + match (Nat0.Fast.Law.addition.identity (count p (a :: l1'))) with | _ r end.
      ipso r.
    + leibniz (sorted1.merging.under.case.recurrence ordering a c l1' l2') in |- *.
      match (ordering a c) with | | end.
      * leibniz
          -> (counting.case.recurrence p a (sorted.merge.under ordering l1' (c :: l2'))),
          -> (counting.case.recurrence p a l1'),
          -> (counting.case.recurrence p c l2')
          in |- *.
        let proof h := IH1 (c :: l2').
        leibniz (counting.case.recurrence p c l2') in h.
        leibniz h in |- *.
        match (p a) with | | end; match (p c) with | | end;
          try [quod idem est | ipso (left_incrementation _ _)].
      * lemma step
          : count p (c :: sorted.merge.under ordering (a :: l1') l2')
            = count p (a :: l1') \add count p (c :: l2').
        { leibniz
            -> (counting.case.recurrence p c (sorted.merge.under ordering (a :: l1') l2')),
            -> IH2,
            -> (counting.case.recurrence p a l1'),
            -> (counting.case.recurrence p c l2')
            in |- *.
          match (p a) with | | end; match (p c) with | | end;
            try [quod idem est | ipso (right_incrementation _ _)]. }
        ipso step.
Qed.

(* List.Law.sorted.merging.under.sortedness *)
Theorem sortedness
  : \forall {A : \Universe} {ordering : A -> A -> \Bool},
      (\forall (a : A) (b : A), ordering a b = true \Disjunction ordering b a = true) ->
      (\forall (a : A) (b : A) (c : A),
        ordering a b = true -> ordering b c = true -> ordering a c = true) ->
      \forall (l1 : \List[A]) (l2 : \List[A]),
        Proposition.Sorted (\fun (x : A) (y : A) . ordering x y = true) l1 -> Proposition.Sorted (\fun (x : A) (y : A) . ordering x y = true) l2 -> Proposition.Sorted (\fun (x : A) (y : A) . ordering x y = true) (sorted.merge.under ordering l1 l2).
Proof.
  intros A ordering total transitive l1.
  match l1 with | | a l1' by IH1 end by List.induction.
  - ut supra.
  - intros l2.
    match l2 with | | c l2' by IH2 end by List.induction.
    + ut supra.
    + intros s1 s2.
      let proof s1' := simpl s1.
      match s1' with | a1 r1 end.
      let proof s2' := simpl s2.
      match s2' with | c2 r2 end.
      leibniz (sorted1.merging.under.case.recurrence ordering a c l1' l2') in |- *.
      match (ordering a c) with | | end |- e.
      * simpl.
        lemma each
          : \forall (x : A), Proposition.BelongsTo x (sorted.merge.under ordering l1' (c :: l2')) -> ordering a x = true.
        {
          intros x h.
          match (modus aequans (sorted1.merging.under.membership ordering l1' (c :: l2') x), h)
            with | k1 | k2 end.
          - ipso (quantification.all.forward.specification a1 x k1).
          - leibniz (membership.case.recurrence x c l2') in k2.
            match k2 with | k | k' end.
            + leibniz k in |- *.
              ipso e.
            + let proof facto
                := transitive a c x e (quantification.all.forward.specification c2 x k').
              ipso facto.
        }
        let proof facto := (quantification.all.backward.specification each) \conj
          (IH1 (c :: l2') r1 s2).
        ipso facto.
      * simpl.
        lemma ca : ordering c a = true.
        {
          match (total a c) with | ac | ca' end.
          - leibniz e in ac.
            ex ac quodlibet.
          - ipso ca'.
        }
        lemma each
          : \forall (x : A), Proposition.BelongsTo x (sorted.merge.under ordering (a :: l1') l2') -> ordering c x = true.
        {
          intros x h.
          match (modus aequans (sorted1.merging.under.membership ordering (a :: l1') l2' x), h)
            with | k1 | k2 end.
          - leibniz (membership.case.recurrence x a l1') in k1.
            match k1 with | k | k' end.
            + leibniz k in |- *.
              ipso ca.
            + let proof facto
                := transitive c a x ca (quantification.all.forward.specification a1 x k').
              ipso facto.
          - ipso (quantification.all.forward.specification c2 x k2).
        }
        let proof facto := (quantification.all.backward.specification each) \conj
          (IH2 s1 r2).
        ipso facto.
Qed.

End under. (* List.Law.sorted.merging.under *)

(* List.Law.sorted.merging.membership *)
Theorem membership
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (l1 : \List[A]) (l2 : \List[A]) (b : A),
      Proposition.BelongsTo b (sorted.merge l1 l2) \Biconditional Proposition.BelongsTo b l1 \Disjunction Proposition.BelongsTo b l2.
Proof.
  intros A E R O l1 l2 b.
  ipso (sorted1.merging.under.membership (\precedes_or_equal_to) l1 l2 b).
Qed.

(* List.Law.sorted.merging.length *)
Theorem length
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (l1 : \List[A]) (l2 : \List[A]),
      \cardinality (sorted.merge l1 l2) = \cardinality l1 \add \cardinality l2.
Proof.
  intros A E R O l1 l2.
  ipso (sorted1.merging.under.length (\precedes_or_equal_to) l1 l2).
Qed.

(* List.Law.sorted.merging.count *)
Theorem count
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (p : A -> \Bool) (l1 : \List[A]) (l2 : \List[A]),
      count p (sorted.merge l1 l2) = count p l1 \add count p l2.
Proof.
  intros A E R O p l1 l2.
  ipso (sorted1.merging.under.count (\precedes_or_equal_to) p l1 l2).
Qed.

(* List.Law.sorted.merging.sortedness *)
Theorem sortedness
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (l1 : \List[A]) (l2 : \List[A]),
      Proposition.Sorted (Closure.Reflexive R) l1 -> Proposition.Sorted (Closure.Reflexive R) l2
      -> Proposition.Sorted (Closure.Reflexive R) (sorted.merge l1 l2).
Proof.
  intros A E R O l1 l2 s1 s2.
  let proof t1 := modus aequans (sortedness.order.reflection l1), s1.
  let proof t2 := modus aequans (sortedness.order.reflection l2), s2.
  let proof done
    := sorted1.merging.under.sortedness Ordered.Law.order.totality Ordered.Law.order.transitivity l1 l2
        t1 t2.
  ipso (modus aequans (sortedness.order.reflection (sorted.merge l1 l2)), done).
Qed.

End merging. (* List.Law.sorted.merging *)

End sorted1. (* List.Law.sorted *)

Module sorting. (* List.Law.sorting *)

Module insertion. (* List.Law.sorting.insertion *)

Module under. (* List.Law.sorting.insertion.under *)

Module case. (* List.Law.sorting.insertion.under.case *)

(* List.Law.sorting.insertion.under.case.base *)
Theorem base
  : \forall {A : \Universe} (ordering : A -> A -> \Bool), sort.insertion.under ordering [] = [].
Proof.
  intros A ordering.
  quod idem est.
Qed.

(* List.Law.sorting.insertion.under.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (a : A) (l : \List[A]),
      sort.insertion.under ordering (a :: l) = sorted.insert.under ordering a (sort.insertion.under ordering l).
Proof.
  intros A ordering a l.
  ipso (folding1.right.case.recurrence _ _ a l).
Qed.

End case. (* List.Law.sorting.insertion.under.case *)

(* List.Law.sorting.insertion.under.sortedness *)
Theorem sortedness
  : \forall {A : \Universe} {ordering : A -> A -> \Bool},
      (\forall (a : A) (b : A), ordering a b = true \Disjunction ordering b a = true) ->
      (\forall (a : A) (b : A) (c : A),
        ordering a b = true -> ordering b c = true -> ordering a c = true) ->
      \forall (l : \List[A]), Proposition.Sorted (\fun (x : A) (y : A) . ordering x y = true) (sort.insertion.under ordering l).
Proof.
  intros A ordering total transitive l.
  match l with | | a l' by IH end by List.induction.
  - ipso \verum.
  - leibniz (sorting.insertion.under.case.recurrence ordering a l') in |- *.
    let proof facto := sorted1.insertion.under.sortedness
      total transitive a (sort.insertion.under ordering l') IH.
    ipso facto.
Qed.

Module forward. (* List.Law.sorting.insertion.under.forward *)

Module preservation. (* List.Law.sorting.insertion.under.forward.preservation *)

(* List.Law.sorting.insertion.under.forward.preservation.membership *)
Lemma membership
  : \forall {A : \Universe} {ordering : A -> A -> \Bool} {a : A} {l : \List[A]},
      Proposition.BelongsTo a (sort.insertion.under ordering l) -> Proposition.BelongsTo a l.
Proof.
  intros A ordering a l.
  match l with | | b l' by IH end by List.induction.
  - ut supra.
  - leibniz (sorting.insertion.under.case.recurrence ordering b l') in |- *.
    intro h.
    let proof h' := sorted1.insertion.under.forward.membership h.
    match h' with | e | h'' end.
    + ipso (e \disj _).
    + ipso (_ \disj (IH h'')).
Qed.

End preservation. (* List.Law.sorting.insertion.under.forward.preservation *)

End forward. (* List.Law.sorting.insertion.under.forward *)

Module backward. (* List.Law.sorting.insertion.under.backward *)

Module preservation. (* List.Law.sorting.insertion.under.backward.preservation *)

(* List.Law.sorting.insertion.under.backward.preservation.membership *)
Lemma membership
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (a : A) (l : \List[A]),
      Proposition.BelongsTo a l -> Proposition.BelongsTo a (sort.insertion.under ordering l).
Proof.
  intros A ordering a l.
  match l with | | b l' by IH end by List.induction.
  - ut supra.
  - leibniz (sorting.insertion.under.case.recurrence ordering b l') in |- *.
    intro h.
    lemma facto : a = b \Disjunction Proposition.BelongsTo a (sort.insertion.under ordering l').
    {
      leibniz (membership.case.recurrence a b l') in h.
      match h with | e | h' end.
      + ipso (e \disj _).
      + ipso (_ \disj (IH h')).
    }
    let proof facto :=
      sorted1.insertion.under.backward.membership ordering b a (sort.insertion.under ordering l') facto.
    ipso facto.
Qed.

End preservation. (* List.Law.sorting.insertion.under.backward.preservation *)

End backward. (* List.Law.sorting.insertion.under.backward *)

Module preservation. (* List.Law.sorting.insertion.under.preservation *)

(* List.Law.sorting.insertion.under.preservation.membership *)
Theorem membership
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (a : A) (l : \List[A]),
      Proposition.BelongsTo a (sort.insertion.under ordering l) \Biconditional Proposition.BelongsTo a l.
Proof.
  intros A ordering a l.
  divide et impera.
  - ipso (@sorting.insertion.under.forward.preservation.membership  A ordering a l).
  - ipso (sorting.insertion.under.backward.preservation.membership ordering a l).
Qed.

(* List.Law.sorting.insertion.under.preservation.length *)
Theorem length
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (l : \List[A]),
      \cardinality (sort.insertion.under ordering l) = \cardinality l.
Proof.
  intros A ordering l.
  match l with | | a l' by IH end by List.induction; try? [quod idem est].
  euclid \cardinality (sort.insertion.under ordering (a :: l'))
    = \cardinality (sorted.insert.under ordering a (sort.insertion.under ordering l'))
        per sorting.insertion.under.case.recurrence ordering a l'
    = \increment (\cardinality (sort.insertion.under ordering l'))
        per sorted1.insertion.under.length ordering a (sort.insertion.under ordering l')
    = \increment (\cardinality l') per IH
    = \cardinality (a :: l')      per length.case.recurrence a l'.
Qed.

(* List.Law.sorting.insertion.under.preservation.count *)
Theorem count
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (p : A -> \Bool) (l : \List[A]),
      count p (sort.insertion.under ordering l) = count p l.
Proof.
  intros A ordering p l.
  match l with | | a l' by IH end by List.induction; try? [quod idem est].
  leibniz (sorting.insertion.under.case.recurrence ordering a l') in |- *.
  leibniz (sorted1.insertion.under.count ordering p a (sort.insertion.under ordering l')) in |- *.
  leibniz
    -> (counting.case.recurrence p a (sort.insertion.under ordering l')),
    -> (counting.case.recurrence p a l')
    in |- *.
  leibniz IH in |- *.
  quod idem est.
Qed.

End preservation. (* List.Law.sorting.insertion.under.preservation *)

End under. (* List.Law.sorting.insertion.under *)

(* List.Law.sorting.insertion.sortedness *)
Theorem sortedness
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (l : \List[A]),
      Proposition.Sorted (Closure.Reflexive R) (sort.insertion l).
Proof.
  intros A E R O l.
  let proof done
    := sorting.insertion.under.sortedness Ordered.Law.order.totality
        Ordered.Law.order.transitivity l.
  ipso (modus aequans (sortedness.order.reflection (sort.insertion l)), done).
Qed.

Module preservation. (* List.Law.sorting.insertion.preservation *)

(* List.Law.sorting.insertion.preservation.membership *)
Theorem membership
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (l : \List[A]),
      Proposition.BelongsTo a (sort.insertion l) \Biconditional Proposition.BelongsTo a l.
Proof.
  intros A E R O a l.
  ipso (sorting.insertion.under.preservation.membership (\precedes_or_equal_to) a l).
Qed.

(* List.Law.sorting.insertion.preservation.length *)
Theorem length
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (l : \List[A]),
      \cardinality (sort.insertion l) = \cardinality l.
Proof.
  intros A E R O l.
  ipso (sorting.insertion.under.preservation.length (\precedes_or_equal_to) l).
Qed.

(* List.Law.sorting.insertion.preservation.count *)
Theorem count
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (p : A -> \Bool) (l : \List[A]),
      count p (sort.insertion l) = count p l.
Proof.
  intros A E R O p l.
  ipso (sorting.insertion.under.preservation.count (\precedes_or_equal_to) p l).
Qed.

End preservation. (* List.Law.sorting.insertion.preservation *)

End insertion. (* List.Law.sorting.insertion *)

Module merge. (* List.Law.sorting.merge *)

Module step. (* List.Law.sorting.merge.step *)

Module under. (* List.Law.sorting.merge.step.under *)

(* The loop of [sort.merge.step.under] puts its accumulator, reversed, in front of what
 * [sort.merge.step.under] gives.
 *)
#[local]
Lemma loop
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (t : \List[\List[A]]) (c : \List[A])
      (r : \List[\List[A]]),
      (fix go (c : \List[A]) (t : \List[\List[A]]) (r : \List[\List[A]]) : \List[\List[A]] :=
        match t with
        | []      => fold.left (\swap (::)) (c :: []) r
        | m :: t' =>
            match m with
            | []     => fold.left (\swap (::)) (c :: t') r
            | _ :: _ => go (List.sorted.merge.under ordering c m) t' ([] :: r)
            end
        end)
        c t r
      = fold.left (\swap (::))
          (sort.merge.step.under ordering c t) r.
Proof.
  intros A ordering t.
  match t with | Nil | Cons m (t' by IH) end by List.induction.
  - intros c r.
    quod idem est.
  - intros c r.
    match m with | Nil | Cons x m' end; try? [quod idem est].
    apply \delta-reduction sort.merge.step.under to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    leibniz
      -> (IH (List.sorted.merge.under ordering c (x :: m')) ([] :: r)),
      -> (IH (List.sorted.merge.under ordering c (x :: m')) ([] :: []))
      in |- *.
    quod idem est.
Qed.

Module case. (* List.Law.sorting.merge.step.under.case *)

(* List.Law.sorting.merge.step.under.case.base *)
Theorem base
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (l : \List[A]),
      sort.merge.step.under ordering l [] = l :: [].
Proof.
  intros A ordering l.
  quod idem est.
Qed.

(* List.Law.sorting.merge.step.under.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (l : \List[A]) (m : \List[A])
      (s : \List[\List[A]]),
      sort.merge.step.under ordering l (m :: s)
      = match m with
        | []     => l :: s
        | _ :: _ => [] :: sort.merge.step.under ordering (List.sorted.merge.under ordering l m) s
        end.
Proof.
  intros A ordering l m s.
  match m with | Nil | Cons x m' end; try? [quod idem est].
  ipso (sorting.merge.step.under.loop ordering s (List.sorted.merge.under ordering l (x :: m')) ([] :: [])).
Qed.

End case. (* List.Law.sorting.merge.step.under.case *)

Module folding. (* List.Law.sorting.merge.step.under.folding *)

(* A slot that holds a list merges it into the list added, which moves on to
 * the next slot.
 *)
(* List.Law.sorting.merge.step.under.folding.absorption *)
Lemma absorption
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (l : \List[A]) (d : A) (m' : \List[A])
      (s : \List[\List[A]]),
      fold.right (List.sorted.merge.under ordering) [] (sort.merge.step.under ordering l ((d :: m') :: s))
      = fold.right (List.sorted.merge.under ordering) []
        (sort.merge.step.under ordering (List.sorted.merge.under ordering l (d :: m')) s).
Proof.
  intros A ordering l d m' s.
  leibniz (sorting.merge.step.under.case.recurrence ordering l (d :: m') s) in |- *.
  let proof facto
    := folding1.right.case.recurrence (List.sorted.merge.under ordering) [] []
        (sort.merge.step.under ordering (List.sorted.merge.under ordering l (d :: m')) s).
  ipso facto.
Qed.

(* Merging the slots from the right takes the first slot last. *)
(* List.Law.sorting.merge.step.under.folding.recurrence *)
Lemma recurrence
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (m : \List[A]) (s : \List[\List[A]]),
      fold.right (List.sorted.merge.under ordering) [] (m :: s)
      = List.sorted.merge.under ordering m (fold.right (List.sorted.merge.under ordering) [] s).
Proof.
  intros A ordering m s.
  ipso (folding1.right.case.recurrence (List.sorted.merge.under ordering) [] m s).
Qed.

End folding. (* List.Law.sorting.merge.step.under.folding *)

(* List.Law.sorting.merge.step.under.membership *)
Lemma membership
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (s : \List[\List[A]]) (l : \List[A])
        (b : A),
      Proposition.BelongsTo b (fold.right (List.sorted.merge.under ordering) [] (sort.merge.step.under ordering l s))
      \Biconditional Proposition.BelongsTo b l \Disjunction Proposition.BelongsTo b (fold.right (List.sorted.merge.under ordering) [] s).
Proof.
  intros A ordering s.
  match s with | | m s' by IH end by List.induction.
  - intros l b.
    ipso (sorted1.merging.under.membership ordering l [] b).
  - intros l b.
    match m with | | d m' end.
    + leibniz (sorting.merge.step.under.case.recurrence ordering l [] s') in |- *.
      apply \iota-reduction to |- *.
      leibniz
        -> (sorting.merge.step.under.folding.recurrence ordering l s'),
        -> (sorting.merge.step.under.folding.recurrence ordering [] s')
        in |- *.
      let proof facto := sorted1.merging.under.membership
        ordering l (fold.right (List.sorted.merge.under ordering) [] s') b.
      ipso facto.
    + let proof p := IH (List.sorted.merge.under ordering l (d :: m')) b.
      let proof q := sorted1.merging.under.membership ordering l (d :: m') b.
      let proof r := sorted1.merging.under.membership
                      ordering (d :: m') (fold.right (List.sorted.merge.under ordering) [] s') b.
      leibniz
        -> (sorting.merge.step.under.folding.absorption ordering l d m' s'),
        -> (sorting.merge.step.under.folding.recurrence ordering (d :: m') s')
        in |- *.
      divide et impera.
      * intro h.
        match (modus aequans p, h) with | k1 | k2 end.
        --
          match (modus aequans q, k1) with | j1 | j2 end.
          ++ disj j1, _.
          ++ ipso (_ \disj (modus aequans r, (j2 \disj _))).
        -- ipso (_ \disj (modus aequans r, (_ \disj k2))).
      * intro h.
        match h with | h1 | h2 end.
        --
          let proof facto := modus aequans p, ((modus aequans q, (h1 \disj _)) \disj _).
          ipso facto.
        --
          match (modus aequans r, h2) with | j1 | j2 end.
          ++
            let proof facto := modus aequans p, ((modus aequans q, (_ \disj j1)) \disj _).
            ipso facto.
          ++ ipso (modus aequans p, (_ \disj j2)).
Qed.

(* List.Law.sorting.merge.step.under.length *)
Lemma length
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (s : \List[\List[A]]) (l : \List[A]),
      \cardinality (fold.right (List.sorted.merge.under ordering) [] (sort.merge.step.under ordering l s))
      = \cardinality l \add \cardinality (fold.right (List.sorted.merge.under ordering) [] s).
Proof.
  intros A ordering s.
  match s with | | m s' by IH end by List.induction.
  - intros l.
    leibniz (sorting.merge.step.under.case.base ordering l) in |- *.
    leibniz
      -> (sorting.merge.step.under.folding.recurrence ordering l []),
      -> (folding1.right.case.base (List.sorted.merge.under ordering) [])
      in |- *.
    leibniz (sorted1.merging.under.length ordering l []) in |- *.
    quod idem est.
  - intros l.
    match m with | | d m' end.
    + leibniz (sorting.merge.step.under.case.recurrence ordering l [] s') in |- *.
      apply \iota-reduction to |- *.
      leibniz
        -> (sorting.merge.step.under.folding.recurrence ordering l s'),
        -> (sorting.merge.step.under.folding.recurrence ordering [] s')
        in |- *.
      leibniz (sorted1.merging.under.length
                ordering l (fold.right (List.sorted.merge.under ordering) [] s'))
        in |- *.
      quod idem est.
    + leibniz
        -> (sorting.merge.step.under.folding.absorption ordering l d m' s'),
        -> (IH (List.sorted.merge.under ordering l (d :: m'))),
        -> (sorting.merge.step.under.folding.recurrence ordering (d :: m') s')
        in |- *.
      leibniz
        -> (sorted1.merging.under.length ordering l (d :: m')),
        -> (sorted1.merging.under.length
          ordering (d :: m') (fold.right (List.sorted.merge.under ordering) [] s'))
        in |- *.
      let proof facto := Nat0.Fast.Law.addition.associativity
        (length l) (length (d :: m'))
        (length (fold.right (List.sorted.merge.under ordering) [] s')).
      ipso facto.
Qed.

(* List.Law.sorting.merge.step.under.count *)
Lemma count
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (p : A -> \Bool) (s : \List[\List[A]])
        (l : \List[A]),
      count p (fold.right (List.sorted.merge.under ordering) [] (sort.merge.step.under ordering l s))
      = count p l \add count p (fold.right (List.sorted.merge.under ordering) [] s).
Proof.
  intros A ordering p s.
  match s with | | m s' by IH end by List.induction.
  - intros l.
    leibniz (sorting.merge.step.under.case.base ordering l) in |- *.
    leibniz
      -> (sorting.merge.step.under.folding.recurrence ordering l []),
      -> (folding1.right.case.base (List.sorted.merge.under ordering) [])
      in |- *.
    leibniz (sorted1.merging.under.count ordering p l []) in |- *.
    quod idem est.
  - intros l.
    match m with | | d m' end.
    + leibniz (sorting.merge.step.under.case.recurrence ordering l [] s') in |- *.
      apply \iota-reduction to |- *.
      leibniz
        -> (sorting.merge.step.under.folding.recurrence ordering l s'),
        -> (sorting.merge.step.under.folding.recurrence ordering [] s')
        in |- *.
      leibniz (sorted1.merging.under.count ordering p l (fold.right (List.sorted.merge.under ordering) [] s'))
        in |- *.
      quod idem est.
    + leibniz
        -> (sorting.merge.step.under.folding.absorption ordering l d m' s'),
        -> (IH (List.sorted.merge.under ordering l (d :: m'))),
        -> (sorting.merge.step.under.folding.recurrence ordering (d :: m') s')
        in |- *.
      leibniz
        -> (sorted1.merging.under.count ordering p l (d :: m')),
        -> (sorted1.merging.under.count ordering p (d :: m')
          (fold.right (List.sorted.merge.under ordering) [] s'))
        in |- *.
      let proof facto := Nat0.Fast.Law.addition.associativity
        (count p l) (count p (d :: m'))
        (count p (fold.right (List.sorted.merge.under ordering) [] s')).
      ipso facto.
Qed.

(* List.Law.sorting.merge.step.under.sortedness *)
Lemma sortedness
  : \forall {A : \Universe} {ordering : A -> A -> \Bool},
      (\forall (a : A) (b : A), ordering a b = true \Disjunction ordering b a = true) ->
      (\forall (a : A) (b : A) (c : A),
        ordering a b = true -> ordering b c = true -> ordering a c = true) ->
      \forall (s : \List[\List[A]]) (l : \List[A]),
        Proposition.Sorted (\fun (x : A) (y : A) . ordering x y = true) l
          -> Proposition.All (Proposition.Sorted (\fun (x : A) (y : A) . ordering x y = true)) s
          -> Proposition.All (Proposition.Sorted (\fun (x : A) (y : A) . ordering x y = true)) (sort.merge.step.under ordering l s).
Proof.
  intros A ordering total transitive s.
  match s with | | m s' by IH end by List.induction.
  - intros l sl all.
    simpl.
    ipso (sl \conj \verum).
  - intros l sl all.
    let proof all' := simpl all.
    match all' with | sm rest end.
    match m with | | d m' end.
    + leibniz (sorting.merge.step.under.case.recurrence ordering l [] s') in |- *.
      apply \iota-reduction to |- *.
      simpl.
      conj sl, rest.
    + leibniz (sorting.merge.step.under.case.recurrence ordering l (d :: m') s') in |- *.
      apply \iota-reduction to |- *.
      simpl.
      let proof facto := \verum \conj
        (IH (List.sorted.merge.under ordering l (d :: m'))
          (sorted1.merging.under.sortedness total transitive l (d :: m') sl sm)
          rest).
      ipso facto.
Qed.

End under. (* List.Law.sorting.merge.step.under *)

End step. (* List.Law.sorting.merge.step *)

Module under. (* List.Law.sorting.merge.under *)

(* List.Law.sorting.merge.under.sortedness *)
Theorem sortedness
  : \forall {A : \Universe} {ordering : A -> A -> \Bool},
      (\forall (a : A) (b : A), ordering a b = true \Disjunction ordering b a = true) ->
      (\forall (a : A) (b : A) (c : A),
        ordering a b = true -> ordering b c = true -> ordering a c = true) ->
      \forall (l : \List[A]), Proposition.Sorted (\fun (x : A) (y : A) . ordering x y = true) (sort.merge.under ordering l).
Proof.
  intros A ordering total transitive l.
  apply \delta-reduction sort.merge.under to |- *.
  apply \beta-reduction to |- *.
  lemma runs
    : Proposition.All (Proposition.Sorted (\fun (x : A) (y : A) . ordering x y = true))
        (fold.right
          (\fun (a : A) (s : \List[\List[A]]) . sort.merge.step.under ordering (a :: []) s) [] l).
  {
    match l with | | a l' by IH end by List.induction.
    - ipso \verum.
    - leibniz
        (folding1.right.case.recurrence
          (\fun (b : A) (s : \List[\List[A]]) . sort.merge.step.under ordering (b :: []) s) [] a l')
        in |- *.
      lemma single : Proposition.Sorted (\fun (x : A) (y : A) . ordering x y = true) (a :: []).
      {
        simpl.
        ipso (\verum \conj \verum).
      }
      let proof facto :=
        sorting.merge.step.under.sortedness total transitive _ (a :: []) single IH.
      ipso facto.
  }
  lemma collapse
    : \forall (s : \List[\List[A]]),
        Proposition.All (Proposition.Sorted (\fun (x : A) (y : A) . ordering x y = true)) s -> Proposition.Sorted (\fun (x : A) (y : A) . ordering x y = true) (fold.right (List.sorted.merge.under ordering) [] s).
  {
    intros s.
    match s with | | m s' by IH end by List.induction.
    - intro all.
      ipso \verum.
    - intro all.
      let proof all' := simpl all.
      match all' with | sm rest end.
      leibniz (folding1.right.case.recurrence (List.sorted.merge.under ordering) [] m s') in |- *.
      ipso (sorted1.merging.under.sortedness total transitive m _ sm (IH rest)).
  }
  ipso (collapse _ runs).
Qed.

Module forward. (* List.Law.sorting.merge.under.forward *)

Module preservation. (* List.Law.sorting.merge.under.forward.preservation *)

(* List.Law.sorting.merge.under.forward.preservation.membership *)
Lemma membership
  : \forall {A : \Universe} {ordering : A -> A -> \Bool} {a : A} {l : \List[A]},
      Proposition.BelongsTo a (sort.merge.under ordering l) -> Proposition.BelongsTo a l.
Proof.
  intros A ordering a l.
  apply \delta-reduction sort.merge.under to |- *.
  apply \beta-reduction to |- *.
  match l with | | b l' by IH end by List.induction.
  - ut supra.
  - intro h.
    leibniz
      (folding1.right.case.recurrence
        (\fun (x : A) (s : \List[\List[A]]) . sort.merge.step.under ordering (x :: []) s) [] b l')
      in h.
    match (modus aequans
            (sorting.merge.step.under.membership ordering
              (fold.right
                (\fun (x : A) (s : \List[\List[A]]) . sort.merge.step.under ordering (x :: []) s)
                  [] l')
              (b :: []) a),
            h) with | k1 | k2 end.
    + match k1 with | e | f end; try? [quod est absurdum].
      disj e, _.
    + ipso (_ \disj (IH k2)).
Qed.

End preservation. (* List.Law.sorting.merge.under.forward.preservation *)

End forward. (* List.Law.sorting.merge.under.forward *)

Module backward. (* List.Law.sorting.merge.under.backward *)

Module preservation. (* List.Law.sorting.merge.under.backward.preservation *)

(* List.Law.sorting.merge.under.backward.preservation.membership *)
Lemma membership
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (a : A) (l : \List[A]),
      Proposition.BelongsTo a l -> Proposition.BelongsTo a (sort.merge.under ordering l).
Proof.
  intros A ordering a l.
  apply \delta-reduction sort.merge.under to |- *.
  apply \beta-reduction to |- *.
  match l with | | b l' by IH end by List.induction.
  - ut supra.
  - intro h.
    lemma facto
      : Proposition.BelongsTo a (b :: [])
        \Disjunction Proposition.BelongsTo a (fold.right (List.sorted.merge.under ordering) []
                      (fold.right
                        (\fun (x : A) (s : \List[\List[A]]) .
                          sort.merge.step.under ordering (x :: []) s)
                          [] l')).
    {
      leibniz (membership.case.recurrence a b l') in h.
      match h with | e | h' end.
      + lemma single : Proposition.BelongsTo a (b :: []).
        {
          disj e, _.
        }
        disj single, _.
      + ipso (_ \disj (IH h')).
    }
    let proof facto := modus aequans
      (sorting.merge.step.under.membership ordering
        (fold.right
          (\fun (x : A) (s : \List[\List[A]]) . sort.merge.step.under ordering (x :: []) s) [] l')
        (b :: []) a),
      facto.
    leibniz
      (folding1.right.case.recurrence
        (\fun (x : A) (s : \List[\List[A]]) . sort.merge.step.under ordering (x :: []) s) [] b l')
      in |- *.
    ipso facto.
Qed.

End preservation. (* List.Law.sorting.merge.under.backward.preservation *)

End backward. (* List.Law.sorting.merge.under.backward *)

Module case. (* List.Law.sorting.merge.under.case *)

(* The first element of the list goes in last, as a list of its own. *)
(* List.Law.sorting.merge.under.case.recurrence *)
Lemma recurrence
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (a : A) (l : \List[A]),
      fold.right (List.sorted.merge.under ordering) []
        (fold.right (\fun (x : A) (s : \List[\List[A]]) . sort.merge.step.under ordering (x :: []) s)
          [] (a :: l))
      = fold.right (List.sorted.merge.under ordering) []
          (sort.merge.step.under ordering (a :: [])
            (fold.right
              (\fun (x : A) (s : \List[\List[A]]) . sort.merge.step.under ordering (x :: []) s) []
              l)).
Proof.
  intros A ordering a l.
  leibniz
    (folding1.right.case.recurrence
      (\fun (x : A) (s : \List[\List[A]]) . sort.merge.step.under ordering (x :: []) s) [] a l)
    in |- *.
  quod idem est.
Qed.

End case. (* List.Law.sorting.merge.under.case *)

Module preservation. (* List.Law.sorting.merge.under.preservation *)

(* List.Law.sorting.merge.under.preservation.membership *)
Theorem membership
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (a : A) (l : \List[A]),
      Proposition.BelongsTo a (sort.merge.under ordering l) \Biconditional Proposition.BelongsTo a l.
Proof.
  intros A ordering a l.
  divide et impera.
  - ipso (@sorting.merge.under.forward.preservation.membership  A ordering a l).
  - ipso (sorting.merge.under.backward.preservation.membership ordering a l).
Qed.

(* List.Law.sorting.merge.under.preservation.length *)
Theorem length
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (l : \List[A]),
      \cardinality (sort.merge.under ordering l) = \cardinality l.
Proof.
  intros A ordering l.
  apply \delta-reduction sort.merge.under to |- *.
  apply \beta-reduction to |- *.
  match l with | | a l' by IH end by List.induction; try? [quod idem est].
  leibniz (sorting.merge.under.case.recurrence ordering a l') in |- *.
  leibniz (sorting.merge.step.under.length ordering
            (fold.right
              (\fun (x : A) (s : \List[\List[A]]) . sort.merge.step.under ordering (x :: []) s) []
                l')
            (a :: []))
    in |- *.
  leibniz IH in |- *.
  lemma one : \cardinality (a :: []) = 1.
  { quod idem est. }
  leibniz
    -> one,
    -> (length.case.recurrence a l')
    in |- *.
  mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
  let proof facto
    := symm (Nat0.Law.incrementation.specification ((\cardinality l') \into \Nat0)).
  ipso facto.
Qed.

(* List.Law.sorting.merge.under.preservation.count *)
Theorem count
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (p : A -> \Bool) (l : \List[A]),
      count p (sort.merge.under ordering l) = count p l.
Proof.
  intros A ordering p l.
  unfold sort.merge.under in |- *.
  match l with | | a l' by IH end by List.induction; try? [quod idem est].
  leibniz (sorting.merge.under.case.recurrence ordering a l') in |- *.
  leibniz (sorting.merge.step.under.count ordering p
            (fold.right
              (\fun (x : A) (s : \List[\List[A]]) . sort.merge.step.under ordering (x :: []) s) []
                l')
            (a :: []))
    in |- *.
  leibniz IH in |- *.
  ipso (counting.additivity.over.concatenation p (a :: []) l').
Qed.

End preservation. (* List.Law.sorting.merge.under.preservation *)

End under. (* List.Law.sorting.merge.under *)

(* List.Law.sorting.merge.sortedness *)
Theorem sortedness
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (l : \List[A]),
      Proposition.Sorted (Closure.Reflexive R) (sort.merge l).
Proof.
  intros A E R O l.
  let proof done
    := sorting.merge.under.sortedness Ordered.Law.order.totality Ordered.Law.order.transitivity l.
  ipso (modus aequans (sortedness.order.reflection (sort.merge l)), done).
Qed.

Module preservation. (* List.Law.sorting.merge.preservation *)

(* List.Law.sorting.merge.preservation.membership *)
Theorem membership
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (l : \List[A]),
      Proposition.BelongsTo a (sort.merge l) \Biconditional Proposition.BelongsTo a l.
Proof.
  intros A E R O a l.
  ipso (sorting.merge.under.preservation.membership (\precedes_or_equal_to) a l).
Qed.

(* List.Law.sorting.merge.preservation.length *)
Theorem length
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (l : \List[A]),
      \cardinality (sort.merge l) = \cardinality l.
Proof.
  intros A E R O l.
  ipso (sorting.merge.under.preservation.length (\precedes_or_equal_to) l).
Qed.

(* List.Law.sorting.merge.preservation.count *)
Theorem count
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (p : A -> \Bool) (l : \List[A]),
      count p (sort.merge l) = count p l.
Proof.
  intros A E R O p l.
  ipso (sorting.merge.under.preservation.count (\precedes_or_equal_to) p l).
Qed.

End preservation. (* List.Law.sorting.merge.preservation *)

End merge. (* List.Law.sorting.merge *)

End sorting. (* List.Law.sorting *)

Module sorted2. (* List.Law.sorted *)

Module insert_if_absent. (* List.Law.sorted.insert_if_absent *)

(* The loop of [sorted.insert_if_absent] puts its accumulator, reversed, in front of what [sorted.insert_if_absent]
 * gives.
 *)
#[local]
Lemma loop
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (a : A)
      (m : \List[A]) (r : \List[A]),
      (fix go (m : \List[A]) (r : \List[A]) : \List[A] :=
        match m with
        | []      => fold.left (\swap (::)) (a :: []) r
        | b :: m' =>
            match (a <=> b) with
            | Comparison.Less    => fold.left (\swap (::)) (a :: m) r
            | Comparison.Equal   => fold.left (\swap (::)) m r
            | Comparison.Greater => go m' (b :: r)
            end
        end)
        m r
      = fold.left (\swap (::)) (sorted.insert_if_absent a m) r.
Proof.
  intros A E R O a m.
  match m with | Nil | Cons b (m' by IH) end by List.induction.
  - intro r.
    quod idem est.
  - intro r.
    apply \delta-reduction sorted.insert_if_absent to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    match (a <=> b) with | Less | Equal | Greater end; try? [quod idem est].
    leibniz
      -> (IH (b :: r)),
      -> (IH (b :: []))
      in |- *.
    quod idem est.
Qed.

Module case. (* List.Law.sorted.insert_if_absent.case *)

(* List.Law.sorted.insert_if_absent.case.base *)
Theorem base
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (a : A),
      sorted.insert_if_absent a [] = a :: [].
Proof.
  intros A E R O a.
  quod idem est.
Qed.

(* List.Law.sorted.insert_if_absent.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (a : A)
      (b : A) (l : \List[A]),
      sorted.insert_if_absent a (b :: l)
      = match (a <=> b) with
        | Comparison.Less    => a :: b :: l
        | Comparison.Equal   => b :: l
        | Comparison.Greater => b :: sorted.insert_if_absent a l
        end.
Proof.
  intros A E R O a b l.
  apply \delta-reduction sorted.insert_if_absent to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  match (a <=> b) with | Less | Equal | Greater end; try? [quod idem est].
  ipso (sorted2.insert_if_absent.loop a l (b :: [])).
Qed.

End case. (* List.Law.sorted.insert_if_absent.case *)

(* List.Law.sorted.insert_if_absent.membership *)
Theorem membership
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (b : A) (l : \List[A]),
      Proposition.BelongsTo b (sorted.insert_if_absent a l) \Biconditional b = a \Disjunction Proposition.BelongsTo b l.
Proof.
  intros A E R O a b l.
  match l with | Nil | Cons c (l' by IH) end by List.induction.
  - ipso (Biconditional.Law.reflexivity _).
  - leibniz (sorted2.insert_if_absent.case.recurrence a c l') in |- *.
    match (a <=> c) with | Less | Equal | Greater end |- e.
    + ipso (Biconditional.Law.reflexivity _).
    + modus aequans (Ordered.Law.comparison.equality.specification a c), e |- ac.
      divide et impera.
      * intro h.
        disj _, h.
      * intro h.
        match h with | ba | inside end.
        --
          leibniz ac in ba.
          disj ba, _.
        -- ipso inside.
    + divide et impera.
      * intro h.
        leibniz (membership.case.recurrence b c (sorted.insert_if_absent a l')) in h.
        match h with | bc | inside end.
        -- ipso (_ \disj (bc \disj _)).
        --
          modus aequans IH, inside |- d.
          match d with | ba | bl end.
          ++ disj ba, _.
          ++ ipso (_ \disj (_ \disj bl)).
      * intro h.
        match h with | ba | rest end.
        -- ipso (_ \disj (modus aequans IH, (ba \disj _))).
        --
          leibniz (membership.case.recurrence b c l') in rest.
          match rest with | bc | bl end.
          ++ disj bc, _.
          ++ ipso (_ \disj (modus aequans IH, (_ \disj bl))).
Qed.

(* List.Law.sorted.insert_if_absent.sortedness *)
Theorem sortedness
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (l : \List[A]),
      Proposition.Sorted R l -> Proposition.Sorted R (sorted.insert_if_absent a l).
Proof.
  intros A E R O a l.
  match l with | Nil | Cons c (l' by IH) end by List.induction.
  - intro s.
    ipso (\verum \conj \verum).
  - intro s.
    let proof s0 := simpl s.
    match s0 with | cl sl end.
    leibniz (sorted2.insert_if_absent.case.recurrence a c l') in |- *.
    match (a <=> c) with | Less | Equal | Greater end |- e.
    + modus aequans (Ordered.Law.comparison.strict.specification a c), e |- ac.
      let proof al
        := quantification.all.monotonicity
            (\fun (x : A) (h : R c x) .
              Ordered.transitivity a c x ac h)
            cl.
      ipso ((ac \conj al) \conj (cl \conj sl)).
    + conj cl, sl.
    + modus aequans (Ordered.Law.comparison.strict.transposition.specification a c), e |- ca.
      lemma above : \forall (x : A), Proposition.BelongsTo x (sorted.insert_if_absent a l') -> R c x.
      {
        intros x m.
        modus aequans (sorted2.insert_if_absent.membership a x l'), m |- d.
        match d with | xa | xl end.
        - leibniz xa in |- *.
          ipso ca.
        - ipso (quantification.all.forward.specification cl x xl).
      }
      ipso ((quantification.all.backward.specification above) \conj (IH sl)).
Qed.

Module length. (* List.Law.sorted.insert_if_absent.length *)

(* List.Law.sorted.insert_if_absent.length.growth *)
Theorem growth
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (l : \List[A]),
      \neg (Proposition.BelongsTo a l) -> \cardinality (sorted.insert_if_absent a l) = (\increment \cardinality l).
Proof.
  intros A E R O a l.
  match l with | Nil | Cons c (l' by IH) end by List.induction.
  - intro n.
    quod idem est.
  - intro n.
    leibniz (sorted2.insert_if_absent.case.recurrence a c l') in |- *.
    match (a <=> c) with | Less | Equal | Greater end |- e.
    + ipso (length.case.recurrence a (c :: l')).
    + modus aequans (Ordered.Law.comparison.equality.specification a c), e |- ac.
      lemma held : Proposition.BelongsTo a (c :: l').
      {
        disj ac, _.
      }
      ex (n held) quodlibet.
    + lemma n' : \neg (Proposition.BelongsTo a l').
      {
        intro h.
        lemma held : Proposition.BelongsTo a (c :: l').
        {
          disj _, h.
        }
        ex (n held) quodlibet.
      }
      leibniz
        -> (length.case.recurrence c (sorted.insert_if_absent a l')),
        -> (IH n'),
        -> (length.case.recurrence c l')
        in |- *.
      quod idem est.
Qed.

(* List.Law.sorted.insert_if_absent.length.invariance *)
Theorem invariance
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (l : \List[A]),
      Proposition.Sorted R l -> Proposition.BelongsTo a l -> \cardinality (sorted.insert_if_absent a l) = \cardinality l.
Proof.
  intros A E R O a l.
  match l with | Nil | Cons c (l' by IH) end by List.induction.
  - intros s h.
    ex h quodlibet.
  - intros s h.
    let proof s0 := simpl s.
    match s0 with | cl sl end.
    leibniz (sorted2.insert_if_absent.case.recurrence a c l') in |- *.
    match (a <=> c) with | Less | Equal | Greater end |- e.
    + modus aequans (Ordered.Law.comparison.strict.specification a c), e |- ac.
      leibniz (membership.case.recurrence a c l') in h.
      match h with | ac' | al end.
      * leibniz ac' in ac.
        ex (Ordered.irreflexivity c ac) quodlibet.
      * let proof ca
          : R c a
          := quantification.all.forward.specification cl a al.
        ex (Order.Partial.Strict.Law.asymmetry a c ac ca) quodlibet.
    + quod idem est.
    + modus aequans (Ordered.Law.comparison.strict.transposition.specification a c), e |- ca.
      leibniz (membership.case.recurrence a c l') in h.
      match h with | ac' | al end.
      * leibniz ac' in ca.
        ex (Ordered.irreflexivity c ca) quodlibet.
      * leibniz
          -> (length.case.recurrence c (sorted.insert_if_absent a l')),
          -> (IH sl al),
          -> (length.case.recurrence c l')
          in |- *.
        quod idem est.
Qed.

End length. (* List.Law.sorted.insert_if_absent.length *)

End insert_if_absent. (* List.Law.sorted.insert_if_absent *)

Module removing. (* List.Law.sorted.removing *)

(* The loop of [sorted.remove] puts its accumulator, reversed, in front of what [sorted.remove]
 * gives.
 *)
#[local]
Lemma loop
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (a : A)
      (m : \List[A]) (r : \List[A]),
      (fix go (m : \List[A]) (r : \List[A]) : \List[A] :=
        match m with
        | []      => reverse r
        | b :: m' =>
            match (a <=> b) with
            | Comparison.Less    => fold.left (\swap (::)) m r
            | Comparison.Equal   => fold.left (\swap (::)) m' r
            | Comparison.Greater => go m' (b :: r)
            end
        end)
        m r
      = fold.left (\swap (::)) (sorted.remove a m) r.
Proof.
  intros A E R O a m.
  match m with | Nil | Cons b (m' by IH) end by List.induction.
  - intro r.
    quod idem est.
  - intro r.
    apply \delta-reduction sorted.remove to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    match (a <=> b) with | Less | Equal | Greater end; try? [quod idem est].
    leibniz
      -> (IH (b :: r)),
      -> (IH (b :: []))
      in |- *.
    quod idem est.
Qed.

Module case. (* List.Law.sorted.removing.case *)

(* List.Law.sorted.removing.case.base *)
Theorem base
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (a : A),
      sorted.remove a [] = [].
Proof.
  intros A E R O a.
  quod idem est.
Qed.

(* List.Law.sorted.removing.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (a : A)
      (b : A) (l : \List[A]),
      sorted.remove a (b :: l)
      = match (a <=> b) with
        | Comparison.Less    => b :: l
        | Comparison.Equal   => l
        | Comparison.Greater => b :: sorted.remove a l
        end.
Proof.
  intros A E R O a b l.
  apply \delta-reduction sorted.remove to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  match (a <=> b) with | Less | Equal | Greater end; try? [quod idem est].
  ipso (sorted2.removing.loop a l (b :: [])).
Qed.

End case. (* List.Law.sorted.removing.case *)

(* List.Law.sorted.removing.membership *)
Theorem membership
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (b : A) (l : \List[A]),
      Proposition.Sorted R l
        -> (Proposition.BelongsTo b (sorted.remove a l) \Biconditional Proposition.BelongsTo b l \Conjunction (\neg (b = a))).
Proof.
  intros A E R O a b l.
  match l with | Nil | Cons c (l' by IH) end by List.induction.
  - intro s.
    divide et impera.
    + quod est absurdum.
    + intro h.
      match h with | f _ end.
      ex f quodlibet.
  - intro s.
    let proof s0 := simpl s.
    match s0 with | cl sl end.
    leibniz (sorted2.removing.case.recurrence a c l') in |- *.
    match (a <=> c) with | Less | Equal | Greater end |- e.
    + modus aequans (Ordered.Law.comparison.strict.specification a c), e |- ac.
      lemma differs : Proposition.BelongsTo b (c :: l') -> \neg (b = a).
      {
        intro h.
        intro ba.
        leibniz (membership.case.recurrence b c l') in h.
        match h with | bc | bl end.
        - leibniz ba in bc.
          leibniz bc in ac.
          ex (Ordered.irreflexivity c ac) quodlibet.
        - let proof cb
            : R c b
            := quantification.all.forward.specification cl b bl.
          leibniz ba in cb.
          ex (Order.Partial.Strict.Law.asymmetry a c ac cb) quodlibet.
      }
      divide et impera.
      * intro h.
        ipso (h \conj (differs h)).
      * intro h.
        match h with | inside _ end.
        ipso inside.
    + modus aequans (Ordered.Law.comparison.equality.specification a c), e |- ac.
      divide et impera.
      * intro h.
        lemma differs : \neg (b = a).
        {
          intro ba.
          let proof cb
            : R c b
            := quantification.all.forward.specification cl b h.
          leibniz
            -> ba,
            -> ac
            in cb.
          ex (Ordered.irreflexivity c cb) quodlibet.
        }
        ipso ((_ \disj h) \conj differs).
      * intro h.
        match h with | d n end.
        leibniz (membership.case.recurrence b c l') in d.
        match d with | bc | bl end.
        -- ex (n (trans bc, (symm ac))) quodlibet.
        -- ipso bl.
    + modus aequans (Ordered.Law.comparison.strict.transposition.specification a c), e |- ca.
      let proof r := IH sl.
      divide et impera.
      * intro h.
        leibniz (membership.case.recurrence b c (sorted.remove a l')) in h.
        match h with | bc | inside end.
        --
          lemma differs : \neg (b = a).
          {
            intro ba.
            leibniz bc in ba.
            leibniz ba in ca.
            ex (Ordered.irreflexivity a ca) quodlibet.
          }
          ipso ((bc \disj _) \conj differs).
        --
          modus aequans r, inside |- d.
          match d with | bl n end.
          ipso ((_ \disj bl) \conj n).
      * intro h.
        match h with | d n end.
        leibniz (membership.case.recurrence b c l') in d.
        match d with | bc | bl end.
        -- disj bc, _.
        -- ipso (_ \disj (modus aequans r, (bl \conj n))).
Qed.

(* List.Law.sorted.removing.sortedness *)
Theorem sortedness
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (l : \List[A]),
      Proposition.Sorted R l -> Proposition.Sorted R (sorted.remove a l).
Proof.
  intros A E R O a l.
  match l with | Nil | Cons c (l' by IH) end by List.induction.
  - ut supra.
  - intro s.
    let proof s0 := simpl s.
    match s0 with | cl sl end.
    leibniz (sorted2.removing.case.recurrence a c l') in |- *.
    match (a <=> c) with | Less | Equal | Greater end |- e.
    + conj cl, sl.
    + ipso sl.
    + lemma above : \forall (x : A), Proposition.BelongsTo x (sorted.remove a l') -> R c x.
      {
        intros x m.
        modus aequans (sorted2.removing.membership a x l' sl), m |- d.
        match d with | xl _ end.
        ipso (quantification.all.forward.specification cl x xl).
      }
      ipso ((quantification.all.backward.specification above) \conj (IH sl)).
Qed.

Module length. (* List.Law.sorted.removing.length *)

(* List.Law.sorted.removing.length.shrinkage *)
Theorem shrinkage
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (l : \List[A]),
      Proposition.Sorted R l
        -> Proposition.BelongsTo a l
        -> (\increment \cardinality (sorted.remove a l)) = \cardinality l.
Proof.
  intros A E R O a l.
  match l with | Nil | Cons c (l' by IH) end by List.induction.
  - intros s h.
    ex h quodlibet.
  - intros s h.
    let proof s0 := simpl s.
    match s0 with | cl sl end.
    leibniz (sorted2.removing.case.recurrence a c l') in |- *.
    match (a <=> c) with | Less | Equal | Greater end |- e.
    + modus aequans (Ordered.Law.comparison.strict.specification a c), e |- ac.
      leibniz (membership.case.recurrence a c l') in h.
      match h with | ac' | al end.
      * leibniz ac' in ac.
        ex (Ordered.irreflexivity c ac) quodlibet.
      * let proof ca
          : R c a
          := quantification.all.forward.specification cl a al.
        ex (Order.Partial.Strict.Law.asymmetry a c ac ca) quodlibet.
    + ipso (length.case.recurrence c l').
    + modus aequans (Ordered.Law.comparison.strict.transposition.specification a c), e |- ca.
      leibniz (membership.case.recurrence a c l') in h.
      match h with | ac' | al end.
      * leibniz ac' in ca.
        ex (Ordered.irreflexivity c ca) quodlibet.
      * leibniz
          -> (length.case.recurrence c (sorted.remove a l')),
          -> (IH sl al),
          -> (length.case.recurrence c l')
          in |- *.
        quod idem est.
Qed.

(* List.Law.sorted.removing.length.invariance *)
Theorem invariance
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (l : \List[A]),
      \neg (Proposition.BelongsTo a l) -> \cardinality (sorted.remove a l) = \cardinality l.
Proof.
  intros A E R O a l.
  match l with | Nil | Cons c (l' by IH) end by List.induction.
  - intro n.
    quod idem est.
  - intro n.
    leibniz (sorted2.removing.case.recurrence a c l') in |- *.
    match (a <=> c) with | Less | Equal | Greater end |- e.
    + quod idem est.
    + modus aequans (Ordered.Law.comparison.equality.specification a c), e |- ac.
      lemma held : Proposition.BelongsTo a (c :: l').
      {
        disj ac, _.
      }
      ex (n held) quodlibet.
    + lemma n' : \neg (Proposition.BelongsTo a l').
      {
        intro h.
        lemma held : Proposition.BelongsTo a (c :: l').
        {
          disj _, h.
        }
        ex (n held) quodlibet.
      }
      leibniz
        -> (length.case.recurrence c (sorted.remove a l')),
        -> (IH n'),
        -> (length.case.recurrence c l')
        in |- *.
      quod idem est.
Qed.

End length. (* List.Law.sorted.removing.length *)

End removing. (* List.Law.sorted.removing *)

Module union. (* List.Law.sorted.union *)

(* The loop of [sorted.union] puts its accumulator, reversed, in front of what [sorted.union]
 * gives.
 *)
#[local]
Lemma loop
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (l : \List[A]) (m : \List[A]) (r : \List[A]),
      (fix go (l : \List[A]) (m : \List[A]) (r : \List[A]) {struct l} : \List[A] :=
        match l with
        | []      => fold.left (\swap (::)) m r
        | a :: l' =>
            (fix walk (k : \List[A]) (r : \List[A]) : \List[A] :=
              match k with
              | []      => fold.left (\swap (::)) l r
              | b :: k' =>
                  match (a <=> b) with
                  | Comparison.Less    => go l' k (a :: r)
                  | Comparison.Equal   => go l' k' (a :: r)
                  | Comparison.Greater => walk k' (b :: r)
                  end
              end)
              m r
        end)
        l m r
      = fold.left (\swap (::)) (sorted.union l m) r.
Proof.
  intros A E R O l.
  match l with | Nil | Cons a (l' by IH) end by List.induction.
  - intros m r.
    quod idem est.
  - intro m.
    apply \delta-reduction sorted.union to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    match m with | Nil | Cons b (m' by IH2) end by List.induction.
    + intro r.
      quod idem est.
    + intro r.
      match (a <=> b) with | Less | Equal | Greater end.
      * leibniz
          -> (IH (b :: m') (a :: r)),
          -> (IH (b :: m') (a :: []))
          in |- *.
        quod idem est.
      * leibniz
          -> (IH m' (a :: r)),
          -> (IH m' (a :: []))
          in |- *.
        quod idem est.
      * leibniz
          -> (IH2 (b :: r)),
          -> (IH2 (b :: []))
          in |- *.
        quod idem est.
Qed.

Module case. (* List.Law.sorted.union.case *)

Module base. (* List.Law.sorted.union.case.base *)

(* List.Law.sorted.union.case.base.left *)
Theorem left
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (m : \List[A]),
      sorted.union [] m = m.
Proof.
  intros A E R O m.
  quod idem est.
Qed.

(* List.Law.sorted.union.case.base.right *)
Theorem right
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (l : \List[A]),
      sorted.union l [] = l.
Proof.
  intros A E R O l.
  match l with | Nil | Cons a l' end; quod idem est.
Qed.

End base. (* List.Law.sorted.union.case.base *)

(* List.Law.sorted.union.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (a : A)
      (b : A) (l : \List[A]) (m : \List[A]),
      sorted.union (a :: l) (b :: m)
      = match (a <=> b) with
        | Comparison.Less    => a :: sorted.union l (b :: m)
        | Comparison.Equal   => a :: sorted.union l m
        | Comparison.Greater => b :: sorted.union (a :: l) m
        end.
Proof.
  intros A E R O a b l m.
  apply \delta-reduction sorted.union to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  match (a <=> b) with | Less | Equal | Greater end.
  - ipso (sorted2.union.loop l (b :: m) (a :: [])).
  - ipso (sorted2.union.loop l m (a :: [])).
  - ipso (sorted2.union.loop (a :: l) m (b :: [])).
Qed.

End case. (* List.Law.sorted.union.case *)

(* List.Law.sorted.union.membership *)
Theorem membership
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (l : \List[A]) (m : \List[A]) (b : A),
      Proposition.BelongsTo b (sorted.union l m) \Biconditional Proposition.BelongsTo b l \Disjunction Proposition.BelongsTo b m.
Proof.
  intros A E R O l.
  match l with | Nil | Cons a (l' by IH1) end by List.induction.
  - intros m b.
    divide et impera.
    + intro h.
      disj _, h.
    + intro h.
      match h with | f | h' end; try? [quod est absurdum].
      ipso h'.
  - intro m.
    match m with | Nil | Cons c (m' by IH2) end by List.induction.
    + intro b.
      divide et impera.
      * intro h.
        disj h, _.
      * intro h.
        match h with | h' | f end; try? [quod est absurdum].
        ipso h'.
    + intro b.
      leibniz (sorted2.union.case.recurrence a c l' m') in |- *.
      match (a <=> c) with | Less | Equal | Greater end |- e.
      * let proof r := IH1 (c :: m') b.
        divide et impera.
        --
          intro h.
          leibniz (membership.case.recurrence b a (sorted.union l' (c :: m'))) in h.
          match h with | ba | inside end.
          ++ ipso ((ba \disj _) \disj _).
          ++
            match (modus aequans r, inside) with | bl | bm end.
            ** ipso ((_ \disj bl) \disj _).
            ** disj _, bm.
        --
          intro h.
          match h with | d | bm end.
          ++
            leibniz (membership.case.recurrence b a l') in d.
            match d with | ba | bl end.
            ** disj ba, _.
            ** ipso (_ \disj (modus aequans r, (bl \disj _))).
          ++ ipso (_ \disj (modus aequans r, (_ \disj bm))).
      * modus aequans (Ordered.Law.comparison.equality.specification a c), e |- ac.
        let proof r := IH1 m' b.
        divide et impera.
        --
          intro h.
          leibniz (membership.case.recurrence b a (sorted.union l' m')) in h.
          match h with | ba | inside end.
          ++ ipso ((ba \disj _) \disj _).
          ++
            match (modus aequans r, inside) with | bl | bm end.
            ** ipso ((_ \disj bl) \disj _).
            ** ipso (_ \disj (_ \disj bm)).
        --
          intro h.
          match h with | d | d end.
          ++
            leibniz (membership.case.recurrence b a l') in d.
            match d with | ba | bl end.
            ** disj ba, _.
            ** ipso (_ \disj (modus aequans r, (bl \disj _))).
          ++
            leibniz (membership.case.recurrence b c m') in d.
            match d with | bc | bm end.
            ** ipso ((trans bc, (symm ac)) \disj _).
            ** ipso (_ \disj (modus aequans r, (_ \disj bm))).
      * let proof r := IH2 b.
        divide et impera.
        --
          intro h.
          leibniz (membership.case.recurrence b c (sorted.union (a :: l') m')) in h.
          match h with | bc | inside end.
          ++ ipso (_ \disj (bc \disj _)).
          ++
            match (modus aequans r, inside) with | bl | bm end.
            ** disj bl, _.
            ** ipso (_ \disj (_ \disj bm)).
        --
          intro h.
          match h with | bl | d end.
          ++ ipso (_ \disj (modus aequans r, (bl \disj _))).
          ++
            leibniz (membership.case.recurrence b c m') in d.
            match d with | bc | bm end.
            ** disj bc, _.
            ** ipso (_ \disj (modus aequans r, (_ \disj bm))).
Qed.

(* List.Law.sorted.union.sortedness *)
Theorem sortedness
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (l : \List[A]) (m : \List[A]),
      Proposition.Sorted R l -> Proposition.Sorted R m -> Proposition.Sorted R (sorted.union l m).
Proof.
  intros A E R O l.
  match l with | Nil | Cons a (l' by IH1) end by List.induction.
  - ut supra.
  - intro m.
    match m with | Nil | Cons c (m' by IH2) end by List.induction.
    + ut supra.
    + intros s1 s2.
      let proof s1' := simpl s1.
      match s1' with | al rl end.
      let proof s2' := simpl s2.
      match s2' with | cm rm end.
      leibniz (sorted2.union.case.recurrence a c l' m') in |- *.
      match (a <=> c) with | Less | Equal | Greater end |- e.
      * modus aequans (Ordered.Law.comparison.strict.specification a c), e |- ac.
        lemma above
          : \forall (x : A), Proposition.BelongsTo x (sorted.union l' (c :: m')) -> R a x.
        {
          intros x h.
          match (modus aequans (sorted2.union.membership l' (c :: m') x), h) with | xl | xm end.
          - ipso (quantification.all.forward.specification al x xl).
          - leibniz (membership.case.recurrence x c m') in xm.
            match xm with | xc | xm' end.
            + leibniz xc in |- *.
              ipso ac.
            + let proof cx := quantification.all.forward.specification cm x xm'.
              ipso (Ordered.transitivity a c x ac cx).
        }
        ipso ((quantification.all.backward.specification above) \conj (IH1 (c :: m') rl s2)).
      * modus aequans (Ordered.Law.comparison.equality.specification a c), e |- ac.
        lemma above
          : \forall (x : A), Proposition.BelongsTo x (sorted.union l' m') -> R a x.
        {
          intros x h.
          match (modus aequans (sorted2.union.membership l' m' x), h) with | xl | xm end.
          - ipso (quantification.all.forward.specification al x xl).
          - let proof cx
              : R c x
              := quantification.all.forward.specification cm x xm.
            leibniz (symm ac) in cx.
            ipso cx.
        }
        ipso ((quantification.all.backward.specification above) \conj (IH1 m' rl rm)).
      * modus aequans (Ordered.Law.comparison.strict.transposition.specification a c), e |- ca.
        lemma above
          : \forall (x : A), Proposition.BelongsTo x (sorted.union (a :: l') m') -> R c x.
        {
          intros x h.
          match (modus aequans (sorted2.union.membership (a :: l') m' x), h) with | xl | xm end.
          - leibniz (membership.case.recurrence x a l') in xl.
            match xl with | xa | xl' end.
            + leibniz xa in |- *.
              ipso ca.
            + let proof ax := quantification.all.forward.specification al x xl'.
              ipso (Ordered.transitivity c a x ca ax).
          - ipso (quantification.all.forward.specification cm x xm).
        }
        ipso ((quantification.all.backward.specification above) \conj (IH2 s1 rm)).
Qed.

End union. (* List.Law.sorted.union *)

Module intersection. (* List.Law.sorted.intersection *)

(* The loop of [sorted.intersection] puts its accumulator, reversed, in front of what
 * [sorted.intersection] gives.
 *)
#[local]
Lemma loop
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (l : \List[A]) (m : \List[A]) (r : \List[A]),
      (fix go (l : \List[A]) (m : \List[A]) (r : \List[A]) {struct l} : \List[A] :=
        match l with
        | []      => reverse r
        | a :: l' =>
            (fix walk (k : \List[A]) (r : \List[A]) : \List[A] :=
              match k with
              | []      => reverse r
              | b :: k' =>
                  match (a <=> b) with
                  | Comparison.Less    => go l' k r
                  | Comparison.Equal   => go l' k' (a :: r)
                  | Comparison.Greater => walk k' r
                  end
              end)
              m r
        end)
        l m r
      = fold.left (\swap (::)) (sorted.intersection l m) r.
Proof.
  intros A E R O l.
  match l with | Nil | Cons a (l' by IH) end by List.induction.
  - intros m r.
    quod idem est.
  - intro m.
    apply \delta-reduction sorted.intersection to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    match m with | Nil | Cons b (m' by IH2) end by List.induction.
    + intro r.
      quod idem est.
    + intro r.
      match (a <=> b) with | Less | Equal | Greater end.
      * leibniz
          -> (IH (b :: m') r),
          -> (IH (b :: m') [])
          in |- *.
        quod idem est.
      * leibniz
          -> (IH m' (a :: r)),
          -> (IH m' (a :: []))
          in |- *.
        quod idem est.
      * ipso (IH2 r).
Qed.

Module case. (* List.Law.sorted.intersection.case *)

Module base. (* List.Law.sorted.intersection.case.base *)

(* List.Law.sorted.intersection.case.base.left *)
Theorem left
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (m : \List[A]),
      sorted.intersection [] m = [].
Proof.
  intros A E R O m.
  quod idem est.
Qed.

(* List.Law.sorted.intersection.case.base.right *)
Theorem right
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (l : \List[A]),
      sorted.intersection l [] = [].
Proof.
  intros A E R O l.
  match l with | Nil | Cons a l' end; quod idem est.
Qed.

End base. (* List.Law.sorted.intersection.case.base *)

(* List.Law.sorted.intersection.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (a : A)
      (b : A) (l : \List[A]) (m : \List[A]),
      sorted.intersection (a :: l) (b :: m)
      = match (a <=> b) with
        | Comparison.Less    => sorted.intersection l (b :: m)
        | Comparison.Equal   => a :: sorted.intersection l m
        | Comparison.Greater => sorted.intersection (a :: l) m
        end.
Proof.
  intros A E R O a b l m.
  apply \delta-reduction sorted.intersection to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  match (a <=> b) with | Less | Equal | Greater end.
  - ipso (sorted2.intersection.loop l (b :: m) []).
  - ipso (sorted2.intersection.loop l m (a :: [])).
  - ipso (sorted2.intersection.loop (a :: l) m []).
Qed.

End case. (* List.Law.sorted.intersection.case *)

(* List.Law.sorted.intersection.membership *)
Theorem membership
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (l : \List[A]) (m : \List[A]) (b : A),
      Proposition.Sorted R l -> Proposition.Sorted R m
      -> (Proposition.BelongsTo b (sorted.intersection l m) \Biconditional Proposition.BelongsTo b l \Conjunction Proposition.BelongsTo b m).
Proof.
  intros A E R O l.
  match l with | Nil | Cons a (l' by IH1) end by List.induction.
  - intros m b s1 s2.
    divide et impera.
    + quod est absurdum.
    + intro h.
      match h with | f _ end.
      ex f quodlibet.
  - intro m.
    match m with | Nil | Cons c (m' by IH2) end by List.induction.
    + intros b s1 s2.
      divide et impera.
      * quod est absurdum.
      * intro h.
        match h with | _ f end.
        ex f quodlibet.
    + intros b s1 s2.
      let proof s1' := simpl s1.
      match s1' with | al rl end.
      let proof s2' := simpl s2.
      match s2' with | cm rm end.
      leibniz (sorted2.intersection.case.recurrence a c l' m') in |- *.
      match (a <=> c) with | Less | Equal | Greater end |- e.
      * modus aequans (Ordered.Law.comparison.strict.specification a c), e |- ac.
        let proof r := IH1 (c :: m') b rl s2.
        divide et impera.
        --
          intro h.
          modus aequans r, h |- both.
          match both with | bl bm end.
          ipso ((_ \disj bl) \conj bm).
        --
          intro h.
          match h with | d bm end.
          leibniz (membership.case.recurrence b a l') in d.
          match d with | ba | bl end.
          ++
            leibniz ba in bm.
            leibniz (membership.case.recurrence a c m') in bm.
            match bm with | same | am end.
            **
              leibniz same in ac.
              ex (Ordered.irreflexivity c ac) quodlibet.
            **
              let proof ca
                : R c a
                := quantification.all.forward.specification cm a am.
              ex (Order.Partial.Strict.Law.asymmetry a c ac ca) quodlibet.
          ++ ipso (modus aequans r, (bl \conj bm)).
      * modus aequans (Ordered.Law.comparison.equality.specification a c), e |- ac.
        let proof r := IH1 m' b rl rm.
        divide et impera.
        --
          intro h.
          leibniz (membership.case.recurrence b a (sorted.intersection l' m')) in h.
          match h with | ba | inside end.
          ++ ipso ((ba \disj _) \conj ((trans ba, ac) \disj _)).
          ++
            modus aequans r, inside |- both.
            match both with | bl bm end.
            ipso ((_ \disj bl) \conj (_ \disj bm)).
        --
          intro h.
          match h with | d1 d2 end.
          leibniz (membership.case.recurrence b a l') in d1.
          match d1 with | ba | bl end.
          ++ disj ba, _.
          ++
            leibniz (membership.case.recurrence b c m') in d2.
            match d2 with | bc | bm end.
            ** disj (trans bc, (symm ac)), _.
            ** ipso (_ \disj (modus aequans r, (bl \conj bm))).
      * modus aequans (Ordered.Law.comparison.strict.transposition.specification a c), e |- ca.
        let proof r := IH2 b s1 rm.
        divide et impera.
        --
          intro h.
          modus aequans r, h |- both.
          match both with | bl bm end.
          ipso (bl \conj (_ \disj bm)).
        --
          intro h.
          match h with | bl d end.
          leibniz (membership.case.recurrence b c m') in d.
          match d with | bc | bm end.
          ++
            leibniz bc in bl.
            leibniz (membership.case.recurrence c a l') in bl.
            match bl with | same | cl end.
            **
              leibniz same in ca.
              ex (Ordered.irreflexivity a ca) quodlibet.
            **
              let proof ac
                : R a c
                := quantification.all.forward.specification al c cl.
              ex (Order.Partial.Strict.Law.asymmetry a c ac ca) quodlibet.
          ++ ipso (modus aequans r, (bl \conj bm)).
Qed.

(* List.Law.sorted.intersection.sortedness *)
Theorem sortedness
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (l : \List[A]) (m : \List[A]),
      Proposition.Sorted R l -> Proposition.Sorted R m
      -> Proposition.Sorted R (sorted.intersection l m).
Proof.
  intros A E R O l.
  match l with | Nil | Cons a (l' by IH1) end by List.induction.
  - intros m s1 s2.
    ipso \verum.
  - intro m.
    match m with | Nil | Cons c (m' by IH2) end by List.induction.
    + intros s1 s2.
      ipso \verum.
    + intros s1 s2.
      let proof s1' := simpl s1.
      match s1' with | al rl end.
      let proof s2' := simpl s2.
      match s2' with | cm rm end.
      leibniz (sorted2.intersection.case.recurrence a c l' m') in |- *.
      match (a <=> c) with | Less | Equal | Greater end |- e.
      * ipso (IH1 (c :: m') rl s2).
      * lemma above
          : \forall (x : A), Proposition.BelongsTo x (sorted.intersection l' m') -> R a x.
        {
          intros x h.
          modus aequans (sorted2.intersection.membership l' m' x rl rm), h |- both.
          match both with | xl _ end.
          ipso (quantification.all.forward.specification al x xl).
        }
        ipso ((quantification.all.backward.specification above) \conj (IH1 m' rl rm)).
      * ipso (IH2 s1 rm).
Qed.

End intersection. (* List.Law.sorted.intersection *)

Module difference. (* List.Law.sorted.difference *)

(* The loop of [sorted.difference] puts its accumulator, reversed, in front of what
 * [sorted.difference] gives.
 *)
#[local]
Lemma loop
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (l : \List[A]) (m : \List[A]) (r : \List[A]),
      (fix go (l : \List[A]) (m : \List[A]) (r : \List[A]) {struct l} : \List[A] :=
        match l with
        | []      => reverse r
        | a :: l' =>
            (fix walk (k : \List[A]) (r : \List[A]) : \List[A] :=
              match k with
              | []      => fold.left (\swap (::)) l r
              | b :: k' =>
                  match (a <=> b) with
                  | Comparison.Less    => go l' k (a :: r)
                  | Comparison.Equal   => go l' k' r
                  | Comparison.Greater => walk k' r
                  end
              end)
              m r
        end)
        l m r
      = fold.left (\swap (::)) (sorted.difference l m) r.
Proof.
  intros A E R O l.
  match l with | Nil | Cons a (l' by IH) end by List.induction.
  - intros m r.
    quod idem est.
  - intro m.
    apply \delta-reduction sorted.difference to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    match m with | Nil | Cons b (m' by IH2) end by List.induction.
    + intro r.
      quod idem est.
    + intro r.
      match (a <=> b) with | Less | Equal | Greater end.
      * leibniz
          -> (IH (b :: m') (a :: r)),
          -> (IH (b :: m') (a :: []))
          in |- *.
        quod idem est.
      * leibniz
          -> (IH m' r),
          -> (IH m' [])
          in |- *.
        quod idem est.
      * ipso (IH2 r).
Qed.

Module case. (* List.Law.sorted.difference.case *)

Module base. (* List.Law.sorted.difference.case.base *)

(* List.Law.sorted.difference.case.base.left *)
Theorem left
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (m : \List[A]),
      sorted.difference [] m = [].
Proof.
  intros A E R O m.
  quod idem est.
Qed.

(* List.Law.sorted.difference.case.base.right *)
Theorem right
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (l : \List[A]),
      sorted.difference l [] = l.
Proof.
  intros A E R O l.
  match l with | Nil | Cons a l' end; quod idem est.
Qed.

End base. (* List.Law.sorted.difference.case.base *)

(* List.Law.sorted.difference.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (a : A)
      (b : A) (l : \List[A]) (m : \List[A]),
      sorted.difference (a :: l) (b :: m)
      = match (a <=> b) with
        | Comparison.Less    => a :: sorted.difference l (b :: m)
        | Comparison.Equal   => sorted.difference l m
        | Comparison.Greater => sorted.difference (a :: l) m
        end.
Proof.
  intros A E R O a b l m.
  apply \delta-reduction sorted.difference to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  match (a <=> b) with | Less | Equal | Greater end.
  - ipso (sorted2.difference.loop l (b :: m) (a :: [])).
  - ipso (sorted2.difference.loop l m []).
  - ipso (sorted2.difference.loop (a :: l) m []).
Qed.

End case. (* List.Law.sorted.difference.case *)

(* List.Law.sorted.difference.membership *)
Theorem membership
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (l : \List[A]) (m : \List[A]) (b : A),
      Proposition.Sorted R l -> Proposition.Sorted R m
      -> (Proposition.BelongsTo b (sorted.difference l m) \Biconditional Proposition.BelongsTo b l \Conjunction (\neg (Proposition.BelongsTo b m))).
Proof.
  intros A E R O l.
  match l with | Nil | Cons a (l' by IH1) end by List.induction.
  - intros m b s1 s2.
    divide et impera.
    + quod est absurdum.
    + intro h.
      match h with | f _ end.
      ex f quodlibet.
  - intro m.
    match m with | Nil | Cons c (m' by IH2) end by List.induction.
    + intros b s1 s2.
      lemma absent : \neg (Proposition.BelongsTo b ([] : \List[A])).
      {
        quod est absurdum.
      }
      divide et impera.
      * intro h.
        conj h, absent.
      * intro h.
        match h with | inside _ end.
        ipso inside.
    + intros b s1 s2.
      let proof s1' := simpl s1.
      match s1' with | al rl end.
      let proof s2' := simpl s2.
      match s2' with | cm rm end.
      leibniz (sorted2.difference.case.recurrence a c l' m') in |- *.
      match (a <=> c) with | Less | Equal | Greater end |- e.
      * modus aequans (Ordered.Law.comparison.strict.specification a c), e |- ac.
        let proof r := IH1 (c :: m') b rl s2.
        lemma outside : \neg (Proposition.BelongsTo a (c :: m')).
        {
          intro h.
          leibniz (membership.case.recurrence a c m') in h.
          match h with | same | am end.
          - leibniz same in ac.
            ex (Ordered.irreflexivity c ac) quodlibet.
          - let proof ca
              : R c a
              := quantification.all.forward.specification cm a am.
            ex (Order.Partial.Strict.Law.asymmetry a c ac ca) quodlibet.
        }
        divide et impera.
        --
          intro h.
          leibniz (membership.case.recurrence b a (sorted.difference l' (c :: m'))) in h.
          match h with | ba | inside end.
          ++
            leibniz (symm ba) in outside.
            ipso ((ba \disj _) \conj outside).
          ++
            modus aequans r, inside |- both.
            match both with | bl n end.
            ipso ((_ \disj bl) \conj n).
        --
          intro h.
          match h with | d n end.
          leibniz (membership.case.recurrence b a l') in d.
          match d with | ba | bl end.
          ++ disj ba, _.
          ++ ipso (_ \disj (modus aequans r, (bl \conj n))).
      * modus aequans (Ordered.Law.comparison.equality.specification a c), e |- ac.
        let proof r := IH1 m' b rl rm.
        divide et impera.
        --
          intro h.
          modus aequans r, h |- both.
          match both with | bl n end.
          lemma outside : \neg (b = c \Disjunction Proposition.BelongsTo b m').
          {
            intro d.
            match d with | bc | bm end.
            - leibniz?
                bc,
                ac
                in bl.
              let proof aa
                : R a a
                := quantification.all.forward.specification al a bl.
              ex (Ordered.irreflexivity a aa) quodlibet.
            - ex (n bm) quodlibet.
          }
          ipso ((_ \disj bl) \conj outside).
        --
          intro h.
          match h with | d n end.
          leibniz (membership.case.recurrence b a l') in d.
          match d with | ba | bl end.
          ++
            let proof bc := trans ba, ac.
            ex (n (bc \disj _)) quodlibet.
          ++
            lemma n' : \neg (Proposition.BelongsTo b m').
            {
              intro bm.
              ex (n (_ \disj bm)) quodlibet.
            }
            ipso (modus aequans r, (bl \conj n')).
      * modus aequans (Ordered.Law.comparison.strict.transposition.specification a c), e |- ca.
        let proof r := IH2 b s1 rm.
        divide et impera.
        --
          intro h.
          modus aequans r, h |- both.
          match both with | bl n end.
          lemma outside : \neg (b = c \Disjunction Proposition.BelongsTo b m').
          {
            intro d.
            match d with | bc | bm end.
            - leibniz bc in bl.
              leibniz (membership.case.recurrence c a l') in bl.
              match bl with | same | cl end.
              + leibniz same in ca.
                ex (Ordered.irreflexivity a ca) quodlibet.
              + let proof ac
                  : R a c
                  := quantification.all.forward.specification al c cl.
                ex (Order.Partial.Strict.Law.asymmetry a c ac ca) quodlibet.
            - ex (n bm) quodlibet.
          }
          conj bl, outside.
        --
          intro h.
          match h with | bl n end.
          lemma n' : \neg (Proposition.BelongsTo b m').
          {
            intro bm.
            ex (n (_ \disj bm)) quodlibet.
          }
          ipso (modus aequans r, (bl \conj n')).
Qed.

(* List.Law.sorted.difference.sortedness *)
Theorem sortedness
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (l : \List[A]) (m : \List[A]),
      Proposition.Sorted R l -> Proposition.Sorted R m
      -> Proposition.Sorted R (sorted.difference l m).
Proof.
  intros A E R O l.
  match l with | Nil | Cons a (l' by IH1) end by List.induction.
  - intros m s1 s2.
    ipso \verum.
  - intro m.
    match m with | Nil | Cons c (m' by IH2) end by List.induction.
    + ut supra.
    + intros s1 s2.
      let proof s1' := simpl s1.
      match s1' with | al rl end.
      let proof s2' := simpl s2.
      match s2' with | cm rm end.
      leibniz (sorted2.difference.case.recurrence a c l' m') in |- *.
      match (a <=> c) with | Less | Equal | Greater end |- e.
      * lemma above
          : \forall (x : A), Proposition.BelongsTo x (sorted.difference l' (c :: m')) -> R a x.
        {
          intros x h.
          modus aequans (sorted2.difference.membership l' (c :: m') x rl s2), h |- both.
          match both with | xl _ end.
          ipso (quantification.all.forward.specification al x xl).
        }
        ipso ((quantification.all.backward.specification above) \conj (IH1 (c :: m') rl s2)).
      * ipso (IH1 m' rl rm).
      * ipso (IH2 s1 rm).
Qed.

End difference. (* List.Law.sorted.difference *)

Module deduplication. (* List.Law.sorted.deduplication *)

(* The deduplication of [b :: t] by one step of its fold: [b] against the head of the rest. *)
(* List.Law.sorted.deduplication.step *)
#[local]
Lemma step
  : \forall {A : \Universe} {E : Comparable A} (b : A) (t : \List[A]),
      sorted.deduplicate (b :: t)
      = match sorted.deduplicate t with
        | []     => b :: []
        | c :: _ =>
            match (b == c) with
            | true  => sorted.deduplicate t
            | false => b :: sorted.deduplicate t
            end
        end.
Proof.
  intros A E b t.
  ipso (folding1.right.case.recurrence _ _ b t).
Qed.

(* The deduplication of a list that starts with [b] starts with [b]. *)
(* List.Law.sorted.deduplication.head *)
Lemma head
  : \forall {A : \Universe} {E : Comparable A} (b : A) (t : \List[A]),
      \forsome (u : \List[A]), sorted.deduplicate (b :: t) = b :: u.
Proof.
  intros A E b t.
  extro b.
  match t with | | c t' by IH end by List.induction.
  - intro b.
    exists [].
    quod idem est.
  - intro b.
    match (IH c) with | introduction u e end.
    leibniz (deduplication.step b (c :: t')) in |- *.
    leibniz e in |- *.
    match (b == c) with | | end |- bc.
    + let proof cb := symm (modus aequans (Comparable.Law.equality.reflection b c), bc).
      exists u.
      leibniz bc in |- *.
      leibniz cb in |- *.
      quod idem est.
    + exists (c :: u).
      leibniz bc in |- *.
      quod idem est.
Qed.

Module case. (* List.Law.sorted.deduplication.case *)

(* List.Law.sorted.deduplication.case.base *)
Theorem base : \forall {A : \Universe} {E : Comparable A}, sorted.deduplicate (@List.Nil A) = [].
Proof.
  intros A E.
  quod idem est.
Qed.

(* List.Law.sorted.deduplication.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} {E : Comparable A} (a : A) (l : \List[A]),
      sorted.deduplicate (a :: l)
      = match l with
        | []     => a :: []
        | b :: _ =>
            match (a == b) with
            | true  => sorted.deduplicate l
            | false => a :: sorted.deduplicate l
            end
        end.
Proof.
  intros A E a l.
  leibniz (deduplication.step a l) in |- *.
  match l with | | b t end.
  - quod idem est.
  - match (deduplication.head b t) with | introduction u e end.
    leibniz e in |- *.
    quod idem est.
Qed.

End case. (* List.Law.sorted.deduplication.case *)

(* List.Law.sorted.deduplication.membership *)
Theorem membership
  : \forall {A : \Universe} {E : Comparable A} (b : A) (l : \List[A]),
      Proposition.BelongsTo b (sorted.deduplicate l) \Biconditional Proposition.BelongsTo b l.
Proof.
  intros A E b l.
  match l with | Nil | Cons a (l' by IH) end by List.induction.
  - ipso (Biconditional.Law.reflexivity _).
  - match l' with | Nil | Cons c k end.
    + ipso (Biconditional.Law.reflexivity _).
    + leibniz (deduplication.case.recurrence a (c :: k)) in |- *.
      simpl.
      match (a == c) with | true | false end |- e.
      * modus aequans (Comparable.Law.equality.reflection a c), e |- ac.
        divide et impera.
        --
          intro h.
          ipso (_ \disj (modus aequans IH, h)).
        --
          intro h.
          leibniz (membership.case.recurrence b a (c :: k)) in h.
          match h with | ba | inside end.
          ++ ipso (modus aequans IH, ((trans ba, ac) \disj _)).
          ++ ipso (modus aequans IH, inside).
      * divide et impera.
        --
          intro h.
          leibniz (membership.case.recurrence b a (sorted.deduplicate (c :: k))) in h.
          match h with | ba | inside end.
          ++ disj ba, _.
          ++ ipso (_ \disj (modus aequans IH, inside)).
        --
          intro h.
          leibniz (membership.case.recurrence b a (c :: k)) in h.
          match h with | ba | inside end.
          ++ disj ba, _.
          ++ ipso (_ \disj (modus aequans IH, inside)).
Qed.

(* List.Law.sorted.deduplication.sortedness *)
Theorem sortedness
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (l : \List[A]),
      Proposition.Sorted (Closure.Reflexive R) l -> Proposition.Sorted R (sorted.deduplicate l).
Proof.
  intros A E R O l.
  match l with | Nil | Cons a (l' by IH) end by List.induction.
  - ut supra.
  - match l' with | Nil | Cons c k end.
    + intro s.
      ipso (\verum \conj \verum).
    + intro s.
      let proof s0
        : Proposition.All (Closure.Reflexive R a) (c :: k) \Conjunction Proposition.Sorted (Closure.Reflexive R) (c :: k)
        := s.
      match s0 with | al sc end.
      leibniz (deduplication.case.recurrence a (c :: k)) in |- *.
      match (a == c) with | true | false end |- e.
      * leibniz e in |- *.
        ipso (IH sc).
      * leibniz e in |- *.
        modus aequans (Setoid.Decidable.Law.equality.refutation a c), e |- ac.
        lemma held : Proposition.BelongsTo c (c :: k).
        {
          ipso ((Identity.reflexivity c) \disj _).
        }
        let proof below
          : Closure.Reflexive R a c
          := quantification.all.forward.specification al c held.
        lemma above
          : \forall (x : A), Proposition.BelongsTo x (sorted.deduplicate (c :: k)) -> R a x.
        {
          intros x h.
          modus aequans (sorted2.deduplication.membership x (c :: k)), h |- xm.
          let proof ax
            : Closure.Reflexive R a x
            := quantification.all.forward.specification al x xm.
          match ax with | same | less end.
          - leibniz (symm same) in xm.
            leibniz (membership.case.recurrence a c k) in xm.
            match xm with | same' | ak end.
            + ex (ac same') quodlibet.
            + let proof sc0
                : Proposition.All (Closure.Reflexive R c) k \Conjunction Proposition.Sorted (Closure.Reflexive R) k
                := sc.
              match sc0 with | ck _ end.
              let proof above
                : Closure.Reflexive R c a
                := quantification.all.forward.specification ck a ak.
              let proof equal := Closure.Reflexive.Law.antisymmetry a c below above.
              ex (ac equal) quodlibet.
          - ipso less.
        }
        ipso ((quantification.all.backward.specification above) \conj (IH sc)).
Qed.

End deduplication. (* List.Law.sorted.deduplication *)

End sorted2. (* List.Law.sorted *)

Module sorted := sorted1 <+ sorted2. (* List.Law.sorted *)

Module distinct. (* List.Law.distinct *)

Module membership. (* List.Law.distinct.membership *)

(* A value related to [b] is in the same lists as [b], up to [==]. *)
(* List.Law.distinct.membership.respect *)
Theorem respect
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (b : A) (c : A)
        (l : \List[A]),
      R b c -> test.any (\fun (x : A) . b == x) l = test.any (\fun (x : A) . c == x) l.
Proof.
  intros A R D b c l r.
  match l with | Nil | Cons a (l' by IH) end by List.induction.
  - quod idem est.
  - lemma step
      : \forall (d : A),
          test.any (\fun (x : A) . d == x) (a :: l')
          = (d == a) \or test.any (\fun (x : A) . d == x) l'.
    {
      intro d.
      quod idem est.
    }
    leibniz
      -> (step b),
      -> (step c)
      in |- *.
    leibniz
      -> (Setoid.Decidable.Law.equality.respect b c a r),
      -> IH
      in |- *.
    quod idem est.
Qed.

End membership. (* List.Law.distinct.membership *)

Module insertion. (* List.Law.distinct.insertion *)

(* List.Law.distinct.insertion.membership *)
Theorem membership
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (a : A) (b : A)
        (l : \List[A]),
      test.any (\fun (x : A) . b == x) (distinct.insert a l) = true
      \Biconditional R b a \Disjunction test.any (\fun (x : A) . b == x) l = true.
Proof.
  intros A R D a b l.
  unfold distinct.insert in |- *.
  match (test.any (\fun (x : A) . a == x) l) with | true | false end |- h.
  - divide et impera.
    + intro c.
      disj _, c.
    + intro d.
      match d with | r | c end.
      * leibniz (distinct.membership.respect b a l r) in |- *.
        ipso h.
      * ipso c.
  - unfold test.any in |- *.
    let proof o
      := Bool.Law.or.truth.specification (b == a) (test.any (\fun (x : A) . b == x) l).
    let proof r := Setoid.Decidable.reflection b a.
    divide et impera.
    + intro c.
      modus aequans o, c |- d.
      match d with | e | f end.
      * ipso ((modus aequans r, e) \disj _).
      * ipso (_ \disj f).
    + intro d.
      match d with | e | f end.
      * ipso (modus aequans o, ((modus aequans r, e) \disj _)).
      * ipso (modus aequans o, (_ \disj f)).
Qed.

(* List.Law.distinct.insertion.distinctness *)
Theorem distinctness
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (a : A) (l : \List[A]),
      test.distinct l = true -> test.distinct (distinct.insert a l) = true.
Proof.
  intros A R D a l d.
  unfold distinct.insert in |- *.
  match (test.any (\fun (x : A) . a == x) l) with | true | false end |- h.
  - ipso d.
  - lemma step
      : test.distinct (a :: l)
        = (\not (test.any (\fun (x : A) . a == x) l)) \and test.distinct l.
    {
      quod idem est.
    }
    leibniz
      -> step,
      -> h,
      -> d
      in |- *.
    quod idem est.
Qed.

End insertion. (* List.Law.distinct.insertion *)

Module filtering. (* List.Law.distinct.filtering *)

(* List.Law.distinct.filtering.distinctness *)
Theorem distinctness
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (p : A -> \Bool)
        (l : \List[A]),
      test.distinct l = true -> test.distinct (filter p l) = true.
Proof.
  intros A R D p l.
  match l with | Nil | Cons a (l' by IH) end by List.induction.
  - intro d.
    ipso d.
  - intro d.
    let proof d'
      : ((\not (test.any (\fun (b : A) . a == b) l')) \and test.distinct l') = true
      := d.
    modus aequans (Bool.Law.and.truth.specification _ _), d' |- parts.
    match parts with | n dl end.
    match (Bool.Law.dichotomy (p a)) with | e | e end.
    + lemma unfolding : filter p (a :: l') = a :: filter p l'.
      {
        leibniz
          -> (filtering.case.recurrence p a l'),
          -> e
          in |- *.
        quod idem est.
      }
      leibniz unfolding in |- *.
      lemma step
        : test.distinct (a :: filter p l')
          = \not (test.any (\fun (b : A) . a == b) (filter p l'))
            \and test.distinct (filter p l').
      {
        quod idem est.
      }
      leibniz step in |- *.
      lemma absent : test.any (\fun (b : A) . a == b) (filter p l') = false.
      {
        match (test.any (\fun (b : A) . a == b) (filter p l')) with | true | false end |- x.
        - let proof y := filtering.any.monotonicity p _ l' x.
          leibniz y in n.
          ex n quodlibet.
        - quod idem est.
      }
      leibniz
        -> absent,
        -> (IH dl)
        in |- *.
      quod idem est.
    + lemma unfolding : filter p (a :: l') = filter p l'.
      {
        leibniz
          -> (filtering.case.recurrence p a l'),
          -> e
          in |- *.
        quod idem est.
      }
      leibniz unfolding in |- *.
      ipso (IH dl).
Qed.

(* Filtering by a test that gives related values the same answer keeps what passes it. *)
(* List.Law.distinct.filtering.membership *)
Theorem membership
  : \forall {A : \Universe} {R : A -> A -> \Prop} {D : \Setoid.Decidable R} (p : A -> \Bool) (b : A)
      (l : \List[A]),
      (\forall (x : A) (y : A), R x y -> p x = p y) ->
      test.any (\fun (x : A) . b == x) (filter p l) = true
      \Biconditional test.any (\fun (x : A) . b == x) l = true \Conjunction p b = true.
Proof.
  intros A R D p b l respectful.
  match l with | Nil | Cons a (l' by IH) end by List.induction.
  - divide et impera.
    + quod est absurdum.
    + intro h.
      match h with | f _ end.
      ex f quodlibet.
  - let proof o
      := Bool.Law.or.truth.specification (b == a) (test.any (\fun (x : A) . b == x) l').
    let proof r := Setoid.Decidable.reflection b a.
    leibniz (filtering.case.recurrence p a l') in |- *.
    match (p a) with | true | false end |- e.
    + unfold test.any in |- *.
      let proof o'
        := Bool.Law.or.truth.specification (b == a)
            (test.any (\fun (x : A) . b == x) (filter p l')).
      divide et impera.
      * intro h.
        modus aequans o', h |- d.
        match d with | ba | rest end.
        --
          let proof pb := trans (respectful b a (modus aequans r, ba)), e.
          ipso ((modus aequans o, (ba \disj _)) \conj pb).
        --
          modus aequans IH, rest |- both.
          match both with | c pb end.
          ipso ((modus aequans o, (_ \disj c)) \conj pb).
      * intro h.
        match h with | c pb end.
        modus aequans o, c |- d.
        match d with | ba | rest end.
        -- ipso (modus aequans o', (ba \disj _)).
        -- ipso (modus aequans o', (_ \disj (modus aequans IH, (rest \conj pb)))).
    + divide et impera.
      * intro h.
        modus aequans IH, h |- both.
        match both with | c pb end.
        unfold test.any in |- *.
        ipso ((modus aequans o, (_ \disj c)) \conj pb).
      * intro h.
        match h with | c pb end.
        unfold test.any in c.
        modus aequans o, c |- d.
        match d with | ba | rest end.
        --
          let proof same := respectful b a (modus aequans r, ba).
          leibniz
            -> same,
            -> e
            in pb.
          ex pb quodlibet.
        -- ipso (modus aequans IH, (rest \conj pb)).
Qed.

End filtering. (* List.Law.distinct.filtering *)

End distinct. (* List.Law.distinct *)

(* The laws of [range] and of the operations in the module [range], under a
 * noun of their own since [range] names that module.
 *)
Module ranging. (* List.Law.ranging *)

(* The range walks a list as long as it, so its length is that list's. *)
(* The numbers the walk of [range] gathers onto [r], read off the walk that counts up from [n]. *)
(* List.Law.ranging.walk *)
#[local]
Lemma walk
  : \forall (l : \List[\Unit]) (n : \Nat0.Fast) (r : \List[\Nat0.Fast]),
      \pi_2
        (fold.left
          (\fun (s : \Nat0.Fast \Product \List[\Nat0.Fast]) (_ : \Unit) .
            match s with
            | (k \product r) => ((\increment k) \product (k :: r))
            end)
          (n \product r) l)
      = reverse
          ((fix go (l : \List[\Unit]) (n : \Nat0.Fast) : \List[\Nat0.Fast] :=
            match l with
            | []      => []
            | _ :: l' => n :: go l' (\increment n)
            end)
            l n)
        ++ r.
Proof.
  intros l.
  match l with | | u l' by IH end by List.induction.
  - intros n r.
    quod idem est.
  - intros n r.
    lemma shift
      : \forall (x : \List[\Nat0.Fast]) (m : \Nat0.Fast), reverse x ++ m :: r = reverse (m :: x) ++ r.
    { intros x m.
      leibniz (reversing.case.recurrence m x) in |- *.
      leibniz (concatenation.associativity (reverse x) (m :: []) r) in |- *.
      quod idem est. }
    simpl.
    leibniz (IH (\increment n) (n :: r)) in |- *.
    ipso (shift _ _).
Qed.

(* [range start stop] is the walk that counts up from [start] over as many steps as the
 * difference of the two.
 *)
(* List.Law.ranging.ascent *)
#[local]
Lemma ascent
  : \forall (start : \Nat0.Fast) (stop : \Nat0.Fast),
      range start stop
      = (fix go (l : \List[\Unit]) (n : \Nat0.Fast) : \List[\Nat0.Fast] :=
          match l with
          | []      => []
          | _ :: l' => n :: go l' (\increment n)
          end)
          (repeat (Nat0.Fast.sub.saturating stop start) Unit.introduction) start.
Proof.
  intros start stop.
  apply \delta-reduction range to |- *.
  apply \beta-reduction to |- *.
  leibniz
    (ranging.walk (repeat (Nat0.Fast.sub.saturating stop start) Unit.introduction) start [])
    in |- *.
  ipso (trans (congru reverse, (concatenation.right.identity _)), (reversing.involution _)).
Qed.

(* List.Law.ranging.length *)
Theorem length
  : \forall (start : \Nat0.Fast) (stop : \Nat0.Fast),
      \cardinality (range start stop) = Nat0.Fast.sub.saturating stop start.
Proof.
  intros start stop.
  lemma walk
    : \forall (l : \List[\Unit]) (n : \Nat0.Fast),
        \cardinality
          ((fix go (l : \List[\Unit]) (n : \Nat0.Fast) : \List[\Nat0.Fast] :=
            match l with
            | []      => []
            | _ :: l' => n :: go l' (\increment n)
            end)
            l n)
        = \cardinality l.
  {
    intros l.
    match l with | | u l' by IH end by List.induction.
    - intros n.
      quod idem est.
    - intros n.
      leibniz (length.case.recurrence u l') in |- *.
      leibniz (symm (IH (\increment n))) in |- *.
      ipso (length.case.recurrence n _).
  }
  leibniz (ranging.ascent start stop) in |- *.
  leibniz (&walk (repeat (Nat0.Fast.sub.saturating stop start) Unit.introduction) start)
    in |- *.
  let proof facto := repeating.length (Nat0.Fast.sub.saturating stop start) Unit.introduction.
  ipso facto.
Qed.

Module membership. (* List.Law.ranging.membership *)

(* The walk from [n] down [k] elements holds the numbers from [n] up to
 * [n \add k], not reaching it.
 *)
(* List.Law.ranging.membership.specification *)
Theorem specification
  : \forall (start : \Nat0.Fast) (stop : \Nat0.Fast) (i : \Nat0.Fast),
      Proposition.BelongsTo i (range start stop) \Biconditional start <= i \Conjunction i < stop.
Proof.
  intros start stop i.
  lemma next : \forall (m : \Nat0.Fast), m < (\increment m).
  {
    intros m.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    ipso (Nat0.Law.incrementation.order.extensivity _).
  }
  lemma shift : \forall (m : \Nat0.Fast) (k : \Nat0.Fast),
    (\increment m) \add k = m \add (\increment k).
  {
    intros m k.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    let x := m \into \Nat0 in |- *.
    let y := k \into \Nat0 in |- *.
    leibniz
      -> (Nat0.Law.incrementation.specification x),
      -> (Nat0.Law.incrementation.specification y),
      -> (Nat0.Law.addition.associativity 1%n0 x y)
      in |- *.
    ipso (Nat0.Law.addition.left.commutativity 1%n0 x y).
  }
  lemma succession : \forall (m : \Nat0.Fast) (k : \Nat0.Fast), m < k -> (\increment m) <= k.
  {
    intros m k h.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in h |- *.
    let x := m \into \Nat0 in h |- *.
    leibniz
      -> (Nat0.Law.incrementation.specification x),
      -> (Nat0.Law.addition.commutativity 1%n0 x)
      in |- *.
    ipso (Nat0.Law.order.succession _ _ h).
  }
  lemma walk
    : \forall (l : \List[\Unit]) (n : \Nat0.Fast) (j : \Nat0.Fast),
        Proposition.BelongsTo j ((fix go (l : \List[\Unit]) (n : \Nat0.Fast) : \List[\Nat0.Fast] :=
          match l with
          | []      => []
          | _ :: l' => n :: go l' (\increment n)
          end)
          l n)
        \Biconditional n <= j \Conjunction j < n \add \cardinality l.
  {
    intros l.
    match l with | | u l' by IH end by List.induction.
    - intros n j.
      divide et impera.
      + quod est absurdum.
      + intro c.
        match c with | low high end.
        leibniz (length.case.base (A := \Unit)) in high.
        mutatis mutandis (\Nat0.Fast -> \Nat0) in low, high.
        let proof r := Nat0.Law.addition.right.identity (n \into \Nat0).
        leibniz r in high.
        let proof loop := Closure.Reflexive.Law.right.absorption high low.
        ex (Nat0.Law.order.strict.irreflexivity _ loop) quodlibet.
    - intros n j.
      leibniz (length.case.recurrence u l') in |- *.
      divide et impera.
      + intro h.
        match h with | e | m end.
        * leibniz e in |- *.
          lemma above : n < n \add (\increment (\cardinality l')).
          {
            mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
            let x := n \into \Nat0 in |- *.
            let k := (\cardinality l') \into \Nat0 in |- *.
            let proof up := Nat0.Law.addition.order.strict.monotonicity
                              x Nat0.Zero (\increment k)
                                (Nat0.Law.incrementation.order.positivity k).
            leibniz (Nat0.Law.addition.right.identity x) in up.
            ipso up.
          }
          ipso ((Closure.Reflexive.Law.reflexivity n) \conj above).
        * modus aequans (IH (\increment n) j), m |- c.
          match c with | low high end.
          divide et impera.
          --
            let proof facto := Closure.Reflexive.Law.inclusion _ _
              (Closure.Reflexive.Law.right.absorption (next n) low).
            ipso facto.
          --
            leibniz (shift n (\cardinality l')) in high.
            ipso high.
      + intro c.
        match c with | low high end.
        match low with | e | lt end.
        * ipso ((symm e) \disj _).
        * leibniz (symm (shift n (\cardinality l'))) in high.
          ipso
            (_ \disj (modus aequans (IH (\increment n) j), ((succession _ _ lt) \conj high))).
  }
  leibniz (ranging.ascent start stop) in |- *.
  let proof w
    := &walk (repeat (Nat0.Fast.sub.saturating stop start) Unit.introduction) start i.
  let proof count := repeating.length (Nat0.Fast.sub.saturating stop start) Unit.introduction.
  leibniz &count in w.
  match (Closure.Reflexive.Law.totality start stop) with | below | above end.
  - lemma reach : start \add Nat0.Fast.sub.saturating stop start = stop.
    {
      let proof le
        : start <= stop
        := below.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in le |- *.
      ipso (Nat0.Law.subtraction.saturating.specification le).
    }
    leibniz reach in w.
    ipso w.
  - lemma empty : Nat0.Fast.sub.saturating stop start = 0.
    {
      let proof le
        : stop <= start
        := above.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in le |- *.
      ipso (Nat0.Law.subtraction.saturating.truncation le).
    }
    leibniz empty in |- *.
    simpl.
    divide et impera.
    + quod est absurdum.
    + intro c.
      match c with | low high end.
      let proof reached := Closure.Reflexive.Law.transitivity stop start i above low.
      match reached with | e | lt end.
      * leibniz e in high.
        ex (Irreflexive.irreflexivity i high) quodlibet.
      * ex (Order.Partial.Strict.Law.asymmetry i stop high lt) quodlibet.
Qed.

End membership. (* List.Law.ranging.membership *)

Module sum. (* List.Law.ranging.sum *)

Module closed. (* List.Law.ranging.sum.closed *)

(* [sum (range 0 n)] without walking the list: [n \mul (n \sub 1) / 2], with both
 * sides multiplied by two since there is no division. It is stated from [0];
 * another start gives a different sum.
 *)
(* List.Law.ranging.sum.closed.form *)
Theorem form
  : \forall (p : \Nat.Fast),
      2%nat0_fast_decimal \mul sum (range 0 ((\increment p) \into \Nat0.Fast))
      = (p \into \Nat0.Fast) \mul ((\increment p) \into \Nat0.Fast).
Proof.
  intros p.
  lemma arithmetic
    : \forall (x : \Nat0) (f : \Nat0) (k : \Nat0),
        (f \add f \add k = k \mul (((\increment x) \add (\increment x)) \add k)
        -> (x \add f) \add (x \add f) \add (\increment k)
          = (\increment k) \mul ((x \add x) \add (\increment k)))%n0.
  {
    intros x f k h.
    leibniz (Nat0.Law.incrementation.specification x) in h.
    leibniz (Nat0.Law.incrementation.specification k) in |- *.
    lemma inner
      : (((1%n0 \add x) \add (1%n0 \add x)) \add k
        = 1%n0 \add ((x \add x) \add (1%n0 \add k))).
    {
      euclid (((1%n0 \add x) \add (1%n0 \add x)) \add k)
        = (((1%n0 \add 1%n0) \add (x \add x)) \add k)
            per Nat0.Law.addition.interchange 1%n0 x 1%n0 x
        = ((1%n0 \add 1%n0) \add ((x \add x) \add k))
            per Nat0.Law.addition.associativity (1%n0 \add 1%n0)
              (x \add x) k
        = (1%n0 \add (1%n0 \add ((x \add x) \add k)))
            per Nat0.Law.addition.associativity 1%n0 1%n0 ((x \add x) \add k)
        = (1%n0 \add ((x \add x) \add (1%n0 \add k)))
            per Nat0.Law.addition.left.commutativity (x \add x) 1%n0 k.
    }
    leibniz inner in h.
    let e := ((x \add x) \add (1%n0 \add k)) in h |- *.
    leibniz
      -> (Nat0.Law.multiplication.left.distributivity.over.addition k 1%n0 e),
      -> (Nat0.Law.multiplication.right.identity k),
      -> (Nat0.Law.addition.commutativity k (k \mul e))
      in h.
    let proof double := Nat0.Law.addition.right.cancellation h.
    leibniz?
      (Nat0.Law.multiplication.right.distributivity.over.addition e 1%n0 k),
      (Nat0.Law.multiplication.left.identity e),
      double
      in |- *.
    leibniz (Nat0.Law.addition.interchange x f x f) in |- *.
    apply \delta-reduction &e to |- *.
    leibniz
      -> (Nat0.Law.addition.associativity (x \add x) (f \add f) (1%n0 \add k)),
      -> (Nat0.Law.addition.associativity (x \add x) (1%n0 \add k) (f \add f)),
      -> (Nat0.Law.addition.commutativity (f \add f) (1%n0 \add k))
      in |- *.
    quod idem est.
  }
  lemma gauss
    : \forall (l : \List[\Unit]) (n : \Nat0.Fast),
        fold.right (\add) 0
          ((fix go (l : \List[\Unit]) (n : \Nat0.Fast) : \List[\Nat0.Fast] :=
            match l with
            | []      => []
            | _ :: l' => n :: go l' (\increment n)
            end)
            l n)
        \add fold.right (\add) 0
            ((fix go (l : \List[\Unit]) (n : \Nat0.Fast) : \List[\Nat0.Fast] :=
              match l with
              | []      => []
              | _ :: l' => n :: go l' (\increment n)
              end)
              l n)
        \add \cardinality l
        = \cardinality l \mul ((n \add n) \add \cardinality l).
  {
    intros l.
    match l with | | u l' by IH end by List.induction.
    - intros n.
      quod idem est.
    - intros n.
      let proof h := IH (\increment n).
      let t
        := (fix go (l : \List[\Unit]) (n : \Nat0.Fast) : \List[\Nat0.Fast] :=
              match l with
              | []      => []
              | _ :: l' => n :: go l' (\increment n)
              end)
            l' (\increment n)
        in h |- *.
      leibniz
        -> (folding1.right.case.recurrence (\add) 0 n t),
        -> (length.case.recurrence u l')
        in |- *.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in h |- *.
      ipso (arithmetic _ _ _ h).
  }
  lemma twice : \forall (s : \Nat0.Fast), 2%nat0_fast_decimal \mul s = s \add s.
  {
    intros s.
    lemma two : 2%nat0_fast_decimal = 1 \add 1.
    {
      mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
      quod idem est.
    }
    leibniz two in |- *.
    match (Nat0.Fast.Law.multiplication.distributivity.over.addition s 1 1) with | _ right end.
    leibniz right in |- *.
    match (Nat0.Fast.Law.multiplication.identity s) with | left _ end.
    leibniz left in |- *.
    quod idem est.
  }
  lemma cancellation
    : \forall (s : \Nat0.Fast) (q : \Nat.Fast),
        s \add s \add ((\increment q) \into \Nat0.Fast)
          = ((\increment q) \into \Nat0.Fast) \mul ((\increment q) \into \Nat0.Fast)
        -> s \add s = (q \into \Nat0.Fast) \mul ((\increment q) \into \Nat0.Fast).
  {
    intros s q h.
    leibniz (Nat0.Fast.Law.conversion.from.nat.fast.computation (\increment q)) in h |- *.
    leibniz (Nat0.Fast.Law.conversion.from.nat.fast.computation q) in |- *.
    mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in h |- *.
    leibniz (symm (Nat0.Law.conversion.from.nat.computation (Nat.Successor (q \into \Nat))))
      in h |- *.
    leibniz (symm (Nat0.Law.conversion.from.nat.computation (q \into \Nat))) in |- *.
    let y := q \into \Nat \into \Nat0 in |- *.
    let proof i
      : ((Nat.Successor (q \into \Nat)) \into \Nat0 = 1%n0 \add y)
      := Nat0.Law.incrementation.specification y.
    leibniz i in h |- *.
    leibniz
      -> (Nat0.Law.multiplication.right.distributivity.over.addition
              (1%n0 \add y) 1%n0 y),
      -> (Nat0.Law.multiplication.left.identity (1%n0 \add y)),
      -> (Nat0.Law.addition.commutativity (1%n0 \add y)
        (y \mul (1%n0 \add y)))
      in h.
    ipso (Nat0.Law.addition.right.cancellation h).
  }
  lemma whole : Nat0.Fast.sub.saturating ((\increment p) \into \Nat0.Fast) 0
    = ((\increment p) \into \Nat0.Fast).
  {
    leibniz (Nat0.Fast.Law.conversion.from.nat.fast.computation (\increment p)) in |- *.
    mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
    ipso (Nat0.Law.subtraction.saturating.right.identity _).
  }
  let proof up := ranging.ascent 0 ((\increment p) \into \Nat0.Fast).
  leibniz
    -> (sum.catamorphism (range 0 ((\increment p) \into \Nat0.Fast))),
    -> up,
    -> whole
    in |- *.
  let proof g := gauss (repeat ((\increment p) \into \Nat0.Fast) Unit.introduction) 0.
  let proof count := repeating.length ((\increment p) \into \Nat0.Fast) Unit.introduction.
  leibniz &count in g.
  match (Nat0.Fast.Law.addition.identity 0) with | zero _ end.
  match (Nat0.Fast.Law.addition.identity ((\increment p) \into \Nat0.Fast)) with | left _ end.
  leibniz
    -> zero,
    -> left
    in g.
  let proof doubled
    := twice
      (fold.right (\add) 0
        ((fix go (l : \List[\Unit]) (n : \Nat0.Fast) : \List[\Nat0.Fast] :=
          match l with
          | []      => []
          | _ :: l' => n :: go l' (\increment n)
          end)
          (repeat ((\increment p) \into \Nat0.Fast) Unit.introduction) 0)).
  ipso (trans doubled, (cancellation _ _ g)).
Qed.

End closed. (* List.Law.ranging.sum.closed *)

End sum. (* List.Law.ranging.sum *)

Module inclusive. (* List.Law.ranging.inclusive *)

(* List.Law.ranging.inclusive.specification *)
Theorem specification
  : \forall (start : \Nat0.Fast) (stop : \Nat0.Fast),
      range.inclusive start stop = range start (\increment stop).
Proof.
  intros start stop.
  quod idem est.
Qed.

(* List.Law.ranging.inclusive.length *)
Theorem length
  : \forall (start : \Nat0.Fast) (stop : \Nat0.Fast),
      \cardinality (range.inclusive start stop)
      = Nat0.Fast.sub.saturating (\increment stop) start.
Proof.
  intros start stop.
  leibniz (ranging.inclusive.specification start stop) in |- *.
  ipso (ranging.length start (\increment stop)).
Qed.

Module membership. (* List.Law.ranging.inclusive.membership *)

(* List.Law.ranging.inclusive.membership.specification *)
Theorem specification
  : \forall (start : \Nat0.Fast) (stop : \Nat0.Fast) (i : \Nat0.Fast),
      Proposition.BelongsTo i (range.inclusive start stop) \Biconditional start <= i \Conjunction i <= stop.
Proof.
  intros start stop i.
  lemma lower : \forall (m : \Nat0.Fast) (n : \Nat0.Fast), m < (\increment n) -> m <= n.
  {
    intros m n h.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in h |- *.
    let x := n \into \Nat0 in h |- *.
    leibniz
      -> (Nat0.Law.incrementation.specification x),
      -> (Nat0.Law.addition.commutativity 1%n0 x)
      in h.
    let proof facto
      := modus aequans (Nat0.Law.order.discreteness (m \into \Nat0) x), h.
    ipso facto.
  }
  lemma upper : \forall (m : \Nat0.Fast) (n : \Nat0.Fast), m <= n -> m < (\increment n).
  {
    intros m n h.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in h |- *.
    let x := n \into \Nat0 in h |- *.
    leibniz
      -> (Nat0.Law.incrementation.specification x),
      -> (Nat0.Law.addition.commutativity 1%n0 x)
      in |- *.
    let proof facto
      := modus aequans (Nat0.Law.order.discreteness (m \into \Nat0) x), h.
    ipso facto.
  }
  leibniz (ranging.inclusive.specification start stop) in |- *.
  divide et impera.
  - intro h.
    modus aequans (ranging.membership.specification start (\increment stop) i), h |- c.
    match c with | low high end.
    ipso (low \conj (lower _ _ high)).
  - intro c.
    match c with | low high end.
    lemma bounds : start <= i \Conjunction i < (\increment stop).
    {
      ipso (low \conj (upper _ _ high)).
    }
    let proof facto
      := modus aequans (ranging.membership.specification start (\increment stop) i), bounds.
    ipso facto.
Qed.

End membership. (* List.Law.ranging.inclusive.membership *)

End inclusive. (* List.Law.ranging.inclusive *)

End ranging. (* List.Law.ranging *)

Module comparison. (* List.Law.comparison *)

(* [ordering] is the comparison that [sorted.insert], [sort.insertion], [get.maximum] and
 * [get.minimum] take. Both facts below follow from totality alone, and the
 * extrema laws use them where an element is compared with itself or where
 * a [false] answer has to be read the other way round.
 *)

(* List.Law.comparison.reflexivity *)
Lemma reflexivity
  : \forall {A : \Universe} {ordering : A -> A -> \Bool},
      (\forall (a : A) (b : A), ordering a b = true \Disjunction ordering b a = true) ->
      \forall (a : A), ordering a a = true.
Proof.
  intros A ordering total a.
  match (total a a) with | h | h end; ipso h.
Qed.

(* List.Law.comparison.contraposition *)
Lemma contraposition
  : \forall {A : \Universe} {ordering : A -> A -> \Bool},
      (\forall (a : A) (b : A), ordering a b = true \Disjunction ordering b a = true) ->
      \forall {a : A} {b : A}, ordering a b = false -> ordering b a = true.
Proof.
  intros A ordering total a b s.
  symm in s.
  hs (Identity.transitivity s), Bool.Law.distinctness.backward |- n.
  ipso (modus tollendo ponens (total a b), n).
Qed.

End comparison. (* List.Law.comparison *)

Module order. (* List.Law.order *)

Module strict. (* List.Law.order.strict *)

(* List.Law.order.strict.reflection *)
Theorem reflection
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (l : \List[A]) (m : \List[A]),
      precedes l m = true \Biconditional Proposition.Precedes R l m.
Proof.
  intros A E R O l.
  match l with | Nil | Cons a (l' by IH) end by List.induction.
  - intro m.
    match m with | Nil | Cons b m' end.
    + unfold precedes in |- *.
      simpl.
      divide et impera; quod est absurdum.
    + unfold precedes in |- *.
      simpl.
      divide et impera.
      * intro t.
        ipso \verum.
      * intro h.
        quod idem est.
  - intro m.
    match m with | Nil | Cons b m' end.
    + unfold precedes in |- *.
      simpl.
      divide et impera; quod est absurdum.
    + unfold precedes in |- *.
      simpl.
      match (a \precedes_or_equal_to b) with | true | false end |- c.
      * match (b \precedes_or_equal_to a) with | true | false end |- d.
        --
          let proof forth := modus aequans (Ordered.Law.order.reflection a b), c.
          let proof back := modus aequans (Ordered.Law.order.reflection b a), d.
          let proof e := Closure.Reflexive.Law.antisymmetry a b forth back.
          divide et impera.
          ++
            intro t.
            disj _, (e \conj (modus aequans (IH m'), t)).
          ++
            intro h.
            match h : Disjunction with | introduction_left l | introduction_right r end.
            **
              let proof f := modus aequans (Ordered.Law.order.refutation b a), l.
              leibniz d in f.
              ex f quodlibet.
            **
              match r : Conjunction with | introduction _ s end.
              ipso (modus aequans (IH m'), s).
        --
          divide et impera.
          ++
            intro t.
            disj (modus aequans (Ordered.Law.order.refutation b a), d), _.
          ++
            intro h.
            quod idem est.
      * let proof g := modus aequans (Ordered.Law.order.refutation a b), c.
        divide et impera.
        -- quod est absurdum.
        --
          intro h.
          match h : Disjunction with | introduction_left l | introduction_right r end.
          ++ ex (Ordered.irreflexivity a (Ordered.transitivity a b a l g)) quodlibet.
          ++
            match r : Conjunction with | introduction e _ end.
            leibniz e in g.
            ex (Ordered.irreflexivity b g) quodlibet.
Qed.

(* List.Law.order.strict.irreflexivity *)
Theorem irreflexivity
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (l : \List[A]),
      \neg (Proposition.Precedes R l l).
Proof.
  intros A E R O l.
  match l with | Nil | Cons a (l' by IH) end by List.induction.
  - intro h.
    simpl h.
    ex h quodlibet.
  - intro h.
    simpl h.
    match h : Disjunction with | introduction_left l | introduction_right r end.
    + ex (Ordered.irreflexivity a l) quodlibet.
    + match r : Conjunction with | introduction _ s end.
      ex (IH s) quodlibet.
Qed.

(* List.Law.order.strict.transitivity *)
Theorem transitivity
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (l : \List[A]) (m : \List[A]) (n : \List[A]),
      Proposition.Precedes R l m -> Proposition.Precedes R m n -> Proposition.Precedes R l n.
Proof.
  intros A E R O l.
  match l with | Nil | Cons a (l' by IH) end by List.induction.
  - intros m n h1 h2.
    match m with | Nil | Cons b m' end;
      match n with | Nil | Cons c n' end;
      simpl h1, h2 |- *;
      try [ipso \verum | quod est absurdum].
  - intros m n h1 h2.
    match m with | Nil | Cons b m' end;
      match n with | Nil | Cons c n' end;
      simpl h1, h2 |- *;
      try? [quod est absurdum].
    match h1 : Disjunction with | introduction_left l1 | introduction_right r1 end;
      match h2 : Disjunction with | introduction_left l2 | introduction_right r2 end.
    + disj (Ordered.transitivity a b c l1 l2), _.
    + match r2 : Conjunction with | introduction e23 _ end.
      leibniz e23 in l1.
      disj l1, _.
    + match r1 : Conjunction with | introduction e12 _ end.
      leibniz (symm e12) in l2.
      disj l2, _.
    + match r1 : Conjunction with | introduction e12 s12 end.
      match r2 : Conjunction with | introduction e23 s23 end.
      disj _, ((trans e12, e23) \conj (IH m' n' s12 s23)).
Qed.

(* List.Law.order.strict.trichotomy *)
Theorem trichotomy
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (l : \List[A]) (m : \List[A]),
      Proposition.Precedes R l m \Disjunction l = m \Disjunction Proposition.Precedes R m l.
Proof.
  intros A E R O l.
  match l with | Nil | Cons a (l' by IH) end by List.induction.
  - intro m.
    match m with | Nil | Cons b m' end.
    + ipso (_ \disj ((refl (@List.Nil A)) \disj _)).
    + disj \verum, _.
  - intro m.
    match m with | Nil | Cons b m' end.
    + ipso (_ \disj (_ \disj \verum)).
    + match (Ordered.trichotomy a b) : Disjunction with
      | introduction_left l | introduction_right rest
      end.
      * disj (l \disj _), _.
      * match rest : Disjunction with | introduction_left e | introduction_right g end.
        --
          leibniz e in |- *.
          match (IH m') : Disjunction with
          | introduction_left l | introduction_right rest'
          end.
          ++ disj (_ \disj ((refl b) \conj l)), _.
          ++
            match rest' : Disjunction with | introduction_left e' | introduction_right g' end.
            **
              leibniz e' in |- *.
              ipso (_ \disj ((refl (b :: m')) \disj _)).
            ** ipso (_ \disj (_ \disj (_ \disj ((refl b) \conj g')))).
        -- ipso (_ \disj (_ \disj (g \disj _))).
Qed.

Module under. (* List.Law.order.strict.under *)

(* No list precedes itself under a total [ordering]. *)
(* List.Law.order.strict.under.irreflexivity *)
Theorem irreflexivity
  : \forall {A : \Universe} {ordering : A -> A -> \Bool},
      (\forall (a : A) (b : A), ordering a b = true \Disjunction ordering b a = true) ->
      \forall (l : \List[A]), precedes.under ordering l l = false.
Proof.
  intros A ordering total l.
  match l with | Nil | Cons a (l' by IH) end by List.induction; try? [quod idem est].
  lemma same : ordering a a = true.
  { match (total a a) : Disjunction with | introduction_left h | introduction_right h end; ipso h. }
  simpl.
  leibniz same in |- *.
  ipso IH.
Qed.

(* List.Law.order.strict.under.transitivity *)
Theorem transitivity
  : \forall {A : \Universe} {ordering : A -> A -> \Bool},
      (\forall (a : A) (b : A) (c : A),
        ordering a b = true -> ordering b c = true -> ordering a c = true) ->
      \forall (l : \List[A]) (m : \List[A]) (n : \List[A]),
        precedes.under ordering l m = true -> precedes.under ordering m n = true
        -> precedes.under ordering l n = true.
Proof.
  intros A ordering transitive l.
  match l with | Nil | Cons a (l' by IH) end by List.induction.
  - intros m n p q.
    match m with | Nil | Cons b m' end.
    + ex p quodlibet.
    + match n with | Nil | Cons c n' end.
      * ex q quodlibet.
      * quod idem est.
  - intros m n p q.
    match m with | Nil | Cons b m' end.
    + ex p quodlibet.
    + match n with | Nil | Cons c n' end.
      * ex q quodlibet.
      * simpl p.
        simpl q.
        simpl.
        match (ordering a b) with | true | false end |- ab; try? [ex p quodlibet].
        match (ordering b c) with | true | false end |- bc; try? [ex q quodlibet].
        leibniz (transitive a b c ab bc) in |- *.
        match (ordering c a) with | true | false end |- ca; try? [quod idem est].
        leibniz (transitive b c a bc ca) in p.
        leibniz (transitive c a b ca ab) in q.
        ipso (IH m' n' p q).
Qed.

End under. (* List.Law.order.strict.under *)

End strict. (* List.Law.order.strict *)

End order. (* List.Law.order *)

Module getting2. (* List.Law.getting *)

Module maximum. (* List.Law.getting.maximum *)

Module under. (* List.Law.getting.maximum.under *)

Module case. (* List.Law.getting.maximum.under.case *)

(* List.Law.getting.maximum.under.case.base *)
Theorem base : \forall {A : \Universe} (ordering : A -> A -> \Bool), get.maximum.under ordering [] = None.
Proof.
  intros A ordering.
  quod idem est.
Qed.

(* List.Law.getting.maximum.under.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (a : A) (l : \List[A]),
      get.maximum.under ordering (a :: l)
      = match get.maximum.under ordering l with
        | None   => Some a
        | Some m =>
            match ordering a m with
            | true  => Some m
            | false => Some a
            end
        end.
Proof.
  intros A ordering a l.
  ipso (folding1.right.case.recurrence _ _ a l).
Qed.

End case. (* List.Law.getting.maximum.under.case *)

Module absence. (* List.Law.getting.maximum.under.absence *)

(* List.Law.getting.maximum.under.absence.specification *)
Lemma specification
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (l : \List[A]),
      get.maximum.under ordering l = None \Biconditional l = [].
Proof.
  intros A ordering l.
  divide et impera.
  - intro e.
    match l with | | a l' end; try? [quod idem est].
    leibniz (getting2.maximum.under.case.recurrence ordering a l') in e.
    match (get.maximum.under ordering l') with | | m end; try? [quod est absurdum].
    match (ordering a m) with end; ex e quodlibet.
  - intro e.
    leibniz e in |- *.
    quod idem est.
Qed.

End absence. (* List.Law.getting.maximum.under.absence *)

(* List.Law.getting.maximum.under.bound *)
Theorem bound
  : \forall {A : \Universe} {ordering : A -> A -> \Bool},
      (\forall (a : A) (b : A), ordering a b = true \Disjunction ordering b a = true) ->
      (\forall (a : A) (b : A) (c : A),
        ordering a b = true -> ordering b c = true -> ordering a c = true) ->
      \forall {l : \List[A]} {m : A},
        get.maximum.under ordering l = Some m -> Proposition.All (\fun (a : A) . ordering a m = true) l.
Proof.
  intros A ordering total transitive l.
  match l with | | a l' by IH end by List.induction.
  - quod est absurdum.
  - intros m e.
    leibniz (getting2.maximum.under.case.recurrence ordering a l') in e.
    match (get.maximum.under ordering l') with | | m' end |- r.
    + modus aequans (getting2.maximum.under.absence.specification ordering l'), r |- en.
      let proof e' := Option.Law.some.injectivity e.
      leibniz en in |- *.
      leibniz (symm e') in |- *.
      simpl.
      divide et impera.
      * ipso (comparison.reflexivity total a).
      * ipso \verum.
    + match (ordering a m') with end |- s.
      * let proof e' := Option.Law.some.injectivity e.
        leibniz (symm e') in |- *.
        simpl.
        divide et impera.
        -- ipso s.
        -- ipso (IH m' (refl (Some m'))).
      * let proof e' := Option.Law.some.injectivity e.
        leibniz (symm e') in |- *.
        simpl.
        let proof ha := comparison.contraposition total s.
        divide et impera.
        -- ipso (comparison.reflexivity total a).
        --
          let proof facto := quantification.all.monotonicity
            (\fun (x : A) (h : ordering x m' = true) . transitive x m' a h ha)
            (IH m' (refl (Some m'))).
          ipso facto.
Qed.

(* List.Law.getting.maximum.under.membership *)
Theorem membership
  : \forall {A : \Universe} {ordering : A -> A -> \Bool} {l : \List[A]} {m : A},
      get.maximum.under ordering l = Some m -> Proposition.BelongsTo m l.
Proof.
  intros A ordering l.
  match l with | | a l' by IH end by List.induction.
  - quod est absurdum.
  - intros m e.
    leibniz (getting2.maximum.under.case.recurrence ordering a l') in e.
    match (get.maximum.under ordering l') with | | m' end |- r.
    + let proof e' := Option.Law.some.injectivity e.
      ipso ((symm e') \disj _).
    + match (ordering a m') with end |- s.
      * let proof e' := Option.Law.some.injectivity e.
        leibniz (symm e') in |- *.
        ipso (_ \disj (IH m' (refl (Some m')))).
      * let proof e' := Option.Law.some.injectivity e.
        ipso ((symm e') \disj _).
Qed.

End under. (* List.Law.getting.maximum.under *)

Module absence. (* List.Law.getting.maximum.absence *)

(* List.Law.getting.maximum.absence.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (l : \List[A]),
      get.maximum l = None \Biconditional l = [].
Proof.
  intros A E R O l.
  ipso (getting2.maximum.under.absence.specification (\precedes_or_equal_to) l).
Qed.

End absence. (* List.Law.getting.maximum.absence *)

(* List.Law.getting.maximum.bound *)
Theorem bound
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      {l : \List[A]} {m : A},
      get.maximum l = Some m -> Proposition.All (\fun (a : A) . (a \precedes_or_equal_to m) = true) l.
Proof.
  intros A E R O l m e.
  ipso (getting2.maximum.under.bound Ordered.Law.order.totality Ordered.Law.order.transitivity e).
Qed.

(* List.Law.getting.maximum.membership *)
Theorem membership
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      {l : \List[A]} {m : A},
      get.maximum l = Some m -> Proposition.BelongsTo m l.
Proof.
  intros A E R O l m e.
  ipso (getting2.maximum.under.membership e).
Qed.

End maximum. (* List.Law.getting.maximum *)

Module minimum. (* List.Law.getting.minimum *)

Module under. (* List.Law.getting.minimum.under *)

Module case. (* List.Law.getting.minimum.under.case *)

(* List.Law.getting.minimum.under.case.base *)
Theorem base : \forall {A : \Universe} (ordering : A -> A -> \Bool), get.minimum.under ordering [] = None.
Proof.
  intros A ordering.
  quod idem est.
Qed.

(* List.Law.getting.minimum.under.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (a : A) (l : \List[A]),
      get.minimum.under ordering (a :: l)
      = match get.minimum.under ordering l with
        | None   => Some a
        | Some m =>
            match ordering a m with
            | true  => Some a
            | false => Some m
            end
        end.
Proof.
  intros A ordering a l.
  ipso (folding1.right.case.recurrence _ _ a l).
Qed.

End case. (* List.Law.getting.minimum.under.case *)

Module absence. (* List.Law.getting.minimum.under.absence *)

(* List.Law.getting.minimum.under.absence.specification *)
Lemma specification
  : \forall {A : \Universe} (ordering : A -> A -> \Bool) (l : \List[A]),
      get.minimum.under ordering l = None \Biconditional l = [].
Proof.
  intros A ordering l.
  divide et impera.
  - intro e.
    match l with | | a l' end; try? [quod idem est].
    leibniz (getting2.minimum.under.case.recurrence ordering a l') in e.
    match (get.minimum.under ordering l') with | | m end; try? [quod est absurdum].
    match (ordering a m) with end; ex e quodlibet.
  - intro e.
    leibniz e in |- *.
    quod idem est.
Qed.

End absence. (* List.Law.getting.minimum.under.absence *)

(* List.Law.getting.minimum.under.bound *)
Theorem bound
  : \forall {A : \Universe} {ordering : A -> A -> \Bool},
      (\forall (a : A) (b : A), ordering a b = true \Disjunction ordering b a = true) ->
      (\forall (a : A) (b : A) (c : A),
        ordering a b = true -> ordering b c = true -> ordering a c = true) ->
      \forall {l : \List[A]} {m : A},
        get.minimum.under ordering l = Some m -> Proposition.All (\fun (a : A) . ordering m a = true) l.
Proof.
  intros A ordering total transitive l.
  match l with | | a l' by IH end by List.induction.
  - quod est absurdum.
  - intros m e.
    leibniz (getting2.minimum.under.case.recurrence ordering a l') in e.
    match (get.minimum.under ordering l') with | | m' end |- r.
    + modus aequans (getting2.minimum.under.absence.specification ordering l'), r |- en.
      let proof e' := Option.Law.some.injectivity e.
      leibniz en in |- *.
      leibniz (symm e') in |- *.
      simpl.
      divide et impera.
      * ipso (comparison.reflexivity total a).
      * ipso \verum.
    + match (ordering a m') with end |- s.
      * let proof e' := Option.Law.some.injectivity e.
        leibniz (symm e') in |- *.
        simpl.
        divide et impera.
        -- ipso (comparison.reflexivity total a).
        --
          let proof facto := quantification.all.monotonicity
            (\fun (x : A) (h : ordering m' x = true) . transitive a m' x s h)
            (IH m' (refl (Some m'))).
          ipso facto.
      * let proof e' := Option.Law.some.injectivity e.
        leibniz (symm e') in |- *.
        simpl.
        divide et impera.
        -- ipso (comparison.contraposition total s).
        -- ipso (IH m' (refl (Some m'))).
Qed.

(* List.Law.getting.minimum.under.membership *)
Theorem membership
  : \forall {A : \Universe} {ordering : A -> A -> \Bool} {l : \List[A]} {m : A},
      get.minimum.under ordering l = Some m -> Proposition.BelongsTo m l.
Proof.
  intros A ordering l.
  match l with | | a l' by IH end by List.induction.
  - quod est absurdum.
  - intros m e.
    leibniz (getting2.minimum.under.case.recurrence ordering a l') in e.
    match (get.minimum.under ordering l') with | | m' end |- r.
    + let proof e' := Option.Law.some.injectivity e.
      ipso ((symm e') \disj _).
    + match (ordering a m') with end |- s.
      * let proof e' := Option.Law.some.injectivity e.
        ipso ((symm e') \disj _).
      * let proof e' := Option.Law.some.injectivity e.
        leibniz (symm e') in |- *.
        ipso (_ \disj (IH m' (refl (Some m')))).
Qed.

End under. (* List.Law.getting.minimum.under *)

Module absence. (* List.Law.getting.minimum.absence *)

(* List.Law.getting.minimum.absence.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (l : \List[A]),
      get.minimum l = None \Biconditional l = [].
Proof.
  intros A E R O l.
  ipso (getting2.minimum.under.absence.specification (\precedes_or_equal_to) l).
Qed.

End absence. (* List.Law.getting.minimum.absence *)

(* List.Law.getting.minimum.bound *)
Theorem bound
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      {l : \List[A]} {m : A},
      get.minimum l = Some m -> Proposition.All (\fun (a : A) . (m \precedes_or_equal_to a) = true) l.
Proof.
  intros A E R O l m e.
  ipso (getting2.minimum.under.bound Ordered.Law.order.totality Ordered.Law.order.transitivity e).
Qed.

(* List.Law.getting.minimum.membership *)
Theorem membership
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      {l : \List[A]} {m : A},
      get.minimum l = Some m -> Proposition.BelongsTo m l.
Proof.
  intros A E R O l m e.
  ipso (getting2.minimum.under.membership e).
Qed.

End minimum. (* List.Law.getting.minimum *)

End getting2. (* List.Law.getting *)

Module getting := getting1 <+ getting2. (* List.Law.getting *)

Module conversion. (* List.Law.conversion *)

Module option. (* List.Law.conversion.option *)

(* List.Law.conversion.option.membership *)
Theorem membership
  : \forall {A : \Universe} (o : Option A) (a : A),
      Proposition.BelongsTo a (o \into \List[A]) \Biconditional o = Some a.
Proof.
  intros A o a.
  match o with | | b end.
  - divide et impera.
    + quod est absurdum.
    + intro e.
      ex e quodlibet.
  - divide et impera.
    + intro h.
      match h with | e | f end; try? [quod est absurdum].
      leibniz e in |- *.
      quod idem est.
    + intro e.
      lemma same : a = b.
      {
        let proof s
          : b = a
          := Option.Law.some.injectivity e.
        leibniz s in |- *.
        quod idem est.
      }
      disj same, _.
Qed.

End option. (* List.Law.conversion.option *)

End conversion. (* List.Law.conversion *)

Module collecting. (* List.Law.collecting *)

(* The loop of [collect] puts the elements it walks, last first, before [acc]. *)
(* List.Law.collecting.loop *)
#[local]
Lemma loop
  : \forall {S : \Universe} {A : \Universe} {I : Iterator S A} (s : S) (acc : \List[A]),
      Iterator.fold (\swap (::)) acc s
      = Iterator.fold (\swap (::)) [] s ++ acc.
Proof.
  intros S A I s.
  lemma step
    : Induction.Step
        (\fun (x' : S) (x : S) .
          \forsome (a : A), Iterator.curr x = Some a \Conjunction Iterator.next x = x')
        (\fun (x : S) .
          \forall (acc : \List[A]),
            Iterator.fold (\swap (::)) acc x
            = Iterator.fold (\swap (::)) [] x ++ acc).
  {
    unfold Induction.Step in |- *.
    intros x recurse acc.
    match (Iterator.curr x) with | | a end |- e.
    - leibniz
        -> (Iterator.Law.folding.case.base (\swap (::)) acc x e),
        -> (Iterator.Law.folding.case.base (\swap (::)) [] x e)
        in |- *.
      quod idem est.
    - leibniz
        -> (Iterator.Law.folding.case.recurrence (\swap (::)) acc x a e),
        -> (Iterator.Law.folding.case.recurrence (\swap (::)) [] x a e)
        in |- *.
      let proof r
        := recurse (Iterator.next x)
            (Exists.introduction a ((refl (Some a)) \conj (refl (Iterator.next x)))).
      leibniz
        -> (r ((\swap (::)) acc a)),
        -> (r ((\swap (::)) [] a))
        in |- *.
      ipso
        (symm
          (concatenation.associativity
            (Iterator.fold (\swap (::)) [] (Iterator.next x)) (a :: []) acc)).
  }
  ipso (WF.recursion (W := Iterator.wf) step s).
Qed.

(* List.Law.collecting.exhaustion *)
Theorem exhaustion
  : \forall {S : \Universe} {A : \Universe} {I : Iterator S A} (s : S),
      Iterator.curr s = None -> collect s = [].
Proof.
  intros S A I s e.
  unfold collect in |- *.
  leibniz
    (Iterator.Law.folding.case.base (\swap (::)) [] s e)
    in |- *.
  quod idem est.
Qed.

(* List.Law.collecting.recurrence *)
Theorem recurrence
  : \forall {S : \Universe} {A : \Universe} {I : Iterator S A} (s : S) (a : A),
      Iterator.curr s = Some a ->
      collect s = a :: collect (Iterator.next s).
Proof.
  intros S A I s a e.
  unfold collect in |- *.
  leibniz
    -> (Iterator.Law.folding.case.recurrence (\swap (::)) [] s a e),
    -> (collecting.loop (Iterator.next s) ((\swap (::)) [] a)),
    -> (reversing.antidistributivity.over.concatenation
          (Iterator.fold (\swap (::)) [] (Iterator.next s))
          ((\swap (::)) [] a))
    in |- *.
  quod idem est.
Qed.

(* List.Law.collecting.folding *)
Theorem folding
  : \forall {S : \Universe} {A : \Universe} {I : Iterator S A} {B : \Universe} (f : B -> A -> B)
        (z : B) (s : S),
      Iterator.fold f z s = fold.left f z (collect s).
Proof.
  intros S A I B f z s.
  lemma step
    : Induction.Step
        (\fun (x' : S) (x : S) .
          \forsome (a : A), Iterator.curr x = Some a \Conjunction Iterator.next x = x')
        (\fun (x : S) .
          \forall (y : B), Iterator.fold f y x = fold.left f y (collect x)).
  {
    unfold Induction.Step in |- *.
    intros x recurse y.
    match (Iterator.curr x) with | | a end |- e.
    - leibniz
        -> (Iterator.Law.folding.case.base f y x e),
        -> (collecting.exhaustion x e)
        in |- *.
      quod idem est.
    - leibniz
        -> (Iterator.Law.folding.case.recurrence f y x a e),
        -> (collecting.recurrence x a e)
        in |- *.
      simpl.
      let proof facto
        := recurse (Iterator.next x)
            (Exists.introduction a ((refl (Some a)) \conj (refl (Iterator.next x)))) (f y a).
      ipso facto.
  }
  ipso (WF.recursion (W := Iterator.wf) step s z).
Qed.

(* List.Law.collecting.identity *)
Theorem identity
  : \forall {A : \Universe} (l : \List[A]), collect (I := iterator) l = l.
Proof.
  intros A l.
  match l with | | a l' by IH end by List.induction.
  - ipso (collecting.exhaustion (I := iterator) [] (Identity.reflexivity None)).
  - let proof step
      : collect (I := iterator) (a :: l') = a :: collect (I := iterator) l'
      := collecting.recurrence (I := iterator) (a :: l') a (Identity.reflexivity (Some a)).
    leibniz step in |- *.
    leibniz IH in |- *.
    quod idem est.
Qed.

Module fuel. (* List.Law.collecting.fuel *)

(* List.Law.collecting.fuel.sufficiency *)
Theorem sufficiency
  : \forall {S : \Universe} {A : \Universe} {I : Iterator S A} {B : \Universe}
      (fuel : \Nat.Fast) (f : B -> A -> B) (z : B) (s : S),
      \cardinality (collect s) < (fuel \into \Nat0.Fast) ->
      Iterator.fold.avec.fuel fuel f z s = ((Iterator.fold f z s) \product None).
Proof.
  intros S A I B fuel f z s h.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in h.
  lemma step
    : \forall (x : S) (a : A),
        Iterator.curr x = Some a ->
        (\cardinality (collect x)) \into \Nat0
        = (1%n0 \add ((\cardinality (collect (Iterator.next x))) \into \Nat0)).
  {
    intros x a e.
    leibniz
      -> (collecting.recurrence x a e),
      -> (length.case.recurrence a (collect (Iterator.next x)))
      in |- *.
    leibniz (symm (Nat0.Law.incrementation.specification
                  (((\cardinality (collect (Iterator.next x))) \into \Nat0)))) in |- *.
    let proof facto
      := Nat0.Fast.Law.conversion.incrementation (\cardinality (collect (Iterator.next x))).
    ipso facto.
  }
  lemma doubling
    : \forall (b : \Nat.Fast),
        Nat.Fast.AppendZero b \into \Nat \into \Nat0
        = ((b \into \Nat \into \Nat0) \add (b \into \Nat \into \Nat0)).
  {
    intros b.
    let proof c
      : (Nat.Fast.AppendZero b) \into \Nat
        = Nat.append.bit false (b \into \Nat)
      := Nat.Fast.Law.conversion.appending false b.
    leibniz c in |- *.
    quod idem est.
  }
  lemma succession
    : \forall (b : \Nat.Fast),
        Nat.Fast.AppendOne b \into \Nat \into \Nat0
        = (1%n0
            \add ((b \into \Nat \into \Nat0)
              \add (b \into \Nat \into \Nat0))).
  {
    intros b.
    let proof c
      : (Nat.Fast.AppendOne b) \into \Nat
        = Nat.append.bit true (b \into \Nat)
      := Nat.Fast.Law.conversion.appending true b.
    leibniz c in |- *.
    quod idem est.
  }
  lemma consumption
    : \forall (n : \Nat.Fast) (y : B) (x : S) (y' : B) (x' : S),
        Iterator.fold.avec.fuel n f y x = (y' \product (Some x')) ->
        ((n \into \Nat \into \Nat0)
          \add ((\cardinality (collect x')) \into \Nat0))
        = (\cardinality (collect x)) \into \Nat0.
  {
    intros n.
    match n with | Unity | AppendZero (b by IH) | AppendOne (b by IH) end by Nat.Fast.induction.
    - intros y x y' x' e.
      simpl e.
      match (Iterator.curr x) with | | a end |- en.
      + congru \pi_2, e |- e'.
        ex e' quodlibet.
      + congru \pi_2, e |- e'.
        simpl e'.
        let proof same := Option.Law.some.injectivity e'.
        leibniz (symm same) in |- *.
        leibniz (step x a en) in |- *.
        quod idem est.
    - intros y x y' x' e.
      simpl e.
      match (Iterator.fold.avec.fuel b f y x) with | y1 o end |- e1.
      match o with | | x1 end.
      + congru \pi_2, e |- e'.
        ex e' quodlibet.
      + let proof h1 := IH y x y1 x1 e1.
        let proof h2 := IH y1 x1 y' x' e.
        euclid ((Nat.Fast.AppendZero b \into \Nat \into \Nat0)
                \add ((\cardinality (collect x')) \into \Nat0))
          = ((b \into \Nat \into \Nat0) \add (b \into \Nat \into \Nat0)
                \add ((\cardinality (collect x')) \into \Nat0))
              per doubling b
          = ((b \into \Nat \into \Nat0) \add ((b \into \Nat \into \Nat0)
                \add ((\cardinality (collect x')) \into \Nat0)))
              per Nat0.Law.addition.associativity
                    (b \into \Nat \into \Nat0)
                    (b \into \Nat \into \Nat0)
                    (((\cardinality (collect x')) \into \Nat0))
          = ((b \into \Nat \into \Nat0)
                \add ((\cardinality (collect x1)) \into \Nat0))
              per h2
          = ((\cardinality (collect x)) \into \Nat0)   per h1.
    - intros y x y' x' e.
      simpl e.
      match (Iterator.curr x) with | | a end |- en.
      + congru \pi_2, e |- e'.
        ex e' quodlibet.
      + match (Iterator.fold.avec.fuel b f (f y a) (Iterator.next x)) with | y1 o end |- e1.
        match o with | | x1 end.
        * congru \pi_2, e |- e'.
          ex e' quodlibet.
        * let proof h1 := IH (f y a) (Iterator.next x) y1 x1 e1.
          let proof h2 := IH y1 x1 y' x' e.
          euclid ((Nat.Fast.AppendOne b \into \Nat \into \Nat0)
                  \add ((\cardinality (collect x')) \into \Nat0))
            = (1%n0
                  \add ((b \into \Nat \into \Nat0)
                    \add (b \into \Nat \into \Nat0))
                  \add ((\cardinality (collect x')) \into \Nat0))
                per succession b
            = (1%n0
                  \add ((b \into \Nat \into \Nat0)
                    \add (b \into \Nat \into \Nat0)
                  \add ((\cardinality (collect x')) \into \Nat0)))
                per Nat0.Law.addition.associativity
                      1%n0
                      ((b \into \Nat \into \Nat0)
                        \add (b \into \Nat \into \Nat0))
                      (((\cardinality (collect x')) \into \Nat0))
            = (1%n0
                  \add ((b \into \Nat \into \Nat0)
                    \add ((b \into \Nat \into \Nat0)
                  \add ((\cardinality (collect x')) \into \Nat0))))
                per Nat0.Law.addition.associativity
                      (b \into \Nat \into \Nat0)
                      (b \into \Nat \into \Nat0)
                      (((\cardinality (collect x')) \into \Nat0))
            = (1%n0 \add ((b \into \Nat \into \Nat0)
                  \add ((\cardinality (collect x1)) \into \Nat0)))
                per h2
            = (1%n0
              \add ((\cardinality (collect (Iterator.next x))) \into \Nat0))
                per h1
            = ((\cardinality (collect x)) \into \Nat0)
                per step x a en.
  }
  lemma main
    : \forall (n : \Nat.Fast) (y : B) (x : S),
        ((\cardinality (collect x)) \into \Nat0
          < n \into \Nat \into \Nat0)%n0 ->
        Iterator.fold.avec.fuel n f y x = ((Iterator.fold f y x) \product None).
  {
    intros n.
    match n with | Unity | AppendZero (b by IH) | AppendOne (b by IH) end by Nat.Fast.induction.
    - intros y x hx.
      simpl.
      match (Iterator.curr x) with | | a end |- en.
      + leibniz (Iterator.Law.folding.case.base f y x en) in |- *.
        quod idem est.
      + leibniz (step x a en) in hx.
        let proof below
          := Nat0.Law.addition.order.strict.cancellation
                1%n0
                ((\cardinality (collect (Iterator.next x))) \into \Nat0)
                0%n0
                hx.
        apply \delta-reduction ( _ < _ )%n0 to below.
        apply \beta-reduction to below.
        match below with | k e end.
        match (((\cardinality (collect (Iterator.next x))) \into \Nat0)) with | | q end;
          ex e quodlibet.
    - intros y x hx.
      simpl.
      leibniz (doubling b) in hx.
      match (Iterator.fold.avec.fuel b f y x) with | y1 o end |- e1.
      let proof r := Iterator.Law.folding.fuel.resumption b f y x.
      leibniz e1 in r.
      match o with | | x1 end.
      + leibniz r in |- *.
        quod idem est.
      + let proof c := consumption b y x y1 x1 e1.
        leibniz (symm c) in hx.
        let proof below
          := Nat0.Law.addition.order.strict.cancellation
                (b \into \Nat \into \Nat0)
                ((\cardinality (collect x1)) \into \Nat0)
                (b \into \Nat \into \Nat0)
                hx.
        leibniz r in |- *.
        ipso (IH y1 x1 below).
    - intros y x hx.
      simpl.
      match (Iterator.curr x) with | | a end |- en.
      + leibniz (Iterator.Law.folding.case.base f y x en) in |- *.
        quod idem est.
      + leibniz
          -> (succession b),
          -> (step x a en)
          in hx.
        let proof hx0
          := Nat0.Law.addition.order.strict.cancellation
                1%n0
                ((\cardinality (collect (Iterator.next x))) \into \Nat0)
                ((b \into \Nat \into \Nat0) \add (b \into \Nat \into \Nat0))
                hx.
        leibniz (Iterator.Law.folding.case.recurrence f y x a en) in |- *.
        match (Iterator.fold.avec.fuel b f (f y a) (Iterator.next x)) with | y1 o end |- e1.
        let proof r := Iterator.Law.folding.fuel.resumption b f (f y a) (Iterator.next x).
        leibniz e1 in r.
        match o with | | x1 end.
        * leibniz r in |- *.
          quod idem est.
        * let proof c := consumption b (f y a) (Iterator.next x) y1 x1 e1.
          leibniz (symm c) in hx0.
          let proof below
            := Nat0.Law.addition.order.strict.cancellation
                  (b \into \Nat \into \Nat0)
                  ((\cardinality (collect x1)) \into \Nat0)
                  (b \into \Nat \into \Nat0)
                  hx0.
          leibniz r in |- *.
          ipso (IH y1 x1 below).
  }
  ipso (main fuel z s h).
Qed.

End fuel. (* List.Law.collecting.fuel *)

End collecting. (* List.Law.collecting *)

Module iteration. (* List.Law.iteration *)

(* List.Law.iteration.specification *)
Theorem specification
  : \forall {A : \Universe} (l : \List[A]), collect (Iterable.seed l) = l.
Proof.
  intros A l.
  ipso (collecting.identity l).
Qed.

End iteration. (* List.Law.iteration *)

Module equality. (* List.Law.equality *)

Module local. (* List.Law.equality.local *)

(* [tester] has to decide equality only for the elements of [l]. *)
(* List.Law.equality.local.reflection *)
Theorem reflection
  : \forall {A : \Universe} (tester : A -> A -> \Bool) (l : \List[A]),
      Proposition.All (\fun (a : A) . \forall (b : A), tester a b = true \Biconditional a = b) l ->
      \forall (m : \List[A]), equal_to tester l m = true \Biconditional l = m.
Proof.
  intros A tester l.
  match l with | | a l' by IH end by List.induction.
  - intros all m.
    match m with | | b m' end.
    + apply \delta-reduction equal_to to |- *.
      apply \beta-reduction to |- *.
      apply \iota-reduction to |- *.
      divide et impera; intro e; quod idem est.
    + apply \delta-reduction equal_to to |- *.
      apply \beta-reduction to |- *.
      apply \iota-reduction to |- *.
      divide et impera; intro e; ex e quodlibet.
  - intros all m.
    simpl all.
    match all with | head rest end.
    match m with | | b m' end.
    + apply \delta-reduction equal_to to |- *.
      apply \beta-reduction to |- *.
      apply \iota-reduction to |- *.
      divide et impera; intro e; ex e quodlibet.
    + simpl.
      let proof first := &head b.
      let proof others := IH rest m'.
      match (tester a b) with | | end.
      * let proof ab := modus aequans first, (Identity.reflexivity true).
        divide et impera.
        --
          intro e.
          let proof lm := modus aequans others, e.
          leibniz
            -> ab,
            -> lm
            in |- *.
          quod idem est.
        --
          intro e.
          match (cons.injectivity e) with | _ lm end.
          ipso (modus aequans others, lm).
      * divide et impera.
        --
          quod est absurdum.
        --
          intro e.
          match (cons.injectivity e) with | ab _ end.
          let proof t := modus aequans first, ab.
          ex t quodlibet.
Qed.

End local. (* List.Law.equality.local *)

(* List.Law.equality.reflection *)
Theorem reflection
  : \forall {A : \Universe} {C : Comparable A} (l : \List[A]) (m : \List[A]),
      equal_to (==) l m = true \Biconditional l = m.
Proof.
  intros A C l m.
  lemma all : Proposition.All (\fun (a : A) . \forall (b : A), (a == b) = true \Biconditional a = b) l.
  {
    let proof facto
      := quantification.all.backward.specification
          (\fun (a : A) (c : Proposition.BelongsTo a l) . Setoid.Decidable.reflection a).
    ipso facto.
  }
  ipso (equality.local.reflection (==) l all m).
Qed.

End equality. (* List.Law.equality *)

Module folding3. (* List.Law.folding *)

Module left. (* List.Law.folding.left *)

Module map. (* List.Law.folding.left.map *)

Module case. (* List.Law.folding.left.map.case *)

(* List.Law.folding.left.map.case.base *)
Theorem base
  : \forall {A : \Universe} {B : \Universe} (plus : B -> B -> B) (zero : B) (g : A -> B),
      fold.left.map plus zero g [] = zero.
Proof.
  intros A B plus zero g.
  quod idem est.
Qed.

(* List.Law.folding.left.map.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} {B : \Universe} (plus : B -> B -> B) (zero : B) {M : Monoid plus zero}
      (g : A -> B) (a : A) (l : \List[A]),
      fold.left.map plus zero g (a :: l) = plus (g a) (fold.left.map plus zero g l).
Proof.
  intros A B plus zero M g a l.
  let proof dual
    : \forall (k : \List[A]),
        fold.left.map plus zero g k = fold.right (plus \compose g) zero k
    := folding2.duality plus zero g.
  let proof step
    : fold.right (plus \compose g) zero (a :: l)
      = plus (g a) (fold.right (plus \compose g) zero l)
    := folding1.right.case.recurrence (plus \compose g) zero a l.
  leibniz
    -> (dual (a :: l)),
    -> (dual l)
    in |- *.
  ipso step.
Qed.

End case. (* List.Law.folding.left.map.case *)

(* List.Law.folding.left.map.folding *)
Theorem folding
  : \forall {A : \Universe} {B : \Universe} {plus : B -> B -> B} {zero : B} {M : Monoid plus zero}
      (g : A -> B) (l : \List[A]) (b : B),
      fold.left (\fun (acc : B) (a : A) . plus acc (g a)) b l = plus b (fold.left.map plus zero g l).
Proof.
  intros A B plus zero M g l.
  match l with | | a l' by IH end by List.induction.
  - intro b.
    simpl.
    match (Monoid.identity b) with | _ r end.
    ipso r.
  - intro b.
    simpl.
    leibniz
      -> (IH (plus b (g a))),
      -> (folding3.left.map.case.recurrence plus zero g a l')
      in |- *.
    ipso (Associative.associativity b (g a) (fold.left.map plus zero g l')).
Qed.

(* List.Law.folding.left.map.vanishing *)
Theorem vanishing
  : \forall {A : \Universe} {B : \Universe} {plus : B -> B -> B} {zero : B} {M : Monoid plus zero}
      (l : \List[A]),
      fold.left.map plus zero ((\left) zero) l = zero.
Proof.
  intros A B plus zero M l.
  match l with | | a l' by IH end by List.induction; try? [quod idem est].
  leibniz (folding3.left.map.case.recurrence plus zero ((\left) zero) a l') in |- *.
  leibniz IH in |- *.
  match (Monoid.identity zero) with | z _ end.
  ipso z.
Qed.

(* List.Law.folding.left.map.concatenation *)
Theorem concatenation
  : \forall {A : \Universe} {B : \Universe} {plus : B -> B -> B} {zero : B} {M : Monoid plus zero}
      (g : A -> B) (l1 : \List[A]) (l2 : \List[A]),
      fold.left.map plus zero g (l1 ++ l2)
      = plus (fold.left.map plus zero g l1) (fold.left.map plus zero g l2).
Proof.
  intros A B plus zero M g l1 l2.
  match l1 with | | a l' by IH end by List.induction.
  - match (Monoid.identity (fold.left.map plus zero g l2)) with | z _ end.
    ipso z.
  - leibniz
      -> (concatenation.case.recurrence a l' l2),
      -> (folding3.left.map.case.recurrence plus zero g a (l' ++ l2)),
      -> (folding3.left.map.case.recurrence plus zero g a l')
      in |- *.
    leibniz IH in |- *.
    let proof facto
      := Associative.associativity
          (g a) (fold.left.map plus zero g l') (fold.left.map plus zero g l2).
    ipso facto.
Qed.

(* List.Law.folding.left.map.additivity *)
Theorem additivity
  : \forall {A : \Universe} {B : \Universe} {plus : B -> B -> B} {zero : B}
        {M : Monoid.Abelian plus zero}
      (g1 : A -> B) (g2 : A -> B) (l : \List[A]),
      fold.left.map plus zero (\fun (a : A) . plus (g1 a) (g2 a)) l
      = plus (fold.left.map plus zero g1 l) (fold.left.map plus zero g2 l).
Proof.
  intros A B plus zero M g1 g2 l.
  match l with | | a l' by IH end by List.induction.
  - match (Monoid.identity zero) with | z _ end.
    ipso z.
  - leibniz
      -> (folding3.left.map.case.recurrence plus zero (\fun (a : A) . plus (g1 a) (g2 a)) a l'),
      -> (folding3.left.map.case.recurrence plus zero g1 a l'),
      -> (folding3.left.map.case.recurrence plus zero g2 a l')
      in |- *.
    leibniz IH in |- *.
    let proof facto
      := Commutative.Law.interchange
          (g1 a) (g2 a) (fold.left.map plus zero g1 l') (fold.left.map plus zero g2 l').
    ipso facto.
Qed.

Module homogeneity. (* List.Law.folding.left.map.homogeneity *)

(* List.Law.folding.left.map.homogeneity.left *)
Theorem left
  : \forall {A : \Universe} {B : \Universe} {plus : B -> B -> B} {zero : B} {times : B -> B -> B}
        {one : B}
      {S : Semi.Ring plus zero times one} (c : B) (g : A -> B) (l : \List[A]),
      fold.left.map plus zero (times c \compose g) l = times c (fold.left.map plus zero g l).
Proof.
  intros A B plus zero times one S c g l.
  match l with | | a l' by IH end by List.induction.
  - match (Annihilative.annihilativity c) with | _ r end.
    ipso r.
  - leibniz
      -> (folding3.left.map.case.recurrence plus zero (times c \compose g) a l'),
      -> (folding3.left.map.case.recurrence plus zero g a l')
      in |- *.
    leibniz IH in |- *.
    match (Distributive.distributivity c (g a) (fold.left.map plus zero g l')) with | d _ end.
    ipso d.
Qed.

(* List.Law.folding.left.map.homogeneity.right *)
Theorem right
  : \forall {A : \Universe} {B : \Universe} {plus : B -> B -> B} {zero : B} {times : B -> B -> B}
        {one : B}
      {S : Semi.Ring plus zero times one} (c : B) (g : A -> B) (l : \List[A]),
      fold.left.map plus zero (\fun (a : A) . times (g a) c) l = times (fold.left.map plus zero g l) c.
Proof.
  intros A B plus zero times one S c g l.
  match l with | | a l' by IH end by List.induction.
  - match (Annihilative.annihilativity c) with | b _ end.
    ipso b.
  - leibniz
      -> (folding3.left.map.case.recurrence plus zero (\fun (a : A) . times (g a) c) a l'),
      -> (folding3.left.map.case.recurrence plus zero g a l')
      in |- *.
    leibniz IH in |- *.
    match (Distributive.distributivity c (g a) (fold.left.map plus zero g l')) with | _ d end.
    ipso d.
Qed.

End homogeneity. (* List.Law.folding.left.map.homogeneity *)

(* List.Law.folding.left.map.extensionality *)
Theorem extensionality
  : \forall {A : \Universe} {B : \Universe} (plus : B -> B -> B) (zero : B) (g1 : A -> B) (g2 : A -> B)
      (l : \List[A]),
      (\forall (a : A), Proposition.BelongsTo a l -> g1 a = g2 a) ->
      fold.left.map plus zero g1 l = fold.left.map plus zero g2 l.
Proof.
  intros A B plus zero g1 g2 l.
  apply \delta-reduction fold.left.map to |- *.
  apply \beta-reduction to |- *.
  extro zero.
  match l with | | a l' by IH end by List.induction.
  - intros b h.
    quod idem est.
  - intros b h.
    lemma ca : Proposition.BelongsTo a (a :: l').
    {
      ipso ((Identity.reflexivity a) \disj _).
    }
    lemma h' : \forall (a' : A), Proposition.BelongsTo a' l' -> g1 a' = g2 a'.
    {
      intros a' c.
      lemma c' : Proposition.BelongsTo a' (a :: l').
      {
        disj _, c.
      }
      ipso (h a' c').
    }
    simpl.
    leibniz (h a ca) in |- *.
    ipso (IH (plus b (g2 a)) h').
Qed.

(* List.Law.folding.left.map.interchange *)
Theorem interchange
  : \forall {A : \Universe} {B : \Universe} {C : \Universe} {plus : C -> C -> C} {zero : C}
      {M : Monoid.Abelian plus zero} (f : A -> B -> C) (l1 : \List[A]) (l2 : \List[B]),
      fold.left.map plus zero (\fun (a : A) . fold.left.map plus zero (\fun (b : B) . f a b) l2) l1
      = fold.left.map plus zero (\fun (b : B) . fold.left.map plus zero (\fun (a : A) . f a b) l1) l2.
Proof.
  intros A B C plus zero M f l1 l2.
  match l1 with | | a l' by IH end by List.induction.
  - ipso (folding3.left.map.vanishing l2).
  - lemma inner
      : fold.left.map plus zero
          (\fun (b : B) . fold.left.map plus zero (\fun (a0 : A) . f a0 b) (a :: l')) l2
        = fold.left.map plus zero
            (\fun (b : B) . plus (f a b) (fold.left.map plus zero (\fun (a0 : A) . f a0 b) l'))
            l2.
    { ipso
        (folding3.left.map.extensionality plus zero _ _ l2
          (\fun (b : B) (_ : Proposition.BelongsTo b l2) .
            folding3.left.map.case.recurrence plus zero (\fun (a0 : A) . f a0 b) a l')). }
    leibniz
      -> inner,
      -> (folding3.left.map.case.recurrence plus zero (\fun (a : A) . fold.left.map plus zero (\fun (b : B) . f a b) l2) a l')
      in |- *.
    leibniz IH in |- *.
    let proof facto
      := Identity.symmetry
          (folding3.left.map.additivity
            (\fun (b : B) . f a b)
            (\fun (b : B) . fold.left.map plus zero (\fun (a0 : A) . f a0 b) l') l2).
    ipso facto.
Qed.

(* List.Law.folding.left.map.homomorphism *)
Theorem homomorphism
  : \forall {A : \Universe} {B : \Universe} {C : \Universe} (plus : B -> B -> B) (zero : B)
      (plus' : C -> C -> C) (zero' : C) (f : B -> C) (g : A -> B) (l : \List[A]),
      (\forall (b : B) (b' : B), f (plus b b') = plus' (f b) (f b')) \Conjunction f zero = zero' ->
      f (fold.left.map plus zero g l) = fold.left.map plus' zero' (f \compose g) l.
Proof.
  intros A B C plus zero plus' zero' f g l h.
  match h with | hp hz end.
  lemma general
    : \forall (k : \List[A]) (b : B),
        f (fold.left (\fun (acc : B) (a : A) . plus acc (g a)) b k)
        = fold.left (\fun (acc : C) (a : A) . plus' acc ((f \compose g) a)) (f b) k.
  {
    intro k.
    match k with | | a k' by IH end by List.induction.
    - intro b.
      quod idem est.
    - intro b.
      let proof facto := IH (plus b (g a)).
      leibniz (hp b (g a)) in facto.
      ipso facto.
  }
  let proof facto := general l zero.
  leibniz hz in facto.
  ipso facto.
Qed.

(* List.Law.folding.left.map.mapping *)
Theorem mapping
  : \forall {A : \Universe} {B : \Universe} {C : \Universe} (plus : C -> C -> C) (zero : C)
        (g : B -> C)
      (phi : A -> B) (l : \List[A]),
      fold.left.map plus zero g (phi \map l) = fold.left.map plus zero (g \compose phi) l.
Proof.
  intros A B C plus zero g phi l.
  apply \delta-reduction fold.left.map to |- *.
  apply \beta-reduction to |- *.
  extro zero.
  match l with | | a l' by IH end by List.induction.
  - intro c.
    quod idem est.
  - intro c.
    leibniz (mapping.case.recurrence phi a l') in |- *.
    ipso (IH (plus c (g (phi a)))).
Qed.

(* List.Law.folding.left.map.rejection *)
Theorem rejection
  : \forall {A : \Universe} {B : \Universe} {plus : B -> B -> B} {zero : B} {M : Monoid plus zero}
      (t : A -> \Bool) (g : A -> B) (l : \List[A]),
      (\forall (a : A), Proposition.BelongsTo a l -> t a = false) ->
      fold.left.map plus zero (\fun (a : A) . Support.iverson zero (g a) (t a)) l = zero.
Proof.
  intros A B plus zero M t g l h.
  lemma same
    : \forall (a : A), Proposition.BelongsTo a l ->
        Support.iverson zero (g a) (t a) = ((\left) zero) a.
  {
    intros a c.
    leibniz (h a c) in |- *.
    quod idem est.
  }
  let proof facto
    := Identity.transitivity
        (folding3.left.map.extensionality plus zero
          (\fun (a : A) . Support.iverson zero (g a) (t a)) ((\left) zero) l same)
        (folding3.left.map.vanishing l).
  ipso facto.
Qed.

(* Of a list sorted strictly by [key], [t] picks the one element whose key is
 * [u].
 *)
(* List.Law.folding.left.map.selection *)
Theorem selection
  : \forall {A : \Universe} {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} {B : \Universe} {plus : B -> B -> B} {zero : B} {M : Monoid plus zero}
      (key : A -> K) (u : K) (t : A -> \Bool) (g : A -> B) (l : \List[A]) (y : A),
      (\forall (x : A), t x = true \Biconditional key x = u) ->
      Proposition.Sorted (\fun (x1 : A) (x2 : A) . R (key x1) (key x2)) l ->
      Proposition.BelongsTo y l -> key y = u ->
      fold.left.map plus zero (\fun (x : A) . Support.iverson zero (g x) (t x)) l = g y.
Proof.
  intros A K E R O B plus zero M key u t g l y ht.
  match l with | | x l' by IH end by List.induction.
  - quod est absurdum.
  - intros s c e.
    simpl s.
    match s with | ax sl end.
    leibniz
      (folding3.left.map.case.recurrence plus zero (\fun (x : A) . Support.iverson zero (g x) (t x)) x l')
      in |- *.
    apply \beta-reduction to |- *.
    leibniz (membership.case.recurrence y x l') in c.
    match c with | yx | yl end.
    + leibniz yx in e.
      leibniz yx in |- *.
      let proof tx := modus aequans (ht x), e.
      leibniz tx in |- *.
      lemma rest : \forall (z : A), Proposition.BelongsTo z l' -> t z = false.
      {
        intros z cz.
        let proof az := quantification.all.forward.specification ax z cz.
        match (t z) with | | end |- d; try? [quod idem est].
        let proof kz := modus aequans (ht z), d.
        let proof lz
          : R (key x) (key z)
          := az.
        leibniz
          -> e,
          -> kz
          in lz.
        ex (Ordered.irreflexivity u lz) quodlibet.
      }
      leibniz (folding3.left.map.rejection t g l' rest) in |- *.
      match (Monoid.identity (g x)) with | _ r end.
      ipso r.
    + let proof ay := quantification.all.forward.specification ax y yl.
      lemma tx : t x = false.
      {
        match (t x) with | | end |- d; try? [quod idem est].
        let proof kx := modus aequans (ht x), d.
        let proof ly
          : R (key x) (key y)
          := ay.
        leibniz
          -> kx,
          -> e
          in ly.
        ex (Ordered.irreflexivity u ly) quodlibet.
      }
      leibniz
        -> tx,
        -> (IH sl yl e)
        in |- *.
      match (Monoid.identity (g y)) with | z _ end.
      ipso z.
Qed.

(* List.Law.folding.left.map.catamorphism *)
Theorem catamorphism
  : \forall {A : \Universe} {B : \Universe} (plus : B -> B -> B) (zero : B) {M : Monoid plus zero}
      (g : A -> B) (l : \List[A]),
      fold.left.map plus zero g l = fold.right (plus \compose g) zero l.
Proof.
  intros A B plus zero M g l.
  ipso (folding2.duality plus zero g l).
Qed.

(* [sum] and [product] are [fold.left.map] of the elements themselves, under [\add] and under
 * [\mul], so the laws above hold of both.
 *)
Module specialization. (* List.Law.folding.left.map.specialization *)

(* List.Law.folding.left.map.specialization.sum *)
Theorem sum
  : \forall {A : \Universe} {I : Add A A A} {zero : A} {M : Monoid (\add) zero} (l : \List[A]),
      fold.left.map (\add) zero (\identity) l = List.sum l.
Proof.
  intros A I zero M l.
  quod idem est.
Qed.

(* List.Law.folding.left.map.specialization.product *)
Theorem product
  : \forall {A : \Universe} {I : Mul A A A} {one : A} {M : Monoid (\mul) one} (l : \List[A]),
      fold.left.map (\mul) one (\identity) l = List.product l.
Proof.
  intros A I one M l.
  quod idem est.
Qed.

End specialization. (* List.Law.folding.left.map.specialization *)

End map. (* List.Law.folding.left.map *)

End left. (* List.Law.folding.left *)

End folding3. (* List.Law.folding *)

Module folding. (* List.Law.folding *)

Module left. (* List.Law.folding.left *)

Include folding1.left.
Include folding3.left.

End left. (* List.Law.folding.left *)

Module right. (* List.Law.folding.right *)

Include folding1.right.

End right. (* List.Law.folding.right *)

Include folding2.

End folding. (* List.Law.folding *)

End Law6. (* List.Law *)
Import Law6.

Module Law := Law1 <+ Law2 <+ Law3 <+ Law4 <+ Law5 <+ Law6. (* List.Law *)

(* A list tells its values apart when its elements do. *)
#[export]
Instance List_comparable
  : \forall {A : \Universe} {C : Comparable A}, Comparable \List[A] :=
  \fun (A : \Universe) (C : Comparable A) .
    ({| Setoid.Decidable.equal_to := equal_to (==)
      ; Setoid.Decidable.reflection := List.Law.equality.reflection |}).

#[export]
Instance List_hash
  : \forall {A : \Universe} {X : Hash A}, Hash \List[A] :=
  \fun (A : \Universe) (X : Hash A) .
    ({| Hash.absorb :=
      \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb Hash.absorb |}).

(* A list is ordered lexicographically when its elements are ordered. *)
#[export]
Instance List_ordered
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      Ordered (Proposition.Precedes R) :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Ordered.precedes      := precedes
      ; Ordered.reflection    := List.Law.order.strict.reflection
      ; Ordered.irreflexivity := List.Law.order.strict.irreflexivity
      ; Ordered.transitivity  := List.Law.order.strict.transitivity
      ; Ordered.trichotomy    := List.Law.order.strict.trichotomy |}).

End List. (* List *)

#[export]
Abbreviation List := List.T.

#[export]
Existing Instance List.Option_into_list.
#[export]
Existing Instance List.List_comparable.

#[export]
Existing Instance List.List_hash.

#[export]
Existing Instance List.List_ordered.

#[export]
Existing Instance List.List_membership.

#[export]
Existing Instance List.List_iterable.

#[export]
Existing Instance List.List_sized.

#[export]
Existing Instance List.List_functor.

#[export]
Existing Instance List.List_applicative.

#[export]
Existing Instance List.List_monad.

#[export]
Existing Instance List.List_emptiable.

(* Only the notations are exported, not the constructors: [ [] ] and [::] are
 * the spellings a file that imports this one wants, while [Nil] and [Cons]
 * are the names a second container would collide with.
 *)
Export (notations) List.

(* The plugin behind [String Notation] finds the list type by this name and
 * builds a list by constructor position, so [Nil] stays the first
 * constructor and [Cons] the second.
 *)
#[global]
Register List as core.list.type.

