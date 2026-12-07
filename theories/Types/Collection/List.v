(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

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
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Container.
From Principia Require Import Types.Typeclass.Iterable.
From Principia Require Import Types.Typeclass.Iterator.
From Principia Require Import Types.Typeclass.Monad.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Sized.

Local Unset Elimination Schemes.

Module List. (* List *)

(* A list is empty, or one element in front of a list. [A] is a parameter:
 * every element has the one type.
 *)
(* List.T *)
Inductive T (A : Type) : Type :=
  | Nil  : T A
  | Cons : A -> T A -> T A.

Arguments Nil  {A}.
Arguments Cons {A} & a l.

Abbreviation List := T.

(* The token is [ [] ] as one piece; [ [ ] ] with a space is not it. *)
Notation "[]" := Nil
  : principia_list_scope.

(* [a :: l] puts one element in front; with [ [] ] it spells a list out:
 * [ a :: b :: [] ].
 *)
Notation "a :: l" := (Cons a l)
  : principia_list_scope.

Local Open Scope principia_list_scope.

(* The eliminator that [match ... per] takes, written out. *)
(* List.induction *)
Definition induction
  : forall (A : Type) (P : List A -> Prop),
      P Nil ->
      (forall (a : A) (l : List A), P l -> P (Cons a l)) ->
      forall (l : List A), P l
  := fun (A : Type) (P : List A -> Prop)
      (base : P Nil)
      (step : forall (a : A) (l : List A), P l -> P (Cons a l)) .
      fix go (l : List A) : P l :=
        match l with
        | Nil       => base
        | Cons a l' => step a l' (go l')
        end.

(* [+] and [*] below are [Nat0.Fast]'s; the uses of [Nat0] and [Nat] keep their
 * prefix or delimiter.
 *)
Local Open Scope principia_nat0_fast_scope.

Local Open Scope principia_bool_scope.

Local Open Scope principia_product_scope.

(* Recursion is on the first list: [concat Nil l2] is [l2], and each [Cons]
 * of [l1] is put back in front of the result.
 *)
(* List.concat *)
(* [forall {A : Type}, List A -> List A -> List A] *)
Fixpoint concat {A : Type} (l1 : List A) (l2 : List A) : List A :=
  match l1 with
  | []       => l2
  | a :: l1' => a :: concat l1' l2
  end.

Notation "l1 ++ l2" := (concat l1 l2)
  : principia_list_scope.

(* The other end from [Cons]: [append l a] puts [a] after everything in
 * [l]. Concatenation with a one-element list rather than a recursion of
 * its own, so [appending.specification] holds by reflexivity and every
 * law of [concat] carries over by unfolding.
 *)
(* List.append *)
(* [forall {A : Type}, List A -> A -> List A] *)
Definition append := fun {A : Type} (l : List A) (a : A) . l ++ (a :: []).

(* List.length *)
(* [forall {A : Type}, List A -> Nat0.Fast] *)
Fixpoint length {A : Type} (l : List A) : Nat0.Fast :=
  match l with
  | []      => Nat0.Fast.Zero
  | _ :: l' => ++ length l'
  end.

(* [map] applies [f] to every element and keeps the shape. *)
(* List.map *)
(* [forall {A : Type} {B : Type}, (A -> B) -> List A -> List B] *)
Fixpoint map {A : Type} {B : Type} (f : A -> B) (l : List A) : List B :=
  match l with
  | []      => []
  | a :: l' => f a :: map f l'
  end.

(* Each element handed to [f], and the lists [f] gives joined in order. *)
(* List.bind *)
(* [forall {A : Type} {B : Type}, List A -> (A -> List B) -> List B] *)
Fixpoint bind {A : Type} {B : Type} (l : List A) (f : A -> List B) : List B :=
  match l with
  | []      => []
  | a :: l' => f a ++ bind l' f
  end.

(* [reverse] moves each element to the end of the reversed rest. Quadratic,
 * and the simplest shape for the proofs below; [reverse.fast] is the linear
 * version, proved to agree with it.
 *)
(* List.reverse *)
(* [forall {A : Type}, List A -> List A] *)
Fixpoint reverse {A : Type} (l : List A) : List A :=
  match l with
  | []      => []
  | a :: l' => append (reverse l') a
  end.

Module fold. (* List.fold *)

(* [fold.right f z] replaces every [Cons] by [f] and the final [Nil] by [z],
 * working from the right: [Cons a (Cons b Nil)] becomes [f a (f b z)].
 *)
(* List.fold.right *)
(* [forall {A : Type} {B : Type}, (A -> B -> B) -> B -> List A -> B] *)
Fixpoint right {A : Type} {B : Type} (f : A -> B -> B) (z : B) (l : List A) : B :=
  match l with
  | []      => z
  | a :: l' => f a (right f z l')
  end.

(* [fold.left f z] works from the left, the accumulator first: [Cons a (Cons
 * b Nil)] becomes [f (f z a) b].
 *)
(* List.fold.left *)
(* [forall {A : Type} {B : Type}, (B -> A -> B) -> B -> List A -> B] *)
Fixpoint left {A : Type} {B : Type} (f : B -> A -> B) (z : B) (l : List A) : B :=
  match l with
  | []      => z
  | a :: l' => left f (f z a) l'
  end.

End fold. (* List.fold *)

Module reverse. (* List.reverse *)

(* Each element is put in front of an accumulator, so one pass suffices. *)
(* List.reverse.fast *)
(* [forall {A : Type}, List A -> List A] *)
Definition fast := fun {A : Type} (l : List A) .
  fold.left (fun (r : List A) (a : A) . a :: r) [] l.

End reverse. (* List.reverse *)

(* Membership, defined by recursion into [Prop]: [Contains a Nil] computes
 * to [Falsum] and [Contains a (Cons b l)] to [a = b \/ Contains a l], so
 * [simpl] exposes the cases and every proof below is a case analysis.
 *)
(* List.Contains *)
(* [forall {A : Type}, A -> List A -> Prop] *)
Fixpoint Contains {A : Type} (a : A) (l : List A) : Prop :=
  match l with
  | []      => Falsum
  | b :: l' => a = b \/ Contains a l'
  end.

(* The laws below write membership with the notations of [Container], so the
 * instance stands here rather than with the others.
 *)
Instance List_container
  : forall {A : Type}, Container (List A) A :=
  fun (A : Type) . ({| Container.Contains := @Contains A |}).

Local Open Scope principia_container_scope.

(* [filter p] keeps the elements [p] answers [true] on, in their order. *)
(* List.filter *)
(* [forall {A : Type}, (A -> Bool) -> List A -> List A] *)
Fixpoint filter {A : Type} (p : A -> Bool) (l : List A) : List A :=
  match l with
  | []      => []
  | a :: l' =>
      match p a with
      | true  => a :: filter p l'
      | false => filter p l'
      end
  end.

(* [All P] holds when every element satisfies [P], [Any P] when some
 * element does. Both recurse into [Prop] as [Contains] does: [Nil] gives
 * the neutral proposition, [Cons] a conjunction or a disjunction.
 *)

(* List.All *)
(* [forall {A : Type}, (A -> Prop) -> List A -> Prop] *)
Fixpoint All {A : Type} (P : A -> Prop) (l : List A) : Prop :=
  match l with
  | []      => Verum
  | a :: l' => P a /\ All P l'
  end.

(* List.Any *)
(* [forall {A : Type}, (A -> Prop) -> List A -> Prop] *)
Fixpoint Any {A : Type} (P : A -> Prop) (l : List A) : Prop :=
  match l with
  | []      => Falsum
  | a :: l' => P a \/ Any P l'
  end.

(* List.head *)
(* [forall {A : Type}, List A -> Option A] *)
Definition head := fun {A : Type} (l : List A) .
  match l with
  | []     => None
  | a :: _ => Some a
  end.

(* List.tail *)
(* [forall {A : Type}, List A -> Option (List A)] *)
Definition tail := fun {A : Type} (l : List A) .
  match l with
  | []      => None
  | _ :: l' => Some l'
  end.

(* List.last *)
(* [forall {A : Type}, List A -> Option A] *)
Definition last := fun {A : Type} (l : List A) . head (reverse.fast l).

(* List.initial *)
(* [forall {A : Type}, List A -> Option (List A)] *)
Definition initial := fun {A : Type} (l : List A) .
  Option.map reverse.fast (tail (reverse.fast l)).

(* [head] and [tail] in one answer: [None] on the empty list, else the
 * first element paired with the rest.
 *)
(* List.pop *)
(* [forall {A : Type}, List A -> Option (A * List A)] *)
Definition pop := fun {A : Type} (l : List A) .
  match l return Option (A * List A) with
  | []      => None
  | a :: l' => Some (a, l')
  end.

(* The well-foundedness of the walk by [pop]: each [pop] leaves a shorter list, and
 * [Nat0.Fast]'s [<] is well founded. It ends in [Defined] so that a walk computes.
 *)
(* List.wf *)
Theorem wf
  : forall {A : Type},
      WF (fun (l' : List A) (l : List A) . forsome (a : A), pop l = Some (a, l')).
Proof.
  intros A.
  lemma decrease
    : forall (l' : List &A) (l : List &A),
        (forsome (a : &A), pop l = Some (a, l')) -> (length l' < length l)%nat0_fast.
  {
    intros l' l h.
    match &h with | a e end.
    match &l with | | b m end.
    - ex &e quodlibet.
    - simpl pop in &e.
      let proof same := Option.some.injectivity &e.
      congru pi_2, &same |- later.
      simpl in &later.
      leibniz <- &later in |- *.
      simpl length in |- *.
      mutatis mutandis in |- *.
      ipso (Nat0.incrementation.order.extensivity _).
  }
  lemma reach
    : forall (b : Nat0.Fast),
        Accessible (<)%nat0_fast b ->
        forall (l : List &A),
          (length l < b)%nat0_fast ->
          Accessible
            (fun (l' : List &A) (l : List &A) . forsome (a : &A), pop l = Some (a, l'))
            l.
  {
    lemma descent
      : Induction.Step (<)%nat0_fast
          (fun (b : Nat0.Fast) .
            forall (l : List &A),
              (length l < b)%nat0_fast ->
              Accessible
                (fun (l' : List &A) (l : List &A) . forsome (a : &A), pop l = Some (a, l'))
                l).
    {
      intros b recurse l r.
      let proof facto := Accessible.introduction
        (fun (y : List A) (h : forsome (a : A), pop l = Some (a, y)) .
          recurse (length l) r y (decrease y l h)).
      ipso facto.
    }
    intros b a.
    ipso (Accessible.recursion &descent &b &a).
  }
  ipso {| WF.accessibility :=
            fun (l : List A) .
              Accessible.introduction
                (fun (y : List A) (h : forsome (a : A), pop l = Some (a, y)) .
                  reach (length l) (WF.accessibility (length l)) y (decrease y l h)) |}.
Defined.

(* The walk by [pop] as an iterator. A [Definition], not an instance, so that a state of
 * type [List A] iterates only where an [Iterable] instance names it.
 *)
(* List.iterator *)
(* [forall {A : Type}, Iterator (List A) A] *)
Definition iterator := fun {A : Type} .
  ({| Iterator.next := @pop A ; Iterator.wf := @wf A |} : Iterator (List A) A).

(* List.zip *)
(* [forall {A : Type} {B : Type}, List A -> List B -> List (A * B)] *)
Fixpoint zip {A : Type} {B : Type} (l1 : List A) (l2 : List B)
  : List (A * B) :=
  match l1, l2 with
  | a :: l1', b :: l2' => (a, b) :: zip l1' l2'
  | [], []             => []
  | [], _ :: _         => []
  | _ :: _, []         => []
  end.

Module zip. (* List.zip *)

(* [f] applied to the elements of [l1] and [l2] in step, the first of each,
 * then the second, and so on; it stops with the shorter list, as [zip].
 *)
(* List.zip.with' *)
(* [forall {A : Type} {B : Type} {C : Type}, (A -> B -> C) -> List A -> List B -> List C] *)
Fixpoint with' {A : Type} {B : Type} {C : Type} (f : A -> B -> C) (l1 : List A) (l2 : List B)
  : List C :=
  match l1, l2 with
  | a :: l1', b :: l2' => f a b :: with' f l1' l2'
  | [], _              => []
  | _ :: _, []         => []
  end.

End zip. (* List.zip *)

(* The two projections mapped over the list, so the laws of [map] carry
 * over.
 *)
(* List.unzip *)
(* [forall {A : Type} {B : Type}, List (A * B) -> List A * List B] *)
Definition unzip := fun {A : Type} {B : Type} (l : List (A * B)) .
  (map Product.first l, map Product.second l).

(* Splits a list into the elements [p] accepts and the ones it rejects, in
 * one pass; the recursive result is opened by a [match] so both halves
 * are extended in place.
 *)
(* List.partition *)
(* [forall {A : Type}, (A -> Bool) -> List A -> List A * List A] *)
Fixpoint partition {A : Type} (p : A -> Bool) (l : List A)
  : List A * List A :=
  match l with
  | []      => ([], [])
  | a :: l' =>
      match partition p l' with
      | (yes, no) =>
          match p a with
          | true  => (a :: yes, no)
          | false => (yes, a :: no)
          end
      end
  end.

(* Indexing from [Nat0.Fast.Zero]: [nth l i] is the element [i] places from
 * the front, [None] past the end. Recursion is on the list; each step down it
 * takes one from the index, a borrow that stops at its lowest 1 bit.
 *)
(* List.nth *)
(* [forall {A : Type}, List A -> Nat0.Fast -> Option A] *)
Fixpoint nth {A : Type} (l : List A) (i : Nat0.Fast) : Option A :=
  match l with
  | []      => None
  | a :: l' =>
      match i with
      | Nat0.Fast.Zero       => Some a
      | Nat0.Fast.Positive _ => nth l' (Nat0.Fast.sub.saturating i 1)
      end
  end.

(* [take n l] is the first [n] elements, all of [l] when there are fewer;
 * [drop n l] is what is left. Both recurse on the list, taking one from the
 * count at each step, as [nth] does.
 *)
(* List.take *)
(* [forall {A : Type}, Nat0.Fast -> List A -> List A] *)
Fixpoint take {A : Type} (n : Nat0.Fast) (l : List A) : List A :=
  match l with
  | []      => []
  | a :: l' =>
      match n with
      | Nat0.Fast.Zero       => []
      | Nat0.Fast.Positive _ => a :: take (Nat0.Fast.sub.saturating n 1) l'
      end
  end.

(* List.drop *)
(* [forall {A : Type}, Nat0.Fast -> List A -> List A] *)
Fixpoint drop {A : Type} (n : Nat0.Fast) (l : List A) : List A :=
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
(* [forall {A : Type}, (A -> Bool) -> List A -> List A] *)
Fixpoint while {A : Type} (p : A -> Bool) (l : List A) : List A :=
  match l with
  | []      => []
  | a :: l' =>
      match p a with
      | true  => while p l'
      | false => l
      end
  end.

End drop. (* List.drop *)

Module split. (* List.split *)

(* List.split.at' *)
(* [forall {A : Type}, Nat0.Fast -> List A -> List A * List A] *)
Definition at' := fun {A : Type} (n : Nat0.Fast) (l : List A) .
  (take n l, drop n l).

End split. (* List.split *)

Module replicate. (* List.replicate *)

(* [replicate.nat k a] is [a] repeated [k] times, one element for each step
 * of the unary [k].
 *)
(* List.replicate.nat *)
(* [forall {A : Type}, Nat -> A -> List A] *)
Fixpoint nat {A : Type} (k : Nat) (a : A) : List A :=
  match k with
  | Nat.One          => a :: []
  | Nat.Successor k' => a :: nat k' a
  end.

End replicate. (* List.replicate *)

(* [replicate n a] is [a] repeated [n] times. [Nat0.Fast.Zero] gives [Nil]; a
 * positive count is read from its bits, the list for [b :: 0] being the list
 * for [b] twice and the list for [b :: 1] one more [a] in front of that, so the
 * steps are as many as the bits.
 *)
(* List.replicate *)
(* [forall {A : Type}, Nat0.Fast -> A -> List A] *)
Definition replicate := fun {A : Type} (n : Nat0.Fast) (a : A) .
  match n with
  | Nat0.Fast.Zero       => []
  | Nat0.Fast.Positive p =>
      (fix go (q : Nat.Fast) : List A :=
        match q with
        | Nat.Fast.Unity        => a :: []
        | Nat.Fast.AppendZero b => let r := go b in r ++ r
        | Nat.Fast.AppendOne b  => let r := go b in a :: (r ++ r)
        end)
        p
  end.

(* List.sum *)
(* [List Nat0.Fast -> Nat0.Fast] *)
Definition sum := fun (l : List Nat0.Fast) . fold.right Nat0.Fast.add Nat0.Fast.Zero l.

(* The sum of [g x] over the elements [x] of [l], in their order, under any
 * [plus] and [zero]; its laws ask the class the two must belong to.
 *)
(* List.summation *)
(* [forall {X : Type} {A : Type}, (A -> A -> A) -> A -> (X -> A) -> List X -> A] *)
Fixpoint summation {X : Type} {A : Type} (plus : A -> A -> A) (zero : A) (g : X -> A)
  (l : List X) : A :=
  match l with
  | []      => zero
  | x :: l' => plus (g x) (summation plus zero g l')
  end.

(* List.product *)
(* [List Nat0.Fast -> Nat0.Fast] *)
Definition product := fun (l : List Nat0.Fast) .
  fold.right Nat0.Fast.mul 1 l.

(* [count p l] is how many elements [p] answers [true] on. *)
(* List.count *)
(* [forall {A : Type}, (A -> Bool) -> List A -> Nat0.Fast] *)
Fixpoint count {A : Type} (p : A -> Bool) (l : List A) : Nat0.Fast :=
  match l with
  | []      => Nat0.Fast.Zero
  | a :: l' =>
      match p a with
      | true  => ++ count p l'
      | false => count p l'
      end
  end.

(* Insertion sort, relative to a comparison [le] that answers [true] when
 * its first argument may come first. [insert] walks past every element
 * that may precede [a] and puts [a] in front of the first that may not.
 *)
(* List.insert *)
(* [forall {A : Type}, (A -> A -> Bool) -> A -> List A -> List A] *)
Fixpoint insert {A : Type} (le : A -> A -> Bool) (a : A) (l : List A) : List A :=
  match l with
  | []      => a :: []
  | b :: l' =>
      match le a b with
      | true  => a :: b :: l'
      | false => b :: insert le a l'
      end
  end.

(* Of the first elements of [l1] and [l2], the one of [l1] goes first when
 * [le] lets it; the inner [fix] walks [l2] while [l1] stays, so each recursion
 * is on one list.
 *)
(* List.merge *)
(* [forall {A : Type}, (A -> A -> Bool) -> List A -> List A -> List A] *)
Fixpoint merge {A : Type} (le : A -> A -> Bool) (l1 : List A) (l2 : List A) : List A :=
  match l1 with
  | []       => l2
  | a :: l1' =>
      (fix go (m : List A) : List A :=
        match m with
        | []      => l1
        | b :: m' =>
            match le a b with
            | true  => a :: merge le l1' m
            | false => b :: go m'
            end
        end)
        l2
  end.

Module sort. (* List.sort *)

(* List.sort.insertion *)
(* [forall {A : Type}, (A -> A -> Bool) -> List A -> List A] *)
Fixpoint insertion {A : Type} (le : A -> A -> Bool) (l : List A) : List A :=
  match l with
  | []      => []
  | a :: l' => insert le a (insertion le l')
  end.

Module merge. (* List.sort.merge *)

(* [l] added to a stack of sorted runs as a carry to a binary number: an
 * empty place takes it, a full one is merged with it, left empty, and the
 * merge passed on to the next place.
 *)
(* List.sort.merge.push *)
(* [forall {A : Type}, (A -> A -> Bool) -> List A -> List (List A) -> List (List A)] *)
Fixpoint push {A : Type} (le : A -> A -> Bool) (l : List A) (s : List (List A))
  : List (List A) :=
  match s with
  | []      => l :: []
  | m :: s' =>
      match m with
      | []     => l :: s'
      | _ :: _ => [] :: push le (List.merge le l m) s'
      end
  end.

End merge. (* List.sort.merge *)

(* Bottom-up merge sort: every element is pushed as a run of one, and the
 * runs left on the stack are merged from the last. Each recursion is
 * structural, on the list or on the stack, so no fuel and no well-founded
 * order is needed.
 *)
(* List.sort.merge *)
(* [forall {A : Type}, (A -> A -> Bool) -> List A -> List A] *)
Definition merge := fun {A : Type} (le : A -> A -> Bool) (l : List A) .
  fold.right (List.merge le) []
    (fold.right (fun (a : A) (s : List (List A)) . sort.merge.push le (a :: []) s) [] l).

End sort. (* List.sort *)

(* Sortedness: every element may precede all that follow it. Stated with
 * [All] rather than on neighbours, so that [insert] is checked one element
 * at a time.
 *)
(* List.Sorted *)
(* [forall {A : Type}, (A -> A -> Bool) -> List A -> Prop] *)
Fixpoint Sorted {A : Type} (le : A -> A -> Bool) (l : List A) : Prop :=
  match l with
  | []      => Verum
  | a :: l' => All (fun (b : A) . le a b = true) l' /\ Sorted le l'
  end.

Module range. (* List.range *)

(* [range.inclusive start stop] reaches [stop] itself: it is [range] run one
 * further, as [enumeration.inclusive.specification] states, and is written as
 * [range] is.
 *)
(* List.range.inclusive *)
(* [Nat0.Fast -> Nat0.Fast -> List Nat0.Fast] *)
Definition inclusive := fun (start : Nat0.Fast) (stop : Nat0.Fast) .
  (fix go (l : List Unit) (n : Nat0.Fast) : List Nat0.Fast :=
    match l with
    | []      => []
    | _ :: l' => n :: go l' (++ n)
    end)
    (replicate (Nat0.Fast.sub.saturating (++ stop) start) Unit.introduction) start.

End range. (* List.range *)

(* [range start stop] counts up from [start] and stops before [stop]: a walk
 * down a list as long as the difference of the two, each number the one
 * before it incremented. The subtraction is truncated, so a [stop] at or below
 * [start] leaves nothing to walk and the range is empty.
 *)
(* List.range *)
(* [Nat0.Fast -> Nat0.Fast -> List Nat0.Fast] *)
Definition range := fun (start : Nat0.Fast) (stop : Nat0.Fast) .
  (fix go (l : List Unit) (n : Nat0.Fast) : List Nat0.Fast :=
    match l with
    | []      => []
    | _ :: l' => n :: go l' (++ n)
    end)
    (replicate (Nat0.Fast.sub.saturating stop start) Unit.introduction) start.

(* [le a b] answers whether [a] may precede [b]; it is the comparison
 * [insert] and [sort.insertion] take. The maximum of a list is the later of
 * its head and the maximum of its tail, so the empty list has none.
 *)
(* List.maximum *)
(* [forall {A : Type}, (A -> A -> Bool) -> List A -> Option A] *)
Fixpoint maximum {A : Type} (le : A -> A -> Bool) (l : List A) : Option A :=
  match l with
  | []      => None
  | a :: l' =>
      match maximum le l' with
      | None   => Some a
      | Some m =>
          match le a m with
          | true  => Some m
          | false => Some a
          end
      end
  end.

(* List.minimum *)
(* [forall {A : Type}, (A -> A -> Bool) -> List A -> Option A] *)
Fixpoint minimum {A : Type} (le : A -> A -> Bool) (l : List A) : Option A :=
  match l with
  | []      => None
  | a :: l' =>
      match minimum le l' with
      | None   => Some a
      | Some m =>
          match le a m with
          | true  => Some a
          | false => Some m
          end
      end
  end.

(* Lexicographic: [ [] ] before any other list, then the heads by [compare], the
 * tails only when the heads are equal, so a proper prefix comes first.
 * [compare] is bound outside the [fix], which recurs as [go], so that the
 * comparison of the elements does not hide the name of the recursion.
 *)
(* List.compare *)
(* [forall {A : Type}, (A -> A -> Comparison) -> List A -> List A -> Comparison] *)
Definition compare := fun {A : Type} (compare : A -> A -> Comparison) .
  fix go (l : List A) (m : List A) : Comparison :=
    match l, m with
    | [],      []      => Comparison.Equal
    | [],      _ :: _  => Comparison.Less
    | _ :: _,  []      => Comparison.Greater
    | a :: l', b :: m' =>
        match compare a b with
        | Comparison.Less    => Comparison.Less
        | Comparison.Equal   => go l' m'
        | Comparison.Greater => Comparison.Greater
        end
    end.

(* List.LessThan *)
(* [forall {A : Type}, (A -> A -> Comparison) -> List A -> List A -> Prop] *)
Definition LessThan := fun {A : Type} (compare : A -> A -> Comparison) (l : List A) (m : List A) .
  List.compare compare l m = Comparison.Less.

(* [l] and [m] are as long as each other, and [tester] passes each element of
 * [l] with the element of [m] at its place. [tester] is bound outside the
 * [fix], so the recursion carries the two lists only.
 *)
(* List.equal_to *)
(* [forall {A : Type}, (A -> A -> Bool) -> List A -> List A -> Bool] *)
Definition equal_to := fun {A : Type} (tester : A -> A -> Bool) .
  fix go (l : List A) (m : List A) : Bool :=
    match l, m with
    | [],      []      => true
    | a :: l', b :: m' => tester a b && go l' m'
    | _,       _       => false
    end.

Module convert. (* List.convert *)

Module from. (* List.convert.from *)

(* The value an option holds, as a list of one element, or the empty list. *)
(* List.convert.from.option *)
(* [forall {A : Type}, Option A -> List A] *)
Definition option := fun {A : Type} (o : Option A) .
  match o with
  | None   => []
  | Some a => a :: []
  end.

(* The elements in the order [Iterator.next] yields them from [s]. *)
(* List.convert.from.iterator *)
(* [forall {S : Type} {A : Type} {I : Iterator S A}, S -> List A] *)
Definition iterator := fun {S : Type} {A : Type} {I : Iterator S A} (s : S) .
  WF.recursion (W := Iterator.wf) (Iterator.fold.step [] (fun (a : A) (l : List A) . a :: l)) s.

End from. (* List.convert.from *)

End convert. (* List.convert *)

Module test. (* List.test *)

(* Whether [a] is an element of [l], each element tested by [Comparable]. *)
(* List.test.member *)
(* [forall {A : Type} {C : Comparable A}, A -> List A -> Bool] *)
Fixpoint member {A : Type} {C : Comparable A} (a : A) (l : List A) : Bool :=
  match l with
  | []      => false
  | b :: l' => (Comparable.equal_to a b || member a l')%bool
  end.

End test. (* List.test *)

(* A law of the type itself rather than of any operation, so it belongs to
 * no topic below.
 *)
(* List.distinctness *)
Theorem distinctness
  : forall {A : Type} (a : A) (l : List A), ~ (a :: l = []).
Proof.
  intros A a l.
  simpl (~ _) in |- *.
  intro e.
  ex e quodlibet.
Qed.

Module cons. (* List.cons *)

(* List.cons.injectivity *)
Theorem injectivity
  : forall {A : Type} {a : A} {b : A} {l : List A} {m : List A},
      a :: l = b :: m -> a = b /\ l = m.
Proof.
  intros A a b l m e.
  exue &e |- head tail.
  ipso (conjoin &head, &tail).
Qed.

End cons. (* List.cons *)

Module concatenation. (* List.concatenation *)

(* List.concatenation.associativity *)
Theorem associativity
  : forall {A : Type} (l1 : List A) (l2 : List A) (l3 : List A),
      (l1 ++ l2) ++ l3 = l1 ++ (l2 ++ l3).
Proof.
  intros A l1 l2 l3.
  match l1 with | | a l1' by IH end per List.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz IH in |- *.
    quod idem est.
Qed.

Module left. (* List.concatenation.left *)

(* List.concatenation.left.identity *)
Lemma identity : forall {A : Type} (l : List A), [] ++ l = l.
Proof.
  intros A l.
  quod idem est.
Qed.

End left. (* List.concatenation.left *)

Module right. (* List.concatenation.right *)

(* List.concatenation.right.identity *)
Lemma identity : forall {A : Type} (l : List A), l ++ [] = l.
Proof.
  intros A l.
  match l with | | a l' by IH end per List.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz IH in |- *.
    quod idem est.
Qed.

End right. (* List.concatenation.right *)

(* List.concatenation.identity *)
Theorem identity
  : forall {A : Type} (l : List A), ([] ++ l = l) /\ (l ++ [] = l).
Proof.
  intros A l.
  divide et impera.
  - ipso (concatenation.left.identity  l).
  - ipso (concatenation.right.identity l).
Qed.

(* List.concatenation.catamorphism *)
Theorem catamorphism
  : forall {A : Type} (l1 : List A) (l2 : List A),
      l1 ++ l2 = fold.right Cons l2 l1.
Proof.
  intros A l1 l2.
  match l1 with | | a l1' by IH end per List.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz IH in |- *.
    quod idem est.
Qed.

(* [r] is a suffix of [l] when [l] is [p ++ r] for some [p]. *)
Module suffix. (* List.concatenation.suffix *)

(* List.concatenation.suffix.transitivity *)
Theorem transitivity
  : forall {A : Type} (l : List A) (m : List A) (r : List A),
      (forsome (p : List A), l = p ++ m) -> (forsome (q : List A), m = q ++ r) ->
      forsome (s : List A), l = s ++ r.
Proof.
  intros A l m r h1 h2.
  match &h1 with | introduction p e1 end.
  match &h2 with | introduction q e2 end.
  exists (&p ++ &q).
  leibniz &e1, &e2 in |- *.
  leibniz <- (concatenation.associativity &p &q &r) in |- *.
  quod idem est.
Qed.

(* A suffix of [a :: l] that has a head of its own is behind [a], so what
 * follows that head is a suffix of [l].
 *)
(* List.concatenation.suffix.descent *)
Theorem descent
  : forall {A : Type} (a : A) (l : List A) (b : A) (r : List A),
      (forsome (q : List A), a :: l = q ++ b :: r) -> forsome (q' : List A), l = q' ++ r.
Proof.
  intros A a l b r h.
  match &h with | introduction q e end.
  match &q with | | x q' end.
  - simpl in &e.
    match (cons.injectivity &e) with | _ e' end.
    exists [].
    ipso &e'.
  - simpl in &e.
    match (cons.injectivity &e) with | _ e' end.
    exists (&q' ++ &b :: []).
    leibniz &e', (concatenation.associativity &q' (&b :: []) &r) in |- *.
    quod idem est.
Qed.

End suffix. (* List.concatenation.suffix *)

End concatenation. (* List.concatenation *)

Module length. (* List.length *)

Module additivity. (* List.length.additivity *)

Module over. (* List.length.additivity.over *)

(* List.length.additivity.over.concatenation *)
Theorem concatenation
  : forall {A : Type} (l1 : List A) (l2 : List A),
      length (l1 ++ l2) = length l1 + length l2.
Proof.
  intros A l1 l2.
  match l1 with | | a l1' by IH end per List.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz IH in |- *.
    mutatis mutandis in |- *.
    let x := Nat0.Fast.convert.into.nat0 (length &l1') in |- *.
    let y := Nat0.Fast.convert.into.nat0 (length &l2) in |- *.
    leibniz (Nat0.incrementation.specification (&x + &y)%n0),
            (Nat0.incrementation.specification &x),
            (Nat0.addition.associativity Nat.One &x &y) in |- *.
    quod idem est.
Qed.

End over. (* List.length.additivity.over *)

End additivity. (* List.length.additivity *)

(* List.length.catamorphism *)
Theorem catamorphism
  : forall {A : Type} (l : List A),
      length l
      = fold.right (fun (_ : A) (n : Nat0.Fast) . (++ n))
                  Nat0.Fast.Zero
                  l.
Proof.
  intros A l.
  match l with | | a l' by IH end per List.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz IH in |- *.
    quod idem est.
Qed.

Module suffix. (* List.length.suffix *)

(* A suffix that leaves out at least the element before it is shorter. *)
(* List.length.suffix.strictness *)
Theorem strictness
  : forall {A : Type} (l : List A) (a : A) (r : List A),
      (forsome (q : List A), l = q ++ a :: r) -> length r < length l.
Proof.
  intros A l a r h.
  match &h with | introduction q e end.
  leibniz &e in |- *.
  leibniz (length.additivity.over.concatenation &q (&a :: &r)) in |- *.
  lemma cons : length (&a :: &r) = ++ length &r.
  { quod idem est. }
  leibniz &cons in |- *.
  mutatis mutandis in |- *.
  let x := Nat0.Fast.convert.into.nat0 (length &r) in |- *.
  let y := Nat0.Fast.convert.into.nat0 (length &q) in |- *.
  let proof below := Nat0.incrementation.order.extensivity &x.
  let proof within := Nat0.addition.right.order.extensivity &y (++ &x)%n0.
  simpl ( _ <= _ )%n0 in &within.
  match &within with | same | smaller end.
  - leibniz <- &same in |- *.
    ipso &below.
  - ipso (Nat0.order.strict.transitivity &below &smaller).
Qed.

End suffix. (* List.length.suffix *)

End length. (* List.length *)

Module mapping. (* List.mapping *)

(* List.mapping.identity *)
Theorem identity
  : forall {A : Type} (l : List A), map (fun a . a) l = l.
Proof.
  intros A l.
  match l with | | a l' by IH end per List.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz IH in |- *.
    quod idem est.
Qed.

(* List.mapping.composition *)
Theorem composition
  : forall {A : Type} {B : Type} {C : Type} (f : A -> B) (g : B -> C)
      (l : List A),
    map g (map f l) = map (fun a . g (f a)) l.
Proof.
  intros A B C f g l.
  match l with | | a l' by IH end per List.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz IH in |- *.
    quod idem est.
Qed.

(* A function that undoes itself, mapped twice, gives the list back. *)
(* List.mapping.involution *)
Theorem involution
  : forall {A : Type} (f : A -> A),
      (forall (a : A), f (f a) = a) ->
      forall (l : List A), map f (map f l) = l.
Proof.
  intros A f h l.
  match l with | | a l' by IH end per List.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz (&h &a), IH in |- *.
    quod idem est.
Qed.

Module distributivity. (* List.mapping.distributivity *)

Module over. (* List.mapping.distributivity.over *)

(* List.mapping.distributivity.over.concatenation *)
Theorem concatenation
  : forall {A : Type} {B : Type} (f : A -> B) (l1 : List A) (l2 : List A),
      map f (l1 ++ l2) = map f l1 ++ map f l2.
Proof.
  intros A B f l1 l2.
  match l1 with | | a l1' by IH end per List.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz IH in |- *.
    quod idem est.
Qed.

End over. (* List.mapping.distributivity.over *)

End distributivity. (* List.mapping.distributivity *)

(* List.mapping.catamorphism *)
Theorem catamorphism
  : forall {A : Type} {B : Type} (f : A -> B) (l : List A),
      map f l
      = fold.right (fun (a : A) (mapped : List B) . f a :: mapped)
                  []
                  l.
Proof.
  intros A B f l.
  match l with | | a l' by IH end per List.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz IH in |- *.
    quod idem est.
Qed.

Module preservation. (* List.mapping.preservation *)

(* [map] carries membership along: an element of [l] has its image in
 * [map f l].
 *)
(* List.mapping.preservation.membership *)
Theorem membership
  : forall {A : Type} {B : Type} (f : A -> B) (a : A) (l : List A),
      l contains_member a -> map f l contains_member f a.
Proof.
  intros A B f a l.
  match l with | | b l' by IH end per List.induction.
  - simpl in |- *.
    intro g.
    ipso g.
  - simpl in |- *.
    intro h.
    match h with | e | h' end.
    + lemma side : &f &a = &f &b.
      {
        leibniz e in |- *.
        quod idem est.
      }
      ipso (disjoin &side, _).
    + ipso (disjoin _, (&IH &h')).
Qed.

(* List.mapping.preservation.length *)
Theorem length
  : forall {A : Type} {B : Type} (f : A -> B) (l : List A),
      length (map f l) = length l.
Proof.
  intros A B f l.
  match l with | | a l' by IH end per List.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz IH in |- *.
    quod idem est.
Qed.

End preservation. (* List.mapping.preservation *)

Module membership. (* List.mapping.membership *)

(* An element of [map f l] is the image of an element of [l]. The forward
 * half of [preservation.membership] is the other direction.
 *)
(* List.mapping.membership.specification *)
Theorem specification
  : forall {A : Type} {B : Type} (f : A -> B) (b : B) (l : List A),
      map f l contains_member b
      <-> forsome (a : A), l contains_member a /\ b = f a.
Proof.
  intros A B f b l.
  divide et impera.
  - match l with | | a l' by IH end per List.induction.
    + simpl in |- *.
      intro g.
      ex g quodlibet.
    + simpl in |- *.
      intro h.
      match h with | e | h' end.
      * exists &a.
        ipso (conjoin (disjoin (refl &a), _), &e).
      * let proof w := IH h'.
        match w with | a' c end.
        match c with | m e end.
        exists &a'.
        ipso (conjoin (disjoin _, &m), &e).
  - intro w.
    match w with | a c end.
    match c with | m e end.
    leibniz e in |- *.
    ipso (mapping.preservation.membership f a l m).
Qed.

End membership. (* List.mapping.membership *)

End mapping. (* List.mapping *)

Module binding. (* List.binding *)

Module left. (* List.binding.left *)

(* List.binding.left.identity *)
Theorem identity
  : forall {A : Type} {B : Type} (a : A) (f : A -> List B), bind (a :: []) f = f a.
Proof.
  intros A B a f.
  simpl bind in |- *.
  leibniz (concatenation.right.identity (&f &a)) in |- *.
  quod idem est.
Qed.

End left. (* List.binding.left *)

Module right. (* List.binding.right *)

(* List.binding.right.identity *)
Theorem identity
  : forall {A : Type} (l : List A), bind l (fun (a : A) . a :: []) = l.
Proof.
  intros A l.
  match l with | | a l' by IH end per List.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz IH in |- *.
    quod idem est.
Qed.

End right. (* List.binding.right *)

Module distributivity. (* List.binding.distributivity *)

Module over. (* List.binding.distributivity.over *)

(* List.binding.distributivity.over.concatenation *)
Theorem concatenation
  : forall {A : Type} {B : Type} (l1 : List A) (l2 : List A) (f : A -> List B),
      bind (l1 ++ l2) f = bind l1 f ++ bind l2 f.
Proof.
  intros A B l1 l2 f.
  match l1 with | | a l1' by IH end per List.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz IH in |- *.
    leibniz (concatenation.associativity (&f &a) (bind &l1' &f) (bind &l2 &f)) in |- *.
    quod idem est.
Qed.

End over. (* List.binding.distributivity.over *)

End distributivity. (* List.binding.distributivity *)

(* List.binding.associativity *)
Theorem associativity
  : forall {A : Type} {B : Type} {C : Type} (l : List A) (f : A -> List B)
      (g : B -> List C),
      bind (bind l f) g = bind l (fun (a : A) . bind (f a) g).
Proof.
  intros A B C l f g.
  match l with | | a l' by IH end per List.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz (binding.distributivity.over.concatenation (&f &a) (bind &l' &f) &g) in |- *.
    leibniz IH in |- *.
    quod idem est.
Qed.

(* List.binding.membership *)
Theorem membership
  : forall {A : Type} {B : Type} (l : List A) (f : A -> List B) (b : B),
      bind l f contains_member b
      <-> forsome (a : A), l contains_member a /\ f a contains_member b.
Proof.
  intros A B l f b.
  match &l with | | a l' by IH end per List.induction.
  - simpl in |- *.
    divide et impera.
    + intro h.
      ex &h quodlibet.
    + intro w.
      match &w with | a c end.
      match &c with | m _ end.
      ex &m quodlibet.
  - simpl bind in |- *.
    lemma joined
      : forall (l1 : List &B) (l2 : List &B),
          l1 ++ l2 contains_member &b <-> l1 contains_member &b \/ l2 contains_member &b.
    {
      intros l1 l2.
      simpl Container.Contains, List_container in |- *.
      match &l1 with | | c l1' by IHc end per List.induction.
      - simpl in |- *.
        divide et impera.
        + intro h.
          ipso (disjoin _, &h).
        + intro h.
          match &h with | z | h' end.
          * ex &z quodlibet.
          * ipso &h'.
      - simpl in |- *.
        divide et impera.
        + intro h.
          match &h with | e | h' end.
          * ipso (disjoin (disjoin &e, _), _).
          * modus aequans &IHc, &h' |- d.
            match &d with | x | y end.
            -- ipso (disjoin (disjoin _, &x), _).
            -- ipso (disjoin _, &y).
        + intro h.
          match &h with | x | y end.
          * match &x with | e | x' end.
            -- ipso (disjoin &e, _).
            -- ipso (disjoin _, (modus aequans &IHc, (disjoin &x', _))).
          * ipso (disjoin _, (modus aequans &IHc, (disjoin _, &y))).
    }
    let proof split := &joined (&f &a) (bind &l' &f).
    divide et impera.
    + intro h.
      modus aequans &split, &h |- d.
      match &d with | here | later end.
      * exists &a.
        ipso (conjoin (disjoin (refl &a), _), &here).
      * modus aequans &IH, &later |- w.
        match &w with | a' c end.
        match &c with | m n end.
        exists &a'.
        ipso (conjoin (disjoin _, &m), &n).
    + intro w.
      match &w with | a' c end.
      match &c with | m n end.
      simpl Container.Contains, List_container, Contains in &m.
      match &m with | e | m' end.
      * leibniz &e in &n.
        ipso (modus aequans &split, (disjoin &n, _)).
      * ipso
          (modus aequans &split,
            (disjoin _, (modus aequans &IH, (Exists.introduction &a' (conjoin &m', &n))))).
Qed.

End binding. (* List.binding *)

Module folding. (* List.folding *)

Module right. (* List.folding.right *)

Module composition. (* List.folding.right.composition *)

Module over. (* List.folding.right.composition.over *)

(* List.folding.right.composition.over.concatenation *)
Theorem concatenation
  : forall {A : Type} {B : Type} (f : A -> B -> B) (z : B) (l1 : List A) (l2 : List A),
      fold.right f z (l1 ++ l2) = fold.right f (fold.right f z l2) l1.
Proof.
  intros A B f z l1 l2.
  match l1 with | | a l1' by IH end per List.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz IH in |- *.
    quod idem est.
Qed.

End over. (* List.folding.right.composition.over *)

End composition. (* List.folding.right.composition *)

End right. (* List.folding.right *)

Module left. (* List.folding.left *)

Module composition. (* List.folding.left.composition *)

Module over. (* List.folding.left.composition.over *)

(* List.folding.left.composition.over.concatenation *)
Theorem concatenation
  : forall {A : Type} {B : Type} (f : B -> A -> B) (z : B) (l1 : List A) (l2 : List A),
      fold.left f z (l1 ++ l2) = fold.left f (fold.left f z l1) l2.
Proof.
  intros A B f z l1 l2.
  extro &z.
  match &l1 with | | a l1' by IH end per List.induction.
  - intro z.
    quod idem est.
  - intro z.
    simpl in |- *.
    ipso (&IH (&f &z &a)).
Qed.

End over. (* List.folding.left.composition.over *)

End composition. (* List.folding.left.composition *)

(* Folding from the left is folding the reversed list from the right, with
 * the arguments of [f] swapped.
 *)
(* List.folding.left.reversal *)
Theorem reversal
  : forall {A : Type} {B : Type} (f : B -> A -> B) (z : B) (l : List A),
      fold.left f z l = fold.right (fun (a : A) (b : B) . f b a) z (reverse l).
Proof.
  intros A B f z l.
  extro &z.
  match &l with | | a l' by IH end per List.induction.
  - intro z.
    quod idem est.
  - intro z.
    simpl in |- *.
    simpl append in |- *.
    leibniz
      (folding.right.composition.over.concatenation
        (fun (b : &A) (c : &B) . &f c b) &z (reverse &l') (&a :: []))
      in |- *.
    simpl in |- *.
    ipso (&IH (&f &z &a)).
Qed.

End left. (* List.folding.left *)

End folding. (* List.folding *)

Module membership. (* List.membership *)

(* Nothing belongs to the empty list, so its membership is vacuously false. *)
(* List.membership.vacuity *)
Theorem vacuity
  : forall {A : Type} (a : A), [] does_not_contain_member a.
Proof.
  intros A a.
  simpl (~ _) in |- *.
  simpl in |- *.
  intro f.
  ipso f.
Qed.

Module forward. (* List.membership.forward *)

Module distributivity. (* List.membership.forward.distributivity *)

Module over. (* List.membership.forward.distributivity.over *)

(* List.membership.forward.distributivity.over.concatenation *)
Lemma concatenation
  : forall {A : Type} {a : A} {l1 : List A} {l2 : List A},
      l1 ++ l2 contains_member a -> l1 contains_member a \/ l2 contains_member a.
Proof.
  intros A a l1 l2.
  match l1 with | | b l1' by IH end per List.induction.
  - simpl in |- *.
    intro h.
    ipso (disjoin _, h).
  - simpl in |- *.
    intro h.
    match h with | e | h' end.
    + ipso (disjoin (disjoin e, _), _).
    + match (IH h') with | h1 | h2 end.
      * ipso (disjoin (disjoin _, h1), _).
      * ipso (disjoin _, h2).
Qed.

End over. (* List.membership.forward.distributivity.over *)

End distributivity. (* List.membership.forward.distributivity *)

End forward. (* List.membership.forward *)

Module backward. (* List.membership.backward *)

Module distributivity. (* List.membership.backward.distributivity *)

Module over. (* List.membership.backward.distributivity.over *)

(* List.membership.backward.distributivity.over.concatenation *)
Lemma concatenation
  : forall {A : Type} {a : A} {l1 : List A} {l2 : List A},
      l1 contains_member a \/ l2 contains_member a -> l1 ++ l2 contains_member a.
Proof.
  intros A a l1 l2.
  match l1 with | | b l1' by IH end per List.induction.
  - simpl in |- *.
    intro h.
    match h with | f | h2 end.
    + ex f quodlibet.
    + ipso h2.
  - simpl in |- *.
    intro h.
    match h with | h1 | h2 end.
    + match h1 with | e | h1' end.
      * ipso (disjoin e, _).
      * ipso (disjoin _, (&IH (disjoin &h1', _))).
    + ipso (disjoin _, (&IH (disjoin _, &h2))).
Qed.

End over. (* List.membership.backward.distributivity.over *)

End distributivity. (* List.membership.backward.distributivity *)

End backward. (* List.membership.backward *)

Module distributivity. (* List.membership.distributivity *)

Module over. (* List.membership.distributivity.over *)

(* List.membership.distributivity.over.concatenation *)
Theorem concatenation
  : forall {A : Type} (a : A) (l1 : List A) (l2 : List A),
      l1 ++ l2 contains_member a <-> l1 contains_member a \/ l2 contains_member a.
Proof.
  intros A a l1 l2.
  divide et impera.
  - ipso (@membership.forward.distributivity.over.concatenation  A a l1 l2).
  - ipso (@membership.backward.distributivity.over.concatenation A a l1 l2).
Qed.

End over. (* List.membership.distributivity.over *)

End distributivity. (* List.membership.distributivity *)

(* List.membership.catamorphism *)
Theorem catamorphism
  : forall {A : Type} (a : A) (l : List A),
      (l contains_member a)
      = fold.right (fun (b : A) (rest : Prop) . a = b \/ rest) Falsum l.
Proof.
  intros A a l.
  simpl Container.Contains, List_container in |- *.
  match l with | | b l' by IH end per List.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz IH in |- *.
    quod idem est.
Qed.

(* List.membership.reflection *)
Theorem reflection
  : forall {A : Type} {C : Comparable A} (a : A) (l : List A),
      Assert (test.member a l) <-> l contains_member a.
Proof.
  intros A C a l.
  lemma head : forall (b : &A), Assert (Comparable.equal_to &a b) <-> &a = b.
  {
    intro b.
    ipso (Biconditional.transitivity (Assert.specification _) (Comparable.reflection &a b)).
  }
  simpl Container.Contains, List_container in |- *.
  match &l with | | b l' by IH end per List.induction.
  - simpl in |- *.
    divide et impera.
    + intro h.
      ex &h quodlibet.
    + intro h.
      ex &h quodlibet.
  - simpl test.member, List.Contains in |- *.
    ipso
      (Biconditional.transitivity (Assert.disjunction _ _)
        (Disjunction.congruence (&head &b) &IH)).
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@List.membership.reflection) :: known ().

End membership. (* List.membership *)

Module reversal. (* List.reversal *)

Module antidistributivity. (* List.reversal.antidistributivity *)

Module over. (* List.reversal.antidistributivity.over *)

(* List.reversal.antidistributivity.over.concatenation *)
Theorem concatenation
  : forall {A : Type} (l1 : List A) (l2 : List A),
      reverse (l1 ++ l2) = reverse l2 ++ reverse l1.
Proof.
  intros A l1 l2.
  match l1 with | | a l1' by IH end per List.induction.
  - simpl in |- *.
    leibniz (concatenation.right.identity (reverse &l2)) in |- *.
    quod idem est.
  - simpl in |- *.
    simpl append in |- *.
    leibniz IH in |- *.
    leibniz (concatenation.associativity (reverse &l2) (reverse &l1') (&a :: [])) in |- *.
    quod idem est.
Qed.

End over. (* List.reversal.antidistributivity.over *)

End antidistributivity. (* List.reversal.antidistributivity *)

(* List.reversal.involution *)
Theorem involution
  : forall {A : Type} (l : List A), reverse (reverse l) = l.
Proof.
  intros A l.
  match l with | | a l' by IH end per List.induction.
  - quod idem est.
  - simpl in |- *.
    simpl append in |- *.
    leibniz (reversal.antidistributivity.over.concatenation (reverse &l') (&a :: [])) in |- *.
    simpl in |- *.
    leibniz IH in |- *.
    quod idem est.
Qed.

Module forward. (* List.reversal.forward *)

Module preservation. (* List.reversal.forward.preservation *)

(* List.reversal.forward.preservation.membership *)
Lemma membership
  : forall {A : Type} {a : A} {l : List A},
      reverse l contains_member a -> l contains_member a.
Proof.
  intros A a l.
  match l with | | b l' by IH end per List.induction.
  - simpl in |- *.
    intro f.
    ipso f.
  - simpl in |- *.
    intro h.
    match (membership.forward.distributivity.over.concatenation h) with | h1 | h2 end.
    + ipso (disjoin _, (&IH &h1)).
    + simpl in h2.
      match h2 with | e | f end.
      * ipso (disjoin e, _).
      * ex f quodlibet.
Qed.

End preservation. (* List.reversal.forward.preservation *)

End forward. (* List.reversal.forward *)

Module backward. (* List.reversal.backward *)

Module preservation. (* List.reversal.backward.preservation *)

(* List.reversal.backward.preservation.membership *)
Lemma membership
  : forall {A : Type} {a : A} {l : List A},
      l contains_member a -> reverse l contains_member a.
Proof.
  intros A a l.
  match l with | | b l' by IH end per List.induction.
  - simpl in |- *.
    intro f.
    ipso f.
  - simpl in |- *.
    intro h.
    lemma facto : reverse &l' contains_member &a \/ (&b :: []) contains_member &a.
    {
      match h with | e | h' end.
      + lemma singleton : (&b :: []) contains_member &a.
        {
          simpl in |- *.
          ipso (disjoin e, _).
        }
        ipso (disjoin _, &singleton).
      + ipso (disjoin (&IH &h'), _).
    }
    ipso (membership.backward.distributivity.over.concatenation facto).
Qed.

End preservation. (* List.reversal.backward.preservation *)

End backward. (* List.reversal.backward *)

Module preservation. (* List.reversal.preservation *)

(* List.reversal.preservation.membership *)
Theorem membership
  : forall {A : Type} (a : A) (l : List A),
      reverse l contains_member a <-> l contains_member a.
Proof.
  intros A a l.
  divide et impera.
  - ipso (@reversal.forward.preservation.membership  A a l).
  - ipso (@reversal.backward.preservation.membership A a l).
Qed.

End preservation. (* List.reversal.preservation *)

Module fast. (* List.reversal.fast *)

(* List.reversal.fast.specification *)
Theorem specification
  : forall {A : Type} (l : List A), reverse.fast l = reverse l.
Proof.
  intros A l.
  simpl reverse.fast in |- *.
  leibniz (folding.left.reversal (fun (r : List &A) (a : &A) . a :: r) [] &l) in |- *.
  simpl in |- *.
  (* The folded function is [Cons] behind a [fun], and the stated type equates the two. *)
  let proof c : fold.right (fun (a : &A) (r : List &A) . a :: r) [] (reverse &l)
                  = reverse &l ++ []
    := symm (concatenation.catamorphism (reverse &l) []).
  leibniz &c in |- *.
  leibniz (concatenation.right.identity (reverse &l)) in |- *.
  quod idem est.
Qed.

End fast. (* List.reversal.fast *)

End reversal. (* List.reversal *)

Module appending. (* List.appending *)

(* List.appending.specification *)
Theorem specification
  : forall {A : Type} (l : List A) (a : A), append l a = l ++ (a :: []).
Proof.
  intros A l a.
  quod idem est.
Qed.

(* List.appending.length *)
Theorem length
  : forall {A : Type} (l : List A) (a : A), length (append l a) = ++ length l.
Proof.
  intros A l a.
  leibniz (appending.specification l a) in |- *.
  leibniz (length.additivity.over.concatenation l (a :: [])) in |- *.
  simpl in |- *.
  mutatis mutandis in |- *.
  let x := Nat0.Fast.convert.into.nat0 (length &l) in |- *.
  leibniz (Nat0.incrementation.specification &x) in |- *.
  leibniz (Nat0.addition.commutativity Nat.One &x) in |- *.
  quod idem est.
Qed.

(* List.appending.membership *)
Theorem membership
  : forall {A : Type} (l : List A) (a : A) (b : A),
      append l a contains_member b <-> b = a \/ l contains_member b.
Proof.
  intros A l a b.
  leibniz (appending.specification l a) in |- *.
  divide et impera.
  - intro h.
    match (membership.forward.distributivity.over.concatenation h) with | h1 | h2 end.
    + ipso (disjoin _, h1).
    + simpl in h2.
      match h2 with | e | f end.
      * ipso (disjoin e, _).
      * ex f quodlibet.
  - intro h.
    lemma facto : &l contains_member &b \/ (&a :: []) contains_member &b.
    {
      match h with | e | h' end.
      + lemma singleton : (&a :: []) contains_member &b.
        {
          simpl in |- *.
          ipso (disjoin e, _).
        }
        ipso (disjoin _, &singleton).
      + ipso (disjoin h', _).
    }
    ipso (membership.backward.distributivity.over.concatenation facto).
Qed.

(* List.appending.reversal *)
Theorem reversal
  : forall {A : Type} (l : List A) (a : A), reverse (append l a) = a :: reverse l.
Proof.
  intros A l a.
  leibniz (appending.specification l a) in |- *.
  leibniz (reversal.antidistributivity.over.concatenation l (a :: [])) in |- *.
  quod idem est.
Qed.

End appending. (* List.appending *)

Module filtering. (* List.filtering *)

Module distributivity. (* List.filtering.distributivity *)

Module over. (* List.filtering.distributivity.over *)

(* List.filtering.distributivity.over.concatenation *)
Theorem concatenation
  : forall {A : Type} (p : A -> Bool) (l1 : List A) (l2 : List A),
      filter p (l1 ++ l2) = filter p l1 ++ filter p l2.
Proof.
  intros A p l1 l2.
  match l1 with | | b l1' by IH end per List.induction.
  - quod idem est.
  - simpl in |- *.
    match (p b) with | | end.
    + simpl in |- *.
      leibniz IH in |- *.
      quod idem est.
    + ipso IH.
Qed.

End over. (* List.filtering.distributivity.over *)

End distributivity. (* List.filtering.distributivity *)

(* List.filtering.catamorphism *)
Theorem catamorphism
  : forall {A : Type} (p : A -> Bool) (l : List A),
      filter p l
      = fold.right (fun (a : A) (rest : List A) .
                      match p a with
                      | true  => a :: rest
                      | false => rest
                      end)
                    []
                    l.
Proof.
  intros A p l.
  match l with | | b l' by IH end per List.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz IH in |- *.
    quod idem est.
Qed.

Module forward. (* List.filtering.forward *)

(* List.filtering.forward.specification *)
Lemma specification
  : forall {A : Type} {p : A -> Bool} {a : A} {l : List A},
      filter p l contains_member a -> l contains_member a /\ p a = true.
Proof.
  intros A p a l.
  match l with | | b l' by IH end per List.induction.
  - simpl in |- *.
    intro f.
    ex f quodlibet.
  - simpl in |- *.
    match (p b) with | | end |- pb.
    + simpl in |- *.
      intro h.
      match h with | e | h' end.
      * divide et impera.
        -- ipso (disjoin e, _).
        -- leibniz e in |- *.
          ipso pb.
      * match (IH h') with | hl pa end.
        divide et impera.
        -- ipso (disjoin _, hl).
        -- ipso pa.
    + intro h'.
      match (IH h') with | hl pa end.
      divide et impera.
      * ipso (disjoin _, hl).
      * ipso pa.
Qed.

End forward. (* List.filtering.forward *)

Module backward. (* List.filtering.backward *)

(* List.filtering.backward.specification *)
Lemma specification
  : forall {A : Type} {p : A -> Bool} {a : A} {l : List A},
      l contains_member a /\ p a = true -> filter p l contains_member a.
Proof.
  intros A p a l.
  match l with | | b l' by IH end per List.induction.
  - simpl in |- *.
    intro h.
    match h with | f _ end.
    ex f quodlibet.
  - simpl in |- *.
    intro h.
    match h with | h1 pa end.
    match h1 with | e | h' end.
    + leibniz e in pa.
      leibniz pa in |- *.
      simpl in |- *.
      ipso (disjoin e, _).
    + match (p b) with | | end.
      * simpl in |- *.
        ipso (disjoin _, (&IH (conjoin &h', &pa))).
      * ipso (&IH (conjoin &h', &pa)).
Qed.

End backward. (* List.filtering.backward *)

(* List.filtering.specification *)
Theorem specification
  : forall {A : Type} (p : A -> Bool) (a : A) (l : List A),
      filter p l contains_member a <-> l contains_member a /\ p a = true.
Proof.
  intros A p a l.
  divide et impera.
  - ipso (@filtering.forward.specification  A p a l).
  - ipso (@filtering.backward.specification A p a l).
Qed.

End filtering. (* List.filtering *)

Module quantification. (* List.quantification *)

Module all. (* List.quantification.all *)

Module forward. (* List.quantification.all.forward *)

Module distributivity. (* List.quantification.all.forward.distributivity *)

Module over. (* List.quantification.all.forward.distributivity.over *)

(* List.quantification.all.forward.distributivity.over.concatenation *)
Lemma concatenation
  : forall {A : Type} {P : A -> Prop} {l1 : List A} {l2 : List A},
      All P (l1 ++ l2) -> All P l1 /\ All P l2.
Proof.
  intros A P l1 l2.
  match l1 with | | b l1' by IH end per List.induction.
  - simpl in |- *.
    intro h.
    divide et impera.
    + ipso I.
    + ipso h.
  - simpl in |- *.
    intro h.
    match h with | pb h' end.
    match (IH h') with | h1 h2 end.
    divide et impera.
    + divide et impera; ut supra.
    + ipso h2.
Qed.

End over. (* List.quantification.all.forward.distributivity.over *)

End distributivity. (* List.quantification.all.forward.distributivity *)

(* List.quantification.all.forward.specification *)
Lemma specification
  : forall {A : Type} {P : A -> Prop} {l : List A},
      All P l -> forall (a : A), l contains_member a -> P a.
Proof.
  intros A P l.
  match l with | | b l' by IH end per List.induction.
  - simpl in |- *.
    intros v a f.
    ex f quodlibet.
  - simpl in |- *.
    intro h.
    match h with | pb h' end.
    intros a ha.
    match ha with | e | ha' end.
    + leibniz e in |- *.
      ipso pb.
    + ipso (&IH &h' &a &ha').
Qed.

End forward. (* List.quantification.all.forward *)

Module backward. (* List.quantification.all.backward *)

Module distributivity. (* List.quantification.all.backward.distributivity *)

Module over. (* List.quantification.all.backward.distributivity.over *)

(* List.quantification.all.backward.distributivity.over.concatenation *)
Lemma concatenation
  : forall {A : Type} {P : A -> Prop} {l1 : List A} {l2 : List A},
      All P l1 /\ All P l2 -> All P (l1 ++ l2).
Proof.
  intros A P l1 l2.
  match l1 with | | b l1' by IH end per List.induction.
  - simpl in |- *.
    intro h.
    match h with | _ h2 end.
    ipso h2.
  - simpl in |- *.
    intro h.
    match h with | h1 h2 end.
    match h1 with | pb h1' end.
    divide et impera.
    + ipso pb.
    + ipso (&IH (conjoin &h1', &h2)).
Qed.

End over. (* List.quantification.all.backward.distributivity.over *)

End distributivity. (* List.quantification.all.backward.distributivity *)

(* List.quantification.all.backward.specification *)
Lemma specification
  : forall {A : Type} {P : A -> Prop} {l : List A},
      (forall (a : A), l contains_member a -> P a) -> All P l.
Proof.
  intros A P l.
  match l with | | b l' by IH end per List.induction.
  - simpl in |- *.
    intro h.
    ipso I.
  - simpl in |- *.
    intro h.
    divide et impera.
    + ipso (&h &b (disjoin (refl &b), _)).
    + lemma members : forall (a : &A), &l' contains_member a -> &P a.
      {
        intros a ha.
        ipso (&h &a (disjoin _, &ha)).
      }
      ipso (&IH &members).
Qed.

End backward. (* List.quantification.all.backward *)

Module distributivity. (* List.quantification.all.distributivity *)

Module over. (* List.quantification.all.distributivity.over *)

(* List.quantification.all.distributivity.over.concatenation *)
Theorem concatenation
  : forall {A : Type} (P : A -> Prop) (l1 : List A) (l2 : List A),
      All P (l1 ++ l2) <-> All P l1 /\ All P l2.
Proof.
  intros A P l1 l2.
  divide et impera.
  - ipso (@quantification.all.forward.distributivity.over.concatenation  A P l1 l2).
  - ipso (@quantification.all.backward.distributivity.over.concatenation A P l1 l2).
Qed.

End over. (* List.quantification.all.distributivity.over *)

End distributivity. (* List.quantification.all.distributivity *)

(* List.quantification.all.specification *)
Theorem specification
  : forall {A : Type} (P : A -> Prop) (l : List A),
      All P l <-> (forall (a : A), l contains_member a -> P a).
Proof.
  intros A P l.
  divide et impera.
  - ipso (@quantification.all.forward.specification  A P l).
  - ipso (@quantification.all.backward.specification A P l).
Qed.

(* List.quantification.all.monotonicity *)
Lemma monotonicity
  : forall {A : Type} {P : A -> Prop} {Q : A -> Prop} {l : List A},
      (forall (a : A), P a -> Q a) -> All P l -> All Q l.
Proof.
  intros A P Q l h.
  match l with | | b l' by IH end per List.induction.
  - simpl in |- *.
    intro v.
    ipso v.
  - simpl in |- *.
    intro c.
    match c with | pb all' end.
    ipso (conjoin (h b pb), (IH all')).
Qed.

(* List.quantification.all.catamorphism *)
Theorem catamorphism
  : forall {A : Type} (P : A -> Prop) (l : List A),
      All P l = fold.right (fun (a : A) (rest : Prop) . P a /\ rest) Verum l.
Proof.
  intros A P l.
  match l with | | a l' by IH end per List.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz IH in |- *.
    quod idem est.
Qed.

End all. (* List.quantification.all *)

Module any. (* List.quantification.any *)

Module forward. (* List.quantification.any.forward *)

Module distributivity. (* List.quantification.any.forward.distributivity *)

Module over. (* List.quantification.any.forward.distributivity.over *)

(* [Any] over a concatenation is [Any] over either half. *)
(* List.quantification.any.forward.distributivity.over.concatenation *)
Lemma concatenation
  : forall {A : Type} {P : A -> Prop} {l1 : List A} {l2 : List A},
      Any P (l1 ++ l2) -> Any P l1 \/ Any P l2.
Proof.
  intros A P l1 l2.
  match l1 with | | b l1' by IH end per List.induction.
  - simpl in |- *.
    intro h.
    ipso (disjoin _, h).
  - simpl in |- *.
    intro h.
    match h with | pb | h' end.
    + ipso (disjoin (disjoin pb, _), _).
    + match (IH h') with | h1 | h2 end.
      * ipso (disjoin (disjoin _, h1), _).
      * ipso (disjoin _, h2).
Qed.

End over. (* List.quantification.any.forward.distributivity.over *)

End distributivity. (* List.quantification.any.forward.distributivity *)

(* List.quantification.any.forward.specification *)
Lemma specification
  : forall {A : Type} {P : A -> Prop} {l : List A},
      Any P l -> forsome (a : A), l contains_member a /\ P a.
Proof.
  intros A P l.
  match l with | | b l' by IH end per List.induction.
  - simpl in |- *.
    intro f.
    ex f quodlibet.
  - simpl in |- *.
    intro h.
    match h with | pb | h' end.
    + exists b.
      divide et impera.
      * ipso (disjoin (refl b), _).
      * ipso pb.
    + match (IH h') with | a ha end.
      match ha with | ha' pa end.
      exists a.
      divide et impera.
      * ipso (disjoin _, ha').
      * ipso pa.
Qed.

End forward. (* List.quantification.any.forward *)

Module backward. (* List.quantification.any.backward *)

Module distributivity. (* List.quantification.any.backward.distributivity *)

Module over. (* List.quantification.any.backward.distributivity.over *)

(* List.quantification.any.backward.distributivity.over.concatenation *)
Lemma concatenation
  : forall {A : Type} {P : A -> Prop} {l1 : List A} {l2 : List A},
      Any P l1 \/ Any P l2 -> Any P (l1 ++ l2).
Proof.
  intros A P l1 l2.
  match l1 with | | b l1' by IH end per List.induction.
  - simpl in |- *.
    intro h.
    match h with | f | h2 end.
    + ex f quodlibet.
    + ipso h2.
  - simpl in |- *.
    intro h.
    match h with | h1 | h2 end.
    + match h1 with | pb | h1' end.
      * ipso (disjoin pb, _).
      * ipso (disjoin _, (&IH (disjoin &h1', _))).
    + ipso (disjoin _, (&IH (disjoin _, &h2))).
Qed.

End over. (* List.quantification.any.backward.distributivity.over *)

End distributivity. (* List.quantification.any.backward.distributivity *)

(* List.quantification.any.backward.specification *)
Lemma specification
  : forall {A : Type} {P : A -> Prop} {l : List A},
      (forsome (a : A), l contains_member a /\ P a) -> Any P l.
Proof.
  intros A P l.
  match l with | | b l' by IH end per List.induction.
  - simpl in |- *.
    intro h.
    match h with | a ha end.
    match ha with | f _ end.
    ex f quodlibet.
  - simpl in |- *.
    intro h.
    match h with | a ha end.
    match ha with | ha' pa end.
    match ha' with | e | ha'' end.
    + leibniz e in pa.
      ipso (disjoin pa, _).
    + lemma witness : forsome (x : &A), &l' contains_member x /\ &P x.
      {
        exists &a.
        ipso (conjoin &ha'', &pa).
      }
      ipso (disjoin _, (&IH &witness)).
Qed.

End backward. (* List.quantification.any.backward *)

Module distributivity. (* List.quantification.any.distributivity *)

Module over. (* List.quantification.any.distributivity.over *)

(* List.quantification.any.distributivity.over.concatenation *)
Theorem concatenation
  : forall {A : Type} (P : A -> Prop) (l1 : List A) (l2 : List A),
      Any P (l1 ++ l2) <-> Any P l1 \/ Any P l2.
Proof.
  intros A P l1 l2.
  divide et impera.
  - ipso (@quantification.any.forward.distributivity.over.concatenation  A P l1 l2).
  - ipso (@quantification.any.backward.distributivity.over.concatenation A P l1 l2).
Qed.

End over. (* List.quantification.any.distributivity.over *)

End distributivity. (* List.quantification.any.distributivity *)

(* List.quantification.any.specification *)
Theorem specification
  : forall {A : Type} (P : A -> Prop) (l : List A),
      Any P l <-> (forsome (a : A), l contains_member a /\ P a).
Proof.
  intros A P l.
  divide et impera.
  - ipso (@quantification.any.forward.specification  A P l).
  - ipso (@quantification.any.backward.specification A P l).
Qed.

(* List.quantification.any.catamorphism *)
Theorem catamorphism
  : forall {A : Type} (P : A -> Prop) (l : List A),
      Any P l = fold.right (fun (a : A) (rest : Prop) . P a \/ rest) Falsum l.
Proof.
  intros A P l.
  match l with | | a l' by IH end per List.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz IH in |- *.
    quod idem est.
Qed.

End any. (* List.quantification.any *)

End quantification. (* List.quantification *)

Module head. (* List.head *)

Module forward. (* List.head.forward *)

(* List.head.forward.specification *)
Lemma specification
  : forall {A : Type} {a : A} {l : List A},
      head l = Some a -> forsome (l' : List A), l = a :: l'.
Proof.
  intros A a l.
  match l with | | b rest end.
  - simpl in |- *.
    intro e.
    ex e quodlibet.
  - simpl in |- *.
    intro e.
    let proof e' := Option.some.injectivity e.
    exists rest.
    leibniz e' in |- *.
    quod idem est.
Qed.

End forward. (* List.head.forward *)

Module backward. (* List.head.backward *)

(* List.head.backward.specification *)
Lemma specification
  : forall {A : Type} {a : A} {l : List A},
      (forsome (l' : List A), l = a :: l') -> head l = Some a.
Proof.
  intros A a l.
  intro h.
  match h with | l' e end.
  leibniz e in |- *.
  quod idem est.
Qed.

End backward. (* List.head.backward *)

(* List.head.specification *)
Theorem specification
  : forall {A : Type} (a : A) (l : List A),
      head l = Some a <-> (forsome (l' : List A), l = a :: l').
Proof.
  intros A a l.
  divide et impera.
  - ipso (@head.forward.specification  A a l).
  - ipso (@head.backward.specification A a l).
Qed.

End head. (* List.head *)

Module tail. (* List.tail *)

Module forward. (* List.tail.forward *)

(* List.tail.forward.specification *)
Lemma specification
  : forall {A : Type} {l : List A} {l' : List A},
      tail l = Some l' -> forsome (a : A), l = a :: l'.
Proof.
  intros A l l'.
  match l with | | b rest end.
  - simpl in |- *.
    intro e.
    ex e quodlibet.
  - simpl in |- *.
    intro e.
    let proof e' := Option.some.injectivity e.
    exists b.
    leibniz e' in |- *.
    quod idem est.
Qed.

End forward. (* List.tail.forward *)

Module backward. (* List.tail.backward *)

(* List.tail.backward.specification *)
Lemma specification
  : forall {A : Type} {l : List A} {l' : List A},
      (forsome (a : A), l = a :: l') -> tail l = Some l'.
Proof.
  intros A l l'.
  intro h.
  match h with | a e end.
  leibniz e in |- *.
  quod idem est.
Qed.

End backward. (* List.tail.backward *)

(* List.tail.specification *)
Theorem specification
  : forall {A : Type} (l : List A) (l' : List A),
      tail l = Some l' <-> (forsome (a : A), l = a :: l').
Proof.
  intros A l l'.
  divide et impera.
  - ipso (@tail.forward.specification  A l l').
  - ipso (@tail.backward.specification A l l').
Qed.

End tail. (* List.tail *)

Module last. (* List.last *)

Module forward. (* List.last.forward *)

(* List.last.forward.specification *)
Lemma specification
  : forall {A : Type} {a : A} {l : List A},
      last l = Some a -> forsome (l' : List A), l = append l' a.
Proof.
  intros A a l.
  simpl last in |- *.
  leibniz (reversal.fast.specification &l) in |- *.
  intro h.
  match (head.forward.specification h) with | r e end.
  exists (reverse r).
  congru reverse, e |- e'.
  leibniz (reversal.involution &l) in e'.
  simpl in e'.
  ipso e'.
Qed.

End forward. (* List.last.forward *)

Module backward. (* List.last.backward *)

(* List.last.backward.specification *)
Lemma specification
  : forall {A : Type} {a : A} {l : List A},
      (forsome (l' : List A), l = append l' a) -> last l = Some a.
Proof.
  intros A a l.
  intro h.
  match h with | l' e end.
  simpl last in |- *.
  leibniz (reversal.fast.specification &l) in |- *.
  leibniz e in |- *.
  leibniz (appending.reversal &l' &a) in |- *.
  quod idem est.
Qed.

End backward. (* List.last.backward *)

(* List.last.specification *)
Theorem specification
  : forall {A : Type} (a : A) (l : List A),
      last l = Some a <-> (forsome (l' : List A), l = append l' a).
Proof.
  intros A a l.
  divide et impera.
  - ipso (@last.forward.specification  A a l).
  - ipso (@last.backward.specification A a l).
Qed.

End last. (* List.last *)

Module initial. (* List.initial *)

Module forward. (* List.initial.forward *)

(* List.initial.forward.specification *)
Lemma specification
  : forall {A : Type} {l : List A} {l' : List A},
      initial l = Some l' -> forsome (a : A), l = append l' a.
Proof.
  intros A l l'.
  simpl initial in |- *.
  leibniz (reversal.fast.specification &l) in |- *.
  match (reverse l) with | | b r end |- er.
  - simpl in |- *.
    intro h.
    ex h quodlibet.
  - simpl in |- *.
    intro h.
    leibniz (reversal.fast.specification &r) in &h.
    let proof e' := Option.some.injectivity h.
    exists b.
    congru reverse, er |- er'.
    leibniz (reversal.involution &l) in er'.
    simpl in er'.
    leibniz e' in er'.
    ipso er'.
Qed.

End forward. (* List.initial.forward *)

Module backward. (* List.initial.backward *)

(* List.initial.backward.specification *)
Lemma specification
  : forall {A : Type} {l : List A} {l' : List A},
      (forsome (a : A), l = append l' a) -> initial l = Some l'.
Proof.
  intros A l l'.
  intro h.
  match h with | a e end.
  simpl initial in |- *.
  leibniz (reversal.fast.specification &l) in |- *.
  leibniz e in |- *.
  leibniz (appending.reversal &l' &a) in |- *.
  simpl in |- *.
  leibniz (reversal.fast.specification (reverse &l')) in |- *.
  leibniz (reversal.involution &l') in |- *.
  quod idem est.
Qed.

End backward. (* List.initial.backward *)

(* List.initial.specification *)
Theorem specification
  : forall {A : Type} (l : List A) (l' : List A),
      initial l = Some l' <-> (forsome (a : A), l = append l' a).
Proof.
  intros A l l'.
  divide et impera.
  - ipso (@initial.forward.specification  A l l').
  - ipso (@initial.backward.specification A l l').
Qed.

End initial. (* List.initial *)

Module popping. (* List.popping *)

Module forward. (* List.popping.forward *)

(* List.popping.forward.specification *)
Lemma specification
  : forall {A : Type} {a : A} {l' : List A} {l : List A},
      pop l = Some (a, l') -> l = a :: l'.
Proof.
  intros A a l' l.
  match l with | | b rest end.
  - simpl in |- *.
    intro e.
    ex e quodlibet.
  - simpl in |- *.
    intro e.
    let proof e' := Option.some.injectivity e.
    let proof e'' := Product.introduction.injectivity e'.
    match e'' with | eb erest end.
    leibniz eb in |- *.
    leibniz erest in |- *.
    quod idem est.
Qed.

End forward. (* List.popping.forward *)

Module backward. (* List.popping.backward *)

(* List.popping.backward.specification *)
Lemma specification
  : forall {A : Type} {a : A} {l' : List A} {l : List A},
      l = a :: l' -> pop l = Some (a, l').
Proof.
  intros A a l' l e.
  leibniz e in |- *.
  quod idem est.
Qed.

End backward. (* List.popping.backward *)

(* [pop] answers [Some (a , l')] exactly on [Cons a l']. *)
(* List.popping.specification *)
Theorem specification
  : forall {A : Type} (a : A) (l' : List A) (l : List A),
      pop l = Some (a, l') <-> l = a :: l'.
Proof.
  intros A a l' l.
  divide et impera.
  - ipso (@popping.forward.specification  A a l' l).
  - ipso (@popping.backward.specification A a l' l).
Qed.

(* Projecting a [pop] gives back [head] and [tail]. *)

Module head. (* List.popping.head *)

(* List.popping.head.projection *)
Theorem projection
  : forall {A : Type} (l : List A), Option.map Product.first (pop l) = head l.
Proof.
  intros A l.
  match l with | | a l' end; quod idem est.
Qed.

End head. (* List.popping.head *)

Module tail. (* List.popping.tail *)

(* List.popping.tail.projection *)
Theorem projection
  : forall {A : Type} (l : List A), Option.map Product.second (pop l) = tail l.
Proof.
  intros A l.
  match l with | | a l' end; quod idem est.
Qed.

End tail. (* List.popping.tail *)

End popping. (* List.popping *)

Module zipping. (* List.zipping *)

Module inversion. (* List.zipping.inversion *)

(* Zipping the two halves of an [unzip] rebuilds the list. The other order,
 * [unzip (zip l1 l2)], needs the two lists to be of one length.
 *)
(* List.zipping.inversion.unzipping *)
Theorem unzipping
  : forall {A : Type} {B : Type} (l : List (A * B)),
      zip (Product.first (unzip l)) (Product.second (unzip l)) = l.
Proof.
  intros A B l.
  match l with | | p l' by IH end per List.induction.
  - quod idem est.
  - simpl in |- *.
    simpl unzip in IH.
    simpl in IH.
    leibniz IH in |- *.
    leibniz <- (Product.introduction.surjectivity p) in |- *.
    quod idem est.
Qed.

End inversion. (* List.zipping.inversion *)

(* [zip] stops with the shorter list, so its length is the smaller of the
 * two; each step adds one to both, and addition distributes over [min].
 *)
(* List.zipping.length *)
Theorem length
  : forall {A : Type} {B : Type} (l1 : List A) (l2 : List B),
      length (zip l1 l2) = Nat0.Fast.min (length l1) (length l2).
Proof.
  intros A B l1.
  match l1 with | | a l1' by IH end per List.induction.
  - intros l2.
    match l2 with | | b l2' end.
    + quod idem est.
    + simpl in |- *.
      mutatis mutandis in |- *.
      leibniz (Nat0.minimum.left.annihilation
                (++ Nat0.Fast.convert.into.nat0 (length l2'))%n0) in |- *.
      quod idem est.
  - intros l2.
    match l2 with | | b l2' end.
    + simpl in |- *.
      mutatis mutandis in |- *.
      leibniz (Nat0.minimum.right.annihilation
                (++ Nat0.Fast.convert.into.nat0 (length l1'))%n0) in |- *.
      quod idem est.
    + simpl in |- *.
      leibniz (IH l2') in |- *.
      mutatis mutandis in |- *.
      let x := Nat0.Fast.convert.into.nat0 (length &l1') in |- *.
      let y := Nat0.Fast.convert.into.nat0 (length &l2') in |- *.
      leibniz (Nat0.incrementation.specification (Nat0.min &x &y)) in |- *.
      leibniz (Nat0.minimum.left.distributivity.addition Nat.One &x &y) in |- *.
      leibniz (Nat0.incrementation.specification &x) in |- *.
      leibniz (Nat0.incrementation.specification &y) in |- *.
      quod idem est.
Qed.

(* The laws of [zip.with']: each lifts a law of [f] to lists, element by
 * element. Where the lists differ in length, both sides stop with the
 * shortest, so no law asks for lists of one length.
 *)
Module with'. (* List.zipping.with' *)

(* List.zipping.with'.associativity *)
Theorem associativity
  : forall {A : Type} (f : A -> A -> A),
      (forall (a : A) (b : A) (c : A), f (f a b) c = f a (f b c)) ->
      forall (l : List A) (m : List A) (n : List A),
        zip.with' f (zip.with' f l m) n = zip.with' f l (zip.with' f m n).
Proof.
  intros A f h l.
  match l with | | a l' by IH end per List.induction.
  - intros m n.
    quod idem est.
  - intros m n.
    match m with | | b m' end.
    + quod idem est.
    + match n with | | c n' end.
      * quod idem est.
      * simpl in |- *.
        leibniz (&h &a &b &c), (IH &m' &n') in |- *.
        quod idem est.
Qed.

(* List.zipping.with'.commutativity *)
Theorem commutativity
  : forall {A : Type} {B : Type} (f : A -> A -> B),
      (forall (a : A) (b : A), f a b = f b a) ->
      forall (l : List A) (m : List A), zip.with' f l m = zip.with' f m l.
Proof.
  intros A B f h l.
  match l with | | a l' by IH end per List.induction.
  - intros m.
    match m with | | b m' end; quod idem est.
  - intros m.
    match m with | | b m' end.
    + quod idem est.
    + simpl in |- *.
      leibniz (&h &a &b), (IH &m') in |- *.
      quod idem est.
Qed.

(* [f] applied to each element and to that element under [g]. *)
(* List.zipping.with'.diagonal *)
Theorem diagonal
  : forall {A : Type} {B : Type} (f : A -> A -> B) (g : A -> B),
      (forall (a : A), f a a = g a) ->
      forall (l : List A), zip.with' f l l = map g l.
Proof.
  intros A B f g h l.
  match l with | | a l' by IH end per List.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz (&h &a), IH in |- *.
    quod idem est.
Qed.

Module left. (* List.zipping.with'.left *)

(* With [g a] an identity of [f] on the left of [a], the list under [g]
 * zipped on the left changes nothing.
 *)
(* List.zipping.with'.left.identity *)
Theorem identity
  : forall {A : Type} (f : A -> A -> A) (g : A -> A),
      (forall (a : A), f (g a) a = a) ->
      forall (l : List A), zip.with' f (map g l) l = l.
Proof.
  intros A f g h l.
  match l with | | a l' by IH end per List.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz (&h &a), IH in |- *.
    quod idem est.
Qed.

(* List.zipping.with'.left.distributivity *)
Theorem distributivity
  : forall {A : Type} (f : A -> A -> A) (g : A -> A -> A),
      (forall (a : A) (b : A) (c : A), f a (g b c) = g (f a b) (f a c)) ->
      forall (l : List A) (m : List A) (n : List A),
        zip.with' f l (zip.with' g m n) = zip.with' g (zip.with' f l m) (zip.with' f l n).
Proof.
  intros A f g h l.
  match l with | | a l' by IH end per List.induction.
  - intros m n.
    quod idem est.
  - intros m n.
    match m with | | b m' end.
    + quod idem est.
    + match n with | | c n' end.
      * quod idem est.
      * simpl in |- *.
        leibniz (&h &a &b &c), (IH &m' &n') in |- *.
        quod idem est.
Qed.

End left. (* List.zipping.with'.left *)

Module right. (* List.zipping.with'.right *)

(* List.zipping.with'.right.identity *)
Theorem identity
  : forall {A : Type} (f : A -> A -> A) (g : A -> A),
      (forall (a : A), f a (g a) = a) ->
      forall (l : List A), zip.with' f l (map g l) = l.
Proof.
  intros A f g h l.
  match l with | | a l' by IH end per List.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz (&h &a), IH in |- *.
    quod idem est.
Qed.

(* List.zipping.with'.right.distributivity *)
Theorem distributivity
  : forall {A : Type} (f : A -> A -> A) (g : A -> A -> A),
      (forall (a : A) (b : A) (c : A), f (g b c) a = g (f b a) (f c a)) ->
      forall (m : List A) (n : List A) (l : List A),
        zip.with' f (zip.with' g m n) l = zip.with' g (zip.with' f m l) (zip.with' f n l).
Proof.
  intros A f g h m.
  match m with | | b m' by IH end per List.induction.
  - intros n l.
    quod idem est.
  - intros n l.
    match n with | | c n' end.
    + match l with | | a l' end; quod idem est.
    + match l with | | a l' end.
      * quod idem est.
      * simpl in |- *.
        leibniz (&h &a &b &c), (IH &n' &l') in |- *.
        quod idem est.
Qed.

End right. (* List.zipping.with'.right *)

End with'. (* List.zipping.with' *)

End zipping. (* List.zipping *)

Module unzipping. (* List.unzipping *)

Module inversion. (* List.unzipping.inversion *)

(* Unzipping a [zip] gives the two lists back when they are of one length;
 * [zip] stops with the shorter list, so a longer one is not recovered.
 * Induction on [l1] with [l2] kept in the motive, since [zip] and
 * [length] step on both lists at once.
 *)
(* List.unzipping.inversion.zipping *)
Theorem zipping
  : forall {A : Type} {B : Type} {l1 : List A} {l2 : List B},
      length l1 = length l2 -> unzip (zip l1 l2) = (l1, l2).
Proof.
  intros A B l1.
  match l1 with | | a l1' by IH end per List.induction.
  - intros l2 e.
    match l2 with | | b l2' end.
    + quod idem est.
    + simpl in e.
      let proof e' := symm e.
      mutatis mutandis in &e'.
      let y := Nat0.Fast.convert.into.nat0 (length &l2') in &e'.
      leibniz (Nat0.incrementation.specification &y) in e'.
      leibniz (Nat0.addition.commutativity Nat.One &y) in e'.
      let proof h := Nat0.addition.right.identity.absence &y Nat.One.
      simpl (~ _) in h.
      modus ponens h, e' |- f.
      ex f quodlibet.
  - intros l2 e.
    match l2 with | | b l2' end.
    + simpl in e.
      mutatis mutandis in &e.
      let x := Nat0.Fast.convert.into.nat0 (length &l1') in &e.
      leibniz (Nat0.incrementation.specification &x) in e.
      leibniz (Nat0.addition.commutativity Nat.One &x) in e.
      let proof h := Nat0.addition.right.identity.absence &x Nat.One.
      simpl (~ _) in h.
      modus ponens h, e |- f.
      ex f quodlibet.
    + simpl in e.
      mutatis mutandis in &e.
      leibniz (Nat0.incrementation.specification (Nat0.Fast.convert.into.nat0 (length l1')))
        in e.
      leibniz (Nat0.incrementation.specification (Nat0.Fast.convert.into.nat0 (length l2')))
        in e.
      let proof e' := Nat0.addition.left.cancellation e.
      let proof e' := Nat0.Fast.conversion.injectivity &e'.
      let proof IH' := IH l2' e'.
      simpl unzip in IH'.
      let proof e'' := Product.introduction.injectivity IH'.
      match e'' with | e1 e2 end.
      simpl unzip in |- *.
      simpl in |- *.
      leibniz e1 in |- *.
      leibniz e2 in |- *.
      quod idem est.
Qed.

End inversion. (* List.unzipping.inversion *)

End unzipping. (* List.unzipping *)

Module partitioning. (* List.partitioning *)

(* List.partitioning.specification *)
Theorem specification
  : forall {A : Type} (p : A -> Bool) (l : List A),
      partition p l
      = (filter p l, filter (fun (a : A) . ! p a) l).
Proof.
  intros A p l.
  match l with | | a l' by IH end per List.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz IH in |- *.
    match (p a) with | | end |- pa; quod idem est.
Qed.

End partitioning. (* List.partitioning *)

(* The last law that spells a pair bare; a pair below takes the delimiter [%prod]. *)
Local Close Scope principia_product_scope.

Module indexing. (* List.indexing *)

(* A fact of [Nat0.Fast] that the proofs below share. *)
(* List.indexing.incrementation_order_strict_cancellation *)
Local Lemma incrementation_order_strict_cancellation
  : forall (m : Nat0.Fast) (n : Nat0.Fast), ++ m < ++ n -> m < n.
Proof.
  intros m n lt.
  mutatis mutandis in &lt |- *.
  leibniz (Nat0.incrementation.specification (Nat0.Fast.convert.into.nat0 &m)),
          (Nat0.incrementation.specification (Nat0.Fast.convert.into.nat0 &n)) in &lt.
  ipso (Nat0.addition.order.strict.cancellation Nat.One _ _ &lt).
Qed.

(* [nth] answers exactly for the indices below the length. Each step of the
 * list takes one from the index, so a positive index is written as one more
 * than what is left of it, and the halves lift [IH] through the increment on
 * both sides of the order.
 *)

Module forward. (* List.indexing.forward *)

(* List.indexing.forward.specification *)
Lemma specification
  : forall {A : Type} {l : List A} {i : Nat0.Fast},
      (forsome (a : A), nth l i = Some a) -> i < length l.
Proof.
  intros A l.
  match l with | | b l' by IH end per List.induction.
  - intros i h.
    match h with | a e end.
    ex e quodlibet.
  - intros i h.
    match i with | | p end.
    + simpl in |- *.
      mutatis mutandis in |- *.
      ipso (Nat0.incrementation.order.positivity (Nat0.Fast.convert.into.nat0 (length l'))).
    + lemma step
        : forall (q : Nat.Fast),
            Nat0.Fast.Positive q = ++ Nat0.Fast.sub.saturating (Nat0.Fast.Positive q) 1.
      {
        intros q.
        mutatis mutandis in |- *.
        match (Nat.Fast.convert.into.nat &q) with | | r end.
        - quod idem est.
        - quod idem est.
      }
      lemma lift : forall (m : Nat0.Fast) (n : Nat0.Fast), m < n -> ++ m < ++ n.
      {
        intros m n lt.
        mutatis mutandis in &lt |- *.
        leibniz (Nat0.incrementation.specification (Nat0.Fast.convert.into.nat0 &m)),
                (Nat0.incrementation.specification (Nat0.Fast.convert.into.nat0 &n)) in |- *.
        ipso (Nat0.addition.order.strict.monotonicity Nat.One _ _ &lt).
      }
      simpl in h.
      let proof lt := IH _ h.
      leibniz (&step &p) in |- *.
      simpl in |- *.
      ipso (&lift _ _ &lt).
Qed.

End forward. (* List.indexing.forward *)

Module backward. (* List.indexing.backward *)

(* List.indexing.backward.specification *)
Lemma specification
  : forall {A : Type} {l : List A} {i : Nat0.Fast},
      i < length l -> forsome (a : A), nth l i = Some a.
Proof.
  intros A l.
  match l with | | b l' by IH end per List.induction.
  - intros i h.
    simpl in h.
    mutatis mutandis in &h.
    simpl ( _ < _ )%n0 in h.
    match h with | k e end.
    let proof r := Nat0.addition.right.identity.absence (Nat0.Fast.convert.into.nat0 i) k.
    simpl (~ _) in r.
    modus ponens r, e |- f.
    ex f quodlibet.
  - intros i h.
    match i with | | p end.
    + simpl in |- *.
      exists b.
      quod idem est.
    + lemma step
        : forall (q : Nat.Fast),
            Nat0.Fast.Positive q = ++ Nat0.Fast.sub.saturating (Nat0.Fast.Positive q) 1.
      {
        intros q.
        mutatis mutandis in |- *.
        match (Nat.Fast.convert.into.nat &q) with | | r end.
        - quod idem est.
        - quod idem est.
      }
      leibniz (&step &p) in &h.
      simpl in h.
      let proof lt := incrementation_order_strict_cancellation _ _ &h.
      simpl in |- *.
      ipso (IH _ lt).
Qed.

End backward. (* List.indexing.backward *)

(* List.indexing.specification *)
Theorem specification
  : forall {A : Type} (l : List A) (i : Nat0.Fast),
      (forsome (a : A), nth l i = Some a) <-> i < length l.
Proof.
  intros A l i.
  divide et impera.
  - ipso (@indexing.forward.specification  A l i).
  - ipso (@indexing.backward.specification A l i).
Qed.

(* One step past the head is one step of the index. *)
(* List.indexing.increment *)
Lemma increment
  : forall {A : Type} (a : A) (l : List A) (i : Nat0.Fast), nth (a :: l) (++ i) = nth l i.
Proof.
  intros A a l i.
  lemma back : Nat0.Fast.sub.saturating (++ &i) 1 = &i.
  {
    mutatis mutandis in |- *.
    leibniz (Nat0.incrementation.specification (Nat0.Fast.convert.into.nat0 &i)),
            (Nat0.addition.commutativity Nat.One (Nat0.Fast.convert.into.nat0 &i)) in |- *.
    ipso (Nat0.subtraction.saturating.inversion.addition (Nat0.Fast.convert.into.nat0 &i) Nat.One).
  }
  lemma positive : forsome (q : Nat.Fast), ++ &i = Nat0.Fast.Positive q.
  {
    match &i with | | p end.
    - exists Nat.Fast.Unity.
      quod idem est.
    - exists (Nat.Fast.increment &p).
      quod idem est.
  }
  match &positive with | introduction q e end.
  leibniz &e in &back |- *.
  simpl in |- *.
  leibniz &back in |- *.
  quod idem est.
Qed.

Module left. (* List.indexing.left *)

(* An index below the length of [l1] reads [l1], whatever follows it. *)
(* List.indexing.left.invariance *)
Theorem invariance
  : forall {A : Type} (l1 : List A) (l2 : List A) (i : Nat0.Fast),
      i < length l1 -> nth (l1 ++ l2) i = nth l1 i.
Proof.
  intros A l1 l2.
  match l1 with | | b l' by IH end per List.induction.
  - intros i h.
    simpl in h.
    mutatis mutandis in &h.
    simpl ( _ < _ )%n0 in h.
    match h with | k e end.
    let proof r := Nat0.addition.right.identity.absence (Nat0.Fast.convert.into.nat0 i) k.
    simpl (~ _) in r.
    modus ponens r, e |- f.
    ex f quodlibet.
  - intros i h.
    match i with | | p end.
    + quod idem est.
    + lemma step
        : forall (q : Nat.Fast),
            Nat0.Fast.Positive q = ++ Nat0.Fast.sub.saturating (Nat0.Fast.Positive q) 1.
      {
        intros q.
        mutatis mutandis in |- *.
        match (Nat.Fast.convert.into.nat &q) with | | r end.
        - quod idem est.
        - quod idem est.
      }
      leibniz (&step &p) in &h.
      simpl in h.
      let proof lt := incrementation_order_strict_cancellation _ _ &h.
      simpl in |- *.
      ipso (IH _ lt).
Qed.

End left. (* List.indexing.left *)

Module right. (* List.indexing.right *)

(* An index past [l1] reads [l2], moved down by the length of [l1]. *)
(* List.indexing.right.translation *)
Theorem translation
  : forall {A : Type} (l1 : List A) (l2 : List A) (i : Nat0.Fast),
      nth (l1 ++ l2) (length l1 + i) = nth l2 i.
Proof.
  intros A l1 l2 i.
  match l1 with | | a l' by IH end per List.induction.
  - quod idem est.
  - lemma shift : (++ length &l') + &i = ++ (length &l' + &i).
    {
      mutatis mutandis in |- *.
      let x := Nat0.Fast.convert.into.nat0 (length &l') in |- *.
      let y := Nat0.Fast.convert.into.nat0 &i in |- *.
      euclid ((++ &x) + &y)%n0
        = (Nat.One + &x + &y)%n0     per Nat0.incrementation.specification &x
        = (Nat.One + (&x + &y))%n0   per Nat0.addition.associativity (Nat0.Positive Nat.One) &x &y
        = (++ (&x + &y))%n0          per Nat0.incrementation.specification (&x + &y)%n0.
    }
    lemma facto : nth (&a :: (&l' ++ &l2)) (++ length &l' + &i) = nth &l2 &i.
    {
      leibniz &shift, (indexing.increment a (l' ++ l2) (length l' + i)) in |- *.
      ipso &IH.
    }
    ipso facto.
Qed.

End right. (* List.indexing.right *)

End indexing. (* List.indexing *)

(* A fact of [Nat0.Fast] that the proofs below share. *)
(* List.incrementation_exhaustion *)
Local Lemma incrementation_exhaustion
  : forall (n : Nat0.Fast), n = 0 \/ forsome (j : Nat0.Fast), n = ++ j.
Proof.
  intros n.
  match &n with | | p end.
  - ipso (disjoin (refl Nat0.Fast.Zero), _).
  - lemma facto : forsome (j : Nat0.Fast), Nat0.Fast.Positive &p = ++ j.
    {
      exists (Nat0.Fast.sub.saturating (Nat0.Fast.Positive &p) 1).
      mutatis mutandis in |- *.
      match (Nat.Fast.convert.into.nat &p) with | | r end.
      - quod idem est.
      - quod idem est.
    }
    ipso (disjoin _, facto).
Qed.

Module taking. (* List.taking *)

(* One more to take past the head is one more element kept. *)
(* List.taking.increment *)
Lemma increment
  : forall {A : Type} (a : A) (l : List A) (n : Nat0.Fast), take (++ n) (a :: l) = a :: take n l.
Proof.
  intros A a l n.
  lemma back : Nat0.Fast.sub.saturating (++ &n) 1 = &n.
  {
    mutatis mutandis in |- *.
    leibniz (Nat0.incrementation.specification (Nat0.Fast.convert.into.nat0 &n)),
            (Nat0.addition.commutativity Nat.One (Nat0.Fast.convert.into.nat0 &n)) in |- *.
    ipso (Nat0.subtraction.saturating.inversion.addition (Nat0.Fast.convert.into.nat0 &n) Nat.One).
  }
  lemma positive : forsome (q : Nat.Fast), ++ &n = Nat0.Fast.Positive q.
  {
    match &n with | | p end.
    - exists Nat.Fast.Unity.
      quod idem est.
    - exists (Nat.Fast.increment &p).
      quod idem est.
  }
  match &positive with | introduction q e end.
  leibniz &e in &back |- *.
  simpl in |- *.
  leibniz &back in |- *.
  quod idem est.
Qed.

(* List.taking.length *)
Theorem length
  : forall {A : Type} (l : List A) (n : Nat0.Fast),
      length (take n l) = Nat0.Fast.min n (length l).
Proof.
  intros A l.
  match l with | | a l' by IH end per List.induction.
  - intros n.
    simpl in |- *.
    mutatis mutandis in |- *.
    leibniz (Nat0.minimum.right.annihilation (Nat0.Fast.convert.into.nat0 n)) in |- *.
    quod idem est.
  - intros n.
    match (incrementation_exhaustion &n) with | zero | positive end.
    + leibniz &zero in |- *.
      simpl in |- *.
      mutatis mutandis in |- *.
      leibniz (Nat0.minimum.left.annihilation
                (++ Nat0.Fast.convert.into.nat0 (length l'))%n0) in |- *.
      quod idem est.
    + match &positive with | introduction j e end.
      leibniz &e in |- *.
      leibniz (taking.increment &a &l' &j) in |- *.
      simpl in |- *.
      leibniz (IH &j) in |- *.
      mutatis mutandis in |- *.
      let x := Nat0.Fast.convert.into.nat0 &j in |- *.
      let y := Nat0.Fast.convert.into.nat0 (length &l') in |- *.
      euclid (++ Nat0.min &x &y)%n0
        = (Nat.One + Nat0.min &x &y)%n0
            per Nat0.incrementation.specification (Nat0.min &x &y)
        = (Nat0.min (Nat.One + &x) (Nat.One + &y))%n0
            per Nat0.minimum.left.distributivity.addition Nat.One &x &y
        = (Nat0.min (Nat.One + &x) (++ &y))%n0   per Nat0.incrementation.specification &y
        = (Nat0.min (++ &x) (++ &y))%n0          per Nat0.incrementation.specification &x.
Qed.

(* Taking as many as there are keeps them all. *)
(* List.taking.identity *)
Theorem identity : forall {A : Type} (l : List A), take (List.length l) l = l.
Proof.
  intros A l.
  match l with | | a l' by IH end per List.induction.
  - quod idem est.
  - lemma facto : take (++ List.length &l') (&a :: &l') = &a :: &l'.
    {
      leibniz (taking.increment a l' (List.length l')), IH in |- *.
      quod idem est.
    }
    ipso facto.
Qed.

End taking. (* List.taking *)

Module dropping. (* List.dropping *)

(* List.dropping.length *)
Theorem length
  : forall {A : Type} (l : List A) (n : Nat0.Fast),
      length (drop n l) = Nat0.Fast.sub.saturating (length l) n.
Proof.
  intros A l.
  lemma past : forall (b : A) (m : List A) (k : Nat0.Fast), drop (++ k) (b :: m) = drop k m.
  {
    intros b m k.
    lemma back : Nat0.Fast.sub.saturating (++ &k) 1 = &k.
    {
      mutatis mutandis in |- *.
      leibniz (Nat0.incrementation.specification (Nat0.Fast.convert.into.nat0 &k)),
              (Nat0.addition.commutativity Nat.One (Nat0.Fast.convert.into.nat0 &k)) in |- *.
      ipso
        (Nat0.subtraction.saturating.inversion.addition (Nat0.Fast.convert.into.nat0 &k) Nat.One).
    }
    lemma positive : forsome (q : Nat.Fast), ++ &k = Nat0.Fast.Positive q.
    {
      match &k with | | p end.
      - exists Nat.Fast.Unity.
        quod idem est.
      - exists (Nat.Fast.increment &p).
        quod idem est.
    }
    match &positive with | introduction q e end.
    leibniz &e in &back |- *.
    simpl in |- *.
    leibniz &back in |- *.
    quod idem est.
  }
  match l with | | a l' by IH end per List.induction.
  - intros n.
    match &n with | | p end;
      quod idem est.
  - intros n.
    match (incrementation_exhaustion &n) with | zero | positive end.
    + leibniz &zero in |- *.
      simpl in |- *.
      mutatis mutandis in |- *.
      leibniz (Nat0.subtraction.saturating.right.identity
                (++ Nat0.Fast.convert.into.nat0 (length l'))%n0) in |- *.
      quod idem est.
    + match &positive with | introduction j e end.
      leibniz &e in |- *.
      leibniz (&past &a &l' &j) in |- *.
      leibniz (IH &j) in |- *.
      simpl in |- *.
      mutatis mutandis in |- *.
      let x := Nat0.Fast.convert.into.nat0 &j in |- *.
      let y := Nat0.Fast.convert.into.nat0 (length &l') in |- *.
      leibniz (Nat0.incrementation.specification &x),
              (Nat0.incrementation.specification &y),
              (Nat0.subtraction.saturating.cancellation Nat.One &y &x) in |- *.
      quod idem est.
Qed.

(* Dropping none keeps them all. *)
(* List.dropping.identity *)
Theorem identity : forall {A : Type} (l : List A), drop Nat0.Fast.Zero l = l.
Proof.
  intros A l.
  match l with | | a l' end; quod idem est.
Qed.

Module while. (* List.dropping.while *)

(* What [drop.while p] leaves of [l] is a suffix of [l]. *)
(* List.dropping.while.suffix *)
Theorem suffix
  : forall {A : Type} (p : A -> Bool) (l : List A),
      forsome (q : List A), l = q ++ drop.while p l.
Proof.
  intros A p l.
  match &l with | | a l' by IH end per List.induction.
  - exists [].
    quod idem est.
  - simpl in |- *.
    match (&p &a) with | | end.
    + match &IH with | introduction q e end.
      exists (&a :: &q).
      simpl in |- *.
      leibniz <- &e in |- *.
      quod idem est.
    + exists [].
      quod idem est.
Qed.

End while. (* List.dropping.while *)

End dropping. (* List.dropping *)

Module splitting. (* List.splitting *)

(* List.splitting.decomposition *)
Theorem decomposition
  : forall {A : Type} (l : List A) (n : Nat0.Fast),
      take n l ++ drop n l = l.
Proof.
  intros A l.
  match l with | | a l' by IH end per List.induction.
  - intros n.
    quod idem est.
  - intros n.
    match n with | | p end.
    + quod idem est.
    + simpl in |- *.
      leibniz (IH (Nat0.Fast.sub.saturating (Nat0.Fast.Positive p) 1)) in |- *.
      quod idem est.
Qed.

End splitting. (* List.splitting *)

Module replication. (* List.replication *)

(* [replicate] reads its count from the bits; [replicate.nat] walks it in unary. *)
(* List.replication.specification *)
Theorem specification
  : forall {A : Type} (q : Nat.Fast) (a : A),
      replicate (Nat0.Fast.Positive q) a = replicate.nat (Nat.Fast.convert.into.nat q) a.
Proof.
  intros A q a.
  lemma split
    : forall (m : Nat) (k : Nat),
        replicate.nat (m + k)%n &a = concat (replicate.nat m &a) (replicate.nat k &a).
  {
    intros m k.
    match m with | | m' by IH end per Nat.induction.
    - quod idem est.
    - simpl in |- *.
      leibniz &IH in |- *.
      quod idem est.
  }
  simpl replicate in |- *.
  match q with | Unity | AppendZero (b by IH) | AppendOne (b by IH) end
    per Nat.Fast.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz (&split (Nat.Fast.convert.into.nat &b) (Nat.Fast.convert.into.nat &b)), &IH
      in |- *.
    quod idem est.
  - simpl in |- *.
    leibniz (&split (Nat.Fast.convert.into.nat &b) (Nat.Fast.convert.into.nat &b)), &IH
      in |- *.
    quod idem est.
Qed.

(* The list for [b :: 0] is the list for [b] twice, and the list for [b :: 1]
 * one element more, so the length follows the bits.
 *)
(* List.replication.length *)
Theorem length
  : forall {A : Type} (n : Nat0.Fast) (a : A), length (replicate n a) = n.
Proof.
  intros A n a.
  lemma even
    : forall (r : List A) (q : Nat.Fast),
        length r = Nat0.Fast.Positive q
        -> length (r ++ r) = Nat0.Fast.Positive (Nat.Fast.AppendZero q).
  {
    intros r q e.
    leibniz (length.additivity.over.concatenation &r &r), &e in |- *.
    mutatis mutandis in |- *.
    quod idem est.
  }
  lemma odd
    : forall (r : List A) (q : Nat.Fast),
        length r = Nat0.Fast.Positive q
        -> length (&a :: (r ++ r)) = Nat0.Fast.Positive (Nat.Fast.AppendOne q).
  {
    intros r q e.
    simpl in |- *.
    leibniz (length.additivity.over.concatenation &r &r), &e in |- *.
    mutatis mutandis in |- *.
    quod idem est.
  }
  match n with | | p end.
  - quod idem est.
  - simpl replicate in |- *.
    match p with | Unity | AppendZero (p' by IH) | AppendOne (p' by IH) end per Nat.Fast.induction.
    + quod idem est.
    + ipso (&even _ _ &IH).
    + ipso (&odd _ _ &IH).
Qed.

End replication. (* List.replication *)

Module sum. (* List.sum *)

Module additivity. (* List.sum.additivity *)

Module over. (* List.sum.additivity.over *)

(* List.sum.additivity.over.concatenation *)
Theorem concatenation
  : forall (l1 : List Nat0.Fast) (l2 : List Nat0.Fast),
      sum (l1 ++ l2) = sum l1 + sum l2.
Proof.
  intros l1 l2.
  simpl sum in |- *.
  match l1 with | | a l1' by IH end per List.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz IH in |- *.
    leibniz (Nat0.Fast.addition.associativity
              a (fold.right Nat0.Fast.add Nat0.Fast.Zero l1')
              (fold.right Nat0.Fast.add Nat0.Fast.Zero l2))
      in |- *.
    quod idem est.
Qed.

End over. (* List.sum.additivity.over *)

End additivity. (* List.sum.additivity *)

End sum. (* List.sum *)

Module product. (* List.product *)

Module multiplicativity. (* List.product.multiplicativity *)

Module over. (* List.product.multiplicativity.over *)

(* List.product.multiplicativity.over.concatenation *)
Theorem concatenation
  : forall (l1 : List Nat0.Fast) (l2 : List Nat0.Fast),
      product (l1 ++ l2) = product l1 * product l2.
Proof.
  intros l1 l2.
  simpl product in |- *.
  match l1 with | | a l1' by IH end per List.induction.
  - leibniz (concatenation.left.identity l2) in |- *.
    lemma facto
      : fold.right Nat0.Fast.mul 1 &l2
        = 1 * fold.right Nat0.Fast.mul 1 &l2.
    {
      match (Nat0.Fast.multiplication.identity (fold.right Nat0.Fast.mul 1 &l2)) with
      | left _ end.
      leibniz &left in |- *.
      quod idem est.
    }
    ipso facto.
  - simpl in |- *.
    leibniz IH in |- *.
    leibniz (Nat0.Fast.multiplication.associativity
              a (fold.right Nat0.Fast.mul 1 l1')
              (fold.right Nat0.Fast.mul 1 l2)) in |- *.
    quod idem est.
Qed.

End over. (* List.product.multiplicativity.over *)

End multiplicativity. (* List.product.multiplicativity *)

End product. (* List.product *)

Module counting. (* List.counting *)

(* List.counting.specification *)
Theorem specification
  : forall {A : Type} (p : A -> Bool) (l : List A), count p l = length (filter p l).
Proof.
  intros A p l.
  match l with | | a l' by IH end per List.induction.
  - quod idem est.
  - simpl in |- *.
    match (p a) with | | end.
    + simpl in |- *.
      leibniz IH in |- *.
      quod idem est.
    + ipso IH.
Qed.

Module additivity. (* List.counting.additivity *)

Module over. (* List.counting.additivity.over *)

(* List.counting.additivity.over.concatenation *)
Theorem concatenation
  : forall {A : Type} (p : A -> Bool) (l1 : List A) (l2 : List A),
      count p (l1 ++ l2) = count p l1 + count p l2.
Proof.
  intros A p l1 l2.
  match &l1 with | | a l1' by IH end per List.induction.
  - quod idem est.
  - simpl in |- *.
    match (&p &a) with | | end.
    + leibniz &IH in |- *.
      mutatis mutandis in |- *.
      let x := Nat0.Fast.convert.into.nat0 (count &p &l1') in |- *.
      let y := Nat0.Fast.convert.into.nat0 (count &p &l2) in |- *.
      leibniz (Nat0.incrementation.specification (&x + &y)%n0),
              (Nat0.incrementation.specification &x),
              (Nat0.addition.associativity Nat.One &x &y) in |- *.
      quod idem est.
    + ipso &IH.
Qed.

End over. (* List.counting.additivity.over *)

End additivity. (* List.counting.additivity *)

(* The list for [b :: 0] is the list for [b] twice, and the list for [b :: 1]
 * one element more, so the count follows the bits, all or none of them
 * counted.
 *)
(* List.counting.replication *)
Theorem replication
  : forall {A : Type} (p : A -> Bool) (n : Nat0.Fast) (a : A),
      count p (replicate n a) = Support.iverson Nat0.Fast.Zero n (p a).
Proof.
  intros A p n a.
  match (&p &a) with | | end |- c.
  - simpl Support.iverson in |- *.
    lemma even
      : forall (r : List A) (q : Nat.Fast),
          count &p r = Nat0.Fast.Positive q
          -> count &p (r ++ r) = Nat0.Fast.Positive (Nat.Fast.AppendZero q).
    {
      intros r q e.
      leibniz (counting.additivity.over.concatenation &p &r &r), &e in |- *.
      mutatis mutandis in |- *.
      quod idem est.
    }
    lemma odd
      : forall (r : List A) (q : Nat.Fast),
          count &p r = Nat0.Fast.Positive q
          -> count &p (&a :: (r ++ r)) = Nat0.Fast.Positive (Nat.Fast.AppendOne q).
    {
      intros r q e.
      simpl in |- *.
      leibniz &c in |- *.
      simpl in |- *.
      leibniz (counting.additivity.over.concatenation &p &r &r), &e in |- *.
      mutatis mutandis in |- *.
      quod idem est.
    }
    match &n with | | k end.
    + quod idem est.
    + simpl replicate in |- *.
      match k with | Unity | AppendZero (k' by IH) | AppendOne (k' by IH) end
        per Nat.Fast.induction.
      * simpl in |- *.
        leibniz &c in |- *.
        quod idem est.
      * ipso (&even _ _ &IH).
      * ipso (&odd _ _ &IH).
  - simpl Support.iverson in |- *.
    lemma even
      : forall (r : List A), count &p r = 0 -> count &p (r ++ r) = 0.
    {
      intros r e.
      leibniz (counting.additivity.over.concatenation &p &r &r), &e in |- *.
      quod idem est.
    }
    lemma odd
      : forall (r : List A), count &p r = 0 -> count &p (&a :: (r ++ r)) = 0.
    {
      intros r e.
      simpl in |- *.
      leibniz &c in |- *.
      leibniz (counting.additivity.over.concatenation &p &r &r), &e in |- *.
      quod idem est.
    }
    match &n with | | k end.
    + quod idem est.
    + simpl replicate in |- *.
      match k with | Unity | AppendZero (k' by IH) | AppendOne (k' by IH) end
        per Nat.Fast.induction.
      * simpl in |- *.
        leibniz &c in |- *.
        quod idem est.
      * ipso (&even _ &IH).
      * ipso (&odd _ &IH).
Qed.

Module zero. (* List.counting.zero *)

(* List.counting.zero.specification *)
Theorem specification
  : forall {A : Type} (p : A -> Bool) (l : List A),
      count p l = Nat0.Fast.Zero <-> All (fun (a : A) . p a = false) l.
Proof.
  intros A p l.
  match l with | | a l' by IH end per List.induction.
  - simpl in |- *.
    divide et impera.
    + intro e.
      ipso I.
    + intro v.
      quod idem est.
  - simpl in |- *.
    match (p a) with | | end.
    + divide et impera.
      * intro e.
        mutatis mutandis in &e.
        let x := Nat0.Fast.convert.into.nat0 (count &p &l') in &e.
        leibniz (Nat0.incrementation.specification &x) in e.
        leibniz (Nat0.addition.commutativity Nat.One &x) in e.
        let proof r := Nat0.addition.right.identity.absence &x Nat.One.
        simpl (~ _) in r.
        modus ponens r, e |- f.
        ex f quodlibet.
      * intro c.
        match c with | e f end.
        ex e quodlibet.
    + divide et impera.
      * intro e.
        modus aequans IH, e |- all'.
        ipso (conjoin (refl false), all').
      * intro c.
        match c with | e all' end.
        ipso (modus aequans IH, all').
Qed.

End zero. (* List.counting.zero *)

End counting. (* List.counting *)

Module sortedness. (* List.sortedness *)

(* [a] between two sorted lists, all of the left one before [a] and all of
 * the right one after it: transitivity carries each element of the left
 * past [a] to every element of the right.
 *)
(* List.sortedness.concatenation *)
Theorem concatenation
  : forall {A : Type} (le : A -> A -> Bool),
      (forall (a : A) (b : A) (c : A), le a b = true -> le b c = true -> le a c = true) ->
      forall (l : List A) (a : A) (m : List A),
        Sorted le l -> Sorted le m ->
        All (fun (b : A) . le b a = true) l -> All (fun (b : A) . le a b = true) m ->
        Sorted le (l ++ a :: m).
Proof.
  intros A le transitive l a m.
  match &l with | | b l' by IH end per List.induction.
  - intros sl sm al am.
    simpl in |- *.
    ipso (conjoin &am, &sm).
  - intros sl sm al am.
    let proof sl0 := simpl &sl.
    match &sl0 with | bl sl' end.
    let proof al0 := simpl &al.
    match &al0 with | ba al' end.
    simpl in |- *.
    divide et impera.
    + lemma bm : All (fun (c : &A) . &le &b c = true) &m.
      {
        ipso
          (quantification.all.monotonicity
            (fun (c : &A) (e : &le &a c = true) . &transitive &b &a c &ba e) &am).
      }
      let proof bam : All (fun (c : &A) . &le &b c = true) (&a :: &m) := conjoin &ba, &bm.
      ipso (quantification.all.backward.distributivity.over.concatenation (conjoin &bl, &bam)).
    + ipso (&IH &sl' &sm &al' &am).
Qed.

(* List.sortedness.mapping *)
Theorem mapping
  : forall {A : Type} {B : Type} (le : B -> B -> Bool) (f : A -> B) (l : List A),
      Sorted le (map f l) <-> Sorted (fun (a : A) (b : A) . le (f a) (f b)) l.
Proof.
  intros A B le f l.
  lemma under
    : forall (P : &B -> Prop) (k : List &A),
        All P (map &f k) <-> All (fun (a : &A) . P (&f a)) k.
  {
    intros P k.
    match &k with | | a k' by IH end per List.induction.
    - simpl in |- *.
      ipso (Biconditional.reflexivity _).
    - simpl in |- *.
      divide et impera.
      + intro w.
        match &w with | pa rest end.
        ipso (conjoin &pa, (modus aequans &IH, &rest)).
      + intro w.
        match &w with | pa rest end.
        ipso (conjoin &pa, (modus aequans &IH, &rest)).
  }
  match &l with | | a l' by IH end per List.induction.
  - simpl in |- *.
    ipso (Biconditional.reflexivity _).
  - simpl in |- *.
    let proof q := &under (fun (b : &B) . &le (&f &a) b = true) &l'.
    divide et impera.
    + intro w.
      match &w with | al sl end.
      ipso (conjoin (modus aequans &q, &al), (modus aequans &IH, &sl)).
    + intro w.
      match &w with | al sl end.
      ipso (conjoin (modus aequans &q, &al), (modus aequans &IH, &sl)).
Qed.

(* List.sortedness.filtering *)
Theorem filtering
  : forall {A : Type} (le : A -> A -> Bool) (p : A -> Bool) (l : List A),
      Sorted le l -> Sorted le (filter p l).
Proof.
  intros A le p l.
  match &l with | | a l' by IH end per List.induction.
  - intro s.
    ipso &s.
  - intro s.
    simpl in &s.
    match &s with | al sl end.
    simpl in |- *.
    match (&p &a) with | | end.
    + simpl in |- *.
      lemma below : forall (b : &A), filter &p &l' contains_member b -> &le &a b = true.
      {
        intros b c.
        let proof m := modus aequans (filtering.specification &p b &l'), &c.
        match &m with | cb _ end.
        ipso (quantification.all.forward.specification &al b &cb).
      }
      ipso (conjoin (quantification.all.backward.specification &below), (&IH &sl)).
    + ipso (&IH &sl).
Qed.

(* Under a strict order, the first element of a sorted list is the least
 * one, so two sorted lists of the same elements begin alike and, by
 * induction, agree throughout.
 *)
(* List.sortedness.uniqueness *)
Theorem uniqueness
  : forall {A : Type} (lt : A -> A -> Bool),
      (forall (a : A), lt a a = false) ->
      (forall (a : A) (b : A) (c : A), lt a b = true -> lt b c = true -> lt a c = true) ->
      forall (l1 : List A) (l2 : List A),
        Sorted lt l1 -> Sorted lt l2 ->
        (forall (a : A), l1 contains_member a <-> l2 contains_member a) ->
        l1 = l2.
Proof.
  intros A lt irreflexive transitive l1.
  match &l1 with | | a l1' by IH end per List.induction.
  - intros l2 s1 s2 same.
    match &l2 with | | b l2' end.
    + quod idem est.
    + lemma held : (&b :: &l2') contains_member &b.
      {
        simpl in |- *.
        ipso (disjoin (Identity.reflexivity &b), _).
      }
      let proof c := modus aequans (&same &b), &held.
      ex &c quodlibet.
  - intros l2 s1 s2 same.
    lemma held : (&a :: &l1') contains_member &a.
    {
      simpl in |- *.
      ipso (disjoin (Identity.reflexivity &a), _).
    }
    match &l2 with | | b l2' end.
    + let proof c := modus aequans (&same &a), &held.
      ex &c quodlibet.
    + simpl in &s1.
      match &s1 with | a1 s1' end.
      simpl in &s2.
      match &s2 with | b2 s2' end.
      lemma ab : &a = &b.
      {
        let proof ain := modus aequans (&same &a), &held.
        simpl in &ain.
        match &ain with | e | ain' end.
        - ipso &e.
        - let proof ba := quantification.all.forward.specification &b2 &a &ain'.
          lemma bheld : (&b :: &l2') contains_member &b.
          {
            simpl in |- *.
            ipso (disjoin (Identity.reflexivity &b), _).
          }
          let proof bin := modus aequans (&same &b), &bheld.
          simpl in &bin.
          match &bin with | e | bin' end.
          + ipso &e.
          + let proof ab' := quantification.all.forward.specification &a1 &b &bin'.
            let proof aa := &transitive &a &b &a &ab' &ba.
            leibniz (&irreflexive &a) in &aa.
            ex &aa quodlibet.
      }
      lemma same' : forall (x : &A), &l1' contains_member x <-> &l2' contains_member x.
      {
        intro x.
        divide et impera.
        - intro c.
          lemma c1 : (&a :: &l1') contains_member x.
          {
            simpl in |- *.
            ipso (disjoin _, &c).
          }
          let proof c2 := modus aequans (&same x), &c1.
          simpl in &c2.
          match &c2 with | e | c3 end.
          + let proof ax : &lt &a x = true
              := quantification.all.forward.specification &a1 x &c.
            leibniz &e, <- &ab in &ax.
            leibniz (&irreflexive &a) in &ax.
            ex &ax quodlibet.
          + ipso &c3.
        - intro c.
          lemma c1 : (&b :: &l2') contains_member x.
          {
            simpl in |- *.
            ipso (disjoin _, &c).
          }
          let proof c2 := modus aequans (&same x), &c1.
          simpl in &c2.
          match &c2 with | e | c3 end.
          + let proof bx : &lt &b x = true
              := quantification.all.forward.specification &b2 x &c.
            leibniz &e, &ab in &bx.
            leibniz (&irreflexive &b) in &bx.
            ex &bx quodlibet.
          + ipso &c3.
      }
      leibniz &ab, (&IH &l2' &s1' &s2' &same') in |- *.
      quod idem est.
Qed.

End sortedness. (* List.sortedness *)

Module insertion. (* List.insertion *)

Module preservation. (* List.insertion.preservation *)

(* List.insertion.preservation.all *)
Lemma all
  : forall {A : Type} (le : A -> A -> Bool) (P : A -> Prop) (a : A) (l : List A),
      P a -> All P l -> All P (insert le a l).
Proof.
  intros A le P a l pa.
  match l with | | b l' by IH end per List.induction.
  - simpl in |- *.
    intro v.
    ipso (conjoin pa, v).
  - simpl in |- *.
    intro c.
    match c with | pb all' end.
    match (le a b) with | | end.
    + simpl in |- *.
      ipso (conjoin pa, (conjoin pb, all')).
    + simpl in |- *.
      ipso (conjoin pb, (IH all')).
Qed.

End preservation. (* List.insertion.preservation *)

(* List.insertion.sortedness *)
Lemma sortedness
  : forall {A : Type} {le : A -> A -> Bool},
      (forall (a : A) (b : A), le a b = true \/ le b a = true) ->
      (forall (a : A) (b : A) (c : A),
        le a b = true -> le b c = true -> le a c = true) ->
      forall (a : A) (l : List A), Sorted le l -> Sorted le (insert le a l).
Proof.
  intros A le total transitive a l.
  match l with | | b l' by IH end per List.induction.
  - simpl in |- *.
    intro v.
    ipso (conjoin v, v).
  - simpl in |- *.
    intro s.
    match s with | below sorted' end.
    match (le a b) with | | end |- c.
    + simpl in |- *.
      let proof below_a := quantification.all.monotonicity
                    (fun (x : A) (h : le b x = true) . transitive a b x c h) below.
      let proof facto := conjoin
        (conjoin c, below_a),
        (conjoin below, sorted').
      ipso facto.
    + simpl in |- *.
      let proof t := total a b.
      match t with | ab | ba end.
      * leibniz c in ab.
        ex ab quodlibet.
      * let proof facto := conjoin
          (insertion.preservation.all
              le (fun (x : A) . le b x = true) a l' ba below),
          (IH sorted').
        ipso facto.
Qed.

(* [insert] adds exactly its element to the members. *)

Module forward. (* List.insertion.forward *)

(* List.insertion.forward.membership *)
Lemma membership
  : forall {A : Type} {le : A -> A -> Bool} {a : A} {b : A} {l : List A},
      insert le a l contains_member b -> b = a \/ l contains_member b.
Proof.
  intros A le a b l.
  match l with | | c l' by IH end per List.induction.
  - simpl in |- *.
    intro h.
    ipso h.
  - simpl in |- *.
    match (le a c) with | | end.
    + simpl in |- *.
      intro h.
      ipso h.
    + simpl in |- *.
      intro h.
      match h with | e | h' end.
      * ipso (disjoin _, (disjoin e, _)).
      * modus ponens IH, h' |- h''.
        match h'' with | e | h''' end.
        { ipso (disjoin e, _). }
        { ipso (disjoin _, (disjoin _, h''')). }
Qed.

End forward. (* List.insertion.forward *)

Module backward. (* List.insertion.backward *)

(* List.insertion.backward.membership *)
Lemma membership
  : forall {A : Type} (le : A -> A -> Bool) (a : A) (b : A) (l : List A),
      b = a \/ l contains_member b -> insert le a l contains_member b.
Proof.
  intros A le a b l.
  match l with | | c l' by IH end per List.induction.
  - simpl in |- *.
    intro h.
    ipso h.
  - simpl in |- *.
    match (le a c) with | | end.
    + simpl in |- *.
      intro h.
      ipso h.
    + simpl in |- *.
      intro h.
      match h with | e | h' end.
      * ipso (disjoin _, (IH (disjoin e, _))).
      * match h' with | e | h'' end.
        { ipso (disjoin e, _). }
        { ipso (disjoin _, (IH (disjoin _, h''))). }
Qed.

End backward. (* List.insertion.backward *)

(* List.insertion.membership *)
Theorem membership
  : forall {A : Type} (le : A -> A -> Bool) (a : A) (b : A) (l : List A),
      insert le a l contains_member b <-> b = a \/ l contains_member b.
Proof.
  intros A le a b l.
  divide et impera.
  - ipso (@insertion.forward.membership  A le a b l).
  - ipso (insertion.backward.membership le a b l).
Qed.

(* List.insertion.length *)
Lemma length
  : forall {A : Type} (le : A -> A -> Bool) (a : A) (l : List A),
      length (insert le a l) = ++ length l.
Proof.
  intros A le a l.
  match l with | | b l' by IH end per List.induction.
  - quod idem est.
  - simpl in |- *.
    match (le a b) with | | end.
    + quod idem est.
    + simpl in |- *.
      leibniz IH in |- *.
      quod idem est.
Qed.

(* List.insertion.count *)
Lemma count
  : forall {A : Type} (le : A -> A -> Bool) (p : A -> Bool) (a : A) (l : List A),
      count p (insert le a l) = count p (a :: l).
Proof.
  intros A le p a l.
  match &l with | | b l' by IH end per List.induction.
  - quod idem est.
  - simpl in |- *.
    match (&le &a &b) with | | end.
    + quod idem est.
    + simpl in |- *.
      leibniz &IH in |- *.
      simpl in |- *.
      match (&p &a) with | | end; match (&p &b) with | | end; quod idem est.
Qed.

End insertion. (* List.insertion *)

Module merging. (* List.merging *)

(* List.merging.membership *)
Theorem membership
  : forall {A : Type} (le : A -> A -> Bool) (l1 : List A) (l2 : List A) (b : A),
      merge le l1 l2 contains_member b
      <-> l1 contains_member b \/ l2 contains_member b.
Proof.
  intros A le l1.
  match &l1 with | | a l1' by IH1 end per List.induction.
  - intros l2 b.
    simpl in |- *.
    divide et impera.
    + intro h.
      ipso (disjoin _, &h).
    + intro h.
      match &h with | f | h' end.
      * ex &f quodlibet.
      * ipso &h'.
  - intros l2.
    match &l2 with | | c l2' by IH2 end per List.induction.
    + intros b.
      simpl in |- *.
      divide et impera.
      * intro h.
        ipso (disjoin &h, _).
      * intro h.
        match &h with | h' | f end.
        -- ipso &h'.
        -- ex &f quodlibet.
    + intros b.
      simpl in |- *.
      match (&le &a &c) with | | end.
      * simpl in |- *.
        let proof m := &IH1 (&c :: &l2') &b.
        divide et impera.
        -- intro h.
          match &h with | e | h' end.
          ++ ipso (disjoin (disjoin &e, _), _).
          ++ match (modus aequans &m, &h') with | k1 | k2 end.
            ** ipso (disjoin (disjoin _, &k1), _).
            ** ipso (disjoin _, &k2).
        -- intro h.
          match &h with | h1 | h2 end.
          ++ match &h1 with | e | h1' end.
            ** ipso (disjoin &e, _).
            ** ipso (disjoin _, (modus aequans &m, (disjoin &h1', _))).
          ++ ipso (disjoin _, (modus aequans &m, (disjoin _, &h2))).
      * simpl in |- *.
        let proof m := &IH2 &b.
        divide et impera.
        -- intro h.
          match &h with | e | h' end.
          ++ ipso (disjoin _, (disjoin &e, _)).
          ++ match (modus aequans &m, &h') with | k1 | k2 end.
            ** ipso (disjoin &k1, _).
            ** ipso (disjoin _, (disjoin _, &k2)).
        -- intro h.
          match &h with | h1 | h2 end.
          ++ ipso (disjoin _, (modus aequans &m, (disjoin &h1, _))).
          ++ match &h2 with | e | h2' end.
            ** ipso (disjoin &e, _).
            ** ipso (disjoin _, (modus aequans &m, (disjoin _, &h2'))).
Qed.

(* List.merging.length *)
Theorem length
  : forall {A : Type} (le : A -> A -> Bool) (l1 : List A) (l2 : List A),
      length (merge le l1 l2) = length l1 + length l2.
Proof.
  intros A le l1.
  match &l1 with | | a l1' by IH1 end per List.induction.
  - intros l2.
    quod idem est.
  - intros l2.
    match &l2 with | | c l2' by IH2 end per List.induction.
    + simpl in |- *.
      match (Nat0.Fast.addition.identity (++ length &l1')) with | _ r end.
      leibniz &r in |- *.
      quod idem est.
    + simpl in |- *.
      match (&le &a &c) with | | end.
      * simpl in |- *.
        let proof h := &IH1 (&c :: &l2').
        simpl in &h.
        leibniz &h in |- *.
        mutatis mutandis in |- *.
        let x := Nat0.Fast.convert.into.nat0 (length &l1') in |- *.
        let y := Nat0.Fast.convert.into.nat0 (length &l2') in |- *.
        euclid (++ (&x + ++ &y))%n0
          = (Nat.One + (&x + ++ &y))%n0   per Nat0.incrementation.specification (&x + ++ &y)%n0
          = (Nat.One + &x + ++ &y)%n0
              per Nat0.addition.associativity (Nat0.Positive Nat.One) &x (++ &y)%n0
          = (++ &x + ++ &y)%n0            per Nat0.incrementation.specification &x.
      * simpl in &IH2 |- *.
        leibniz &IH2 in |- *.
        mutatis mutandis in |- *.
        let x := Nat0.Fast.convert.into.nat0 (length &l1') in |- *.
        let y := Nat0.Fast.convert.into.nat0 (length &l2') in |- *.
        leibniz (Nat0.incrementation.specification (++ &x + &y)%n0),
                (Nat0.incrementation.specification &y) in |- *.
        ipso (Nat0.addition.left.commutativity (Nat0.Positive Nat.One) (++ &x)%n0 &y).
Qed.

(* List.merging.count *)
Theorem count
  : forall {A : Type} (le : A -> A -> Bool) (p : A -> Bool) (l1 : List A) (l2 : List A),
      count p (merge le l1 l2) = count p l1 + count p l2.
Proof.
  intros A le p l1.
  lemma left_incrementation : forall (x : Nat0.Fast) (y : Nat0.Fast), ++ (x + y) = ++ x + y.
  {
    intros x y.
    mutatis mutandis in |- *.
    let u := Nat0.Fast.convert.into.nat0 &x in |- *.
    let v := Nat0.Fast.convert.into.nat0 &y in |- *.
    leibniz (Nat0.incrementation.specification (&u + &v)%n0),
            (Nat0.incrementation.specification &u),
            (Nat0.addition.associativity Nat.One &u &v) in |- *.
    quod idem est.
  }
  lemma right_incrementation : forall (x : Nat0.Fast) (y : Nat0.Fast), ++ (x + y) = x + ++ y.
  {
    intros x y.
    mutatis mutandis in |- *.
    let u := Nat0.Fast.convert.into.nat0 &x in |- *.
    let v := Nat0.Fast.convert.into.nat0 &y in |- *.
    leibniz (Nat0.incrementation.specification (&u + &v)%n0),
            (Nat0.incrementation.specification &v) in |- *.
    ipso (Nat0.addition.left.commutativity (Nat0.Positive Nat.One) &u &v).
  }
  match &l1 with | | a l1' by IH1 end per List.induction.
  - intros l2.
    quod idem est.
  - intros l2.
    match &l2 with | | c l2' by IH2 end per List.induction.
    + match (Nat0.Fast.addition.identity (count &p (&a :: &l1'))) with | _ r end.
      ipso &r.
    + simpl in |- *.
      match (&le &a &c) with | | end.
      * simpl in |- *.
        let proof h := &IH1 (&c :: &l2').
        simpl in &h.
        leibniz &h in |- *.
        match (&p &a) with | | end; match (&p &c) with | | end;
          try [quod idem est | ipso (&left_incrementation _ _)].
      * simpl in &IH2 |- *.
        leibniz &IH2 in |- *.
        match (&p &a) with | | end; match (&p &c) with | | end;
          try [quod idem est | ipso (&right_incrementation _ _)].
Qed.

(* List.merging.sortedness *)
Theorem sortedness
  : forall {A : Type} {le : A -> A -> Bool},
      (forall (a : A) (b : A), le a b = true \/ le b a = true) ->
      (forall (a : A) (b : A) (c : A),
        le a b = true -> le b c = true -> le a c = true) ->
      forall (l1 : List A) (l2 : List A),
        Sorted le l1 -> Sorted le l2 -> Sorted le (merge le l1 l2).
Proof.
  intros A le total transitive l1.
  match &l1 with | | a l1' by IH1 end per List.induction.
  - intros l2 s1 s2.
    simpl in |- *.
    ipso &s2.
  - intros l2.
    match &l2 with | | c l2' by IH2 end per List.induction.
    + intros s1 s2.
      simpl in |- *.
      ipso &s1.
    + intros s1 s2.
      let proof s1' := simpl &s1.
      match &s1' with | a1 r1 end.
      let proof s2' := simpl &s2.
      match &s2' with | c2 r2 end.
      simpl in |- *.
      match (&le &a &c) with | | end |- e.
      * simpl in |- *.
        lemma each
          : forall (x : &A), merge &le &l1' (&c :: &l2') contains_member x -> &le &a x = true.
        {
          intros x h.
          match (modus aequans (merging.membership &le &l1' (&c :: &l2') &x), &h)
            with | k1 | k2 end.
          - ipso (quantification.all.forward.specification &a1 &x &k1).
          - simpl in &k2.
            match &k2 with | k | k' end.
            + leibniz &k in |- *.
              ipso &e.
            + ipso (&transitive &a &c &x &e (quantification.all.forward.specification &c2 &x &k')).
        }
        let proof facto := conjoin
          (quantification.all.backward.specification &each),
          (&IH1 (&c :: &l2') &r1 &s2).
        ipso facto.
      * simpl in |- *.
        lemma ca : &le &c &a = true.
        {
          match (&total &a &c) with | ac | ca' end.
          - leibniz &e in &ac.
            ex &ac quodlibet.
          - ipso &ca'.
        }
        lemma each
          : forall (x : &A), merge &le (&a :: &l1') &l2' contains_member x -> &le &c x = true.
        {
          intros x h.
          match (modus aequans (merging.membership &le (&a :: &l1') &l2' &x), &h)
            with | k1 | k2 end.
          - simpl in &k1.
            match &k1 with | k | k' end.
            + leibniz &k in |- *.
              ipso &ca.
            + ipso (&transitive &c &a &x &ca (quantification.all.forward.specification &a1 &x &k')).
          - ipso (quantification.all.forward.specification &c2 &x &k2).
        }
        let proof facto := conjoin
          (quantification.all.backward.specification &each),
          (&IH2 &s1 &r2).
        ipso facto.
Qed.

End merging. (* List.merging *)

Module sorting. (* List.sorting *)

Module insertion. (* List.sorting.insertion *)

(* List.sorting.insertion.sortedness *)
Theorem sortedness
  : forall {A : Type} {le : A -> A -> Bool},
      (forall (a : A) (b : A), le a b = true \/ le b a = true) ->
      (forall (a : A) (b : A) (c : A),
        le a b = true -> le b c = true -> le a c = true) ->
      forall (l : List A), Sorted le (sort.insertion le l).
Proof.
  intros A le total transitive l.
  match l with | | a l' by IH end per List.induction.
  - simpl in |- *.
    ipso I.
  - simpl in |- *.
    let proof facto := insertion.sortedness
      total transitive a (sort.insertion le l') IH.
    ipso facto.
Qed.

Module forward. (* List.sorting.insertion.forward *)

Module preservation. (* List.sorting.insertion.forward.preservation *)

(* List.sorting.insertion.forward.preservation.membership *)
Lemma membership
  : forall {A : Type} {le : A -> A -> Bool} {a : A} {l : List A},
      sort.insertion le l contains_member a -> l contains_member a.
Proof.
  intros A le a l.
  match l with | | b l' by IH end per List.induction.
  - simpl in |- *.
    intro h.
    ipso h.
  - simpl in |- *.
    intro h.
    let proof h' := insertion.forward.membership h.
    match h' with | e | h'' end.
    + ipso (disjoin e, _).
    + ipso (disjoin _, (IH h'')).
Qed.

End preservation. (* List.sorting.insertion.forward.preservation *)

End forward. (* List.sorting.insertion.forward *)

Module backward. (* List.sorting.insertion.backward *)

Module preservation. (* List.sorting.insertion.backward.preservation *)

(* List.sorting.insertion.backward.preservation.membership *)
Lemma membership
  : forall {A : Type} (le : A -> A -> Bool) (a : A) (l : List A),
      l contains_member a -> sort.insertion le l contains_member a.
Proof.
  intros A le a l.
  match l with | | b l' by IH end per List.induction.
  - simpl in |- *.
    intro h.
    ipso h.
  - simpl in |- *.
    intro h.
    lemma facto : &a = &b \/ sort.insertion &le &l' contains_member &a.
    {
      match h with | e | h' end.
      + ipso (disjoin e, _).
      + ipso (disjoin _, (IH h')).
    }
    ipso (insertion.backward.membership &le &b &a (sort.insertion &le &l') facto).
Qed.

End preservation. (* List.sorting.insertion.backward.preservation *)

End backward. (* List.sorting.insertion.backward *)

Module preservation. (* List.sorting.insertion.preservation *)

(* List.sorting.insertion.preservation.membership *)
Theorem membership
  : forall {A : Type} (le : A -> A -> Bool) (a : A) (l : List A),
      sort.insertion le l contains_member a <-> l contains_member a.
Proof.
  intros A le a l.
  divide et impera.
  - ipso (@sorting.insertion.forward.preservation.membership  A le a l).
  - ipso (sorting.insertion.backward.preservation.membership le a l).
Qed.

(* List.sorting.insertion.preservation.length *)
Theorem length
  : forall {A : Type} (le : A -> A -> Bool) (l : List A),
      length (sort.insertion le l) = length l.
Proof.
  intros A le l.
  match l with | | a l' by IH end per List.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz (insertion.length le a (sort.insertion le l')) in |- *.
    leibniz IH in |- *.
    quod idem est.
Qed.

(* List.sorting.insertion.preservation.count *)
Theorem count
  : forall {A : Type} (le : A -> A -> Bool) (p : A -> Bool) (l : List A),
      count p (sort.insertion le l) = count p l.
Proof.
  intros A le p l.
  match &l with | | a l' by IH end per List.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz (insertion.count &le &p &a (sort.insertion &le &l')) in |- *.
    simpl in |- *.
    leibniz &IH in |- *.
    quod idem est.
Qed.

End preservation. (* List.sorting.insertion.preservation *)

End insertion. (* List.sorting.insertion *)

Module merge. (* List.sorting.merge *)

Module push. (* List.sorting.merge.push *)

(* List.sorting.merge.push.membership *)
Lemma membership
  : forall {A : Type} (le : A -> A -> Bool) (s : List (List A)) (l : List A) (b : A),
      fold.right (List.merge le) [] (sort.merge.push le l s) contains_member b
      <-> l contains_member b \/ fold.right (List.merge le) [] s contains_member b.
Proof.
  intros A le s.
  match &s with | | m s' by IH end per List.induction.
  - intros l b.
    simpl in |- *.
    ipso (merging.membership &le &l [] &b).
  - intros l b.
    match &m with | | d m' end.
    + simpl in |- *.
      let proof facto := merging.membership
        &le &l (fold.right (List.merge &le) [] &s') &b.
      ipso facto.
    + let proof p := &IH (List.merge &le &l (&d :: &m')) &b.
      let proof q := merging.membership &le &l (&d :: &m') &b.
      let proof r := merging.membership
                      &le (&d :: &m') (fold.right (List.merge &le) [] &s') &b.
      divide et impera.
      * intro h.
        match (modus aequans &p, &h) with | k1 | k2 end.
        -- match (modus aequans &q, &k1) with | j1 | j2 end.
          ++ ipso (disjoin &j1, _).
          ++ ipso (disjoin _, (modus aequans &r, (disjoin &j2, _))).
        -- ipso (disjoin _, (modus aequans &r, (disjoin _, &k2))).
      * intro h.
        match &h with | h1 | h2 end.
        -- ipso (modus aequans &p, (disjoin (modus aequans &q, (disjoin &h1, _)), _)).
        -- match (modus aequans &r, &h2) with | j1 | j2 end.
          ++ ipso (modus aequans &p, (disjoin (modus aequans &q, (disjoin _, &j1)), _)).
          ++ ipso (modus aequans &p, (disjoin _, &j2)).
Qed.

(* List.sorting.merge.push.length *)
Lemma length
  : forall {A : Type} (le : A -> A -> Bool) (s : List (List A)) (l : List A),
      length (fold.right (List.merge le) [] (sort.merge.push le l s))
      = length l + length (fold.right (List.merge le) [] s).
Proof.
  intros A le s.
  match &s with | | m s' by IH end per List.induction.
  - intros l.
    simpl in |- *.
    leibniz (merging.length &le &l []) in |- *.
    quod idem est.
  - intros l.
    match &m with | | d m' end.
    + simpl in |- *.
      leibniz (merging.length
                &le &l (fold.right (List.merge &le) [] &s'))
        in |- *.
      quod idem est.
    + lemma unfolding
        : fold.right (List.merge &le) [] (sort.merge.push &le &l ((&d :: &m') :: &s'))
          = fold.right (List.merge &le) []
              (sort.merge.push &le (List.merge &le &l (&d :: &m')) &s').
      {
        quod idem est.
      }
      lemma folding
        : fold.right (List.merge &le) [] ((&d :: &m') :: &s')
          = List.merge &le (&d :: &m') (fold.right (List.merge &le) [] &s').
      {
        quod idem est.
      }
      leibniz &unfolding, (&IH (List.merge &le &l (&d :: &m'))), &folding in |- *.
      leibniz (merging.length &le &l (&d :: &m')),
        (merging.length
          &le (&d :: &m') (fold.right (List.merge &le) [] &s'))
        in |- *.
      let proof facto := Nat0.Fast.addition.associativity
        (length &l) (length (&d :: &m'))
        (length (fold.right (List.merge &le) [] &s')).
      ipso facto.
Qed.

(* List.sorting.merge.push.count *)
Lemma count
  : forall {A : Type} (le : A -> A -> Bool) (p : A -> Bool) (s : List (List A)) (l : List A),
      count p (fold.right (List.merge le) [] (sort.merge.push le l s))
      = count p l + count p (fold.right (List.merge le) [] s).
Proof.
  intros A le p s.
  match &s with | | m s' by IH end per List.induction.
  - intros l.
    simpl in |- *.
    leibniz (merging.count &le &p &l []) in |- *.
    quod idem est.
  - intros l.
    match &m with | | d m' end.
    + simpl in |- *.
      leibniz (merging.count &le &p &l (fold.right (List.merge &le) [] &s')) in |- *.
      quod idem est.
    + lemma unfolding
        : fold.right (List.merge &le) [] (sort.merge.push &le &l ((&d :: &m') :: &s'))
          = fold.right (List.merge &le) []
              (sort.merge.push &le (List.merge &le &l (&d :: &m')) &s').
      {
        quod idem est.
      }
      lemma folding
        : fold.right (List.merge &le) [] ((&d :: &m') :: &s')
          = List.merge &le (&d :: &m') (fold.right (List.merge &le) [] &s').
      {
        quod idem est.
      }
      leibniz &unfolding, (&IH (List.merge &le &l (&d :: &m'))), &folding in |- *.
      leibniz (merging.count &le &p &l (&d :: &m')),
        (merging.count &le &p (&d :: &m') (fold.right (List.merge &le) [] &s'))
        in |- *.
      let proof facto := Nat0.Fast.addition.associativity
        (count &p &l) (count &p (&d :: &m'))
        (count &p (fold.right (List.merge &le) [] &s')).
      ipso facto.
Qed.

(* List.sorting.merge.push.sortedness *)
Lemma sortedness
  : forall {A : Type} {le : A -> A -> Bool},
      (forall (a : A) (b : A), le a b = true \/ le b a = true) ->
      (forall (a : A) (b : A) (c : A),
        le a b = true -> le b c = true -> le a c = true) ->
      forall (s : List (List A)) (l : List A),
        Sorted le l -> All (Sorted le) s -> All (Sorted le) (sort.merge.push le l s).
Proof.
  intros A le total transitive s.
  match &s with | | m s' by IH end per List.induction.
  - intros l sl all.
    simpl in |- *.
    ipso (conjoin &sl, I).
  - intros l sl all.
    let proof all' := simpl &all.
    match &all' with | sm rest end.
    match &m with | | d m' end.
    + simpl in |- *.
      ipso (conjoin &sl, &rest).
    + simpl in |- *.
      let proof facto := conjoin
        I,
        (&IH (List.merge &le &l (&d :: &m'))
          (merging.sortedness &total &transitive &l (&d :: &m') &sl &sm)
          &rest).
      ipso facto.
Qed.

End push. (* List.sorting.merge.push *)

(* List.sorting.merge.sortedness *)
Theorem sortedness
  : forall {A : Type} {le : A -> A -> Bool},
      (forall (a : A) (b : A), le a b = true \/ le b a = true) ->
      (forall (a : A) (b : A) (c : A),
        le a b = true -> le b c = true -> le a c = true) ->
      forall (l : List A), Sorted le (sort.merge le l).
Proof.
  intros A le total transitive l.
  simpl sort.merge in |- *.
  lemma runs
    : All (Sorted &le)
        (fold.right (fun (a : &A) (s : List (List &A)) . sort.merge.push &le (a :: []) s) [] &l).
  {
    match &l with | | a l' by IH end per List.induction.
    - simpl in |- *.
      ipso I.
    - simpl in |- *.
      lemma single : Sorted &le (&a :: []).
      {
        simpl in |- *.
        ipso (conjoin I, I).
      }
      ipso (sorting.merge.push.sortedness &total &transitive _ (&a :: []) &single &IH).
  }
  lemma collapse
    : forall (s : List (List &A)),
        All (Sorted &le) s -> Sorted &le (fold.right (List.merge &le) [] s).
  {
    intros s.
    match &s with | | m s' by IH end per List.induction.
    - intro all.
      simpl in |- *.
      ipso I.
    - intro all.
      let proof all' := simpl &all.
      match &all' with | sm rest end.
      simpl in |- *.
      ipso (merging.sortedness &total &transitive &m _ &sm (&IH &rest)).
  }
  ipso (&collapse _ &runs).
Qed.

Module forward. (* List.sorting.merge.forward *)

Module preservation. (* List.sorting.merge.forward.preservation *)

(* List.sorting.merge.forward.preservation.membership *)
Lemma membership
  : forall {A : Type} {le : A -> A -> Bool} {a : A} {l : List A},
      sort.merge le l contains_member a -> l contains_member a.
Proof.
  intros A le a l.
  simpl sort.merge in |- *.
  match &l with | | b l' by IH end per List.induction.
  - simpl in |- *.
    intro h.
    ipso &h.
  - intro h.
    match (modus aequans
            (sorting.merge.push.membership &le
              (fold.right
                (fun (x : &A) (s : List (List &A)) . sort.merge.push &le (x :: []) s) [] &l')
              (&b :: []) &a),
            &h) with | k1 | k2 end.
    + simpl in &k1.
      match &k1 with | e | f end.
      * simpl in |- *.
        ipso (disjoin &e, _).
      * ex &f quodlibet.
    + simpl in |- *.
      ipso (disjoin _, (&IH &k2)).
Qed.

End preservation. (* List.sorting.merge.forward.preservation *)

End forward. (* List.sorting.merge.forward *)

Module backward. (* List.sorting.merge.backward *)

Module preservation. (* List.sorting.merge.backward.preservation *)

(* List.sorting.merge.backward.preservation.membership *)
Lemma membership
  : forall {A : Type} (le : A -> A -> Bool) (a : A) (l : List A),
      l contains_member a -> sort.merge le l contains_member a.
Proof.
  intros A le a l.
  simpl sort.merge in |- *.
  match &l with | | b l' by IH end per List.induction.
  - simpl in |- *.
    intro h.
    ipso &h.
  - intro h.
    simpl in &h.
    lemma facto
      : (&b :: []) contains_member &a
        \/ fold.right (List.merge &le) []
            (fold.right
              (fun (x : &A) (s : List (List &A)) . sort.merge.push &le (x :: []) s) [] &l')
          contains_member &a.
    {
      match &h with | e | h' end.
      + lemma single : (&b :: []) contains_member &a.
        {
          simpl in |- *.
          ipso (disjoin &e, _).
        }
        ipso (disjoin &single, _).
      + ipso (disjoin _, (&IH &h')).
    }
    let proof facto := modus aequans
      (sorting.merge.push.membership &le
        (fold.right
          (fun (x : &A) (s : List (List &A)) . sort.merge.push &le (x :: []) s) [] &l')
        (&b :: []) &a),
      &facto.
    ipso facto.
Qed.

End preservation. (* List.sorting.merge.backward.preservation *)

End backward. (* List.sorting.merge.backward *)

Module preservation. (* List.sorting.merge.preservation *)

(* List.sorting.merge.preservation.membership *)
Theorem membership
  : forall {A : Type} (le : A -> A -> Bool) (a : A) (l : List A),
      sort.merge le l contains_member a <-> l contains_member a.
Proof.
  intros A le a l.
  divide et impera.
  - ipso (@sorting.merge.forward.preservation.membership  A le a l).
  - ipso (sorting.merge.backward.preservation.membership le a l).
Qed.

(* List.sorting.merge.preservation.length *)
Theorem length
  : forall {A : Type} (le : A -> A -> Bool) (l : List A),
      length (sort.merge le l) = length l.
Proof.
  intros A le l.
  simpl sort.merge in |- *.
  match &l with | | a l' by IH end per List.induction.
  - quod idem est.
  - lemma unfolding
      : fold.right (List.merge &le) []
          (fold.right
            (fun (x : &A) (s : List (List &A)) . sort.merge.push &le (x :: []) s) [] (&a :: &l'))
        = fold.right (List.merge &le) []
            (sort.merge.push &le (&a :: [])
              (fold.right
                (fun (x : &A) (s : List (List &A)) . sort.merge.push &le (x :: []) s) [] &l')).
    {
      quod idem est.
    }
    leibniz &unfolding in |- *.
    leibniz (sorting.merge.push.length &le
              (fold.right
                (fun (x : &A) (s : List (List &A)) . sort.merge.push &le (x :: []) s) [] &l')
              (&a :: []))
      in |- *.
    leibniz &IH in |- *.
    lemma one : length (&a :: []) = 1.
    { quod idem est. }
    lemma cons : length (&a :: &l') = ++ length &l'.
    { quod idem est. }
    leibniz &one, &cons in |- *.
    mutatis mutandis in |- *.
    ipso (symm (Nat0.incrementation.specification (Nat0.Fast.convert.into.nat0 (length &l')))).
Qed.

(* List.sorting.merge.preservation.count *)
Theorem count
  : forall {A : Type} (le : A -> A -> Bool) (p : A -> Bool) (l : List A),
      count p (sort.merge le l) = count p l.
Proof.
  intros A le p l.
  simpl sort.merge in |- *.
  match &l with | | a l' by IH end per List.induction.
  - quod idem est.
  - lemma unfolding
      : fold.right (List.merge &le) []
          (fold.right
            (fun (x : &A) (s : List (List &A)) . sort.merge.push &le (x :: []) s) [] (&a :: &l'))
        = fold.right (List.merge &le) []
            (sort.merge.push &le (&a :: [])
              (fold.right
                (fun (x : &A) (s : List (List &A)) . sort.merge.push &le (x :: []) s) [] &l')).
    {
      quod idem est.
    }
    leibniz &unfolding in |- *.
    leibniz (sorting.merge.push.count &le &p
              (fold.right
                (fun (x : &A) (s : List (List &A)) . sort.merge.push &le (x :: []) s) [] &l')
              (&a :: []))
      in |- *.
    leibniz &IH in |- *.
    ipso (counting.additivity.over.concatenation &p (&a :: []) &l').
Qed.

End preservation. (* List.sorting.merge.preservation *)

End merge. (* List.sorting.merge *)

End sorting. (* List.sorting *)

(* The laws of [range] and of the operations in the module [range], under a
 * noun of their own since [range] names that module.
 *)
Module enumeration. (* List.enumeration *)

(* The range walks a list as long as it, so its length is that list's. *)
(* List.enumeration.length *)
Theorem length
  : forall (start : Nat0.Fast) (stop : Nat0.Fast),
      length (range start stop) = Nat0.Fast.sub.saturating stop start.
Proof.
  intros start stop.
  lemma walk
    : forall (l : List Unit) (n : Nat0.Fast),
        length
          ((fix go (l : List Unit) (n : Nat0.Fast) : List Nat0.Fast :=
            match l with
            | []      => []
            | _ :: l' => n :: go l' (++ n)
            end)
            l n)
        = length l.
  {
    intros l.
    match &l with | | u l' by IH end per List.induction.
    - intros n.
      quod idem est.
    - intros n.
      simpl in |- *.
      leibniz (&IH (++ &n)) in |- *.
      quod idem est.
  }
  simpl range in |- *.
  leibniz (&walk (replicate (Nat0.Fast.sub.saturating &stop &start) Unit.introduction) &start)
    in |- *.
  ipso (replication.length (Nat0.Fast.sub.saturating &stop &start) Unit.introduction).
Qed.

Module membership. (* List.enumeration.membership *)

(* The walk from [n] down [k] elements holds the numbers from [n] up to
 * [n + k], not reaching it.
 *)
(* List.enumeration.membership.specification *)
Theorem specification
  : forall (start : Nat0.Fast) (stop : Nat0.Fast) (i : Nat0.Fast),
      range start stop contains_member i <-> start <= i /\ i < stop.
Proof.
  intros start stop i.
  lemma next : forall (m : Nat0.Fast), m < ++ m.
  {
    intros m.
    mutatis mutandis in |- *.
    ipso (Nat0.incrementation.order.extensivity _).
  }
  lemma shift : forall (m : Nat0.Fast) (k : Nat0.Fast), ++ m + k = m + ++ k.
  {
    intros m k.
    mutatis mutandis in |- *.
    let x := Nat0.Fast.convert.into.nat0 &m in |- *.
    let y := Nat0.Fast.convert.into.nat0 &k in |- *.
    leibniz (Nat0.incrementation.specification &x),
            (Nat0.incrementation.specification &y),
            (Nat0.addition.associativity Nat.One &x &y) in |- *.
    ipso (Nat0.addition.left.commutativity Nat.One &x &y).
  }
  lemma succession : forall (m : Nat0.Fast) (k : Nat0.Fast), m < k -> ++ m <= k.
  {
    intros m k h.
    mutatis mutandis in &h |- *.
    let x := Nat0.Fast.convert.into.nat0 &m in &h |- *.
    leibniz (Nat0.incrementation.specification &x),
            (Nat0.addition.commutativity Nat.One &x) in |- *.
    ipso (Nat0.order.succession _ _ &h).
  }
  lemma walk
    : forall (l : List Unit) (n : Nat0.Fast) (j : Nat0.Fast),
        (fix go (l : List Unit) (n : Nat0.Fast) : List Nat0.Fast :=
          match l with
          | []      => []
          | _ :: l' => n :: go l' (++ n)
          end)
          l n
          contains_member j
        <-> n <= j /\ j < n + List.length l.
  {
    intros l.
    match &l with | | u l' by IH end per List.induction.
    - intros n j.
      simpl in |- *.
      divide et impera.
      + intro f.
        ex &f quodlibet.
      + intro c.
        match &c with | low high end.
        mutatis mutandis in &low, &high.
        let proof r := Nat0.addition.right.identity (Nat0.Fast.convert.into.nat0 &n).
        leibniz &r in &high.
        let proof loop := Closure.Reflexive.right.absorption &high &low.
        ex (Nat0.order.strict.irreflexivity _ &loop) quodlibet.
    - intros n j.
      simpl in |- *.
      divide et impera.
      + intro h.
        match &h with | e | m end.
        * leibniz &e in |- *.
          lemma above : &n < &n + ++ List.length &l'.
          {
            mutatis mutandis in |- *.
            let x := Nat0.Fast.convert.into.nat0 &n in |- *.
            let k := Nat0.Fast.convert.into.nat0 (List.length &l') in |- *.
            let proof up := Nat0.addition.order.strict.monotonicity
                              &x Nat0.Zero (++ &k)%n0 (Nat0.incrementation.order.positivity &k).
            leibniz (Nat0.addition.right.identity &x) in &up.
            ipso &up.
          }
          ipso (conjoin (Closure.Reflexive.reflexivity &n), &above).
        * modus aequans (&IH (++ &n) &j), &m |- c.
          match &c with | low high end.
          divide et impera.
          -- let proof facto := Closure.Reflexive.inclusion _ _
               (Closure.Reflexive.right.absorption (&next &n) &low).
             ipso facto.
          -- leibniz (&shift &n (List.length &l')) in &high.
             ipso &high.
      + intro c.
        match &c with | low high end.
        match &low with | e | lt end.
        * ipso (disjoin (symm &e), _).
        * leibniz <- (&shift &n (List.length &l')) in &high.
          ipso
            (disjoin _, (modus aequans (&IH (++ &n) &j), (conjoin (&succession _ _ &lt), &high))).
  }
  simpl range in |- *.
  let proof w
    := &walk (replicate (Nat0.Fast.sub.saturating &stop &start) Unit.introduction) &start &i.
  leibniz (replication.length (Nat0.Fast.sub.saturating &stop &start) Unit.introduction) in &w.
  match (Closure.Reflexive.totality &start &stop) with | below | above end.
  - lemma reach : &start + Nat0.Fast.sub.saturating &stop &start = &stop.
    {
      let proof le : &start <= &stop := &below.
      mutatis mutandis in &le |- *.
      ipso (Nat0.subtraction.saturating.specification &le).
    }
    leibniz &reach in &w.
    ipso &w.
  - lemma empty : Nat0.Fast.sub.saturating &stop &start = 0.
    {
      let proof le : &stop <= &start := &above.
      mutatis mutandis in &le |- *.
      ipso (Nat0.subtraction.saturating.truncation &le).
    }
    leibniz &empty in |- *.
    simpl in |- *.
    divide et impera.
    + intro f.
      ex &f quodlibet.
    + intro c.
      match &c with | low high end.
      let proof reached := Closure.Reflexive.transitivity &stop &start &i &above &low.
      match &reached with | e | lt end.
      * leibniz &e in &high.
        ex (Irreflexive.irreflexivity &i &high) quodlibet.
      * ex (Order.Partial.Strict.asymmetry &i &stop &high &lt) quodlibet.
Qed.

End membership. (* List.enumeration.membership *)

Module sum. (* List.enumeration.sum *)

Module closed. (* List.enumeration.sum.closed *)

(* [sum (range 0 n)] without walking the list: [n * (n - 1) / 2], with both
 * sides multiplied by two since there is no division. It is stated from [0];
 * another start gives a different sum.
 *)
(* List.enumeration.sum.closed.form *)
Theorem form
  : forall (p : Nat.Fast),
      2%nat0_fast_decimal * sum (range 0 (Nat.Fast.increment p))
      = p * Nat.Fast.increment p.
Proof.
  intros p.
  lemma arithmetic
    : forall (x : Nat0) (f : Nat0) (k : Nat0),
        (f + f + k = k * ((++ x + ++ x) + k)
         -> (x + f) + (x + f) + ++ k = ++ k * ((x + x) + ++ k))%n0.
  {
    intros x f k h.
    leibniz (Nat0.incrementation.specification &x) in &h.
    leibniz (Nat0.incrementation.specification &k) in |- *.
    lemma inner
      : (((Nat.One + &x) + (Nat.One + &x)) + &k
         = Nat.One + ((&x + &x) + (Nat.One + &k)))%n0.
    {
      euclid (((Nat.One + &x) + (Nat.One + &x)) + &k)%n0
        = (((Nat.One + Nat.One) + (&x + &x)) + &k)%n0
            per Nat0.addition.interchange Nat.One &x Nat.One &x
        = ((Nat.One + Nat.One) + ((&x + &x) + &k))%n0
            per Nat0.addition.associativity (Nat.One + Nat.One)%n0 (&x + &x)%n0 &k
        = (Nat.One + (Nat.One + ((&x + &x) + &k)))%n0
            per Nat0.addition.associativity Nat.One Nat.One ((&x + &x) + &k)%n0
        = (Nat.One + ((&x + &x) + (Nat.One + &k)))%n0
            per Nat0.addition.left.commutativity (&x + &x)%n0 Nat.One &k.
    }
    leibniz &inner in &h.
    let e := ((&x + &x) + (Nat.One + &k))%n0 in &h |- *.
    leibniz (Nat0.multiplication.left.distributivity.over.addition &k Nat.One &e),
            (Nat0.multiplication.right.identity &k),
            (Nat0.addition.commutativity &k (&k * &e)%n0) in &h.
    let proof double := Nat0.addition.right.cancellation &h.
    leibniz (Nat0.multiplication.right.distributivity.over.addition &e Nat.One &k),
            (Nat0.multiplication.left.identity &e),
            <- &double in |- *.
    leibniz (Nat0.addition.interchange &x &f &x &f) in |- *.
    simpl &e in |- *.
    leibniz (Nat0.addition.associativity (&x + &x)%n0 (&f + &f)%n0 (Nat.One + &k)%n0),
            (Nat0.addition.associativity (&x + &x)%n0 (Nat.One + &k)%n0 (&f + &f)%n0),
            (Nat0.addition.commutativity (&f + &f)%n0 (Nat.One + &k)%n0) in |- *.
    quod idem est.
  }
  lemma gauss
    : forall (l : List Unit) (n : Nat0.Fast),
        fold.right Nat0.Fast.add 0
          ((fix go (l : List Unit) (n : Nat0.Fast) : List Nat0.Fast :=
            match l with
            | []      => []
            | _ :: l' => n :: go l' (++ n)
            end)
            l n)
        + fold.right Nat0.Fast.add 0
            ((fix go (l : List Unit) (n : Nat0.Fast) : List Nat0.Fast :=
              match l with
              | []      => []
              | _ :: l' => n :: go l' (++ n)
              end)
              l n)
        + List.length l
        = List.length l * ((n + n) + List.length l).
  {
    intros l.
    match &l with | | u l' by IH end per List.induction.
    - intros n.
      quod idem est.
    - intros n.
      let proof h := &IH (++ &n).
      simpl in |- *.
      mutatis mutandis in &h |- *.
      ipso (&arithmetic _ _ _ &h).
  }
  lemma twice : forall (s : Nat0.Fast), 2%nat0_fast_decimal * s = s + s.
  {
    intros s.
    lemma two : 2%nat0_fast_decimal = 1 + 1.
    {
      mutatis mutandis in |- *.
      quod idem est.
    }
    leibniz &two in |- *.
    match (Nat0.Fast.multiplication.distributivity.over.addition &s 1 1) with | _ right end.
    leibniz &right in |- *.
    match (Nat0.Fast.multiplication.identity &s) with | left _ end.
    leibniz &left in |- *.
    quod idem est.
  }
  lemma cancellation
    : forall (s : Nat0.Fast) (q : Nat.Fast),
        s + s + Nat.Fast.increment q = Nat.Fast.increment q * Nat.Fast.increment q
        -> s + s = q * Nat.Fast.increment q.
  {
    intros s q h.
    mutatis mutandis in &h |- *.
    let y := Nat0.Positive (Nat.Fast.convert.into.nat &q) in |- *.
    let proof i
      : (Nat0.Positive (Nat.Successor (Nat.Fast.convert.into.nat &q)) = Nat.One + &y)%n0
      := Nat0.incrementation.specification &y.
    leibniz &i in &h |- *.
    leibniz (Nat0.multiplication.right.distributivity.over.addition
              (Nat.One + &y)%n0 Nat.One &y),
            (Nat0.multiplication.left.identity (Nat.One + &y)%n0),
            (Nat0.addition.commutativity (Nat.One + &y)%n0 (&y * (Nat.One + &y))%n0) in &h.
    ipso (Nat0.addition.right.cancellation &h).
  }
  lemma whole : Nat0.Fast.sub.saturating (Nat.Fast.increment &p) 0 = Nat.Fast.increment &p.
  {
    mutatis mutandis in |- *.
    ipso (Nat0.subtraction.saturating.right.identity _).
  }
  simpl sum, range in |- *.
  leibniz &whole in |- *.
  let proof g := &gauss (replicate (Nat.Fast.increment &p) Unit.introduction) 0.
  leibniz (replication.length (Nat.Fast.increment &p) Unit.introduction) in &g.
  match (Nat0.Fast.addition.identity 0) with | zero _ end.
  match (Nat0.Fast.addition.identity (Nat.Fast.increment &p)) with | left _ end.
  leibniz &zero, &left in &g.
  leibniz (&twice
            (fold.right Nat0.Fast.add 0
              ((fix go (l : List Unit) (n : Nat0.Fast) : List Nat0.Fast :=
                match l with
                | []      => []
                | _ :: l' => n :: go l' (++ n)
                end)
                (replicate (Nat.Fast.increment &p) Unit.introduction) 0)))
    in |- *.
  ipso (&cancellation _ _ &g).
Qed.

End closed. (* List.enumeration.sum.closed *)

End sum. (* List.enumeration.sum *)

Module inclusive. (* List.enumeration.inclusive *)

(* List.enumeration.inclusive.specification *)
Theorem specification
  : forall (start : Nat0.Fast) (stop : Nat0.Fast),
      range.inclusive start stop = range start (++ stop).
Proof.
  intros start stop.
  quod idem est.
Qed.

(* List.enumeration.inclusive.length *)
Theorem length
  : forall (start : Nat0.Fast) (stop : Nat0.Fast),
      List.length (range.inclusive start stop)
      = Nat0.Fast.sub.saturating (++ stop) start.
Proof.
  intros start stop.
  leibniz (enumeration.inclusive.specification start stop) in |- *.
  ipso (enumeration.length start (++ stop)).
Qed.

Module membership. (* List.enumeration.inclusive.membership *)

(* List.enumeration.inclusive.membership.specification *)
Theorem specification
  : forall (start : Nat0.Fast) (stop : Nat0.Fast) (i : Nat0.Fast),
      range.inclusive start stop contains_member i <-> start <= i /\ i <= stop.
Proof.
  intros start stop i.
  lemma lower : forall (m : Nat0.Fast) (n : Nat0.Fast), m < ++ n -> m <= n.
  {
    intros m n h.
    mutatis mutandis in &h |- *.
    let x := Nat0.Fast.convert.into.nat0 &n in &h |- *.
    leibniz (Nat0.incrementation.specification &x),
            (Nat0.addition.commutativity Nat.One &x) in &h.
    ipso (modus aequans (Nat0.order.discreteness (Nat0.Fast.convert.into.nat0 &m) &x), &h).
  }
  lemma upper : forall (m : Nat0.Fast) (n : Nat0.Fast), m <= n -> m < ++ n.
  {
    intros m n h.
    mutatis mutandis in &h |- *.
    let x := Nat0.Fast.convert.into.nat0 &n in &h |- *.
    leibniz (Nat0.incrementation.specification &x),
            (Nat0.addition.commutativity Nat.One &x) in |- *.
    ipso (modus aequans (Nat0.order.discreteness (Nat0.Fast.convert.into.nat0 &m) &x), &h).
  }
  leibniz (enumeration.inclusive.specification start stop) in |- *.
  divide et impera.
  - intro h.
    modus aequans (enumeration.membership.specification start (++ stop) i), h |- c.
    match c with | low high end.
    ipso (conjoin low, (&lower _ _ high)).
  - intro c.
    match c with | low high end.
    lemma bounds : start <= i /\ i < ++ stop.
    {
      ipso (conjoin low, (&upper _ _ high)).
    }
    ipso (modus aequans (enumeration.membership.specification start (++ stop) i), bounds).
Qed.

End membership. (* List.enumeration.inclusive.membership *)

End inclusive. (* List.enumeration.inclusive *)

End enumeration. (* List.enumeration *)

Module comparison. (* List.comparison *)

(* [le] is the comparison that [insert], [sort.insertion], [maximum] and
 * [minimum] take. Both facts below follow from totality alone, and the
 * extrema laws use them where an element is compared with itself or where
 * a [false] answer has to be read the other way round.
 *)

(* List.comparison.reflexivity *)
Lemma reflexivity
  : forall {A : Type} {le : A -> A -> Bool},
      (forall (a : A) (b : A), le a b = true \/ le b a = true) ->
      forall (a : A), le a a = true.
Proof.
  intros A le total a.
  match (total a a) with | h | h end.
  - ipso h.
  - ipso h.
Qed.

(* List.comparison.contraposition *)
Lemma contraposition
  : forall {A : Type} {le : A -> A -> Bool},
      (forall (a : A) (b : A), le a b = true \/ le b a = true) ->
      forall {a : A} {b : A}, le a b = false -> le b a = true.
Proof.
  intros A le total a b s.
  symm in s.
  hs (Identity.transitivity s), Bool.distinctness.backward |- n.
  ipso (modus tollendo ponens (total a b), n).
Qed.

(* [List.compare] is the lexicographic comparison; each law below takes the
 * element comparison's [Ordered] as a premise.
 *)

Module equality. (* List.comparison.equality *)

(* List.comparison.equality.specification *)
Lemma specification
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
      Ordered compare lt ->
      forall (l : List A) (m : List A), List.compare compare l m = Comparison.Equal <-> l = m.
Proof.
  intros A compare lt C l.
  match l with | | a l' by IH end per List.induction.
  - intros m.
    match m with | | b m' end.
    + simpl in |- *.
      divide et impera; intro e; quod idem est.
    + simpl in |- *.
      divide et impera; intro e; ex e quodlibet.
  - intros m.
    match m with | | b m' end.
    + simpl in |- *.
      divide et impera; intro e; ex e quodlibet.
    + simpl in |- *.
      match (&compare &a &b) with | | | end |- c.
      * divide et impera.
        -- intro e.
          ex e quodlibet.
        -- intro e.
          match (cons.injectivity &e) with | ab _ end.
          let proof r := @Ordered.comparison.reflexivity _ &compare lt &C &b.
          leibniz &ab, &r in &c.
          ex c quodlibet.
      * let proof s := @Ordered.specification _ &compare lt &C &a &b.
        match &s with | _ equal end.
        let proof ab := modus aequans &equal, &c.
        let proof rest := IH &m'.
        divide et impera.
        -- intro e.
          let proof lm := modus aequans &rest, &e.
          leibniz &ab, &lm in |- *.
          quod idem est.
        -- intro e.
          match (cons.injectivity &e) with | _ lm end.
          ipso (modus aequans &rest, &lm).
      * divide et impera.
        -- intro e.
          ex e quodlibet.
        -- intro e.
          match (cons.injectivity &e) with | ab _ end.
          let proof r := @Ordered.comparison.reflexivity _ &compare lt &C &b.
          leibniz &ab, &r in &c.
          ex c quodlibet.
Qed.

End equality. (* List.comparison.equality *)

(* List.comparison.specification *)
Theorem specification
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
      Ordered compare lt ->
      forall (l : List A) (m : List A),
        (List.compare compare l m = Comparison.Less <-> LessThan compare l m)
        /\ (List.compare compare l m = Comparison.Equal <-> l = m).
Proof.
  intros A compare lt C l m.
  divide et impera.
  - simpl LessThan in |- *.
    divide et impera; intro e; ipso &e.
  - ipso (comparison.equality.specification &C &l &m).
Qed.

(* List.comparison.antisymmetry *)
Theorem antisymmetry
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
      Ordered compare lt ->
      forall (l : List A) (m : List A),
        List.compare compare l m = Comparison.transpose (List.compare compare m l).
Proof.
  intros A compare lt C l.
  match l with | | a l' by IH end per List.induction.
  - intros m.
    match m with | | b m' end; quod idem est.
  - intros m.
    match m with | | b m' end.
    + quod idem est.
    + simpl in |- *.
      leibniz (@Ordered.antisymmetry _ &compare lt &C &a &b) in |- *.
      match (&compare &b &a) with | | | end.
      * quod idem est.
      * simpl in |- *.
        ipso (IH &m').
      * quod idem est.
Qed.

(* List.comparison.transitivity *)
Theorem transitivity
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
      Ordered compare lt ->
      forall (l : List A) (m : List A) (n : List A),
        LessThan compare l m -> LessThan compare m n -> LessThan compare l n.
Proof.
  intros A compare lt C l.
  match l with | | a l' by IH end per List.induction.
  - intros m n h1 h2.
    match n with | | c n' end.
    + match m with | | b m' end.
      * ex h2 quodlibet.
      * ex h2 quodlibet.
    + quod idem est.
  - intros m n h1 h2.
    match m with | | b m' end.
    + ex h1 quodlibet.
    + match n with | | c n' end.
      * ex h2 quodlibet.
      * simpl LessThan in &h1, &h2 |- *.
        simpl in &h1, &h2 |- *.
        match (&compare &a &b) with | | | end |- ab.
        -- match (&compare &b &c) with | | | end |- bc.
          ++ let proof sab := @Ordered.specification _ &compare lt &C &a &b.
              match &sab with | lab _ end.
              let proof sbc := @Ordered.specification _ &compare lt &C &b &c.
              match &sbc with | lbc _ end.
              let proof sac := @Ordered.specification _ &compare lt &C &a &c.
              match &sac with | lac _ end.
              let proof t :=
                @Ordered.transitivity _ &compare lt &C &a &b &c
                  (modus aequans &lab, &ab) (modus aequans &lbc, &bc).
              leibniz (modus aequans &lac, &t) in |- *.
              quod idem est.
          ++ let proof sbc := @Ordered.specification _ &compare lt &C &b &c.
              match &sbc with | _ ebc end.
              leibniz <- (modus aequans &ebc, &bc), &ab in |- *.
              quod idem est.
          ++ ex h2 quodlibet.
        -- let proof sab := @Ordered.specification _ &compare lt &C &a &b.
          match &sab with | _ eab end.
          leibniz (modus aequans &eab, &ab) in |- *.
          match (&compare &b &c) with | | | end.
          ++ quod idem est.
          ++ ipso (IH &m' &n' &h1 &h2).
          ++ ex h2 quodlibet.
        -- ex h1 quodlibet.
Qed.

End comparison. (* List.comparison *)

Module maximum. (* List.maximum *)

Module absence. (* List.maximum.absence *)

(* List.maximum.absence.specification *)
Lemma specification
  : forall {A : Type} (le : A -> A -> Bool) (l : List A),
      maximum le l = None <-> l = [].
Proof.
  intros A le l.
  divide et impera.
  - intro e.
    match l with | | a l' end.
    + quod idem est.
    + simpl in e.
      match (maximum le l') with | | m end.
      * ex e quodlibet.
      * match (le a m) with end.
        -- ex e quodlibet.
        -- ex e quodlibet.
  - intro e.
    leibniz e in |- *.
    quod idem est.
Qed.

End absence. (* List.maximum.absence *)

(* List.maximum.bound *)
Theorem bound
  : forall {A : Type} {le : A -> A -> Bool},
      (forall (a : A) (b : A), le a b = true \/ le b a = true) ->
      (forall (a : A) (b : A) (c : A),
        le a b = true -> le b c = true -> le a c = true) ->
      forall {l : List A} {m : A},
        maximum le l = Some m -> All (fun (a : A) . le a m = true) l.
Proof.
  intros A le total transitive l.
  match l with | | a l' by IH end per List.induction.
  - intros m e.
    ex e quodlibet.
  - intros m e.
    simpl in e.
    match (maximum le l') with | | m' end |- r.
    + modus aequans (maximum.absence.specification le l'), r |- en.
      let proof e' := Option.some.injectivity e.
      leibniz en in |- *.
      leibniz <- e' in |- *.
      simpl in |- *.
      divide et impera.
      * ipso (comparison.reflexivity total a).
      * ipso I.
    + match (le a m') with end |- s.
      * let proof e' := Option.some.injectivity e.
        leibniz <- e' in |- *.
        simpl in |- *.
        divide et impera.
        -- ipso s.
        -- ipso (IH m' (refl (Some m'))).
      * let proof e' := Option.some.injectivity e.
        leibniz <- e' in |- *.
        simpl in |- *.
        let proof ha := comparison.contraposition total s.
        divide et impera.
        -- ipso (comparison.reflexivity total a).
        -- let proof facto := quantification.all.monotonicity
             (fun (x : A) (h : le x m' = true) . transitive x m' a h ha)
             (IH m' (refl (Some m'))).
           ipso facto.
Qed.

(* List.maximum.membership *)
Theorem membership
  : forall {A : Type} {le : A -> A -> Bool} {l : List A} {m : A},
      maximum le l = Some m -> l contains_member m.
Proof.
  intros A le l.
  match l with | | a l' by IH end per List.induction.
  - intros m e.
    ex e quodlibet.
  - intros m e.
    simpl in e.
    match (maximum le l') with | | m' end |- r.
    + let proof e' := Option.some.injectivity e.
      simpl in |- *.
      ipso (disjoin (symm e'), _).
    + match (le a m') with end |- s.
      * let proof e' := Option.some.injectivity e.
        leibniz <- e' in |- *.
        simpl in |- *.
        ipso (disjoin _, (&IH &m' (refl (Some &m')))).
      * let proof e' := Option.some.injectivity e.
        simpl in |- *.
        ipso (disjoin (symm e'), _).
Qed.

End maximum. (* List.maximum *)

Module minimum. (* List.minimum *)

Module absence. (* List.minimum.absence *)

(* List.minimum.absence.specification *)
Lemma specification
  : forall {A : Type} (le : A -> A -> Bool) (l : List A),
      minimum le l = None <-> l = [].
Proof.
  intros A le l.
  divide et impera.
  - intro e.
    match l with | | a l' end.
    + quod idem est.
    + simpl in e.
      match (minimum le l') with | | m end.
      * ex e quodlibet.
      * match (le a m) with end.
        -- ex e quodlibet.
        -- ex e quodlibet.
  - intro e.
    leibniz e in |- *.
    quod idem est.
Qed.

End absence. (* List.minimum.absence *)

(* List.minimum.bound *)
Theorem bound
  : forall {A : Type} {le : A -> A -> Bool},
      (forall (a : A) (b : A), le a b = true \/ le b a = true) ->
      (forall (a : A) (b : A) (c : A),
        le a b = true -> le b c = true -> le a c = true) ->
      forall {l : List A} {m : A},
        minimum le l = Some m -> All (fun (a : A) . le m a = true) l.
Proof.
  intros A le total transitive l.
  match l with | | a l' by IH end per List.induction.
  - intros m e.
    ex e quodlibet.
  - intros m e.
    simpl in e.
    match (minimum le l') with | | m' end |- r.
    + modus aequans (minimum.absence.specification le l'), r |- en.
      let proof e' := Option.some.injectivity e.
      leibniz en in |- *.
      leibniz <- e' in |- *.
      simpl in |- *.
      divide et impera.
      * ipso (comparison.reflexivity total a).
      * ipso I.
    + match (le a m') with end |- s.
      * let proof e' := Option.some.injectivity e.
        leibniz <- e' in |- *.
        simpl in |- *.
        divide et impera.
        -- ipso (comparison.reflexivity total a).
        -- let proof facto := quantification.all.monotonicity
             (fun (x : A) (h : le m' x = true) . transitive a m' x s h)
             (IH m' (refl (Some m'))).
           ipso facto.
      * let proof e' := Option.some.injectivity e.
        leibniz <- e' in |- *.
        simpl in |- *.
        divide et impera.
        -- ipso (comparison.contraposition total s).
        -- ipso (IH m' (refl (Some m'))).
Qed.

(* List.minimum.membership *)
Theorem membership
  : forall {A : Type} {le : A -> A -> Bool} {l : List A} {m : A},
      minimum le l = Some m -> l contains_member m.
Proof.
  intros A le l.
  match l with | | a l' by IH end per List.induction.
  - intros m e.
    ex e quodlibet.
  - intros m e.
    simpl in e.
    match (minimum le l') with | | m' end |- r.
    + let proof e' := Option.some.injectivity e.
      simpl in |- *.
      ipso (disjoin (symm e'), _).
    + match (le a m') with end |- s.
      * let proof e' := Option.some.injectivity e.
        simpl in |- *.
        ipso (disjoin (symm e'), _).
      * let proof e' := Option.some.injectivity e.
        leibniz <- e' in |- *.
        simpl in |- *.
        ipso (disjoin _, (&IH &m' (refl (Some &m')))).
Qed.

End minimum. (* List.minimum *)

Module conversion. (* List.conversion *)

Module option. (* List.conversion.option *)

(* List.conversion.option.membership *)
Theorem membership
  : forall {A : Type} (o : Option A) (a : A),
      convert.from.option o contains_member a <-> o = Some a.
Proof.
  intros A o a.
  match o with | | b end; simpl in |- *.
  - divide et impera.
    + intro h.
      ex h quodlibet.
    + intro e.
      ex e quodlibet.
  - divide et impera.
    + intro h.
      match h with | e | f end.
      * leibniz e in |- *.
        quod idem est.
      * ex f quodlibet.
    + intro e.
      lemma same : &a = &b.
      {
        let proof s : &b = &a := Option.some.injectivity e.
        leibniz &s in |- *.
        quod idem est.
      }
      ipso (disjoin &same, _).
Qed.

End option. (* List.conversion.option *)

Module iterator. (* List.conversion.iterator *)

(* List.conversion.iterator.exhaustion *)
Theorem exhaustion
  : forall {S : Type} {A : Type} {I : Iterator S A} (s : S),
      Iterator.next s = None -> convert.from.iterator s = [].
Proof.
  intros S A I s e.
  simpl convert.from.iterator in |- *.
  leibniz (Iterator.unfolding [] (fun (a : &A) (l : List &A) . a :: l) &s), &e in |- *.
  quod idem est.
Qed.

(* List.conversion.iterator.recurrence *)
Theorem recurrence
  : forall {S : Type} {A : Type} {I : Iterator S A} (s : S) (a : A) (s' : S),
      Iterator.next s = Some (a, s')%prod ->
      convert.from.iterator s = a :: convert.from.iterator s'.
Proof.
  intros S A I s a s' e.
  simpl convert.from.iterator in |- *.
  leibniz (Iterator.unfolding [] (fun (a : &A) (l : List &A) . a :: l) &s), &e in |- *.
  quod idem est.
Qed.

(* List.conversion.iterator.folding *)
Theorem folding
  : forall {S : Type} {A : Type} {I : Iterator S A} {B : Type} (f : B -> A -> B) (z : B) (s : S),
      Iterator.fold f z s = fold.left f z (convert.from.iterator s).
Proof.
  intros S A I B f z s.
  lemma step
    : Induction.Step
        (fun (x' : &S) (x : &S) . forsome (a : &A), Iterator.next x = Some (a, x')%prod)
        (fun (x : &S) .
          forall (y : &B), Iterator.fold &f y x = fold.left &f y (convert.from.iterator x)).
  {
    simpl Induction.Step in |- *.
    intros x recurse y.
    match (Iterator.next &x) with | | p end |- e.
    - leibniz (Iterator.folding.exhaustion &f &y &x &e),
              (conversion.iterator.exhaustion &x &e) in |- *.
      quod idem est.
    - match &p with | a x' end.
      leibniz (Iterator.folding.recurrence &f &y &x &a &x' &e),
              (conversion.iterator.recurrence &x &a &x' &e) in |- *.
      simpl in |- *.
      ipso (&recurse &x' (Exists.introduction &a (refl (Some (&a, &x')%prod))) (&f &y &a)).
  }
  ipso (WF.recursion (W := Iterator.wf) &step &s &z).
Qed.

(* List.conversion.iterator.identity *)
Theorem identity
  : forall {A : Type} (l : List A), convert.from.iterator (I := iterator) l = l.
Proof.
  intros A l.
  match &l with | | a l' by IH end per List.induction.
  - ipso (conversion.iterator.exhaustion (I := iterator) [] (Identity.reflexivity None)).
  - leibniz (conversion.iterator.recurrence (I := iterator) (&a :: &l') &a &l'
               (Identity.reflexivity (Some (&a, &l')%prod))) in |- *.
    leibniz &IH in |- *.
    quod idem est.
Qed.

Module fuel. (* List.conversion.iterator.fuel *)

(* List.conversion.iterator.fuel.sufficiency *)
Theorem sufficiency
  : forall {S : Type} {A : Type} {I : Iterator S A} {B : Type}
      (fuel : Nat.Fast) (f : B -> A -> B) (z : B) (s : S),
      length (convert.from.iterator s) < fuel ->
      Iterator.fold.with'.fuel fuel f z s = (Iterator.fold f z s, None)%prod.
Proof.
  intros S A I B fuel f z s h.
  mutatis mutandis in &h.
  lemma step
    : forall (x : &S) (a : &A) (x' : &S),
        Iterator.next x = Some (a, x')%prod ->
        Nat0.Fast.convert.into.nat0 (length (convert.from.iterator x))
        = (Nat.One + Nat0.Fast.convert.into.nat0 (length (convert.from.iterator x')))%n0.
  {
    intros x a x' e.
    leibniz (conversion.iterator.recurrence &x &a &x' &e) in |- *.
    leibniz <- (Nat0.incrementation.specification
                  (Nat0.Fast.convert.into.nat0 (length (convert.from.iterator &x')))) in |- *.
    ipso (Nat0.Fast.conversion.incrementation (length (convert.from.iterator &x'))).
  }
  lemma doubling
    : forall (b : Nat.Fast),
        Nat0.Positive (Nat.Fast.convert.into.nat (Nat.Fast.AppendZero b))
        = (Nat.Fast.convert.into.nat b + Nat.Fast.convert.into.nat b)%n0.
  {
    intros b.
    let proof c
      : Nat.Fast.convert.into.nat (Nat.Fast.AppendZero &b)
        = Nat.append.bit Bool.false (Nat.Fast.convert.into.nat &b)
      := Nat.Fast.conversion.appending Bool.false &b.
    leibniz &c in |- *.
    quod idem est.
  }
  lemma succession
    : forall (b : Nat.Fast),
        Nat0.Positive (Nat.Fast.convert.into.nat (Nat.Fast.AppendOne b))
        = (Nat.One + (Nat.Fast.convert.into.nat b + Nat.Fast.convert.into.nat b))%n0.
  {
    intros b.
    let proof c
      : Nat.Fast.convert.into.nat (Nat.Fast.AppendOne &b)
        = Nat.append.bit Bool.true (Nat.Fast.convert.into.nat &b)
      := Nat.Fast.conversion.appending Bool.true &b.
    leibniz &c in |- *.
    quod idem est.
  }
  lemma consumption
    : forall (n : Nat.Fast) (y : &B) (x : &S) (y' : &B) (x' : &S),
        Iterator.fold.with'.fuel n &f y x = (y', Some x')%prod ->
        (Nat.Fast.convert.into.nat n
          + Nat0.Fast.convert.into.nat0 (length (convert.from.iterator x')))%n0
        = Nat0.Fast.convert.into.nat0 (length (convert.from.iterator x)).
  {
    intros n.
    match &n with | Unity | AppendZero (b by IH) | AppendOne (b by IH) end per Nat.Fast.induction.
    - intros y x y' x' e.
      simpl in &e.
      match (Iterator.next &x) with | | p end |- en.
      + congru Product.second, &e |- e'.
        ex &e' quodlibet.
      + match &p with | a x1 end.
        congru Product.second, &e |- e'.
        simpl in &e'.
        let proof same := Option.some.injectivity &e'.
        leibniz <- &same in |- *.
        leibniz (&step &x &a &x1 &en) in |- *.
        quod idem est.
    - intros y x y' x' e.
      simpl in &e.
      match (Iterator.fold.with'.fuel &b &f &y &x) with | y1 o end |- e1.
      match &o with | | x1 end.
      + congru Product.second, &e |- e'.
        ex &e' quodlibet.
      + let proof h1 := &IH &y &x &y1 &x1 &e1.
        let proof h2 := &IH &y1 &x1 &y' &x' &e.
        euclid (Nat.Fast.convert.into.nat (Nat.Fast.AppendZero &b)
                + Nat0.Fast.convert.into.nat0 (length (convert.from.iterator &x')))%n0
          = (Nat.Fast.convert.into.nat &b + Nat.Fast.convert.into.nat &b
                + Nat0.Fast.convert.into.nat0 (length (convert.from.iterator &x')))%n0
              per &doubling &b
          = (Nat.Fast.convert.into.nat &b + (Nat.Fast.convert.into.nat &b
                + Nat0.Fast.convert.into.nat0 (length (convert.from.iterator &x'))))%n0
              per Nat0.addition.associativity
                    (Nat.Fast.convert.into.nat &b)
                    (Nat.Fast.convert.into.nat &b)
                    (Nat0.Fast.convert.into.nat0 (length (convert.from.iterator &x')))
          = (Nat.Fast.convert.into.nat &b
                + Nat0.Fast.convert.into.nat0 (length (convert.from.iterator &x1)))%n0
              per &h2
          = Nat0.Fast.convert.into.nat0 (length (convert.from.iterator &x))   per &h1.
    - intros y x y' x' e.
      simpl in &e.
      match (Iterator.next &x) with | | p end |- en.
      + congru Product.second, &e |- e'.
        ex &e' quodlibet.
      + match &p with | a x0 end.
        match (Iterator.fold.with'.fuel &b &f (&f &y &a) &x0) with | y1 o end |- e1.
        match &o with | | x1 end.
        * congru Product.second, &e |- e'.
          ex &e' quodlibet.
        * let proof h1 := &IH (&f &y &a) &x0 &y1 &x1 &e1.
          let proof h2 := &IH &y1 &x1 &y' &x' &e.
          euclid (Nat.Fast.convert.into.nat (Nat.Fast.AppendOne &b)
                  + Nat0.Fast.convert.into.nat0 (length (convert.from.iterator &x')))%n0
            = (Nat.One + (Nat.Fast.convert.into.nat &b + Nat.Fast.convert.into.nat &b)
                  + Nat0.Fast.convert.into.nat0 (length (convert.from.iterator &x')))%n0
                per &succession &b
            = (Nat.One + (Nat.Fast.convert.into.nat &b + Nat.Fast.convert.into.nat &b
                  + Nat0.Fast.convert.into.nat0 (length (convert.from.iterator &x'))))%n0
                per Nat0.addition.associativity
                      Nat.One
                      (Nat.Fast.convert.into.nat &b + Nat.Fast.convert.into.nat &b)%n0
                      (Nat0.Fast.convert.into.nat0 (length (convert.from.iterator &x')))
            = (Nat.One + (Nat.Fast.convert.into.nat &b + (Nat.Fast.convert.into.nat &b
                  + Nat0.Fast.convert.into.nat0 (length (convert.from.iterator &x')))))%n0
                per Nat0.addition.associativity
                      (Nat.Fast.convert.into.nat &b)
                      (Nat.Fast.convert.into.nat &b)
                      (Nat0.Fast.convert.into.nat0 (length (convert.from.iterator &x')))
            = (Nat.One + (Nat.Fast.convert.into.nat &b
                  + Nat0.Fast.convert.into.nat0 (length (convert.from.iterator &x1))))%n0
                per &h2
            = (Nat.One + Nat0.Fast.convert.into.nat0 (length (convert.from.iterator &x0)))%n0
                per &h1
            = Nat0.Fast.convert.into.nat0 (length (convert.from.iterator &x))
                per &step &x &a &x0 &en.
  }
  lemma main
    : forall (n : Nat.Fast) (y : &B) (x : &S),
        (Nat0.Fast.convert.into.nat0 (length (convert.from.iterator x))
          < Nat.Fast.convert.into.nat n)%n0 ->
        Iterator.fold.with'.fuel n &f y x = (Iterator.fold &f y x, None)%prod.
  {
    intros n.
    match &n with | Unity | AppendZero (b by IH) | AppendOne (b by IH) end per Nat.Fast.induction.
    - intros y x hx.
      simpl in |- *.
      match (Iterator.next &x) with | | p end |- en.
      + leibniz (Iterator.folding.exhaustion &f &y &x &en) in |- *.
        quod idem est.
      + match &p with | a x1 end.
        leibniz (&step &x &a &x1 &en) in &hx.
        let proof below
          := Nat0.addition.order.strict.cancellation
                Nat.One
                (Nat0.Fast.convert.into.nat0 (length (convert.from.iterator &x1)))
                0%n0
                &hx.
        simpl ( _ < _ )%n0 in &below.
        match &below with | k e end.
        match (Nat0.Fast.convert.into.nat0 (length (convert.from.iterator &x1))) with | | q end;
          ex &e quodlibet.
    - intros y x hx.
      simpl in |- *.
      leibniz (&doubling &b) in &hx.
      match (Iterator.fold.with'.fuel &b &f &y &x) with | y1 o end |- e1.
      let proof r := Iterator.folding.fuel.resumption &b &f &y &x.
      leibniz &e1 in &r.
      match &o with | | x1 end.
      + leibniz &r in |- *.
        quod idem est.
      + let proof c := &consumption &b &y &x &y1 &x1 &e1.
        leibniz <- &c in &hx.
        let proof below
          := Nat0.addition.order.strict.cancellation
                (Nat.Fast.convert.into.nat &b)
                (Nat0.Fast.convert.into.nat0 (length (convert.from.iterator &x1)))
                (Nat.Fast.convert.into.nat &b)
                &hx.
        leibniz &r in |- *.
        ipso (&IH &y1 &x1 &below).
    - intros y x hx.
      simpl in |- *.
      match (Iterator.next &x) with | | p end |- en.
      + leibniz (Iterator.folding.exhaustion &f &y &x &en) in |- *.
        quod idem est.
      + match &p with | a x0 end.
        leibniz (&succession &b), (&step &x &a &x0 &en) in &hx.
        let proof hx0
          := Nat0.addition.order.strict.cancellation
                Nat.One
                (Nat0.Fast.convert.into.nat0 (length (convert.from.iterator &x0)))
                (Nat.Fast.convert.into.nat &b + Nat.Fast.convert.into.nat &b)%n0
                &hx.
        leibniz (Iterator.folding.recurrence &f &y &x &a &x0 &en) in |- *.
        match (Iterator.fold.with'.fuel &b &f (&f &y &a) &x0) with | y1 o end |- e1.
        let proof r := Iterator.folding.fuel.resumption &b &f (&f &y &a) &x0.
        leibniz &e1 in &r.
        match &o with | | x1 end.
        * leibniz &r in |- *.
          quod idem est.
        * let proof c := &consumption &b (&f &y &a) &x0 &y1 &x1 &e1.
          leibniz <- &c in &hx0.
          let proof below
            := Nat0.addition.order.strict.cancellation
                  (Nat.Fast.convert.into.nat &b)
                  (Nat0.Fast.convert.into.nat0 (length (convert.from.iterator &x1)))
                  (Nat.Fast.convert.into.nat &b)
                  &hx0.
          leibniz &r in |- *.
          ipso (&IH &y1 &x1 &below).
  }
  ipso (&main &fuel &z &s &h).
Qed.

End fuel. (* List.conversion.iterator.fuel *)

End iterator. (* List.conversion.iterator *)

End conversion. (* List.conversion *)

(* A list is its own starting state, walked by [pop]. Both fields are written as functions,
 * the iterator not named [iterator], so that the OCaml extraction of the record is a value
 * that the value restriction leaves polymorphic.
 *)
Instance List_iterable
  : forall {A : Type}, Iterable (List A) A :=
  fun (A : Type) .
    ({| Iterable.State := List A
      ; Iterable.seed := fun (l : List A) . l
      ; Iterable.iterator :=
          {| Iterator.next := fun (l : List A) . pop l ; Iterator.wf := wf |} |}).

Module iteration. (* List.iteration *)

(* List.iteration.specification *)
Theorem specification
  : forall {A : Type} (l : List A), convert.from.iterator (Iterable.seed l) = l.
Proof.
  intros A l.
  ipso (conversion.iterator.identity &l).
Qed.

End iteration. (* List.iteration *)

Module equality. (* List.equality *)

Module local. (* List.equality.local *)

(* [tester] has to decide equality only for the elements of [l]. *)
(* List.equality.local.reflection *)
Theorem reflection
  : forall {A : Type} (tester : A -> A -> Bool) (l : List A),
      All (fun (a : A) . forall (b : A), tester a b = true <-> a = b) l ->
      forall (m : List A), equal_to tester l m = true <-> l = m.
Proof.
  intros A tester l.
  match &l with | | a l' by IH end per List.induction.
  - intros all m.
    match &m with | | b m' end.
    + simpl in |- *.
      divide et impera; intro e; quod idem est.
    + simpl in |- *.
      divide et impera; intro e; ex &e quodlibet.
  - intros all m.
    simpl in &all.
    match &all with | head rest end.
    match &m with | | b m' end.
    + simpl in |- *.
      divide et impera; intro e; ex &e quodlibet.
    + simpl in |- *.
      let proof first := &head &b.
      let proof others := &IH &rest &m'.
      match (tester &a &b) with | | end.
      * simpl in |- *.
        let proof ab := modus aequans &first, (Identity.reflexivity true).
        divide et impera.
        -- intro e.
          let proof lm := modus aequans &others, &e.
          leibniz &ab, &lm in |- *.
          quod idem est.
        -- intro e.
          match (cons.injectivity &e) with | _ lm end.
          ipso (modus aequans &others, &lm).
      * simpl in |- *.
        divide et impera.
        -- intro e.
          ex &e quodlibet.
        -- intro e.
          match (cons.injectivity &e) with | ab _ end.
          let proof t := modus aequans &first, &ab.
          ex &t quodlibet.
Qed.

End local. (* List.equality.local *)

(* List.equality.reflection *)
Theorem reflection
  : forall {A : Type} {C : Comparable A} (l : List A) (m : List A),
      equal_to Comparable.equal_to l m = true <-> l = m.
Proof.
  intros A C l m.
  lemma all : All (fun (a : A) . forall (b : A), Comparable.equal_to a b = true <-> a = b) &l.
  {
    ipso
      (quantification.all.backward.specification
        (fun (a : A) (c : Contains a &l) . Comparable.reflection a)).
  }
  ipso (equality.local.reflection Comparable.equal_to &l &all &m).
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@List.equality.reflection) :: known ().

End equality. (* List.equality *)

(* A list tells its values apart when its elements do. *)
Instance List_comparable
  : forall {A : Type} {C : Comparable A}, Comparable (List A) :=
  fun (A : Type) (C : Comparable A) .
    ({| Comparable.equal_to := equal_to Comparable.equal_to
      ; Comparable.reflection := equality.reflection |}).

(* A list is ordered lexicographically when its elements are ordered. *)
Instance List_ordered
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop} {C : Ordered compare lt},
      Ordered (List.compare compare) (LessThan compare) :=
  fun (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop) (C : Ordered compare lt) .
    ({| Ordered.transitivity  := comparison.transitivity C
      ; Ordered.specification := comparison.specification C
      ; Ordered.antisymmetry  := comparison.antisymmetry C |}).

Module summation. (* List.summation *)

(* List.summation.folding *)
Theorem folding
  : forall {X : Type} {A : Type} {plus : A -> A -> A} {zero : A} {M : Monoid plus zero}
      (g : X -> A) (l : List X) (a : A),
      fold.left (fun (acc : A) (x : X) . plus acc (g x)) a l = plus a (summation plus zero g l).
Proof.
  intros X A plus zero M g l.
  match &l with | | x l' by IH end per List.induction.
  - intro a.
    simpl in |- *.
    match (Monoid.identity &a) with | _ r end.
    ipso &r.
  - intro a.
    simpl in |- *.
    leibniz (&IH (&plus &a (&g &x))) in |- *.
    ipso (Semi.Group.associativity &a (&g &x) (summation &plus &zero &g &l')).
Qed.

(* List.summation.vanishing *)
Theorem vanishing
  : forall {X : Type} {A : Type} {plus : A -> A -> A} {zero : A} {M : Monoid plus zero}
      (l : List X),
      summation plus zero (fun (_ : X) . zero) l = zero.
Proof.
  intros X A plus zero M l.
  match &l with | | x l' by IH end per List.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz &IH in |- *.
    match (Monoid.identity &zero) with | z _ end.
    ipso &z.
Qed.

(* List.summation.concatenation *)
Theorem concatenation
  : forall {X : Type} {A : Type} {plus : A -> A -> A} {zero : A} {M : Monoid plus zero}
      (g : X -> A) (l1 : List X) (l2 : List X),
      summation plus zero g (l1 ++ l2)
      = plus (summation plus zero g l1) (summation plus zero g l2).
Proof.
  intros X A plus zero M g l1 l2.
  match &l1 with | | x l' by IH end per List.induction.
  - simpl in |- *.
    match (Monoid.identity (summation &plus &zero &g &l2)) with | z _ end.
    ipso &z.
  - simpl in |- *.
    leibniz &IH in |- *.
    ipso
      (Semi.Group.associativity
        (&g &x) (summation &plus &zero &g &l') (summation &plus &zero &g &l2)).
Qed.

(* List.summation.additivity *)
Theorem additivity
  : forall {X : Type} {A : Type} {plus : A -> A -> A} {zero : A} {M : Monoid.Abelian plus zero}
      (g1 : X -> A) (g2 : X -> A) (l : List X),
      summation plus zero (fun (x : X) . plus (g1 x) (g2 x)) l
      = plus (summation plus zero g1 l) (summation plus zero g2 l).
Proof.
  intros X A plus zero M g1 g2 l.
  match &l with | | x l' by IH end per List.induction.
  - simpl in |- *.
    match (Monoid.identity &zero) with | z _ end.
    ipso &z.
  - simpl in |- *.
    leibniz &IH in |- *.
    ipso
      (Commutative.interchange
        (&g1 &x) (&g2 &x) (summation &plus &zero &g1 &l') (summation &plus &zero &g2 &l')).
Qed.

Module homogeneity. (* List.summation.homogeneity *)

(* List.summation.homogeneity.left *)
Theorem left
  : forall {X : Type} {A : Type} {plus : A -> A -> A} {zero : A} {times : A -> A -> A} {one : A}
      {S : Semi.Ring plus zero times one} (c : A) (g : X -> A) (l : List X),
      summation plus zero (fun (x : X) . times c (g x)) l = times c (summation plus zero g l).
Proof.
  intros X A plus zero times one S c g l.
  match &l with | | x l' by IH end per List.induction.
  - simpl in |- *.
    match (Semi.Ring.annihilation &c) with | _ r end.
    ipso &r.
  - simpl in |- *.
    leibniz &IH in |- *.
    match (Semi.Ring.distributivity &c (&g &x) (summation &plus &zero &g &l')) with | d _ end.
    ipso &d.
Qed.

(* List.summation.homogeneity.right *)
Theorem right
  : forall {X : Type} {A : Type} {plus : A -> A -> A} {zero : A} {times : A -> A -> A} {one : A}
      {S : Semi.Ring plus zero times one} (c : A) (g : X -> A) (l : List X),
      summation plus zero (fun (x : X) . times (g x) c) l = times (summation plus zero g l) c.
Proof.
  intros X A plus zero times one S c g l.
  match &l with | | x l' by IH end per List.induction.
  - simpl in |- *.
    match (Semi.Ring.annihilation &c) with | a _ end.
    ipso &a.
  - simpl in |- *.
    leibniz &IH in |- *.
    match (Semi.Ring.distributivity &c (&g &x) (summation &plus &zero &g &l')) with | _ d end.
    ipso &d.
Qed.

End homogeneity. (* List.summation.homogeneity *)

(* List.summation.extensionality *)
Theorem extensionality
  : forall {X : Type} {A : Type} (plus : A -> A -> A) (zero : A) (g1 : X -> A) (g2 : X -> A)
      (l : List X),
      (forall (x : X), l contains_member x -> g1 x = g2 x) ->
      summation plus zero g1 l = summation plus zero g2 l.
Proof.
  intros X A plus zero g1 g2 l.
  match &l with | | x l' by IH end per List.induction.
  - intro h.
    quod idem est.
  - intro h.
    simpl in |- *.
    lemma cx : (&x :: &l') contains_member &x.
    {
      simpl in |- *.
      ipso (disjoin (Identity.reflexivity &x), _).
    }
    lemma h' : forall (y : &X), &l' contains_member y -> &g1 y = &g2 y.
    {
      intros y c.
      lemma c' : (&x :: &l') contains_member y.
      {
        simpl in |- *.
        ipso (disjoin _, &c).
      }
      ipso (&h y &c').
    }
    leibniz (&h &x &cx), (&IH &h') in |- *.
    quod idem est.
Qed.

(* List.summation.interchange *)
Theorem interchange
  : forall {X : Type} {Y : Type} {A : Type} {plus : A -> A -> A} {zero : A}
      {M : Monoid.Abelian plus zero} (f : X -> Y -> A) (l1 : List X) (l2 : List Y),
      summation plus zero (fun (x : X) . summation plus zero (fun (y : Y) . f x y) l2) l1
      = summation plus zero (fun (y : Y) . summation plus zero (fun (x : X) . f x y) l1) l2.
Proof.
  intros X Y A plus zero M f l1 l2.
  match &l1 with | | x l' by IH end per List.induction.
  - simpl in |- *.
    ipso (summation.vanishing &l2).
  - simpl in |- *.
    leibniz &IH in |- *.
    ipso
      (Identity.symmetry
        (summation.additivity
          (fun (y : &Y) . &f &x y)
          (fun (y : &Y) . summation &plus &zero (fun (x0 : &X) . &f x0 y) &l') &l2)).
Qed.

(* List.summation.homomorphism *)
Theorem homomorphism
  : forall {X : Type} {A : Type} {B : Type} (plus : A -> A -> A) (zero : A)
      (plus' : B -> B -> B) (zero' : B) (f : A -> B) (g : X -> A) (l : List X),
      (forall (a : A) (b : A), f (plus a b) = plus' (f a) (f b)) /\ f zero = zero' ->
      f (summation plus zero g l) = summation plus' zero' (fun (x : X) . f (g x)) l.
Proof.
  intros X A B plus zero plus' zero' f g l h.
  match &h with | hp hz end.
  match &l with | | x l' by IH end per List.induction.
  - simpl in |- *.
    ipso &hz.
  - simpl in |- *.
    leibniz (&hp (&g &x) (summation &plus &zero &g &l')), &IH in |- *.
    quod idem est.
Qed.

(* List.summation.mapping *)
Theorem mapping
  : forall {X : Type} {Y : Type} {A : Type} (plus : A -> A -> A) (zero : A) (g : Y -> A)
      (phi : X -> Y) (l : List X),
      summation plus zero g (map phi l) = summation plus zero (fun (x : X) . g (phi x)) l.
Proof.
  intros X Y A plus zero g phi l.
  match &l with | | x l' by IH end per List.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz &IH in |- *.
    quod idem est.
Qed.

(* List.summation.rejection *)
Theorem rejection
  : forall {X : Type} {A : Type} {plus : A -> A -> A} {zero : A} {M : Monoid plus zero}
      (t : X -> Bool) (g : X -> A) (l : List X),
      (forall (x : X), l contains_member x -> t x = false) ->
      summation plus zero (fun (x : X) . Support.iverson zero (g x) (t x)) l = zero.
Proof.
  intros X A plus zero M t g l h.
  lemma same
    : forall (x : &X), &l contains_member x ->
        Support.iverson &zero (&g x) (&t x) = (fun (_ : &X) . &zero) x.
  {
    intros x c.
    leibniz (&h x &c) in |- *.
    quod idem est.
  }
  ipso
    (Identity.transitivity
      (summation.extensionality &plus &zero
        (fun (x : &X) . Support.iverson &zero (&g x) (&t x)) (fun (_ : &X) . &zero) &l &same)
      (summation.vanishing &l)).
Qed.

(* Of a list sorted strictly by [key], [t] picks the one element whose key is
 * [u].
 *)
(* List.summation.selection *)
Theorem selection
  : forall {X : Type} {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} {A : Type} {plus : A -> A -> A} {zero : A} {M : Monoid plus zero}
      (key : X -> K) (u : K) (t : X -> Bool) (g : X -> A) (l : List X) (y : X),
      (forall (x : X), t x = true <-> key x = u) ->
      Sorted (fun (x1 : X) (x2 : X) . Ordered.less_than compare (key x1) (key x2)) l ->
      l contains_member y -> key y = u ->
      summation plus zero (fun (x : X) . Support.iverson zero (g x) (t x)) l = g y.
Proof.
  intros X K compare lt C A plus zero M key u t g l y ht.
  match &l with | | x l' by IH end per List.induction.
  - intros s c e.
    ex &c quodlibet.
  - intros s c e.
    simpl in &s.
    match &s with | ax sl end.
    simpl in &c.
    simpl in |- *.
    match &c with | yx | yl end.
    + leibniz &yx in &e.
      leibniz &yx in |- *.
      let proof tx := modus aequans (&ht &x), &e.
      leibniz &tx in |- *.
      lemma rest : forall (z : &X), &l' contains_member z -> &t z = false.
      {
        intros z cz.
        let proof az := quantification.all.forward.specification &ax z &cz.
        match (&t z) with | | end |- d.
        - let proof kz := modus aequans (&ht z), &d.
          let proof lz
            := modus aequans (Ordered.order.strict.reflection (&key &x) (&key z)), &az.
          leibniz &e, &kz in &lz.
          ex (Ordered.order.strict.irreflexivity &u &lz) quodlibet.
        - quod idem est.
      }
      leibniz (summation.rejection &t &g &l' &rest) in |- *.
      match (Monoid.identity (&g &x)) with | _ r end.
      ipso &r.
    + let proof ay := quantification.all.forward.specification &ax &y &yl.
      lemma tx : &t &x = false.
      {
        match (&t &x) with | | end |- d.
        - let proof kx := modus aequans (&ht &x), &d.
          let proof ly
            := modus aequans (Ordered.order.strict.reflection (&key &x) (&key &y)), &ay.
          leibniz &kx, &e in &ly.
          ex (Ordered.order.strict.irreflexivity &u &ly) quodlibet.
        - quod idem est.
      }
      leibniz &tx, (&IH &sl &yl &e) in |- *.
      match (Monoid.identity (&g &y)) with | z _ end.
      ipso &z.
Qed.

(* List.summation.catamorphism *)
Theorem catamorphism
  : forall {X : Type} {A : Type} (plus : A -> A -> A) (zero : A) (g : X -> A) (l : List X),
      summation plus zero g l
      = fold.right (fun (x : X) (acc : A) . plus (g x) acc) zero l.
Proof.
  intros X A plus zero g l.
  match &l with | | x l' by IH end per List.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz &IH in |- *.
    quod idem est.
Qed.

(* [sum] and [product] are the summation of the elements themselves, under
 * the addition and under the multiplication of [Nat0.Fast], so the laws above
 * hold of both.
 *)
Module specialization. (* List.summation.specialization *)

(* List.summation.specialization.sum *)
Theorem sum
  : forall (l : List Nat0.Fast),
      summation Nat0.Fast.add Nat0.Fast.Zero (fun (x : Nat0.Fast) . x) l = List.sum l.
Proof.
  intro l.
  ipso (summation.catamorphism Nat0.Fast.add Nat0.Fast.Zero (fun (x : Nat0.Fast) . x) &l).
Qed.

(* List.summation.specialization.product *)
Theorem product
  : forall (l : List Nat0.Fast),
      summation Nat0.Fast.mul 1 (fun (x : Nat0.Fast) . x) l = List.product l.
Proof.
  intro l.
  ipso (summation.catamorphism Nat0.Fast.mul 1 (fun (x : Nat0.Fast) . x) &l).
Qed.

End specialization. (* List.summation.specialization *)

End summation. (* List.summation *)

Module Plus. (* List.Plus *)

(* A non-empty list: one element, or one element in front of a non-empty
 * list. It differs from [List] in one constructor: where a list ends with
 * [Nil], this ends with an element, so every value has a first element and
 * the operations that read one are total.
 *
 * The name is that of the Kleene plus. Over an alphabet [A], [A*] (the
 * Kleene star) is every word of zero letters or more, and [A+] every word
 * of one letter or more, the empty word left out. [List A] is the first,
 * so the type of the second is [List.Plus A], written [List+ A].
 *)
(* List.Plus.T *)
Inductive T (A : Type) : Type :=
  | One  : A -> T A
  | Cons : A -> T A -> T A.

Arguments One  {A} a.
Arguments Cons {A} a x.

Abbreviation Plus := T.

(* [List] gives the same token its own meaning in [principia_list_scope]; a scope
 * or a delimiter says which is meant.
 *)
Notation "a :: x" := (Cons a x)
  : principia_list_plus_scope.

(* [ [a] ] is the list of that one element, so a literal ends where [List]'s
 * ends with [ [] ]: [ a :: b :: [c] ] against [ a :: b :: c :: [] ]. The
 * brackets are a closed token and take no level, as [ [] ] does not.
 *)
Notation "[ a ]" := (One a)
  : principia_list_plus_scope.

(* Both scopes are open; this type's own, opened later, wins where a token is
 * in both, so the [List] readings below carry [%list].
 *)
Local Open Scope principia_list_scope.
Local Open Scope principia_list_plus_scope.

(* The eliminator that [match ... per] takes, written out. *)
(* List.Plus.induction *)
Definition induction
  : forall (A : Type) (P : Plus A -> Prop),
      (forall (a : A), P (One a)) ->
      (forall (a : A) (x : Plus A), P x -> P (Cons a x)) ->
      (forall (x : Plus A), P x)
  := fun (A : Type) (P : Plus A -> Prop)
      (base : forall (a : A), P (One a))
      (step : forall (a : A) (x : Plus A), P x -> P (Cons a x)) .
      fix go (x : Plus A) : P x :=
        match x with
        | One a     => base a
        | Cons a x' => step a x' (go x')
        end.

(* List.Plus.head *)
(* [forall {A : Type}, Plus A -> A] *)
Definition head := fun {A : Type} (x : Plus A) .
  match x with
  | One  a   => a
  | Cons a _ => a
  end.

(* List.Plus.last *)
(* [forall {A : Type}, Plus A -> A] *)
Fixpoint last {A : Type} (x : Plus A) : A :=
  match x with
  | One  a    => a
  | Cons _ x' => last x'
  end.

(* The count is a [Nat.Fast] rather than a [Nat0.Fast]: no value of this type
 * holds nothing, so the zero would name a case that cannot arise.
 *)
(* List.Plus.length *)
(* [forall {A : Type}, Plus A -> Nat.Fast] *)
Fixpoint length {A : Type} (x : Plus A) : Nat.Fast :=
  match x with
  | One  _    => Nat.Fast.Unity
  | Cons _ x' => Nat.Fast.increment (length x')
  end.

Module convert. (* List.Plus.convert *)

Module into. (* List.Plus.convert.into *)

(* The forgetful map into [List]: every operation of [List] is reachable
 * through it, and a law proved there transports along it.
 *)
(* List.Plus.convert.into.list *)
(* [forall {A : Type}, Plus A -> List A] *)
Fixpoint list {A : Type} (x : Plus A) : List A :=
  match x with
  | One  a    => (a :: [])%list
  | Cons a x' => (a :: list x')%list
  end.

End into. (* List.Plus.convert.into *)

End convert. (* List.Plus.convert *)

(* Joining two non-empty lists needs no empty case: the left one runs out
 * at an element, which is put in front of the right one.
 *)
(* List.Plus.concat *)
(* [forall {A : Type}, Plus A -> Plus A -> Plus A] *)
Fixpoint concat {A : Type} (x : Plus A) (y : Plus A)
  : Plus A :=
  match x with
  | One  a    => a :: y
  | Cons a x' => a :: concat x' y
  end.

Notation "x ++ y" := (concat x y)
  : principia_list_plus_scope.

(* List.Plus.reverse *)
(* [forall {A : Type}, Plus A -> Plus A] *)
Fixpoint reverse {A : Type} (x : Plus A) : Plus A :=
  match x with
  | One  a    => One a
  | Cons a x' => reverse x' ++ One a
  end.

(* Membership, defined by recursion into [Prop]: at [One b] there is one
 * element to be equal to, and at [Cons b x'] either that one or a member
 * of the rest.
 *)
(* List.Plus.Contains *)
(* [forall {A : Type}, A -> Plus A -> Prop] *)
Fixpoint Contains {A : Type} (a : A) (x : Plus A) : Prop :=
  match x with
  | One  b    => a = b
  | Cons b x' => a = b \/ Contains a x'
  end.

(* As for [List], the laws below read membership through [Container]. *)
Instance List_Plus_container
  : forall {A : Type}, Container (Plus A) A :=
  fun (A : Type) . ({| Container.Contains := @Contains A |}).

Local Open Scope principia_container_scope.

(* List.Plus.map *)
(* [forall {A : Type} {B : Type}, (A -> B) -> Plus A -> Plus B] *)
Fixpoint map {A : Type} {B : Type} (f : A -> B) (x : Plus A)
  : Plus B :=
  match x with
  | One  a    => One (f a)
  | Cons a x' => f a :: map f x'
  end.

(* The greatest element under [le], with no [Option] around it: every value
 * of this type carries one. [le a b] answers whether [a] may precede [b],
 * as it does for [insert] and [sort.insertion].
 *)
(* List.Plus.maximum *)
(* [forall {A : Type}, (A -> A -> Bool) -> Plus A -> A] *)
Fixpoint maximum {A : Type} (le : A -> A -> Bool) (x : Plus A) : A :=
  match x with
  | One  a    => a
  | Cons a x' =>
      match le a (maximum le x') with
      | true  => maximum le x'
      | false => a
      end
  end.

(* List.Plus.minimum *)
(* [forall {A : Type}, (A -> A -> Bool) -> Plus A -> A] *)
Fixpoint minimum {A : Type} (le : A -> A -> Bool) (x : Plus A) : A :=
  match x with
  | One  a    => a
  | Cons a x' =>
      match le a (minimum le x') with
      | true  => a
      | false => minimum le x'
      end
  end.

(* [x] and [y] are as long as each other, and [tester] passes each element of
 * [x] with the element of [y] at its place. [tester] is bound outside the
 * [fix], so the recursion carries the two lists only.
 *)
(* List.Plus.equal_to *)
(* [forall {A : Type}, (A -> A -> Bool) -> Plus A -> Plus A -> Bool] *)
Definition equal_to := fun {A : Type} (tester : A -> A -> Bool) .
  fix go (x : Plus A) (y : Plus A) : Bool :=
    match x, y with
    | One a,     One b     => tester a b
    | Cons a x', Cons b y' => (tester a b && go x' y')%bool
    | _,         _         => false
    end.

Module test. (* List.Plus.test *)

(* Whether [a] is an element of [x], each element tested by [Comparable]. *)
(* List.Plus.test.member *)
(* [forall {A : Type} {C : Comparable A}, A -> Plus A -> Bool] *)
Fixpoint member {A : Type} {C : Comparable A} (a : A) (x : Plus A) : Bool :=
  match x with
  | One  b    => Comparable.equal_to a b
  | Cons b x' => (Comparable.equal_to a b || member a x')%bool
  end.

End test. (* List.Plus.test *)

Module concatenation. (* List.Plus.concatenation *)

(* List.Plus.concatenation.associativity *)
Theorem associativity
  : forall {A : Type} (x : Plus A) (y : Plus A)
      (z : Plus A),
      (x ++ y) ++ z = x ++ (y ++ z).
Proof.
  intros A x y z.
  match x with | a | a x' by IH end per Plus.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz IH in |- *.
    quod idem est.
Qed.

End concatenation. (* List.Plus.concatenation *)

Module length. (* List.Plus.length *)

Module additivity. (* List.Plus.length.additivity *)

Module over. (* List.Plus.length.additivity.over *)

(* List.Plus.length.additivity.over.concatenation *)
Theorem concatenation
  : forall {A : Type} (x : Plus A) (y : Plus A),
      length (x ++ y) = (length x + length y)%nat_fast.
Proof.
  intros A x y.
  match x with | a | a x' by IH end per Plus.induction.
  - simpl in |- *.
    mutatis mutandis in |- *.
    quod idem est.
  - simpl in |- *.
    leibniz IH in |- *.
    mutatis mutandis in |- *.
    quod idem est.
Qed.

End over. (* List.Plus.length.additivity.over *)

End additivity. (* List.Plus.length.additivity *)

End length. (* List.Plus.length *)

Module membership. (* List.Plus.membership *)

Module distributivity. (* List.Plus.membership.distributivity *)

Module over. (* List.Plus.membership.distributivity.over *)

(* List.Plus.membership.distributivity.over.concatenation *)
Theorem concatenation
  : forall {A : Type} (a : A) (x : Plus A) (y : Plus A),
      (x ++ y) contains_member a <-> x contains_member a \/ y contains_member a.
Proof.
  intros A a x y.
  match x with | b | b x' by IH end per Plus.induction.
  - simpl in |- *.
    divide et impera.
    + intro h.
      ipso h.
    + intro h.
      ipso h.
  - simpl in |- *.
    divide et impera.
    + intro h.
      match h with | e | h' end.
      * ipso (disjoin (disjoin e, _), _).
      * modus aequans IH, h' |- d.
        match d with | m | m end.
        -- ipso (disjoin (disjoin _, m), _).
        -- ipso (disjoin _, m).
    + intro h.
      match h with | c | m end.
      * match c with | e | m end.
        -- ipso (disjoin e, _).
        -- modus aequans IH, (disjoin m, _) |- h'.
          ipso (disjoin _, h').
      * modus aequans IH, (disjoin _, m) |- h'.
        ipso (disjoin _, h').
Qed.

End over. (* List.Plus.membership.distributivity.over *)

End distributivity. (* List.Plus.membership.distributivity *)

(* List.Plus.membership.reflection *)
Theorem reflection
  : forall {A : Type} {C : Comparable A} (a : A) (x : Plus A),
      Assert (test.member a x) <-> x contains_member a.
Proof.
  intros A C a x.
  lemma head : forall (b : &A), Assert (Comparable.equal_to &a b) <-> &a = b.
  {
    intro b.
    ipso (Biconditional.transitivity (Assert.specification _) (Comparable.reflection &a b)).
  }
  simpl Container.Contains, List_Plus_container in |- *.
  match &x with | b | b x' by IH end per Plus.induction.
  - simpl test.member, Plus.Contains in |- *.
    ipso (&head &b).
  - simpl test.member, Plus.Contains in |- *.
    ipso
      (Biconditional.transitivity (Assert.disjunction _ _)
        (Disjunction.congruence (&head &b) &IH)).
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@List.Plus.membership.reflection) :: known ().

End membership. (* List.Plus.membership *)

Module reversal. (* List.Plus.reversal *)

Module antidistributivity. (* List.Plus.reversal.antidistributivity *)

Module over. (* List.Plus.reversal.antidistributivity.over *)

(* List.Plus.reversal.antidistributivity.over.concatenation *)
Theorem concatenation
  : forall {A : Type} (x : Plus A) (y : Plus A),
      reverse (x ++ y) = reverse y ++ reverse x.
Proof.
  intros A x y.
  match x with | a | a x' by IH end per Plus.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz IH in |- *.
    ipso (concatenation.associativity (reverse y) (reverse x') [a]).
Qed.

End over. (* List.Plus.reversal.antidistributivity.over *)

End antidistributivity. (* List.Plus.reversal.antidistributivity *)

(* List.Plus.reversal.involution *)
Theorem involution
  : forall {A : Type} (x : Plus A), reverse (reverse x) = x.
Proof.
  intros A x.
  match x with | a | a x' by IH end per Plus.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz (reversal.antidistributivity.over.concatenation (reverse x') [a]) in |- *.
    simpl in |- *.
    leibniz IH in |- *.
    quod idem est.
Qed.

End reversal. (* List.Plus.reversal *)

Module mapping. (* List.Plus.mapping *)

(* List.Plus.mapping.identity *)
Theorem identity
  : forall (A : Type) (x : Plus A), map (fun (a : A) . a) x = x.
Proof.
  intros A x.
  match x with | a | a x' by IH end per Plus.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz IH in |- *.
    quod idem est.
Qed.

(* List.Plus.mapping.composition *)
Theorem composition
  : forall (A : Type) (B : Type) (C : Type) (f : A -> B) (g : B -> C)
      (x : Plus A),
      map g (map f x) = map (fun (a : A) . g (f a)) x.
Proof.
  intros A B C f g x.
  match x with | a | a x' by IH end per Plus.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz IH in |- *.
    quod idem est.
Qed.

Module preservation. (* List.Plus.mapping.preservation *)

(* List.Plus.mapping.preservation.membership *)
Theorem membership
  : forall {A : Type} {B : Type} (f : A -> B) (a : A) (x : Plus A),
      x contains_member a -> (map f x) contains_member f a.
Proof.
  intros A B f a x.
  match x with | b | b x' by IH end per Plus.induction.
  - simpl in |- *.
    intro e.
    leibniz e in |- *.
    quod idem est.
  - simpl in |- *.
    intro h.
    match h with | e | h' end.
    + lemma facto : &f &a = &f &b.
      {
        leibniz e in |- *.
        quod idem est.
      }
      ipso (disjoin facto, _).
    + ipso (disjoin _, (IH h')).
Qed.

End preservation. (* List.Plus.mapping.preservation *)

End mapping. (* List.Plus.mapping *)

Module maximum. (* List.Plus.maximum *)

(* Neither law below needs a premise that the list is non-empty, nor reads a
 * [Some]: what [List] states around an [Option] is stated here about the
 * element itself.
 *)
(* List.Plus.maximum.bound *)
Theorem bound
  : forall {A : Type} {le : A -> A -> Bool},
      (forall (a : A) (b : A), le a b = true \/ le b a = true) ->
      (forall (a : A) (b : A) (c : A),
        le a b = true -> le b c = true -> le a c = true) ->
      forall (x : Plus A) (a : A),
        x contains_member a -> le a (maximum le x) = true.
Proof.
  intros A le total transitive x.
  match x with | b | b x' by IH end per Plus.induction.
  - intros a h.
    simpl in |- *.
    simpl in h.
    leibniz h in |- *.
    ipso (List.comparison.reflexivity total b).
  - intros a h.
    simpl in h.
    simpl in |- *.
    match (le b (maximum le x')) with end |- s.
    + match h with | e | m end.
      * leibniz e in |- *.
        ipso s.
      * ipso (IH a m).
    + let proof ha := List.comparison.contraposition total s.
      match h with | e | m end.
      * leibniz e in |- *.
        ipso (List.comparison.reflexivity total b).
      * ipso (transitive a (maximum le x') b (IH a m) ha).
Qed.

(* List.Plus.maximum.membership *)
Theorem membership
  : forall {A : Type} (le : A -> A -> Bool) (x : Plus A),
      x contains_member maximum le x.
Proof.
  intros A le x.
  match x with | b | b x' by IH end per Plus.induction.
  - quod idem est.
  - simpl in |- *.
    match (le b (maximum le x')) with end |- s.
    + ipso (disjoin _, IH).
    + ipso (disjoin (refl b), _).
Qed.

End maximum. (* List.Plus.maximum *)

Module minimum. (* List.Plus.minimum *)

(* List.Plus.minimum.bound *)
Theorem bound
  : forall {A : Type} {le : A -> A -> Bool},
      (forall (a : A) (b : A), le a b = true \/ le b a = true) ->
      (forall (a : A) (b : A) (c : A),
        le a b = true -> le b c = true -> le a c = true) ->
      forall (x : Plus A) (a : A),
        x contains_member a -> le (minimum le x) a = true.
Proof.
  intros A le total transitive x.
  match x with | b | b x' by IH end per Plus.induction.
  - intros a h.
    simpl in |- *.
    simpl in h.
    leibniz h in |- *.
    ipso (List.comparison.reflexivity total b).
  - intros a h.
    simpl in h.
    simpl in |- *.
    match (le b (minimum le x')) with end |- s.
    + match h with | e | m end.
      * leibniz e in |- *.
        ipso (List.comparison.reflexivity total b).
      * ipso (transitive b (minimum le x') a s (IH a m)).
    + let proof ha := List.comparison.contraposition total s.
      match h with | e | m end.
      * leibniz e in |- *.
        ipso ha.
      * ipso (IH a m).
Qed.

(* List.Plus.minimum.membership *)
Theorem membership
  : forall {A : Type} (le : A -> A -> Bool) (x : Plus A),
      x contains_member minimum le x.
Proof.
  intros A le x.
  match x with | b | b x' by IH end per Plus.induction.
  - quod idem est.
  - simpl in |- *.
    match (le b (minimum le x')) with end |- s.
    + ipso (disjoin (refl b), _).
    + ipso (disjoin _, IH).
Qed.

End minimum. (* List.Plus.minimum *)

Module conversion. (* List.Plus.conversion *)

(* The three laws below say that [convert.into.list] keeps the join, the
 * count and membership, so a statement about a [List.Plus] can be moved to
 * its list and a [List] law brought back.
 *)
Module distributivity. (* List.Plus.conversion.distributivity *)

Module over. (* List.Plus.conversion.distributivity.over *)

(* List.Plus.conversion.distributivity.over.concatenation *)
Theorem concatenation
  : forall {A : Type} (x : Plus A) (y : Plus A),
      convert.into.list (x ++ y) = List.concat (convert.into.list x) (convert.into.list y).
Proof.
  intros A x y.
  match x with | a | a x' by IH end per Plus.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz IH in |- *.
    quod idem est.
Qed.

End over. (* List.Plus.conversion.distributivity.over *)

End distributivity. (* List.Plus.conversion.distributivity *)

(* List.Plus.conversion.length *)
Theorem length
  : forall {A : Type} (x : Plus A),
      List.length (convert.into.list x) = length x.
Proof.
  intros A x.
  match x with | a | a x' by IH end per Plus.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz IH in |- *.
    quod idem est.
Qed.

(* List.Plus.conversion.membership *)
Theorem membership
  : forall {A : Type} (a : A) (x : Plus A),
      x contains_member a <-> List.Contains a (convert.into.list x).
Proof.
  intros A a x.
  match x with | b | b x' by IH end per Plus.induction.
  - simpl in |- *.
    divide et impera.
    + intro e.
      ipso (disjoin e, _).
    + intro h.
      match h with | e | f end.
      * ipso e.
      * ex f quodlibet.
  - simpl in |- *.
    divide et impera.
    + intro h.
      match h with | e | m end.
      * ipso (disjoin e, _).
      * modus aequans IH, m |- m'.
        ipso (disjoin _, m').
    + intro h.
      match h with | e | m end.
      * ipso (disjoin e, _).
      * modus aequans IH, m |- m'.
        ipso (disjoin _, m').
Qed.

(* The [Option] that [List]'s extrema carry is about emptiness and nothing
 * else: on a list that came from here it is always a [Some], and what it
 * wraps is the answer this type gives outright.
 *)
(* List.Plus.conversion.maximum *)
Theorem maximum
  : forall {A : Type} (le : A -> A -> Bool) (x : Plus A),
      List.maximum le (convert.into.list x) = Some (maximum le x).
Proof.
  intros A le x.
  match x with | a | a x' by IH end per Plus.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz IH in |- *.
    simpl in |- *.
    match (le a (maximum le x')) with end |- s; quod idem est.
Qed.

(* List.Plus.conversion.minimum *)
Theorem minimum
  : forall {A : Type} (le : A -> A -> Bool) (x : Plus A),
      List.minimum le (convert.into.list x) = Some (minimum le x).
Proof.
  intros A le x.
  match x with | a | a x' by IH end per Plus.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz IH in |- *.
    simpl in |- *.
    match (le a (minimum le x')) with end |- s; quod idem est.
Qed.

End conversion. (* List.Plus.conversion *)

Module equality. (* List.Plus.equality *)

(* List.Plus.equality.reflection *)
Theorem reflection
  : forall {A : Type} {C : Comparable A} (x : Plus A) (y : Plus A),
      equal_to Comparable.equal_to x y = true <-> x = y.
Proof.
  intros A C x y.
  divide et impera.
  - extro &y.
    match &x with | One a | Cons a (x' by IH) end per Plus.induction.
    + intros y e.
      match &y with | b | b y' end.
      * simpl in &e.
        let proof ra : Comparable.equal_to &a &b = true <-> &a = &b := Comparable.reflection &a &b.
        leibniz (modus aequans &ra, &e) in |- *.
        quod idem est.
      * ex &e quodlibet.
    + intros y e.
      match &y with | b | b y' end.
      * ex &e quodlibet.
      * simpl in &e.
        modus aequans (Bool.conjunction.truth.specification _ _), &e |- s.
        match &s with | ea er end.
        let proof ra : Comparable.equal_to &a &b = true <-> &a = &b := Comparable.reflection &a &b.
        leibniz (modus aequans &ra, &ea), (&IH &y' &er) in |- *.
        quod idem est.
  - intro e.
    leibniz <- &e in |- *.
    rm &e.
    match &x with | One a | Cons a (x' by IH) end per Plus.induction.
    + let proof ra : Comparable.equal_to &a &a = true <-> &a = &a := Comparable.reflection &a &a.
      ipso (modus aequans &ra, (Identity.reflexivity &a)).
    + let proof ra : Comparable.equal_to &a &a = true <-> &a = &a := Comparable.reflection &a &a.
      let proof ta := modus aequans &ra, (Identity.reflexivity &a).
      let proof parts := conjoin &ta, &IH.
      modus aequans
        (Bool.conjunction.truth.specification
          (Comparable.equal_to &a &a) (equal_to Comparable.equal_to &x' &x')),
        &parts |- whole.
      ipso &whole.
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@List.Plus.equality.reflection) :: known ().

End equality. (* List.Plus.equality *)

(* A non-empty list walks as the list it forgets into. *)
Instance List_Plus_iterable
  : forall {A : Type}, Iterable (Plus A) A :=
  fun (A : Type) .
    ({| Iterable.State := List A
      ; Iterable.seed := fun (x : Plus A) . convert.into.list x
      ; Iterable.iterator :=
          {| Iterator.next := fun (l : List A) . List.pop l ; Iterator.wf := List.wf |} |}).

Module iteration. (* List.Plus.iteration *)

(* List.Plus.iteration.specification *)
Theorem specification
  : forall {A : Type} (x : Plus A),
      List.convert.from.iterator (Iterable.seed x) = convert.into.list x.
Proof.
  intros A x.
  ipso (List.conversion.iterator.identity (convert.into.list &x)).
Qed.

End iteration. (* List.Plus.iteration *)

(* A list tells its values apart when its elements do. *)
Instance List_Plus_comparable
  : forall {A : Type} {C : Comparable A}, Comparable (Plus A) :=
  fun (A : Type) (C : Comparable A) .
    ({| Comparable.equal_to := equal_to Comparable.equal_to
      ; Comparable.reflection := equality.reflection |}).

End Plus. (* List.Plus *)

Abbreviation Plus := Plus.T.

(* [List+ A] is [List.Plus A], written as the Kleene plus of [List]. *)
Notation "'List+'" := Plus.

Module Heterogeneous. (* List.Heterogeneous *)

(* A list whose every place has a type of its own, the one [types] gives it:
 * the n-ary product, a [Product] of the first element and the rest, ending in
 * [Unit].
 *)
(* List.Heterogeneous.T *)
(* [List Type -> Type] *)
Fixpoint T (types : List Type) : Type :=
  match types with
  | []          => Unit
  | A :: types' => Product A (T types')
  end.

Abbreviation Heterogeneous := T.

(* Parsing only: the constructors are [Product]'s and [Unit]'s, which print by
 * their own notations everywhere else.
 *)
Notation "[]" := Unit.introduction (only parsing)
  : principia_list_heterogeneous_scope.

Notation "a :: x" := (Product.introduction a x) (only parsing)
  : principia_list_heterogeneous_scope.

(* The type at place [i], counted from [Nat0.Zero]; past the end it is [Unit],
 * a place where [get] answers [None].
 *)
(* List.Heterogeneous.Element *)
(* [List Type -> Nat0 -> Type] *)
Fixpoint Element (types : List Type) (i : Nat0) : Type :=
  match types with
  | []          => Unit
  | A :: types' =>
      match i with
      | Nat0.Zero                        => A
      | Nat0.Positive Nat.One            => Element types' Nat0.Zero
      | Nat0.Positive (Nat.Successor i') => Element types' i'
      end
  end.

(* The element at place [i], [None] past the end; the index is peeled as
 * [List.nth] peels it.
 *)
(* List.Heterogeneous.get *)
(* [forall {types : List Type},
 *    Heterogeneous types -> forall (i : Nat0), Option (Element types i)]
 *)
Fixpoint get {types : List Type}
  : Heterogeneous types -> forall (i : Nat0), Option (Element types i) :=
  match types return Heterogeneous types -> forall (i : Nat0), Option (Element types i) with
  | []          => fun (_ : Unit) (i : Nat0) . None
  | A :: types' =>
      fun (x : Product A (Heterogeneous types')) (i : Nat0) .
        match x with
        | Product.introduction a x' =>
            match i return Option (Element (A :: types') i) with
            | Nat0.Zero                        => Some a
            | Nat0.Positive Nat.One            => get x' Nat0.Zero
            | Nat0.Positive (Nat.Successor i') => get x' i'
            end
        end
  end.

(* List.Heterogeneous.concat *)
(* [forall {types1 : List Type} {types2 : List Type},
 *    Heterogeneous types1 -> Heterogeneous types2 -> Heterogeneous (types1 ++ types2)]
 *)
Fixpoint concat {types1 : List Type} {types2 : List Type}
  : Heterogeneous types1 -> Heterogeneous types2 -> Heterogeneous (types1 ++ types2) :=
  match types1 return
    Heterogeneous types1 -> Heterogeneous types2 -> Heterogeneous (types1 ++ types2) with
  | []           => fun (_ : Unit) (y : Heterogeneous types2) . y
  | A :: types1' =>
      fun (x : Product A (Heterogeneous types1')) (y : Heterogeneous types2) .
        match x with
        | Product.introduction a x' => Product.introduction a (concat x' y)
        end
  end.

(* The inverse of [concat]: the first [length types1] places, and the rest. *)
(* List.Heterogeneous.split *)
(* [forall {types1 : List Type} {types2 : List Type},
 *    Heterogeneous (types1 ++ types2) -> Product (Heterogeneous types1) (Heterogeneous types2)]
 *)
Fixpoint split {types1 : List Type} {types2 : List Type}
  : Heterogeneous (types1 ++ types2) -> Product (Heterogeneous types1) (Heterogeneous types2) :=
  match types1 return
    Heterogeneous (types1 ++ types2) -> Product (Heterogeneous types1) (Heterogeneous types2) with
  | []           => fun (z : Heterogeneous types2) . Product.introduction Unit.introduction z
  | A :: types1' =>
      fun (z : Product A (Heterogeneous (types1' ++ types2))) .
        match z with
        | Product.introduction a z' =>
            match split (types1 := types1') (types2 := types2) z' with
            | Product.introduction x y => Product.introduction (Product.introduction a x) y
            end
        end
  end.

Module convert. (* List.Heterogeneous.convert *)

Module into. (* List.Heterogeneous.convert.into *)

(* List.Heterogeneous.convert.into.product *)
(* [forall {A : Type} {B : Type}, Heterogeneous (A :: B :: []) -> Product A B] *)
Definition product
  : forall {A : Type} {B : Type}, Heterogeneous (A :: B :: []) -> Product A B
  := fun {A : Type} {B : Type} (x : Heterogeneous (A :: B :: [])) .
       match x with
       | Product.introduction a (Product.introduction b _) => Product.introduction a b
       end.

End into. (* List.Heterogeneous.convert.into *)

Module from. (* List.Heterogeneous.convert.from *)

(* List.Heterogeneous.convert.from.product *)
(* [forall {A : Type} {B : Type}, Product A B -> Heterogeneous (A :: B :: [])] *)
Definition product
  : forall {A : Type} {B : Type}, Product A B -> Heterogeneous (A :: B :: [])
  := fun {A : Type} {B : Type} (p : Product A B) .
       match p with
       | Product.introduction a b =>
           Product.introduction a (Product.introduction b Unit.introduction)
       end.

End from. (* List.Heterogeneous.convert.from *)

End convert. (* List.Heterogeneous.convert *)

Module conversion. (* List.Heterogeneous.conversion *)

Module product. (* List.Heterogeneous.conversion.product *)

(* List.Heterogeneous.conversion.product.retraction *)
Theorem retraction
  : forall {A : Type} {B : Type} (p : Product A B),
      convert.into.product (convert.from.product p) = p.
Proof.
  intros A B p.
  match &p with | a b end.
  quod idem est.
Qed.

(* List.Heterogeneous.conversion.product.section *)
Theorem section
  : forall {A : Type} {B : Type} (x : Heterogeneous (A :: B :: [])),
      convert.from.product (convert.into.product x) = x.
Proof.
  intros A B x.
  match &x with | a rest end.
  match &rest with | b u end.
  match &u with | end.
  quod idem est.
Qed.

End product. (* List.Heterogeneous.conversion.product *)

End conversion. (* List.Heterogeneous.conversion *)

Module retrieval. (* List.Heterogeneous.retrieval *)

(* List.Heterogeneous.retrieval.first *)
Theorem first
  : forall {A : Type} {types : List Type} (a : A) (x : Heterogeneous types),
      get (types := A :: types) (Product.introduction a x) Nat0.Zero = Some a.
Proof.
  intros A types a x.
  quod idem est.
Qed.

(* List.Heterogeneous.retrieval.boundary *)
Theorem boundary
  : forall {types : List Type} (x : Heterogeneous types),
      get x (Nat0.Fast.convert.into.nat0 (length types)) = None.
Proof.
  intro types.
  match types with | | A types' by IH end per List.induction.
  - intro x.
    quod idem est.
  - intro x.
    match &x with | a x' end.
    lemma cons
      : Nat0.Fast.convert.into.nat0 (length (&A :: &types'))
        = Nat0.increment (Nat0.Fast.convert.into.nat0 (length &types')).
    {
      ipso (Nat0.Fast.conversion.incrementation (length &types')).
    }
    leibniz &cons in |- *.
    match (Nat0.Fast.convert.into.nat0 (length &types')) with | | p end.
    + simpl in |- *.
      ipso (&IH &x').
    + simpl in |- *.
      ipso (&IH &x').
Qed.

End retrieval. (* List.Heterogeneous.retrieval *)

Module concatenation. (* List.Heterogeneous.concatenation *)

Module inversion. (* List.Heterogeneous.concatenation.inversion *)

(* List.Heterogeneous.concatenation.inversion.splitting *)
Theorem splitting
  : forall {types1 : List Type} {types2 : List Type} (z : Heterogeneous (types1 ++ types2)),
      concat (Product.first (split z)) (Product.second (split z)) = z.
Proof.
  intros types1 types2.
  match types1 with | | A types1' by IH end per List.induction.
  - intro z.
    quod idem est.
  - intro z.
    match &z with | a z' end.
    simpl in |- *.
    let proof h := &IH &z'.
    match (split (types1 := &types1') (types2 := &types2) &z') with | x y end.
    simpl in &h |- *.
    leibniz &h in |- *.
    (* The two pairs differ only in how their second type is written,
     * [Heterogeneous (types1' ++ types2)] against its unfolding.
     *)
    quod idem est.
Qed.

End inversion. (* List.Heterogeneous.concatenation.inversion *)

End concatenation. (* List.Heterogeneous.concatenation *)

Module splitting. (* List.Heterogeneous.splitting *)

Module inversion. (* List.Heterogeneous.splitting.inversion *)

(* List.Heterogeneous.splitting.inversion.concatenation *)
Theorem concatenation
  : forall {types1 : List Type} {types2 : List Type}
      (x : Heterogeneous types1) (y : Heterogeneous types2),
      split (concat x y) = Product.introduction x y.
Proof.
  intros types1 types2.
  match types1 with | | A types1' by IH end per List.induction.
  - intros x y.
    match &x with | end.
    quod idem est.
  - intros x y.
    match &x with | a x' end.
    simpl in |- *.
    leibniz (&IH &x' &y) in |- *.
    quod idem est.
Qed.

End inversion. (* List.Heterogeneous.splitting.inversion *)

End splitting. (* List.Heterogeneous.splitting *)

End Heterogeneous. (* List.Heterogeneous *)

Abbreviation Heterogeneous := Heterogeneous.T.

Module Fixed. (* List.Fixed *)

Module Plus. (* List.Fixed.Plus *)

(* A list of exactly [k] elements of [A], [k] a [Nat] and so at least one:
 * [k] nested [Product]s of [A] ending in [Unit], the values a heterogeneous
 * list of [k] places of type [A] has. It is computed from [k] itself rather
 * than from a [List Type], which would put [A] a universe below [List]'s own
 * operations and leave no room for the instances of [Fixed]. The name is
 * that of [List.Plus]: one element or more.
 *)
(* List.Fixed.Plus.T *)
(* [Nat -> Type -> Type] *)
Fixpoint T (k : Nat) (A : Type) : Type :=
  match k with
  | Nat.One          => Product A Unit
  | Nat.Successor k' => Product A (T k' A)
  end.

Abbreviation Plus := T.

(* List.Fixed.Plus.map *)
(* [forall {A : Type} {B : Type}, (A -> B) -> forall {k : Nat}, Plus k A -> Plus k B] *)
Fixpoint map {A : Type} {B : Type} (f : A -> B) {k : Nat} : Plus k A -> Plus k B :=
  match k return Plus k A -> Plus k B with
  | Nat.One          =>
      fun (x : Product A Unit) .
        match x with
        | Product.introduction a u => Product.introduction (f a) u
        end
  | Nat.Successor k' =>
      fun (x : Product A (Plus k' A)) .
        match x with
        | Product.introduction a x' => Product.introduction (f a) (map f (k := k') x')
        end
  end.

Module convert. (* List.Fixed.Plus.convert *)

Module into. (* List.Fixed.Plus.convert.into *)

(* List.Fixed.Plus.convert.into.list *)
(* [forall {A : Type} {k : Nat}, Plus k A -> List A] *)
Fixpoint list {A : Type} {k : Nat} : Plus k A -> List A :=
  match k return Plus k A -> List A with
  | Nat.One          =>
      fun (x : Product A Unit) .
        match x with
        | Product.introduction a _ => a :: []
        end
  | Nat.Successor k' =>
      fun (x : Product A (Plus k' A)) .
        match x with
        | Product.introduction a x' => a :: list (k := k') x'
        end
  end.

End into. (* List.Fixed.Plus.convert.into *)

Module from. (* List.Fixed.Plus.convert.from *)

(* The length is given, since a list of any other length has no answer. *)
(* List.Fixed.Plus.convert.from.list *)
(* [forall {A : Type} (k : Nat), List A -> Option (Plus k A)] *)
Fixpoint list {A : Type} (k : Nat) (l : List A) : Option (Plus k A) :=
  match k return Option (Plus k A) with
  | Nat.One          =>
      match l with
      | a :: [] => Some (Product.introduction a Unit.introduction)
      | _       => None
      end
  | Nat.Successor k' =>
      match l with
      | []      => None
      | a :: l' => Option.map (Product.introduction a) (list k' l')
      end
  end.

End from. (* List.Fixed.Plus.convert.from *)

End convert. (* List.Fixed.Plus.convert *)

Module conversion. (* List.Fixed.Plus.conversion *)

Module list. (* List.Fixed.Plus.conversion.list *)

(* List.Fixed.Plus.conversion.list.retraction *)
Theorem retraction
  : forall {A : Type} {k : Nat} (x : Plus k A), convert.from.list k (convert.into.list x) = Some x.
Proof.
  intros A k.
  match k with | | k' by IH end per Nat.induction.
  - intro x.
    match &x with | a u end.
    match &u with | end.
    quod idem est.
  - intro x.
    match &x with | a x' end.
    simpl in |- *.
    leibniz (&IH &x') in |- *.
    simpl in |- *.
    (* The two pairs differ only in how their second type is written,
     * [Plus k' A] against its unfolding.
     *)
    quod idem est.
Qed.

(* List.Fixed.Plus.conversion.list.length *)
Theorem length
  : forall {A : Type} {k : Nat} (x : Plus k A),
      List.length (convert.into.list x) = Nat.Fast.convert.from.nat k.
Proof.
  intros A k.
  match k with | | k' by IH end per Nat.induction.
  - intro x.
    match &x with | a u end.
    quod idem est.
  - intro x.
    match &x with | a x' end.
    simpl in |- *.
    leibniz (&IH &x') in |- *.
    quod idem est.
Qed.

(* List.Fixed.Plus.conversion.list.naturality *)
Theorem naturality
  : forall {A : Type} {B : Type} (f : A -> B) {k : Nat} (x : Plus k A),
      convert.into.list (map f x) = List.map f (convert.into.list x).
Proof.
  intros A B f k.
  match k with | | k' by IH end per Nat.induction.
  - intro x.
    match &x with | a u end.
    quod idem est.
  - intro x.
    match &x with | a x' end.
    simpl in |- *.
    leibniz (&IH &x') in |- *.
    quod idem est.
Qed.

End list. (* List.Fixed.Plus.conversion.list *)

End conversion. (* List.Fixed.Plus.conversion *)

(* A list of a fixed length walks as the list it converts into. *)
Instance List_Fixed_Plus_iterable
  : forall {k : Nat} {A : Type}, Iterable (Plus k A) A :=
  fun (k : Nat) (A : Type) .
    ({| Iterable.State := List A
      ; Iterable.seed := fun (x : Plus k A) . convert.into.list x
      ; Iterable.iterator :=
          {| Iterator.next := fun (l : List A) . List.pop l ; Iterator.wf := List.wf |} |}).

Module iteration. (* List.Fixed.Plus.iteration *)

(* List.Fixed.Plus.iteration.specification *)
Theorem specification
  : forall {k : Nat} {A : Type} (x : Plus k A),
      List.convert.from.iterator (Iterable.seed x) = convert.into.list x.
Proof.
  intros k A x.
  ipso (List.conversion.iterator.identity (convert.into.list &x)).
Qed.

End iteration. (* List.Fixed.Plus.iteration *)

End Plus. (* List.Fixed.Plus *)

Abbreviation Plus := Plus.T.

(* A list of exactly [n] elements, all of type [A]: [Unit] for none, else a
 * [Plus].
 *)
(* List.Fixed.T *)
(* [Nat0 -> Type -> Type] *)
Definition T := fun (n : Nat0) (A : Type) .
  match n with
  | Nat0.Zero       => Unit
  | Nat0.Positive k => Plus k A
  end.

Abbreviation Fixed := T.

(* List.Fixed.map *)
(* [forall {n : Nat0} {A : Type} {B : Type}, (A -> B) -> Fixed n A -> Fixed n B] *)
Definition map
  : forall {n : Nat0} {A : Type} {B : Type}, (A -> B) -> Fixed n A -> Fixed n B
  := fun {n : Nat0} {A : Type} {B : Type} (f : A -> B) .
       match n return Fixed n A -> Fixed n B with
       | Nat0.Zero       => fun (x : Unit) . x
       | Nat0.Positive k => Plus.map f (k := k)
       end.

Module convert. (* List.Fixed.convert *)

Module into. (* List.Fixed.convert.into *)

(* List.Fixed.convert.into.list *)
(* [forall {n : Nat0} {A : Type}, Fixed n A -> List A] *)
Definition list
  : forall {n : Nat0} {A : Type}, Fixed n A -> List A
  := fun {n : Nat0} {A : Type} .
       match n return Fixed n A -> List A with
       | Nat0.Zero       => fun (_ : Unit) . []
       | Nat0.Positive k => Plus.convert.into.list (k := k)
       end.

End into. (* List.Fixed.convert.into *)

Module from. (* List.Fixed.convert.from *)

(* The length is given, since a list of any other length has no answer. *)
(* List.Fixed.convert.from.list *)
(* [forall (n : Nat0) {A : Type}, List A -> Option (Fixed n A)] *)
Definition list
  : forall (n : Nat0) {A : Type}, List A -> Option (Fixed n A)
  := fun (n : Nat0) {A : Type} (l : List A) .
       match n return Option (Fixed n A) with
       | Nat0.Zero       =>
           match l with
           | [] => Some Unit.introduction
           | _  => None
           end
       | Nat0.Positive k => Plus.convert.from.list k l
       end.

End from. (* List.Fixed.convert.from *)

End convert. (* List.Fixed.convert *)

(* List.Fixed.get *)
(* [forall {n : Nat0} {A : Type}, Fixed n A -> Nat0.Fast -> Option A] *)
Definition get := fun {n : Nat0} {A : Type} (x : Fixed n A) (i : Nat0.Fast) .
  nth (convert.into.list x) i.

(* List.Fixed.equal_to *)
(* [forall {n : Nat0} {A : Type}, (A -> A -> Bool) -> Fixed n A -> Fixed n A -> Bool] *)
Definition equal_to := fun {n : Nat0} {A : Type} (tester : A -> A -> Bool) (x : Fixed n A)
                         (y : Fixed n A) .
  List.equal_to tester (convert.into.list x) (convert.into.list y).

(* [a] is an element of [x], read on the list of its elements. *)
(* List.Fixed.Contains *)
(* [forall {n : Nat0} {A : Type}, A -> Fixed n A -> Prop] *)
Definition Contains := fun {n : Nat0} {A : Type} (a : A) (x : Fixed n A) .
  List.Contains a (convert.into.list x).

Module test. (* List.Fixed.test *)

(* Whether [a] is an element of [x], read on the list of its elements. *)
(* List.Fixed.test.member *)
(* [forall {n : Nat0} {A : Type} {C : Comparable A}, A -> Fixed n A -> Bool] *)
Definition member := fun {n : Nat0} {A : Type} {C : Comparable A} (a : A) (x : Fixed n A) .
  List.test.member a (convert.into.list x).

End test. (* List.Fixed.test *)

Module conversion. (* List.Fixed.conversion *)

Module list. (* List.Fixed.conversion.list *)

(* List.Fixed.conversion.list.retraction *)
Theorem retraction
  : forall {n : Nat0} {A : Type} (x : Fixed n A),
      convert.from.list n (convert.into.list x) = Some x.
Proof.
  intros n A x.
  match &n with | | k end.
  - match &x with | end.
    simpl in |- *.
    (* The two sides differ only in how the type under [Some] is written,
     * [Fixed Nat0.Zero A] against [Unit].
     *)
    quod idem est.
  - simpl in |- *.
    ipso (Fixed.Plus.conversion.list.retraction &x).
Qed.

(* List.Fixed.conversion.list.length *)
Theorem length
  : forall {n : Nat0} {A : Type} (x : Fixed n A),
      List.length (convert.into.list x) = Nat0.Fast.convert.from.nat0 n.
Proof.
  intros n A x.
  match &n with | | k end.
  - quod idem est.
  - simpl in |- *.
    ipso (Fixed.Plus.conversion.list.length &x).
Qed.

(* List.Fixed.conversion.list.injectivity *)
Theorem injectivity
  : forall {n : Nat0} {A : Type} (x : Fixed n A) (y : Fixed n A),
      convert.into.list x = convert.into.list y -> x = y.
Proof.
  intros n A x y e.
  let proof hx := Fixed.conversion.list.retraction &x.
  let proof hy := Fixed.conversion.list.retraction &y.
  leibniz &e in &hx.
  leibniz &hy in &hx.
  ipso (Option.some.injectivity &hx).
Qed.

(* List.Fixed.conversion.list.naturality *)
Theorem naturality
  : forall {n : Nat0} {A : Type} {B : Type} (f : A -> B) (x : Fixed n A),
      convert.into.list (map f x) = List.map f (convert.into.list x).
Proof.
  intros n A B f x.
  match &n with | | k end.
  - quod idem est.
  - simpl in |- *.
    ipso (Fixed.Plus.conversion.list.naturality &f &x).
Qed.

End list. (* List.Fixed.conversion.list *)

End conversion. (* List.Fixed.conversion *)

Module membership. (* List.Fixed.membership *)

(* List.Fixed.membership.reflection *)
Theorem reflection
  : forall {n : Nat0} {A : Type} {C : Comparable A} (a : A) (x : Fixed n A),
      Assert (test.member a x) <-> Contains a x.
Proof.
  intros n A C a x.
  simpl test.member, Contains in |- *.
  ipso (List.membership.reflection &a (convert.into.list &x)).
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@List.Fixed.membership.reflection) :: known ().

End membership. (* List.Fixed.membership *)

Module mapping. (* List.Fixed.mapping *)

(* List.Fixed.mapping.identity *)
Theorem identity
  : forall {n : Nat0} {A : Type} (x : Fixed n A), map (fun (a : A) . a) x = x.
Proof.
  intros n A x.
  let proof h := Fixed.conversion.list.naturality (fun (a : A) . a) &x.
  leibniz (List.mapping.identity (convert.into.list &x)) in &h.
  ipso (Fixed.conversion.list.injectivity _ _ &h).
Qed.

(* List.Fixed.mapping.composition *)
Theorem composition
  : forall {n : Nat0} {A : Type} {B : Type} {C : Type} (f : A -> B) (g : B -> C)
      (x : Fixed n A),
      map g (map f x) = map (fun (a : A) . g (f a)) x.
Proof.
  intros n A B C f g x.
  let proof h := Fixed.conversion.list.naturality &g (map &f &x).
  leibniz (Fixed.conversion.list.naturality &f &x) in &h.
  leibniz (List.mapping.composition &f &g (convert.into.list &x)) in &h.
  leibniz <- (Fixed.conversion.list.naturality (fun (a : A) . &g (&f a)) &x) in &h.
  ipso (Fixed.conversion.list.injectivity _ _ &h).
Qed.

End mapping. (* List.Fixed.mapping *)

Module equality. (* List.Fixed.equality *)

(* List.Fixed.equality.reflection *)
Theorem reflection
  : forall {n : Nat0} {A : Type} {C : Comparable A} (x : Fixed n A) (y : Fixed n A),
      equal_to Comparable.equal_to x y = true <-> x = y.
Proof.
  intros n A C x y.
  simpl equal_to in |- *.
  let proof h := List.equality.reflection (convert.into.list &x) (convert.into.list &y).
  divide et impera.
  - intro t.
    ipso (Fixed.conversion.list.injectivity &x &y (modus aequans &h, &t)).
  - intro e.
    leibniz &e in &h |- *.
    ipso (modus aequans &h, (Identity.reflexivity (convert.into.list &y))).
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@List.Fixed.equality.reflection) :: known ().

End equality. (* List.Fixed.equality *)

(* A list of a fixed length walks as the list it converts into. *)
Instance List_Fixed_iterable
  : forall {n : Nat0} {A : Type}, Iterable (Fixed n A) A :=
  fun (n : Nat0) (A : Type) .
    ({| Iterable.State := List A
      ; Iterable.seed := fun (x : Fixed n A) . convert.into.list x
      ; Iterable.iterator :=
          {| Iterator.next := fun (l : List A) . List.pop l ; Iterator.wf := List.wf |} |}).

Module iteration. (* List.Fixed.iteration *)

(* List.Fixed.iteration.specification *)
Theorem specification
  : forall {n : Nat0} {A : Type} (x : Fixed n A),
      List.convert.from.iterator (Iterable.seed x) = convert.into.list x.
Proof.
  intros n A x.
  ipso (List.conversion.iterator.identity (convert.into.list &x)).
Qed.

End iteration. (* List.Fixed.iteration *)

(* A list of a fixed length tells its values apart when its elements do. *)
Instance List_Fixed_comparable
  : forall {n : Nat0} {A : Type} {C : Comparable A}, Comparable (Fixed n A) :=
  fun (n : Nat0) (A : Type) (C : Comparable A) .
    ({| Comparable.equal_to := equal_to Comparable.equal_to
      ; Comparable.reflection := equality.reflection |}).

End Fixed. (* List.Fixed *)

Abbreviation Fixed := Fixed.T.

End List. (* List *)

Abbreviation List := List.T.

Existing Instance List.List_comparable.

Existing Instance List.List_ordered.

Existing Instance List.Plus.List_Plus_comparable.

Existing Instance List.Fixed.List_Fixed_comparable.

Existing Instance List.List_container.

Existing Instance List.Plus.List_Plus_container.

Existing Instance List.List_iterable.

Existing Instance List.Plus.List_Plus_iterable.

Existing Instance List.Fixed.List_Fixed_iterable.

Existing Instance List.Fixed.Plus.List_Fixed_Plus_iterable.

(* Only the notations are exported, not the constructors: [ [] ] and [::] are
 * the spellings a file that imports this one wants, while [Nil] and [Cons]
 * are the names a second container would collide with.
 *)
Export (notations) List.
Export (notations) List.Plus.
Export (notations) List.Heterogeneous.

(* The plugin behind [String Notation] finds the list type by this name and
 * builds a list by constructor position, so [Nil] stays the first
 * constructor and [Cons] the second.
 *)
Register List.T as core.list.type.

Instance List_concat_monoid
  : forall {A : Type}, Monoid (@List.concat A) List.Nil :=
  fun (A : Type) .
    ({| Monoid.semigroup :=
          {| Semi.Group.associativity := @List.concatenation.associativity A |}
      ; Monoid.identity := @List.concatenation.identity A |}).

Instance List_functor
  : Functor List :=
  {| Functor.map         := fun (A : Type) (B : Type) . List.map
   ; Functor.identity    := @List.mapping.identity
   ; Functor.composition := @List.mapping.composition |}.

Instance List_monad
  : Monad List :=
  {| Monad.unit          := fun (A : Type) (a : A) . (a :: [])%list
   ; Monad.bind          := fun (A : Type) (B : Type) . List.bind
   ; Monad.identity      :=
       fun (A : Type) (B : Type) (a : A) (f : A -> List B) (l : List A) .
         conjoin (List.binding.left.identity a f), (List.binding.right.identity l)
   ; Monad.associativity := @List.binding.associativity |}.

Instance List_sized
  : forall {A : Type}, Sized (List A) :=
  fun (A : Type) . ({| Sized.cardinality := @List.length A |}).

Instance List_Fixed_functor
  : forall {n : Nat0}, Functor (List.Fixed n) :=
  fun (n : Nat0) .
    ({| Functor.map         := fun (A : Type) (B : Type) . @List.Fixed.map n A B
      ; Functor.identity    := @List.Fixed.mapping.identity n
      ; Functor.composition := @List.Fixed.mapping.composition n |}).

(* The count is the length the type fixes, in binary. *)
Instance List_Fixed_sized
  : forall {n : Nat0} {A : Type}, Sized (List.Fixed n A) :=
  fun (n : Nat0) (A : Type) .
    ({| Sized.cardinality := fun (_ : List.Fixed n A) . Nat0.Fast.convert.from.nat0 n |}).

Instance List_Fixed_container
  : forall {n : Nat0} {A : Type}, Container (List.Fixed n A) A :=
  fun (n : Nat0) (A : Type) .
    ({| Container.Contains := @List.Fixed.Contains n A |}).

(* Only a semigroup, where [List] is a monoid: the identity would be an empty
 * non-empty list.
 *)
Instance List_Plus_concat_semigroup
  : forall {A : Type}, Semi.Group (@List.Plus.concat A) :=
  fun (A : Type) .
    ({| Semi.Group.associativity := @List.Plus.concatenation.associativity A |}).

Instance List_Plus_functor
  : Functor List.Plus :=
  {| Functor.map         := fun (A : Type) (B : Type) . List.Plus.map
   ; Functor.identity    := @List.Plus.mapping.identity
   ; Functor.composition := @List.Plus.mapping.composition |}.

(* The count is a [Nat.Fast], which [Sized] takes as the positive case of a
 * [Nat0.Fast]: the class has to admit an empty container, this type
 * never is one.
 *)
Instance List_Plus_sized
  : forall {A : Type}, Sized (List+ A) :=
  fun (A : Type) .
    ({| Sized.cardinality :=
          fun (x : List+ A) .
            List.Plus.length x |}).
