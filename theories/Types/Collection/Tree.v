(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Tactic.EX_FALSO_QUODLIBET.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Former.Assert.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Number.Nat.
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
From Principia Require Import Types.Typeclass.Membership.
From Principia Require Import Types.Typeclass.Or.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Sized.

#[local]
Unset Elimination Schemes.

Module Tree. (* Tree *)

Module Binary. (* Tree.Binary *)

(* A binary tree is a leaf, which holds nothing, or a node: one element
 * between a left and a right subtree.
 *)
(* Tree.Binary.T *)
Inductive T (A : \Universe) : \Universe :=
  | Leaf : T A
  | Node : T A -> A -> T A -> T A.

#[global]
Arguments Leaf {A}.
#[global]
Arguments Node {A} l a r.

#[export]
Abbreviation Binary := T.

#[local]
Open Scope principia_nat0_fast_scope.
#[local]
Open Scope principia_list_scope.

(* The eliminator that [match ... by] takes, written out. A node has two
 * subtrees, so its step takes two hypotheses, each stated right after the
 * subtree it is about.
 *)
(* Tree.Binary.induction *)
Definition induction
  : \forall (A : \Universe) (P : Binary A -> \Prop),
      P Leaf ->
      (\forall (l : Binary A), P l ->
        \forall (a : A) (r : Binary A), P r -> P (Node l a r)) ->
      (\forall (t : Binary A), P t)
  := \fun (A : \Universe) (P : Binary A -> \Prop) (base : P Leaf)
      (step : \forall (l : Binary A), P l ->
        \forall (a : A) (r : Binary A), P r -> P (Node l a r)) .
      fix go (t : Binary A) : P t :=
        match t with
        | Leaf       => base
        | Node l a r => step l (go l) a r (go r)
        end.

(* [size] counts the elements, so a leaf counts for nothing. *)
(* Tree.Binary.size *)
(* [\forall {A : \Universe}, Binary A -> \Nat0.Fast] *)
Definition size := \fun {A : \Universe} (t : Binary A) .
  (fix go (t : Binary A) (k : \Nat0.Fast -> \Nat0.Fast) : \Nat0.Fast :=
    match t with
    | Leaf       => k Nat0.Fast.Zero
    | Node l _ r => go l (\fun (m : \Nat0.Fast) . go r (\fun (n : \Nat0.Fast) . k (\increment (m \add n))))
    end)
    t (\identity).

#[global]
Arguments size : simpl never.

#[export]
Instance Tree_Binary_sized
  : \forall {A : \Universe}, Sized (Binary A) :=
  \fun (A : \Universe) . ({| Sized.cardinality := @size A |}).

(* The height of a leaf is zero, so a tree of one element has height one. *)
(* Tree.Binary.height *)
(* [\forall {A : \Universe}, Binary A -> \Nat0.Fast] *)
Definition height := \fun {A : \Universe} (t : Binary A) .
  (fix go (t : Binary A) (k : \Nat0.Fast -> \Nat0.Fast) : \Nat0.Fast :=
    match t with
    | Leaf       => k Nat0.Fast.Zero
    | Node l _ r => go l (\fun (m : \Nat0.Fast) . go r (\fun (n : \Nat0.Fast) . k (\increment (\max m n))))
    end)
    t (\identity).

#[global]
Arguments height : simpl never.

(* The elements in in-order traversal: those of the left subtree, then the
 * node's own, then those of the right subtree.
 *)
#[export]
Instance Tree_Binary_into_list
  : \forall {A : \Universe}, Binary A \Into \List[A] :=
  \fun (A : \Universe) .
    ({| Into.into :=
        \fun (t : Binary A) .
          (fix go (t : Binary A) (acc : \List[A]) (k : \List[A] -> \List[A]) : \List[A] :=
            match t with
            | Leaf       => k acc
            | Node l a r => go r acc (\fun (ys : \List[A]) . go l (a :: ys) k)
            end)
            t [] (\identity) |}).

(* [map] applies [f] to every element and keeps the shape. *)
(* Tree.Binary.map *)
(* [\forall {A : \Universe} {B : \Universe}, (A -> B) -> Binary A -> Binary B] *)
Definition map := \fun {A : \Universe} {B : \Universe} (f : A -> B) (t : Binary A) .
  (fix go (t : Binary A) (k : Binary B -> Binary B) : Binary B :=
    match t with
    | Leaf       => k Leaf
    | Node l a r => go l (\fun (l' : Binary B) . go r (k \compose Node l' (f a)))
    end)
    t (\identity).

#[global]
Arguments map : simpl never.

(* [mirror] exchanges the two subtrees of every node. *)
(* Tree.Binary.mirror *)
(* [\forall {A : \Universe}, Binary A -> Binary A] *)
Definition mirror := \fun {A : \Universe} (t : Binary A) .
  (fix go (t : Binary A) (k : Binary A -> Binary A) : Binary A :=
    match t with
    | Leaf       => k Leaf
    | Node l a r => go l (\fun (l' : Binary A) . go r (\fun (r' : Binary A) . k (Node r' a l')))
    end)
    t (\identity).

#[global]
Arguments mirror : simpl never.

Module Proposition. (* Tree.Binary.Proposition *)

(* Nothing is in a leaf, and [a] is in a node when it is in the left subtree, is the element
 * itself, or is in the right subtree, in the order the conversion into [\List] gives.
 *)
(* Tree.Binary.Proposition.BelongsTo *)
(* [\forall {A : \Universe}, A -> Binary A -> \Prop] *)
Fixpoint BelongsTo {A : \Universe} (a : A) (t : Binary A) : \Prop :=
  match t with
  | Leaf       => \Falsum
  | Node l b r => BelongsTo a l \Disjunction a = b \Disjunction BelongsTo a r
  end.

#[global]
Arguments BelongsTo : simpl never.

(* Tree.Binary.Proposition.All *)
(* [\forall {A : \Universe}, (A -> \Prop) -> Binary A -> \Prop] *)
Fixpoint All {A : \Universe} (P : A -> \Prop) (t : Binary A) : \Prop :=
  match t with
  | Leaf       => \Verum
  | Node l a r => All P l \Conjunction P a \Conjunction All P r
  end.

(* Tree.Binary.Proposition.Any *)
(* [\forall {A : \Universe}, (A -> \Prop) -> Binary A -> \Prop] *)
Fixpoint Any {A : \Universe} (P : A -> \Prop) (t : Binary A) : \Prop :=
  match t with
  | Leaf       => \Falsum
  | Node l a r => Any P l \Disjunction P a \Disjunction Any P r
  end.

End Proposition. (* Tree.Binary.Proposition *)

(* [All P] holds when every element satisfies [P], [Any P] when some
 * element does. Both recurse into [\Prop] as membership does: a leaf gives
 * the neutral proposition, a node a conjunction or a disjunction.
 *)

(* The same shape, and [tester] passes the two elements at each node.
 * [tester] is bound outside the [fix], so the recursion carries the two
 * trees and its continuation only.
 *)
(* Tree.Binary.equal_to *)
(* [\forall {A : \Universe}, (A -> A -> \Bool) -> Binary A -> Binary A -> \Bool] *)
Definition equal_to := \fun {A : \Universe} (tester : A -> A -> \Bool) (t : Binary A) (u : Binary A) .
  (fix go (t : Binary A) (u : Binary A) (k : \Bool -> \Bool) : \Bool :=
    match t, u with
    | Leaf,          Leaf          => k true
    | Node l1 a1 r1, Node l2 a2 r2 =>
        go l1 l2 (\fun (x : \Bool) . go r1 r2 (\fun (y : \Bool) . k (x \and (tester a1 a2 \and y))))
    | _,             _             => k false
    end)
    t u (\identity).

#[global]
Arguments equal_to : simpl never.

Module hash. (* Tree.Binary.hash *)

(* [t] read into a hasher: a [0] for a leaf; for a node a [1], then its left
 * subtree, its element by [absorber], and its right subtree. A tree's bits
 * end where its last leaf does, so those of one tree never begin another's.
 *)
(* Tree.Binary.hash.absorb *)
(* [\forall {A : \Universe} {S : \Universe} {Code : \Universe},
 *    Hasher S Code -> (A -> S -> S) -> Binary A -> S -> S]
 *)
Definition absorb := \fun {A : \Universe} {S : \Universe} {Code : \Universe} {H : Hasher S Code}
                    (absorber : A -> S -> S) (t : Binary A) (s : S) .
  (fix go (t : Binary A) (s : S) (k : S -> S) : S :=
    match t with
    | Leaf       => k (Hasher.absorb false s)
    | Node l a r => go l (Hasher.absorb true s) (\fun (s' : S) . go r (absorber a s') k)
    end)
    t s (\identity).

#[global]
Arguments absorb : simpl never.

End hash. (* Tree.Binary.hash *)

Module test. (* Tree.Binary.test *)

(* Whether every element of [t] passes [p]. *)
(* Tree.Binary.test.all *)
(* [\forall {A : \Universe}, (A -> \Bool) -> Binary A -> \Bool] *)
Definition all := \fun {A : \Universe} (p : A -> \Bool) (t : Binary A) .
  (fix go (t : Binary A) (k : \Bool -> \Bool) : \Bool :=
    match t with
    | Leaf       => k true
    | Node l a r => go l (\fun (x : \Bool) . go r (\fun (y : \Bool) . k (x \and ((p a) \and y))))
    end)
    t (\identity).

#[global]
Arguments all : simpl never.

End test. (* Tree.Binary.test *)

(* Whether [a] is an element of [t], each element tested by [Comparable], in
 * the order of [Proposition.BelongsTo].
 *)
(* Tree.Binary.belongs_to *)
(* [\forall {A : \Universe} {C : Comparable A}, A -> Binary A -> \Bool] *)
Definition belongs_to := \fun {A : \Universe} {C : Comparable A} (a : A) (t : Binary A) .
  (fix go (t : Binary A) (k : \Bool -> \Bool) : \Bool :=
    match t with
    | Leaf       => k false
    | Node l b r => go l (\fun (x : \Bool) . go r (\fun (y : \Bool) . k (x \or ((a == b) \or y))))
    end)
    t (\identity).

#[global]
Arguments belongs_to : simpl never.

#[export]
Instance Tree_Binary_membership
  : \forall {A : \Universe} {C : Comparable A}, Membership (Binary A) A :=
  \fun (A : \Universe) (C : Comparable A) .
    ({| Membership.belongs_to := @belongs_to A C |}).

(* A tree walks as the list of its elements in order. *)
#[export]
Instance Tree_Binary_iterable
  : \forall {A : \Universe}, Iterable (Binary A) A :=
  \fun (A : \Universe) .
    ({| Iterable.State := \List[A]
      ; Iterable.seed := \fun (t : Binary A) . t \into \List[A]
      ; Iterable.iterator :=
          {| Iterator.curr := \fun (l : \List[A]) . List.head l
           ; Iterator.next := \fun (l : \List[A]) . List.pop l
           ; Iterator.wf   := List.wf |} |}).

(* The loop of [map] hands the tree [map] builds to its continuation. *)
#[local]
Lemma mapping_loop
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (t : Binary A) (k : Binary B -> Binary B),
      (fix go (t : Binary A) (k : Binary B -> Binary B) : Binary B :=
        match t with
        | Leaf       => k Leaf
        | Node l a r => go l (\fun (l' : Binary B) . go r (k \compose Node l' (f a)))
        end)
        t k
      = k (map f t).
Proof.
  intros A B f t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) end by Tree.Binary.induction;
    intro k; try? [quod idem est].
  ipso (trans (trans (IHl _), (IHr _)), (symm (congru k, (trans (IHl _), (IHr _))))).
Qed.

(* [Tree.Binary.Law.mapping.case.recurrence] is stated with [\map] once the [Functor] instance
 * stands; this lemma states it on [map], for the proofs that run on [map] before the instance.
 *)
#[local]
Lemma mapping_case_recurrence
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (l : Binary A) (a : A) (r : Binary A),
      map f (Node l a r) = Node (map f l) (f a) (map f r).
Proof.
  intros A B f l a r.
  ipso (trans (mapping_loop f l _), (mapping_loop f r _)).
Qed.

Module Law1. (* Tree.Binary.Law *)

Module size. (* Tree.Binary.Law.size *)

(* The loop of [size] hands the number [size] counts to its continuation. *)
#[local]
Lemma loop
  : \forall {A : \Universe} (t : Binary A) (k : \Nat0.Fast -> \Nat0.Fast),
      (fix go (t : Binary A) (k : \Nat0.Fast -> \Nat0.Fast) : \Nat0.Fast :=
        match t with
        | Leaf       => k Nat0.Fast.Zero
        | Node l _ r => go l (\fun (m : \Nat0.Fast) . go r (\fun (n : \Nat0.Fast) . k (\increment (m \add n))))
        end)
        t k
      = k (size t).
Proof.
  intros A t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) end by Tree.Binary.induction;
    intro k; try? [quod idem est].
  ipso (trans (trans (IHl _), (IHr _)), (symm (congru k, (trans (IHl _), (IHr _))))).
Qed.

Module case. (* Tree.Binary.Law.size.case *)

(* Tree.Binary.Law.size.case.base *)
Theorem base : \forall {A : \Universe}, \cardinality (@Leaf A) = Nat0.Fast.Zero.
Proof.
  intro A.
  quod idem est.
Qed.

(* Tree.Binary.Law.size.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (l : Binary A) (a : A) (r : Binary A),
      \cardinality (Node l a r) = \increment (\cardinality l \add \cardinality r).
Proof.
  intros A l a r.
  ipso (trans (size.loop l _), (size.loop r _)).
Qed.

End case. (* Tree.Binary.Law.size.case *)

End size. (* Tree.Binary.Law.size *)

Module height. (* Tree.Binary.Law.height *)

(* The loop of [height] hands the height [height] measures to its continuation. *)
#[local]
Lemma loop
  : \forall {A : \Universe} (t : Binary A) (k : \Nat0.Fast -> \Nat0.Fast),
      (fix go (t : Binary A) (k : \Nat0.Fast -> \Nat0.Fast) : \Nat0.Fast :=
        match t with
        | Leaf       => k Nat0.Fast.Zero
        | Node l _ r => go l (\fun (m : \Nat0.Fast) . go r (\fun (n : \Nat0.Fast) . k (\increment (\max m n))))
        end)
        t k
      = k (height t).
Proof.
  intros A t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) end by Tree.Binary.induction;
    intro k; try? [quod idem est].
  ipso (trans (trans (IHl _), (IHr _)), (symm (congru k, (trans (IHl _), (IHr _))))).
Qed.

Module case. (* Tree.Binary.Law.height.case *)

(* Tree.Binary.Law.height.case.base *)
Theorem base : \forall {A : \Universe}, height (@Leaf A) = Nat0.Fast.Zero.
Proof.
  intro A.
  quod idem est.
Qed.

(* Tree.Binary.Law.height.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (l : Binary A) (a : A) (r : Binary A),
      height (Node l a r) = \increment (\max (height l) (height r)).
Proof.
  intros A l a r.
  ipso (trans (height.loop l _), (height.loop r _)).
Qed.

End case. (* Tree.Binary.Law.height.case *)

(* A path from the root passes one element at each level, so no tree is
 * taller than it has elements.
 *)
(* Tree.Binary.Law.height.bound *)
Theorem bound
  : \forall {A : \Universe} (t : Binary A), height t <= \cardinality t.
Proof.
  intros A t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) end by Tree.Binary.induction.
  - ipso (Closure.Reflexive.Law.reflexivity Nat0.Fast.Zero).
  - leibniz
      -> (height.case.recurrence l a r),
      -> (size.case.recurrence l a r)
      in |- *.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in IHl, IHr |- *.
    let hl := (height l) \into \Nat0 in IHl |- *.
    let hr := (height r) \into \Nat0 in IHr |- *.
    let sl := (\cardinality l) \into \Nat0 in IHl |- *.
    let sr := (\cardinality r) \into \Nat0 in IHr |- *.
    lemma leftward : (hl <= sl \add sr)%n0.
    {
      lemma summand : (sl <= sl \add sr)%n0.
      {
        leibniz (Nat0.Law.addition.commutativity sl sr) in |- *.
        ipso (Nat0.Law.addition.right.order.extensivity sr sl).
      }
      let proof facto := Closure.Reflexive.Law.transitivity hl sl (sl \add sr) IHl summand.
      ipso facto.
    }
    lemma rightward : (hr <= sl \add sr)%n0.
    {
      let proof summand := Nat0.Law.addition.right.order.extensivity sl sr.
      let proof facto := Closure.Reflexive.Law.transitivity hr sr (sl \add sr) IHr summand.
      ipso facto.
    }
    let proof together
      := Ordered.Law.maximum.universality (sl \add sr) hl hr leftward rightward.
    leibniz
      -> (Nat0.Law.incrementation.specification (\max hl hr)),
      -> (Nat0.Law.incrementation.specification (sl \add sr))
      in |- *.
    let proof facto
      := Nat0.Law.addition.order.monotonicity 1%n0 (\max hl hr) (sl \add sr) together.
    ipso facto.
Qed.

End height. (* Tree.Binary.Law.height *)

Module mapping1. (* Tree.Binary.Law.mapping *)

(* Tree.Binary.Law.mapping.identity *)
Theorem identity
  : \forall (A : \Universe) (t : Binary A), map (\identity) t = t.
Proof.
  intros A t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) end by Tree.Binary.induction;
    try? [quod idem est].
  leibniz
    -> (mapping_case_recurrence (\identity) l a r),
    -> IHl,
    -> IHr
    in |- *.
  quod idem est.
Qed.

(* Tree.Binary.Law.mapping.composition *)
Theorem composition
  : \forall (A : \Universe) (B : \Universe) (C : \Universe) (f : A -> B) (g : B -> C)
      (t : Binary A),
      map g (map f t) = map (g \compose f) t.
Proof.
  intros A B C f g t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) end by Tree.Binary.induction;
    try? [quod idem est].
  leibniz
    -> (mapping_case_recurrence f l a r),
    -> (mapping_case_recurrence g (map f l) (f a) (map f r)),
    -> (mapping_case_recurrence (g \compose f) l a r),
    -> IHl,
    -> IHr
    in |- *.
  quod idem est.
Qed.

(* Tree.Binary.Law.mapping.extensionality *)
Theorem extensionality
  : \forall (A : \Universe) (B : \Universe) (f : A -> B) (g : A -> B) (t : Binary A),
      (\forall (a : A), f a = g a) -> map f t = map g t.
Proof.
  intros A B f g t h.
  match t with | Leaf | Node (l by IHl) a (r by IHr) end by Tree.Binary.induction;
    try? [quod idem est].
  leibniz
    -> (mapping_case_recurrence f l a r),
    -> (mapping_case_recurrence g l a r),
    -> IHl,
    -> (h a),
    -> IHr
    in |- *.
  quod idem est.
Qed.

End mapping1. (* Tree.Binary.Law.mapping *)

End Law1. (* Tree.Binary.Law *)
Import Law1.

#[export]
Instance Tree_Binary_functor
  : Functor Binary :=
  {| Functor.map            := \fun (A : \Universe) (B : \Universe) . map
   ; Functor.identity       := mapping1.identity
   ; Functor.composition    := mapping1.composition
   ; Functor.extensionality := mapping1.extensionality |}.

Module Law2. (* Tree.Binary.Law *)

Module membership1. (* Tree.Binary.Law.membership *)

Module case. (* Tree.Binary.Law.membership.case *)

(* Tree.Binary.Law.membership.case.base *)
Theorem base : \forall {A : \Universe} (a : A), (Proposition.BelongsTo a (@Leaf A)) = \Falsum.
Proof.
  intros A a.
  quod idem est.
Qed.

(* Tree.Binary.Law.membership.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (a : A) (l : Binary A) (b : A) (r : Binary A),
      (Proposition.BelongsTo a (Node l b r)) = (Proposition.BelongsTo a l \Disjunction a = b \Disjunction Proposition.BelongsTo a r).
Proof.
  intros A a l b r.
  quod idem est.
Qed.

End case. (* Tree.Binary.Law.membership.case *)

End membership1. (* Tree.Binary.Law.membership *)

Module mapping2. (* Tree.Binary.Law.mapping *)

Module case. (* Tree.Binary.Law.mapping.case *)

(* Tree.Binary.Law.mapping.case.base *)
Theorem base : \forall {A : \Universe} {B : \Universe} (f : A -> B), f \map (@Leaf A) = Leaf.
Proof.
  intros A B f.
  quod idem est.
Qed.

(* Tree.Binary.Law.mapping.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (l : Binary A) (a : A) (r : Binary A),
      f \map (Node l a r) = Node (f \map l) (f a) (f \map r).
Proof.
  intros A B f l a r.
  ipso (mapping_case_recurrence f l a r).
Qed.

End case. (* Tree.Binary.Law.mapping.case *)

Module preservation. (* Tree.Binary.Law.mapping.preservation *)

(* Tree.Binary.Law.mapping.preservation.size *)
Theorem size
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (t : Binary A),
      \cardinality (f \map t) = \cardinality t.
Proof.
  intros A B f t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) end by Tree.Binary.induction;
    try? [quod idem est].
  leibniz
    -> (mapping2.case.recurrence f l a r),
    -> (size.case.recurrence (f \map l) (f a) (f \map r)),
    -> (size.case.recurrence l a r),
    -> IHl,
    -> IHr
    in |- *.
  quod idem est.
Qed.

(* Tree.Binary.Law.mapping.preservation.height *)
Theorem height
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (t : Binary A),
      height (f \map t) = height t.
Proof.
  intros A B f t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) end by Tree.Binary.induction;
    try? [quod idem est].
  leibniz
    -> (mapping2.case.recurrence f l a r),
    -> (height.case.recurrence (f \map l) (f a) (f \map r)),
    -> (height.case.recurrence l a r),
    -> IHl,
    -> IHr
    in |- *.
  quod idem est.
Qed.

(* One direction only: where [f] sends two elements to one, [f a] is a
 * member of [f \map t] through either of them.
 *)
(* Tree.Binary.Law.mapping.preservation.membership *)
Theorem membership
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (a : A) (t : Binary A),
      Proposition.BelongsTo a t -> Proposition.BelongsTo (f a) (f \map t).
Proof.
  intros A B f a t.
  match t with | Leaf | Node (l by IHl) b (r by IHr) end by Tree.Binary.induction.
  - ut supra.
  - leibniz (mapping2.case.recurrence f l b r) in |- *.
    intro h.
    leibniz (membership1.case.recurrence a l b r) in h.
    match h with | m | h' end.
    + modus ponens IHl, m |- m'.
      disj m', _.
    + match h' with | e | m end.
      * lemma facto : f a = f b.
        {
          leibniz e in |- *.
          quod idem est.
        }
        ipso (_ \disj (facto \disj _)).
      * modus ponens IHr, m |- m'.
        ipso (_ \disj (_ \disj m')).
Qed.

End preservation. (* Tree.Binary.Law.mapping.preservation *)

End mapping2. (* Tree.Binary.Law.mapping *)

Module mapping := mapping1 <+ mapping2. (* Tree.Binary.Law.mapping *)

Module mirroring. (* Tree.Binary.Law.mirroring *)

(* The loop of [mirror] hands the tree [mirror] builds to its continuation. *)
#[local]
Lemma loop
  : \forall {A : \Universe} (t : Binary A) (k : Binary A -> Binary A),
      (fix go (t : Binary A) (k : Binary A -> Binary A) : Binary A :=
        match t with
        | Leaf       => k Leaf
        | Node l a r => go l (\fun (l' : Binary A) . go r (\fun (r' : Binary A) . k (Node r' a l')))
        end)
        t k
      = k (mirror t).
Proof.
  intros A t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) end by Tree.Binary.induction;
    intro k; try? [quod idem est].
  ipso (trans (trans (IHl _), (IHr _)), (symm (congru k, (trans (IHl _), (IHr _))))).
Qed.

Module case. (* Tree.Binary.Law.mirroring.case *)

(* Tree.Binary.Law.mirroring.case.base *)
Theorem base : \forall {A : \Universe}, mirror (@Leaf A) = Leaf.
Proof.
  intro A.
  quod idem est.
Qed.

(* Tree.Binary.Law.mirroring.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (l : Binary A) (a : A) (r : Binary A),
      mirror (Node l a r) = Node (mirror r) a (mirror l).
Proof.
  intros A l a r.
  ipso (trans (mirroring.loop l _), (mirroring.loop r _)).
Qed.

End case. (* Tree.Binary.Law.mirroring.case *)

(* Tree.Binary.Law.mirroring.involution *)
Theorem involution
  : \forall {A : \Universe} (t : Binary A), mirror (mirror t) = t.
Proof.
  intros A t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) end by Tree.Binary.induction;
    try? [quod idem est].
  leibniz
    -> (mirroring.case.recurrence l a r),
    -> (mirroring.case.recurrence (mirror r) a (mirror l)),
    -> IHl,
    -> IHr
    in |- *.
  quod idem est.
Qed.

Module preservation. (* Tree.Binary.Law.mirroring.preservation *)

(* Tree.Binary.Law.mirroring.preservation.size *)
Theorem size
  : \forall {A : \Universe} (t : Binary A), \cardinality (mirror t) = \cardinality t.
Proof.
  intros A t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) end by Tree.Binary.induction;
    try? [quod idem est].
  leibniz
    -> (mirroring.case.recurrence l a r),
    -> (size.case.recurrence (mirror r) a (mirror l)),
    -> (size.case.recurrence l a r),
    -> IHl,
    -> IHr
    in |- *.
  leibniz (Nat0.Fast.Law.addition.commutativity (\cardinality r) (\cardinality l)) in |- *.
  quod idem est.
Qed.

(* Tree.Binary.Law.mirroring.preservation.height *)
Theorem height
  : \forall {A : \Universe} (t : Binary A), height (mirror t) = height t.
Proof.
  intros A t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) end by Tree.Binary.induction;
    try? [quod idem est].
  leibniz
    -> (mirroring.case.recurrence l a r),
    -> (height.case.recurrence (mirror r) a (mirror l)),
    -> (height.case.recurrence l a r),
    -> IHl,
    -> IHr
    in |- *.
  leibniz (Ordered.Law.maximum.commutativity (height r) (height l)) in |- *.
  quod idem est.
Qed.

(* Tree.Binary.Law.mirroring.preservation.membership *)
Theorem membership
  : \forall {A : \Universe} (a : A) (t : Binary A),
      Proposition.BelongsTo a (mirror t) \Biconditional Proposition.BelongsTo a t.
Proof.
  intros A a t.
  match t with | Leaf | Node (l by IHl) b (r by IHr) end by Tree.Binary.induction.
  - divide et impera; intro h; ipso h.
  - leibniz (mirroring.case.recurrence l b r) in |- *.
    divide et impera.
    + intro h.
      leibniz (membership1.case.recurrence a (mirror r) b (mirror l)) in h.
      match h with | m | h' end.
      * modus aequans IHr, m |- m'.
        ipso (_ \disj (_ \disj m')).
      * match h' with | e | m end.
        -- ipso (_ \disj (e \disj _)).
        --
          modus aequans IHl, m |- m'.
          disj m', _.
    + intro h.
      leibniz (membership1.case.recurrence a l b r) in h.
      match h with | m | h' end.
      * modus aequans IHl, m |- m'.
        ipso (_ \disj (_ \disj m')).
      * match h' with | e | m end.
        -- ipso (_ \disj (e \disj _)).
        --
          modus aequans IHr, m |- m'.
          disj m', _.
Qed.

End preservation. (* Tree.Binary.Law.mirroring.preservation *)

End mirroring. (* Tree.Binary.Law.mirroring *)

Module conversion. (* Tree.Binary.Law.conversion *)

(* The conversion into [\List] carries the tree's operations to [List]'s, and the
 * laws below say so one operation at a time: along them a statement about a
 * tree moves to the list of its elements, and a [List] law comes back.
 *)

(* The loop of the conversion into [\List] puts the list the conversion gives before [acc]
 * and hands it to its continuation.
 *)
#[local]
Lemma loop
  : \forall {A : \Universe} (t : Binary A) (acc : \List[A]) (k : \List[A] -> \List[A]),
      (fix go (t : Binary A) (acc : \List[A]) (k : \List[A] -> \List[A]) : \List[A] :=
        match t with
        | Leaf => k acc
        | Node l a r => go r acc (\fun (ys : \List[A]) . go l (a :: ys) k)
        end)
        t acc k
      = k ((t \into \List[A]) ++ acc).
Proof.
  intros A t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) end by Tree.Binary.induction;
    intros acc k; try? [quod idem est].
  lemma text
    : (Node l a r) \into \List[A]
      = (l \into \List[A]) ++ a :: ((r \into \List[A]) ++ []).
  {
    ipso (trans (IHr _ _), (IHl _ _)).
  }
  leibniz (List.Law.concatenation.right.identity (r \into \List[A])) in text.
  leibniz text in |- *.
  leibniz
    -> (List.Law.concatenation.associativity (l \into \List[A])
          (a :: (r \into \List[A])) acc),
    -> (List.Law.concatenation.case.recurrence a (r \into \List[A]) acc)
    in |- *.
  ipso (trans (IHr _ _), (IHl _ _)).
Qed.

Module into. (* Tree.Binary.Law.conversion.into *)

Module list. (* Tree.Binary.Law.conversion.into.list *)

Module case. (* Tree.Binary.Law.conversion.into.list.case *)

(* Tree.Binary.Law.conversion.into.list.case.base *)
Theorem base : \forall {A : \Universe}, (@Leaf A) \into \List[A] = [].
Proof.
  intro A.
  quod idem est.
Qed.

(* Tree.Binary.Law.conversion.into.list.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (l : Binary A) (a : A) (r : Binary A),
      (Node l a r) \into \List[A] = (l \into \List[A]) ++ a :: (r \into \List[A]).
Proof.
  intros A l a r.
  lemma facto
    : (Node l a r) \into \List[A]
      = (l \into \List[A]) ++ a :: ((r \into \List[A]) ++ []).
  {
    ipso (trans (conversion.loop r _ _), (conversion.loop l _ _)).
  }
  leibniz (List.Law.concatenation.right.identity (r \into \List[A])) in facto.
  ipso facto.
Qed.

End case. (* Tree.Binary.Law.conversion.into.list.case *)

End list. (* Tree.Binary.Law.conversion.into.list *)

End into. (* Tree.Binary.Law.conversion.into *)

(* Tree.Binary.Law.conversion.size *)
Theorem size
  : \forall {A : \Universe} (t : Binary A), \cardinality (t \into \List[A]) = \cardinality t.
Proof.
  intros A t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) end by Tree.Binary.induction;
    try? [quod idem est].
  leibniz
    -> (conversion.into.list.case.recurrence l a r),
    -> (size.case.recurrence l a r),
    -> (List.Law.length.additivity.over.concatenation
          (l \into \List[A]) (a :: (r \into \List[A]))),
    -> (List.Law.length.case.recurrence a (r \into \List[A])),
    -> IHl,
    -> IHr
    in |- *.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
  let sl := (\cardinality l) \into \Nat0 in |- *.
  let sr := (\cardinality r) \into \Nat0 in |- *.
  leibniz
    -> (Nat0.Law.incrementation.specification sr),
    -> (Nat0.Law.incrementation.specification (sl \add sr)),
    -> (Nat0.Law.addition.left.commutativity sl 1%n0 sr)
    in |- *.
  quod idem est.
Qed.

(* Tree.Binary.Law.conversion.mapping *)
Theorem mapping
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (t : Binary A),
      (f \map t) \into \List[B] = f \map (t \into \List[A]).
Proof.
  intros A B f t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) end by Tree.Binary.induction;
    try? [quod idem est].
  leibniz
    -> (mapping.case.recurrence f l a r),
    -> (conversion.into.list.case.recurrence (f \map l) (f a) (f \map r)),
    -> (conversion.into.list.case.recurrence l a r),
    -> IHl,
    -> IHr
    in |- *.
  leibniz
    -> (List.Law.mapping.distributivity.over.concatenation f (l \into \List[A])
          (a :: (r \into \List[A]))),
    -> (List.Law.mapping.case.recurrence f a (r \into \List[A]))
    in |- *.
  quod idem est.
Qed.

(* Tree.Binary.Law.conversion.mirroring *)
Theorem mirroring
  : \forall {A : \Universe} (t : Binary A),
      (mirror t) \into \List[A] = List.reverse (t \into \List[A]).
Proof.
  intros A t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) end by Tree.Binary.induction;
    try? [quod idem est].
  leibniz
    -> (mirroring.case.recurrence l a r),
    -> (conversion.into.list.case.recurrence (mirror r) a (mirror l)),
    -> (conversion.into.list.case.recurrence l a r),
    -> IHl,
    -> IHr
    in |- *.
  leibniz (List.Law.reversing.antidistributivity.over.concatenation (l \into \List[A])
    (a :: (r \into \List[A])))
    in |- *.
  leibniz
    -> (List.Law.reversing.case.recurrence a (r \into \List[A])),
    -> (List.Law.concatenation.associativity
      (List.reverse (r \into \List[A])) (a :: []) (List.reverse (l \into \List[A])))
    in |- *.
  quod idem est.
Qed.

(* Tree.Binary.Law.conversion.membership *)
Theorem membership
  : \forall {A : \Universe} (a : A) (t : Binary A),
      Proposition.BelongsTo a t \Biconditional List.Proposition.BelongsTo a (t \into \List[A]).
Proof.
  intros A a t.
  match t with | Leaf | Node (l by IHl) b (r by IHr) end by Tree.Binary.induction.
  - divide et impera; intro h; ipso h.
  - leibniz (conversion.into.list.case.recurrence l b r) in |- *.
    let proof split
      : List.Proposition.BelongsTo a ((l \into \List[A]) ++ b :: (r \into \List[A]))
        \Biconditional List.Proposition.BelongsTo a (l \into \List[A]) \Disjunction a = b
          \Disjunction List.Proposition.BelongsTo a (r \into \List[A])
      := List.Law.membership.distributivity.over.concatenation a (l \into \List[A])
        (b :: (r \into \List[A])).
    divide et impera.
    + intro h.
      lemma facto
        : List.Proposition.BelongsTo a (l \into \List[A]) \Disjunction a = b
          \Disjunction List.Proposition.BelongsTo a (r \into \List[A]).
      {
        leibniz (membership1.case.recurrence a l b r) in h.
        match h with | m | h' end.
        - modus aequans IHl, m |- m'.
          disj m', _.
        - match h' with | e | m end.
          + ipso (_ \disj (e \disj _)).
          + modus aequans IHr, m |- m'.
            ipso (_ \disj (_ \disj m')).
      }
      ipso (modus aequans split, facto).
    + intro h.
      modus aequans split, h |- d.
      match d with | m | d' end.
      * modus aequans IHl, m |- m'.
        disj m', _.
      * match d' with | e | m end.
        -- ipso (_ \disj (e \disj _)).
        --
          modus aequans IHr, m |- m'.
          ipso (_ \disj (_ \disj m')).
Qed.

(* Tree.Binary.Law.conversion.all *)
Theorem all
  : \forall {A : \Universe} (P : A -> \Prop) (t : Binary A),
      Proposition.All P t \Biconditional List.Proposition.All P (t \into \List[A]).
Proof.
  intros A P t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) end by Tree.Binary.induction.
  - divide et impera; intro h; ipso h.
  - leibniz (conversion.into.list.case.recurrence l a r) in |- *.
    simpl.
    let proof split
      : List.Proposition.All P ((l \into \List[A]) ++ a :: (r \into \List[A]))
        \Biconditional List.Proposition.All P (l \into \List[A]) \Conjunction P a
          \Conjunction List.Proposition.All P (r \into \List[A])
      := List.Law.quantification.all.distributivity.over.concatenation
        P (l \into \List[A]) (a :: (r \into \List[A])).
    divide et impera.
    + intro h.
      match h with | hl h' end.
      match h' with | pa hr end.
      modus aequans IHl, hl |- hl'.
      modus aequans IHr, hr |- hr'.
      ipso (modus aequans split, (hl' \conj (pa \conj hr'))).
    + intro h.
      modus aequans split, h |- c.
      match c with | hl c' end.
      match c' with | pa hr end.
      modus aequans IHl, hl |- hl'.
      modus aequans IHr, hr |- hr'.
      ipso (hl' \conj (pa \conj hr')).
Qed.

(* Tree.Binary.Law.conversion.any *)
Theorem any
  : \forall {A : \Universe} (P : A -> \Prop) (t : Binary A),
      Proposition.Any P t \Biconditional List.Proposition.Any P (t \into \List[A]).
Proof.
  intros A P t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) end by Tree.Binary.induction.
  - divide et impera; intro h; ipso h.
  - leibniz (conversion.into.list.case.recurrence l a r) in |- *.
    simpl.
    let proof split
      : List.Proposition.Any P ((l \into \List[A]) ++ a :: (r \into \List[A]))
        \Biconditional List.Proposition.Any P (l \into \List[A]) \Disjunction P a
          \Disjunction List.Proposition.Any P (r \into \List[A])
      := List.Law.quantification.any.distributivity.over.concatenation
        P (l \into \List[A]) (a :: (r \into \List[A])).
    divide et impera.
    + intro h.
      lemma facto
        : List.Proposition.Any P (l \into \List[A]) \Disjunction P a
          \Disjunction List.Proposition.Any P (r \into \List[A]).
      {
        match h with | m | h' end.
        - modus aequans IHl, m |- m'.
          disj m', _.
        - match h' with | pa | m end.
          + ipso (_ \disj (pa \disj _)).
          + modus aequans IHr, m |- m'.
            ipso (_ \disj (_ \disj m')).
      }
      ipso (modus aequans split, facto).
    + intro h.
      modus aequans split, h |- d.
      match d with | m | d' end.
      * modus aequans IHl, m |- m'.
        disj m', _.
      * match d' with | pa | m end.
        -- ipso (_ \disj (pa \disj _)).
        --
          modus aequans IHr, m |- m'.
          ipso (_ \disj (_ \disj m')).
Qed.

End conversion. (* Tree.Binary.Law.conversion *)

Module quantification. (* Tree.Binary.Law.quantification *)

(* Each quantifier, stated through membership. Both laws come back from
 * [List]'s along [conversion], so neither is an induction of its own.
 *)

Module all. (* Tree.Binary.Law.quantification.all *)

(* The loop of [test.all] hands the answer [test.all] gives to its continuation. *)
#[local]
Lemma loop
  : \forall {A : \Universe} (p : A -> \Bool) (t : Binary A) (k : \Bool -> \Bool),
      (fix go (t : Binary A) (k : \Bool -> \Bool) : \Bool :=
        match t with
        | Leaf       => k true
        | Node l a r => go l (\fun (x : \Bool) . go r (\fun (y : \Bool) . k (x \and ((p a) \and y))))
        end)
        t k
      = k (test.all p t).
Proof.
  intros A p t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) end by Tree.Binary.induction;
    intro k; try? [quod idem est].
  ipso (trans (trans (IHl _), (IHr _)), (symm (congru k, (trans (IHl _), (IHr _))))).
Qed.

Module case. (* Tree.Binary.Law.quantification.all.case *)

(* Tree.Binary.Law.quantification.all.case.base *)
Theorem base : \forall {A : \Universe} (p : A -> \Bool), test.all p (@Leaf A) = true.
Proof.
  intros A p.
  quod idem est.
Qed.

(* Tree.Binary.Law.quantification.all.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (p : A -> \Bool) (l : Binary A) (a : A) (r : Binary A),
      test.all p (Node l a r) = (test.all p l) \and ((p a) \and (test.all p r)).
Proof.
  intros A p l a r.
  ipso (trans (quantification.all.loop p l _), (quantification.all.loop p r _)).
Qed.

End case. (* Tree.Binary.Law.quantification.all.case *)

(* Tree.Binary.Law.quantification.all.specification *)
Theorem specification
  : \forall {A : \Universe} (P : A -> \Prop) (t : Binary A),
      Proposition.All P t \Biconditional (\forall (a : A), Proposition.BelongsTo a t -> P a).
Proof.
  intros A P t.
  let proof listed := conversion.all P t.
  let proof each := List.Law.quantification.all.specification P (t \into \List[A]).
  divide et impera.
  - intros h a m.
    modus aequans listed, h |- h'.
    modus aequans each, h' |- every.
    modus aequans (conversion.membership a t), m |- m'.
    ipso (every a m').
  - intro h.
    lemma every : \forall (a : A), List.Proposition.BelongsTo a (t \into \List[A]) -> P a.
    {
      intros a m'.
      modus aequans (conversion.membership a t), m' |- m.
      ipso (h a m).
    }
    modus aequans each, every |- h'.
    ipso (modus aequans listed, h').
Qed.

(* Tree.Binary.Law.quantification.all.monotonicity *)
Theorem monotonicity
  : \forall {A : \Universe} {P : A -> \Prop} {Q : A -> \Prop} {t : Binary A},
      (\forall (a : A), P a -> Q a) -> Proposition.All P t -> Proposition.All Q t.
Proof.
  intros A P Q t weaker h.
  modus aequans (quantification.all.specification P t), h |- each.
  lemma every : \forall (a : A), Proposition.BelongsTo a t -> Q a.
  {
    intros a m.
    ipso (weaker a (each a m)).
  }
  ipso (modus aequans (quantification.all.specification Q t), every).
Qed.

(* Tree.Binary.Law.quantification.all.reflection *)
Theorem reflection
  : \forall {A : \Universe} (p : A -> \Bool) (t : Binary A),
      Assert (test.all p t) \Biconditional Proposition.All (Assert \compose p) t.
Proof.
  intros A p t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) end by Tree.Binary.induction.
  - ipso (Biconditional.Law.reflexivity _).
  - leibniz (quantification.all.case.recurrence p l a r) in |- *.
    let proof c1 := Assert.Law.conjunction (test.all p l) ((p a) \and (test.all p r)).
    let proof c2 := Assert.Law.conjunction (p a) (test.all p r).
    divide et impera.
    + intro h.
      modus aequans c1, h |- h1.
      match h1 with | hl h' end.
      modus aequans c2, h' |- h2.
      match h2 with | ha hr end.
      let proof facto
        := (modus aequans IHl, hl) \conj (ha \conj (modus aequans IHr, hr)).
      ipso facto.
    + intro h.
      match h with | hl h' end.
      match h' with | ha hr end.
      modus aequans IHl, hl |- al.
      modus aequans IHr, hr |- ar.
      modus aequans c2, (ha \conj ar) |- h2.
      ipso (modus aequans c1, (al \conj h2)).
Qed.

End all. (* Tree.Binary.Law.quantification.all *)

Module any. (* Tree.Binary.Law.quantification.any *)

(* Tree.Binary.Law.quantification.any.specification *)
Theorem specification
  : \forall {A : \Universe} (P : A -> \Prop) (t : Binary A),
      Proposition.Any P t \Biconditional (\forsome (a : A), Proposition.BelongsTo a t \Conjunction P a).
Proof.
  intros A P t.
  let proof listed := conversion.any P t.
  let proof one := List.Law.quantification.any.specification P (t \into \List[A]).
  divide et impera.
  - intro h.
    modus aequans listed, h |- h'.
    modus aequans one, h' |- found.
    match found with | a both end.
    match both with | m' pa end.
    modus aequans (conversion.membership a t), m' |- m.
    exists a.
    conj m, pa.
  - intro h.
    match h with | a both end.
    match both with | m pa end.
    modus aequans (conversion.membership a t), m |- m'.
    lemma found : \forsome (b : A), List.Proposition.BelongsTo b (t \into \List[A]) \Conjunction P b.
    {
      exists a.
      conj m', pa.
    }
    modus aequans one, found |- h'.
    ipso (modus aequans listed, h').
Qed.

End any. (* Tree.Binary.Law.quantification.any *)

End quantification. (* Tree.Binary.Law.quantification *)

Module membership2. (* Tree.Binary.Law.membership *)

(* The loop of [belongs_to] hands the answer [belongs_to] gives to its continuation. *)
#[local]
Lemma loop
  : \forall {A : \Universe} {C : Comparable A} (a : A) (t : Binary A) (k : \Bool -> \Bool),
      (fix go (t : Binary A) (k : \Bool -> \Bool) : \Bool :=
        match t with
        | Leaf       => k false
        | Node l b r => go l (\fun (x : \Bool) . go r (\fun (y : \Bool) . k (x \or ((a == b) \or y))))
        end)
        t k
      = k (a \belongs_to t).
Proof.
  intros A C a t.
  match t with | Leaf | Node (l by IHl) b (r by IHr) end by Tree.Binary.induction;
    intro k; try? [quod idem est].
  ipso (trans (trans (IHl _), (IHr _)), (symm (congru k, (trans (IHl _), (IHr _))))).
Qed.

Module test. (* Tree.Binary.Law.membership.test *)

Module case. (* Tree.Binary.Law.membership.test.case *)

(* Tree.Binary.Law.membership.test.case.base *)
Theorem base : \forall {A : \Universe} {C : Comparable A} (a : A), (a \belongs_to (@Leaf A)) = false.
Proof.
  intros A C a.
  quod idem est.
Qed.

(* Tree.Binary.Law.membership.test.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} {C : Comparable A} (a : A) (l : Binary A) (b : A) (r : Binary A),
      (a \belongs_to (Node l b r)) = ((a \belongs_to l) \or ((a == b) \or (a \belongs_to r))).
Proof.
  intros A C a l b r.
  ipso (trans (membership2.loop a l _), (membership2.loop a r _)).
Qed.

End case. (* Tree.Binary.Law.membership.test.case *)

End test. (* Tree.Binary.Law.membership.test *)

(* Tree.Binary.Law.membership.reflection *)
Theorem reflection
  : \forall {A : \Universe} {C : Comparable A} (a : A) (t : Binary A),
      Assert (a \belongs_to t) \Biconditional Proposition.BelongsTo a t.
Proof.
  intros A C a t.
  lemma head : \forall (b : A), Assert (a == b) \Biconditional a = b.
  {
    intro b.
    let proof facto
      := Biconditional.Law.transitivity (Assert.Law.specification _)
        (Setoid.Decidable.reflection a b).
    ipso facto.
  }
  match t with | Leaf | Node (l by IHl) b (r by IHr) end by Tree.Binary.induction.
  - simpl.
    divide et impera; intro h; ex h quodlibet.
  - leibniz (membership2.test.case.recurrence a l b r) in |- *.
    let proof facto
      := Biconditional.Law.transitivity (Assert.Law.disjunction _ _)
          (Disjunction.Law.congruence IHl
            (Biconditional.Law.transitivity (Assert.Law.disjunction _ _)
              (Disjunction.Law.congruence (head b) IHr))).
    ipso facto.
Qed.

End membership2. (* Tree.Binary.Law.membership *)

Module membership := membership1 <+ membership2. (* Tree.Binary.Law.membership *)

Module equality. (* Tree.Binary.Law.equality *)

(* The loop of [equal_to] hands the answer [equal_to] gives to its continuation. *)
#[local]
Lemma loop
  : \forall {A : \Universe} (tester : A -> A -> \Bool) (t : Binary A) (u : Binary A)
      (k : \Bool -> \Bool),
      (fix go (t : Binary A) (u : Binary A) (k : \Bool -> \Bool) : \Bool :=
        match t, u with
        | Leaf,          Leaf          => k true
        | Node l1 a1 r1, Node l2 a2 r2 =>
            go l1 l2 (\fun (x : \Bool) . go r1 r2 (\fun (y : \Bool) . k (x \and (tester a1 a2 \and y))))
        | _,             _             => k false
        end)
        t u k
      = k (equal_to tester t u).
Proof.
  intros A tester t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) end by Tree.Binary.induction;
    intros u k; match u with | | l2 a2 r2 end; try? [quod idem est].
  ipso (trans (trans (IHl _ _), (IHr _ _)), (symm (congru k, (trans (IHl _ _), (IHr _ _))))).
Qed.

Module case. (* Tree.Binary.Law.equality.case *)

(* Tree.Binary.Law.equality.case.base *)
Theorem base
  : \forall {A : \Universe} (tester : A -> A -> \Bool), equal_to tester (@Leaf A) Leaf = true.
Proof.
  intros A tester.
  quod idem est.
Qed.

Module base. (* Tree.Binary.Law.equality.case.base *)

(* Tree.Binary.Law.equality.case.base.left *)
Theorem left
  : \forall {A : \Universe} (tester : A -> A -> \Bool) (l : Binary A) (a : A) (r : Binary A),
      equal_to tester Leaf (Node l a r) = false.
Proof.
  intros A tester l a r.
  quod idem est.
Qed.

(* Tree.Binary.Law.equality.case.base.right *)
Theorem right
  : \forall {A : \Universe} (tester : A -> A -> \Bool) (l : Binary A) (a : A) (r : Binary A),
      equal_to tester (Node l a r) Leaf = false.
Proof.
  intros A tester l a r.
  quod idem est.
Qed.

End base. (* Tree.Binary.Law.equality.case.base *)

(* Tree.Binary.Law.equality.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} (tester : A -> A -> \Bool)
      (l1 : Binary A) (a1 : A) (r1 : Binary A) (l2 : Binary A) (a2 : A) (r2 : Binary A),
      equal_to tester (Node l1 a1 r1) (Node l2 a2 r2)
      = (equal_to tester l1 l2 \and (tester a1 a2 \and equal_to tester r1 r2)).
Proof.
  intros A tester l1 a1 r1 l2 a2 r2.
  ipso (trans (equality.loop tester l1 l2 _), (equality.loop tester r1 r2 _)).
Qed.

End case. (* Tree.Binary.Law.equality.case *)

(* Tree.Binary.Law.equality.reflection *)
Theorem reflection
  : \forall {A : \Universe} {C : Comparable A} (t : Binary A) (u : Binary A),
      equal_to (==) t u = true \Biconditional t = u.
Proof.
  intros A C t u.
  divide et impera.
  - extro u.
    match t with | Leaf | Node (l by IHl) a (r by IHr) end by Tree.Binary.induction.
    + intros u e.
      match u with | | l2 a2 r2 end; try? [quod est absurdum].
      quod idem est.
    + intros u e.
      match u with | | l2 a2 r2 end; try? [quod est absurdum].
      leibniz (equality.case.recurrence (==) l a r l2 a2 r2) in e.
      modus aequans (Bool.Law.and.truth.specification _ _), e |- s1.
      match s1 with | el rest end.
      modus aequans (Bool.Law.and.truth.specification _ _), rest |- s2.
      match s2 with | ea er end.
      let proof ra
        : (a == a2) = true \Biconditional a = a2
        := Setoid.Decidable.reflection a a2.
      leibniz
        -> (IHl l2 el),
        -> (modus aequans ra, ea),
        -> (IHr r2 er)
        in |- *.
      quod idem est.
  - intro e.
    leibniz (symm e) in |- *.
    rm e.
    match t with | Leaf | Node (l by IHl) a (r by IHr) end by Tree.Binary.induction;
      try? [quod idem est].
    let proof ra
      : (a == a) = true \Biconditional a = a
      := Setoid.Decidable.reflection a a.
    let proof ta := modus aequans ra, (Identity.reflexivity a).
    let proof right_part := ta \conj IHr.
    modus aequans
      (Bool.Law.and.truth.specification
        (a == a) (equal_to (==) r r)),
      right_part |- right_test.
    let proof both_parts := IHl \conj right_test.
    modus aequans
      (Bool.Law.and.truth.specification
        (equal_to (==) l l)
        ((a == a) \and (equal_to (==) r r))),
      both_parts |- whole.
    leibniz (equality.case.recurrence (==) l a r l a r) in |- *.
    ipso whole.
Qed.

End equality. (* Tree.Binary.Law.equality *)

Module absorbing. (* Tree.Binary.Law.absorbing *)

(* The loop of [hash.absorb] hands the state [hash.absorb] reaches to its continuation. *)
#[local]
Lemma loop
  : \forall {A : \Universe} {S : \Universe} {Code : \Universe} {H : Hasher S Code}
      (absorber : A -> S -> S) (t : Binary A) (s : S) (k : S -> S),
      (fix go (t : Binary A) (s : S) (k : S -> S) : S :=
        match t with
        | Leaf       => k (Hasher.absorb false s)
        | Node l a r => go l (Hasher.absorb true s) (\fun (s' : S) . go r (absorber a s') k)
        end)
        t s k
      = k (hash.absorb absorber t s).
Proof.
  intros A S Code H absorber t.
  match t with | Leaf | Node (l by IHl) a (r by IHr) end by Tree.Binary.induction;
    intros s k; try? [quod idem est].
  ipso (trans (trans (IHl _ _), (IHr _ _)), (symm (congru k, (trans (IHl _ _), (IHr _ _))))).
Qed.

Module case. (* Tree.Binary.Law.absorbing.case *)

(* Tree.Binary.Law.absorbing.case.base *)
Theorem base
  : \forall {A : \Universe} {S : \Universe} {Code : \Universe} {H : Hasher S Code}
      (absorber : A -> S -> S) (s : S),
      hash.absorb absorber Leaf s = Hasher.absorb false s.
Proof.
  intros A S Code H absorber s.
  quod idem est.
Qed.

(* Tree.Binary.Law.absorbing.case.recurrence *)
Theorem recurrence
  : \forall {A : \Universe} {S : \Universe} {Code : \Universe} {H : Hasher S Code}
      (absorber : A -> S -> S) (l : Binary A) (a : A) (r : Binary A) (s : S),
      hash.absorb absorber (Node l a r) s
      = hash.absorb absorber r (absorber a (hash.absorb absorber l (Hasher.absorb true s))).
Proof.
  intros A S Code H absorber l a r s.
  ipso (trans (absorbing.loop absorber l (Hasher.absorb true s) _), (absorbing.loop absorber r _ _)).
Qed.

End case. (* Tree.Binary.Law.absorbing.case *)

End absorbing. (* Tree.Binary.Law.absorbing *)

Module iteration. (* Tree.Binary.Law.iteration *)

(* Tree.Binary.Law.iteration.specification *)
Theorem specification
  : \forall {A : \Universe} (t : Binary A),
      List.collect (Iterable.seed t) = t \into \List[A].
Proof.
  intros A t.
  ipso (List.Law.collecting.identity (t \into \List[A])).
Qed.

End iteration. (* Tree.Binary.Law.iteration *)

End Law2. (* Tree.Binary.Law *)
Import Law2.

Module Law := Law1 <+ Law2. (* Tree.Binary.Law *)

(* A tree tells its values apart when its elements do. *)
#[export]
Instance Binary_comparable
  : \forall {A : \Universe} {C : Comparable A}, Comparable (Binary A) :=
  \fun (A : \Universe) (C : Comparable A) .
    ({| Setoid.Decidable.equal_to := equal_to (==)
      ; Setoid.Decidable.reflection := Tree.Binary.Law.equality.reflection |}).

#[export]
Instance Binary_hash
  : \forall {A : \Universe} {X : Hash A}, Hash (Binary A) :=
  \fun (A : \Universe) (X : Hash A) .
    ({| Hash.absorb
      := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb Hash.absorb |}).

End Binary. (* Tree.Binary *)

#[export]
Abbreviation Binary := Binary.T.

End Tree. (* Tree *)

#[export]
Existing Instance Tree.Binary.Tree_Binary_into_list.

#[export]
Existing Instance Tree.Binary.Binary_comparable.

#[export]
Existing Instance Tree.Binary.Binary_hash.

#[export]
Existing Instance Tree.Binary.Tree_Binary_iterable.

#[export]
Existing Instance Tree.Binary.Tree_Binary_sized.

#[export]
Existing Instance Tree.Binary.Tree_Binary_functor.

#[export]
Existing Instance Tree.Binary.Tree_Binary_membership.
